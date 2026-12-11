#!/usr/bin/env python3
"""M1 Count 2: bound ordinary-build kernel write faults (`exceptions:page_fault_user` + `exceptions:page_fault_kernel`).

Reads `perf script --show-lost-events --show-task-events -F comm,pid,tid,event,trace` on stdin from an ordinary
(unwatched) build recorded with:
  perf record -a -m 4096 \\
    -e exceptions:page_fault_user --filter 'error_code == 7' \\
    -e exceptions:page_fault_kernel --filter 'error_code == 3 && address < 0x800000000000' \\
    -e sched:sched_process_fork

Attributes every present-page write fault (user and kernel-mode-to-user-address) to the zygote's
mapping snapshot (`/proc/<zpid>/smaps`), reconciles every forked child of the zygote (including
0-fault lanes), rejects any lost trace events, and checks numerical per-class ceilings plus the
per-lane inherited-fault spread (< 5).
"""
import argparse
import bisect
import collections
import json
import re
import subprocess
import sys

USER_VA_LIMIT = 0x0000800000000000

# Pre-declared per-lane ceilings (plan.md §4 Count 2) for independently classified runtime pages.
DEFAULT_CEILINGS = {
    "stack_tls": 40,        # live stack frames above fork() + 64 KiB trim margin + glibc TLS/TCB
    "binary_dso_data": 32,  # leap-elab + shared library .data/.bss statics (cross-checked in Count 3)
    "allocator_meta": 0,    # self-contained lane_arena: zero writes to inherited mimalloc/[heap]
    "frozen_base": 0,       # zero writes to inherited anon/file/pub_arena frozen base pages
    "unexplained": 0,       # zero unclassified faults
}
MAX_SPREAD = 4  # "a per-lane total spread under five" -> max - min <= 4


def parse_smaps(path):
    m_pid = re.search(r"(\d+)\.smaps", path)
    if not m_pid:
        raise ValueError(f"cannot extract zygote pid from smaps filename: {path}")
    zpid = int(m_pid.group(1))
    vmas = []  # [start, end, perms, name, flags, rss_kb]
    cur = None
    with open(path) as f:
        for line in f:
            m = re.match(r"([0-9a-f]+)-([0-9a-f]+) (\S+) \S+ \S+ \S+\s*(.*)", line)
            if m:
                cur = [int(m.group(1), 16), int(m.group(2), 16), m.group(3), m.group(4).strip(), "", 0]
                vmas.append(cur)
            elif line.startswith("VmFlags:") and cur is not None:
                cur[4] = line.split(":", 1)[1].strip()
            elif line.startswith("Rss:") and cur is not None:
                parts = line.split()
                if len(parts) >= 2 and parts[1].isdigit():
                    cur[5] = int(parts[1])
    starts = [v[0] for v in vmas]
    return zpid, vmas, starts


def vma_index(starts, vmas, addr):
    i = bisect.bisect_right(starts, addr) - 1
    if i >= 0 and addr < vmas[i][1]:
        return i
    return None


def classify_vma(vmas, idx):
    """Classify a zygote VMA into one of the M1 Count 2 classes + human label."""
    if idx is None:
        return "lane_own", "not mapped in zygote snapshot"
    s, e, perms, name, flags, rss_kb = vmas[idx]
    dontfork = " dc " in f" {flags} "
    short = (name.rsplit("/", 1)[-1] if "/" in name else name) or "anon"
    size_mib = (e - s) >> 20
    lab = f"{short} {perms}{' dontfork' if dontfork else ''} {size_mib} MiB @{s:x}"
    if dontfork or perms == "---p" or perms == "r--s":
        return "lane_own", lab
    if name == "[stack]" or name.startswith("[stack:"):
        return "stack_tls", lab
    if name == "[heap]" or short.startswith("[anon:mimalloc]"):
        return "allocator_meta", lab
    if short == "leap-elab" or ".so" in short or short.startswith("ld-linux"):
        if "w" in perms:
            return "binary_dso_data", lab
        return "frozen_base", lab
    if name == "" and perms == "rw-p":
        if idx > 0:
            ps, pe, pperms, pname, _, _ = vmas[idx - 1]
            pshort = pname.rsplit("/", 1)[-1] if "/" in pname else pname
            if pe == s and "w" in pperms and (pshort == "leap-elab" or ".so" in pshort or pshort.startswith("ld-linux")):
                return "binary_dso_data", f"{pshort}.bss {perms} {(e - s) >> 10} KiB @{s:x}"
            # Pthread stacks (glibc 2 MiB thread stacks + `stack::run` 1 GiB stack) have an adjacent
            # 4 KiB `---p` guard page immediately below them and low resident RSS (<= 8 MiB).
            if pe == s and pperms == "---p" and pname == "" and (pe - ps) == 4096 and rss_kb <= 8192:
                return "stack_tls", f"pthread-stack {perms} {size_mib} MiB @{s:x}"
        return "frozen_base", lab
    if name.startswith("["):
        return "unexplained", lab
    return "frozen_base", lab


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("smaps", help="Zygote /proc/<zpid>/smaps snapshot")
    ap.add_argument("binary", help="Path to leap-elab binary for addr2line")
    ap.add_argument("--status", help="Optional status.jsonl to reconcile expected built module count")
    ap.add_argument("--strict", action="store_true", help="Exit non-zero if any Count 2 invariant fails")
    ap.add_argument("--max-stack-tls", type=int, default=DEFAULT_CEILINGS["stack_tls"])
    ap.add_argument("--max-dso", type=int, default=DEFAULT_CEILINGS["binary_dso_data"])
    ap.add_argument("--max-alloc-meta", type=int, default=DEFAULT_CEILINGS["allocator_meta"])
    ap.add_argument("--max-spread", type=int, default=MAX_SPREAD)
    args = ap.parse_args()

    ceilings = {
        "stack_tls": args.max_stack_tls,
        "binary_dso_data": args.max_dso,
        "allocator_meta": args.max_alloc_meta,
        "frozen_base": 0,
        "unexplained": 0,
    }

    zpid, vmas, starts = parse_smaps(args.smaps)
    bin_base = next((v[0] for v in vmas if v[3].endswith("leap-elab")), 0)
    bin_text = [(v[0], v[1]) for v in vmas if v[3].endswith("leap-elab")]

    forked_children = set()
    execed_children = set()
    renamed_comm = {}
    child_comm = {}
    lost_events = 0
    lost_lines = []

    # Per-pid stats: pid -> {class -> count}, {label -> count}, {(label, ip, ev) -> count}, seen_user_faults, seen_kern_faults
    per_cls = collections.defaultdict(collections.Counter)
    per_lab = collections.defaultdict(collections.Counter)
    per_ev = collections.defaultdict(collections.Counter)
    ips_by_lab = collections.defaultdict(collections.Counter)
    zygote_cls = collections.Counter()
    zygote_lab = collections.Counter()
    zygote_pages = collections.defaultdict(set)
    total_user = 0
    total_kernel = 0
    other_procs = collections.Counter()

    re_perf_fork = re.compile(r"PERF_RECORD_FORK\((\d+):(\d+)\):\((\d+):(\d+)\)")
    re_fork = re.compile(
        r"^\s*(.+?)\s+(\d+)(?:/(\d+))?\s+sched:sched_process_fork:\s+.*?child_comm=(.*?)\s+child_pid=(\d+)"
    )
    re_exec = re.compile(r"PERF_RECORD_COMM\s+exec:\s+\S+:(\d+)/(\d+)")
    re_comm = re.compile(r"PERF_RECORD_COMM:\s+([^:\s]+):(\d+)/(\d+)")
    re_pf = re.compile(
        r"^\s*(.+?)\s+(\d+)(?:/(\d+))?\s+.*?(exceptions:page_fault_(?:user|kernel)):\s+.*?"
        r"address=(0x[0-9a-fA-F]+)\S*\s+ip=(0x[0-9a-fA-F]+)\S*\s+error_code=(0x[0-9a-fA-F]+)"
    )

    saw_perf_fork = False
    sched_forked_children = set()
    for line in sys.stdin:
        if "LOST" in line or "lost events" in line.lower() or "lost chunks" in line.lower():
            lost_events += 1
            if len(lost_lines) < 5:
                lost_lines.append(line.strip())
            continue
        if "PERF_RECORD_FORK(" in line:
            mf = re_perf_fork.search(line)
            if mf:
                saw_perf_fork = True
                cpid, ctid, ppid = int(mf.group(1)), int(mf.group(2)), int(mf.group(3))
                if ppid == zpid and cpid != zpid and cpid == ctid:
                    forked_children.add(cpid)
            continue
        if "sched:sched_process_fork" in line:
            mf = re_fork.match(line)
            if mf:
                ppid, ccomm, cpid = int(mf.group(2)), mf.group(4), int(mf.group(5))
                if ppid == zpid:
                    sched_forked_children.add(cpid)
                    child_comm[cpid] = ccomm
            continue
        if "PERF_RECORD_COMM exec:" in line:
            me = re_exec.search(line)
            if me:
                epid = int(me.group(1))
                execed_children.add(epid)
            continue
        if "PERF_RECORD_COMM:" in line:
            mc = re_comm.search(line)
            if mc:
                rcomm, rpid = mc.group(1), int(mc.group(2))
                renamed_comm[rpid] = rcomm
            continue
        mp = re_pf.match(line)
        if not mp:
            continue
        comm = mp.group(1).strip()
        pid = int(mp.group(2))
        if pid in execed_children:
            continue
        ev = mp.group(4)
        addr = int(mp.group(5), 16)
        ip = int(mp.group(6), 16)
        ec = int(mp.group(7), 16)

        # Verify present+write bits: x86 PF_PROT=1, PF_WRITE=2, PF_USER=4
        if ev == "exceptions:page_fault_user":
            if (ec & 7) != 7:
                continue
            total_user += 1
        else:
            if (ec & 3) != 3 or addr >= USER_VA_LIMIT:
                continue
            total_kernel += 1

        idx = vma_index(starts, vmas, addr)
        cls, lab = classify_vma(vmas, idx)

        if pid == zpid:
            zygote_cls[cls] += 1
            zygote_lab[f"{cls}: {lab}"] += 1
            zygote_pages[f"{cls}: {lab}"].add(addr >> 12)
        elif pid in forked_children or comm.startswith("leap"):
            # If sched_process_fork was not recorded, fall back to identifying zygote forks by code VMA.
            if pid not in forked_children:
                j = vma_index(starts, vmas, ip)
                if ev == "exceptions:page_fault_user" and j is not None and vmas[j][3].endswith("leap-elab"):
                    forked_children.add(pid)
                    child_comm[pid] = comm
                else:
                    other_procs[comm] += 1
                    continue
            per_cls[pid][cls] += 1
            per_lab[pid][f"{cls}: {lab}"] += 1
            per_ev[pid][ev] += 1
            ips_by_lab[f"{cls}: {lab}"][(ip, ev)] += 1
            if comm in ("simp-restage", "inst-restage"):
                renamed_comm[pid] = comm
        else:
            other_procs[comm] += 1

    # If `--show-task-events` was not passed, fall back to `sched:sched_process_fork` children.
    if not saw_perf_fork:
        forked_children |= sched_forked_children
    # Reconcile every non-exec forked child (module lanes + in-process restage helpers), including 0-fault children!
    execed_from_zygote = forked_children & execed_children
    all_pids = sorted(forked_children - execed_from_zygote)
    helper_names = {"simp-restage", "inst-restage"}
    helper_pids = [pid for pid in all_pids if renamed_comm.get(pid) in helper_names or child_comm.get(pid) in helper_names]
    helper_set = set(helper_pids)
    lane_pids = [pid for pid in all_pids if pid not in helper_set]

    lane_inherited = []
    helper_inherited = []
    class_max = collections.Counter()
    class_sum = collections.Counter()
    lab_totals = collections.Counter()

    for pid in all_pids:
        c = per_cls[pid]
        inh = sum(v for k, v in c.items() if k != "lane_own")
        if pid in helper_set:
            helper_inherited.append((inh, pid))
        else:
            lane_inherited.append((inh, pid))
        for k, v in c.items():
            class_sum[k] += v
            if v > class_max[k]:
                class_max[k] = v
        for lab, v in per_lab[pid].items():
            lab_totals[lab] += v

    inherited_vals = sorted(x[0] for x in lane_inherited)
    helper_vals = sorted(x[0] for x in helper_inherited)
    zero_fault_children = sum(1 for x in inherited_vals + helper_vals if x == 0)

    expected_built = None
    if args.status:
        with open(args.status) as f:
            rows = [json.loads(l) for l in f if l.strip()]
        expected_built = sum(1 for r in rows if r.get("status") == "built")

    print(f"=== M1 Count 2: Ordinary-Build Kernel Write Faults (zpid={zpid}) ===")
    print(f"Events: page_fault_user={total_user}, page_fault_kernel(user-va)={total_kernel}, lost={lost_events}")
    print(f"Forked children reconciled: {len(all_pids)} (module_lanes={len(lane_pids)}, restage_helpers={len(helper_pids)}, execed_helpers={len(execed_from_zygote)}, 0-fault={zero_fault_children})"
          + (f", expected_built={expected_built}" if expected_built is not None else ""))

    if inherited_vals:
        med = inherited_vals[len(inherited_vals) // 2]
        p90 = inherited_vals[len(inherited_vals) * 9 // 10]
        mn, mx = inherited_vals[0], inherited_vals[-1]
        spread = mx - mn
        print(f"Inherited write faults per module lane: min={mn} median={med} p90={p90} max={mx} spread={spread} sum={sum(inherited_vals)}")
    else:
        spread = 0
        print("Inherited write faults per module lane: NONE")

    if helper_vals:
        hmn, hmx = helper_vals[0], helper_vals[-1]
        hspread = hmx - hmn
        print(f"Inherited write faults per restage helper: count={len(helper_vals)} min={hmn} max={hmx} spread={hspread} sum={sum(helper_vals)}")
    else:
        hspread = 0

    print("\n--- Per-class summary (all non-exec children: lanes + helpers) ---")
    print(f"{'class':18s} {'sum':>10s} {'max/child':>10s} {'ceiling':>10s} {'status':>8s}")
    failures = []
    if lost_events > 0:
        failures.append(f"lost_events={lost_events}")
    if expected_built is not None and len(lane_pids) != expected_built:
        failures.append(f"reconciled_lanes={len(lane_pids)} != expected_built={expected_built}")
    if not lane_pids:
        failures.append("zero forked module lanes observed")

    for cls in ["stack_tls", "binary_dso_data", "allocator_meta", "frozen_base", "unexplained", "lane_own"]:
        ceil = ceilings.get(cls)
        mx = class_max[cls]
        sm = class_sum[cls]
        if ceil is None:
            st = "INFO"
        elif mx <= ceil:
            st = "PASS"
        else:
            st = "FAIL"
            failures.append(f"{cls}: max/child={mx} > ceiling={ceil}")
        ceil_s = "-" if ceil is None else str(ceil)
        print(f"{cls:18s} {sm:10d} {mx:10d} {ceil_s:>10s} {st:>8s}")

    if inherited_vals and spread > args.max_spread:
        failures.append(f"lane_spread={spread} > max_spread={args.max_spread}")
    if helper_vals and hspread > args.max_spread:
        failures.append(f"helper_spread={hspread} > max_spread={args.max_spread}")

    print("\n--- Child faults by (class, mapping) ---")
    for lab, cnt in lab_totals.most_common(40):
        print(f"{cnt:10d}  {lab}")

    print("\n--- Zygote distinct pages written by (class, mapping) ---")
    for lab, pgs in sorted(zygote_pages.items(), key=lambda kv: -len(kv[1]))[:20]:
        print(f"{len(pgs):10d} pages ({zygote_lab[lab]:8d} faults)  {lab}")

    # Symbolize top faulting IPs for non-lane_own classes
    want_ips = []
    for lab, c in sorted(ips_by_lab.items(), key=lambda kv: -sum(kv[1].values())):
        if lab.startswith("lane_own:"):
            continue
        for (ip, _ev), _ in c.most_common(8):
            if any(a <= ip < b for a, b in bin_text):
                want_ips.append(ip)
    inbin = sorted(set(want_ips))
    sym_names = {}
    if inbin:
        out = subprocess.run(
            ["addr2line", "-f", "-C", "-e", args.binary],
            input="\n".join(hex(ip - bin_base) for ip in inbin) + "\n",
            text=True,
            capture_output=True,
        ).stdout.splitlines()
        for k, ip in enumerate(inbin):
            if 2 * k + 1 < len(out):
                sym_names[ip] = f"{out[2 * k][:80]} ({out[2 * k + 1].rsplit('/', 1)[-1]})"

    print("\n--- Top faulting IPs in inherited mappings ---")
    for lab, c in sorted(ips_by_lab.items(), key=lambda kv: -sum(kv[1].values())):
        if lab.startswith("lane_own:"):
            continue
        print(f"-- {sum(c.values())}  {lab}")
        for (ip, ev), cnt in c.most_common(8):
            tag = "U" if ev.endswith("_user") else "K"
            j = vma_index(starts, vmas, ip)
            sym = sym_names.get(ip) or (
                f"{(vmas[j][3].rsplit('/', 1)[-1] or 'anon')}+{hex(ip - vmas[j][0])}" if j is not None else hex(ip)
            )
            print(f"    [{tag}] {cnt:8d}  {sym}")

    if lost_lines:
        print("\n--- Lost event samples ---")
        for l in lost_lines:
            print(f"  {l}")

    verdict = "PASS" if not failures else f"FAIL ({'; '.join(failures)})"
    print(f"\nCOUNT2_VERDICT={verdict}")
    if args.strict and failures:
        sys.exit(1)


if __name__ == "__main__":
    main()
