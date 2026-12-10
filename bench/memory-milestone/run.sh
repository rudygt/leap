#!/usr/bin/env bash
# remote-run bench/memory-milestone/run.sh leap|stock root|user OUT: the memory milestone's measurement (WORKER-RULES:
# peak memory below stock's), on a whole xlarge: a cold build of all of Mathlib at the shared Mathlib pin (ml-check's),
# from empty caches and a dropped page cache, on 8 cores, by leap (this checkout's measured build, REMOTE_BUILD=measure,
# in 8 lanes, over the artifact toolchain set its LeapMeta reads, with the helper programs a release bundles) or by stock's `lake build`. Shape root builds Mathlib
# as the workspace (a fresh checkout of it with its packages); shape user builds it as a user does, as a dependency of a
# fresh project whose one module imports Mathlib (`lake new NAME math`, Mathlib required at the pin, its manifest as
# `lake update` writes it). The packages come from the shared pinned checkouts, not the network. Sampled: the build cgroup's anonymous memory (bench/cgroup-anon-peak.py: its peak and that peak's parts),
# the process tree's total Pss (bench/memory-census/peak.py) and the wall time. OUT/result.json: side, revision (leap's)
# or Lean version (stock's), Mathlib pin, exit, wallSeconds, peakCgroup, peakCgroupPrivate, peakCgroupShmem,
# peakCgroupMapped, peakPss (bytes), shape, the machine, the VM's reclaim over the run (vmstat's pgsteal and
# workingset_refault_file, pages: load from outside the build shows there), and its speed: calibrationSeconds (a fixed
# single-core workload's seconds before the build and after it) and stealPercent (the CPU time the hypervisor gave
# other guests during the build).
set -euo pipefail
side=$1 shape=$2 out=$(realpath -m "$3")
case $shape in root|user) ;; *) echo "run.sh leap|stock root|user OUT" >&2; exit 2 ;; esac
repo=$(pwd)
shared=$HOME/code/leap-scratch
mathlib=$(git -C "$shared/ml-check" rev-parse HEAD)
rm -rf "$out"
mkdir -p "$out" "$HOME/scratch"
work=$(mktemp -d "$HOME/scratch/memory-milestone.XXXXXX")
trap 'rm -rf -- "$work"' EXIT

# Mathlib's checkout at the pin: the workspace (root), or the project's package (user), whose other packages are Mathlib's
# own at their pinned revisions (fetched from the shared checkouts), with the native inputs the build cannot fetch.
export GIT_ALLOW_PROTOCOL=file
fetch() { # DIR SOURCE REV [URL]
  git init -q "$1"
  git -C "$1" fetch -q --depth=1 "$2" "$3"
  git -C "$1" checkout -q --detach FETCH_HEAD
  [ -z "${4:-}" ] || git -C "$1" remote add origin "$4"
}
mathlib_url=$(git -C "$shared/ml-check" remote get-url origin)
if [ "$shape" = root ]; then
  project=$work/Mathlib packages=$project/.lake/packages
  fetch "$project" "$shared/ml-check" "$mathlib" "$mathlib_url"
  manifest=$project/lake-manifest.json
else
  # A fresh `lake new u math` project (Lake 4.35's math template, word for word) with its require pinned to the
  # Mathlib pin and `import Mathlib` at the head of its one module; Mathlib's toolchain; and the manifest `lake update`
  # writes: Mathlib's entry (the scoped require's, its URL Reservoir's), then Mathlib's packages, inherited. No package
  # has build state, and each is a git checkout at its revision, as Lake's load checks.
  project=$work/u packages=$project/.lake/packages mathlib_url=https://github.com/leanprover-community/mathlib4
  mkdir -p "$project/U" "$packages"
  fetch "$packages/mathlib" "$shared/ml-check" "$mathlib" "$mathlib_url"
  cp "$packages/mathlib/lean-toolchain" "$project/"
  printf -- '-- This module serves as the root of the `U` library.\n-- Import modules here that should be built as part of the library.\nimport U.Basic\n' > "$project/U.lean"
  printf 'import Mathlib\n\ndef hello := "world"\n' > "$project/U/Basic.lean"
  cat > "$project/lakefile.toml" <<EOF
name = "u"
version = "0.1.0"
keywords = ["math"]
defaultTargets = ["U"]

[leanOptions]
pp.unicode.fun = true # pretty-prints \`fun a ↦ b\`
relaxedAutoImplicit = false
weak.linter.mathlibStandardSet = true
maxSynthPendingDepth = 3

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "$mathlib"

[[lean_lib]]
name = "U"
EOF
  python3 - "$project" "$mathlib" "$mathlib_url" <<'MANIFEST'
import json, sys
from pathlib import Path
project, rev, url = Path(sys.argv[1]), sys.argv[2], sys.argv[3]
inner = json.loads((project / '.lake/packages/mathlib/lake-manifest.json').read_text())
entry = {'url': url, 'type': 'git', 'subDir': None, 'scope': 'leanprover-community', 'rev': rev, 'name': 'mathlib',
         'manifestFile': 'lake-manifest.json', 'inputRev': rev, 'inherited': False, 'configFile': 'lakefile.lean'}
packages = [entry] + [{**p, 'inherited': True} for p in inner['packages']]
(project / 'lake-manifest.json').write_text(json.dumps(
    {'version': inner['version'], 'packagesDir': '.lake/packages', 'packages': packages, 'name': 'u', 'lakeDir': '.lake'},
    indent=1) + '\n')
MANIFEST
  manifest=$packages/mathlib/lake-manifest.json
fi
python3 - "$manifest" "$packages" "$shared/projects/CompPoly/.lake/packages" <<'PACKAGES'
import json, subprocess, sys
from pathlib import Path
manifest, packages, pinned = map(Path, sys.argv[1:])
packages.mkdir(parents=True, exist_ok=True)
for package in json.loads(manifest.read_text())['packages']:
    if package['type'] == 'path':
        continue
    name = package['name'].strip('«»')
    checkout = packages / name
    subprocess.run(['git', 'init', '-q', checkout], check=True)
    subprocess.run(['git', '-C', checkout, 'fetch', '-q', '--depth=1', (pinned / name).resolve(), package['rev']], check=True)
    subprocess.run(['git', '-C', checkout, 'checkout', '-q', '--detach', 'FETCH_HEAD'], check=True)
    subprocess.run(['git', '-C', checkout, 'remote', 'add', 'origin', package['url']], check=True)
PACKAGES
while read -r ws package path; do
  case "$ws" in ""|"#"*) continue ;; esac
  [ -z "$ws" ] || continue
  mkdir -p "$(dirname "$packages/$package/$path")"
  cp -a "$shared/projects/CompPoly/.lake/packages/$package/$path" "$packages/$package/$path"
done < "$repo/bench/file-build/mathlib-cold/native-inputs.txt"

case $side in
  leap)
    revision=$(git -C "$repo" rev-parse HEAD)
    toolchain=leanprover--lean4---v$(sed 's/.*:v//' "$project/lean-toolchain")
    set_dir=$shared/deps/leap/$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir "$revision")
    mkdir -p "$work/bin" "$work/home/.cache/leap/toolchains" "$work/elan/toolchains/$toolchain" "$work/tmp"
    ln -s "$set_dir" "$work/home/.cache/leap/toolchains/$toolchain"
    cp "$repo/elab/target/measure/leap-elab" "$repo/elab/target/measure/leap-launch" "$work/bin/"
    ln -s leap-elab "$work/bin/leap"
    HOME="$work/home" LEAP_TOOLCHAIN="$set_dir" "$repo/elab/native.sh" "$work/bin/leap-elab" > "$out/native.log" 2>&1
    # The helper programs a release bundles beside its binary (release/build.sh's `bundle-programs`), built with a home of
    # their own, so that the build reads them as a user's first build does and its cache starts empty.
    mkdir -p "$work/bundle-home"
    HOME="$work/bundle-home" LEAP_TOOLCHAIN="$set_dir" "$work/bin/leap-elab" bundle-programs "$work/programs" > "$out/bundle.log" 2>&1
    build=(env -u LEAN_PATH -u LEAP_LEAN_PATH -u LEAN_SRC_PATH -u LEAN_SYSROOT -u LEAP_TOOLCHAIN -u LEAP_BUILD_CACHE
      -u LAKE_OVERRIDE_LEAN -u LEAP_PROFILE_BUILD HOME="$work/home" RUSTUP_HOME="$HOME/.rustup" CARGO_HOME="$HOME/.cargo" ELAN_HOME="$work/elan"
      ELAN= LAKE_NO_CACHE=1 LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR= TMPDIR="$work/tmp"
      PATH="$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin" "$work/bin/leap" build -j 8)
    ;;
  stock)
    revision=$(cat "$project/lean-toolchain")
    build=(env -u LEAN_PATH LEAN_NUM_THREADS=8 LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false LAKE_NO_CACHE=true
      PATH="$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin" "$HOME/.elan/bin/lake" --old --no-cache build)
    ;;
  *) echo "run.sh leap|stock root|user OUT" >&2; exit 2 ;;
esac

counters() { grep -E '^(pgsteal_kswapd|pgsteal_direct|workingset_refault_file) ' /proc/vmstat; }
# The VM's speed around the build (bench/gate/verdict.py scales the wall time by it): calibrate, the seconds a fixed
# single-core workload takes on core 0 (the best of three), before the build and after it; steal, the build's CPU time
# the hypervisor gave other guests (/proc/stat's steal, over all cores: steal, then all ticks).
calibrate() {
  taskset -c 0 python3 -c '
import time
best = None
for _ in range(3):
    t, x = time.perf_counter(), 0
    for i in range(20_000_000):
        x += i * i % 7
    best = min(best or 1e9, time.perf_counter() - t)
print(f"{best:.4f}")'
}
steal() { awk '$1 == "cpu" {print $9, $2 + $3 + $4 + $5 + $6 + $7 + $8 + $9}' /proc/stat; }
calibrated=$(calibrate)
counters > "$work/before"
steal > "$work/steal-before"
sync && echo 3 | sudo -n tee /proc/sys/vm/drop_caches > /dev/null
start=$(date +%s)
status=0
XDG_RUNTIME_DIR=/run/user/$(id -u) PEAK=$out/peak PSS=$out/pss.json SAMPLER=$repo/bench/cgroup-anon-peak.py \
  PEAKPY=$repo/bench/memory-census/peak.py CPUPY=$repo/bench/build-cpu.py CPU=$out/cpu.jsonl LOG=$out/build.out DIR=$project \
  /usr/bin/systemd-run --user --scope -q --collect -p MemoryAccounting=yes bash -c '
    python3 -B "$SAMPLER" "/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)/memory.stat" "$PEAK" & sampler=$!
    python3 -B "$CPUPY" "$CPU" --cpus 0-7 & cpu=$!
    (cd "$DIR" && exec taskset -c 0-7 "$@") > "$LOG" 2>&1 & build=$!
    (if sudo -n true 2>/dev/null; then exec sudo -n python3 -B "$PEAKPY" "$build"; else exec python3 -B "$PEAKPY" "$build"; fi) > "$PSS" & pss=$!
    wait "$build"; status=$?
    kill "$sampler" "$cpu"; wait "$sampler" "$cpu" "$pss" || true
    exit "$status"' _ "${build[@]}" || status=$?
wall=$(( $(date +%s) - start ))
# A write-watch build's reports (LEAP_WRITE_WATCH: a line per lane process and one for the zygote), and each module's
# artifact as the build names it (a content address), for comparing two builds.
find "$project/.lake" -name 'write-watch*.jsonl' -type f -printf '%i %p\n' | sort -u -k1,1 | cut -d' ' -f2- |
  xargs -r cat > "$out/write-watch.jsonl"
if [ -s "$out/write-watch.jsonl" ]; then
  python3 -B "$repo/bench/write-watch-report.py" "$out/write-watch.jsonl" "$work/bin/leap-elab" --strict > "$out/write-watch.txt" || status=$?
else
  rm -f "$out/write-watch.jsonl"
  if [ -n "${LEAP_WRITE_WATCH:-}" ] && [ "$LEAP_WRITE_WATCH" != "off" ]; then
    echo "ERROR: LEAP_WRITE_WATCH=$LEAP_WRITE_WATCH produced no write-watch.jsonl" >&2
    status=2
  fi
fi
[ ! -s "$project/.lake/leap/build/progress.jsonl" ] || cp "$project/.lake/leap/build/progress.jsonl" "$out/progress.jsonl"
counters > "$work/after"
steal > "$work/steal-after"
calibrated="$calibrated $(calibrate)"
python3 - "$out" "$side" "$shape" "$revision" "$mathlib" "$status" "$wall" "$work/before" "$work/after" "$calibrated" \
  "$work/steal-before" "$work/steal-after" "$("$repo/bench/cpu-id.sh")" <<'RESULT'
import json, sys
from pathlib import Path
out, side, shape, revision, mathlib, status, wall, before, after, calibrated, steal_before, steal_after, cpu = sys.argv[1:]
(s0, t0), (s1, t1) = (map(int, Path(p).read_text().split()) for p in (steal_before, steal_after))
out = Path(out)
peak = [int(x) for x in (out / 'peak').read_text().split()]
read = lambda p: {k: int(v) for k, v in (l.split() for l in Path(p).read_text().splitlines())}
a, b = read(before), read(after)
# The kernel's share of the CPU time the machine spent busy, over the build and in its worst minute, and the zygote's
# CPU seconds (bench/build-cpu.py's samples, 5 s apart).
rows = [json.loads(l) for l in (out / 'cpu.jsonl').read_text().splitlines()]
share = lambda rs: round(100 * sum(r['kernel'] for r in rs) / max(1e-9, sum(r['kernel'] + r['user'] for r in rs)), 2)
cpu_summary = {}
if rows:
    zygote = [r for r in rows if 'zygote' in r]
    cpu_summary = {
        'kernelShare': share(rows),
        'kernelShareWorstMinute': max(share(rows[i:i + 12]) for i in range(max(1, len(rows) - 11))),
        'kernelShareWorst15s': max(share(rows[i:i + 3]) for i in range(max(1, len(rows) - 2))),
        'kernelShareWorstSample': max(share([r]) for r in rows),
        'zygoteCpuSeconds': round(zygote[-1]['zygoteUser'] + zygote[-1]['zygoteSystem'], 1) if zygote else None,
        'zygotePeakRss': max((r['zygoteRss'] for r in zygote), default=None),
    }
# A write-watch build: reconcile every dispatched attempt against a terminal lane report, require the zygote report
# when watchZygote is set, and mark any missing report or coverage loss inconclusive.
watch_summary = {}
if (out / 'write-watch.jsonl').exists():
    headers, dispatches, lanes, zygotes, malformed = [], {}, [], [], 0
    for raw in (out / 'write-watch.jsonl').read_text().splitlines():
        if not raw.strip():
            continue
        try:
            rec = json.loads(raw)
        except json.JSONDecodeError:
            malformed += 1
            continue
        kind = rec.get('record')
        if kind == 'header':
            headers.append(rec)
        elif kind == 'dispatch':
            dispatches[rec['attemptId']] = rec
        elif kind == 'report' or 'byPhase' in rec:
            role = rec.get('role', 'zygote' if rec.get('label') == 'zygote' else 'lane')
            (zygotes if role == 'zygote' else lanes).append(rec)
        else:
            malformed += 1
    watch_lane = any(h.get('watchLane', True) for h in headers) if headers else True
    watch_zygote = any(h.get('watchZygote', True) for h in headers) if headers else True
    seen = {r['attemptId'] for r in lanes if 'attemptId' in r}
    missing_attempts = len([aid for aid in dispatches if aid not in seen]) if watch_lane else 0
    coverage_lost = sum(1 for r in (lanes + zygotes)
                        if r.get('coverageLost') or r.get('overflowUnprotects', 0) > 0
                        or r.get('faultsDropped', 0) > 0 or r.get('rearmOverflow')
                        or r.get('totalFaults', 0) > r.get('recorded', 0))
    inconclusive = bool(malformed or missing_attempts or (watch_zygote and not zygotes) or coverage_lost
                        or (not headers and not dispatches))
    watch_summary = {'writeWatch': {
        'dispatchedAttempts': len(dispatches), 'lanes': len(lanes),
        'missingAttempts': missing_attempts, 'zygoteReports': len(zygotes),
        'coverageLost': coverage_lost, 'malformed': malformed, 'inconclusive': inconclusive,
        'laneSetupWrites': sum(r['byPhase'][0] for r in lanes),
        'laneModuleWrites': sum(sum(r['byPhase'][1:]) for r in lanes),
        'laneTotalWrites': sum(r['totalFaults'] for r in lanes),
        'lanesWritingInModule': sum(1 for r in lanes if sum(r['byPhase'][1:])),
        'zygoteWrites': sum(r['totalFaults'] for r in zygotes)}}
(out / 'result.json').write_text(json.dumps({**cpu_summary, **watch_summary,
    'side': side, 'shape': shape, 'revision': revision, 'mathlib': mathlib, 'exit': int(status), 'wallSeconds': int(wall),
    'peakCgroup': peak[0], 'peakCgroupPrivate': peak[6], 'peakCgroupShmem': peak[7], 'peakCgroupMapped': peak[8],
    'peakPss': json.loads((out / 'pss.json').read_text())['peakPss'],
    'machine': {'cpu': cpu, 'cores': len([l for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('processor')])},
    'reclaimPages': {k: b[k] - a[k] for k in a},
    'calibrationSeconds': [float(c) for c in calibrated.split()],
    'stealPercent': round(100 * (s1 - s0) / max(1, t1 - t0), 2),
}, indent=1) + '\n')
print((out / 'result.json').read_text())
RESULT
exit "$status"
