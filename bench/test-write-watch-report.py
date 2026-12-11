#!/usr/bin/env python3
"""Regression tests for bench/write-watch-report.py (Astra M1 findings 1 & 2)."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

REPORT = Path(__file__).resolve().parent / "write-watch-report.py"


def run_report(lines, extra=None, expected_modules=None):
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "watch.jsonl"
        p.write_text("\n".join(json.dumps(x) for x in lines) + "\n")
        cmd = [sys.executable, "-B", str(REPORT), str(p), "/nonexistent-bin", "5", "--strict"]
        if expected_modules is not None:
            em = Path(d) / "status.jsonl"
            em.write_text("\n".join(json.dumps(x) for x in expected_modules) + "\n")
            cmd += ["--expected-modules", str(em)]
        if extra:
            cmd += extra
        return subprocess.run(cmd, text=True, capture_output=True)


def header():
    return {"record": "header", "watchLane": True, "watchZygote": True}


def dispatch(aid, mod):
    return {"record": "dispatch", "attemptId": aid, "module": mod}


def lane_report(aid, mod, setup_writes=0, mod_writes=0, kind="anon", coverage_lost=False):
    stacks = []
    if setup_writes:
        stacks.append({"kind": kind, "phase": 0, "count": setup_writes, "frames": ["+0x100"]})
    if mod_writes:
        stacks.append({"kind": kind, "phase": 1, "count": mod_writes, "frames": ["+0x200"]})
    tot = setup_writes + mod_writes
    return {
        "record": "report",
        "role": "lane",
        "attemptId": aid,
        "label": mod,
        "byPhase": [setup_writes, mod_writes, 0, 0],
        "totalFaults": tot,
        "recorded": tot,
        "coverageLost": coverage_lost,
        "stacks": stacks,
    }


def zygote_report(writes=0, kind="anon"):
    stacks = [{"kind": kind, "phase": 1, "count": writes, "frames": ["+0x300"]}] if writes else []
    return {
        "record": "report",
        "role": "zygote",
        "label": "zygote",
        "byPhase": [0, writes, 0, 0],
        "totalFaults": writes,
        "recorded": writes,
        "coverageLost": False,
        "stacks": stacks,
    }


def main():
    # 1. Clean complete run with 0 writes passes --strict --zero --zero-non-dso.
    r = run_report(
        [header(), dispatch(1, "Foo"), lane_report(1, "Foo"), zygote_report()],
        extra=["--zero", "--zero-non-dso"],
        expected_modules=[{"module": "Foo", "status": "built"}],
    )
    assert r.returncode == 0, f"clean run failed: {r.returncode}\n{r.stdout}\n{r.stderr}"

    # 2. One setup write fails --zero and --zero-non-dso with exit 3 (Astra 1).
    for flag in ("--zero", "--zero-non-dso"):
        r = run_report(
            [header(), dispatch(1, "Foo"), lane_report(1, "Foo", setup_writes=1), zygote_report()],
            extra=[flag],
        )
        assert r.returncode == 3, f"setup write must fail {flag} with 3, got {r.returncode}"

    # 3. DSO-only write passes --zero-non-dso but fails --zero.
    r = run_report(
        [header(), dispatch(1, "Foo"), lane_report(1, "Foo", setup_writes=1, kind="dso"), zygote_report()],
        extra=["--zero-non-dso"],
    )
    assert r.returncode == 0, f"dso-only write should pass --zero-non-dso, got {r.returncode}"
    r = run_report(
        [header(), dispatch(1, "Foo"), lane_report(1, "Foo", setup_writes=1, kind="dso"), zygote_report()],
        extra=["--zero"],
    )
    assert r.returncode == 3, f"dso-only write must fail --zero, got {r.returncode}"

    # 4. Zero dispatched lanes fails --strict with exit 2 (Astra 2).
    r = run_report([header(), zygote_report()])
    assert r.returncode == 2, f"zero-lane run must fail with 2, got {r.returncode}"

    # 5. Duplicate dispatch IDs fail --strict with exit 2 (Astra 2).
    r = run_report([header(), dispatch(1, "Foo"), dispatch(1, "Bar"), lane_report(1, "Foo"), zygote_report()])
    assert r.returncode == 2, f"duplicate dispatch ID must fail with 2, got {r.returncode}"

    # 6. Missing terminal lane report fails --strict with exit 2.
    r = run_report([header(), dispatch(1, "Foo"), zygote_report()])
    assert r.returncode == 2, f"missing terminal report must fail with 2, got {r.returncode}"

    # 7. Label mismatch fails --strict with exit 2.
    r = run_report([header(), dispatch(1, "Foo"), lane_report(1, "Bar"), zygote_report()])
    assert r.returncode == 2, f"label mismatch must fail with 2, got {r.returncode}"

    # 8. Missing zygote report fails --strict with exit 2.
    r = run_report([header(), dispatch(1, "Foo"), lane_report(1, "Foo")])
    assert r.returncode == 2, f"missing zygote must fail with 2, got {r.returncode}"

    # 9. Missing expected module fails --strict with exit 2.
    r = run_report(
        [header(), dispatch(1, "Foo"), lane_report(1, "Foo"), zygote_report()],
        expected_modules=[{"module": "Foo", "status": "built"}, {"module": "Bar", "status": "built"}],
    )
    assert r.returncode == 2, f"missing expected module must fail with 2, got {r.returncode}"

    # 10. Coverage loss fails --strict with exit 2.
    r = run_report([header(), dispatch(1, "Foo"), lane_report(1, "Foo", coverage_lost=True), zygote_report()])
    assert r.returncode == 2, f"coverageLost must fail with 2, got {r.returncode}"

    # 11. Unexpected EFAULT invalidates coverage (exit 2).
    ef = lane_report(1, "Foo")
    ef["unexpectedEfaults"] = 1
    r = run_report([header(), dispatch(1, "Foo"), ef, zygote_report()])
    assert r.returncode == 2, f"unexpectedEfaults must fail with 2, got {r.returncode}"

    # 12. Helper forks reconcile with dispatch IDs; missing helper report fails with 2.
    helper_ok = lane_report(2, "helper:simp-restage-1")
    helper_ok["role"] = "helper"
    r = run_report(
        [header(), dispatch(1, "Foo"), dispatch(2, "helper:simp-restage-1"), lane_report(1, "Foo"), helper_ok, zygote_report()],
        extra=["--zero", "--zero-non-dso"],
        expected_modules=[{"module": "Foo", "status": "built"}],
    )
    assert r.returncode == 0, f"helper reconciliation failed: {r.returncode}\n{r.stdout}\n{r.stderr}"
    r = run_report(
        [header(), dispatch(1, "Foo"), dispatch(2, "helper:simp-restage-1"), lane_report(1, "Foo"), zygote_report()],
        extra=["--zero"],
    )
    assert r.returncode == 2, f"missing helper report must fail with 2, got {r.returncode}"

    print("test-write-watch-report.py: all 12 cases passed")


if __name__ == "__main__":
    main()
