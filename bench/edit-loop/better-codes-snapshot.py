#!/usr/bin/env python3
"""Time stock Lean snapshot builds on a prebuilt Better Codes checkout. Emit JSON on stdout."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import time


REVISION = "b5305f3129ed90875c37d00f13c4e3bde6b3f581"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MODULE = Path("ProximityPrize/SubmissionBinaryLower/P64SubstitutionVanish")
ORIGINAL_PROOF = """  apply triEval_eq_zero_of_many_shift_vanishing Q z P ω A yZ m DX
    hvan hmatch (triEval_natDegree_le_of_weighted_X_cap Q z P k DX hP hcap) hmany"""
EDITED_PROOF = ORIGINAL_PROOF.replace("  apply ", "  have hv := ") + "\n  exact Eq.trans hv rfl"


def build_config(checkout):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=checkout)

    if git("rev-parse", "HEAD").decode().strip() != REVISION:
        raise ValueError(f"expected Better Codes revision {REVISION}")
    source = MODULE.with_suffix(".lean")
    for path in [source, "lake-manifest.json", "lean-toolchain", "lakefile.toml"]:
        if (checkout / path).read_bytes() != git("show", f"HEAD:{path}"):
            raise ValueError(f"expected pristine {path}")

    lib = checkout / ".lake/build/lib/lean" / MODULE
    ir = checkout / ".lake/build/ir" / MODULE
    trace = json.loads(lib.with_suffix(".trace").read_bytes())
    # The target trace records Lake's actual compiler, package search path and flags.
    line = next((entry["message"] for entry in trace["log"]
                 if entry["message"].startswith(".> LEAN_PATH=")), None)
    if line is None:
        raise ValueError(f"no compiler invocation in {lib.with_suffix('.trace')}")
    _, lean_path, binary, *args = shlex.split(line)
    setup = ir.with_suffix(".setup.json")
    expected = [checkout / source, "-o", lib.with_suffix(".olean"), "-i", lib.with_suffix(".ilean"),
                "-c", ir.with_suffix(".c"), "--setup", setup, "--json"]
    if args != [str(arg) for arg in expected]:
        raise ValueError("unexpected compiler flags or stale build paths; rebuild the pinned target in place")
    if not lib.with_suffix(".olean").is_file() or not setup.is_file():
        raise ValueError("build ProximityPrize.SubmissionBinaryLower.P64SubstitutionVanish first")
    pinned_binary = subprocess.check_output(["elan", "which", "lean"], cwd=checkout, text=True).strip()
    if Path(binary).resolve() != Path(pinned_binary).resolve():
        raise ValueError("the build trace used a different compiler from the pinned toolchain")
    version = subprocess.check_output([pinned_binary, "--version"], text=True).strip()
    if "version 4.36.0," not in version or LEAN_COMMIT not in version:
        raise ValueError(f"unexpected compiler: {version}")
    return pinned_binary, lean_path.removeprefix("LEAN_PATH="), setup, version


def benchmark(checkout, work, repeats):
    binary, lean_path, setup, version = build_config(checkout)
    source = work / MODULE.with_suffix(".lean")
    source.parent.mkdir(parents=True)
    original = (checkout / MODULE.with_suffix(".lean")).read_text(encoding="utf-8")
    if original.count(ORIGINAL_PROOF) != 1:
        raise ValueError("expected one matching final proof")
    corrected = original.replace(ORIGINAL_PROOF, EDITED_PROOF)
    invalid = original.replace(ORIGINAL_PROOF, EDITED_PROOF.replace("exact Eq.trans hv rfl", "exact hmany"))

    out = work / "out"
    out.mkdir()
    outputs = {ext: out / f"{MODULE.name}.{ext}" for ext in ("olean", "ilean", "c")}
    command = [binary, "-j1", str(source), "-o", str(outputs["olean"]), "-i", str(outputs["ilean"]),
               "-c", str(outputs["c"]), "--setup", str(setup), "--json"]
    env = {**os.environ, "LEAN_PATH": lean_path, "LEAN_NUM_THREADS": "1"}
    snapshot = work / "saved.snap"
    report = {"revision": REVISION, "module": ".".join(MODULE.parts), "compiler": version,
              "setup_sha256": hashlib.sha256(setup.read_bytes()).hexdigest(), "command": command, "runs": []}

    def run(stage, mode):
        for path in outputs.values():
            path.unlink(missing_ok=True)
        flags = [] if mode == "plain" else [f"--incr-{mode}={snapshot}"]
        start = time.perf_counter()
        process = subprocess.run(command + flags, cwd=work, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
        elapsed = time.perf_counter() - start
        artifacts = {}
        for ext, path in outputs.items():
            if path.exists():
                data = path.read_bytes()
                artifacts[ext] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
        result = {"stage": stage, "mode": mode, "seconds": round(elapsed, 4),
                  "exit_code": process.returncode, "artifacts": artifacts}
        report["runs"].append(result)
        print(f"{stage} {mode}: {elapsed:.3f} s (exit {process.returncode})", file=sys.stderr, flush=True)
        if stage == "invalid":
            errors = []
            for line in process.stdout.splitlines():
                if line.startswith("{"):
                    msg = json.loads(line)
                    if msg.get("severity") == "error":
                        errors.append({field: msg[field] for field in ("pos", "endPos", "data")})
            if process.returncode != 1 or artifacts or len(errors) != 1 or "Type mismatch\n  hmany" not in errors[0]["data"]:
                raise ValueError(f"expected the edited proof to fail with a type mismatch:\n{process.stdout}")
            result["errors"] = errors
        elif process.returncode or artifacts.keys() != outputs.keys():
            raise ValueError(f"missing successful build for {stage}/{mode}:\n{process.stdout}")
        return result

    source.write_text(original, encoding="utf-8")
    baseline = run("original", "plain")
    saved = run("original", "save")
    if saved["artifacts"]["olean"] != baseline["artifacts"]["olean"]:
        raise ValueError("saving a snapshot changed the original .olean")
    report["snapshot_bytes"] = {path.name: path.stat().st_size
                                for path in (snapshot, snapshot.with_suffix(".snap.deps"))}
    source.write_text(corrected, encoding="utf-8")
    for i in range(repeats):
        for mode in (("load", "plain") if i % 2 == 0 else ("plain", "load")):
            run(f"edit-{i + 1}", mode)
    source.write_text(invalid, encoding="utf-8")
    invalid_load = run("invalid", "load")
    invalid_plain = run("invalid", "plain")
    if invalid_load["errors"] != invalid_plain["errors"]:
        raise ValueError("diagnostics differed between snapshot and plain builds")
    source.write_text(corrected, encoding="utf-8")
    run("repair", "plain")
    run("repair", "load")
    edited = {row["artifacts"]["olean"]["sha256"] for row in report["runs"]
              if row["stage"].startswith("edit-") or row["stage"] == "repair"}
    if len(edited) != 1 or baseline["artifacts"]["olean"]["sha256"] in edited:
        raise ValueError("expected one byte-identical edited .olean distinct from the original")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="prebuilt Better Codes checkout at b5305f3")
    parser.add_argument("--repeats", type=int, default=3, help="paired edited builds before invalid/repair controls")
    args = parser.parse_args()
    checkout = args.checkout.resolve()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    if Path(tempfile.gettempdir()).resolve().is_relative_to(checkout):
        parser.error("set TMPDIR to a directory outside the checkout")
    try:
        with tempfile.TemporaryDirectory(prefix="better-codes-snapshot-") as work:
            report = benchmark(checkout, Path(work).resolve(), args.repeats)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
