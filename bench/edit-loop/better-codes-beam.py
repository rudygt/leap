#!/usr/bin/env python3
"""Compare Beam checkpoints with Lake builds on a prebuilt, disposable Better Codes checkout."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


REVISION = "b5305f3129ed90875c37d00f13c4e3bde6b3f581"
MODULE = Path("ProximityPrize/SubmissionBinaryLower/P64C7ProfileArithmetic")
FILE = MODULE.with_suffix(".lean")
TARGET = "+" + ".".join(MODULE.parts) + ":olean"
TACTIC = "  nlinarith only [hcount, hS₁, hs, hh1, hh2]"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def benchmark(project, scratch, repeats):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=project)

    require(git("rev-parse", "HEAD").decode().strip() == REVISION, f"expected revision {REVISION}")
    for path in (FILE, "lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        require((project / path).read_bytes() == git("show", f"HEAD:{path}"), f"expected pristine {path}")
    source = project / FILE
    original = source.read_text(encoding="utf-8")
    require(original.count(TACTIC) == 1, "expected one matching proof edit")
    texts = {"original": original, "edit": original.replace(TACTIC, f"  exact id (by {TACTIC.strip()})"),
             "invalid": original.replace(TACTIC, "  exact True.intro")}

    lean = Path(subprocess.check_output(["elan", "which", "lean"], cwd=project, text=True).strip())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, f"unexpected compiler: {version}")
    env = {**os.environ, "PATH": str(lean.parent) + os.pathsep + os.environ["PATH"], "LEAN_NUM_THREADS": "2"}
    lake = [str(lean.with_name("lake"))]
    session = scratch / "session"
    session.mkdir(mode=0o700)
    beam = [str(lean.with_name("lean-beam")), "--root", str(project), "--session-dir", str(session)]
    lib = project / ".lake/build/lib/lean" / MODULE
    ir = project / ".lake/build/ir" / MODULE
    artifacts = {"olean": lib.with_suffix(".olean"), "ilean": lib.with_suffix(".ilean"),
                 "trace": lib.with_suffix(".trace"), "c": ir.with_suffix(".c")}
    require(all(p.is_file() for p in artifacts.values()), f"prebuild {TARGET} before running")

    def target_files():
        return [source, *lib.parent.glob(lib.name + ".*"), *ir.parent.glob(ir.name + ".*")]

    def fingerprints():
        return {ext: hashlib.sha256(p.read_bytes()).hexdigest() for ext, p in artifacts.items()}

    backups = {}
    for path in target_files():
        require(path.resolve() == path and path.stat().st_nlink == 1, f"expected a private target file: {path}")
        backups[path] = scratch / f"backup-{len(backups)}"
        shutil.copy2(path, backups[path])
    report = {"revision": REVISION, "module": ".".join(MODULE.parts), "compiler": version, "threads": 2, "runs": []}

    def invoke(action, variant, command):
        start = time.perf_counter()
        result = subprocess.run(command, cwd=project, env=env, capture_output=True, text=True)
        row = {"action": action, "variant": variant, "seconds": round(time.perf_counter() - start, 4),
               "exit_code": result.returncode}
        report["runs"].append(row)
        print(f"{action} {variant}: {row['seconds']:.3f} s (exit {result.returncode})", file=sys.stderr, flush=True)
        if action in ("sync", "save"):
            response = json.loads(result.stdout)
            row["ok"] = response["ok"]
            body = response.get("result") if row["ok"] else response["error"].get("data")
            sync = body.get("sync", body)
            row["error_count"] = sync["diagnostics"]["counts"]["error"]
            row["save_ready"] = sync["readiness"]["save_ready"]
            if variant == "invalid":
                require(row["error_count"] > 0 and not row["save_ready"] and "Type mismatch" in result.stderr + result.stdout,
                        "expected the invalid edit to report a type mismatch")
                require((row["ok"], result.returncode) == ((True, 0) if action == "sync" else (False, 1)),
                        "unexpected Beam verdict for the invalid proof")
            else:
                require(row["ok"] and result.returncode == 0 and row["error_count"] == 0 and row["save_ready"],
                        f"{action} failed: {result.stderr[-1500:]}")
                if action == "save":
                    for ext, path in artifacts.items():
                        require(Path(body[ext]).resolve() == path, f"unexpected checkpoint path for {ext}")
        else:
            require(result.returncode == 0, f"{action} failed: {(result.stderr + result.stdout)[-1500:]}")
            if action == "lake-build":
                require(f"Built {report['module']}" in result.stdout + result.stderr,
                        "Lake completed without reporting a rebuild of the edited module")
        row["artifacts"] = fingerprints()
        return row["artifacts"]

    def write(variant):
        source.write_text(texts[variant], encoding="utf-8")

    def checkpoint(variant):
        write(variant)
        hashes = invoke("save", variant, [*beam, "save", str(FILE)])
        for ext in ("olean", "ilean"):
            require(hashes[ext] == references[variant][ext], f"Beam and Lake {ext} differ for {variant}")
        after = invoke("lake-no-build", variant, [*lake, "--no-build", "build", TARGET])
        require(after == hashes, "Lake changed a checkpoint while checking freshness")

    def run_session():
        # Wait until this isolated owner can accept document requests.
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline and server.poll() is None:
            probe = subprocess.run([*beam, "sync", str(FILE)], cwd=project, env=env, capture_output=True)
            if probe.returncode == 0 and json.loads(probe.stdout).get("ok"):
                break
            time.sleep(0.1)
        else:
            details = (scratch / "server.log").read_text(errors="replace")[-1200:]
            raise ValueError(f"private Beam session failed to initialize: {details}")
        for _ in range(repeats):
            for variant in ("edit", "original"):
                write(variant)
                hashes = invoke("sync", variant, [*beam, "sync", str(FILE)])
                require(hashes == references["original"], "sync changed a build artifact")
        for _ in range(repeats):
            checkpoint("edit")
            checkpoint("original")
        write("invalid")
        before = (fingerprints(), [p.stat().st_mtime_ns for p in artifacts.values()])
        for action in ("sync", "save"):
            invoke(action, "invalid", [*beam, action, str(FILE)])
            after = (fingerprints(), [p.stat().st_mtime_ns for p in artifacts.values()])
            require(after == before, f"invalid {action} modified an artifact")
        checkpoint("edit")

    references = {}
    try:
        invoke("lake-no-build", "initial", [*lake, "--no-build", "build", TARGET])
        for _ in range(repeats):
            for variant in ("edit", "original"):
                write(variant)
                references[variant] = invoke("lake-build", variant, [*lake, "build", TARGET])
        require(references["edit"]["olean"] != references["original"]["olean"], "edit did not change the .olean")
        with (scratch / "server.log").open("wb") as log:
            server = subprocess.Popen([*beam, "serve"], cwd=project, env=env, stdout=log, stderr=subprocess.STDOUT)
            try:
                run_session()
            finally:
                if server.poll() is None:
                    try:
                        subprocess.run([*beam, "stop"], cwd=project, env=env, capture_output=True, timeout=10)
                        server.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        server.kill()
                        server.wait()
    finally:
        for path in target_files():
            if path not in backups:
                path.unlink()
        for path, backup in backups.items():
            shutil.copy2(backup, path)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--disposable-checkout", type=Path, required=True,
                        help="prebuilt private project whose target source and build products may be temporarily edited")
    parser.add_argument("--repeats", type=int, default=1, help="number of edit/revert cycles for each route")
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    try:
        # A short absolute socket path fits the macOS UNIX-domain path limit.
        with tempfile.TemporaryDirectory(prefix="beam-", dir="/tmp") as temp:
            report = benchmark(args.disposable_checkout.resolve(), Path(temp).resolve(), args.repeats)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
