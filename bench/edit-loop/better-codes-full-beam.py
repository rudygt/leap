#!/usr/bin/env python3
r"""Build a cold Better Codes target with one Beam owner and prebuilt external packages.

Example (the workspace must be a private checkout with an empty root build):
  python3 better-codes-full-beam.py --workspace /path/to/proximity-prize \
      --target ProximityPrize.SubmissionBinaryLower.Solution --log-dir /path/to/new-run

Each local module receives a sync followed by a close-save. Lake checks the final target with
--no-build. Module replies, diagnostics, accepted checkpoints and wall times
are retained even if a later module fails. An optional stock Lake build log
prioritizes modules on the longest measured dependency path.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "ports/lean-4.37-rc1"))
from iterate import checkpoint_artifacts, lake_source_hash
from memory_budget import memory_sample, worker_plan


REVISION = "b5305f3129ed90875c37d00f13c4e3bde6b3f581"
LEAN_REVISION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
LOCAL = re.compile(r"ProximityPrize(?:\.\w+)*")


def module_path(name, suffix):
    return Path(*name.split(".")).with_suffix(suffix)


def imports(source):
    """Read the pinned project's single-line imports, ignoring nested Lean comments."""
    depth = 0
    with source.open(encoding="utf-8") as stream:
        for line in stream:
            visible = []
            for piece in re.split(r"(/-|-/|--)", line):
                if piece == "/-":
                    depth += 1
                elif depth and piece == "-/":
                    depth -= 1
                elif not depth:
                    if piece == "--":
                        break
                    visible.append(piece)
            text = "".join(visible).strip()
            if not text or text in ("prelude", "module"):
                continue
            if not re.match(r"^(?:(?:public|private|meta)\s+)*import\b", text):
                return
            match = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", text)
            if not match:
                raise ValueError(f"unsupported import in {source}: {text}")
            yield match[1]


def source_graph(project, target):
    graph, external = {}, set()
    visiting = set()

    def visit(name):
        if name in graph:
            return
        if name in visiting:
            raise ValueError(f"import cycle at {name}")
        visiting.add(name)
        deps = []
        for dep in imports(project / module_path(name, ".lean")):
            if LOCAL.fullmatch(dep):
                deps.append(dep)
                visit(dep)
            else:
                external.add(dep)
        graph[name] = deps
        visiting.remove(name)

    if not LOCAL.fullmatch(target):
        raise ValueError(f"expected a ProximityPrize module name, got {target}")
    visit(target)
    return graph, external


def check_workspace(project, external):
    def git(cwd, *args):
        return subprocess.check_output(["git", *args], cwd=cwd, text=True).strip()

    if git(project, "rev-parse", "HEAD") != REVISION or git(project, "status", "--porcelain"):
        raise ValueError(f"expected a clean private checkout of {REVISION}")
    if (project / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError(f"expected {TOOLCHAIN}")
    lean = Path(subprocess.check_output(["elan", "which", "lean"], cwd=project, text=True).strip())
    if LEAN_REVISION not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError(f"expected compiler commit {LEAN_REVISION}")
    lib = project / ".lake/build/lib/lean"
    if any(lib.rglob("*.olean")):
        raise ValueError(f"expected a cold root package; found .olean files under {lib}")
    external_libs = [lean.parent.parent / "lib/lean"]
    manifest = json.loads((project / "lake-manifest.json").read_bytes())
    for pkg in manifest["packages"]:
        directory = project / manifest["packagesDir"] / pkg["name"]
        if pkg["type"] == "git" and git(directory, "rev-parse", "HEAD") != pkg["rev"]:
            raise ValueError(f"dependency {pkg['name']} differs from its manifest revision")
        external_libs.append(directory / ".lake/build/lib/lean")
    for name in sorted(external):
        rel = module_path(name, ".olean")
        if not any((base / rel).is_file() for base in external_libs):
            raise ValueError(f"prebuild external dependency {name} before benchmarking")
    return lean.parent


def priorities(graph, stock_log):
    durations = dict.fromkeys(graph, 1.0)
    if stock_log:
        with stock_log.open() as stream:
            for line in stream:
                m = re.search(r"Built ([\w.]+) \(([\d.]+)(ms|s)\)", line)
                if m and m[1] in graph:
                    durations[m[1]] = float(m[2]) / (1000 if m[3] == "ms" else 1)
    costs = dict.fromkeys(graph, 0.0)
    for name in reversed(graph):
        costs[name] += durations[name]
        for dep in graph[name]:
            costs[dep] = max(costs[dep], costs[name])
    return costs


def build_module(project, module_logs, beam, env, name, deps, direct):
    source = module_path(name, ".lean")
    olean = project / ".lake/build/lib/lean" / source.with_suffix(".olean")
    if olean.exists():
        raise ValueError(f"{name} already has an artifact before its first close-save")
    digest = lake_source_hash((project / source).read_bytes())

    def request(action):
        reply_path = module_logs / f"{name}.{action}.json"
        start = time.monotonic()
        with reply_path.open("wb") as reply, reply_path.with_suffix(".stderr").open("wb") as err:
            process = subprocess.run([*beam, action, str(source)], cwd=project, env=env,
                                     stdout=reply, stderr=err, timeout=3600)
        elapsed = time.monotonic() - start
        if process.returncode:
            raise ValueError(f"{name}: {action} exited {process.returncode}; see {reply_path} and its .stderr")
        message = json.loads(reply_path.read_bytes())
        if message.get("ok") is not True or Path(message["result"]["workspace"]["root"]).resolve() != project:
            raise ValueError(f"{name}: unsuccessful or mismatched {action} response in {reply_path}")
        return message["result"], elapsed

    def ready(document):
        return (document["path"] == str(source) and document["readiness"]["save_ready"] is True
                and document["diagnostics"]["counts"]["error"] == 0)

    sync_seconds = None
    if not direct:
        document, sync_seconds = request("sync")
        if not ready(document):
            raise ValueError(f"{name}: sync reported errors or was not ready to save")
        if olean.exists():
            raise ValueError(f"{name}: .olean appeared during sync, before close-save")
    answer, save_seconds = request("close-save")
    saved = answer["saved"]
    sync = saved["sync"]
    if not direct and saved["version"] != document["version"]:
        raise ValueError(f"{name}: close-save checkpoint version differs from the synced document version")
    if (answer["closed"] is not True or saved["module"] != name or saved["path"] != str(source)
            or not ready(sync) or sync["version"] != saved["version"]
            or (project / saved["olean"]).resolve() != olean.resolve()):
        raise ValueError(f"unexpected close-save result for {name}")
    trace = json.loads((project / saved["trace"]).read_bytes())
    if (saved["source_hash"] != digest or lake_source_hash((project / source).read_bytes()) != digest
            or [str(project / source), digest] not in trace["inputs"]):
        raise ValueError(f"source and checkpoint trace differ for {name}")
    checkpoint_artifacts(saved, trace["outputs"], project)
    trace_imports = dict(dict(trace["inputs"])["deps"]).get("imports", [])
    local_deps = [key.split(":")[0] for key, _ in trace_imports
                  if key.endswith(":importAllArts") and LOCAL.fullmatch(key.split(":")[0])]
    if local_deps != deps or any(".> LEAN_PATH=" in row.get("message", "") for row in trace.get("log", [])):
        raise ValueError(f"unexpected imports or stock compile invocation in the checkpoint trace for {name}")
    return {"module": name, "seconds": round((sync_seconds or 0) + save_seconds, 3),
            "sync_seconds": round(sync_seconds, 3) if sync_seconds is not None else None,
            "close_save_seconds": round(save_seconds, 3), "source_hash": digest, "olean_bytes": olean.stat().st_size}


def wait_for_owner(owner, log, project):
    deadline = time.monotonic() + 60
    with log.open() as stream:
        while time.monotonic() < deadline and owner.poll() is None:
            for line in stream:
                if line.startswith("{"):
                    message = json.loads(line)
                    result = message.get("result", {})
                    if (message.get("ok") and result.get("state") == "running"
                            and Path(result["workspace"]["root"]).resolve() == project):
                        return
            time.sleep(0.1)
    raise RuntimeError(f"Beam owner did not start; see {log}")


def stop_owner(owner, beam, project, env, log_dir):
    if owner.poll() is None:
        try:
            with (log_dir / "stop.log").open("wb") as log:
                subprocess.run([*beam, "stop"], cwd=project, env=env, stdout=log,
                               stderr=subprocess.STDOUT, timeout=30, check=True)
            owner.wait(timeout=30)
        finally:
            if owner.poll() is None:
                os.killpg(owner.pid, signal.SIGKILL)
                owner.wait()


def benchmark(args, project, logs):
    graph, external = source_graph(project, args.target)
    tools = check_workspace(project, external)
    costs = priorities(graph, args.stock_log)
    logs.mkdir(parents=True, exist_ok=False)
    module_logs = logs / "modules"
    module_logs.mkdir()
    (logs / "graph.json").write_text(json.dumps(graph, indent=2) + "\n")
    env = {**os.environ, "PATH": str(tools) + os.pathsep + os.environ["PATH"],
           "LEAN_NUM_THREADS": str(args.jobs), "LAKE_ARTIFACT_CACHE": "false"}
    start = time.monotonic()
    active = {}
    status = {"state": "starting", "workspace": str(project), "revision": REVISION, "toolchain": TOOLCHAIN,
              "target": args.target, "total": len(graph), "completed": 0, "jobs": args.jobs,
              "direct_close_save": args.direct_close_save, "started_unix": time.time()}

    def publish():
        status.update(elapsed_seconds=round(time.monotonic() - start, 3), active=list(active.values()))
        temp = logs / "status.tmp"
        temp.write_text(json.dumps(status, indent=2) + "\n")
        temp.replace(logs / "status.json")

    publish()
    try:
        with tempfile.TemporaryDirectory(prefix="beam-", dir=args.session_parent) as session:
            beam = [str(tools / "lean-beam"), "--root", str(project), "--session-dir", str(Path(session).resolve())]
            with (logs / "owner.log").open("wb") as output:
                owner = subprocess.Popen([*beam, "serve"], cwd=project, env=env, stdout=output,
                                         stderr=subprocess.STDOUT, start_new_session=True)
            pool = ThreadPoolExecutor(args.jobs)
            try:
                wait_for_owner(owner, logs / "owner.log", project)
                status.update(state="building", owner_startup_seconds=round(time.monotonic() - start, 3))
                queue = TopologicalSorter(graph)
                queue.prepare()
                ready = set()
                with (logs / "checkpoints.jsonl").open("w") as events:
                    while queue.is_active():
                        ready.update(queue.get_ready())
                        workers = worker_plan(None, args.jobs, memory_sample())["workers"]
                        for name in sorted(ready, key=lambda n: (-costs[n], n))[:max(0, workers - len(active))]:
                            ready.remove(name)
                            future = pool.submit(build_module, project, module_logs, beam, env, name,
                                                 graph[name], args.direct_close_save)
                            active[future] = name
                        publish()
                        if owner.poll() is not None or not active:
                            raise RuntimeError("Beam owner exited or no local module can advance")
                        finished, _ = wait(active, timeout=15, return_when=FIRST_COMPLETED)
                        for future in finished:
                            name = active[future]
                            row = future.result()
                            events.write(json.dumps(row) + "\n")
                            events.flush()
                            del active[future]
                            queue.done(name)
                            status["completed"] += 1
                status.update(state="checking", checkpoint_wall_seconds=round(time.monotonic() - start, 3))
                publish()
            finally:
                try:
                    stop_owner(owner, beam, project, env, logs)
                finally:
                    pool.shutdown(wait=True, cancel_futures=True)
                status["owner_exit"] = owner.returncode
            if owner.returncode:
                raise RuntimeError(f"Beam owner exited {owner.returncode}; see {logs / 'owner.log'}")
        lib = project / ".lake/build/lib/lean"
        if {p.relative_to(lib) for p in lib.rglob("*.olean")} != {module_path(n, ".olean") for n in graph}:
            raise ValueError("the final root package artifact set differs from the source graph")
        command = [tools / "lake", "--no-build", "build", "+" + args.target + ":olean"]
        started = time.monotonic()
        with (logs / "lake-fresh.log").open("wb") as log:
            fresh = subprocess.run(command, cwd=project, env=env, stdout=log, stderr=subprocess.STDOUT)
        status.update(stock_fresh_exit=fresh.returncode, stock_fresh_seconds=round(time.monotonic() - started, 3))
        if fresh.returncode:
            raise ValueError(f"Lake rejected the built target as stale; see {logs / 'lake-fresh.log'}")
        status["state"] = "complete"
    except BaseException as error:
        status.update(state="failed", error=f"{type(error).__name__}: {error}")
        raise
    finally:
        publish()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--workspace", type=Path, required=True, help="cold checkout with built dependency packages")
    parser.add_argument("--target", required=True, help="root-package module name")
    parser.add_argument("--log-dir", type=Path, required=True, help="new directory for this run")
    parser.add_argument("--jobs", type=int, default=4, help="thread setting and upper bound on concurrent close-saves")
    parser.add_argument("--stock-log", type=Path, help="use the module durations from this stock build for scheduling")
    parser.add_argument("--direct-close-save", action="store_true",
                        help="reproduce the pilot by omitting the per-module warm sync")
    parser.add_argument("--session-parent", type=Path, help="short existing directory for the temporary Beam socket")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    project, logs = args.workspace.resolve(), args.log_dir.resolve()
    try:
        with (project / ".lake" / "better-codes-full-beam.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            benchmark(args, project, logs)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        parser.exit(1, f"{error}\n")
    print(logs / "status.json")


if __name__ == "__main__":
    main()
