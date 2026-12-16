"""Inspect qualified contract declarations in a Boat build's Lean environment."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*")


def run_lean(script, variables=None):
    result = subprocess.run(
        ["lake", "env", "lean", "-DmaxHeartbeats=20000", str(HERE / script)], cwd=HERE.parent, text=True,
        stdout=subprocess.PIPE, env={**os.environ, **(variables or {})},
    )
    if result.returncode:
        for line in result.stdout.splitlines():
            if not line.startswith("TRACE\t"):
                print(line, file=sys.stderr)
        result.check_returncode()
    return result.stdout


def inspect_declarations(modules, names):
    if any(not MODULE.fullmatch(name) for name in modules):
        raise ValueError("invalid module in run contract mapping")
    with tempfile.TemporaryDirectory(prefix="leap-run-contracts-") as directory:
        root = Path(directory)
        probe = root / "CheckContracts.lean"
        declarations = root / "declarations.txt"
        probe.write_text(
            "".join(f"import {name}\n" for name in modules) + (HERE / "RunContracts.lean").read_text()
        )
        declarations.write_text("".join(f"{name}\n" for name in sorted(names)))
        output = run_lean(probe, {"LEAP_RUN_CONTRACT_DECLARATIONS": str(declarations)})
    checks = {}
    for line in output.splitlines():
        if line.startswith("CONTRACT\t"):
            name, status, axioms, runs, callbacks = json.loads(line.split("\t", 1)[1])
            checks[name] = (status, axioms, runs, callbacks)
    if checks.keys() != names:
        raise ValueError("Lean did not report every mapped declaration")
    return checks
