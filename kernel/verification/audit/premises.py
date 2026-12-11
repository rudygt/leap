"""Retain each export's binder and constructor report from Lake's checked or replayed diagnostics."""

import gzip
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

log, out = map(Path, sys.argv[1:3])
prev = Path(sys.argv[3]) if sys.argv[3] else None
record = re.compile(r"^info: audit/ReleaseAudit/Claims\.lean:\d+:\d+: (.*)")
field = re.compile(r"^(?:constructor|export)(?:\.(?:left|right|witness))* (?:premise|input) ")
rows = set()
types = {}
owner = ""
parts = []
type_lines = []


def finish():
    if type_lines:
        types[owner] = "\n".join(type_lines)
        type_lines.clear()
    if parts:
        rows.add(f"{owner}\t{' '.join(' '.join(parts).split())}\n")
        parts.clear()


for line in log.read_text().splitlines():
    match = record.match(line)
    if match:
        finish()
        msg = match[1]
        if msg.startswith("export ") and not field.match(msg):
            owner = msg.split(" ", 2)[1]
            type_lines.append(msg.removeprefix("export "))
        if field.match(msg):
            parts.append(msg)
    elif line and line[0].isspace():
        if type_lines:
            type_lines.append(line)
        elif parts:
            parts.append(line)
    else:
        finish()
finish()
claims = {line.split("\t")[1] for line in (out / "contracts.tsv").read_text().splitlines()
          if line.startswith(("claim\t", "conditional\t"))}
if claims != types.keys():
    sys.exit("Lake report does not match the registered exports")
(out / "types.txt").write_text("\n\n".join(types[name] for name in sorted(types)) + "\n")
for name in claims - {line.split("\t", 1)[0] for line in rows}:
    rows.add(f"{name}\tno input binders\n")
current = sorted(rows)
with (out / "premises.txt.gz").open("wb") as stream:
    with gzip.GzipFile(fileobj=stream, mode="wb", mtime=0) as compressed:
        compressed.write("".join(current).encode())
with tempfile.NamedTemporaryFile() as before, (out / "premises.diff").open("wb") as diff:
    if prev:
        with gzip.open(prev / "premises.txt.gz", "rb") as previous:
            shutil.copyfileobj(previous, before)
        before.flush()
    previous_label = f"{prev.name}/premises.txt" if prev else "premises.txt"
    result = subprocess.run(
        ["diff", "-u", "--label", previous_label, "--label", f"{out.name}/premises.txt",
         before.name, "-"],
        input="".join(current).encode(), stdout=diff,
    )
    if result.returncode not in (0, 1):
        sys.exit(result.returncode)
