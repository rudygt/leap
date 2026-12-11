#!/usr/bin/env python3
"""Each identity field must agree independently with the committed stamp."""
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

audit = Path(__file__).resolve().parents[1]
checker = runpy.run_path(str(audit / "check-image.py"))
refinement = audit.parent / "refinement"
stamp = (refinement / "generated/Kernel/Generated.stamp").read_text()
calls = (refinement / "src/LeapRefinement/EndStatement/Calls.lean").read_text()
check = checker["check"]
repo = audit.parents[2]
digest = checker["generated_digest"](lambda path: (repo / path).read_bytes())
translate = (repo / checker["TRANSLATE"]).read_bytes()
commit = check(stamp, calls, digest, translate)


def reject(stamp_text, generated, reason, script=translate):
    try:
        check(stamp_text, calls, generated, script)
    except ValueError as error:
        if reason not in str(error):
            raise
        print(error)
    else:
        raise SystemExit(f"missing rejection: {reason}")


for field, key in checker["FIELDS"].items():
    lines = [line + "x" if line.startswith(key + " ") else line for line in stamp.splitlines()]
    reject("\n".join(lines), digest, f"expected {field} :=")
reject(stamp.replace("patches none", "patches patch:123"), digest, "expected patches none")
reject(stamp.replace("mode whole", "mode slice"), digest, "expected mode whole")
reject(stamp, digest, "translate.sh differs from the committed", translate + b"\n")
for name in ("Types.lean", "Funs.lean"):
    def changed(path):
        content = (repo / path).read_bytes()
        return content + b"\n" if path.endswith("/" + name) else content

    reject(stamp, checker["generated_digest"](changed), "differs from the committed")

linked = (refinement / "generated/Kernel/FunsExternal.lean").read_text()
checker["check_fingerprint"](commit, linked)
mutant, count = re.subn(r"(?m)^(def flat\.fingerprint .*?0x)([0-9a-f]{16})(#u64)$",
                        lambda m: f"{m[1]}{int(m[2], 16) ^ 1:016x}{m[3]}", linked)
assert count == 1
try:
    checker["check_fingerprint"](commit, mutant)
except ValueError as error:
    if "flat.fingerprint mismatch" not in str(error):
        raise
    print(error)
else:
    raise SystemExit("accepted a changed ABI fingerprint")

checker["check_kernel_tree"]("HEAD", commit, top=str(repo))
with tempfile.TemporaryDirectory() as scratch:
    def sgit(*args):
        return subprocess.check_output(["git", "-C", scratch, *args], text=True).strip()

    sgit("init", "-q")
    sgit("config", "user.email", "fixture@example.com")
    sgit("config", "user.name", "Fixture")
    for rel, body in (
        ("kernel/src/lib.rs", "pub fn ok() {}\n"),
        ("kernel/Cargo.toml", "[package]\nname = \"leap-kernel\"\n"),
        ("kernel/Cargo.lock", "# lock\n"),
        ("kernel/build.rs", "fn main() {}\n"),
    ):
        p = Path(scratch) / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(body)
    sgit("add", ".")
    sgit("commit", "-q", "-m", "base")
    base = sgit("rev-parse", "HEAD")
    checker["check_kernel_tree"]("HEAD", base, top=scratch)
    for rel in checker["KERNEL_PATHS"]:
        target = Path(scratch) / ("kernel/src/lib.rs" if rel == "kernel/src" else rel)
        orig = target.read_text()
        target.write_text(orig + " ")
        sgit("commit", "-q", "-am", f"mutate {rel}")
        mutated = sgit("rev-parse", "HEAD")
        try:
            checker["check_kernel_tree"](mutated, base, top=scratch)
        except ValueError as error:
            if f"{rel} at {mutated}" not in str(error) or "differs from stamped commit" not in str(error):
                raise
            print(error)
        else:
            raise SystemExit(f"accepted a one-byte mutation in {rel}")
        target.write_text(orig)
        sgit("commit", "-q", "-am", f"restore {rel}")
