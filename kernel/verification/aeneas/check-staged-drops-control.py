#!/usr/bin/env python3
"""The controls of check-staged-drops.py, on a crate named like the kernel with a `snapshot::Staged` in the kernel's
shape, run through Charon at the drop-elaborated stage as translate.sh runs it: the base crate passes with pins taken
from it, and each change is refused with its reason. The changes: an error return that drops the guard unsettled, a
`drop` call, a generic function given the guard, a `discard` that no longer settles, a struct holding the guard.

Usage: check-staged-drops-control.py, with CHARON set as for translate.sh.
"""
import importlib.util
import json
import os
import pathlib
import subprocess
import sys
import tempfile

here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("staged", here / "check-staged-drops.py")
staged = importlib.util.module_from_spec(spec)
spec.loader.exec_module(staged)

CARGO = '[package]\nname = "leap_kernel"\nversion = "0.0.0"\nedition = "2021"\n\n[lib]\npath = "src/lib.rs"\n'
DISCARD = """    fn discard(mut self, error: io::Error) -> io::Error {
        let _ = fs::remove_file(&self.path);
        self.settled = true;
        error
    }
"""
FAILING = "    if fail {\n        return Err(staged.discard(io::Error::other(\"fail\")));\n    }\n"


def crate(failing=FAILING, discard=DISCARD, extra=""):
    return f"""pub mod snapshot {{
use std::fs;
use std::io;
use std::path::{{Path, PathBuf}};

struct Staged {{
    path: PathBuf,
    settled: bool,
}}

impl Staged {{
    fn create(path: &Path) -> io::Result<Staged> {{
        fs::File::create(path)?;
        Ok(Staged {{ path: path.to_path_buf(), settled: false }})
    }}

    fn rename(mut self, destination: &Path) -> io::Result<()> {{
        if let Err(error) = fs::rename(&self.path, destination) {{
            return Err(self.discard(error));
        }}
        self.settled = true;
        Ok(())
    }}

{discard}}}

impl Drop for Staged {{
    fn drop(&mut self) {{
        if !self.settled {{
            let _ = fs::remove_file(&self.path);
        }}
    }}
}}

{extra}
pub fn write(path: &Path, destination: &Path, fail: bool) -> io::Result<()> {{
    let staged = Staged::create(path)?;
{failing}    staged.rename(destination)
}}
}}
"""


def compile_(work, source):
    (work / "src" / "lib.rs").write_text(source)
    llbc = work / "elaborated.llbc"
    if llbc.exists():
        llbc.unlink()
    run = subprocess.run([os.environ["CHARON"], "cargo", "--mir", "elaborated", "--dest-file", str(llbc)], cwd=work,
                         capture_output=True, text=True, env={**os.environ, "CARGO_TARGET_DIR": str(work / "target")})
    # A crate Charon cannot translate is an error of the control, never a refusal.
    if run.returncode != 0:
        raise SystemExit(f"charon failed on the control crate:\n{run.stdout}{run.stderr}\n{source}")
    return llbc


def check(llbc):
    try:
        staged.main(str(llbc))
    except SystemExit as refusal:
        return str(refusal)
    return None


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        (work / "src").mkdir()
        (work / "Cargo.toml").write_text(CARGO)
        base = compile_(work, crate())
        # The pins of the control crate's own Staged, discard, rename and drop, read as the check reads them.
        translated = json.load(open(base))["translated"]
        files = {f["id"]: f for f in translated["files"]}
        pins = []
        for kind, decls in (("fun", translated["fun_decls"]), ("type", translated["type_decls"])):
            for decl in decls:
                name = staged.guards.path(decl["item_meta"]) if decl else None
                if decl and any(p[:2] == (kind, name) for p in staged.PINNED):
                    _, text = staged.sources.span_text(files, decl, name)
                    pins.append((kind, name, " ".join(staged.sources.lexemes(text, name))))
        staged.PINNED = pins
        if len(pins) != 4 or check(base) is not None:
            raise SystemExit(f"the control's pins do not hold on its base crate: {check(base)}")
        failing = "    if fail {\n        {body}\n    }\n"
        changes = [
            ("an error return that drops the guard", crate(
                failing=failing.replace("{body}", 'return Err(io::Error::other("fail"));')),
             "dropped on a returning path"),
            ("a drop call", crate(failing=failing.replace("{body}", 'drop(staged); return Err(io::Error::other("fail"));')),
             "passed to core::mem::drop"),
            ("a generic function given the guard", crate(
                failing=failing.replace("{body}", 'consume(staged); return Err(io::Error::other("fail"));'),
                extra="fn consume<T>(_value: T) {}\n"),
             "passed to leap_kernel::snapshot::consume"),
            ("a discard that no longer settles", crate(discard=DISCARD.replace("        self.settled = true;\n", "")),
             "is not the reviewed one"),
            ("a struct holding the guard", crate(
                failing=failing.replace("{body}", 'let held = Held(staged); return Err(held.0.discard(io::Error::other("f")));'),
                extra="struct Held(Staged);\n"),
             "holds a leap_kernel::snapshot::Staged in a field"),
        ]
        for what, source, reason in changes:
            refusal = check(compile_(work, source))
            if refusal is None or reason not in refusal:
                raise SystemExit(f"check-staged-drops did not refuse {what} with '{reason}': {refusal}")
            print(f"refused ({what}): {next(l for l in refusal.splitlines() if reason in l)}")
    print(f"check-staged-drops-control: the base crate's pins hold and {len(changes)} changes are refused")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        sys.exit("usage: check-staged-drops-control.py")
    main()
