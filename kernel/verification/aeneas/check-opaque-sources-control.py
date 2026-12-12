#!/usr/bin/env python3
"""The controls of check-opaque-sources.py, on a crate named like the kernel run through Charon as translate.sh runs
it: the pins taken from the base crate hold on it, and each change of the compiled opaque declarations is refused.
The changes: a body; a string literal only; the reviewed text kept in dead code beside a live different copy; a live
copy a macro writes; a raw identifier; the pinned item compiled out; an opaque declaration no pin names.

Usage: check-opaque-sources-control.py, with CHARON set as for translate.sh.
"""
import importlib.util
import os
import pathlib
import subprocess
import sys
import tempfile

here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("sources", here / "check-opaque-sources.py")
sources = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sources)

CARGO = '[package]\nname = "leap_kernel"\nversion = "0.0.0"\nedition = "2021"\n\n[lib]\npath = "src/lib.rs"\n'
OPAQUE = ["leap_kernel::parse::catch_worker", "leap_kernel::message", "leap_kernel::extra"]
WORKER = "    pub fn catch_worker(x: u32) -> u32 {\n        x + 1\n    }\n"
MESSAGE = 'pub fn message() -> &\'static str {\n    "kernel ABI fingerprint"\n}\n'
CALLER = "pub fn caller() -> u32 {\n    parse::catch_worker(1)\n}\n"


def crate(worker=WORKER, message=MESSAGE, extra=""):
    return f"pub mod parse {{\n{worker}}}\n{message}{CALLER}{extra}"


def compile_(work, source):
    (work / "src" / "lib.rs").write_text(source)
    llbc = work / "main.llbc"
    if llbc.exists():
        llbc.unlink()
    run = subprocess.run([os.environ["CHARON"], "cargo", "--preset=aeneas", *(f"--opaque={o}" for o in OPAQUE),
                          "--dest-file", str(llbc)], cwd=work, capture_output=True, text=True,
                         env={**os.environ, "CARGO_TARGET_DIR": str(work / "target")})
    # A crate Charon cannot translate is an error of the control, never a refusal.
    if run.returncode != 0:
        raise SystemExit(f"charon failed on the control crate:\n{run.stdout}{run.stderr}\n{source}")
    return llbc


def check(llbc):
    try:
        sources.main(str(llbc))
    except SystemExit as refusal:
        return str(refusal)
    return None


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        (work / "src").mkdir()
        (work / "Cargo.toml").write_text(CARGO)
        base = compile_(work, crate())
        sources.PINNED = [(kind, name, expanded, " ".join(sources.lexemes(text, name)))
                          for kind, name, expanded, text in sources.compiled(str(base))]
        sources.UNUSED = []
        if len(sources.PINNED) != 2 or check(base) is not None:
            raise SystemExit(f"the control's pins do not hold on its base crate: {sources.PINNED}")
        changes = [
            ("a body", crate(worker=WORKER.replace("x + 1", "x + 2")), "is not a reviewed one"),
            ("a string literal", crate(message=MESSAGE.replace("kernel ABI", "kernel  ABI")), "is not a reviewed one"),
            ("dead reviewed text beside a live copy",
             crate(worker="    #[cfg(any())]\n" + WORKER
                   + "    #[cfg(not(any()))]\n    pub fn catch_worker(x: u32) -> u32 {\n        x + 2\n    }\n"),
             "is not a reviewed one"),
            ("a live copy a macro writes",
             crate(worker="    #[cfg(any())]\n" + WORKER
                   + "    macro_rules! worker { () => { pub fn catch_worker(x: u32) -> u32 { x + 2 } } }\n"
                   + "    worker!();\n"),
             "is not a reviewed one"),
            ("a raw identifier", crate(worker=WORKER.replace("fn catch_worker", "fn r#catch_worker")),
             "is not a reviewed one"),
            ("the pinned item compiled out",
             crate(worker="    #[cfg(any())]\n" + WORKER + "    pub fn catch_worker(x: u32) -> u32 { x }\n").replace(
                 "pub mod parse", "pub mod parse_").replace("parse::catch_worker(1)", "1"),
             "reviewed opaque declarations the image does not have"),
            ("an opaque declaration no pin names", crate(extra="pub fn extra() {}\n"), "is not a reviewed one"),
        ]
        for what, source, reason in changes:
            refusal = check(compile_(work, source))
            if refusal is None or reason not in refusal:
                raise SystemExit(f"check-opaque-sources did not refuse {what} with '{reason}': {refusal}")
            print(f"refused ({what}): {refusal.splitlines()[0]}")
    print(f"check-opaque-sources-control: the base crate's pins hold and {len(changes)} changes are refused")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        sys.exit("usage: check-opaque-sources-control.py")
    main()
