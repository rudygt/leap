#!/usr/bin/env python3
"""Refuse a kernel whose opaque `flat::mapped` module holds more than the backing's handle and its two reads.

Usage: check-opaque-mapped.py KERNEL_DIR

translate.sh keeps `leap_kernel::flat::mapped` opaque: the caller-supplied trait object at the OS boundary, which Aeneas
cannot type. Its rows (premises §0) are: `Mapped` an opaque handle, `new` unconstrained, `Clone` the std `Arc` clone,
`read` the backing's `AsRef` bytes (`BackingBytes`), `aligned` any bool. So the module may hold exactly these items,
each opaque body the single expression named; everything else in `flat.rs` is extracted.
"""
import re
import sys

EXPECTED = (
    "#[derive(Clone)] pub(crate) struct Mapped(super::Backing);"
    " impl Mapped {"
    " pub(crate) fn new(backing: super::Backing) -> Self { Self(backing) }"
    " #[inline] pub(crate) fn read(&self) -> &[u8] { (*self.0).as_ref() }"
    " }"
    " #[inline] pub(crate) fn aligned(bytes: &[u8]) -> bool { bytes.as_ptr() as usize % 8 == 0 }"
)


def module_body(source):
    """The text between `mod mapped {` and its matching brace, with `//` comments removed first so that no brace in a
    comment counts. Block comments are refused."""
    if "/*" in source:
        raise SystemExit("flat.rs has a block comment, which the brace count would not see through")
    source = "\n".join(line.split("//")[0] for line in source.splitlines())
    start = re.search(r"^mod mapped \{", source, re.M)
    if not start:
        raise SystemExit("flat.rs has no `mod mapped`")
    depth, i = 1, start.end()
    while depth:
        depth += {"{": 1, "}": -1}.get(source[i], 0)
        i += 1
    return source[start.end():i - 1]


def main(kernel):
    body = module_body(open(f"{kernel}/src/flat.rs").read())
    code = " ".join(body.split())
    if code != EXPECTED:
        raise SystemExit(f"flat::mapped holds more than its handle, new, read and aligned:\n  {code}\nexpected:\n  {EXPECTED}")
    print("check-opaque-mapped: flat::mapped holds exactly Mapped, new, Clone, read and aligned")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: check-opaque-mapped.py KERNEL_DIR")
    main(sys.argv[1])
