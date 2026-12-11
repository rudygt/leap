#!/usr/bin/env python3
"""Compare the end statement's kernel identity, and the translate.sh that ran, with the extraction at one Git revision."""
import hashlib
import io
import json
import re
import subprocess
import sys
import tarfile

ROOT = "kernel/verification/refinement"
STAMP = ROOT + "/generated/Kernel/Generated.stamp"
TRANSLATE = "kernel/verification/aeneas/translate.sh"
CALLS = ROOT + "/src/LeapRefinement/EndStatement/Calls.lean"
FIELDS = {"commit": "commit", "sourceDigest": "sources", "generatedDigest": "generated",
          "charon": "charon", "aeneas": "aeneas", "lean": "lean"}
HEADER = "def extractedImage : KernelImage where"
KERNEL_PATHS = ("kernel/src", "kernel/Cargo.toml", "kernel/Cargo.lock", "kernel/build.rs")


def generated_digest(read):
    """generated-digest.sh hashes the two sha256sum lines, including their file names."""
    manifest = hashlib.sha256()
    for name in ("Types.lean", "Funs.lean"):
        digest = hashlib.sha256(read(ROOT + "/generated/Kernel/" + name)).hexdigest()
        manifest.update(f"{digest}  {name}\n".encode())
    return manifest.hexdigest()


def check_fingerprint(commit, source):
    """Match the linked ABI tag to the sorted directory walk in the stamped kernel/build.rs."""
    if not re.fullmatch(r"[a-f0-9]{40}", commit):
        raise ValueError("expected a full Rust commit for the linked fingerprint")
    top = subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip()
    data = subprocess.check_output(["git", "-C", top, "archive", commit, "kernel/src"])
    fingerprint = 0xcbf29ce484222325
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        files = sorted((entry for entry in archive if not entry.isdir()),
                       key=lambda entry: entry.name.split("/"))
        for entry in files:
            if not entry.isfile():
                raise ValueError(f"unsupported ABI input in kernel/src: {entry.name}")
            if entry.name.endswith((".rs", ".ndjson")):
                for byte in archive.extractfile(entry).read():
                    fingerprint = ((fingerprint ^ byte) * 0x100000001b3) & 0xffffffffffffffff
    expected = f"def flat.fingerprint : Result Std.U64 := ok 0x{fingerprint:016x}#u64"
    if re.findall(r"^def flat\.fingerprint\b.*$", source, re.M) != [expected]:
        raise ValueError(f"flat.fingerprint mismatch: expected 0x{fingerprint:016x} for {commit}")


def check_kernel_tree(revision, commit, top=None):
    """Verify the proof revision's kernel sources equal the stamped Rust commit's tree."""
    if top is None:
        top = subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip()
    for path in KERNEL_PATHS:
        actual = subprocess.check_output(
            ["git", "-C", top, "rev-parse", "--verify", f"{revision}:{path}"], text=True
        ).strip()
        expected = subprocess.check_output(
            ["git", "-C", top, "rev-parse", "--verify", f"{commit}:{path}"], text=True
        ).strip()
        if actual != expected:
            raise ValueError(
                f"{path} at {revision} ({actual[:12]}) differs from stamped commit {commit} ({expected[:12]})"
            )


def check(stamp, source, digest, translate):
    entries = [line.split(" ", 1) for line in stamp.splitlines()]
    values = dict(entries)
    if len(values) != len(entries):
        raise ValueError("duplicate key in Generated.stamp")
    for field, required in (("patches", "none"), ("mode", "whole")):
        if values[field] != required:
            raise ValueError(f"expected {field} {required} in Generated.stamp")
    # Match the entire declaration so a field from a later declaration cannot count.
    headers = list(re.finditer(r"^def extractedImage\b.*$", source, re.M))
    if len(headers) != 1 or headers[0][0] != HEADER:
        raise ValueError("expected one literal definition of extractedImage")
    body = source[headers[0].end():].split("\n\n", 1)[0].splitlines()[1:]
    expected = [f"  {field} := {json.dumps(values[key])}" for field, key in FIELDS.items()]
    expected.append("  overflowChecks := false")
    for line in expected:
        if line not in body:
            raise ValueError(f"extractedImage mismatch: expected {line.strip()}")
    if len(body) != len(expected):
        raise ValueError("unexpected extractedImage body")
    if values["generated"] != digest:
        raise ValueError("Generated.stamp differs from the committed Types.lean and Funs.lean")
    if values["translate"] != hashlib.sha256(translate).hexdigest():
        raise ValueError("Generated.stamp's translate.sh differs from the committed translate.sh")
    return values["commit"]


if __name__ == "__main__":
    revision, = sys.argv[1:]

    def read(path):
        return subprocess.check_output(["git", "show", f"{revision}:{path}"])

    try:
        commit = check(read(STAMP).decode(), read(CALLS).decode(), generated_digest(read), read(TRANSLATE))
        check_fingerprint(commit, read(ROOT + "/generated/Kernel/FunsExternal.lean").decode())
        check_kernel_tree(revision, commit)
    except (KeyError, ValueError) as error:
        sys.exit(str(error))
    print("End-statement identity, generated files, translate.sh, kernel tree and linked ABI fingerprint match the "
          "stamped kernel")
