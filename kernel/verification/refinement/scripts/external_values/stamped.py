"""Materialize the pinned Rust source and checked extraction patches in a private directory."""
from contextlib import contextmanager
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
STAMP = ROOT / "generated/Kernel/Generated.stamp"
PATCHES = ("01-rust-unblocking-rewrites.patch", "02-parse-worker-factoring.patch")


def build_stamp():
    stamp = dict(line.split(" ", 1) for line in STAMP.read_text().splitlines())
    if not re.fullmatch(r"[a-f0-9]{40}", stamp["commit"]):
        raise ValueError(f"{STAMP} must identify the full Rust commit")
    return stamp


@contextmanager
def stamped_kernel():
    stamp = build_stamp()
    with tempfile.TemporaryDirectory(prefix="kernel-linked-values-") as work:
        work = Path(work)
        archive = work / "kernel.tar"
        subprocess.run(["git", "archive", "-o", str(archive), stamp["commit"],
                        "kernel/src", "kernel/Cargo.lock", "kernel/Cargo.toml", "kernel/build.rs"],
                       cwd=ROOT.parents[2], check=True)
        subprocess.run(["tar", "-xf", str(archive), "-C", str(work)], check=True)
        if stamp["patches"] != "none":
            patches = list((ROOT.parent / "aeneas/patches" / name) for name in PATCHES)
            identities = [f"{p.name}:{hashlib.sha256(p.read_bytes()).hexdigest()}" for p in patches]
            if stamp["patches"].split() != identities:
                raise ValueError("the available Rust patches differ from the extraction stamp")
            for patch in patches:
                subprocess.run(["git", "apply", str(patch)], cwd=work, check=True)
        kernel = work / "kernel"
        (kernel / "examples").mkdir()
        yield kernel


def example_source(kernel, name):
    """Compile the observing example with access to private items, preserving the build-script input."""
    example = kernel / "examples" / name
    shutil.copytree(kernel / "src", example)
    return example
