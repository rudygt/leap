"""Compare the process statics through their original private Rust modules."""
from pathlib import Path

ROWS = {"parse.transaction.CHECKPOINTS", "limits.NEVER"}


def prepare(kernel, declarations):
    uses = {name for name, signature in declarations if "core.sync.atomic.Atomic " in signature}
    expected = ROWS | {"parse.transaction.next_checkpoint", "limits.with_limits"}
    if uses != expected:
        raise ValueError(f"review the linked atomic producers and consumers: {sorted(uses ^ expected)}")
    probes = Path(__file__).parent
    for target, fixture in (("parse/transaction.rs", "checkpoint-static.rs"), ("limits.rs", "never-static.rs")):
        with (kernel / "src" / target).open("a") as source:
            source.write("\n" + (probes / fixture).read_text())
    with (kernel / "src/parse.rs").open("a") as source:
        source.write("\npub(crate) use transaction::check_checkpoint_static;\n")
