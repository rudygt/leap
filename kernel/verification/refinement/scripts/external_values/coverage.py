"""Inventory source-backed linked values and identify the Rust cases exercising them."""
import csv
from collections import defaultdict, deque
import json
from pathlib import Path
import re
import subprocess

from check_external_templates import GEN, MODELS, ROOT, parse_defined_names, strip_lean_comments

NUMERAL_OR_LITERAL = re.compile(
    r'(?<![\w.])(?:0[xX][0-9a-fA-F_]+|0[bB][01_]+|[0-9][0-9_]*)(?:#\w+)?\b'
    r'|"(?:\\.|[^"\\])*"|(?<![\w)])#?\[(?!:)'
)
# These helpers construct the actual linked input to the packed-owner Rust comparisons.
FIXTURES = {
    "storage.packed.MappedOwnerBase.get": (
        "storage.packed.MappedOwnerBase.ofByteRange", "storage.packed.DenseIndex.ofBytes",
    ),
    "num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError.from_str": (
        "num_bigint.ParseBigIntError.debugKind",
    ),
}


def get_inventory(output):
    paths = sorted(MODELS.glob("*.lean")) + [GEN / (x + ".lean") for x in ("FunsExternal", "TypesExternal", "Loader")]
    sources = {".".join(p.relative_to(p.parents[1]).with_suffix("").parts): p for p in paths}
    source = Path(__file__).with_name("Inventory.lean").read_text()
    imports = {line.removeprefix("import all ") for line in source.splitlines() if line.startswith("import all ")}
    if imports != set(sources):
        raise ValueError(f"value inventory module lists differ: {sorted(imports ^ sources.keys())}")
    path = output / "model-inventory.jsonl"
    with path.open("w") as stream:
        subprocess.run(["lake", "env", "lean", str(Path(__file__).with_name("Inventory.lean"))],
                       cwd=ROOT, stdout=stream, check=True)
    records = [json.loads(line) for line in path.read_text().splitlines()]
    inventory = {row["name"]: row for row in records}
    if not inventory or len(inventory) != len(records):
        raise ValueError("empty or duplicate linked value inventory")
    return inventory, sources, parse_defined_names(paths)


def write_coverage(output, verified, relations, inventory, sources, manual, nullary, conditional):
    witnesses = defaultdict(set)
    fixture = defaultdict(set)
    for tested in sorted(verified | relations.keys()):
        for dep in FIXTURES.get(tested, ()):
            if dep not in inventory:
                raise ValueError(f"unknown comparison fixture or observation {dep}")
            fixture[dep].add(tested)
        queue = deque([tested, *FIXTURES.get(tested, ())])
        seen = set(queue)
        while queue:
            n = queue.popleft()
            if n not in inventory:
                continue
            for dep in inventory[n]["deps"]:
                if dep in inventory and dep not in seen:
                    seen.add(dep)
                    witnesses[dep].add(tested)
                    queue.append(dep)
    missing = []
    outstanding = defaultdict(list)
    counts = defaultdict(int)
    stripped = {mod: strip_lean_comments(path.read_text()).splitlines() for mod, path in sources.items()}
    with (output / "linked-value-coverage.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("name", "source", "line", "source_kind", "literal_or_table", "comparison", "rust_probes", "reason"))
        for n, row in sorted(inventory.items()):
            module, start, end = row["module"], row["selection"], row["end"]
            source = "\n".join(stripped[module][start - 1:end])
            kind = "projection" if row["projection"] else manual.get(n, ("definition",))[0]
            if ":=" in source:
                body = source.split(":=", 1)[1]
            else:
                body = re.split(r"\n\s*\|", source, maxsplit=1)[-1]
            literal = kind != "projection" and bool(NUMERAL_OR_LITERAL.search(body))
            if n in relations:
                method, examples = "signed relation", {relations[n]}
            elif n in conditional:
                method, examples = conditional[n], {n}
            elif n in verified:
                method, examples = "direct", {n}
            elif n in fixture:
                method, examples = "fixture or observation", fixture[n]
            elif witnesses[n]:
                method, examples = "dependency of compared body", witnesses[n]
            elif kind == "projection":
                method, examples = "generated field projection", set()
            else:
                method, examples = "no differential", set()
            if method in {"no differential", "dependency of compared body", "fixture or observation"}:
                outstanding[method].append(n)
            if (literal or n in nullary) and not examples:
                missing.append(n)
            counts[method] += 1
            reason = ""
            if method == "no differential" and n == "core.str.iter.Chars.Insts.CoreIterTraitsIteratorIteratorChar.count":
                reason = "The linked count calls core.str.iter.IteratorChars.next, which is opaque in Aeneas."
            writer.writerow((n, sources[module].relative_to(ROOT), start, kind, literal, method,
                             ",".join(sorted(examples)), reason))
    print(f"{len(inventory)} linked values: " + ", ".join(f"{n} {k}" for k,n in sorted(counts.items())))
    print("Dependency coverage describes a reached definition and does not compare that definition on every input.")
    return missing, outstanding
