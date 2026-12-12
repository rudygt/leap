"""Summarize the elaborated type and definition graph, retaining individual certificate fields."""

import hashlib
import json
import sys
from collections import defaultdict
from pathlib import Path


def digest(value):
    data = json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def arguments(pair, count):
    values = []
    for _ in range(count - 1):
        first, pair = pair
        values.append(first)
    return [*values, pair]


def summarize(source, destination):
    lines = []
    modules = defaultdict(list)
    with source.open() as stream:
        registry = json.loads(next(stream))
        roots = {name for name, _ in registry}
        if not roots or len(roots) != len(registry):
            raise ValueError("the export registry is empty or contains duplicates")
        for root, conditional in registry:
            lines.append(f"{'conditional' if conditional else 'claim'}\t{root}")
        for line in stream:
            module, name, levels, shape, roots_of_terms, nodes = arguments(json.loads(line), 6)
            # Replace local node numbers with content hashes. Two elaborators can share
            # identical subterms differently without changing the declaration.
            hashes = []
            for op, payload in nodes:
                if op == "app":
                    expr = [op, *(hashes[i] for i in payload)]
                elif op in ("pi", "lam"):
                    binder, convention, dom, body = arguments(payload, 4)
                    expr = [op, binder, convention, hashes[dom], hashes[body]]
                elif op == "let":
                    binder, ty, val, body = arguments(payload, 4)
                    expr = [op, binder, hashes[ty], hashes[val], hashes[body]]
                elif op == "proj":
                    struct, field, body = arguments(payload, 3)
                    expr = [op, struct, field, hashes[body]]
                elif op in ("const", "var", "sort", "literal"):
                    expr = [op, payload]
                else:
                    raise ValueError(f"{name}: unknown expression {op}")
                hashes.append(digest(expr))
            category = shape if isinstance(shape, str) else shape[0]
            fingerprint = digest([levels, shape, [hashes[i] for i in roots_of_terms]])
            # Keep mathematical predicates, traces and their constructor fields individually
            # reviewable. The exact reached implementation in other modules is grouped by module.
            package = module.split(".", 1)[0]
            local = package in ("LeapRefinement", "Layered", "Metalean", "SessionTheory", "AuditFixture")
            individual = local and not name.startswith("_private.")
            if individual:
                lines.append(f"{category}\t{name}\t{fingerprint}")
                if name in roots or category == "constructor":
                    i = roots_of_terms[0]
                    pos = 0
                    while nodes[i][0] == "pi":
                        binder, mode, dom, i = arguments(nodes[i][1], 4)
                        lines.append(f"binder\t{name}\t{pos:03d}\t{binder}\t{mode.rsplit('.', 1)[-1]}\t{hashes[dom]}")
                        pos += 1
            if package == "SessionTheory" or not individual:
                modules[module].append((name, fingerprint))
    lines.extend(f"module\t{mod}\t{len(rows)}\t{digest(sorted(rows))}" for mod, rows in modules.items())
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text("".join(f"{line}\n" for line in sorted(lines)))


if __name__ == "__main__":
    summarize(Path(sys.argv[1]), Path(sys.argv[2]))
