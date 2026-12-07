"""Restrict a writeContracts graph using the dependencies visited by writeContracts."""
import argparse
import json
from collections import deque
from pathlib import Path


def unpack(pair, n):
    result = []
    for _ in range(n - 1):
        first, pair = pair
        result.append(first)
    return [*result, pair]


def dependencies(row):
    module, name, levels, shape, roots, nodes = unpack(row, 6)
    result = {args[0] for op, args in nodes if op in ("const", "proj")}
    if isinstance(shape, list):
        if shape[0] == "inductive":
            _, mutual, constructors, _, _ = unpack(shape, 5)
            result.update(mutual)
            result.update(constructors)
        elif shape[0] == "recursor":
            _, mutual, _, _, _, rules = unpack(shape, 6)
            result.update(mutual)
            result.update(ctor for ctor, _ in rules)
    return result


def read_graph(file):
    rows = {}
    edges = {}
    with file.open() as f:
        registry = json.loads(next(f))
        for line in f:
            row = json.loads(line)
            name = row[1][0]
            assert name not in rows
            edges[name] = dependencies(row)
            rows[name] = line
    return registry, rows, edges


def trace(seed, edges):
    paths = {name: None for name in seed}
    todo = deque(seed)
    while todo:
        n = todo.popleft()
        for d in sorted(edges[n]):
            if d not in paths:
                paths[d] = n
                todo.append(d)
    return paths


def project(source, output, roots):
    registry, rows, edges = read_graph(source)
    assert set(trace([n for n, _ in registry], edges)) == rows.keys()
    registry = [(n, flag) for n, flag in registry if n in roots]
    assert set(n for n, _ in registry) == set(roots)
    keep = trace(roots, edges)
    with output.open("w") as f:
        f.write(json.dumps(registry) + "\n")
        for n in sorted(keep):
            f.write(rows[n])
    with output.with_suffix(".reach.tsv").open("w") as f:
        for root in roots:
            reached = trace([root], edges)
            for leaf in ["StepDecl", "Realizes", "StepDeclCore", "RealizesCore", "denoteCoord"]:
                n = "Leap.EndStatement." + leaf
                path = []
                if n in reached:
                    while n:
                        path.append(n)
                        n = reached[n]
                print(root, leaf, " → ".join(reversed(path)) or "outside closure", sep="\t", file=f)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("roots", nargs="+")
    a = p.parse_args()
    project(a.source, a.output, a.roots)
