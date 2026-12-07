import json
import sys
from pathlib import Path
from closure import unpack


def locate(path, name):
    with path.open() as f:
        next(f)
        for line in f:
            rec = json.loads(line)
            if rec[1][0] == name:
                return unpack(rec, 6)
    raise ValueError(f"{name} missing from {path}")


def expr(nodes, i):
    op, data = nodes[i]
    if op == "app":
        return (op,), data
    if op == "proj":
        n, field, body = unpack(data, 3)
        return (op, n, field), [body]
    if op in ("pi", "lam"):
        name, mode, dom, body = unpack(data, 4)
        return (op, name, mode), [dom, body]
    if op == "let":
        name, ty, val, body = unpack(data, 4)
        return (op, name), [ty, val, body]
    return (op, data), []


def differences(l, r):
    assert l[2:4] == r[2:4]
    seen = set()
    def visit(path, i, j):
        if (i, j) in seen:
            return
        seen.add((i,j))
        a, ax = expr(l[5], i)
        b, bx = expr(r[5], j)
        if a != b:
            print(path, json.dumps(a), json.dumps(b), sep="\t")
        if a[0] == b[0]:
            for k, (p, q) in enumerate(zip(ax, bx, strict=True)):
                visit(path + "/" + str(k), p, q)
    for k, (i, j) in enumerate(zip(l[4], r[4], strict=True)):
        visit(["type", "body"][k], i, j)


if __name__ == "__main__":
    l, r, name = sys.argv[1:]
    differences(locate(Path(l), name), locate(Path(r), name))
