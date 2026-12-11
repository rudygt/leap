#!/usr/bin/env python3
"""Seal host-site stand-ins so the Lean kernel cannot unfold them.

Usage: seal-stand-ins.py FILE NAME...

Each `def NAME BINDERS : TYPE := BODY` in FILE becomes

    def NAME.source BINDERS : TYPE := BODY
    opaque NAME.sealed BINDERS : {r : TYPE // r = @NAME.source ARGS} := ⟨_, rfl⟩
    <NAME's docstring and attributes>
    def NAME BINDERS : TYPE := (@NAME.sealed ARGS).1
    theorem NAME.eq_source : @NAME = @NAME.source := by funext ARGS; exact (@NAME.sealed ARGS).2

`NAME` unfolds only to a projection of an opaque constant, so a host body cannot drop or merge a site read by
unfolding it; its value survives as `NAME.eq_source`, an equation of the functions, so it rewrites `NAME` at any
arguments. Every binder must be named. The file is rewritten in place;
a name that is missing or already sealed is an error.
"""
import re
import sys
from pathlib import Path

OPEN = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}


def split_signature(sig):
    """Binder groups and the result type of `BINDERS : TYPE`."""
    binders, i = [], 0
    while True:
        while i < len(sig) and sig[i].isspace():
            i += 1
        if i < len(sig) and sig[i] in OPEN:
            depth, j = 0, i
            while True:
                if sig[j] in OPEN:
                    depth += 1
                elif sig[j] in OPEN.values():
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            binders.append(sig[i:j + 1])
            i = j + 1
            continue
        if not sig.startswith(":", i):
            raise ValueError(f"expected `:` after the binders in {sig!r}")
        return binders, sig[i + 1:].strip()


def binder_names(group):
    inner = group[1:-1]
    head = inner.split(" : ", 1)[0] if " : " in inner else ""
    names = head.split()
    if not names or any(n == "_" or n.startswith("_") for n in names):
        raise ValueError(f"unnamed binder {group}")
    return names


def top_level_assign(text):
    """Index of the `:=` that ends a declaration header."""
    depth = 0
    for i, c in enumerate(text):
        if c in OPEN:
            depth += 1
        elif c in OPEN.values():
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            return i
    raise ValueError("no `:=` in the declaration")


def preamble_start(lines, i):
    """First line of the docstring and attributes directly above line `i`."""
    j = i
    while j > 0:
        prev = lines[j - 1]
        if prev.strip() == "":
            return j
        if prev.rstrip().endswith("-/"):
            while not lines[j - 1].lstrip().startswith("/--"):
                j -= 1
        j -= 1
    return j


def seal(text, name):
    lines = text.split("\n")
    starts = [i for i, l in enumerate(lines) if re.match(rf"def {re.escape(name)}(\s|$)", l)]
    if len(starts) != 1:
        raise ValueError(f"{name}: expected one definition, found {len(starts)}")
    if any(l.startswith(f"def {name}.source") for l in lines):
        raise ValueError(f"{name} is already sealed")
    i = starts[0]
    end = i + 1
    while end < len(lines) and (lines[end] == "" or lines[end][0].isspace()):
        end += 1
    while lines[end - 1] == "":
        end -= 1
    decl = "\n".join(lines[i:end])[len(f"def {name}"):]
    k = top_level_assign(decl)
    binders, ty = split_signature(decl[:k])
    body = decl[k + 2:]
    args = " ".join(n for g in binders for n in binder_names(g))
    bs = " ".join(binders)
    p = preamble_start(lines, i)
    # Each declaration carries its own documentation comment: Aeneas output is split into declarations there.
    sealed = [
        f"/-- The value of the sealed stand-in `{name}`. -/",
        f"def {name}.source {bs} : {ty} :={body}",
        "",
        f"/-- The opaque carrier of `{name}`'s value: the kernel cannot unfold `{name}` past it. -/",
        f"opaque {name}.sealed {bs} : {{r : {ty} // r = @{name}.source {args}}} := ⟨_, rfl⟩",
        "",
        *lines[p:i],
        f"def {name} {bs} : {ty} :=",
        f"  (@{name}.sealed {args}).1",
        "",
        f"/-- `{name}` is its value, as functions. -/",
        f"theorem {name}.eq_source : @{name} = @{name}.source := by",
        f"  funext {args}",
        f"  exact (@{name}.sealed {args}).2",
    ]
    return "\n".join(lines[:p] + sealed + lines[end:])


def main():
    path, names = Path(sys.argv[1]), sys.argv[2:]
    text = path.read_text()
    for name in names:
        text = seal(text, name)
    path.write_text(text)


if __name__ == "__main__":
    main()
