#!/usr/bin/env python3
"""Refuse a kernel that can drop a base's temporary file guard (`snapshot::Staged`) on a returning path unsettled.

Usage: check-staged-drops.py ELABORATED.llbc

`Staged`'s `Drop` removes the temporary file unless it is settled. The translation has no drops, so the removal it
models is `Staged::discard`'s explicit `fs::remove_file` call (the `removeFile` row), and a drop that removes the file
must not happen on a returning path. On the drop-elaborated MIR (as check-guard-drops.py reads it), outside an unwind
block, which runs only on a panic, which returns nothing:
* a place whose type owns a `Staged` is dropped only in `Staged::discard` and `Staged::rename`, which settle it first;
* a value whose type owns a `Staged` is passed, as an argument or a type argument, only to `discard`, `rename`, and
  `Result::branch`/`Result::from_residual` (the `?` operator, which moves the value out or builds an `Err`); any other
  callee, indirect ones included, is refused, since a generic function drops a type variable unseen.
That `discard` and `rename` settle before they drop, and that `Drop` removes only an unsettled file, is their source:
`Staged`, `discard`, `rename` and `drop` read, at the span the image records for each compiled declaration, exactly
the reviewed lexemes.
"""
import importlib.util
import json
import pathlib
import sys

here = pathlib.Path(__file__).resolve().parent


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, here / file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


guards = load("guards", "check-guard-drops.py")
sources = load("sources", "check-opaque-sources.py")

STAGED = "leap_kernel::snapshot::Staged"
SETTLING = {"leap_kernel::snapshot::{impl}::discard", "leap_kernel::snapshot::{impl}::rename"}
PASSES = SETTLING | {"core::result::{impl}::branch", "core::result::{impl}::from_residual"}

PINNED = [
    ("type", STAGED, 'struct Staged { path : PathBuf , settled : bool , }'),
    ("fun", "leap_kernel::snapshot::{impl}::discard",
     'fn discard ( mut self , error : io :: Error ) -> io :: Error { let _ = fs :: remove_file (& self . path ); self '
     '. settled = true ; error }'),
    ("fun", "leap_kernel::snapshot::{impl}::rename",
     'fn rename ( mut self , destination : & Path ) -> io :: Result <()> { if let Err ( error ) = fs :: rename (& self'
     ' . path , destination ) { return Err ( self . discard ( error )); } self . settled = true ; Ok (()) }'),
    ("fun", "leap_kernel::snapshot::{impl}::drop",
     'fn drop (& mut self ) { if ! self . settled { let _ = fs :: remove_file (& self . path ); } }'),
]


def main(llbc):
    translated = json.load(open(llbc))["translated"]
    shared = {}

    def collect(node):
        if isinstance(node, dict):
            value = node.get("Value")
            if isinstance(value, list) and len(value) == 2 and isinstance(value[0], int) and guards.type_head(value[1]):
                if shared.setdefault(value[0], value[1]) != value[1]:
                    raise SystemExit(f"two types share the id {value[0]}")
            for child in node.values():
                collect(child)
        elif isinstance(node, list):
            for child in node:
                collect(child)

    collect(translated)

    def resolve(ty):
        while isinstance(ty, dict) and ("Deduplicated" in ty or "Value" in ty):
            ty = shared[ty["Deduplicated"]] if "Deduplicated" in ty else ty["Value"][1]
        if not guards.type_head(ty):
            raise SystemExit(f"a type position holds a term that is no type: {json.dumps(ty)[:200]}")
        return ty

    type_decls, fun_decls = translated["type_decls"], translated["fun_decls"]
    staged = {i for i, decl in enumerate(type_decls) if decl and guards.path(decl["item_meta"]) == STAGED}
    if len(staged) != 1:
        raise SystemExit(f"expected one {STAGED} declaration, found {len(staged)}")
    names = {i: guards.path(decl["item_meta"]) for i, decl in enumerate(fun_decls) if decl}

    def owns(ty):
        ty = resolve(ty)
        if guards.type_head(ty) == "Adt":
            adt = ty["Adt"]
            return adt["id"] in staged or any(owns(t) for t in adt["generics"]["types"])
        if guards.type_head(ty) in ("Array", "Slice"):
            args = ty[guards.type_head(ty)]
            return owns(args[0] if isinstance(args, list) else args)
        return False

    # No other declared type holds a `Staged` in a field: it lives only in the shapes the call rule sees.
    for i, decl in enumerate(type_decls):
        kind = decl.get("kind") if decl else None
        fields = (kind.get("Struct") or [f for v in kind.get("Enum", []) for f in v.get("fields", [])]
                  if isinstance(kind, dict) else [])
        if i not in staged and any(owns(f["ty"]) for f in fields):
            raise SystemExit(f"{guards.path(decl['item_meta'])} holds a {STAGED} in a field")

    files = {f["id"]: f for f in translated["files"]}
    pinned = list(PINNED)
    violations = []
    checked = 0
    for decl in fun_decls:
        if not decl or decl.get("body") == "Opaque" or set(decl.get("body", {})) == {"Intrinsic"}:
            continue
        if set(decl["body"]) != {"Structured"}:
            raise SystemExit(f"{guards.path(decl['item_meta'])} has a body of an unknown form: {list(decl['body'])}")
        owner = guards.path(decl["item_meta"])

        def visit(kind, unwind):
            call = guards.called(kind)
            if call:
                target, types, args = call
                if any(owns(t) for t in types) or any(t is not None and owns(t)
                                                      for t in map(guards.operand_type, args)):
                    if names.get(target) not in PASSES:
                        violations.append((owner, f"a {STAGED} passed to {names.get(target, 'an indirect callee')}"))
            if "Drop" in kind and not unwind and owns(kind["Drop"]["place"]["ty"]) and owner not in SETTLING:
                violations.append((owner, f"a {STAGED} dropped on a returning path"))

        checked += 1
        guards.walk_terms(decl["body"], visit)

    for kind, decls in (("fun", fun_decls), ("type", type_decls)):
        for decl in decls:
            if not decl:
                continue
            name = guards.path(decl["item_meta"])
            if not any(p[:2] == (kind, name) for p in PINNED):
                continue
            expanded, text = sources.span_text(files, decl, name)
            code = " ".join(sources.lexemes(text, name))
            match = next((p for p in pinned if p[:2] == (kind, name) and p[2] == code), None)
            if expanded or match is None:
                raise SystemExit(f"the {kind} {name} is not the reviewed one:\n  {code}")
            pinned.remove(match)
    if pinned:
        raise SystemExit(f"reviewed declarations the image does not have: {[p[1] for p in pinned]}")
    if violations:
        raise SystemExit("\n".join(f"{owner}: {what}" for owner, what in violations)
                         + f"\n{len(violations)} ways a {STAGED} can be dropped unsettled on a returning path")
    print(f"check-staged-drops: {checked} function bodies drop a {STAGED} on a returning path only in discard and "
          f"rename, which settle it, and pass one only to them and the ? operator; Staged, discard, rename and drop "
          f"are the reviewed ones")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: check-staged-drops.py ELABORATED.llbc")
    main(sys.argv[1])
