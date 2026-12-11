#!/usr/bin/env python3
"""The control of check-guard-drops.py's callback identity: `unwrap_or_else`'s callback is `PoisonError::into_inner`
only when the outer callee of its function-item type is, at a guard. Rust source cannot write a function item that
names `into_inner` in its type arguments, nor choose Charon's ids, so these cases are type terms of Charon's shape.

Usage: check-guard-drops-identity.py
"""
import importlib.util
import pathlib

spec = importlib.util.spec_from_file_location("gate", pathlib.Path(__file__).resolve().parent / "check-guard-drops.py")
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)

INTO_INNER, OTHER, PREFIXED = 3889, 17, 38890
GUARD = {"Adt": {"id": "guard", "generics": {"types": []}}}


def fn_def(fun, types):
    return {"FnDef": {"regions": [], "outlives": [], "skip_binder": {"kind": {"Fun": fun}, "generics": {"types": types}}}}


def is_guard(ty):
    return ty is GUARD


def accepts(ty):
    return gate.is_into_inner(ty, {INTO_INNER}, is_guard)


cases = [
    ("into_inner at a guard", fn_def(INTO_INNER, [GUARD]), True),
    ("into_inner at another type", fn_def(INTO_INNER, [{"Scalar": "u32"}]), False),
    ("another function whose type argument is into_inner", fn_def(OTHER, [fn_def(INTO_INNER, [GUARD])]), False),
    ("a function whose id has into_inner's as a prefix", fn_def(PREFIXED, [GUARD]), False),
    ("a closure", {"Adt": {"id": 5, "generics": {"types": [fn_def(INTO_INNER, [GUARD])]}}}, False),
]
for name, ty, expected in cases:
    if accepts(ty) != expected:
        raise SystemExit(f"the callback identity {'refused' if expected else 'accepted'} {name}")
try:
    accepts({"FnDef": {"skip_binder": {"kind": {"Method": INTO_INNER}, "generics": {"types": [GUARD]}}}})
except SystemExit as refusal:
    assert "unknown shape" in str(refusal)
else:
    raise SystemExit("the callback identity accepted an FnDef of an unknown shape")
print(f"check-guard-drops-identity: {len(cases) + 1} callback types decided by their outer callee")
