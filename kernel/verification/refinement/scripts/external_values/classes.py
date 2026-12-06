"""Linked values without a value comparison, by reviewed class.

None of these is compared directly. Each class names what stands behind its rows, and the gate checks the class's
premise on the stamped image:

* `boundary delegation`: the body only hands its arguments to an I/O or dispatch boundary. The `rfl` equation in
  `BoundaryDelegations.lean` (elaborated by the gate) states the delegation for all arguments, and the probe's
  `classed_properties` asserts on the Rust side that the delegating function agrees with its target (`String` and
  `Vec` hashing under one hasher, `Arc<T>` and `&T` formatting as `T`, `BigUint`'s formatters as `pad_integral` of the
  decimal digits under width, fill, zero, `+` and `#` flags against a `pad` control, the derived `Debug` of
  `ParseBigIntError`).
* `contract row`: the value is an opaque subtype constant whose only content is its contract (a capacity at least the
  length, an iteration order that is a permutation of the entries). The capacity and order sites quantify over every
  value; the probe asserts the contract (each entry iterated once, capacity at least the length). The model makes
  the order a function of the map's value, while two Rust maps with equal contents and different histories can
  iterate differently, and it fixes no allocation size: a transfer through a generated caller needs that caller's
  result not to depend on the order, or to sort it.
* `by specification`: a proved equation to a directly compared row.
* `unused`: no generated body mentions the row.
* `Lean-derived instance`: an instance Lean derives on a model type; it has no Rust counterpart, is no template name
  and no generated body mentions it.
* `specialisation`: a library function specialised to a kernel closure; the library half is compared generically in
  the probe (`bool::then` runs its closure exactly on `true`), the closure half by a checked equation to the
  extracted body.
"""
import re

DELEGATIONS = {
    "alloc.string.String.Insts.CoreHashHash.hash": "string_hash",
    "alloc.vec.Vec.Insts.CoreHashHash.hash": "vec_hash",
    "alloc.sync.Arc.Insts.CoreFmtDisplay.fmt": "arc_display",
    "Shared0T.Insts.CoreFmtDisplay.fmt": "ref_display",
    "alloc.sync.Arc.Insts.CoreFmtDebug.fmt": "arc_debug",
    "num_bigint.biguint.BigUint.Insts.CoreFmtDebug.fmt": "biguint_debug",
    "num_bigint.biguint.BigUint.Insts.CoreFmtDisplay.fmt": "biguint_display",
    "num_bigint.ParseBigIntError.Insts.CoreFmtDebug.fmt": "parse_error_debug",
}
CONTRACTS = {
    "std.collections.hash.map.HashMap.capacity": "CapacitySites: every capacity value",
    "KernelModel.mapCapacity": "CapacitySites: every capacity value",
    "KernelModel.mapCapacityVal": "CapacitySites: every capacity value",
    "std.collections.hash.map.HashMap.iter": "OrderSites: every permutation",
    "std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter":
        "OrderSites: every permutation",
    "SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter":
        "OrderSites: every permutation",
    "KernelModel.mapOrder": "OrderSites: every permutation",
    "KernelModel.mapOrderVal": "OrderSites: every permutation",
    "KernelModel.setOrder": "OrderSites: every permutation",
    "KernelModel.setOrderVal": "OrderSites: every permutation",
}
# Rows proved equal to a direct row: the row, the direct row it rests on, and the equation.
SPECIFIED = {
    "KernelModel.FiniteMap.lookup": ("std.collections.hash.map.HashMap.get",
                                     "HelperRelations.lookup_by_get: hashMap_get_spec under EqSpec and identity borrow"),
}
UNUSED = {"core.str.iter.Chars.Insts.CoreIterTraitsIteratorIteratorChar.count"}
DERIVED = {
    "core.num.error.instDecidableEqParseIntError",
    "core.num.niche_types.instDecidableEqNonZeroUsizeInner",
    "core.num.niche_types.instDecidableEqNonZeroUsizeInner.decEq",
    "core.num.nonzero.instDecidableEqNonZero",
    "core.num.nonzero.instDecidableEqNonZero.decEq",
    "core.str.error.instDecidableEqUtf8Error",
    "core.str.error.instDecidableEqUtf8Error.decEq",
    "num_bigint.biguint.instInhabitedBigUint",
    "num_bigint.instDecidableEqBigIntErrorKind",
    "num_bigint.instDecidableEqParseBigIntError",
    "num_bigint.instDecidableEqParseBigIntError.decEq",
    "num_bigint.instInhabitedBigIntErrorKind",
    "num_bigint.instInhabitedParseBigIntError",
}
# Specialisations: the row and the equation relating its closure half to the extracted body.
SPECIALISED = {
    "core.bool.Bool.thenTupleliteralclosure":
        "Leap.Refinement.Models.thenTupleliteralclosure_eq_extracted; the library's bool::then compared generically",
}


def classes():
    """Each classed row's class and evidence."""
    rows = {}
    for n, thm in DELEGATIONS.items():
        rows[n] = ("boundary delegation", f"BoundaryDelegations.{thm}")
    for n, why in CONTRACTS.items():
        rows[n] = ("contract row", why)
    for n, (direct, why) in SPECIFIED.items():
        rows[n] = ("by specification", f"{why}; rests on the direct row {direct}")
    for n in UNUSED:
        rows[n] = ("unused", "no generated body mentions it")
    for n in DERIVED:
        rows[n] = ("Lean-derived instance", "no template name, no generated body mentions it")
    for n, why in SPECIALISED.items():
        rows[n] = ("specialisation", why)
    return rows


def mentions(text, name):
    return re.search(r"(?<![\w.'«»])" + re.escape(name) + r"(?![\w.'«»])", text) is not None


def check(inventory, direct, templates, generated, delegations, host):
    """The classes' premises on the stamped image. `generated` is the text of the generated bodies, `delegations`
    that of `BoundaryDelegations.lean` and `host` that of the host models."""
    errors = []
    rows = classes()
    if stale := sorted(set(rows) - set(inventory)):
        errors.append(f"classed rows that are not linked values: {stale}")
    if compared := sorted(set(rows) & direct):
        errors.append(f"classed rows that are compared directly: {compared}")
    for n, thm in DELEGATIONS.items():
        if not re.search(rf"^theorem {re.escape(thm)}\b", delegations, re.M):
            errors.append(f"{n}: no delegation equation {thm}")
    for n, (row, _) in SPECIFIED.items():
        if row not in direct:
            errors.append(f"{n}: its specification row {row} is not compared directly")
    # Rejecting control: the mention check finds a template the generated kernel calls.
    if not mentions(generated, "std.collections.hash.map.HashMap.get"):
        errors.append("the mention check missed a template the generated bodies call")
    for n in UNUSED | DERIVED:
        if mentions(generated, n):
            errors.append(f"{n}: a generated body mentions it")
    for n in DERIVED:
        if n in templates:
            errors.append(f"{n}: it is a template name")
    for n in SPECIALISED:
        if not re.search(r"^theorem thenTupleliteralclosure_eq_extracted\b", host, re.M):
            errors.append(f"{n}: the closure equation is missing from the host models")
    return errors
