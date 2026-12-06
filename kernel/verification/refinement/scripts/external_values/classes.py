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
* `unused`: a template name that no generated declaration of `Kernel.Types` or `Kernel.Funs` uses, in its type, its
  body or a recursor rule (the elaborated walk of `UNUSED_CHECK`, with a constant the generated kernel uses as its
  rejecting control). For a field read only by comparison fixtures the walk also rejects a projection node on its
  structure and a use of the structure's constructor or eliminators.
* `Lean-derived instance`: an instance Lean derives on a model type; it has no Rust counterpart, is no template name
  and no generated declaration uses it (the same walk).
* `specialisation`: a library function specialised to a kernel closure; the library half is compared generically in
  the probe (`bool::then` runs its closure exactly on `true`), the closure half by a checked equation to the
  extracted body.
"""
import re
import subprocess

from check_external_templates import ROOT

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
# Each key names its row in host-refinement.md. The loader gate checks the linked
# equation and the observable Rust delegation under the indicated interpretation.
HOST_ROWS = {
    "parse.transaction.CHECKPOINTS": "unique checkpoint static address in each process; the draw moves the counter",
    "limits.NEVER": "static cancellation address distinct from caller flags; its captured token always reads false",
    "flat.Mapped.Insts.CoreCloneClone.clone": "carrier identity; Stable backing across the original and its clones",
    "flat.mapped_bytes": "bytes of a returning observe; the fixture observes one moment under Stable backing",
    "flat.bad": "arbitrary message relative to invalidDataError; Rust InvalidData and display",
    "flat.Rejection.into_io": "all fourteen Rust kind/display observations, including the EOF constructor",
    "snapshot.thaw.refused": "arbitrary message relative to otherError; both generated literals and Rust kind/display",
    "parse.artifact.io.section_hash": "exact slice and 32-byte result of blake3Digest; Rust delegates to locked BLAKE3",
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
# Fields read only by comparison fixtures: no directly compared definition and no generated declaration reads them.
FIXTURE_FIELDS = {"num_bigint.ParseBigIntError.kind"}
# Fields whose observers are related in `TypeFields.lean`: the field and the relating theorems.
OBSERVED = {
    "KernelModel.FiniteMap.entries": ("map_len_entries", "map_get_contents"),
    "std.collections.hash.map.HashMap.contents": ("map_len_entries", "map_get_contents"),
    "std.collections.hash.set.HashSet.map": ("set_map_observers",),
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
    for n, why in HOST_ROWS.items():
        rows[n] = ("signed host row", f"host-refinement.md: {n}; {why}")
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


# The walked constants are the generated declarations; the control is a template they call.
CONTROL = "std.collections.hash.map.HashMap.get"
UNUSED_CHECK = """module
import all Kernel.Types
import all Kernel.Funs
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  -- A field is read by naming its projection, through a projection node or by eliminating its structure.
  let structs : List Name := [@STRUCTS@]
  let mut watched : List Name := [
    @NAMES@]
  for st in structs do
    let some (.inductInfo i) := env.find? st | throwError "expected the structure {st}"
    watched := watched ++ i.ctors ++ ([`rec, `casesOn, `recOn].map (st ++ ·)).filter env.contains
  let control : Name := ``@CONTROL@
  let mut found := false
  for (n, c) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? n | continue
    unless [`Kernel.Types, `Kernel.Funs].contains env.allImportedModuleNames[idx.toNat]! do continue
    let mut exprs := [c.type]
    if let some body := c.value? (allowOpaque := true) then exprs := body :: exprs
    if let .recInfo r := c then exprs := exprs ++ r.rules.map (·.rhs)
    for e in exprs do
      let used := e.getUsedConstantsAsSet
      if used.contains control then found := true
      for w in watched do
        if used.contains w then throwError "generated declaration {n} uses {w}"
      if let some (.proj s _ _) := e.find? fun x => match x with | .proj s _ _ => structs.contains s | _ => false then
        throwError "generated declaration {n} projects a field of {s}"
  unless found do throwError "the walk found no use of the control {control}"
  logInfo m!"{watched.length} classed linked values and eliminators are used by no generated declaration"
"""


def unused_walk(output, names):
    """Run the elaborated walk over `Kernel.Types` and `Kernel.Funs`; return its errors."""
    lean = output / "ClassedUnused.lean"
    structs = sorted({n.rsplit(".", 1)[0] for n in FIXTURE_FIELDS})
    lean.write_text(UNUSED_CHECK.replace("@NAMES@", ",\n    ".join(f"``{n}" for n in sorted(names)))
                    .replace("@STRUCTS@", ", ".join(f"``{n}" for n in structs)).replace("@CONTROL@", CONTROL))
    proc = subprocess.run(["lake", "env", "lean", str(lean)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / "classed-unused.log").write_text(proc.stdout)
    return [] if proc.returncode == 0 else [f"classed-unused walk failed: {output / 'classed-unused.log'}"]


def missing_host_evidence(names, checked, plan_rows):
    return set(names) - (checked & plan_rows)


def check(output, inventory, direct, templates, fixtures, delegations, host, typefields, references, plan):
    """The classes' premises on the stamped image: `fixtures` are the comparison fixtures, `delegations`,
    `host` and `typefields` the texts of `BoundaryDelegations.lean`, the host models and `TypeFields.lean`."""
    errors = []
    rows = classes()
    plan_rows = set(re.findall(r"^\| `([^`]+)` \|", plan, re.M))
    if missing := missing_host_evidence(HOST_ROWS, references, plan_rows):
        errors.append(f"signed host rows missing a checked equation or stamped plan row: {sorted(missing)}")
    # Removing either side of the relation must make a real row fail.
    control = "flat.Rejection.into_io"
    for checks, plan_names in ((references - {control}, plan_rows), (references, plan_rows - {control})):
        if control not in missing_host_evidence(HOST_ROWS, checks, plan_names):
            errors.append(f"host-row control accepted {control} without its equation or plan entry")
    if stale := sorted((set(rows) | FIXTURE_FIELDS | set(OBSERVED)) - set(inventory)):
        errors.append(f"classed rows that are not linked values: {stale}")
    if compared := sorted((set(rows) | FIXTURE_FIELDS | set(OBSERVED)) & direct):
        errors.append(f"classed rows that are compared directly: {compared}")
    for n, thm in DELEGATIONS.items():
        if not re.search(rf"^theorem {re.escape(thm)}\b", delegations, re.M):
            errors.append(f"{n}: no delegation equation {thm}")
    for n, thms in OBSERVED.items():
        for thm in thms:
            if not re.search(rf"^theorem {re.escape(thm)}\b", typefields, re.M):
                errors.append(f"{n}: no observer relation {thm}")
    for n, (row, _) in SPECIFIED.items():
        if row not in direct:
            errors.append(f"{n}: its specification row {row} is not compared directly")
    for n in UNUSED - templates:
        errors.append(f"{n}: classed unused but not a template name")
    for n in DERIVED & templates:
        errors.append(f"{n}: classed Lean-derived but a template name")
    for n in FIXTURE_FIELDS:
        readers = {c for c, row in inventory.items() if n in row["deps"] and c != n}
        if not readers or not readers <= fixtures:
            errors.append(f"{n}: read by {sorted(readers - fixtures)} beside the comparison fixtures")
    for n in SPECIALISED:
        if not re.search(r"^theorem thenTupleliteralclosure_eq_extracted\b", host, re.M):
            errors.append(f"{n}: the closure equation is missing from the host models")
    return errors + unused_walk(output, UNUSED | DERIVED | FIXTURE_FIELDS)
