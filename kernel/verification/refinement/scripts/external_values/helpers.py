"""The helper class: linked model-internal definitions related to directly compared declarations through their callers.

A helper (a `StdModel.` or `KernelModel.` definition that is not compared directly) is covered when it has a caller
in the linked inventory and every caller is compared directly or is itself covered; the recursion runs through any
non-direct inventory definition, so intermediates such as `StdModel.takeWhileIterator` count once their own callers
do. Every caller edge of every covered definition must be witnessed in Lean: the callee occurs in the caller's
unfolding equation (or in that of an auxiliary declared under the caller's name). This is a static relation between
definitions; which of a helper's branches the direct cases evaluate is not established here.
"""
from collections import defaultdict
import csv
import subprocess

from check_external_templates import GEN, ROOT

PREFIXES = ("StdModel.", "KernelModel.")
# Helpers outside the class, by reason. Any other uncovered helper fails the gate.
EXCEPTIONS = {
    "KernelModel.FiniteMap.lookup": ("by specification", "HelperRelations.lookup_by_get: hashMap_get_spec under EqSpec and identity borrow"),
    "KernelModel.mapCapacity": ("contract row", "CapacitySites: every capacity value"),
    "KernelModel.mapCapacityVal": ("contract row", "CapacitySites: every capacity value"),
    "KernelModel.mapOrder": ("contract row", "OrderSites: every permutation"),
    "KernelModel.mapOrderVal": ("contract row", "OrderSites: every permutation"),
    "KernelModel.setOrder": ("contract row", "OrderSites: every permutation"),
    "KernelModel.setOrderVal": ("contract row", "OrderSites: every permutation"),
    "StdModel.count": ("blocked by an opaque", "Chars::count's source next, core.str.iter.IteratorChars.next, is an Aeneas Std opaque"),
    "StdModel.countLoop": ("blocked by an opaque", "Chars::count's source next, core.str.iter.IteratorChars.next, is an Aeneas Std opaque"),
}
# Callers that no program can invoke: their trait bound has no implementation in the pinned std or the kernel, and
# the generated kernel does not call them. They do not block their callees and are checked absent from Funs.
UNCALLABLE = {
    "json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.sum": "needs Sum<json::Value>, which nothing implements",
    "core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.sum": "needs Sum<(A, B)>, which std does not implement",
}
# Removing this direct case must leave this helper uncovered: the recursion through an intermediate is load-bearing.
DROP_CONTROL = ("core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.sum", "StdModel.takeWhileNext")

CHECK = '''import Kernel.FunsExternal
import LeapRefinement.Models.Host
open Lean Meta Elab Command

/-- `h` occurs in the unfolding equation of `c` or of a declaration named under `c` that it reaches. -/
partial def mentionsHelper (c h : Name) (fuel : Nat := 4) : MetaM Bool := do
  let some eq ← getUnfoldEqnFor? c (nonRec := true) | return false
  let ty ← inferType (mkConst eq ((← getConstInfo c).levelParams.map mkLevelParam))
  if ty.containsConst (· == h) then return true
  if fuel == 0 then return false
  for aux in ty.getUsedConstants do
    if c.isPrefixOf aux && aux != c && (← mentionsHelper aux h (fuel - 1)) then return true
  return false

run_cmd liftTermElabM do
  let pairs : List (Name × Name) := [
    {pairs}]
  let missing ← pairs.filterM fun (c, h) => return !(← mentionsHelper c h)
  unless missing.isEmpty do throwError m!"caller edges without a witness: {missing}"
  -- Rejecting control: a definition a caller does not use is not found in its equation.
  if ← mentionsHelper `std.collections.hash.map.HashMap.clear `StdModel.all then
    throwError "the edge check accepted an unused helper"
  logInfo m!"{pairs.length} caller edges witnessed"
'''


def covered_set(inventory, direct, callers):
    covered = set()
    candidates = set(inventory) - direct
    while True:
        new = {n for n in candidates - covered if callers[n] and all(c in direct or c in covered for c in callers[n])}
        if not new:
            return covered
        covered |= new


def check(output, inventory, direct):
    """Write helper-coverage.tsv and helper-edges.tsv, witness the edges in Lean, and return the errors."""
    callers = defaultdict(set)
    for name, row in inventory.items():
        for dep in row["deps"]:
            if dep != name and dep in inventory:
                callers[dep].add(name)
    funs = (GEN / "Funs.lean").read_text()
    errors = [f"an uncallable caller is called by the generated kernel: {n}" for n in UNCALLABLE if n in funs]
    errors += [f"unknown uncallable caller {n}" for n in UNCALLABLE if n not in inventory]
    direct = direct | (set(UNCALLABLE) & set(inventory))
    covered = covered_set(inventory, direct, callers)
    helpers = sorted(n for n, row in inventory.items()
                     if n.startswith(PREFIXES) and not row["projection"] and n not in direct)
    uncovered = []
    counts = defaultdict(int)
    with (output / "helper-coverage.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("helper", "class", "callers", "blocking_callers", "reason"))
        for h in helpers:
            blocking = sorted(c for c in callers[h] if c not in direct and c not in covered)
            if h in covered:
                kind, reason = "covered through callers", ""
            elif h in EXCEPTIONS:
                kind, reason = EXCEPTIONS[h]
            else:
                kind, reason = "uncovered", ""
                uncovered.append(h)
            counts[kind] += 1
            writer.writerow((h, kind, ",".join(sorted(callers[h])), ",".join(blocking), reason))
    if stale := sorted(set(EXCEPTIONS) - set(helpers) | (set(EXCEPTIONS) & covered)):
        errors.append(f"helper exceptions that are not uncovered helpers: {stale}")
    caller, helper = DROP_CONTROL
    if helper not in covered or helper in covered_set(inventory, direct - {caller}, callers):
        errors.append(f"the drop control did not reject: {helper} without the direct case {caller}")
    edges = sorted((c, n) for n in covered for c in callers[n] if c not in UNCALLABLE)
    with (output / "helper-edges.tsv").open("w") as stream:
        stream.writelines(f"{c}\t{n}\n" for c, n in edges)
    lean = output / "HelperEdges.lean"
    lean.write_text(CHECK.replace("{pairs}", ",\n    ".join(f"(`{c}, `{n})" for c, n in edges)))
    proc = subprocess.run(["lake", "env", "lean", str(lean)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / "helper-edges.log").write_text(proc.stdout)
    if proc.returncode:
        errors.append(f"helper edge check failed: {output / 'helper-edges.log'}")
    print(f"{len(helpers)} helpers: " + ", ".join(f"{n} {k}" for k, n in sorted(counts.items()))
          + f"; {len(edges)} caller edges witnessed in Lean (exit {proc.returncode}); drop control: {caller} → {helper};"
          + f" {len(UNCALLABLE)} uncallable callers absent from the generated kernel")
    if uncovered:
        errors.append(f"helpers without a covering caller relation: {', '.join(uncovered)}")
    return errors
