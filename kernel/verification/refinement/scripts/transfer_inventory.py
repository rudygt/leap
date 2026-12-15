#!/usr/bin/env python3
"""On Boat, run lake build TransferProofs Layered.Stateful.EvalPollSimBind
Layered.Stateful.DagSim +Layered.Theorem before python3 scripts/transfer_inventory.py [--check].

The TSV lists body instantiations and source names. BODY levels are the longest
call paths above Accessors, counting a recursive component once. A SOURCE
level is the maximum across its instantiations. OTHER lists each reached site
outside the row-T boundary separately. A conditional equation adds premises
beyond cursor legality and the flat-base, arena or term-store invariants. AUXILIARY rows
are local mutual members and dispatchers, which contribute edges and sites.
UNREACHED_SPECIALIZATION lists extra instances of a reached equation.
UNREACHED_PROOF lists equations whose instances are all outside the walk.
BORROW_RECORD lists reviewed assignments to a consuming row and the status
of each declaration. Candidate totals include the recorded instances.
"""

import argparse
from collections import defaultdict, deque
from dataclasses import dataclass, field
from functools import cache
from pathlib import Path
import re
import sys
import tempfile


from run_contracts import run_lean
from transfer_borrows import check_borrow_mapping


HERE = Path(__file__).resolve().parent
TWIN_PREFIX = "Leap.Host.Twin.Body."
SITE_PREFIX = "Leap.Statement.PureSite."
TRANSFER_SITES = {"arcGetMut", "pagesGet"}
MODULE_SUFFIX = re.compile(r"\.LeapRefinement\.Host\.Twin\.Bodies\.L\d+_\d+$")
INSTANCE_SUFFIX = re.compile(r"\.i\d+$")


@dataclass
class Body:
    calls: set[str] = field(default_factory=set)
    sites: set[str] = field(default_factory=set)
    recursive: bool = False
    auxiliary: bool = False
    entries: set[str] = field(default_factory=set)


@dataclass(frozen=True)
class Equation:
    name: str
    kind: str
    status: str
    sources: tuple[str, ...]
    bodies: tuple[str, ...]


def read_inventory(output: str):
    roots = set()
    raw_bodies = {}
    export_roots = defaultdict(set)
    entries = defaultdict(set)
    aliases = {}
    equations = []
    for line in output.splitlines():
        tag, *columns = line.split("\t")
        if tag == "ROOT":
            roots.add(columns[0])
        elif tag == "EXPORT_ROOT":
            export, root = columns
            roots.add(root)
            export_roots[export].add(root)
        elif tag == "ENTRY":
            body, entry = columns
            entries[body].add(entry)
        elif tag == "BODY":
            name, recursive, auxiliary, sites, calls = columns
            raw_bodies[name] = Body(
                set(calls.split()),
                {site.removeprefix(SITE_PREFIX) for site in sites.split()},
                recursive == "true",
                auxiliary == "true",
            )
        elif tag == "ALIAS":
            alias, target = columns
            aliases[alias] = target
        elif tag == "PROOF":
            name, kind, status, sources, bodies = columns
            equations.append(Equation(name, kind, status, tuple(sources.split()), tuple(bodies.split())))
    if not roots or roots - raw_bodies.keys():
        raise ValueError("the Lean inventory did not enumerate all program entry bodies")
    for body, returning in entries.items():
        raw_bodies[body].entries.update(returning)
    return roots, raw_bodies, aliases, equations, export_roots


def identify_instances(roots, raw_bodies, aliases):
    @cache
    def instance(name):
        seen = set()
        while name in aliases:
            if name in seen:
                raise ValueError(f"Twin body alias cycle at {name}")
            seen.add(name)
            name = aliases[name]
        # The instance hash identifies a specialization across emitted modules.
        return MODULE_SUFFIX.sub("", name.removeprefix(TWIN_PREFIX))

    bodies = defaultdict(Body)
    for name, body in raw_bodies.items():
        key = instance(name)
        entry = bodies[key]
        entry.calls.update(instance(callee) for callee in body.calls if instance(callee) != key)
        entry.sites.update(body.sites)
        entry.entries.update(instance(returning) for returning in body.entries)
        entry.recursive |= body.recursive
        entry.auxiliary |= body.auxiliary

    # A forwarding alias is only the name of its target. All callable nodes have a definition.
    for body in bodies.values():
        if unresolved := (body.calls | body.entries) - bodies.keys():
            raise ValueError(f"unresolved Twin body dependencies: {', '.join(sorted(unresolved))}")
    return {instance(root) for root in roots}, dict(bodies), instance


def transitive_sites(bodies):
    callers = defaultdict(set)
    reached = {name: set(body.sites) for name, body in bodies.items()}
    for name, body in bodies.items():
        for callee in body.calls:
            callers[callee].add(name)
    pending = deque(name for name, sites in reached.items() if sites)
    while pending:
        name = pending.popleft()
        for caller in callers[name]:
            if new_sites := reached[name] - reached[caller]:
                reached[caller].update(new_sites)
                pending.append(caller)
    return reached


def call_levels(graph, accessors):
    """Give each mutually recursive component one level, with Accessors at level zero."""
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 2 * len(graph) + 100))
    stack, index, low, component = [], {}, {}, {}
    on_stack = set()
    groups = []

    def visit(name):
        index[name] = low[name] = len(index)
        stack.append(name)
        on_stack.add(name)
        for callee in sorted(graph[name]):
            if callee not in index:
                visit(callee)
                low[name] = min(low[name], low[callee])
            elif callee in on_stack:
                low[name] = min(low[name], index[callee])
        if low[name] == index[name]:
            group = set()
            while True:
                member = stack.pop()
                on_stack.remove(member)
                component[member] = len(groups)
                group.add(member)
                if member == name:
                    break
            groups.append(group)

    for name in sorted(graph):
        if name not in index:
            visit(name)

    @cache
    def level(group_id):
        group = groups[group_id]
        if group <= accessors:
            return 0
        dependencies = {component[callee] for name in group for callee in graph[name]} - {group_id}
        return 1 + max(map(level, dependencies), default=0)

    return {name: level(group_id) for name, group_id in component.items()}


def source_name(body):
    return INSTANCE_SUFFIX.sub("", body)


def equation_index(equations, instance):
    indexed = defaultdict(list)
    unmatched = []
    for equation in equations:
        matched = False
        for body in sorted({instance(name) for name in equation.bodies}):
            if source_name(body) in equation.sources:
                indexed[body].append(equation)
                matched = True
        if not matched and equation.kind == "transfer":
            unmatched.append(equation.name)
    return indexed, unmatched


def transfer_candidates(bodies, sites, indexed):
    scoped = {name for name, effects in sites.items() if effects and effects <= TRANSFER_SITES}
    accessors = {
        name for name in scoped
        if any(e.kind == "accessor" and e.status == "clean" for e in indexed[name])
    }
    auxiliaries = {name for name in scoped if bodies[name].auxiliary}
    transfers = scoped - accessors - auxiliaries
    proved = {
        name for name in transfers
        if any(e.kind == "transfer" and e.status == "clean" for e in indexed[name])
    }
    return scoped, accessors, auxiliaries, transfers, proved


def reached_from(roots, bodies):
    reached = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name in reached:
            continue
        reached.add(name)
        pending.extend(bodies[name].calls | bodies[name].entries)
    return reached


def report_exports(reached, indexed, in_scope, proved, recorded):
    groups = {**reached, "shared": set.intersection(*reached.values())}
    for export, members in groups.items():
        required = in_scope & members
        covered = proved & members
        missing = required - covered
        equations = defaultdict(set)
        for name in covered:
            for equation in indexed[name]:
                if equation.kind == "transfer" and equation.status == "clean":
                    equations[equation.name].add(name)
        shared_coverage = set().union(*(names for names in equations.values() if len(names) > 1))
        report = {
            "reached_instantiations": len(members),
            "required_instantiations": len(required),
            "covered_instantiations": len(covered),
            "missing_instantiations": len(missing),
            "missing_sources": len({source_name(name) for name in missing}),
            "missing_with_conditional_equation": sum(
                any(e.kind == "transfer" and e.status == "conditional" for e in indexed[name])
                for name in missing
            ),
            "recorded_borrow_instantiations": len(recorded & members),
            "covering_equations": len(equations),
            "covered_by_shared_equation": len(shared_coverage),
        }
        for metric, count in report.items():
            print("SUMMARY", f"export.{export}.{metric}", count, sep="\t")


def write_report(roots, bodies, indexed, unmatched, canonical, reached):
    sites = transitive_sites(bodies)
    scoped, accessors, auxiliaries, transfers, proved = transfer_candidates(bodies, sites, indexed)
    levels = call_levels({name: bodies[name].calls & scoped for name in scoped}, accessors)
    records, invalid = check_borrow_mapping(roots, bodies, sites, transfers, proved, canonical)
    recorded = set(records)
    in_scope = transfers - recorded
    sources = defaultdict(set)
    for name in transfers:
        sources[source_name(name)].add(name)

    for name in sorted(auxiliaries):
        print("AUXILIARY", levels[name], name, sep="\t")
    for name in sorted(accessors):
        lemmas = sorted(e.name for e in indexed[name] if e.kind == "accessor" and e.status == "clean")
        print("ACCESSOR", source_name(name), name, *lemmas, sep="\t")
    for name in sorted(transfers, key=lambda n: (levels[n], n)):
        status = "present" if name in proved else "recorded" if name in recorded else "missing"
        shape = "recursive" if bodies[name].recursive else "nonrecursive"
        lemmas = sorted(f"{e.name}({e.status})" for e in indexed[name] if e.kind == "transfer")
        print("BODY", levels[name], status, shape, source_name(name), name, *lemmas, sep="\t")
    source_levels = {name: max(levels[body] for body in instances) for name, instances in sources.items()}
    for name in sorted(sources, key=lambda n: (source_levels[n], n)):
        instances = sources[name]
        exact = instances & proved
        moved = instances & recorded
        if instances - (exact | moved):
            status = "missing"
        elif not moved:
            status = "present"
        else:
            status = "recorded" if not exact else "mixed"
        print("SOURCE", source_levels[name], status, name, len(exact), len(instances), len(moved), sep="\t")

    other_by_site = defaultdict(list)
    for name, effects in sorted(sites.items()):
        for site in effects - TRANSFER_SITES:
            other_by_site[site].append(name)
    for site, instances in sorted(other_by_site.items()):
        for name in instances:
            print("OTHER", site, source_name(name), name, sep="\t")
    reached_equations = {equation.name for name in bodies for equation in indexed.get(name, ())}
    unreached_proofs = set()
    for name in sorted(indexed.keys() - bodies.keys()):
        for equation in sorted(indexed[name], key=lambda e: e.name):
            if equation.kind != "transfer":
                continue
            if equation.name in reached_equations:
                print("UNREACHED_SPECIALIZATION", name, equation.name, equation.status, sep="\t")
            else:
                print("UNREACHED_PROOF", name, equation.name, equation.status, sep="\t")
                unreached_proofs.add(equation.name)
    for name in sorted(unmatched):
        print("UNMATCHED_PROOF", name, sep="\t")

    missing = in_scope - proved
    missing_recursive = sum(bodies[name].recursive for name in missing)
    required_sources = [instances - recorded for instances in sources.values() if instances - recorded]
    sources_proved = sum(instances <= proved for instances in required_sources)
    print("SUMMARY", "program_roots", len(roots), sep="\t")
    print("SUMMARY", "reached_instantiations", len(bodies), sep="\t")
    print("SUMMARY", "accessor_instantiations", len(accessors), sep="\t")
    print("SUMMARY", "transfer_auxiliaries", len(auxiliaries), sep="\t")
    print("SUMMARY", "other_site_instantiations", sum(bool(effects - TRANSFER_SITES) for effects in sites.values()), sep="\t")
    print("SUMMARY", "transfer_candidates", len(transfers), len(sources), sep="\t")
    print("SUMMARY", "borrow_recorded_boundaries", sum("boundary" not in entry for entry in records.values()), sep="\t")
    print("SUMMARY", "borrow_recorded_callers", sum("boundary" in entry for entry in records.values()), sep="\t")
    print("SUMMARY", "transfer_instantiations", len(proved), len(in_scope), sep="\t")
    print("SUMMARY", "transfer_sources", sources_proved, len(required_sources), sep="\t")
    print("SUMMARY", "missing_recursive_instantiations", missing_recursive, sep="\t")
    print("SUMMARY", "missing_nonrecursive_instantiations", len(missing) - missing_recursive, sep="\t")
    missing_source_shapes = defaultdict(set)
    for name in missing:
        missing_source_shapes[source_name(name)].add(bodies[name].recursive)
    print("SUMMARY", "missing_recursive_sources", sum(v == {True} for v in missing_source_shapes.values()), sep="\t")
    print("SUMMARY", "missing_nonrecursive_sources", sum(v == {False} for v in missing_source_shapes.values()), sep="\t")
    print("SUMMARY", "missing_mixed_sources", sum(len(v) == 2 for v in missing_source_shapes.values()), sep="\t")
    for site, instances in sorted(other_by_site.items()):
        print("SUMMARY", f"other_site.{site}", len(instances), sep="\t")
    report_exports(reached, indexed, in_scope, proved, recorded)
    return missing, unreached_proofs, invalid


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail on missing transfers, invalid borrow records, or wholly unreached proofs")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="leap-transfer-inventory-") as directory:
        probe = Path(directory) / "ExportInventory.lean"
        probe.write_text(
            "import Layered.Stateful.DagSim\nimport Layered.Theorem\n"
            + (HERE / "TransferInventory.lean").read_text()
        )
        output = run_lean(probe, {"LEAP_TRANSFER_EXPORTS": "both"})
    roots, raw_bodies, aliases, equations, export_roots = read_inventory(output)
    if len(export_roots) != 2:
        raise ValueError("the Lean inventory did not enumerate both exports")
    for line in output.splitlines():
        if line.startswith("EXPORT\t"):
            print(line)
    roots, bodies, instance = identify_instances(roots, raw_bodies, aliases)
    reached = {
        export: {instance(name) for name in reached_from(entries, raw_bodies)}
        for export, entries in export_roots.items()
    }
    if set.union(*reached.values()) != bodies.keys():
        raise ValueError("the export roots do not account for every walked body")
    indexed, unmatched = equation_index(equations, instance)
    missing, unreached_proofs, invalid = write_report(roots, bodies, indexed, unmatched, instance, reached)
    return int(args.check and bool(missing or unreached_proofs or invalid))


if __name__ == "__main__":
    sys.exit(main())
