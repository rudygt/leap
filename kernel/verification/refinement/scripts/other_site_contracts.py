#!/usr/bin/env python3
"""On Boat, run lake build TransferProofs Layered.Stateful.EvalPollSimBind and
build the mapping's modules before running this script.

Run python3 scripts/other_site_contracts.py to report run statements over the
current OTHER set. A contract entry lists its theorems under a canonical Twin
body.
Each reply-level theorem needs a Twin-run bridge in the same list item.
Statement matches and transitive axiom status are reported separately.
"""

from collections import defaultdict
import hashlib
import subprocess
import tomllib

from run_contracts import inspect_declarations, run_lean
from transfer_inventory import (
    HERE, TRANSFER_SITES, identify_instances, read_inventory, source_name, transitive_sites,
)


def run_matches(name, checks, instance):
    if not name or checks[name][0] in {"missing", "not-theorem"}:
        return {}
    return {instance(raw): mode for raw, mode in checks[name][2]}


def check_item(body, item, checks, candidates, instance):
    contract = item["theorem"]
    bridge = item.get("bridge")
    for role, name in (("contract", contract), ("bridge", bridge)):
        if name and checks[name][0] in {"missing", "not-theorem"}:
            print("BAD_DECLARATION", body, role, name, checks[name][0], sep="\t")
    if any(checks[name][0] in {"missing", "not-theorem"} for name in (contract, bridge) if name):
        return "missing-declaration"

    run_theorem = bridge or contract
    if body not in candidates:
        print("RUN_MISMATCH", body, run_theorem, *sorted(candidates), sep="\t")
        return "run-mismatch"

    callbacks = [
        (role, name, instance(raw), mode)
        for role, name in (("contract", contract), ("bridge", bridge))
        if name
        for raw, mode in checks[name][3]
    ]
    if callbacks:
        for role, name, cb_body, mode in callbacks:
            print("CALLBACK", body, role, name, cb_body, mode, sep="\t")
        return "callback"

    print("RUN_MATCH", body, run_theorem, candidates[body], sep="\t")
    return "statement-present"


def main():
    mapping_text = (HERE / "other_site_contracts.toml").read_text()
    mapping = tomllib.loads(mapping_text)
    entries = mapping["contracts"]
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=HERE.parent, text=True).strip()
    print("HEAD", head, sep="\t")
    print("MAPPING_SHA256", hashlib.sha256(mapping_text.encode()).hexdigest(), sep="\t")
    raw = run_lean("TransferInventory.lean")
    roots, raw_bodies, aliases, _, _ = read_inventory(raw)
    _, bodies, instance = identify_instances(roots, raw_bodies, aliases)
    others = {body: sites - TRANSFER_SITES for body, sites in transitive_sites(bodies).items()
              if sites - TRANSFER_SITES}
    names = {
        name for entry in entries.values() for item in entry["theorems"]
        for name in (item["theorem"], item.get("bridge")) if name
    }
    checks = inspect_declarations(mapping["modules"], names)
    for name, (status, axioms, _, _) in sorted(checks.items()):
        print("AXIOMS", name, status, *sorted(set(axioms)), sep="\t")

    contracts_by_body = defaultdict(list)
    for body, entry in sorted(entries.items()):
        if body not in others:
            print("STALE_KEY", body, *(item["theorem"] for item in entry["theorems"]), sep="\t")
            continue
        for item in entry["theorems"]:
            candidates = run_matches(item.get("bridge") or item["theorem"], checks, instance)
            contracts_by_body[body].append((item, candidates))

    sources = defaultdict(set)
    statement_bodies = set()
    for body, sites in sorted(others.items()):
        source = source_name(body)
        sources[source].add(body)
        matches = []
        for item, candidates in contracts_by_body[body]:
            status = check_item(body, item, checks, candidates, instance)
            contract, bridge = item["theorem"], item.get("bridge", "")
            matches.append(status)
            print("STATEMENT", body, status, contract, checks[contract][0], bridge,
                  checks[bridge][0] if bridge else "", sep="\t")
        if "statement-present" in matches:
            status = "statement-present"
            statement_bodies.add(body)
        else:
            status = "mapped-without-match" if matches else "unmapped"
        for site in sorted(sites):
            print("OTHER", site, source, body, status, sep="\t")

    print("SUMMARY", "statements_by_instance", len(statement_bodies), len(others), sep="\t")
    print("SUMMARY", "statements_by_source",
          sum(instances <= statement_bodies for instances in sources.values()), len(sources), sep="\t")


if __name__ == "__main__":
    main()
