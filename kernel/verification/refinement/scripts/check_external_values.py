#!/usr/bin/env python3
"""Evaluate external values against the stamped Rust kernel and its locked crates."""
import argparse
import csv
from pathlib import Path
import re
import subprocess
import sys

from external_values import controls, coverage, helpers, reserve_classes
from external_values.stamped import build_stamp, example_source, stamped_kernel

from check_external_templates import GEN, ROOT, linked_declarations, parse_template_decls, split_binders_and_type


def kernel_values(decls, linked):
    """Build Rust paths for crate constants implemented by a linked value."""
    result = []
    for name, signature in decls:
        if linked[name][0] not in {"def", "abbrev", "opaque"} or not name.rsplit(".", 1)[-1].isupper():
            continue
        if not re.fullmatch(r"[a-zA-Z_]\w*(?:\.\w+)*", name):
            raise ValueError(f"unhandled Rust constant name {name}")
        match = re.fullmatch(r": Result Std\.(Usize|U8|U16|U32|U64|U128)", signature)
        if not match:
            raise ValueError(f"unhandled Rust constant type for {name}: {signature}")
        ty = match[1].lower()
        rust_path = name.replace(".", "::")
        result.append(f'    check("{name}", "", format!("ok {{}}#{ty}", {rust_path}));')
    return "fn check_kernel_constants() {\n" + "\n".join(result) + "\n}\n"


def lean_comparison(name, equation):
    if equation.startswith(("#guard ", "example ")):
        return equation
    call, reply = equation.split(" = ", 1)
    if name.startswith(("core.num.", "rustc_hash.FxHasher.")):
        # usize literals above 2^32 are admitted only on the pinned 64-bit target.
        call = re.sub(r"(\d+)#usize", r"(UScalar.mk (BitVec.ofNat _ \1))", call)
        expected = re.sub(r"(\d+)#usize", r"(UScalar.mk (BitVec.ofNat _ \1))", reply.removeprefix("ok "))
        return f"#guard ({call}).reducesTo {expected}"
    if name.startswith(("Pair.", "TupleVUT.", "std.collections.hash.")):
        defs = [name, "bind_ok"]
        if name.startswith("std.collections.hash."):
            defs.append("KernelModel.FiniteMap.empty")
        if ".set." in name:
            defs.append("std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default")
        return f"example : {equation} := by simp [{', '.join(defs)}]"
    return f"example : {equation} := by rfl"


def linked_case(index, target, equation):
    label = f"ExternalValueCase.c{index}"
    if equation.startswith("#guard "):
        commands = [equation, f"noncomputable def {label} : Bool := {equation.removeprefix('#guard ')}"]
    elif equation.startswith("example "):
        commands = [f"theorem {label} {equation.removeprefix('example ')}"]
    else:
        raise ValueError(f"unrecognized comparison: {equation}")
    return [*commands, f"#check_case_reference {label} {target}"]


def expected_side(name, equation):
    if equation.endswith(" /- asserted Rust property -/"):
        return "explicit Rust property assertion"
    if name in {"core.mem.drop", "rustc_hash.FxBuildHasher.Insts.CoreCloneClone.clone"}:
        return "literal unit outcome after Rust call"
    if name in {"alloc.vec.Vec.reserve", "smallvec.SmallVec.with_capacity"}:
        return "literal branch backed by Rust capacity assertions"
    if "(refused : core.ops.function.FnOnce Unit " in equation:
        return "refusal inferred from Rust callback invocation"
    return "probe observation"


def evaluate_cases(output, records, probe):
    prelude = probe.with_name("prelude.lean").read_text() + "\n" + probe.with_name("CaseReferences.lean").read_text()
    control = output / "Mistag.lean"
    first_target = records[0][0]
    control.write_text(prelude + "\n" + "\n".join(linked_case(0, first_target, "#guard true")) + "\n")
    proc = subprocess.run(["lake", "env", "lean", str(control)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / "Mistag.log").write_text(proc.stdout)
    expected = f"comparison does not reference {first_target}"
    diagnostics = re.findall(r"^.*?\.lean:(\d+):\d+: error: (.*)", proc.stdout, re.M)
    if proc.returncode != 1 or diagnostics != [(str(len(control.read_text().splitlines())), expected)]:
        raise ValueError(f"mistag control failed: {output / 'Mistag.log'}")

    lines = prelude.splitlines()
    spans = []
    for index, (name, equation) in enumerate(records):
        start = len(lines) + 1
        lines.extend(linked_case(index, name, lean_comparison(name, equation)))
        spans.append(range(start, len(lines) + 1))
    marker = "Completed all external value cases"
    lines.append(f'#eval IO.println "{marker}"')
    path = output / "ExternalValues.lean"
    path.write_text("\n".join(lines) + "\n")
    proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / "equations.log").write_text(proc.stdout)
    failures = {int(i) for i in re.findall(r"^.*?\.lean:(\d+):\d+: error", proc.stdout, re.M)}
    covered = range(spans[0].start, spans[-1].stop)
    incomplete = proc.stdout.splitlines().count(marker) != 1 or (
        proc.returncode != 0 and (proc.returncode != 1 or not failures or any(i not in covered for i in failures))
    )
    verified = {name for name, _ in records}
    with (output / "cases.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("line", "symbol", "elaboration", "Rust_equation", "expected_side"))
        for (name, eq), span in zip(records, spans, strict=True):
            status = "incomplete" if incomplete else "rejected" if any(i in failures for i in span) else "checked"
            if status != "checked":
                verified.discard(name)
            writer.writerow((span.start, name, status, eq, expected_side(name, eq)))
    print(f"Rust comparison elaboration exit={proc.returncode} across {len(records)} equations", flush=True)
    return verified


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory for the Rust results and checked Lean equations")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    stamp = build_stamp()
    subprocess.run(["lake", "build", "Kernel.FunsExternal", "LeapRefinement.Models.Host"], cwd=ROOT, check=True)
    for lemma in ("ReserveBounds.lean", "TakeWhileSite.lean", "CapacitySites.lean", "OrderSites.lean", "RecursorCountSite.lean", "HelperRelations.lean", "TypeFields.lean", "BoundaryDelegations.lean"):
        subprocess.run(["lake", "env", "lean", str(Path(__file__).parent / "external_values" / lemma)],
                       cwd=ROOT, check=True)
    subprocess.run([sys.executable, str(Path(__file__).with_name("check_loader_values.py"))], cwd=ROOT, check=True)
    loader_table = ROOT / ".lake/build/loader-value-coverage.tsv"
    (output / "loader-value-coverage.tsv").write_bytes(loader_table.read_bytes())
    with loader_table.open() as stream:
        loader_rows = list(csv.DictReader(stream, delimiter="\t"))
    loader_direct = {row["name"] for row in loader_rows if row["comparison"] == "direct on listed cases"}
    inventory, sources, manual = coverage.get_inventory(output)
    decls, _ = parse_template_decls(GEN / "FunsExternal_Template.lean")
    _, linked = linked_declarations()
    required = {name for name, signature in decls
                if linked[name][0] in {"def", "abbrev", "opaque"}
                and "→" not in split_binders_and_type(signature)[1]}
    probe = Path(__file__).parent / "external_values" / "probe.rs"
    with stamped_kernel() as kernel:
        example = example_source(kernel, "external_values")
        with (example / "storage.rs").open("a") as source:
            source.write("\npub(crate) fn dense_probe_words(idx: &packed::DenseIndex) -> &[u32] { idx.as_slice() }\n")
        with (example / "flat.rs").open("a") as source:
            source.write("\npub(crate) fn loaded_probe_section(b: Backing, r: std::ops::Range<usize>) -> Data { Data::Loaded(Mapped(b), r) }\n")
        (example / "main.rs").write_text(probe.read_text() + kernel_values(decls, linked))
        with (output / "rust-values.tsv").open("w") as results:
            subprocess.run(["rustup", "run", "nightly-2026-09-17", "cargo", "run", "--quiet", "--locked", "--release", "--example", "external_values"],
                           cwd=kernel, stdout=results, env=reserve_classes.RELEASE_ENV, check=True)
    records = [line.split("\t") for line in (output / "rust-values.tsv").read_text().splitlines()]
    if not records or any(len(row) != 2 for row in records):
        raise ValueError("invalid Rust comparison inventory")
    names = {name for name, _ in records}
    if unknown := names - set(inventory):
        raise ValueError(f"unlinked Rust probes: {sorted(unknown)}")
    controls.verify(output, records, lean_comparison)
    reserve_classes.measure(output)
    reserve_classes.check(output)
    signed_pin = stamp["mode"] == "whole" and stamp["patches"] == "none" and stamp["commit"] in {
        "1d988be105822da7e1cda92e28e1d33d00f58ad9",
        "3de74e29405f660a5e37de38938d4336686ab645",
    }
    relations = {reserve_classes.MODEL: "reserve-classes.tsv"} if signed_pin else {}
    verified = evaluate_cases(output, records, probe)
    errors = []
    if verified != names:
        errors.append(f"Rust/linked equations failed: {output / 'equations.log'}")
    conditional = {row["name"]: row["comparison"] for row in loader_rows
                   if row["comparison"] in {"conditional on backing interpretation", "opaque error constructor interpretation"}}
    conditional["parse.artifact.io.section_hash"] = "conditional on BLAKE3 interpretation"
    verified |= loader_direct
    print(f"Coverage on stamped Rust {stamp['commit']} includes {len(loader_direct)} names from the loader comparisons.")
    missing, outstanding = coverage.write_coverage(output, verified, relations, inventory, sources, manual, required, conditional)
    errors.extend(helpers.check(output, inventory, verified, {name for name, _ in decls}, stamp["commit"]))
    classified = {}
    for name, equation in records:
        if name in verified:
            category = expected_side(name, equation)
            symbols, count = classified.get(category, (set(), 0))
            symbols.add(name)
            classified[category] = symbols, count + 1
    for category, (symbols, count) in sorted(classified.items()):
        print(f"{category}: {count} equations across {len(symbols)} declarations")
    if missing or (required - verified):
        errors.append("missing Rust comparisons for values or literal bodies: " + ", ".join(sorted(set(missing) | (required - verified))))
    if outstanding:
        detail = ", ".join(f"{len(names)} {method}" for method, names in sorted(outstanding.items()))
        errors.append(f"Linked values awaiting direct comparison or a reviewed relation: {detail}. "
                      f"See {output / 'linked-value-coverage.tsv'}")
    if not signed_pin:
        errors.append("the signed map reserve row covers the unpatched whole 1d988be105 and 3de74e2940 images; see reserve-classes.tsv for its exact mismatches")
    if errors:
        sys.exit("\n".join(errors))
    print(f"{stamp['commit']} {len(records)} Rust/Lean equations across {len(names)} declarations")


if __name__ == "__main__":
    main()
