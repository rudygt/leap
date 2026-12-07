#!/usr/bin/env python3
"""Generate typed host instructions and consuming equations from the stamped Lean image."""
import csv
import hashlib
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1] / "refinement"
GEN = ROOT / "generated/Kernel"
sys.path.insert(0, str(ROOT / "scripts"))
from check_external_templates import parse_template_decls, split_binders_and_type


# Monomorphic host operations. The receiver of a wait is selected by the
# generated Dispatched field, including the complete worker outcome type.
BOUNDARIES = {
    "limits.Limits.declaring": "declaring",
    "parse.claim_range": "claim",
    "parse.transaction.next_checkpoint": "draw",
    "parse.checkers.Handle.wait": "wait",
    "parse.checkers.run": "run",
    "parse.catch_worker": "catchWorker",
}


def check_inputs():
    stamp = (ROOT / "inventory/m1-closure.stamp").read_text()
    image = stamp.split("[generated_stamp]\n", 1)[1].split("\n\n", 1)[0]
    if image.splitlines() != (GEN / "Generated.stamp").read_text().splitlines():
        raise ValueError("call-site inventory belongs to a different kernel image")
    for line in stamp.split("[sha256]\n", 1)[1].splitlines():
        digest, name = line.split("  ", 1)
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"input differs from the elaborated inventory: {name}")


def declarations():
    # Aeneas separates declarations by top-level documentation comments. Keep
    # the complete declaring body, including nested branches and line breaks.
    text = (GEN / "Funs.lean").read_text()
    result = {}
    for block in re.split(r"^/-- ", text, flags=re.M)[1:]:
        found = re.search(r"^def\s+([^\s:(]+)", block, re.M)
        if found:
            result[found[1]] = block[found.start():].strip()
    return result


def instructions(bodies):
    with (ROOT / "inventory/m1-callsites.tsv").open() as f:
        edges = {(r["target"], r["caller"]) for r in csv.DictReader(f, delimiter="\t")}
    sites = []
    for target, label in BOUNDARIES.items():
        seen = set()
        for caller, body in bodies.items():
            uses = list(re.finditer(r"(?<![.\w])" + re.escape(target) + r"(?![.\w])", body))
            if not uses:
                continue
            # The compiler tables name mutually recursive groups and their
            # generated proofs; the source body identifies the instruction.
            identity = "Kernel." + caller
            for key in (identity, identity + ".mutual"):
                if (target, key) in edges:
                    seen.add(key)
            for i, use in enumerate(uses):
                parts = caller.split(".")
                tag = label + "_" + "_".join(parts)
                if len(uses) > 1:
                    tag += "_" + str(i)
                sites.append((tag, target, caller))
        expected = {c for t, c in edges if t == target and "._proof_" not in c}
        if seen != expected:
            raise ValueError(f"unmatched compiler edge for {target}: {expected ^ seen}")
    return sites


def split_signature(sig):
    parameters, ty = split_binders_and_type(sig)
    if parameters:
        raise ValueError(f"expected a monomorphic instruction: {sig}")
    parts = ty.split(" → ")
    if not parts[-1].startswith("Result "):
        raise ValueError(f"instruction does not return Result: {sig}")
    return parts[:-1], parts[-1].removeprefix("Result ")


def concrete_arguments(bodies, callee):
    """First dictionary argument at each concrete invocation of a generic caller."""
    uses = []
    for name, body in bodies.items():
        # Restrict to the RHS; the declaration header also names the callee.
        rhs = body.partition(":=")[2]
        for m in re.finditer(re.escape(callee) + r"(?![.\w])\s+(\S+)", rhs):
            inst = m[1]
            if inst not in bodies:
                raise ValueError(f"{name}: unresolved specialization of {callee}: {inst}")
            if inst not in uses:
                uses.append(inst)
    if not uses:
        raise ValueError(f"no concrete invocation of {callee}")
    return uses


def callback_instances(target, caller, body, bodies):
    if target == "parse.checkers.run":
        if caller != "parse.Input.dispatch_loop":
            raise ValueError(f"unexpected run in {caller}")
        return [("run", inst) for inst in concrete_arguments(bodies, "parse.Input.dispatch")]
    if target == "parse.catch_worker":
        m = re.search(r"parse\.catch_worker\s+(?:\(([\w.]+)\s+(\w+)\)|([\w.]+))", body)
        if not m:
            raise ValueError(f"{caller}: unrecognized catch dictionary")
        if m[3] in bodies:
            return [("catch", m[3])]
        dictionary, parameter = m[1], m[2]
        if dictionary not in bodies or parameter != "RangesInst":
            raise ValueError(f"{caller}: unresolved catch dictionary {m[0]}")
        return [("catch", f"({dictionary} {inst})") for inst in concrete_arguments(bodies, caller)]
    return []


def pointwise_body(label, source, implementations, reads=(), *, program=False):
    """Elaborate the implementation type and control flow from the source declaration."""
    family = "body_impl%" if program else "host_impl% signature sourceCall"
    binders = [
        f"    ({arg} : {family} for {callee})"
        for callee, arg in implementations
    ]
    rules = [f"{callee} := {arg}" for callee, arg in implementations] + list(reads)
    print(f"\ndef {label}")
    for binder in binders:
        print(binder)
    print(f"    : {family} for {source} := by")
    print(f"  intros; unfold {source}")
    print("  derive_host_body [" + ",\n    ".join(rules) + "]")


def receive_loop(label, source, tag):
    """The iterator loses one element on every returning recursive branch."""
    print(f"""
def {label} : body_impl% for {source} := by
  intro iter
  generalize he : iter.val = xs
  induction xs generalizing iter with
  | nil =>
    intros
    rw [{source}, dispatchedNextNil iter he]
    simp only [bind_ok, uncurry_apply_pair]
    exact .lift _
  | cons d ds ih =>
    let tail := dispatchedTail iter he
    have hn := dispatchedNextCons iter he
    change alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some d, tail) at hn
    have recur := ih tail (dispatchedTail_val iter he)
    intros
    rw [{source}, hn]
    simp only [bind_ok, uncurry_apply_pair]
    derive_host_body [
      parse.checkers.Handle.wait := fun h =>
        BodyImplementation.read .{tag} h,
      {source} := recur]
""".rstrip())


def counted_worker_loop(label, source, args, changing):
    """Both loops visit each usize position below the fixed upper bound."""
    inputs = " ".join(args)
    carried = " ".join(changing)
    print(f"""
def {label} (checkOne : body_impl% for parse.check_one) :
    body_impl% for {source} := by
  intro {inputs}
  generalize he : stop.val - pos.val = remaining
  induction remaining using Nat.strongRecOn generalizing pos {carried} with
  | ind remaining ih =>
    rw [{source}]
    split
    · rename_i hlt
      change pos.val < stop.val at hlt
      have inc := Leap.Refinement.Models.usize_wrapping_succ_val pos hlt (by scalar_tac)
      have lt : stop.val - (pos.wrapping_add 1#usize).val < remaining := by omega
      have recur := fun {carried} =>
        ih _ lt {carried} (pos.wrapping_add 1#usize) rfl
      simp only [lift, bind_ok]
      derive_host_body [parse.check_one := checkOne, {source} := recur]
    · exact .lift _
""".rstrip())


def retry_loop(bodies, query):
    """Factor a complete pass, including the verifier call and its writeback on retry."""
    if query:
        stem = "query"
        loop = "parse.query.Input.query_loop"
        state = "parse.Input × nbe.Store"
        result = "core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic) × parse.Input"
        fixed = "(params : alloc.vec.Vec U32) (query : parse.query.Query) (n : Usize)"
        args = "params query n"
        mutable = "self"
        def source(first, store):
            return f"{loop} {first} params query n {store}"
        split = ["⟨t, takenTerms⟩", "v", "ck", "e", "⟨r, ck1⟩", "wanted", "⟨t1, store1⟩"]
        end = "ok (r, { self with t := t1 })"
        next_state = "({ self with t := t2 }, store2)"
        rules = [("parse.query.answer", "answer"), ("native.authorized", "authorize")]
        intros = "self params query n store"
    else:
        stem = "declaration"
        loop = "check.check_declaration_loop"
        state = "term.Terms × nbe.Store"
        result = "term.Terms × nbe.Store × core.result.Result Unit (error_ast.Error error.Diagnostic)"
        fixed = "(env1 : env.Environment) (context : synthetic.Context) (d : env.Decl) (value : Option U32) (thm : Bool) (limits1 : limits.Limits)"
        args = "env1 context d value thm limits1"
        mutable = "t"
        def source(first, store):
            return f"{loop} {first} env1 context {store} d value thm limits1"
        split = ["frozen", "b", "b1", "v", "en", "en1", "i", "en2", "budget", "⟨r, en3⟩", "r1", "wanted", "⟨t1, store1⟩"]
        end = "ok (t1, store1, r1)"
        next_state = "(t2, store2)"
        rules = [("limits.Budget.from", "budget"), ("check.check_typed", "checkTyped"), ("native.authorized", "authorize")]
        intros = "t env1 context store d value thm limits1"
    _, body = bodies[loop].split(":= do\n", 1)
    body = body.removesuffix("\npartial_fixpoint").replace("«theorem»", "thm")
    if body.count(end) != 1 or body.count(loop) != 1:
        raise ValueError(f"{loop}: unexpected return or retry")
    body = body.replace(end, "ok (Sum.inl " + end[3:] + ")")
    body = re.sub(re.escape(loop) + r"[^\n]*(?:\n      limits1)?$", f"ok (Sum.inr {next_state})", body)
    prefix = f"{stem}Pass {args}"
    def take(h, indent):
        for i, pattern in enumerate(split):
            print(f"{indent}obtain ⟨{pattern}, h{i}, {h}⟩ := bind_eq_ok {h}")
    hnames = ", ".join(f"h{i}" for i in range(len(split)))
    print(f"""
def {stem}Pass {fixed} (state : {state}) : Result (Sum ({result}) ({state})) := do
  let ({mutable}, store) := state
{body}

theorem {stem}Pass_returns {fixed} : ∀ {mutable} store out,
    {source(mutable, "store")} = ok out →
    repeatSource ({prefix}) ({mutable}, store) = ok out := by
  partial_induct {loop}
  intro loop ih {mutable} store out call""")
    take("call", "  ")
    print(f"""  rw [repeatSource, {stem}Pass]
  simp only [uncurry_apply_pair, {hnames}, bind_ok]
  cases wanted with
  | none => simpa only [uncurry_apply_pair, bind_ok] using call
  | some op =>
    obtain ⟨⟨hm, back⟩, readMap, call⟩ := bind_eq_ok call
    obtain ⟨⟨answer, resumed, updated⟩, verified, call⟩ := bind_eq_ok call
    simpa only [readMap, verified, uncurry_apply_pair, bind_ok] using ih _ _ _ call

theorem {stem}Pass_recovers {fixed} : ∀ (state : {state}) out,
    repeatSource ({prefix}) state = ok out →
    {source("state.1", "state.2")} = ok out := by
  partial_induct repeatSource
  intro loop ih state out call
  obtain ⟨{mutable}, store⟩ := state
  obtain ⟨action, taken, call⟩ := bind_eq_ok call
  unfold {stem}Pass at taken""")
    take("taken", "  ")
    print(f"""  rw [{loop}]
  simp only [uncurry_apply_pair, {hnames}, bind_ok]
  cases wanted with
  | none => cases Result.ok_injective taken; exact call
  | some op =>
    obtain ⟨⟨hm, back⟩, readMap, taken⟩ := bind_eq_ok taken
    obtain ⟨⟨answer, resumed, updated⟩, verified, taken⟩ := bind_eq_ok taken
    cases Result.ok_injective taken
    simp only [readMap, verified, uncurry_apply_pair, bind_ok]
    exact ih _ _ call
""".rstrip())
    print(f"\ndef {stem}Round")
    for decl, label in rules:
        print(f"    ({label} : body_impl% for {decl})")
    print(f"""    {fixed} (st : {state}) : BodyImplementation (({prefix}) st) := by
  obtain ⟨{mutable}, store⟩ := st
  unfold {stem}Pass
  dsimp only [uncurry_apply_pair]
  derive_host_body [{", ".join(f"{decl} := {label}" for decl, label in rules)}]
""".rstrip())
    print(f"\ndef {stem}Attempts")
    for decl, label in rules:
        print(f"    ({label} : body_impl% for {decl})")
    round_args = " ".join(label for _, label in rules)
    print(f"""    : body_impl% for {loop} := by
  intro {intros}
  exact BodyImplementation.iterate ({stem}Round {round_args} {args}) ({mutable}, store) (fun out =>
    ⟨{stem}Pass_returns {args} _ _ out, {stem}Pass_recovers {args} ({mutable}, store) out⟩)
""".rstrip())


def worker_round(bodies):
    loop = "parse.worker_loop_loop"
    _, body = bodies[loop].split(":= do\n", 1)
    body = body.removesuffix("\npartial_fixpoint")
    call = r"parse\.worker_loop_loop RangesInst jobs order (\w+) (\w+) env1 (\w+)\s+base (\{[^}]+\}) (\w+)"
    body, hits = re.subn(call, r"ok (Sum.inr (\1, \2, \3, \4, \5))", body)
    if hits != 1:
        raise ValueError(f"{loop}: expected one tail call")
    body, outs = re.subn(r"ok (\(terms1?, store1?, [^\n]+\))", r"ok (Sum.inl \1)", body)
    if outs != 2:
        raise ValueError(f"{loop}: expected two exits")
    print("""
abbrev Coverage := alloc.vec.Vec (Usize × Usize)
abbrev RangeState (R : Type) := R × term.Terms × nbe.Store × parse.Progress × Coverage
abbrev RangeResult (R : Type) := term.Terms × nbe.Store ×
  core.result.Result Unit (Usize × error_ast.Error error.Diagnostic) × R × parse.Progress × Coverage

def rangeRound {R : Type} (RangesInst : parse.Ranges R) (jobs : Slice parse.Job)
    (order : Slice Usize) (env1 : env.Environment) (base : Usize × Usize) (state : RangeState R) :
    Result (Sum (RangeResult R) (RangeState R)) := do
  let (ranges, terms, store, progress, covered) := state""")
    print(body)
    print("""
theorem rangeRound_returns {R : Type} (inst : parse.Ranges R) (jobs : Slice parse.Job)
    (order : Slice Usize) (env : env.Environment) (base : Usize × Usize) :
    ∀ ranges terms store progress covered out,
      parse.worker_loop_loop inst jobs order ranges terms env store base progress covered = ok out →
      repeatSource (rangeRound inst jobs order env base) (ranges, terms, store, progress, covered) = ok out := by
  partial_induct parse.worker_loop_loop
  intro loop ih ranges terms store progress covered out h
  obtain ⟨⟨range, next⟩, got, h⟩ := bind_eq_ok h
  rw [repeatSource, rangeRound]
  simp only [uncurry_apply_pair, got, bind_ok]
  cases range with
  | none => simpa only [uncurry_apply_pair, bind_ok] using h
  | some pair =>
    obtain ⟨lo, hi⟩ := pair
    obtain ⟨idx, index, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨t, st, verdict⟩, cov, budget⟩, run, h⟩ := bind_eq_ok h
    obtain ⟨b, check, h⟩ := bind_eq_ok h
    simp only [index, run, check, bind_ok, uncurry_apply_pair]
    cases b with
    | true => simpa only [↓reduceIte, bind_ok] using h
    | false => simpa only [Bool.false_eq_true, ↓reduceIte, bind_ok] using ih _ _ _ _ _ _ h

theorem rangeRound_recovers {R : Type} (inst : parse.Ranges R) (jobs : Slice parse.Job)
    (order : Slice Usize) (env : env.Environment) (base : Usize × Usize) :
    ∀ (state : RangeState R) out,
      repeatSource (rangeRound inst jobs order env base) state = ok out →
      parse.worker_loop_loop inst jobs order state.1 state.2.1 env state.2.2.1 base
        state.2.2.2.1 state.2.2.2.2 = ok out := by
  partial_induct repeatSource
  intro loop ih state out h
  obtain ⟨ranges, terms, store, progress, covered⟩ := state
  obtain ⟨action, taken, h⟩ := bind_eq_ok h
  unfold rangeRound at taken
  obtain ⟨⟨range, next⟩, got, taken⟩ := bind_eq_ok taken
  rw [parse.worker_loop_loop]
  simp only [got, bind_ok, uncurry_apply_pair]
  cases range with
  | none => cases Result.ok_injective taken; exact h
  | some pair =>
    obtain ⟨lo, hi⟩ := pair
    obtain ⟨idx, index, taken⟩ := bind_eq_ok taken
    obtain ⟨⟨⟨t, st, verdict⟩, cov, budget⟩, run, taken⟩ := bind_eq_ok taken
    obtain ⟨b, check, taken⟩ := bind_eq_ok taken
    simp only [index, run, check, bind_ok, uncurry_apply_pair]
    cases b with
    | true => cases Result.ok_injective taken; exact h
    | false =>
      cases Result.ok_injective taken
      exact ih _ _ h
""".rstrip())

    print("""
def rangeLoopBody {R : Type} (inst : parse.Ranges R)
    (round : body_impl% for (rangeRound inst)) :
    body_impl% for (parse.worker_loop_loop inst) := by
  intro jobs order ranges terms env store base progress covered
  let body := round jobs order env base
  let state : RangeState R := (ranges, terms, store, progress, covered)
  exact BodyImplementation.iterate body state (fun out =>
    ⟨rangeRound_returns inst jobs order env base _ _ _ _ _ out,
      rangeRound_recovers inst jobs order env base state out⟩)
""".rstrip())
    for i, inst in enumerate(concrete_arguments(bodies, "parse.worker_entry")):
        name = inst.split(".")[1]
        if name not in ("Shared", "Cursor"):
            raise ValueError(f"unhandled worker range dictionary {inst}")
        rules = ["parse.check_positions := positionsBody (positionsLoop checkOne)"]
        if name == "Shared":
            rules.append(f"{inst}.next_range := nextRange")
        print(f"""
def {name.lower()}Round (checkOne : body_impl% for parse.check_one) :
    body_impl% for (rangeRound {inst}) := by
  intro jobs order env base state
  obtain ⟨ranges, t, store, progress, covered⟩ := state
  unfold rangeRound
  dsimp only [uncurry_apply_pair, {inst}]
  derive_host_body [{", ".join(rules)}]
""".rstrip())
        impl = f"rangeLoopBody {inst} ({name.lower()}Round checkOne)"
        callbacks = callback_instances("parse.catch_worker", "parse.worker_entry", bodies["parse.worker_entry"], bodies)
        dictionary = callbacks[i][1].removeprefix("(").split()[0]
        for src, label, parent in [("parse.worker_loop", "WorkerLoop", "parse.worker_loop_loop"),
                                  ("parse.worker_run", "WorkerRun", "parse.worker_loop"),
                                  (dictionary + ".call_once", "CatchClosure", "parse.worker_run")]:
            label = name.lower() + label
            print(f"""
def {label} (checkOne : body_impl% for parse.check_one) :
    body_impl% for ({src} {inst}) := by
  intros; unfold {src}
  derive_host_body [{parent} := {impl}]
""".rstrip())
            impl = label + " checkOne"


def emit_instructions(bodies, sites):
    signatures = dict(parse_template_decls(GEN / "FunsExternal_Template.lean")[0])
    types = (GEN / "Types.lean").read_text()
    handle = re.search(r"^structure parse.Dispatched where\s+handle : parse.checkers.Handle (.*?)\n  lease :", types, re.M | re.S)
    if not handle:
        raise ValueError("missing Dispatched.handle specialization")
    outcome = " ".join(handle[1].split())
    wait_binders, wait_type = split_binders_and_type(signatures["parse.checkers.Handle.wait"])
    if wait_binders != "{T : Type _}":
        raise ValueError("changed type parameters of Handle.wait")
    signatures["parse.checkers.Handle.wait"] = ": " + re.sub(r"\bT\b", outcome, wait_type)

    ctors, args, replies, calls = [], [], [], []
    for tag, target, caller in sites:
        callbacks = callback_instances(target, caller, bodies[caller], bodies)
        if callbacks:
            for index, (kind, inst) in enumerate(callbacks):
                label = f"{tag}_{index}"
                ctor = "runInstruction" if kind == "run" else "catchInstruction"
                expr = f"({ctor} {inst})"
                ctors.append("  | " + label)
                args.append(f"  | .{label} => {expr}.Arg")
                replies.append(f"  | .{label} => {expr}.Reply")
                calls.append(f"  | .{label}, a => {expr}.call a")
            continue
        parameters, result = split_signature(signatures[target])
        ctors.append("  | " + tag)
        args.append(f"  | .{tag} => " + (" × ".join(parameters) or "Unit"))
        replies.append(f"  | .{tag} => {result}")
        names = [f"a{i}" for i in range(len(parameters))]
        pattern = ("(" + ", ".join(names) + ")" if len(names) > 1 else names[0] if names else "()")
        calls.append(f"  | .{tag}, {pattern} => " + " ".join([target, *names]))

    # The two capacity reads have the same type but name different owned buffers.
    for caller, operation, receivers in (
        ("verified_exclusive.arc_exclusive_mut", "alloc.sync.Arc.get_mut", ["a"]),
        ("storage.Base.append", "alloc.vec.Vec.capacity", ["tail", "values"]),
    ):
        actual = re.findall(re.escape(operation) + r"\s+alloc\.alloc\.Global\s+(\w+)", bodies[caller])
        if actual != receivers:
            raise ValueError(f"{caller}: unexpected {operation} receivers: {actual}")
    ctors.append("  | exclusive (k : OpeningArc)")
    args.append("  | .exclusive k => alloc.sync.Arc k.Value")
    replies.append("  | .exclusive k => Option k.Value × (Option k.Value → alloc.sync.Arc k.Value)")
    calls.append("  | .exclusive _, arc => alloc.sync.Arc.get_mut alloc.alloc.Global arc")
    for tag in ("tailCapacity", "baseCapacity"):
        ctors.append(f"  | {tag} (k : ArenaVector)")
        args.append(f"  | .{tag} k => alloc.vec.Vec k.Element")
        replies.append(f"  | .{tag} _ => Std.Usize")
        calls.append(f"  | .{tag} _, v => alloc.vec.Vec.capacity alloc.alloc.Global v")

    # A pass records the token consumed by this invocation of Budget::from.
    # The source projection uses the captured token in the stamped budget.
    budget_callers = [name for name, body in bodies.items()
                      for _ in re.finditer(r"(?<![.\w])limits\.Budget\.from(?![.\w])", body.partition(":=")[2])]
    if budget_callers != ["check.check_declaration_loop"]:
        raise ValueError(f"unaccounted Budget::from sites: {budget_callers}")
    ctors.append("  | pass_check_check_declaration_loop")
    args.append("  | .pass_check_check_declaration_loop => limits.CancelToken")
    replies.append("  | .pass_check_check_declaration_loop => limits.CancelToken")
    calls.append("  | .pass_check_check_declaration_loop, token => ok token")

    print("""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import Kernel
public import LeapRefinement.Host.Recorded
public import LeapRefinement.Host.WorkerResources

@[expose] public section
noncomputable section
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
namespace Leap.Host.Generated

structure Instruction where
  Arg : Type
  Reply : Type
  call : Arg → Result Reply

abbrev runInstruction {F T : Type} (_ : core.ops.function.FnOnce F Unit (T × Bool)) :
    Instruction :=
  ⟨core.ops.function.FnOnce F Unit (T × Bool) × F,
   core.result.Result (parse.checkers.Handle T) core.io.error.Error,
   fun (inst, f) => parse.checkers.run inst f⟩

abbrev catchInstruction {S O R F : Type} (_ : core.ops.function.FnOnce F (S × O) (R × O)) :
    Instruction :=
  ⟨core.ops.function.FnOnce F (S × O) (R × O) × S × O × F, core.result.Result R Unit × O,
   fun (inst, s, o, f) => parse.catch_worker inst s o f⟩

inductive Site where""")
    print("\n".join(ctors))
    for name, body in (("Arg", args), ("Reply", replies)):
        print(f"\ndef {name} : Site → Type\n" + "\n".join(body))
    print("\nabbrev signature : Signature := ⟨Site, Arg, Reply⟩")
    print("\ndef sourceCall : (k : Site) → Arg k → Result (Reply k)\n" + "\n".join(calls))

    print("\nend Leap.Host.Generated")


def main():
    check_inputs()
    bodies = declarations()
    sites = instructions(bodies)
    print("""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import LeapRefinement.Host.BodyComposition
public import LeapRefinement.Host.Repeat
public import LeapRefinement.Models.Host
public meta import LeapRefinement.Host.Derive

@[expose] public section
noncomputable section
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host.Occurrence
namespace Leap.Host.Generated""")
    print("""
def exclusiveBody (k : OpeningArc) (arc : alloc.sync.Arc k.Value) :
    BodyImplementation (verified_exclusive.arc_exclusive_mut arc) := by
  unfold verified_exclusive.arc_exclusive_mut
  derive_host_body [alloc.sync.Arc.get_mut := BodyImplementation.read (.exclusive k) arc]

def baseAppendBody (k : ArenaVector) (base : storage.Base k.Element) (tail : alloc.vec.Vec k.Element) :
    BodyImplementation (storage.Base.append base tail) := by
  unfold storage.Base.append
  derive_host_body [alloc.vec.Vec.capacity := BodyImplementation.read (.tailCapacity k) tail,
    alloc.vec.Vec.capacity := BodyImplementation.read (.baseCapacity k)]
""".rstrip())
    print("""
def levelInsertBody : body_impl% for
    (verified_interner.Interner.insert (V := Std.U32) level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone) := by
  intros; unfold verified_interner.Interner.insert
  derive_host_body [verified_exclusive.arc_exclusive_mut := exclusiveBody .levelInterner]
""".rstrip())
    for name, source, rules in [
        ("levelInternBody", "verified_level_store.intern", [("verified_interner.Interner.insert", "levelInsertBody")]),
        ("universeLevelBody", "term.Universes.level", [("verified_level_store.intern", "levelInternBody")]),
        ("universeDefaultBody", "term.Universes.Insts.CoreDefaultDefault.default", [("term.Universes.level", "universeLevelBody")]),
        ("termsDefaultBody", "term.Terms.Insts.CoreDefaultDefault.default",
         [("term.Universes.Insts.CoreDefaultDefault.default", "universeDefaultBody")]),
        ("termsNewBody", "term.Terms.new", [("term.Terms.Insts.CoreDefaultDefault.default", "termsDefaultBody")]),
        ("storeDefaultBody", "nbe.Store.Insts.CoreDefaultDefault.default",
         [("term.Universes.Insts.CoreDefaultDefault.default", "universeDefaultBody")]),
        ("inputNewBody", "parse.Input.new",
         [("term.Terms.new", "termsNewBody"), ("nbe.Store.Insts.CoreDefaultDefault.default", "storeDefaultBody")]),
    ]:
        pointwise_body(name, source, [], [f"{callee} := {impl}" for callee, impl in rules], program=True)

    print("\ndef inputNewCore threads := (inputNewBody threads).implementation")

    for kind, arc in (("level", "levelBase"), ("name", "nameBase"), ("nameKey", "nameKeyBase")):
        print(f"""
def {kind}ArenaFreezeBody : body_impl% for (@verified_arena.Arena.freeze (ArenaVector.Element .{kind})) := by
  intros; unfold verified_arena.Arena.freeze
  derive_host_body [verified_exclusive.arc_exclusive_mut := exclusiveBody .{arc},
    storage.Base.append := baseAppendBody .{kind}]
""".rstrip())
    pointwise_body("universeFreezeBody", "term.Universes.freeze", [],
                   ["verified_arena.Arena.freeze := levelArenaFreezeBody"], program=True)
    pointwise_body("termsFreezeBody", "term.Terms.freeze", [],
                   ["term.Universes.freeze := universeFreezeBody"], program=True)
    pointwise_body("envBeginBody", "env.Environment.begin_transaction", [], [
        "verified_arena.Arena.freeze := nameArenaFreezeBody", "verified_arena.Arena.freeze := nameKeyArenaFreezeBody",
        "verified_exclusive.arc_exclusive_mut := exclusiveBody .declMap",
        "verified_exclusive.arc_exclusive_mut := exclusiveBody .nameMap",
    ], program=True)
    pointwise_body("afterFlushBody", "parse.transaction.Input.checkpoint_after_flush", [], [
        "term.Terms.freeze := termsFreezeBody", "env.Environment.begin_transaction := envBeginBody",
    ], program=True)

    caller = "parse.Shared.Insts.Leap_kernelParseRanges.next_range"
    tag, = [tag for tag, target, c in sites if c == caller and target == "parse.claim_range"]
    pointwise_body("nextRange", caller, [], [
        f"parse.claim_range := fun queues worker => BodyImplementation.read .{tag} (queues, worker)"
    ], program=True)

    checkpoint = "parse.transaction.Input.checkpoint"
    tag, = [tag for tag, target, c in sites if c == checkpoint and target == "parse.transaction.next_checkpoint"]
    head, body = bodies[checkpoint].split(":= do\n", 1)
    deps = """(flush : ∀ i, Implementation (σ := signature) sourceCall (parse.Input.flush i))
  (afterFlush : ∀ i owner, Implementation (σ := signature) sourceCall
    (parse.transaction.Input.checkpoint_after_flush i owner))"""
    head = head.replace("def " + checkpoint, "def checkpointEquation\n  " + deps)
    head = head.replace("Result ((", "Equation (σ := signature) sourceCall ((", 1)
    for pattern, replacement in (
        (r"parse\.Input\.flush (\w+)", r"(flush \1).equation"),
        (r"parse\.transaction\.next_checkpoint (\w+)", rf"Equation.read (σ := signature) .{tag} \1"),
        (r"parse\.transaction\.Input\.checkpoint_after_flush (\w+) (\w+)", r"(afterFlush \1 \2).equation"),
    ):
        body, count = re.subn(pattern, replacement, body)
        if count != 1:
            raise ValueError(f"unmatched checkpoint instruction: {pattern}")
    print("\n" + head + ":= do\n" + body)
    print(f"""
theorem checkpoint_factors
    {deps} (i : parse.Input) :
    Factors (σ := signature) sourceCall ({checkpoint} i) (checkpointEquation flush afterFlush i).core := by
  have eq : (checkpointEquation flush afterFlush i).source = {checkpoint} i := by
    change Std.bind (parse.Input.flush i) _ = Std.bind (parse.Input.flush i) _
    congr 1
    funext x
    obtain ⟨r, j⟩ := x
    cases r <;> rfl
  exact eq ▸ (checkpointEquation flush afterFlush i).factors

""".rstrip())

    print("""
theorem dispatchedNextNil (iter : alloc.vec.into_iter.IntoIter parse.Dispatched)
    (he : iter.val = []) : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none, iter) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i hd tl hh
    cases he.symm.trans hh

def dispatchedTail (iter : alloc.vec.into_iter.IntoIter parse.Dispatched)
    {d ds} (he : iter.val = d :: ds) : alloc.vec.into_iter.IntoIter parse.Dispatched :=
  alloc.vec.Vec.from ds (by
    have h := iter.property
    rw [he] at h
    exact Nat.le_trans (Nat.le_succ ds.length) h)

theorem dispatchedTail_val (iter : alloc.vec.into_iter.IntoIter parse.Dispatched)
    {d ds} (he : iter.val = d :: ds) : (dispatchedTail iter he).val = ds := by
  simp [dispatchedTail, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]

theorem dispatchedNextCons (iter : alloc.vec.into_iter.IntoIter parse.Dispatched)
    {d ds} (he : iter.val = d :: ds) :
    alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some d, dispatchedTail iter he) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i hh
    cases he.symm.trans hh
  · rename_i hd tl hh
    obtain ⟨rfl, rfl⟩ := List.cons.inj (he.symm.trans hh)
    rfl
""".rstrip())

    drop = "parse.Input.Insts.CoreOpsDropDrop.drop_loop"
    tag, = [tag for tag, target, c in sites if c == drop and target == "parse.checkers.Handle.wait"]
    head, body = bodies[drop].split(":= do\n", 1)
    head = head.replace("def " + drop, "def dropWaitLoop").replace(": Result Unit", "(q : Cursor signature) : Result (Unit × Cursor signature)")
    body = body.replace("ok ()", "ok ((), q)").replace(
        "let _ ← parse.checkers.Handle.wait dispatched.handle",
        f"let (_, rest) ← takeReply (σ := signature) .{tag} dispatched.handle q",
    ).replace(f"{drop} iter1", "dropWaitLoop iter1 rest")
    print("\n" + head + ":= do\n" + body)
    print(f"""
theorem dropWaitLoop_factors (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) :
    Factors (σ := signature) sourceCall ({drop} iter) (dropWaitLoop iter) := by
  generalize he : iter.val = xs
  induction xs generalizing iter with
  | nil =>
    have hn := dispatchedNextNil iter he
    have hs : {drop} iter = ok () := by
      rw [{drop}]; simp [hn]
    have hc : dropWaitLoop iter = liftCore (σ := signature) (ok ()) := by
      funext q
      rw [dropWaitLoop]; simp [hn, liftCore]
    rw [hs, hc]
    exact .liftCore _
  | cons d ds ih =>
    let tail := dispatchedTail iter he
    have hn := dispatchedNextCons iter he
    change alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some d, tail) at hn
    have hs : {drop} iter = (parse.checkers.Handle.wait d.handle >>= fun _ => {drop} tail) := by
      rw [{drop}]; simp [hn]; rfl
    have hc : dropWaitLoop iter =
        bindCore (takeReply (σ := signature) .{tag} d.handle) (fun _ => dropWaitLoop tail) := by
      funext q
      rw [dropWaitLoop]; simp [hn, bindCore]
    rw [hs, hc]
    exact (Factors.takeReply (σ := signature) (call := sourceCall) .{tag} d.handle).bind
      (fun _ => ih tail (dispatchedTail_val iter he))

""".rstrip())
    for name, source in [("abandonedReceives", "parse.Input.join_abandoned_loop"),
                         ("batchReceives", "parse.Input.settle_batch_loop")]:
        tag, = [t for t, target, c in sites if c == source and target == "parse.checkers.Handle.wait"]
        receive_loop(name, source, tag)

    counted_worker_loop("positionsLoop", "parse.check_positions_loop",
                        "jobs order t env store covered base budget stop pos".split(),
                        "t store covered budget".split())
    counted_worker_loop("recheckLoop", "parse.recheck_run_loop",
                        "state t store batch stop base progress pos".split(),
                        "t store batch progress".split())
    pointwise_body("recheckRun", "parse.recheck_run", [
        ("parse.recheck_run_loop", "loop"),
    ], program=True)
    [(kind, recheck_inst)] = callback_instances("parse.catch_worker", "parse.Input.recheck",
                                                bodies["parse.Input.recheck"], bodies)
    if kind != "catch":
        raise ValueError("unexpected recheck callback")
    pointwise_body("recheckCatchClosure", recheck_inst + ".call_once", [
        ("parse.recheck_run", "recheck"),
    ], program=True)
    retry_loop(bodies, query=False)
    retry_loop(bodies, query=True)
    pointwise_body("checkDeclarationBody", "check.check_declaration", [
        ("check.check_declaration_loop", "attempts"),
    ], program=True)
    pointwise_body("validatedBody", "parse.check_validated", [
        ("parse.validate_worker_signature", "validate"), ("check.check_declaration", "declaration"),
    ], program=True)
    pointwise_body("checkJobBody", "parse.check_job", [("parse.check_validated", "validated")], program=True)
    pointwise_body("checkOneBody", "parse.check_one", [("parse.check_job", "job")], program=True)
    print("""
/-- Budget creation at the actual attempt; all other budget fields come from the captured limits. -/
def passBudget (lim : limits.Limits) :
    BodyImplementation (limits.Budget.from lim) := by
  let pass := (BodyImplementation.read .pass_check_check_declaration_loop lim.cancel).bind
    (fun token => .lift (limits.Budget.from { lim with cancel := token }))
  have source : (sourceCall .pass_check_check_declaration_loop lim.cancel >>= fun token =>
      limits.Budget.from { lim with cancel := token }) = limits.Budget.from lim := by
    exact bind_ok lim.cancel (fun (t : limits.CancelToken) => limits.Budget.from { lim with cancel := t })
  exact ⟨⟨pass.implementation.core, source ▸ pass.implementation.factors⟩, pass.body, pass.agrees⟩

def declarationLoopProgram := declarationAttempts passBudget
  (fun en d value thm => .lift (check.check_typed en d value thm))
  (fun t env ctx vs n => .lift (native.authorized t env ctx vs n))

def checkOneProgram :=
  checkOneBody (checkJobBody (validatedBody
    (fun t env ctx d => .lift (parse.validate_worker_signature t env ctx d))
    (checkDeclarationBody declarationLoopProgram)))

def queryLoopProgram := queryAttempts
  (fun ck query n => .lift (parse.query.answer ck query n))
  (fun t env ctx vs n => .lift (native.authorized t env ctx vs n))

""".rstrip())
    pointwise_body("positionsBody", "parse.check_positions", [
        ("parse.check_positions_loop", "positions"),
    ], program=True)
    worker_round(bodies)

    print("""
def sharedWorkerCallback := sharedCatchClosure checkOneProgram

def cursorWorkerCallback := cursorCatchClosure checkOneProgram

def recheckCallback := recheckCatchClosure (recheckRun (recheckLoop checkOneProgram))
""".rstrip())

    for target, leaf in [("parse.Input.recheck", "recheckBody"), ("parse.worker_entry", "workerBody")]:
        tag, = [t for t, seam, c in sites if c == target and seam == "parse.catch_worker"]
        specs = callback_instances("parse.catch_worker", target, bodies[target], bodies)
        for index, (_, dictionary) in enumerate(specs):
            name = leaf
            callee = target
            if target == "parse.worker_entry":
                ranges = concrete_arguments(bodies, target)[index]
                callee = f"({target} {ranges})"
                name += f"_{index}"
            catch_tag = f"{tag}_{index}"
            rule = (f"parse.catch_worker := fun (s : _) (o : _) (f : _) => "
                    f"BodyImplementation.read .{catch_tag} "
                    f"({dictionary}, s, o, f)")
            print(f"\ndef {name} : body_impl% for {callee} := by")
            print(f"  intros; unfold {target}")
            print(f"  derive_host_body [{rule}]")
    pointwise_body("settleBody", "parse.Input.settle_batch", [], [
        "parse.Input.settle_batch_loop := batchReceives",
        "parse.Input.recheck := recheckBody",
    ], program=True)
    pointwise_body("finishBody", "parse.Input.finish", [("parse.Input.settle_batch", "settle")], program=True)
    pointwise_body("submitBody", "parse.Input.submit", [
        ("parse.Input.finish", "finish"),
        ("parse.Input.submit_jobs", "jobs"),
    ], program=True)
    pointwise_body("flushCallbackBody",
        "parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once",
        [("parse.Input.finish", "finish")], program=True)
    pointwise_body("flushContinuationBody", "core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure", [
        ("parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once", "callback"),
    ], program=True)
    pointwise_body("flushBody", "parse.Input.flush", [
        ("parse.Input.submit", "submit"),
        ("core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure", "cont"),
    ], program=True)
    pointwise_body("joinAbandonedBody", "parse.Input.join_abandoned", [], [
        "parse.Input.join_abandoned_loop := abandonedReceives",
    ], program=True)
    pointwise_body("dropBody", "parse.Input.Insts.CoreOpsDropDrop.drop", [("parse.Input.finish", "finish")], [
        "parse.Input.Insts.CoreOpsDropDrop.drop_loop := fun iter => "
        "(⟨dropWaitLoop iter, dropWaitLoop_factors iter⟩ : Implementation (σ := signature) sourceCall _)"
    ])
    dispatch = "parse.Input.dispatch"
    loop = dispatch + "_loop"
    tag, = [t for t, target, c in sites if c == loop and target == "parse.checkers.run"]
    dictionaries = re.findall(r"(?<![.\w])parse\.Input\.dispatch\s+([.\w]+)\s+([.\w]+)",
                              bodies["parse.Input.submit_jobs"])
    if [once for once, _ in dictionaries] != concrete_arguments(bodies, dispatch):
        raise ValueError("unaccounted dispatch specialization")
    print("""
theorem dispatchRangeReturns (iter : core.ops.range.Range Usize) :
    ∃ picked, core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok picked := by
  have hs := core.iter.range.IteratorRange.next_UScalar_spec (ty := .Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl) (fun _ _ => rfl) iter
  change core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃ _ ⦄ at hs
  cases h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter using Result.cases with
  | ret v => exact ⟨v, rfl⟩
  | vis i k => rw [h] at hs; simp at hs
  | div => rw [h] at hs; simp at hs

theorem dispatchRangeShrinks {iter rest : core.ops.range.Range Usize} {worker : Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some worker, rest)) :
    rest.end.val - rest.start.val < iter.end.val - iter.start.val := by
  have hs := core.iter.range.IteratorRange.next_UScalar_spec (ty := .Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl) (fun _ _ => rfl) iter
  change core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃ _ ⦄ at hs
  rw [h, WP.spec_ok] at hs
  obtain ⟨step, endEq⟩ := hs
  split at step
  · rw [step.2, endEq]; omega
  · cases step.1
""".rstrip())
    for i, (once, make) in enumerate(dictionaries):
        print(f"""
def dispatchLoop_{i} : body_impl% for ({loop} {once} {make}) := by
  intro iter
  generalize he : iter.end.val - iter.start.val = count
  induction count using Nat.strongRecOn generalizing iter with
  | ind count ih =>
    intros
    rw [{loop}]
    cases hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter using Result.cases with
    | vis e k =>
      exfalso
      obtain ⟨_, eq⟩ := dispatchRangeReturns iter
      exact False.elim (vis_not_ok (hn.symm.trans eq))
    | div =>
      exfalso
      obtain ⟨_, eq⟩ := dispatchRangeReturns iter
      exact False.elim (div_not_ok (hn.symm.trans eq))
    | ret picked =>
      obtain ⟨o, rest⟩ := picked
      cases o with
      | none => exact .lift _
      | some worker =>
        have lt := dispatchRangeShrinks hn
        rw [he] at lt
        have recur := ih _ lt rest rfl
        simp only [bind_ok, uncurry_apply_pair]
        derive_host_body [parse.checkers.run := fun f =>
          BodyImplementation.read .{tag}_{i} ({once}, f),
          {loop} := recur, parse.Input.join_abandoned := joinAbandonedBody]

def dispatch_{i} : body_impl% for ({dispatch} {once} {make}) := by
  intros; unfold {dispatch}
  derive_host_body [{loop} := dispatchLoop_{i}]
""".rstrip())
    pointwise_body("submitJobsBody", "parse.Input.submit_jobs", [], [
        f"{dispatch} := dispatch_{i}" for i in range(len(dictionaries))
    ], program=True)
    install_tag, = [t for t, target, _ in sites if target == "limits.Limits.declaring"]
    pointwise_body("installBody", "parse.Input.install", [("parse.Input.submit", "submit")], [
        f"limits.Limits.declaring := BodyImplementation.read .{install_tag} ()"
    ], program=True)
    print("""
def finishProgram := finishBody settleBody

def finishCore (i : parse.Input) := (finishProgram i).implementation

def submitProgram := submitBody finishProgram submitJobsBody

def submitCore (i : parse.Input) (budget : Usize) := (submitProgram i budget).implementation

def flushProgram := flushBody submitProgram (flushContinuationBody (flushCallbackBody finishProgram))

def flushCore (i : parse.Input) := (flushProgram i).implementation

def checkpointCore (i : parse.Input) :=
  checkpointEquation flushCore (fun j owner => (afterFlushBody j owner).implementation) i

theorem checkpointCore_factors (i : parse.Input) :
    Factors (σ := signature) sourceCall (parse.transaction.Input.checkpoint i) (checkpointCore i).core :=
  checkpoint_factors _ _ i
""".rstrip())
    print("\ndef installProgram := installBody submitProgram")
    parents = [
        ("parse.Input.declaration", "declarationCore"),
        ("parse.Input.typed_theorem", "typedTheoremCore"),
        ("declaration.Input.declare_inner", "declareInnerCore"),
        ("declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once",
         "declareCallbackCore"),
        ("core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1", "declareContinuationCore"),
        ("declaration.Input.declare", "declareCore"),
        ("parse.query.Input.query", "queryCore"),
        ("parse.query.Input.infer_under", "inferCore"),
        ("parse.query.Input.whnf_under", "whnfCore"),
        ("parse.query.Input.is_def_eq_under", "defEqCore"),
        ("parse.transaction.Input.commit_checkpoint", "commitCore"),
        ("parse.transaction.Input.rollback", "rollbackCore"),
    ]
    programs = {
        "parse.Input.install": "installProgram",
        "parse.query.Input.query_loop": "queryLoopProgram",
        "parse.Input.flush": "flushProgram",
        "parse.Input.finish": "finishProgram",
        "parse.Input.submit": "submitProgram",
    }
    exported = {
        "declareCore": "i d", "commitCore": "i token", "rollbackCore": "i token",
        "whnfCore": "i params e n", "inferCore": "i params e n",
        "defEqCore": "i params a b n",
    }
    for callee, label in parents:
        references = set(re.findall(r"[\w.]+", bodies[callee].partition(":=")[2]))
        rules = [f"{dependency} := {impl}" for dependency, impl in programs.items() if dependency in references]
        if not rules:
            raise ValueError(f"{callee}: no affected callee in the stamped body")
        name = label.removesuffix("Core") + "Program"
        pointwise_body(name, callee, [], rules, program=True)
        programs[callee] = name
        if label in exported:
            args = exported[label]
            print(f"\ndef {label} : host_impl% signature sourceCall for {callee} :="
                  f"\n  fun {args} => ({name} {args}).implementation")
    for i, (once, _) in enumerate(dictionaries):
        entry = once + ".call_once"
        [ranges] = re.findall(r"parse\.worker_entry\s+([.\w]+)", bodies[entry])
        j = concrete_arguments(bodies, "parse.worker_entry").index(ranges)
        pointwise_body(f"runClosureProgram_{i}", entry, [], [f"parse.worker_entry := workerBody_{j}"], program=True)
        print(f"\ndef runClosure_{i} (capture : {once.split('.Insts.')[0]}) (arg : Unit) := "
              f"(runClosureProgram_{i} capture arg).implementation")
    print("\nend Leap.Host.Generated")


def live_pattern(pattern, variables, rhs):
    used = set(re.findall(r"[\w']+", rhs))
    return re.sub(r"[\w']+", lambda m: "_" if m[0] in variables and m[0] not in used else m[0], pattern)


def emit_boundary():
    """Split the existential witnesses and returning equation of each StepGraph arm."""
    check_inputs()
    calls = (ROOT / "src/LeapRefinement/EndStatement/Calls.lean").read_text()
    graph = calls.split("def StepGraph ", 1)[1].split("\n/-!", 1)[0]
    entry = re.compile(r"^  \| ⟨\.(\w+)([^,]*), pre, ret, post, (obs|_)⟩ =>\n", re.M)
    arms = list(entry.finditer(graph))
    input_ty = "Kernel.parse.Input"
    cp_ty = "Kernel.parse.transaction.Checkpoint"
    pair_ty = f"{input_ty} × {input_ty}"
    cores = {"newInput": "inputNewCore", "declare": "declareCore", "flush": "flushCore", "checkpoint": "checkpointCore",
             "commitCp": "commitCore", "rollbackCp": "rollbackCore", "inferUnder": "inferCore",
             "whnfUnder": "whnfCore", "defEqUnder": "defEqCore"}
    witnesses, frames, equations, checks = [], [], [], []
    for i, match in enumerate(arms):
        arm, args, obs = match.groups()
        pat = "." + arm + args
        arg_names = args.split()
        bound = "s.toUTF8.size ≤ Usize.max" if arm == "strName" else (
            "params.length ≤ Usize.max" if arm in ("inferUnder", "whnfUnder", "defEqUnder") else None)
        first = "inp'" if arm == "newInput" else "inp"
        fields, ty = [first], input_ty
        if arm not in ("newInput", "inspect"):
            fields, ty = ["inp", "inp'"], pair_ty
        if arm == "checkpoint":
            fields.append("rawRet")
            ty += f" × (core.result.Result {cp_ty} KernelError)"
        if arm in ("commitCp", "rollbackCp"):
            fields.append("cp")
            ty += f" × {cp_ty}"
        pack = "⟨" + ", ".join(fields) + "⟩" if len(fields) > 1 else first
        if bound:
            proof = "hs" if arm == "strName" else "hp"
            ty = f"Subtype (fun _ : {ty} => {bound})"
            pack = f"⟨{pack}, {proof}⟩"
            fields.append(proof)
        wpat = " ".join(x if x in re.findall(r"\w+", bound or "") else "_" for x in arg_names)
        witnesses.append(f"  | .{arm} {wpat} => {ty}")
        block = graph[match.end():arms[i + 1].start() if i + 1 < len(arms) else len(graph)].strip()
        binders, content = re.split(r",\s*(?=Kernel\.|pre\.)", block, maxsplit=1)
        content = "      " + content
        if not binders.startswith("∃ "):
            raise ValueError(f"{arm}: missing witness")
        eq = re.search(r"^ +((?:Kernel\.|op\.run)[^\n]+) = Result\.ok (.+) ∧\n", content, re.M)
        if not eq:
            raise ValueError(f"{arm}: missing entry result")
        prefix, suffix = content[:eq.start()], content[eq.end():].strip()
        original, output = eq[1], eq[2]
        args_only = original.partition(" ")[2]
        body = (cores[arm] + " " + args_only) if arm in cores else (
            f"Implementation.lift (σ := signature) (call := sourceCall) ({original})")
        if arm == "checkpoint":
            body = f"⟨({body}).core, checkpointCore_factors {args_only}⟩"
        variables = set(arg_names + fields + ["pre", "post", "ret", "obs"])
        rhs = f"⟨_, {output}, {original}, {body}⟩"
        equation_pattern = live_pattern(f"⟨{pat}, _, ret, _, _⟩, {pack}", variables, rhs)
        equations.append(f"  | {equation_pattern} =>\n    {rhs}")
        frame = (prefix + "      " + suffix).strip()
        frame_pattern = live_pattern(f"⟨{pat}, pre, ret, post, {obs}⟩, {pack}", variables, frame)
        frames.append(f"  | {frame_pattern} =>\n    {frame}")
        before = [f"h{n}" for n in range(prefix.count(" ∧\n"))]
        old = ", ".join(fields + before + ["eq", "rest"])
        rebuilt = ", ".join(before + ["rest"])
        kept = f"⟨{rebuilt}⟩" if before else "rest"
        checks.append(f"  | {arm} =>\n    apply and_congr_right; intro _\n    constructor\n"
                      f"    · rintro ⟨{old}⟩\n      exact ⟨{pack}, {kept}, eq⟩\n"
                      f"    · rintro ⟨{pack}, {kept}, eq⟩\n      exact ⟨{old}⟩")
    print("""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import LeapRefinement.EndStatement.Calls
public import LeapRefinement.Host.Generated

@[expose] public section
noncomputable section
namespace Leap.EndStatement

open Aeneas Aeneas.Std Leap.Host Leap.Host.Generated

def ArmWitness : Call → Type""")
    print("\n".join(witnesses))
    print("\ndef RetainedFrame : (ev : CallEvent) → ArmWitness ev.call → Prop")
    print("\n".join(frames))
    print("""
structure ArmEquation where
  Return : Type
  value : Return
  original : Result Return
  body : Implementation (σ := signature) sourceCall original

def armEquation : (ev : CallEvent) → ArmWitness ev.call → ArmEquation""")
    print("\n".join(equations))
    print("""
def SourceEq (ev : CallEvent) (w : ArmWitness ev.call) : Prop :=
  let arm := armEquation ev w
  arm.original = Result.ok arm.value

def BodyEq (ev : CallEvent) (w : ArmWitness ev.call) (received : Cursor signature) : Prop :=
  let arm := armEquation ev w
  arm.body.core received = Result.ok (arm.value, [])

theorem stepGraph_iff_retained (st : HostState) (ev : CallEvent) :
    StepGraph st ev ↔ HostFrameBetween st ev.hostObs ev.pre ∧
      ∃ w : ArmWitness ev.call, RetainedFrame ev w ∧ SourceEq ev w := by
  obtain ⟨call, pre, ret, post, obs⟩ := ev
  cases call with""")
    print("\n".join(checks))
    print("""
theorem sourceEq_iff_bodyEq (ev : CallEvent) (w : ArmWitness ev.call) :
    SourceEq ev w ↔ ∃ received : Cursor signature, Matches sourceCall received ∧ BodyEq ev w received := by
  let arm := armEquation ev w
  constructor
  · intro h
    obtain ⟨used, hm, replay⟩ := arm.body.factors.replay arm.value h
    exact ⟨reticket (fun _ => 0) 0 used, (matches_reticket ..).2 hm,
      by simpa [BodyEq, arm] using replay (fun _ => 0) 0 []⟩
  · rintro ⟨received, hm, h⟩
    obtain ⟨used, eq, recover⟩ := arm.body.factors.recover received arm.value [] h
    apply recover
    simpa [eq] using hm

end Leap.EndStatement""".rstrip())


if __name__ == "__main__":
    if sys.argv[1:] == ["boundary"]:
        emit_boundary()
    elif sys.argv[1:] == ["instructions"]:
        check_inputs()
        bodies = declarations()
        emit_instructions(bodies, instructions(bodies))
    elif not sys.argv[1:]:
        main()
    else:
        sys.exit("usage: gen-host-graph.py [boundary|instructions]")
