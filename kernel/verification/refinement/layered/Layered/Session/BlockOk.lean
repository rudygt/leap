import Layered.Session.BlockAddTyped
import Layered.Check.AddTypedFlat
import Layered.Check.EntryPhysCore
import Layered.Check.NdjsonTables

/-!
# A returned inductive block's input on success

On success `inductive::add_typed` returns an input whose store, levels, name tables, checking store, verdict holders,
dependency table and live environment satisfy the entry facts again (`AddTypedPhys`). `add_typed_flat_ok` gives them
when the nested pass finds no nesting; the nested arm is a hypothesis. They carry the entry-point tables
(`EntryPhys`) from the call's input to its output and through `finish_package`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check Layered.Nbe Layered.Nbe.Physical

namespace Layered.Session

/-- The physical facts at a successful `add_typed`'s output `out` from its input `input`. -/
def AddTypedPhys (input out : parse.Input) : Prop :=
  StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
    ArenaExtends input.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends input.t.u.levels out.t.u.levels ∧
    ArenaExtends input.env.names out.env.names ∧ NameTablesOK out.env ∧
    nbe.Known.new out.env synthetic.Context.LIVE = nbe.Known.new input.env synthetic.Context.LIVE ∧
    (∀ W', NativeOK W' ⟨out.checks, out.env⟩ → StoreInv W' Ghost.init out.checks out.env) ∧
    HolderOK out.t out.env out.checks.verdict_known out.checks.native ∧
    (DepClosed input → DepClosed out ∧ out.recording_deps = input.recording_deps ∧
      (input.recording_deps = false → out.dep_graph.owner = input.dep_graph.owner)) ∧
    ∃ R, EnvOK out.t out.env synthetic.Context.LIVE R

/-- `inductive::add_typed` (`inductive.rs:518-557`) on a block of either safety returns the physical facts on success, from
`add_typed_flat_ok` when the nested pass finds no nesting and from `hNested` on the nested arm of the same run. -/
theorem add_typed_phys_ok (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame) (hbv : BuiltinsValidateFrame)
    (hauth : AuthorizedMono) (hccr : ComputationRulesFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {block : declaration.InductiveBlock} {kn : nbe.Known}
    (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (unpacked : input.env.name_map.flat = none) (idle : input.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash input.views.local = Result.ok 0#usize)
    (checks : HolderOK input.t input.env input.checks.verdict_known input.checks.native)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (guard : ∀ W' ev', NativeOK W' ⟨input.checks, ev'⟩ → StoreInv W' Ghost.init input.checks ev')
    (hntI : NameTablesOK input.env)
    (hNested : ∀ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (input1 recorded input3 : parse.Input) (recnames : alloc.vec.Vec U32)
      (nst nst1 : inductive.Nested) (inp1' inp2 : parse.Input),
      inductive.block_header input (alloc.vec.Vec.deref inds) = Result.ok (.Ok header, input1) →
      inductive.check_block input1 inds ctors header .Generated = Result.ok (.Ok (), out) →
      parse.Input.record_package_verdicts input1 = Result.ok recorded →
      (∃ input1' : parse.Input, InputFrame recorded input1' ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) →
      inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) = Result.ok (.Ok nst, inp1') →
      inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2) → nst1.mapping.val ≠ [] →
      AddTypedPhys input out)
    (h : inductive.add_typed input block = Result.ok (.Ok (), out)) : AddTypedPhys input out := by
  obtain ⟨inds, ctors, header, input1, recorded, input3, recnames, nst1, inp2, -, -, hbh, hcb, hrec, hres,
    ⟨nst, inp1', hnew, hrep⟩, hflat⟩ :=
    add_typed_flat_ok hNP hRA hbv hauth hccr vf hokI hlwI hinstI hEI hKI cached hclosed unpacked idle localLen checks
      base guard hntI h
  by_cases hm : nst1.mapping.val = []
  · obtain ⟨a, b, c, d, e, f, g, k, st, hold, -, R, hE, -, dep⟩ := hflat hm
    exact ⟨a, b, c, d, e, f, g, k, st, hold, dep, R, hE⟩
  · exact hNested inds ctors header input1 recorded input3 recnames nst nst1 inp1' inp2 hbh hcb hrec hres hnew hrep hm

/-- The entry-point tables carry from a successful `add_typed`'s input to its output, which keeps the index maps and
the open mutual block. -/
theorem EntryPhys.of_addTypedPhys {input out : parse.Input} (hP : EntryPhys input) (hnt : NameTablesOK input.env)
    (outer : InputOuterEq out input) (hp : AddTypedPhys input out) : EntryPhys out := by
  obtain ⟨-, -, -, hxN, hxL, hxNm, hntO, -, -, -, hdep, -⟩ := hp
  obtain ⟨hdc, hr, ho⟩ := hdep hP.1.2.2.2
  obtain ⟨-, -, -, -, -, -, -, hn, hl, hx, hcl, -⟩ := outer
  obtain ⟨⟨t1, t2, t3⟩, hrec, hown, -⟩ := hP.1
  refine ⟨⟨⟨?_, ?_, ?_⟩, hr.trans hrec, by rw [ho hrec]; exact hown, hdc⟩, hcl.trans hP.2⟩
  · rw [hn]
    refine t1.mono fun _ ⟨k, hk⟩ => ?_
    have hlt := arenaCell_some_lt hnt.2.1 hk
    rw [← hnt.2.2.1] at hlt
    obtain ⟨x, hx0⟩ := arenaCell_of_lt hnt.1 hlt
    have hlt' := arenaCell_some_lt hntO.1 (hxNm _ _ hx0)
    rw [hntO.2.2.1] at hlt'
    exact arenaCell_of_lt hntO.2.1 hlt'
  · rw [hl]; exact t2.mono fun _ ⟨u, hc⟩ => ⟨u, hxL _ _ hc⟩
  · rw [hx]; exact t3.mono fun _ ⟨raw, hraw, h0⟩ => ⟨raw, hraw.mono hxN, h0⟩

/-- `finish_package` writes only the checking store and the package count, which the entry-point tables do not read. -/
theorem EntryPhys.finish {a : parse.Input} (h : EntryPhys a) (s : nbe.Store) (c : Usize) :
    EntryPhys { a with checks := s, count := c } := h

end Layered.Session
