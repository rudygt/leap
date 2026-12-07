import Layered.Session.BlockRecord
import Layered.Check.AddTyped
import Layered.Session.DeclsCut

/-!
# `add_typed`'s frame from its own `check_block` call

`inductive::add_typed` (`inductive.rs:518-557`) reaches `check_block` at most once, on the input `block_header` returns from the call's input, with types read from the block: total, and named by names the input has. On every other outcome it returns the input or `block_header`'s output. So `add_typed` keeps the frame given the frame of that one `check_block` call, which `check_block_typed` gives from the verifier frame (through `record_step`) and `generate_nested`'s frame.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- An inductive type `add_typed` reads from the block at input `inp`: total, and named by a name of `inp`. -/
def IndRead (inp : parse.Input) (ind : inductive.Ind) : Prop :=
  ind.d.«partial» = false ∧ ∃ x, arenaCell inp.env.names ind.d.name.val = some x

/-- The loop of `add_typed` returns its input, or `block_header`'s output, or the result of `check_block` on
`block_header`'s output over types it read from the block. -/
theorem add_typed_loop_reach (input : parse.Input) (i : U32) (names : alloc.vec.Vec U32) :
    ∀ iter (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) res,
      inductive.add_typed_loop0 iter input i names inds ctors = Result.ok res →
      (res.2 = input ∨ ∃ (inds' : alloc.vec.Vec inductive.Ind)
          (r : core.result.Result inductive.BlockHeader (error_ast.Error error.Diagnostic)),
          inductive.block_header input (alloc.vec.Vec.deref inds') = Result.ok (r, res.2)) ∨
      ∃ (inds' : alloc.vec.Vec inductive.Ind) (ctorsO : alloc.vec.Vec inductive.Ctor)
        (header : inductive.BlockHeader) (input1 : parse.Input),
        (∀ ind ∈ inds'.val, ind ∈ inds.val ∨ IndRead input ind) ∧
        inductive.block_header input (alloc.vec.Vec.deref inds') = Result.ok (.Ok header, input1) ∧
        inductive.check_block input1 inds' ctorsO header .Generated = Result.ok res := by
  partial_induct inductive.add_typed_loop0
  intro loop ih iter inds ctors res h
  obtain ⟨⟨o, iter1⟩, hn, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases intoIter_next hn with ⟨rfl, -⟩ | ⟨tyb, rfl, -⟩
  · simp only at h1
    obtain ⟨⟨r, input1⟩, hbh, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    cases r with
    | Err _ =>
      cases Result.ok_injective h2
      exact .inl (.inr ⟨inds, _, hbh⟩)
    | Ok header =>
    simp only at h2
    obtain ⟨r1, -, h3⟩ := bind_eq_ok h2
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h3
      exact .inl (.inr ⟨inds, _, hbh⟩)
    | Ok ctorsO => exact .inr ⟨inds, ctorsO, header, input1, fun ind h => .inl h, hbh, h3⟩
  · simp only at h1
    obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    obtain ⟨_, -, h3⟩ := bind_eq_ok h2
    obtain ⟨_, -, h4⟩ := bind_eq_ok h3
    obtain ⟨r, hid, h5⟩ := bind_eq_ok h4
    cases r with
    | Err _ =>
      cases Result.ok_injective h5
      exact .inl (.inl rfl)
    | Ok val =>
    simp only at h5
    obtain ⟨i3, -, h6⟩ := bind_eq_ok h5
    obtain ⟨i4, -, h7⟩ := bind_eq_ok h6
    obtain ⟨_, -, h8⟩ := bind_eq_ok h7
    obtain ⟨inds1, hpush, h9⟩ := bind_eq_ok h8
    obtain ⟨ii, -, h10⟩ := bind_eq_ok h9
    obtain ⟨iter2, -, h11⟩ := bind_eq_ok h10
    obtain ⟨s1, -, h12⟩ := bind_eq_ok h11
    cases s1 with
    | inr r1 =>
      cases Result.ok_injective h12
      exact .inl (.inl rfl)
    | inl v1 =>
    rcases ih iter1 inds1 v1 res h12 with hl | ⟨inds', ctorsO, header, input1, hinds, hbh, hcb⟩
    · exact .inl hl
    · refine .inr ⟨inds', ctorsO, header, input1, fun ind hind => ?_, hbh, hcb⟩
      rcases hinds ind hind with h | h
      · rw [Layered.Nbe.vec_push hpush] at h
        rcases List.mem_append.mp h with h | h
        · exact .inl h
        · simp only [List.mem_singleton] at h
          subst h
          obtain ⟨-, -, -, -, -, hp, hnm, -⟩ := into_decl_ok hid
          exact .inr ⟨hp, hnm⟩
      · exact .inr h

/-- `add_typed` keeps the frame on every outcome, given the frame of `check_block` on `block_header`'s output over
types read from the block. -/
theorem add_typed_typedAt (hArc : ArcGetMutLaw) {inp out : parse.Input} {blk : declaration.InductiveBlock}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hCB : ∀ (s o : parse.Input) (inds : alloc.vec.Vec inductive.Ind) ctors header r,
      (∀ ind ∈ inds.val, IndRead inp ind) →
      inductive.block_header inp (alloc.vec.Vec.deref inds) = Result.ok (.Ok header, s) →
      inductive.check_block s inds ctors header .Generated = Result.ok (r, o) → TypedFrame o s)
    (h : inductive.add_typed inp blk = Result.ok (r, out)) : TypedFrame out inp := by
  unfold inductive.add_typed at h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  rcases add_typed_loop_reach _ _ _ _ _ _ _ h1 with (he | ⟨inds', r', hbh⟩) | ⟨inds', ctorsO, header, s, hinds, hbh, hcb⟩
  · dsimp only at he; rw [he]; exact TypedFrame.refl _
  · exact block_header_typed hArc hbh
  · refine (block_header_typed hArc hbh).trans (hCB s out inds' ctorsO header r (fun ind hind => ?_) hbh hcb)
    rcases hinds ind hind with h | h
    · simp [alloc.vec.Vec.new] at h
    · exact h

/-- `generate_nested`'s frame on every outcome, at any inductive types and constructors, with the formers' rows on
success: the obligation `check_block_typed` takes. -/
def GenerateNestedFrame : Prop :=
  ∀ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (i4 o : parse.Input) recn r,
    inductive.generate_nested i4 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recn .Generated =
      Result.ok (r, o) →
    TrackedFrame (fun _ => False) o i4 ∧
      (∀ v, r = .Ok v → ∀ i ∈ inds.val, ∃ x, lookupDeclInMap o.env.decls i.d.name = Result.ok (some x))

/-- `check_block` on `block_header`'s output over types read from the block keeps the frame, from the facts a ready
input gives at `add_typed`'s input: the verifier frame reads them at the recording input, which only `block_header`'s
interned levels separate from it. -/
theorem check_block_at_header (hArc : ArcGetMutLaw) (vf : VerifierFrame) (hGen : GenerateNestedFrame)
    {inp : parse.Input} {rows R : U32 → Option env.Decl} {k : Nat} (hc : InputCore inp rows k)
    (live : EnvOK inp.t inp.env synthetic.Context.LIVE R) (cache : CachedContextOK inp)
    (closed : DeclsClosed inp.t inp.env) (checks : HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2) (hrecd : inp.recording_deps = false)
    {s o : parse.Input} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hinds : ∀ ind ∈ inds.val, IndRead inp ind)
    (hbh : inductive.block_header inp (alloc.vec.Vec.deref inds) = Result.ok (.Ok header, s))
    (h : inductive.check_block s inds ctors header .Generated = Result.ok (r, o)) : TypedFrame o s := by
  obtain ⟨hnames, -, -, -, -, hpl, hs⟩ := block_header_ok hbh
  obtain ⟨hsc, hok1, hlw1, hinst1, hxL⟩ := (terms_param_levels_steps hpl).ok hc.store hc.levels hc.inst
  have hxN : ArenaExtends inp.t.scope.nodes s.t.scope.nodes := by rw [hsc]; exact ArenaExtends.refl _
  have he : s.env = inp.env := by rw [hs]
  have hntI := hc.keys.tables
  refine check_block_typed hArc (fun o' hr => ?_) (fun i4 o' recn r' hg => hGen inds ctors i4 o' recn r' hg)
    (fun i hi => (hinds i hi).1) (fun n hn => ?_) (by rw [hs]; exact hrecd) h
  · exact record_step hArc vf (by rw [he]; exact live.grow hxN hc.levels.mem hlw1.mem hxL) (by rw [hs]; exact cache)
      (by rw [he]; exact closed.of_cells (by rw [hsc]))
      (by
        rw [he, show s.checks = inp.checks by rw [hs]]
        exact HolderOK.grow checks hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _))
      (by
        rw [he, show s.base_verdicts = inp.base_verdicts by rw [hs]]
        exact HolderOK.grow base hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _)) hr
  · rw [hnames, vec_deref_val] at hn
    obtain ⟨ind, hind, rfl⟩ := List.mem_map.mp hn
    obtain ⟨x, hx⟩ := (hinds ind hind).2
    rw [he, ← hntI.2.2.1]
    exact arenaCell_some_lt hntI.1 hx

/-- `Input::declare` on a fresh inductive block at a ready input coupled to its journal keeps the physical core over
the same frames and returns the frame of `BlockCalls` on every outcome, failing the transaction on a refusal, given
the verifier frame and `generate_nested`'s frame. A refused input may hold rows the block installed before its
validation refused them; it keeps the core, which has no reserved-name clause (`EnvOK`'s `reservedSafe`), and
serves the rollback. -/
theorem declare_block_phys (hArc : ArcGetMutLaw) (vf : VerifierFrame) (hGen : GenerateNestedFrame)
    {fullInd : Bool} {p : RustPrefix} {owners : List Nat} {ij : InputJournal} {inp inp' : parse.Input}
    {d : ReachData} {blk : declaration.InductiveBlock}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hR : InputReach fullInd p ij inp d) (hcpl : InputCoupled p owners ij inp)
    (htf : inp.transaction_failed = false)
    (hfresh : declaration.identical.Input.identical_redeclaration inp (.Inductive blk) = Result.ok (.Ok false))
    (h : declaration.Input.declare inp (.Inductive blk) = Result.ok (res, inp')) :
    (∃ rows', InputCore inp' rows' d.frames.length) ∧ ReturnFrame inp inp' d.frames ∧
      inp'.transaction_failed = (match res with | .Ok _ => false | .Err _ => true) := by
  have hr := hR.ready htf
  have htrs : d.frames ≠ [] → core.option.Option.is_some inp.transaction = true := by
    intro hne
    rw [hR.transaction]
    cases hf : d.frames with
    | nil => exact absurd hf hne
    | cons s _ => rfl
  refine declare_inductive_frame hR.core.views.root hR.core.views.current htf hfresh hR.journaled hR.depUndo hr.cached
    htrs hR.core (fun r0 temp ha => add_typed_typedAt hArc
      (fun s o inds ctors header r hinds hbh hcb =>
        check_block_at_header hArc vf hGen hR.core hr.live hr.cached (hR.declsClosed hcpl htf) hr.checks.2
          hr.baseHolder hr.phys.1.2.1 hinds hbh hcb) ha) h

end Layered.Session
