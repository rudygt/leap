module

public import LeapRefinement.Transfer.Twin.DeclarationM4
public import LeapRefinement.Transfer.Twin.FixedInputReplay
public import LeapRefinement.Transfer.Twin.ParseInstallM4
public import LeapRefinement.Transfer.Twin.ParseViewNames
public import LeapRefinement.Transfer.Twin.ProjectionReplay
public meta import Lean
meta import LeapRefinement.Transfer.Derive

/-! Source equations for the front checks of an inductive block (m3-inductive §1.7, S0). -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Statement Leap.Host Leap.Host.Accessors Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Refinement.Terms
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- The name reads of the string-interning transfer: the flat bases of the names, the name keys, and the flat
intern and name maps. -/
def NameReadsOK (ev : env.Environment) : Prop :=
  FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names.base ∧
  FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base ∧
  (∀ fm, ev.name_intern.flat = some fm →
    FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
  (∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)

/-- `reserved_recursor_names_loop` interns `n.rec` for each remaining former name; a legal twin run is the source's
result. -/
theorem inductive.reserved_recursor_names_loop_src {iter : core.slice.iter.Iter U32} {input : parse.Input}
    {recnames : alloc.vec.Vec U32} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : alloc.vec.Vec U32 × parse.Input}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names_loop iter input recnames).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names_loop iter input recnames).entry q =
        ok (r, rest)) :
    inductive.reserved_recursor_names_loop iter input recnames = ok r := by
  have hn : NameReadsOK input.env := ⟨hnames, hkeys, hintern, hmap⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (NameReadsOK input.env → AllReplies (LegalReply pureClosures own) q →
        inductive.reserved_recursor_names_loop iter input recnames = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : core.slice.iter.Iter U32 × parse.Input × alloc.vec.Vec U32)
        (q : Cursor pureSignature) (w : alloc.vec.Vec U32 × parse.Input) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (NameReadsOK p.2.1.env → AllReplies (LegalReply pureClosures own) q →
            inductive.reserved_recursor_names_loop p.1 p.2.1 p.2.2 = ok w)) _
      ?_ () (iter, input, recnames) q r rest h
    intro _ ⟨it, inp, acc⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hn' hq'
    dsimp only at hn' hrun ⊢
    rw [inductive.reserved_recursor_names_loop]
    obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
    rw [hnext, bind_ok]
    cases o with
    | none =>
      exact (MBody.evalWith_lift_ok hrun).1
    | some n =>
      dsimp only at hrun ⊢
      obtain ⟨⟨i, e⟩, mid1, nameRun, hrun⟩ := bind_body_ok hrun
      obtain ⟨hn1, hn2, hn3, hn4⟩ := hn'
      have nameEq := env.Environment.str_name_src hn1 hn2 hn3 hn4 hq' nameRun
      obtain ⟨pre1, hpre1⟩ := body_prefix _ _ nameRun
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := by
        rw [hpre1] at hq'; exact allReplies_suffix hq'
      obtain ⟨acc1, hpush, hrun⟩ := bind_lift_ok hrun
      have hcall1 := MBody.evalWith_call_ok hrun
      have frame := str_name_backing nameEq
      obtain ⟨m1, m2, m3, m4⟩ := nameBacking_reads (after := e) (before := inp.env) frame hn1 hn2 hn3 hn4
      have hrec := (hcall () _ _ _ _ hcall1).2 ⟨m1, m2, m3, m4⟩ hq1
      simp [nameEq, hpush]
      exact hrec
  exact key.2 hn hq

/-- `reserved_recursor_names` (`inductive.rs:1014-1020`): a legal twin run is the source's result. -/
theorem inductive.reserved_recursor_names_src {input : parse.Input} {names : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec U32 × parse.Input}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names input names).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names input names).entry q = ok (r, rest)) :
    inductive.reserved_recursor_names input names = ok r := by
  have hn : NameReadsOK input.env := ⟨hnames, hkeys, hintern, hmap⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names.eq_body] at h
  obtain ⟨iter, iterEq, h⟩ := body_bind_lift_ok h
  unfold inductive.reserved_recursor_names
  rw [iterEq, bind_ok]
  exact inductive.reserved_recursor_names_loop_src hnames hkeys hintern hmap hq h

/-- The reads of `Environment::taken`: the flat declaration map and the name keys. -/
def TakenReadsOK (ev : env.Environment) : Prop :=
  (∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
  FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base

/-- `check_recursor_names_loop` refuses a primary recursor name that is taken, submitted or a constructor's; a legal
twin run is the source's result. -/
theorem inductive.check_recursor_names_loop_src {names : Slice U32} {ctors : Slice inductive.Ctor}
    {iter : core.slice.iter.Iter U32} {input : parse.Input} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names_loop names ctors iter input).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names_loop names ctors iter input).entry q =
        ok (r, rest)) :
    inductive.check_recursor_names_loop names ctors iter input = ok r := by
  have ht : TakenReadsOK input.env := ⟨hdecls, hkeys⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (TakenReadsOK input.env → AllReplies (LegalReply pureClosures own) q →
        inductive.check_recursor_names_loop names ctors iter input = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : Slice U32 × Slice inductive.Ctor × core.slice.iter.Iter U32 × parse.Input)
        (q : Cursor pureSignature) (w : core.result.Result Unit (error_ast.Error error.Diagnostic))
        (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (TakenReadsOK p.2.2.2.env → AllReplies (LegalReply pureClosures own) q →
            inductive.check_recursor_names_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w)) _
      ?_ () (names, ctors, iter, input) q r rest h
    intro _ ⟨ns, cs, it, inp⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro ht' hq'
    dsimp only at ht' hrun ⊢
    rw [inductive.check_recursor_names_loop]
    obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
    rw [hnext, bind_ok]
    cases o with
    | none => exact (MBody.evalWith_lift_ok hrun).1
    | some n =>
      dsimp only at hrun
      obtain ⟨taken, mid1, takenRun, hrun⟩ := bind_body_ok hrun
      have takenEq := env.Environment.taken_src ht'.1 ht'.2 hq' takenRun
      obtain ⟨pre1, hpre1⟩ := body_prefix _ _ takenRun
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
      by_cases ht1 : taken = true
      · replace hrun := (evalWith_dite_pos ht1).symm.trans hrun
        simp [takenEq, ht1]
        exact (MBody.evalWith_lift_ok hrun).1
      · replace hrun := (evalWith_dite_neg ht1).symm.trans hrun
        obtain ⟨b1, hb1, hrun⟩ := bind_lift_ok hrun
        by_cases hb : b1 = true
        · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
          simp [takenEq, ht1, hb1, hb]
          exact (MBody.evalWith_lift_ok hrun).1
        · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
          obtain ⟨i, hi, hrun⟩ := bind_lift_ok hrun
          obtain ⟨⟨b2, it2⟩, hb2, hrun⟩ := bind_lift_ok hrun
          by_cases hc : b2 = true
          · replace hrun := (evalWith_dite_pos hc).symm.trans hrun
            simp [takenEq, ht1, hb1, hb, hi, hb2, hc]
            exact (MBody.evalWith_lift_ok hrun).1
          · replace hrun := (evalWith_dite_neg hc).symm.trans hrun
            have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 ht' hq1
            simp [takenEq, ht1, hb1, hb, hi, hb2, hc]
            exact hrec
  exact key.2 ht hq

/-- `check_recursor_names` (`inductive.rs:1021-1036`): a legal twin run is the source's result. -/
theorem inductive.check_recursor_names_src {input : parse.Input} {recnames names : Slice U32}
    {ctors : Slice inductive.Ctor} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names input recnames names ctors).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names input recnames names ctors).entry q =
        ok (r, rest)) :
    inductive.check_recursor_names input recnames names ctors = ok r := by
  have ht : TakenReadsOK input.env := ⟨hdecls, hkeys⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names.eq_body] at h
  obtain ⟨iter, iterEq, h⟩ := body_bind_lift_ok h
  unfold inductive.check_recursor_names
  rw [iterEq, bind_ok]
  exact inductive.check_recursor_names_loop_src hdecls hkeys hq h

/-- `reserve_names_loop` inserts each submitted name into the used set until a name is taken or repeated; a legal
twin run is the source's result, and a stop at a name returns the input it was given. -/
private theorem reserve_names_loop_src_input
    {iter : core.iter.adapters.chain.Chain (core.iter.adapters.chain.Chain
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reserve_names.closure)
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.reserve_names.closure_1))
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Rec) inductive.reserve_names.closure_2)}
    {input : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (parse.Input × U32)}
    (ht : TakenReadsOK input.env)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop iter input used).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop iter input used).entry q = ok (r, rest)) :
    inductive.reserve_names_loop iter input used = ok r ∧ ∀ i n, r = .inr (i, n) → i = input := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.chain.Chain (core.iter.adapters.chain.Chain
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reserve_names.closure)
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.reserve_names.closure_1))
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Rec) inductive.reserve_names.closure_2) ×
        parse.Input × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (q : Cursor pureSignature)
      (w : _root_.Sum (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
        (parse.Input × U32)) (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (TakenReadsOK p.2.1.env → AllReplies (LegalReply pureClosures own) q →
          inductive.reserve_names_loop p.1 p.2.1 p.2.2 = ok w ∧ ∀ i n, w = .inr (i, n) → i = p.2.1)) _
    ?_ () (iter, input, used) q r rest h).2 ht hq
  intro _ ⟨it, inp, us⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro ht' hq'
  dsimp only at ht' hrun ⊢
  rw [inductive.reserve_names_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none =>
    have done := (MBody.evalWith_lift_ok hrun).1
    refine ⟨done, fun i n hw => ?_⟩
    cases (Result.ok_injective done).trans hw
  | some n =>
    dsimp only at hrun
    obtain ⟨taken, mid1, takenRun, hrun⟩ := bind_body_ok hrun
    have takenEq := env.Environment.taken_src ht'.1 ht'.2 hq' takenRun
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ takenRun
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    obtain ⟨s, hs, hrun⟩ := bind_lift_ok hrun
    cases s with
    | inl _ =>
      have done := (MBody.evalWith_lift_ok hrun).1
      refine ⟨?_, fun i n' hw => ?_⟩
      · simp [takenEq, hs]
        exact Result.ok_injective done
      · have := (Result.ok_injective done).trans hw
        cases this
        rfl
    | inr t =>
      obtain ⟨i, hs', c⟩ := t
      have same : i = inp := by
        by_cases hb : taken = true
        · simp [hb] at hs
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs
          obtain ⟨⟨b1, us1⟩, _, hs⟩ := bind_eq_ok hs
          by_cases hb1 : b1 = true
          · simp only [hb1] at hs
            cases Result.ok_injective hs
            rfl
          · simp [hb1] at hs
      subst same
      obtain ⟨hrec, hin⟩ := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 ht' hq1
      refine ⟨?_, hin⟩
      simp [takenEq, hs]
      exact hrec

/-- `reserve_names_loop`: a legal twin run is the source's result. -/
theorem inductive.reserve_names_loop_src
    {iter : core.iter.adapters.chain.Chain (core.iter.adapters.chain.Chain
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reserve_names.closure)
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.reserve_names.closure_1))
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Rec) inductive.reserve_names.closure_2)}
    {input : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (parse.Input × U32)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop iter input used).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop iter input used).entry q = ok (r, rest)) :
    inductive.reserve_names_loop iter input used = ok r :=
  (reserve_names_loop_src_input ⟨hdecls, hkeys⟩ hq h).1

/-- `reserve_names` (`inductive.rs:942-964`): a legal twin run is the source's result. -/
theorem inductive.reserve_names_src {input : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recs : Slice inductive.Rec} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (error_ast.Error error.Diagnostic)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserve_names input inds ctors recs).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserve_names input inds ctors recs).entry q = ok (r, rest)) :
    inductive.reserve_names input inds ctors recs = ok r := by
  have ht : TakenReadsOK input.env := ⟨hdecls, hkeys⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserve_names.eq_body] at h
  obtain ⟨used, hused, h⟩ := body_bind_lift_ok h
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
  obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
  obtain ⟨i2, hi2, h⟩ := body_bind_lift_ok h
  obtain ⟨m2, hm2, h⟩ := body_bind_lift_ok h
  obtain ⟨it, hit, h⟩ := body_bind_lift_ok h
  obtain ⟨s, mid, loopRun, h⟩ := body_bind_ok h
  obtain ⟨loopEq, loopInput⟩ := reserve_names_loop_src_input ht hq loopRun
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ loopRun
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  unfold inductive.reserve_names
  cases s with
  | inl hs =>
    simp [hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq]
    exact Result.ok_injective (body_lift_ok h).1
  | inr p =>
    obtain ⟨i3, n⟩ := p
    cases loopInput i3 n rfl
    dsimp only at h
    obtain ⟨taken, mid2, takenRun, h⟩ := body_bind_ok h
    have takenEq := env.Environment.taken_src ht.1 ht.2 hq1 takenRun
    obtain ⟨pre2, hpre2⟩ := body_prefix _ _ takenRun
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
    by_cases hb : taken = true
    · replace h := (body_dite_pos hb).symm.trans h
      simp [hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq, takenEq, hb]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      obtain ⟨i4, hi4, h⟩ := body_bind_lift_ok h
      cases Result.ok_injective (hi4.symm.trans hi)
      obtain ⟨⟨b1, i4'⟩, hb1, h⟩ := body_bind_lift_ok h
      by_cases hb1' : b1 = true
      · replace h := (body_dite_pos hb1').symm.trans h
        simp [hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq, takenEq, hb, hb1, hb1']
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hb1').symm.trans h
        obtain ⟨i5, hi5, h⟩ := body_bind_lift_ok h
        cases Result.ok_injective (hi5.symm.trans hi1)
        obtain ⟨f, hf, h⟩ := body_bind_lift_ok h
        obtain ⟨i6, hi6, h⟩ := body_bind_lift_ok h
        by_cases hgt : i6 > 1#usize
        · replace h := (body_dite_pos hgt).symm.trans h
          have hgt' : 1 < (↑i6 : ℕ) := by simpa using hgt
          obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
          have aEq : a = input.env.names := (Result.ok_injective ha).symm
          subst aEq
          obtain ⟨i7, hi7, h⟩ := body_bind_lift_ok h
          obtain ⟨args, mid3, argsRun, h⟩ := body_bind_ok h
          have argsEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names i7 = ok args :=
            arena_index_transfer .ArcStr hnames hq2 argsRun
          simp [hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq, takenEq, hb, hb1, hb1', hf, hi6, hgt', ha, hi7, argsEq]
          exact (body_lift_ok h).1
        · replace h := (body_dite_neg hgt).symm.trans h
          have hgt' : ¬ 1 < (↑i6 : ℕ) := by simpa using hgt
          simp [hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq, takenEq, hb, hb1, hb1', hf, hi6, hgt']
          exact (body_lift_ok h).1

/-- `check_block_closed_loop0` checks that each former and constructor type is closed; a legal twin run is the
source's result. -/
theorem inductive.check_block_closed_loop0_src
    {iter : core.iter.adapters.chain.Chain
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.check_block_closed.closure)
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.check_block_closed.closure_1)}
    {input : parse.Input} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum Unit (core.result.Result Unit (error_ast.Error error.Diagnostic))}
    (names : ArenaWF input.env.names) (packed : ArenaWF input.t.scope.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop0 iter input).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop0 iter input).entry q = ok (r, rest)) :
    inductive.check_block_closed_loop0 iter input = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop0.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.chain.Chain
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.check_block_closed.closure)
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.check_block_closed.closure_1) ×
        parse.Input)
      (q : Cursor pureSignature)
      (w : _root_.Sum Unit (core.result.Result Unit (error_ast.Error error.Diagnostic))) (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (p.2 = input → AllReplies (LegalReply pureClosures own) q →
          inductive.check_block_closed_loop0 p.1 p.2 = ok w)) _
    ?_ () (iter, input) q r rest h).2 rfl hq
  intro _ ⟨it, inp⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro hinp hq'
  dsimp only at hinp hrun ⊢
  subst hinp
  rw [inductive.check_block_closed_loop0]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some d =>
    dsimp only at hrun
    obtain ⟨res, mid1, closedRun, hrun⟩ := bind_body_ok hrun
    have closedEq := parse.Input.check_closed_src names packed hq' closedRun
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ closedRun
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    cases res with
    | Ok u =>
      have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
      simp [closedEq]
      exact hrec
    | Err e =>
      have done := (MBody.evalWith_lift_ok hrun).1
      simp [closedEq]
      exact Result.ok_injective done

/-- `check_block_closed` (`inductive.rs:821-836`) on the `.Generated` route, the only one `check_block` takes
for a session block: a legal twin run is the source's result. The `Export` loops are not covered. -/
theorem inductive.check_block_closed_generated_src {input : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {records : inductive.BlockRecords} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hgen : records = .Generated) (names : ArenaWF input.env.names) (packed : ArenaWF input.t.scope.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed input inds ctors records).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed input inds ctors records).entry q =
        ok (r, rest)) :
    inductive.check_block_closed input inds ctors records = ok r := by
  subst hgen
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_block_closed.eq_body] at h
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
  obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
  obtain ⟨s, mid, loopRun, h⟩ := body_bind_ok h
  have loopEq := inductive.check_block_closed_loop0_src names packed hq loopRun
  unfold inductive.check_block_closed
  rw [hi, bind_ok, hm, bind_ok, hi1, bind_ok, hm1, bind_ok, hc, bind_ok, loopEq, bind_ok]
  cases s with
  | inl _ => exact (body_lift_ok h).1
  | inr e => exact (body_lift_ok h).1

derive_transfer_source Leap.Host.Transfer.InductiveFront.name_map_get_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Twin.Bodies.L000_3
  with "0"

private abbrev LiteralLoopState := Slice U32 × core.slice.iter.Iter Str × env.Environment

private abbrev literalNameMapInvariant (_ : Unit) (state : LiteralLoopState) : Prop :=
  ∀ fm, (alloc.sync.Arc.deref state.2.2.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

theorem inductive.literal_has_occ_loop_src.agreement {names : Slice U32} {iter : core.slice.iter.Iter Str}
    {env1 : env.Environment} {own : Option InputId}
    (hmap : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) :
    PureReplyAgreement own ((Twin.Body.Kernel.inductive.literal_has_occ_loop names iter env1).eval
      (Twin.Body.Kernel.inductive.literal_has_occ_loop names iter env1).entry) := by
  rw [Twin.Body.Kernel.inductive.literal_has_occ_loop.eq_body]
  refine PrefixAgreement.mutual literalNameMapInvariant ?_ hmap
  intro i state calls oracle
  cases i
  obtain ⟨names, iter, env1⟩ := state
  apply MemberAgreement.introCore
  intro hmap
  apply PrefixAgreement.mbind PrefixAgreement.mlift
  intro step input middle next legal
  obtain ⟨chosen, remaining⟩ := step
  cases chosen with
  | none => exact PrefixAgreement.mlift
  | some text =>
    apply PrefixAgreement.mbind PrefixAgreement.mlift
    intro map input middle readMap legal
    have mapEq : map = alloc.sync.Arc.deref env1.name_map := by
      simpa only [env.Environment.impl.name_map] using
        (Result.ok_injective (MBody.evalWith_lift_ok readMap).1).symm
    subst map
    apply PrefixAgreement.mbind
      (PrefixAgreement.membed (InductiveFront.name_map_get_src.agreement hmap))
    intro found input middle lookup legal
    cases found with
    | none => exact PrefixAgreement.mcall (oracle _ _) hmap
    | some index =>
      apply PrefixAgreement.mbind PrefixAgreement.mlift
      intro contains input middle compare legal
      apply PrefixAgreement.mdite
      · intro same
        exact PrefixAgreement.mlift
      · intro different
        exact PrefixAgreement.mcall (oracle _ _) hmap

register_transfer_agreement inductive.literal_has_occ_loop_src.agreement
  for Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ_loop

/-- `literal_has_occ_loop` looks each literal's text up in the name map and asks whether the name is one of the
block's; a legal twin run is the source's result. -/
theorem inductive.literal_has_occ_loop_src {names : Slice U32} {iter : core.slice.iter.Iter Str}
    {env1 : env.Environment} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hmap : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ_loop names iter env1).eval
      (Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ_loop names iter env1).entry q = ok (r, rest)) :
    inductive.literal_has_occ_loop names iter env1 = ok r :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.inductive.literal_has_occ_loop.recovers names iter env1)
    (inductive.literal_has_occ_loop_src.agreement hmap) h hq

derive_transfer_source Leap.Host.Transfer.InductiveFront.literal_has_occ_src
  from Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ
  with "0.2"

/-- `literal_has_occ` (`inductive.rs:205-214`): a legal twin run is the source's result. -/
theorem inductive.literal_has_occ_src {env1 : env.Environment} {literals : Slice Str} {names : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hmap : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ env1 literals names).eval
      (Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ env1 literals names).entry q = ok (r, rest)) :
    inductive.literal_has_occ env1 literals names = ok r :=
  InductiveFront.literal_has_occ_src hmap hq h

/-- The reads of `reject_nested_names`: the packed and extra arenas of the terms' scope, the name keys and the
names. -/
def NestedReadsOK (input : parse.Input) : Prop :=
  ArenaWF input.t.scope.packed ∧ ArenaWF input.t.scope.extra ∧ ArenaWF input.env.name_keys ∧
  ArenaWF input.env.names

derive_transfer_source Leap.Host.Transfer.InductiveFront.reject_nested_names_loop_src
  from Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names_loop
  with "1.0.0.0.0" "1.0.0.1.0" "1.1.3.0" "1.1.1.0"

/-- `reject_nested_names_loop` walks the subterms of a type and refuses a constant or projection owner under the
reserved root `_nested`; a legal twin run is the source's result. -/
theorem inductive.reject_nested_names_loop_src {todo : alloc.vec.Vec U32} {input : parse.Input} {nm : U32}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic) ×
      std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × alloc.vec.Vec U32}
    (hpacked : ArenaWF input.t.scope.packed) (hextra : ArenaWF input.t.scope.extra)
    (hkeys : ArenaWF input.env.name_keys) (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names_loop todo input nm seen).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names_loop todo input nm seen).entry q = ok (r, rest)) :
    inductive.reject_nested_names_loop todo input nm seen = ok r :=
  InductiveFront.reject_nested_names_loop_src hpacked.base hextra.base hkeys.base hnames.base hq h

/-- `reject_nested_names` (`inductive.rs:1097-1132`): a legal twin run is the source's result. -/
theorem inductive.reject_nested_names_src {input : parse.Input} {nm e : U32}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec U32} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic) ×
      std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × alloc.vec.Vec U32}
    (hpacked : ArenaWF input.t.scope.packed) (hextra : ArenaWF input.t.scope.extra)
    (hkeys : ArenaWF input.env.name_keys) (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names input nm e seen todo).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names input nm e seen todo).entry q = ok (r, rest)) :
    inductive.reject_nested_names input nm e seen todo = ok r := by
  have hn : NestedReadsOK input := ⟨hpacked, hextra, hkeys, hnames⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names.eq_body] at h
  obtain ⟨t1, ht1, h⟩ := body_bind_lift_ok h
  obtain ⟨t2, ht2, h⟩ := body_bind_lift_ok h
  unfold inductive.reject_nested_names
  rw [ht1, bind_ok, ht2, bind_ok]
  exact inductive.reject_nested_names_loop_src hpacked hextra hkeys hnames hq h

/-- The reads of `reject_block_nested_names`: those of `reject_nested_names` and the idle copy and minted views
`reject_copy_name` reads. -/
def BlockNestedReadsOK (input : parse.Input) : Prop :=
  NestedReadsOK input ∧ input.views.minted.flat = none ∧ input.views.copy_of.flat = none

/-- `reject_block_nested_names_loop` refuses a former or constructor named under `_nested`, a copy name, or a
type mentioning a `_nested` constant; a legal twin run is the source's result. -/
theorem inductive.reject_block_nested_names_loop_src
    {iter : core.iter.adapters.chain.Chain
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reject_block_nested_names.closure)
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor)
        inductive.reject_block_nested_names.closure_1)}
    {input : parse.Input}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec U32} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hn : BlockNestedReadsOK input)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names_loop iter input seen todo).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names_loop iter input seen todo).entry q =
        ok (r, rest)) :
    inductive.reject_block_nested_names_loop iter input seen todo = ok r := by
  obtain ⟨hnest, minted, copyOf⟩ := hn
  obtain ⟨packed, extra, keys, names⟩ := id hnest
  rw [Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.chain.Chain
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reject_block_nested_names.closure)
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor)
          inductive.reject_block_nested_names.closure_1) × parse.Input ×
        std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × alloc.vec.Vec U32)
      (q : Cursor pureSignature) (w : core.result.Result Unit (error_ast.Error error.Diagnostic))
      (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (p.2.1 = input → AllReplies (LegalReply pureClosures own) q →
          inductive.reject_block_nested_names_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w)) _
    ?_ () (iter, input, seen, todo) q r rest h).2 rfl hq
  clear h
  intro _ ⟨it, inp, sn, td⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro hinp hq'
  dsimp only at hinp hrun ⊢
  subst inp
  rw [inductive.reject_block_nested_names_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some d =>
    dsimp only at hrun
    obtain ⟨rooted, mid1, rootRun, hrun⟩ := bind_body_ok hrun
    have rootEq := env.Environment.has_root_src keys hq' rootRun
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ rootRun
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    by_cases hr : rooted = true
    · replace hrun := (evalWith_dite_pos hr).symm.trans hrun
      obtain ⟨a, ha, hrun⟩ := bind_lift_ok hrun
      have aEq : a = input.env.names := (Result.ok_injective ha).symm
      subst aEq
      obtain ⟨i7, hi7, hrun⟩ := bind_lift_ok hrun
      obtain ⟨args, mid4, argsRun, hrun⟩ := bind_body_ok hrun
      have argsEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names i7 = ok args :=
        arena_index_transfer .ArcStr names.base hq1 argsRun
      have done := (MBody.evalWith_lift_ok hrun).1
      simp only [core.convert.IntoFrom.into] at done ⊢
      simp [rootEq, hr, ha, hi7, argsEq]
      exact done
    · replace hrun := (evalWith_dite_neg hr).symm.trans hrun
      obtain ⟨copy, mid2, copyRun, hrun⟩ := bind_body_ok hrun
      have copyEq := parse.views.Input.reject_copy_name_src keys names minted copyOf hq1 copyRun
      obtain ⟨pre2, hpre2⟩ := body_prefix _ _ copyRun
      have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
      cases copy with
      | Err err =>
        have done := (MBody.evalWith_lift_ok hrun).1
        simp [rootEq, hr, copyEq]
        exact Result.ok_injective done
      | Ok u =>
        dsimp only at hrun
        obtain ⟨⟨r1, sn1, td1⟩, mid3, nestRun, hrun⟩ := bind_body_ok hrun
        have nestEq := inductive.reject_nested_names_src hnest.1 hnest.2.1 hnest.2.2.1 hnest.2.2.2 hq2 nestRun
        obtain ⟨pre3, hpre3⟩ := body_prefix _ _ nestRun
        have hq3 : AllReplies (LegalReply pureClosures own) mid3 := allReplies_suffix (hpre3 ▸ hq2)
        cases r1 with
        | Ok u' =>
          have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq3
          simp [rootEq, hr, copyEq, nestEq]
          exact hrec
        | Err err =>
          have done := (MBody.evalWith_lift_ok hrun).1
          simp [rootEq, hr, copyEq, nestEq]
          exact Result.ok_injective done

/-- `reject_block_nested_names` (`inductive.rs:997-1012`): a legal twin run is the source's result. -/
theorem inductive.reject_block_nested_names_src {input : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hn : BlockNestedReadsOK input)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names input inds ctors).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names input inds ctors).entry q = ok (r, rest)) :
    inductive.reject_block_nested_names input inds ctors = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names.eq_body] at h
  obtain ⟨sn, hsn, h⟩ := body_bind_lift_ok h
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
  obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
  unfold inductive.reject_block_nested_names
  rw [hsn, bind_ok, hi, bind_ok, hm, bind_ok, hi1, bind_ok, hm1, bind_ok, hc, bind_ok]
  exact inductive.reject_block_nested_names_loop_src hn hq h

/-- The state of `uniform_loop`. -/
abbrev UniformLoopState :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32) × term.Terms × env.Environment × U32 × Usize ×
    U32 × std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global × U32 ×
    small_args.Arguments × U32 × Bool × scope_backend.Storage × U32 × Bool × Bool × Slice U32

derive_transfer_source Leap.Host.Transfer.InductiveFront.uniform_loop_src
  from Leap.Host.Twin.Body.Kernel.inductive.uniform_loop
  with "1.0.0.0" "1.0.1.0" "2.1.0"

/-- `uniform_loop` checks that each of a constant's leading arguments is the bound variable of the matching
parameter; a legal twin run is the source's result. -/
theorem inductive.uniform_loop_src
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)} {t : term.Terms}
    {env1 : env.Environment} {e : U32} {np : Usize} {depth : U32}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {f : U32} {args : small_args.Arguments} {n : U32} {empty : Bool} {s : scope_backend.Storage} {n1 : U32}
    {empty1 levelsMatch : Bool} {s1 : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra) (names : ArenaWF env1.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.uniform_loop iter t env1 e np depth seen f args n empty s n1 empty1
        levelsMatch s1).eval
      (Leap.Host.Twin.Body.Kernel.inductive.uniform_loop iter t env1 e np depth seen f args n empty s n1 empty1
        levelsMatch s1).entry q = ok (r, rest)) :
    inductive.uniform_loop iter t env1 e np depth seen f args n empty s n1 empty1 levelsMatch s1 = ok r :=
  InductiveFront.uniform_loop_src packed.base extra.base names.base hq h

/-- The state of `uniform`. -/
abbrev UniformState :=
  term.Terms × env.Environment × U32 × Slice U32 × Slice U32 × Usize × U32 ×
    std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev UniformSeen :=
  std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev UniformResult := core.result.Result Unit (error_ast.Error error.Diagnostic) × UniformSeen

private abbrev UniformReads (t : term.Terms) (ev : env.Environment) : Prop :=
  FlatBaseOK PageRecordKind.PackedNode.record t.scope.packed.base ∧
  FlatBaseOK PageRecordKind.ArrayU322.record t.scope.extra.base ∧
  FlatBaseOK PageRecordKind.U32.record t.scope.level_args.base ∧
  FlatBaseOK PageRecordKind.ArcStr.record ev.names.base ∧
  (∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)

private abbrev uniformInvariant (_ : Unit) (state : UniformState) : Prop :=
  UniformReads state.1 state.2.1

-- Extract the two node dispatches from the generated mutual member.
open Lean Elab Term Meta in
local elab "uniform_fragment% " state:ident spine:ident seen:ident headView:ident node:ident mode:ident : term => do
  let state ← elabTerm state none
  let spine ← elabTerm spine none
  let seen ← elabTerm seen none
  let headView ← elabTerm headView none
  let node ← elabTerm node none
  let mut fields := #[]
  let mut tail := state
  for _ in [:7] do
    fields := fields.push (mkProj ``Prod 0 tail)
    tail := mkProj ``Prod 1 tail
  let equation ← mkAppM ``Twin.Body.Kernel.inductive.uniform.eq_body (fields.push tail)
  let some (_, _, rhs) := (← inferType equation).eq? | throwError "expected the uniform body equation"
  let member := (mkApp2 (rhs.getArg! 4) (mkConst ``Unit.unit) state).headBeta
  let inserted ← mkAppM ``Prod.mk #[mkConst ``Bool.true, seen]
  let choose := (mkApp member.appArg! inserted).headBeta
  let afterInsert := (choose.getArg! 3).bindingBody!
  let afterSpine := (mkApp afterInsert.appArg! spine).headBeta
  let store := mkProj ``term.Terms 0 fields[0]!
  let readHead := (mkApp afterSpine.appArg! store).headBeta
  let compare := (mkApp readHead.appArg! headView).headBeta
  unless compare.isAppOf ``MBody.bind do throwError "expected uniform former check"
  let former := compare.getArg! (compare.getAppNumArgs - 2)
  if mode.getId == `former then return former
  let result := (← inferType former).getAppArgs.back!
  let selected := mkApp3 (mkConst ``Sum.inl [Level.zero, Level.zero])
    result.getAppArgs[0]! result.getAppArgs[1]! seen
  let afterFormer ← whnfCore (mkApp compare.appArg! selected)
  let readNode := (mkApp afterFormer.appArg! store).headBeta
  pure (mkApp readNode.appArg! node).headBeta

private noncomputable def uniformFormer (state : UniformState) (spine : U32 × small_args.Arguments)
    (seen : UniformSeen) (headView : scope_backend.NodeView) :=
  uniform_fragment% state spine seen headView headView former

private noncomputable def uniformSubterms (state : UniformState) (spine : U32 × small_args.Arguments)
    (seen : UniformSeen) (headView node : scope_backend.NodeView) :=
  uniform_fragment% state spine seen headView node subterms

private theorem uniformNameReport_agree {ev : env.Environment} {n : U32}
    {report : alloc.sync.Arc Str → Result (UniformSeen ⊕ UniformResult)} {own : Option InputId}
    {calls : Unit → UniformState → Core pureSignature UniformResult}
    (names : FlatBaseOK PageRecordKind.ArcStr.record ev.names.base) :
    let body : MBody pureSignature Unit (fun _ => UniformState) (fun _ => UniformResult)
        (UniformSeen ⊕ UniformResult) :=
      (MBody.lift (env.Environment.impl.names ev)).bind fun arena =>
        (MBody.lift (lift (UScalar.cast .Usize n))).bind fun index =>
          (MBody.ofBody (Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_5
            arena index)).bind fun label =>
            MBody.lift (report label)
    PureReplyAgreement own (body.evalWith calls body.entry) := by
  dsimp only
  apply PrefixAgreement.mbind PrefixAgreement.mlift
  intro arena input middle view legal
  have arenaEq : arena = ev.names := (Result.ok_injective (MBody.evalWith_lift_ok view).1).symm
  subst arena
  transfer_agreement

private theorem uniformConst_agree {state : UniformState} {spine : U32 × small_args.Arguments}
    {seen : UniformSeen} {n : U32} {empty : Bool} {own : Option InputId}
    {calls : Unit → UniformState → Core pureSignature UniformResult}
    (reads : UniformReads state.1 state.2.1) :
    PureReplyAgreement own ((uniformFormer state spine seen (.Const n empty)).evalWith calls
      (uniformFormer state spine seen (.Const n empty)).entry) := by
  obtain ⟨t, ev, e, names, levels, np, depth, previous⟩ := state
  obtain ⟨packed, extra, levelArgs, nameBase, nameMap⟩ := reads
  unfold uniformFormer
  apply PrefixAgreement.mbind PrefixAgreement.mlift
  intro occurs input middle contains legal
  apply PrefixAgreement.mdite
  · intro belongs
    apply PrefixAgreement.mbind PrefixAgreement.mlift
    intro arguments input middle read legal
    apply PrefixAgreement.mdite
    · intro atMost
      apply PrefixAgreement.mbind
      · transfer_agreement
      · intro equalLevels input middle compare legal
        apply PrefixAgreement.mbind PrefixAgreement.mlift
        intro arguments input middle read legal
        apply PrefixAgreement.mdite
        · intro wrongArity
          exact uniformNameReport_agree nameBase
        · intro correctArity
          apply PrefixAgreement.mdite
          · intro correctLevels
            apply PrefixAgreement.mbind PrefixAgreement.mlift
            intro bound input middle cast legal
            apply PrefixAgreement.mdite
            · intro loose
              exact uniformNameReport_agree nameBase
            · intro bound
              transfer_agreement
          · intro wrongLevels
            exact uniformNameReport_agree nameBase
    · intro tooMany
      exact PrefixAgreement.mlift
  · intro foreign
    exact PrefixAgreement.mlift

private theorem uniformFormer_agree {state : UniformState} {spine : U32 × small_args.Arguments}
    {seen : UniformSeen} {headView : scope_backend.NodeView} {own : Option InputId}
    {calls : Unit → UniformState → Core pureSignature UniformResult}
    (reads : UniformReads state.1 state.2.1) :
    PureReplyAgreement own ((uniformFormer state spine seen headView).evalWith calls
      (uniformFormer state spine seen headView).entry) := by
  cases headView
  case Const n empty => exact uniformConst_agree reads
  all_goals exact PrefixAgreement.mlift

private theorem uniformSubterms_agree {state : UniformState} {spine : U32 × small_args.Arguments}
    {seen : UniformSeen} {headView node : scope_backend.NodeView} {own : Option InputId}
    {calls : Unit → UniformState → Core pureSignature UniformResult}
    (oracle : ∀ i p, CoreSpec (MemberAgreement (Out := fun _ => UniformResult) own uniformInvariant i p) (calls i p))
    (reads : UniformReads state.1 state.2.1) :
    PureReplyAgreement own ((uniformSubterms state spine seen headView node).evalWith calls
      (uniformSubterms state spine seen headView node).entry) := by
  obtain ⟨packed, extra, levelArgs, names, nameMap⟩ := reads
  unfold uniformSubterms
  transfer_agreement

theorem inductive.uniform_src.agreement {t : term.Terms} {env1 : env.Environment}
    {e : U32} {names levels : Slice U32} {np : Usize} {depth : U32}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId}
    (packed : FlatBaseOK PageRecordKind.PackedNode.record t.scope.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record t.scope.extra.base)
    (levelArgs : FlatBaseOK PageRecordKind.U32.record t.scope.level_args.base)
    (nameBase : FlatBaseOK PageRecordKind.ArcStr.record env1.names.base)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) :
    PureReplyAgreement own ((Twin.Body.Kernel.inductive.uniform t env1 e names levels np depth seen).eval
      (Twin.Body.Kernel.inductive.uniform t env1 e names levels np depth seen).entry) := by
  rw [Twin.Body.Kernel.inductive.uniform.eq_body]
  refine PrefixAgreement.mutual uniformInvariant ?_ ⟨packed, extra, levelArgs, nameBase, nameMap⟩
  intro i state calls oracle
  cases i
  obtain ⟨t, ev, e, names, levels, np, depth, seen⟩ := state
  apply MemberAgreement.introCore
  intro reads
  have bases := reads
  obtain ⟨packed, extra, levelArgs, nameBase, nameMap⟩ := bases
  apply PrefixAgreement.mbind PrefixAgreement.mlift
  intro inserted input middle insert legal
  apply PrefixAgreement.mdite
  · intro fresh
    apply PrefixAgreement.mbind (PrefixAgreement.membed (term.Terms.spine_src.agreement packed extra))
    intro spine input middle readSpine legal
    apply PrefixAgreement.mbind PrefixAgreement.mlift
    intro store input middle deref legal
    have storeValue : (.ok t.scope : Result scope_backend.Storage) = .ok store :=
      (MBody.evalWith_lift_ok deref).1
    have storeEq := Result.ok_injective storeValue
    subst store
    apply PrefixAgreement.mbind
      (PrefixAgreement.membed (scope_backend.Storage.view_node_flat_src.agreement packed extra))
    intro headView input middle view legal
    apply PrefixAgreement.mbind
      (uniformFormer_agree (state := (t, ev, e, names, levels, np, depth, seen))
        (spine := spine) (seen := inserted.2) (headView := headView) reads)
    intro stage input middle compare legal
    cases stage with
    | inr out => exact PrefixAgreement.mlift
    | inl nextSeen =>
      apply PrefixAgreement.mbind PrefixAgreement.mlift
      intro store input middle deref legal
      have storeValue : (.ok t.scope : Result scope_backend.Storage) = .ok store :=
        (MBody.evalWith_lift_ok deref).1
      have storeEq := Result.ok_injective storeValue
      subst store
      apply PrefixAgreement.mbind
        (PrefixAgreement.membed (scope_backend.Storage.view_node_flat_src.agreement packed extra))
      intro node input middle view legal
      exact uniformSubterms_agree (state := (t, ev, e, names, levels, np, depth, seen))
        (spine := spine) (seen := nextSeen) (headView := headView) (node := node) oracle reads
  · intro known
    exact PrefixAgreement.mlift

register_transfer_agreement inductive.uniform_src.agreement for Leap.Host.Twin.Body.Kernel.inductive.uniform

/-- `uniform` (`inductive.rs:337-397`) checks that the block's own formers occur only applied to the block
parameters and outside literal expansions and projection owners; a legal twin run is the source's result. -/
theorem inductive.uniform_src {t : term.Terms} {env1 : env.Environment} {e : U32} {names levels : Slice U32}
    {np : Usize} {depth : U32}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic) ×
      std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra) (levelArgs : ArenaWF t.scope.level_args)
    (hnames : ArenaWF env1.names)
    (hmap : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.uniform t env1 e names levels np depth seen).eval
      (Leap.Host.Twin.Body.Kernel.inductive.uniform t env1 e names levels np depth seen).entry q = ok (r, rest)) :
    inductive.uniform t env1 e names levels np depth seen = ok r :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.inductive.uniform.recovers t env1 e names levels np depth seen)
    (inductive.uniform_src.agreement packed.base extra.base levelArgs.base hnames.base hmap) h hq

/-- `check_ctor_params_loop` checks each constructor's safety, universe parameters, parameter count and the
uniform occurrences of the block's formers in its type; a legal twin run is the source's result. -/
theorem inductive.check_ctor_params_loop_src {ps names levels : Slice U32} {iter : core.slice.iter.Iter inductive.Ctor}
    {input : parse.Input} {np : Usize} {unsafe_ : Bool}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (packed : ArenaWF input.t.scope.packed) (extra : ArenaWF input.t.scope.extra)
    (levelArgs : ArenaWF input.t.scope.level_args) (hnames : ArenaWF input.env.names)
    (hmap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params_loop ps names levels iter input np unsafe_ seen).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params_loop ps names levels iter input np unsafe_ seen).entry
        q = ok (r, rest)) :
    inductive.check_ctor_params_loop ps names levels iter input np unsafe_ seen = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : Slice U32 × Slice U32 × Slice U32 × core.slice.iter.Iter inductive.Ctor × parse.Input × Usize × Bool ×
        std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (q : Cursor pureSignature) (w : core.result.Result Unit (error_ast.Error error.Diagnostic))
      (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (p.2.2.2.2.1 = input → AllReplies (LegalReply pureClosures own) q →
          inductive.check_ctor_params_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2 = ok w)) _
    ?_ () (ps, names, levels, iter, input, np, unsafe_, seen) q r rest h).2 rfl hq
  clear h
  intro _ ⟨ps', ns, lv, it, inp, np', us, sn⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro hinp hq'
  dsimp only at hinp hrun ⊢
  subst inp
  rw [inductive.check_ctor_params_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some c =>
    dsimp only at hrun
    by_cases hu : (c.d.unsafe_ != us) = true
    · replace hrun := (evalWith_dite_pos hu).symm.trans hrun
      have huN : ¬ c.d.unsafe_ = us := by simpa using hu
      have done := (MBody.evalWith_lift_ok hrun).1
      simp only [core.convert.IntoFrom.into] at done ⊢
      simp [huN]
      exact done
    · replace hrun := (evalWith_dite_neg hu).symm.trans hrun
      have huN : c.d.unsafe_ = us := by simpa using hu
      obtain ⟨pn, hpn, hrun⟩ := bind_lift_ok hrun
      by_cases hp : pn = true
      · replace hrun := (evalWith_dite_pos hp).symm.trans hrun
        have done := (MBody.evalWith_lift_ok hrun).1
        simp only [core.convert.IntoFrom.into] at done ⊢
        simp [huN, hpn, hp]
        exact done
      · replace hrun := (evalWith_dite_neg hp).symm.trans hrun
        by_cases hc : (c.params != np') = true
        · replace hrun := (evalWith_dite_pos hc).symm.trans hrun
          have hcN : ¬ c.params.val = np'.val := by simpa using hc
          have done := (MBody.evalWith_lift_ok hrun).1
          simp only [core.convert.IntoFrom.into] at done ⊢
          simp [huN, hpn, hp, hcN]
          exact done
        · replace hrun := (evalWith_dite_neg hc).symm.trans hrun
          have hcN : c.params.val = np'.val := by simpa using hc
          obtain ⟨⟨ru, sn1⟩, mid1, uniRun, hrun⟩ := bind_body_ok hrun
          have uniEq := inductive.uniform_src packed extra levelArgs hnames hmap hq' uniRun
          obtain ⟨pre1, hpre1⟩ := body_prefix _ _ uniRun
          have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
          cases ru with
          | Ok u =>
            have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
            simp [huN, hpn, hp, hcN, uniEq]
            exact hrec
          | Err err =>
            have done := (MBody.evalWith_lift_ok hrun).1
            simp [huN, hpn, hp, hcN, uniEq]
            exact Result.ok_injective done

/-- `check_ctor_params` (`inductive.rs:976-996`): a legal twin run is the source's result. -/
theorem inductive.check_ctor_params_src {input : parse.Input} {ctors : Slice inductive.Ctor} {ps : Slice U32}
    {np : Usize} {names levels : Slice U32} {unsafe_ : Bool} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (packed : ArenaWF input.t.scope.packed) (extra : ArenaWF input.t.scope.extra)
    (levelArgs : ArenaWF input.t.scope.level_args) (hnames : ArenaWF input.env.names)
    (hmap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params input ctors ps np names levels unsafe_).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params input ctors ps np names levels unsafe_).entry q =
        ok (r, rest)) :
    inductive.check_ctor_params input ctors ps np names levels unsafe_ = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params.eq_body] at h
  obtain ⟨sn, hsn, h⟩ := body_bind_lift_ok h
  obtain ⟨it, hit, h⟩ := body_bind_lift_ok h
  unfold inductive.check_ctor_params
  rw [hsn, bind_ok, hit, bind_ok]
  exact inductive.check_ctor_params_loop_src packed extra levelArgs hnames hmap hq h

/-- A returning pure run of `fresh_universe`'s `FnMut` closure on a cursor of legal replies gives the source
equation. The closure is `(env, text)`: it looks the handle up in the names arena and compares the page's text
against the captured one, returning the boolean and the closure unchanged. -/
theorem
    inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut_src
    {c : inductive.fresh_universe.closure} {args : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × inductive.fresh_universe.closure}
    (hb : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord c.1.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut c args).eval
      (Leap.Host.Twin.Body.Kernel.inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut c args).entry q =
      ok (r, rest)) :
    inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut.eq_body] at h
  unfold inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
  change Std.bind (env.Environment.impl.names c.1) _ = Result.ok r
  obtain ⟨a, h1, h⟩ := body_bind_lift_ok h
  have hnames : a = c.1.names := by
    unfold env.Environment.impl.names at h1
    exact (Result.ok_injective h1).symm
  subst hnames
  rw [h1]
  rw [bind_ok]
  obtain ⟨i, h2, h⟩ := body_bind_lift_ok h
  rw [h2]
  rw [bind_ok]
  obtain ⟨a1, mid, hidx, h⟩ := body_bind_ok h
  have hidx' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord c.1.names i = ok a1 :=
    arena_index_transfer .ArcStr hb hq hidx
  rw [hidx']
  rw [bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer
