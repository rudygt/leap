module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.Storage
public import LeapRefinement.Transfer.Twin.Env

/-! Transfers for `parse.views`: a returning twin run on a cursor of legal replies is the source's result. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (GetKind twinGet get_transfer)
open Leap.Host.Generated (PageRecordKind)
open Leap.Refinement.Terms (FlatBaseOK)

namespace Leap.Host.Transfer

theorem parse.views.ModuleViews.includes_src {self : parse.views.ModuleViews}
    {current owner : U32} {own : Option InputId} {q rest : Cursor pureSignature} {b : Bool}
    (hb : FlatBaseOK GetKind.VecU64.kind.record self.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.includes self current owner).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.includes self current owner).entry q = ok (b, rest)) :
    parse.views.ModuleViews.includes self current owner = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.includes.eq_body] at h
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  obtain ⟨cl, mid, hcl, h⟩ := body_bind_ok h
  have hcl' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord self.closures i1 = ok cl :=
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src GetKind.VecU64 hb hq hcl
  unfold parse.views.ModuleViews.includes
  rw [hi1, bind_ok, hcl', bind_ok]
  exact (body_lift_ok h).1

theorem parse.views.ModuleViews.name_precedes_src {self : parse.views.ModuleViews}
    {left right : Usize} {own : Option InputId} {q rest : Cursor pureSignature} {b : Bool}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.name_precedes self left right).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.name_precedes self left right).entry q = ok (b, rest)) :
    parse.views.ModuleViews.name_precedes self left right = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.name_precedes.eq_body] at h
  obtain ⟨cl, mid, hcl, h⟩ := body_bind_ok h
  have hq1 : AllReplies (LegalReply pureClosures own) mid := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hcl; exact allReplies_suffix hq
  have hcl' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.names left = ok cl :=
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src GetKind.ArcStr hb hq hcl
  obtain ⟨u1, hu1, h⟩ := body_bind_lift_ok h
  obtain ⟨u2, hu2, h⟩ := body_bind_lift_ok h
  obtain ⟨cl2, mid2, hcl2, h⟩ := body_bind_ok h
  have hcl2' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.names right = ok cl2 :=
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src GetKind.ArcStr hb hq1 hcl2
  unfold parse.views.ModuleViews.name_precedes
  rw [hcl', bind_ok, hu1, bind_ok, hu2, bind_ok, hcl2', bind_ok]
  exact (body_lift_ok h).1

theorem parse.views.ModuleViews.visible_src {self : parse.views.ModuleViews}
    {n : U32} {own : Option InputId} {q rest : Cursor pureSignature} {b : Bool}
    (hb : FlatBaseOK GetKind.VecU64.kind.record self.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.visible self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.visible self n).entry q = ok (b, rest)) :
    parse.views.ModuleViews.visible self n = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.visible.eq_body] at h
  unfold parse.views.ModuleViews.visible
  generalize hc : self.current = c at h
  cases c with
  | none =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | some current =>
    dsimp only at h ⊢
    obtain ⟨oo, hoo, h⟩ := body_bind_lift_ok h
    cases oo with
    | none =>
      dsimp only at h ⊢
      rw [hoo, bind_ok]
      exact (body_lift_ok h).1
    | some n' =>
      rw [hoo, bind_ok]
      exact parse.views.ModuleViews.includes_src hb hq h

/-- A returning pure run of `has_copy_component_loop` gives the source equation, by
`Body.mutual_spec` with the prefix-shaped spec. -/
theorem parse.views.has_copy_component_loop_src {env1 : env.Environment} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (hw : ArenaWF env1.name_keys)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.has_copy_component_loop env1 n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.has_copy_component_loop env1 n).entry q = ok (out, rest)) :
    parse.views.has_copy_component_loop env1 n = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.has_copy_component_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : env.Environment × U32) (q : Cursor pureSignature) (out : Bool) mid =>
      (∃ used, q = used ++ mid) ∧
        (ArenaWF p.1.name_keys → AllReplies (LegalReply pureClosures own) q →
          parse.views.has_copy_component_loop p.1 p.2 = ok out)) _ ?_ () (env1, n) q out rest h |>.2 hw hq
  intro _ p callCore hcall q' out' mid' hrun
  obtain ⟨env2, n2⟩ := p
  refine ⟨member_prefix (fun i x q w mid hs => (hcall i x q w mid hs).1) _ _ hrun, fun hw' hq' => ?_⟩
  obtain ⟨nk, mid1, hnk, hrun⟩ := bind_body_ok hrun
  have hnk' : env.Environment.name_key env2 n2 = ok nk := env.Environment.name_key_src hw'.base hq' hnk
  obtain ⟨u, hu⟩ := body_prefix _ _ hnk
  have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu ▸ hq')
  rw [parse.views.has_copy_component_loop]
  rw [hnk', bind_ok]
  obtain ⟨vo, hvo, hrun⟩ := bind_lift_ok hrun
  rw [hvo, bind_ok]
  dsimp only at hrun
  cases vo with
  | inl pre =>
    dsimp only at hrun
    have hrec : (∃ used, mid1 = used ++ mid') ∧
        (ArenaWF env2.name_keys → AllReplies (LegalReply pureClosures own) mid1 →
          parse.views.has_copy_component_loop env2 pre = ok out') :=
      hcall () (env2, pre) mid1 out' mid' (MBody.evalWith_call_ok hrun)
    exact hrec.2 hw' hq1
  | inr b =>
    dsimp only at hrun
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning pure run of `has_copy_component` gives the source equation. -/
theorem parse.views.has_copy_component_src {env1 : env.Environment} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (hw : ArenaWF env1.name_keys)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.has_copy_component env1 n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.has_copy_component env1 n).entry q = ok (out, rest)) :
    parse.views.has_copy_component env1 n = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.has_copy_component.eq_body] at h
  unfold parse.views.has_copy_component
  exact parse.views.has_copy_component_loop_src hw hq h

/-- A returning pure run of `Input::visible_constant` gives the source equation. -/
theorem parse.views.Input.visible_constant_src {self : parse.Input} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32}
    (hfm : ∀ fm, self.views.local.flat = some fm →
      FlatBaseOK Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.visible_constant self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.visible_constant self n).entry q = ok (r, rest)) :
    parse.views.Input.visible_constant self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.visible_constant.eq_body] at h
  unfold parse.views.Input.visible_constant
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  rw [ha, bind_ok]
  by_cases hz : a = 0#usize
  · replace h := (body_dite_pos hz).symm.trans h
    simp only [hz, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hz).symm.trans h
    simp only [hz, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
    have hg' := Leap.Host.Accessors.mapGet_U32_EqU32_Blanket_PairU32U32 hfm hq hg
    rw [hg', bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of `Input::repeated` gives the source equation. -/
theorem parse.views.Input.repeated_src {self : parse.Input} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hfm1 : ∀ fm, self.views.copies.flat = some fm →
      FlatBaseOK Kernel.PairU32VecU32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hfm2 : ∀ fm, self.views.local.flat = some fm →
      FlatBaseOK Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.repeated self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.repeated self n).entry q = ok (r, rest)) :
    parse.views.Input.repeated self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.repeated.eq_body] at h
  unfold parse.views.Input.repeated
  obtain ⟨b, mid, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapContainsKey_U32_Vec_EqU32_Blanket_PairU32VecU32 hfm1 hq hg
  rw [hg', bind_ok]
  by_cases hb : b = true
  · replace h := (body_dite_pos hb).symm.trans h
    simp only [hb, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hb).symm.trans h
    simp only [hb, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨u, hu⟩ := body_prefix _ _ hg
    have hq2 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
    obtain ⟨o, mid2, hg2, h⟩ := body_bind_ok h
    have hg2' := Leap.Host.Accessors.mapGet_U32_EqU32_Blanket_PairU32U32 hfm2 hq2 hg2
    unfold storage.Map.contains_key
    rw [hg2', bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of `Input::is_current_view_copy` gives the source equation. -/
theorem parse.views.Input.is_current_view_copy_src {self : parse.Input} {copy : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hfm : ∀ fm, self.views.minted.flat = some fm →
      FlatBaseOK Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hfm2 : ∀ fm, self.views.copy_of.flat = some fm →
      FlatBaseOK Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.is_current_view_copy self copy).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.is_current_view_copy self copy).entry q = ok (r, rest)) :
    parse.views.Input.is_current_view_copy self copy = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.is_current_view_copy.eq_body] at h
  unfold parse.views.Input.is_current_view_copy
  obtain ⟨b, mid, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapContainsKey_U32_EqU32_Blanket_PairU32U32 hfm hq hg
  rw [hg', bind_ok]
  by_cases hb : b = true
  · replace h := (body_dite_pos hb).symm.trans h
    simp only [hb, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hb).symm.trans h
    simp only [hb, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨u, hu⟩ := body_prefix _ _ hg
    have hq2 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
    obtain ⟨o, mid2, hg2, h⟩ := body_bind_ok h
    have hg2' := Leap.Host.Accessors.mapContainsKey_U32_EqU32_Blanket_PairU32U32 hfm2 hq2 hg2
    rw [hg2', bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of `Input::declared` gives the source equation. -/
theorem parse.views.Input.declared_src {self : parse.Input} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hfmL : ∀ fm, self.views.local.flat = some fm →
      FlatBaseOK Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hfmD : ∀ m, env.Environment.impl.decls self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hfmC : FlatBaseOK GetKind.VecU64.kind.record self.views.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.declared self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.declared self n).entry q = ok (r, rest)) :
    parse.views.Input.declared self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.declared.eq_body] at h
  unfold parse.views.Input.declared
  obtain ⟨c, mid1, hvc, h⟩ := body_bind_ok h
  have hvc' : parse.views.Input.visible_constant self n = ok c :=
    parse.views.Input.visible_constant_src hfmL hq hvc
  rw [hvc', bind_ok]
  obtain ⟨u, hu⟩ := body_prefix _ _ hvc
  have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu ▸ hq)
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  rw [hm, bind_ok]
  obtain ⟨b, mid2, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
    (hfmD m hm) hq1 hg
  rw [hg', bind_ok]
  by_cases hb : b = true
  · replace h := (body_dite_pos hb).symm.trans h
    simp only [hb, ↓reduceIte]
    obtain ⟨u2, hu2⟩ := body_prefix _ _ hg
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
    exact parse.views.ModuleViews.visible_src hfmC hq2 h
  · replace h := (body_dite_neg hb).symm.trans h
    simp only [hb, ↓reduceIte, Bool.false_eq_true]
    exact (body_lift_ok h).1

/-- A returning pure run of `Input::spelling` gives the source equation. -/
theorem parse.views.Input.spelling_src {self : parse.Input} {text : Str} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Option U32}
    (hfmN : ∀ m, env.Environment.impl.name_map self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hfmL : ∀ fm, self.views.local.flat = some fm →
      FlatBaseOK Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hfmD : ∀ m, env.Environment.impl.decls self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hfmC : FlatBaseOK GetKind.VecU64.kind.record self.views.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.spelling self text).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.spelling self text).entry q = ok (r, rest)) :
    parse.views.Input.spelling self text = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.spelling.eq_body] at h
  unfold parse.views.Input.spelling
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  rw [hm, bind_ok]
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 (hfmN m hm) hq hg
  rw [hg', bind_ok]
  obtain ⟨u, hu⟩ := body_prefix _ _ hg
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
  cases o with
  | none =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    obtain ⟨i, mid2, hvc, h⟩ := body_bind_ok h
    have hvc' : parse.views.Input.visible_constant self val = ok i :=
      parse.views.Input.visible_constant_src hfmL hq1 hvc
    rw [hvc', bind_ok]
    obtain ⟨u2, hu2⟩ := body_prefix _ _ hvc
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
    by_cases hiv : i = val
    · replace h := (body_dite_pos hiv).symm.trans h
      simp only [hiv, ↓reduceIte]
      obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
      rw [hm1, bind_ok]
      obtain ⟨b, mid3, hg2, h⟩ := body_bind_ok h
      have hg2' := Leap.Host.Accessors.mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
        (hfmD m1 hm1) hq2 hg2
      rw [hg2', bind_ok]
      obtain ⟨u3, hu3⟩ := body_prefix _ _ hg2
      have hq3 : AllReplies (LegalReply pureClosures own) mid3 := allReplies_suffix (hu3 ▸ hq2)
      by_cases hb : b = true
      · replace h := (body_dite_pos hb).symm.trans h
        simp only [hb, ↓reduceIte]
        obtain ⟨v, mid4, hvis, h⟩ := body_bind_ok h
        have hvis' : parse.views.ModuleViews.visible self.views val = ok v :=
          parse.views.ModuleViews.visible_src hfmC hq3 hvis
        rw [hvis', bind_ok]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hb).symm.trans h
        simp only [hb, ↓reduceIte, Bool.false_eq_true]
        exact (body_lift_ok h).1
    · replace h := (body_dite_neg hiv).symm.trans h
      simp only [hiv, ↓reduceIte, Bool.false_eq_true]
      exact (body_lift_ok h).1

end Leap.Host.Transfer

end
