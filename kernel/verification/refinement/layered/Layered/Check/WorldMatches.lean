import Layered.Check.StringSchema
import Layered.Check.WorldMeta

/-!
# The Engine World Matches Its Engine

An engine whose term store is well formed, whose packed and extra overlays agree with the store,
whose declaration metadata classifies as its environment does, and whose environment and known
constants satisfy `EnvOK` and `KnownOK` matches `engineWorld en`.
The `hNat` premise supplies safe rows for the zero and successor named by an authorized operation.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem engineWorld_matches_with_authorization {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hok : StoreOK en.t.u.levels en.t.scope) (hlw : LevelArenaWF en.t.u.levels)
    (hnb : NodeOverlayOK en) (hdm : DeclMetaClassAgrees en.decl_meta en.env)
    (hE : EnvOK en.t en.env en.context rows) (hK : KnownOK en.env en.context en.known)
    (authorization : U32 → Prop)
    (hNat : ∀ (n : U32), authorization n →
      (∀ z, (engineWorld en).known.nat_zero = some z →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_zero z) ∧
      (∀ s, (engineWorld en).known.nat_succ = some s →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_succ s)) :
    WorldMatches { engineWorld en with authorized := authorization } en where
  srcLevels := engineWorld_srcLevels hlw.mem
  packed := engineWorld_packed hok.terms hnb
  universeArgs := engineWorld_universeArgs hok.terms hnb
  nodeBound h := (termCell_some_lt hok.terms.store.packed h).trans_le hok.terms.store.packedBound
  decl := engineWorld_decl
  cls := engineWorld_cls hE.table
  declMetaClass := hdm
  known := rfl
  packedHasFreeFalse := world_packedHasFreeFalse (fun _ _ h => h) hok.terms hnb.1
  packedHasFreeTrue := world_packedHasFreeTrue (fun _ _ h => h) hok.terms hnb.1
  packedShortBoundZero := world_packedShortBoundZero (fun _ _ h => h) hok.terms hnb.1
  packedPolymorphic := world_packedPolymorphic (fun _ _ h => h) hok.terms hnb.1
    (fun _ _ => engineWorld_level.mpr) (fun _ _ h => h)
  viewMask := world_viewMask (fun _ _ h => h) hok.terms hnb.1
  packedMask := world_packedMask (fun _ _ h => h) hok.terms hnb.1
  packedShortBoundLe := world_packedShortBoundLe (fun _ _ h => h) hok.terms hnb.1
  levelZero := engineWorld_levelZero hlw
  levelDefined := engineWorld_levelDefined hok hlw
  argsDefined := engineWorld_argsDefined hok hlw
  indResLevel := engineWorld_indResLevel hE hlw
  declNoFree := by
    have closed {e : U32} (hc : TermClosed en.t e) :
        ¬ HasFree { engineWorld en with authorized := authorization } e := by
      obtain ⟨raw, read, bound⟩ := hc
      intro free
      have := hasFree_raw (nodes := termCell en.t.scope) (fun _ _ h => h) free read
      omega
    intro n d hd
    obtain ⟨row, hr, rfl⟩ := engineWorld_decl_some hE.table hd
    exact ⟨closed (hE.tyClosed n row hr),
      fun v hints hk => closed (hE.valueClosed n row v hints hr hk),
      fun np ni nm nmin rules k ind r hk hm => closed (hE.rhsClosed n row np ni nm nmin rules k ind r hr hk hm)⟩
  knownReserved := engineWorld_knownReserved hE hK
  knownDecl := engineWorld_knownDecl hE.table hK
  natOpMatch := engineWorld_natOp
  authorizedNatReserved := hNat
  stringSchemaSupported hs W₀ ext :=
    stringSchemaSupported_of_check (fun _ _ hx => ext.node _ _ hx)
      (fun _ _ hu => ext.level _ _ (engineWorld_level.mpr hu)) hE.table hok.terms.store hlw
      (fun n d hr => ext.decl _ _ (by change (engineWorld en).decl n = _; rw [engineWorld_decl_rows hE.table, hr]; rfl))
      ext.known hs
  nonrecStructure := engineWorld_nonrecStructure hE.table
  ctorFieldsFitU32 := engineWorld_ctorFieldsFitU32 hE
  srcLevelCell := fun _ _ h => h
  srcLevelArenaWF := hlw
  nodeAvoids e n hn := by
    obtain ⟨raw, hraw⟩ := hok.terms.decodes e (termCell_some_lt hok.terms.store.packed hn)
    exact ⟨raw.looseBound, avoids_of_raw (fun _ _ h => h) hraw _
      (fun ho => Nat.lt_irrefl _ (RawTerm.occurs_lt raw _ ho))⟩

theorem engineWorld_matches {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hok : StoreOK en.t.u.levels en.t.scope) (hlw : LevelArenaWF en.t.u.levels)
    (hnb : NodeOverlayOK en) (hdm : DeclMetaClassAgrees en.decl_meta en.env)
    (hE : EnvOK en.t en.env en.context rows) (hK : KnownOK en.env en.context en.known)
    (hNat : ∀ (n : U32), (engineWorld en).authorized n →
      (∀ z, (engineWorld en).known.nat_zero = some z →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_zero z) ∧
      (∀ s, (engineWorld en).known.nat_succ = some s →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_succ s)) :
    WorldMatches (engineWorld en) en :=
  engineWorld_matches_with_authorization hok hlw hnb hdm hE hK _ hNat

#print axioms engineWorld_matches

/-- Engine construction reads its packed and extra overlays from the frozen store it is given and its
declaration metadata from the environment's checking cache, and keeps native entries exactly on a
matching verdict key. -/
theorem engine_new_overlay_fields {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {frozen : Option term.Frozen} {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {en : nbe.Engine}
    (h : nbe.Engine.new t frozen ev ctx s params unsafe_ partial_ = Result.ok en) :
    en.t = t ∧ en.env = ev ∧ en.context = ctx ∧ nbe.Known.new ev ctx = Result.ok en.known ∧
      en.packed.val = frozen.elim ([] : List _) (fun f => (alloc.sync.Arc.deref f.packed).values.val) ∧
      en.extra.val = frozen.elim ([] : List _) (fun f => (alloc.sync.Arc.deref f.extra).values.val) ∧
      en.locals.val = [] ∧ en.d = 0#u32 ∧
      en.s.verdict_known = en.known ∧
      (s.verdict_known = en.known → en.s.native = s.native) ∧
      (s.verdict_known ≠ en.known → en.s.native.contents.entries = []) ∧
      en.decl_meta.val = ((ev.checking_cache.bind fun c => (alloc.sync.Arc.deref c).decl_meta).elim ([] : List _)
        fun v => v.val) := by
  unfold nbe.Engine.new at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨⟨frozen1, env2, context1, s2, scope1⟩, hfr, hk⟩ := bind_eq_ok h
  have hfs : frozen1 = frozen ∧ env2 = ev ∧ context1 = ctx ∧ s2.verdict_known = s.verdict_known ∧
      s2.native = s.native := by
    cases s1 with
    | inl _ =>
      iterate 8 obtain ⟨_, _, hfr⟩ := bind_eq_ok hfr
      cases Result.ok_injective hfr
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | inr t1 =>
      cases Result.ok_injective hfr
      split at hs1
      · obtain ⟨s2', hs2', hs1⟩ := bind_eq_ok hs1
        cases s2' with
        | inl _ => cases Result.ok_injective hs1
        | inr y =>
          cases Result.ok_injective hs1
          split at hs2'
          · obtain ⟨s3', hs3', hs2'⟩ := bind_eq_ok hs2'
            cases s3' with
            | inl _ => cases Result.ok_injective hs2'
            | inr z =>
              cases Result.ok_injective hs2'
              split at hs3'
              · obtain ⟨b2, _, hs3'⟩ := bind_eq_ok hs3'
                split at hs3'
                · cases Result.ok_injective hs3'
                  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                · cases Result.ok_injective hs3'
              · cases Result.ok_injective hs3'
          · cases Result.ok_injective hs2'
      · cases Result.ok_injective hs1
  obtain ⟨hf1, he2, hc2, hvk, hnat⟩ := hfs
  obtain ⟨known, hknown, hk⟩ := bind_eq_ok hk
  obtain ⟨s3, hs3, hk⟩ := bind_eq_ok hk
  obtain ⟨s4, hs4, hk⟩ := bind_eq_ok hk
  obtain ⟨s5, hs5, hk⟩ := bind_eq_ok hk
  obtain ⟨s6, hs6, hk⟩ := bind_eq_ok hk
  obtain ⟨s7, hs7, hk⟩ := bind_eq_ok hk
  obtain ⟨o, ho, hk⟩ := bind_eq_ok hk
  obtain ⟨o1, ho1, hk⟩ := bind_eq_ok hk
  obtain ⟨s8, hs8, hk⟩ := bind_eq_ok hk
  obtain ⟨s9, hs9, hk⟩ := bind_eq_ok hk
  iterate 4 obtain ⟨_, _, hk⟩ := bind_eq_ok hk
  cases Result.ok_injective hk
  subst hf1 he2 hc2
  simp only [lift] at hs4 hs6 hs8 hs9
  cases Result.ok_injective hs4
  cases Result.ok_injective hs6
  cases Result.ok_injective hs8
  cases Result.ok_injective hs9
  have hverd : s3.verdict_known = known ∧ (s.verdict_known = known → s3.native = s.native) ∧
      (s.verdict_known ≠ known → s3.native.contents.entries = []) := by
    rw [keep_verdicts_for_spec] at hs3
    split at hs3
    · rename_i heq
      cases Result.ok_injective hs3
      exact ⟨heq, fun _ => hnat, fun hne => absurd (hvk.symm.trans heq) hne⟩
    · rename_i hne
      obtain ⟨vs, hvs, hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs3
      refine ⟨rfl, fun heq => absurd (hvk.trans heq) hne, fun _ => ?_⟩
      simp only [std.collections.hash.map.HashMap.clear] at hvs
      cases Result.ok_injective hvs
      rfl
  refine ⟨rfl, rfl, rfl, hknown, ?_, ?_, rfl, rfl, hverd.1, hverd.2.1, hverd.2.2, ?_⟩
  · cases frozen1 with
    | none =>
      simp only [core.option.Option.map_or] at hs5
      cases Result.ok_injective hs5
      rfl
    | some fz =>
      simp only [core.option.Option.map_or,
        nbe.Engine.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SlicePackedNode.call_once,
        term.Frozen.impl.packed, storage.Base.contiguous, bind_ok] at hs5
      cases Result.ok_injective hs5
      first | rfl | simp [alloc.vec.Vec.deref]
  · cases frozen1 with
    | none =>
      simp only [core.option.Option.map_or] at hs7
      cases Result.ok_injective hs7
      rfl
    | some fz =>
      simp only [core.option.Option.map_or,
        nbe.Engine.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SliceArrayU322.call_once,
        term.Frozen.impl.extra, storage.Base.contiguous, bind_ok] at hs7
      cases Result.ok_injective hs7
      first | rfl | simp [alloc.vec.Vec.deref]
  · unfold env.Environment.impl.checking_cache at ho
    cases hcc : env2.checking_cache with
    | none =>
      simp only [hcc, core.option.Option.as_deref] at ho
      cases Result.ok_injective ho
      simp only [core.option.Option.and_then] at ho1
      cases Result.ok_injective ho1
      rfl
    | some c =>
      simp only [hcc, core.option.Option.as_deref, bind_ok] at ho
      cases Result.ok_injective ho
      simp only [core.option.Option.and_then,
        nbe.Engine.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared1CheckingCacheOptionShared2SliceDeclMeta.call_once,
        core.option.Option.as_deref, alloc.sync.Arc.deref, bind_ok] at ho1
      cases hdm : c.decl_meta with
      | none =>
        simp only [hdm] at ho1
        cases Result.ok_injective ho1
        simp [hdm, alloc.sync.Arc.deref, core.option.Option.unwrap_or]
        rfl
      | some v =>
        simp only [hdm] at ho1
        cases Result.ok_injective ho1
        simp [hdm, alloc.sync.Arc.deref, core.option.Option.unwrap_or, alloc.vec.Vec.deref]

private theorem quot_lift_fits : "lift".toByteArray.size ≤ U32.max := by
  rw [String.size_toByteArray, show "lift" = (((("".push 'l').push 'i').push 'f').push 't') from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty, U32.max, U32.numBits, UScalarTy.numBits]
  have := Char.utf8Size_le_four 'l'
  have := Char.utf8Size_le_four 'i'
  have := Char.utf8Size_le_four 'f'
  have := Char.utf8Size_le_four 't'
  omega

private theorem quot_ind_fits : "ind".toByteArray.size ≤ U32.max := by
  rw [String.size_toByteArray, show "ind" = ((("".push 'i').push 'n').push 'd') from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty, U32.max, U32.numBits, UScalarTy.numBits]
  have := Char.utf8Size_le_four 'i'
  have := Char.utf8Size_le_four 'n'
  have := Char.utf8Size_le_four 'd'
  omega

private theorem quot_ctor_fits : "ctor".toByteArray.size ≤ U32.max := by
  rw [String.size_toByteArray, show "ctor" = (((("".push 'c').push 't').push 'o').push 'r') from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty, U32.max, U32.numBits, UScalarTy.numBits]
  have := Char.utf8Size_le_four 'c'
  have := Char.utf8Size_le_four 't'
  have := Char.utf8Size_le_four 'o'
  have := Char.utf8Size_le_four 'r'
  omega

private theorem view_class_with_rows {ev : env.Environment} {rows : U32 → Option env.Decl} {vw : nbe.View}
    (table : EnvRows ev rows)
    (quotients : ∀ n d q, rows n = some d → d.kind = .Quot q → ∃ x, StdModel.strOfString q = .ok x)
    (envEq : vw.env = ev)
    (metadata : vw.decl_meta.val = [] ∨ ∃ c v, ev.checking_cache = some c ∧
      c.decl_meta = some v ∧ vw.decl_meta.val = v.val)
    (n : U32) :
    nbe.View.class vw n = .ok (classOf ((rows n).map declInfo)) := by
  have lookup := table.map n
  unfold lookupDeclInMap at lookup
  unfold nbe.View.class
  simp only [core.slice.Slice.is_empty, Slice.length, List.length_eq_zero_iff, bind_ok, decide_eq_true_eq]
  by_cases empty : vw.decl_meta.val = []
  · simp only [empty, ↓reduceIte, env.Environment.impl.decls, envEq, bind_ok, alloc.sync.Arc.deref, lookup]
    cases row : rows n with
    | none => simp [core.option.Option.map, classOf]
    | some d =>
      simp only [core.option.Option.map,
        nbe.View.class.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ArcDeclShared3Kind.call_once,
        alloc.sync.Arc.deref, lift, bind_ok, bind_tc_ok]
      cases tag : d.kind with
      | Quot q =>
        obtain ⟨text, rendered⟩ := quotients n d q row tag
        have strEq : ∀ a b : Str, Str.Insts.CoreCmpPartialEqStr.eq a b = .ok (decide (a = b)) := by
          intro a b
          unfold Str.Insts.CoreCmpPartialEqStr.eq
          rfl
        simp only [alloc.string.String.as_str, rendered, bind_ok, strEq, decide_eq_true_eq,
          Option.map_some, classOf, declInfo, tag,
          strOfString_eq_toStr (b := "lift") rendered quot_lift_fits,
          strOfString_eq_toStr (b := "ind") rendered quot_ind_fits,
          strOfString_eq_toStr (b := "ctor") rendered quot_ctor_fits]
        by_cases onLift : q = "lift" <;> by_cases onInd : q = "ind" <;>
          by_cases onCtor : q = "ctor" <;> simp [onLift, onInd, onCtor]
      | _ => simp [classOf, declInfo, tag]
  · have ⟨cache, ms, cached, data, exactSlice⟩ := metadata.resolve_left empty
    have notEmpty : ms.val ≠ [] := by simpa only [exactSlice] using empty
    simp only [notEmpty, ↓reduceIte, lift, bind_ok,
      core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, exactSlice, U32.cast_Usize_val_eq]
    cases read : ms.val[n.val]? with
    | none =>
      rw [table.metaAbsent cache ms cached data n read]
      simp [core.option.Option.map_or, classOf]
      rfl
    | some m =>
      have classEq := table.metaClass cache ms cached data n m read
      simp only [core.option.Option.map_or,
        nbe.View.class.closure.Insts.CoreOpsFunctionFnOnceTupleShared2DeclMetaU8.call_once, bind_ok]
      rw [← classEq]
      unfold codeClass
      generalize m.class = tag
      split <;> split <;> simp_all

/-- The declaration metadata read by `Engine::new` classifies each name as the environment's declaration map does. -/
theorem engine_new_declMetaClass {t : term.Terms} {frozen : Option term.Frozen} {ev : env.Environment}
    {ctx : synthetic.Context} {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {en : nbe.Engine} {rows : U32 → Option env.Decl} (hrows : EnvRows ev rows)
    (hquot : ∀ n d q, rows n = some d → d.kind = .Quot q → ∃ x, StdModel.strOfString q = Result.ok x)
    (hnew : nbe.Engine.new t frozen ev ctx s params unsafe_ partial_ = Result.ok en) :
    DeclMetaClassAgrees en.decl_meta en.env := by
  have fields := engine_new_overlay_fields hnew
  have envEq := fields.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, metadata⟩ := fields
  intro vw1 vw2 n env1 read env2 empty
  have agreement : vw1.decl_meta.val = [] ∨ ∃ c v, ev.checking_cache = some c ∧
      c.decl_meta = some v ∧ vw1.decl_meta.val = v.val := by
    rw [read, metadata]
    cases cache : ev.checking_cache with
    | none => exact .inl rfl
    | some c =>
      cases data : c.decl_meta with
      | none => exact .inl (by simp [data, alloc.sync.Arc.deref])
      | some v => exact .inr ⟨c, v, rfl, data, by simp [data, alloc.sync.Arc.deref]⟩
  rw [view_class_with_rows hrows hquot (env1.trans envEq) agreement,
    view_class_with_rows hrows hquot (env2.trans envEq) (.inl empty)]

end Layered.Check
