import Layered.Check.EnvOK

/-!
# Interning Names Keeps the Declarations

`Environment::name` (`env.rs:421-439`) writes only the name tables, and drops the checking tables
when it adds a name. The declaration map is untouched, so `EnvRows` carries over.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Check

/-- `ev'` has `ev`'s declarations, and its checking tables or none. -/
def DeclsKept (ev ev' : env.Environment) : Prop :=
  ev'.decls = ev.decls ∧ (ev'.checking_cache = ev.checking_cache ∨ ev'.checking_cache = none)

theorem DeclsKept.refl (ev : env.Environment) : DeclsKept ev ev := ⟨rfl, .inl rfl⟩

theorem DeclsKept.trans {a b c : env.Environment} (h1 : DeclsKept a b) (h2 : DeclsKept b c) :
    DeclsKept a c := by
  refine ⟨h2.1.trans h1.1, ?_⟩
  rcases h2.2 with h | h
  · rw [h]; exact h1.2
  · exact .inr h

theorem EnvRows.kept {ev ev' : env.Environment} {rows : U32 → Option env.Decl} (h : EnvRows ev rows)
    (hk : DeclsKept ev ev') : EnvRows ev' rows where
  map n := by rw [hk.1]; exact h.map n
  names := h.names
  dense c ds hc hd := by
    rcases hk.2 with e | e
    · rw [e] at hc; exact h.dense c ds hc hd
    · rw [e] at hc; cases hc
  metaAbsent c ms hc hm := by
    rcases hk.2 with e | e
    · rw [e] at hc; exact h.metaAbsent c ms hc hm
    · rw [e] at hc; cases hc
  metaClass c ms hc hm := by
    rcases hk.2 with e | e
    · rw [e] at hc; exact h.metaClass c ms hc hm
    · rw [e] at hc; cases hc
  metaNonrec c ms hc hm := by
    rcases hk.2 with e | e
    · rw [e] at hc; exact h.metaNonrec c ms hc hm
    · rw [e] at hc; cases hc
  metaPresent c ms hc hm := by
    rcases hk.2 with e | e
    · rw [e] at hc; exact h.metaPresent c ms hc hm
    · rw [e] at hc; cases hc

private theorem name_map_mut_kept {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = Result.ok (m, back)) (m' : storage.Map (alloc.sync.Arc Str) U32) :
    (back m').decls = ev.decls ∧ (back m').checking_cache = none := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

private theorem record_name_decls_kept {ev ev' : env.Environment} {n n' : U32}
    {key : env.NameKey} {display : alloc.sync.Arc Str} {track : Bool}
    (call : env.Environment.record_new_name ev n key display track = .ok (n', ev')) :
    DeclsKept ev ev' := by
  unfold env.Environment.record_new_name at call
  simp only [lift, bind_ok] at call
  unwind call
  all_goals (cases Result.ok_injective call; first
    | exact ⟨rfl, .inr rfl⟩
    | (obtain ⟨decls, cache⟩ := name_map_mut_kept (by assumption) (by assumption)
       exact ⟨decls, .inr cache⟩))

theorem intern_name_kept {ev ev' : env.Environment} {key : env.NameKey} {n : U32} {buf buf' : String}
    {track : Bool} (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    DeclsKept ev ev' := by
  unfold env.Environment.intern_name_in at h
  simp only [lift, bind_ok] at h
  unfold env.Environment.record_new_name at h
  simp only [lift, bind_ok] at h
  unwind h
  all_goals (cases Result.ok_injective h; first
    | exact ⟨rfl, .inr rfl⟩
    | exact ⟨rfl, .inl rfl⟩
    | (obtain ⟨hd, hc⟩ := name_map_mut_kept (by assumption) (by assumption); exact ⟨hd, .inr hc⟩))

private theorem str_name_in_loop_decls_kept (part : Str)
    (as_mut_back : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ a a1 a2 a3 m o ml ml1 i i1 o1 pre buf (track : Bool) cni h mask i2 tail res,
      track = true →
      env.Environment.str_name_in_loop part as_mut_back a a1 a2 a3 m o ml ml1 i i1 o1 pre buf
        track cni h mask i2 tail = Result.ok res →
      res.2.1.decls = a ∧ (res.2.1.checking_cache = o ∨ res.2.1.checking_cache = none) := by
  partial_induct env.Environment.str_name_in_loop
  intro loop ih a a1 a2 a3 m o ml ml1 i i1 o1 pre buf track cni h mask i2 tail res htrack call
  subst track
  unwind call
  all_goals first
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl call
    | (cases Result.ok_injective call
       exact ⟨rfl, .inl rfl⟩)
    | (cases Result.ok_injective call
       exact record_name_decls_kept (by assumption))

private theorem str_name_kept {before after : env.Environment} {pre key : U32} {text : Str}
    (call : env.Environment.str_name before pre text = Result.ok (key, after)) :
    DeclsKept before after := by
  unfold env.Environment.str_name at call
  obtain ⟨buf, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _, _⟩, hin, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold env.Environment.str_name_in at hin
  obtain ⟨⟨o, back⟩, hasMut, hin⟩ := bind_eq_ok hin
  cases o with
  | none =>
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    simpa only [DeclsKept] using intern_name_kept hin
  | some compact =>
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    simp only [lift, bind_ok] at hin
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    exact str_name_in_loop_decls_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hin

theorem name_loop_kept (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = Result.ok res → DeclsKept ev res.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact DeclsKept.refl _)
    | exact ih _ _ _ _ _ h
    | exact (str_name_kept (by assumption)).trans (ih _ _ _ _ _ h)

theorem name_kept {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = Result.ok (n, ev')) : DeclsKept ev ev' := by
  unfold env.Environment.name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some n0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact DeclsKept.refl _
  | none =>
    obtain ⟨bytes, _, h⟩ := bind_eq_ok h
    exact name_loop_kept s bytes ev 0#u32 0#usize 0#usize (n, ev') h

end Layered.Check
