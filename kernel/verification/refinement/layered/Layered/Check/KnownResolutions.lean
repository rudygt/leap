import Layered.Check.SpellingSearch
import Layered.Check.Unwind

/-! # Resolution of the builtin names in a live or captured checking context -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem synthetic_resolve_eq_context_new_call_framing {ev : env.Environment}
    {gen : U64} {names : Array (Option U32) spellingSlotCount} {k0 : nbe.Known} {text : Str} :
    synthetic.resolve ev { generation := gen, names := names, known := k0, live := false } text =
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call names text := by
  unfold synthetic.resolve
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1

private theorem resolved_calls {T : Type} (f : core.ops.function.Fn T Str (Option U32))
    {x : T} {k : nbe.Known} (h : nbe.Known.resolved f x = ok k) :
    List.Forall₂ (fun text o => f.call x text = ok o) (knownTexts.map toStr) (knownOptions k) := by
  unfold nbe.Known.resolved at h
  iterate 14 obtain ⟨_, hcall, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp only [knownTexts, List.map_cons, List.map_nil, knownOptions, nbe.EAGER_REDUCE_NAME] at *
  iterate 14 refine List.Forall₂.cons (by assumption) ?_
  exact .nil

private theorem call_at {R : Str → Option U32 → Prop} {xs ys} (calls : List.Forall₂ R xs ys)
    {i : Nat} {text o} (ht : xs[i]? = some text) (ho : ys[i]? = some o) : R text o := by
  induction calls generalizing i with
  | nil => simp at ht
  | cons h _ ih =>
    cases i with
    | zero => simp_all
    | succ i => exact ih ht ho

/-- A captured key records all fourteen resolutions in the constructed context. -/
theorem knownResolutions_of_context_new {ev : env.Environment} {gen names ctx}
    (hc : synthetic.Context.new gen names = ok ctx) : KnownResolutions ev ctx ctx.known := by
  unfold synthetic.Context.new at hc
  obtain ⟨k, hk, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  intro i text o ht ho
  rw [synthetic_resolve_eq_context_new_call_framing]
  exact call_at (resolved_calls _ hk) ht ho

theorem knownResolutions_of_captured_key {ev : env.Environment} {gen names ctx k}
    (hc : synthetic.Context.new gen names = ok ctx) (hk : synthetic.Context.impl.known ctx = ok k) :
    KnownResolutions ev ctx k := by
  unfold synthetic.Context.impl.known at hk
  obtain ⟨_, _, hk⟩ := bind_eq_ok hk
  cases Result.ok_injective hk
  exact knownResolutions_of_context_new hc

/-- A query resolves its live key in the input returned by its flush and guard. -/
theorem knownResolutions_of_live_known {inp : parse.Input} {k : nbe.Known}
    (hk : parse.Input.live_known inp = ok k) : KnownResolutions inp.env synthetic.Context.LIVE k := by
  simp only [parse.Input.live_known, nbe.Known.new, synthetic.known, synthetic.Context.LIVE, ↓reduceIte] at hk
  intro i text o ht ho
  obtain ⟨idx, hi, _⟩ := synthetic_position_total_framing text
  unfold synthetic.resolve
  rw [hi, bind_ok]
  simp only [synthetic.Context.LIVE, ↓reduceIte]
  exact call_at (resolved_calls _ hk) ht ho

/-- The selected context and its bookkeeping are the only fields changed by a capture. -/
theorem input_context_shape {inp out : parse.Input} {ctx : synthetic.Context}
    (h : parse.views.Input.context inp = ok (ctx, out)) :
    out = { inp with
      context := out.context
      context_source := out.context_source
      context_reset := out.context_reset
      generations := out.generations } := by
  unfold parse.views.Input.context at h
  unwind h
  all_goals cases Result.ok_injective h; rfl

/-- A context capture keeps the package fields. It either reuses the cached key or constructs
a context at the incremented generation, whose fourteen resolutions follow from the constructor. -/
theorem input_context_progress {inp out : parse.Input} {ctx : synthetic.Context}
    (h : parse.views.Input.context inp = ok (ctx, out)) :
    out = { inp with
      context := out.context
      context_source := out.context_source
      context_reset := out.context_reset
      generations := out.generations } ∧
    ctx = out.context ∧ (KnownResolutions inp.env inp.context inp.context.known → KnownResolutions out.env ctx ctx.known) ∧
    inp.generations.val ≤ out.generations.val ∧
    (ctx = inp.context ∨ inp.generations.val < ctx.generation.val) := by
  unfold parse.views.Input.context at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr pair =>
    split at hs
    · cases Result.ok_injective hs
    · split at hs
      · cases Result.ok_injective hs
      · simp only [lift, alloc.sync.Arc.clone, bind_ok] at hs
        cases Sum.inr.inj (Result.ok_injective hs)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, rfl, id, Nat.le_refl _, Or.inl rfl⟩
  | inl _ =>
    simp only [lift, bind_ok, alloc.sync.Arc.new, alloc.sync.Arc.clone, alloc.sync.Arc.deref] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨names, _, h⟩ := bind_eq_ok h
    have fresh {gen : U64} {c : synthetic.Context}
        (hi : core.option.Option.expect (U64.checked_add inp.generations 1#u64)
          (toStr "spelling context generation overflow") = ok gen)
        (hc : synthetic.Context.new gen names = ok c) :
        KnownResolutions inp.env c c.known ∧ inp.generations.val ≤ gen.val ∧
          inp.generations.val < c.generation.val := by
      have hv : gen.val = inp.generations.val + 1 := Leap.Refinement.Models.uscalar_checked_add_expect_val hi
      have hcgen : c.generation = gen := by
        unfold synthetic.Context.new at hc
        obtain ⟨_, _, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        rfl
      rw [hcgen]
      exact ⟨knownResolutions_of_context_new hc, by omega, by omega⟩
    split at h
    · obtain ⟨_, hi, h⟩ := bind_eq_ok h
      obtain ⟨_, hc, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨res, le, lt⟩ := fresh hi hc
      exact ⟨rfl, rfl, fun _ => res, le, Or.inr lt⟩
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, rfl, id, Nat.le_refl _, Or.inl rfl⟩
      · obtain ⟨_, hi, h⟩ := bind_eq_ok h
        obtain ⟨_, hc, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨res, le, lt⟩ := fresh hi hc
        exact ⟨rfl, rfl, fun _ => res, le, Or.inr lt⟩

theorem input_context_fields {inp out : parse.Input} {ctx : synthetic.Context}
    (cached : KnownResolutions inp.env inp.context inp.context.known)
    (h : parse.views.Input.context inp = ok (ctx, out)) :
    out = { inp with
      context := out.context
      context_source := out.context_source
      context_reset := out.context_reset
      generations := out.generations } ∧
    ctx = out.context ∧ KnownResolutions out.env ctx ctx.known ∧
    inp.generations.val ≤ out.generations.val ∧
    (ctx = inp.context ∨ inp.generations.val < ctx.generation.val) := by
  obtain ⟨fields, context, key, progress⟩ := input_context_progress h
  exact ⟨fields, context, key cached, progress⟩

#print axioms input_context_fields
#print axioms knownResolutions_of_captured_key
#print axioms knownResolutions_of_live_known

end Layered.Check
