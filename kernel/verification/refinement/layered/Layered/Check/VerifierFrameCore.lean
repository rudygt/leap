import Layered.Check.VerifierStart
import Layered.Check.VerifierBuilders
import Layered.Check.VerifierRowReads

/-!
# The frame of the native verifier's builders

A step of the verifier (`Step`) privately extends its term store and extends its metadata arena, and under the `Arc::get_mut` law keeps the level map's base unpacked.
Handles a builder returns are live in the store it returns (`Live`), and stay live along steps.
Every builder keeps the verifier state; a schema check keeps it when it succeeds, and on a refusal
the frame comes from `HoldsRefusalFrame`. A loop's frame (`LoopPost`) is a check's frame for the
verdict it returns, and keeps the state for the verifier it continues with. Handles read from a
declaration's value are live when the store closes the environment's rows (`EnvAt`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The verifier state of a verifier's engine. -/
def VS (rows : U32 → Option env.Decl) (Δ : Ctx) (v : native.Verifier) : Prop :=
  ∃ G, VerifierState rows G Δ v.en

/-- A step of the verifier: the term store privately extends, the metadata arena extends, and under
the `Arc::get_mut` law the level map's base stays unpacked. -/
structure Step (v w : native.Verifier) : Prop where
  src : StoreOK v.en.t.u.levels v.en.t.scope
  levels : LevelArenaWF v.en.t.u.levels
  ext : TermsPrivExt v.en.t w.en.t
  map : ArcGetMutLaw → w.en.t.u.map.base.flat = v.en.t.u.map.base.flat

theorem VS.store {rows Δ} {v : native.Verifier} (h : VS rows Δ v) :
    StoreOK v.en.t.u.levels v.en.t.scope := by
  obtain ⟨_, s⟩ := h; exact s.store

theorem VS.base {rows Δ} {v : native.Verifier} (h : VS rows Δ v) : TermsPrivExt v.en.t v.en.t := by
  obtain ⟨_, s⟩ := h; exact TermsPrivExt.of_base s.store s.levels s.inst

theorem VS.levels {rows Δ} {v : native.Verifier} (h : VS rows Δ v) : LevelArenaWF v.en.t.u.levels := by
  obtain ⟨_, s⟩ := h; exact s.levels

theorem Step.refl {rows Δ} {v : native.Verifier} (h : VS rows Δ v) : Step v v :=
  ⟨h.store, h.levels, h.base, fun _ => rfl⟩

theorem Step.trans {u v w : native.Verifier} (a : Step u v) (b : Step v w) : Step u w :=
  ⟨a.src, a.levels, a.ext.trans b.ext, fun hArc => (b.map hArc).trans (a.map hArc)⟩

/-- The frame of a verifier loop's result: a verdict the loop returns, as a check's frame, or the
verifier the loop finishes with, which keeps the state. -/
def LoopPost (rows : U32 → Option env.Decl) (Δ : Ctx) (v : native.Verifier)
    (res : Sum (Option Unit × native.Verifier) native.Verifier) : Prop :=
  (∀ p, res = .inl p → Step v p.2 ∧ (p.1 = some () → VS rows Δ p.2)) ∧
    ∀ w, res = .inr w → Step v w ∧ VS rows Δ w

theorem LoopPost.pre {rows Δ} {u v : native.Verifier} {res} (g : Step u v) (h : LoopPost rows Δ v res) :
    LoopPost rows Δ u res :=
  ⟨fun p hp => ⟨g.trans (h.1 p hp).1, (h.1 p hp).2⟩, fun w hw => ⟨g.trans (h.2 w hw).1, (h.2 w hw).2⟩⟩

/-- A handle of the verifier's term store. -/
def Live (v : native.Verifier) (x : U32) : Prop := x.val < termLen v.en.t.scope

theorem Live.lift {v w : native.Verifier} {x : U32} (h : Live v x) (g : Step v w) : Live w x := by
  obtain ⟨raw, hr⟩ := g.src.terms.decodes x h
  exact rawTermDenotes_lt g.ext.1.terms.store (hr.mono g.ext.nodesExt.cells)

theorem Live.raw {v : native.Verifier} {x : U32} (base : TermsPrivExt v.en.t v.en.t) (h : Live v x) :
    ∃ raw, RawTermDenotes (termCell v.en.t.scope) x raw :=
  base.1.terms.decodes x h

/-- An environment whose rows the verifier's term store closes, as `EnvOK` for some context. -/
def EnvAt (rows : U32 → Option env.Decl) (ev : env.Environment) (v : native.Verifier) : Prop :=
  ∃ ctx, EnvOK v.en.t ev ctx rows

theorem EnvAt.lift {rows ev} {v w : native.Verifier} (h : EnvAt rows ev v) (g : Step v w) :
    EnvAt rows ev w := by
  obtain ⟨ctx, h⟩ := h
  exact ⟨ctx, h.grow g.ext.nodesExt g.levels.mem g.ext.2.1.mem g.ext.levelsExt⟩

theorem VS.envAt {rows Δ} {v : native.Verifier} (h : VS rows Δ v) : EnvAt rows v.en.env v := by
  obtain ⟨_, s⟩ := h; exact ⟨_, s.envOK⟩

/-- The step and state of a builder whose result keeps the verifier's other engine fields. -/
theorem built_frame {rows Δ} {v w : native.Verifier} (hv : VS rows Δ v)
    (hen : w.en = { v.en with t := w.en.t }) (growth : TermsPrivExt v.en.t w.en.t) (u : w.en.t.u = v.en.t.u) :
    Step v w ∧ VS rows Δ w := by
  obtain ⟨G, st⟩ := hv
  refine ⟨⟨st.store, st.levels, growth, fun _ => by rw [u]⟩, G, ?_⟩
  rw [hen]
  exact (st.terms growth).1

/-- A refusal of a schema check privately extends the term store and the metadata arena, and under the
`Arc::get_mut` law keeps the level map's base unpacked. It is
stated for the verifier's engines (`VerifierState`: an empty metadata overlay, the `natFree` world),
and covers both kinds of refusal: a false verdict, and a failure read back by `diagnostic::verdict`. -/
def HoldsRefusalFrame (rows : U32 → Option env.Decl) : Prop :=
  ∀ {G Δ} {v w : native.Verifier} {ctx : Slice (U32 × U32)} {ty lhs rhs : U32},
    VerifierState rows G Δ v.en →
    ty.val < termLen v.en.t.scope → lhs.val < termLen v.en.t.scope →
    rhs.val < termLen v.en.t.scope → (∀ p ∈ ctx.val, p.2.val < termLen v.en.t.scope) →
    native.Verifier.holds v ctx ty lhs rhs = Result.ok (none, w) →
    TermsPrivExt v.en.t w.en.t ∧ (ArcGetMutLaw → w.en.t.u.map.base.flat = v.en.t.u.map.base.flat)

end Layered.Check
