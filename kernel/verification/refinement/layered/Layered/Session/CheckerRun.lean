import Layered.Session.MapKeep
import Layered.Check.CheckEq
import Layered.Check.Checker
import Layered.Check.TermStep

/-!
# What a checker run keeps of its terms

A checker grows its terms by scope writes, locals and level interning, and an engine call leaves them alone (`EnginePost.sameT`). `TermsRun t t'` collects what such growth keeps: terms whose store, level arena and instantiation cache are well formed, which keep every older node, metadata and level cell, and whose level map stays unpacked.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Check Layered.Nbe Layered.Nbe.Physical

namespace Layered.Session

/-- What a checker run leaves of the terms it started from. -/
structure TermsRun (t t' : term.Terms) : Prop where
  store : StoreOK t'.u.levels t'.scope
  levels : LevelArenaWF t'.u.levels
  inst : InstOK t'
  xN : ArenaExtends t.scope.nodes t'.scope.nodes
  xL : ArenaExtends t.u.levels t'.u.levels
  map : MapKeep t t'
  xM : ArenaExtends t.scope.«meta» t'.scope.«meta»

theorem TermsRun.trans {a b c : term.Terms} (h₁ : TermsRun a b) (h₂ : TermsRun b c) : TermsRun a c :=
  ⟨h₂.store, h₂.levels, h₂.inst, h₁.xN.trans h₂.xN, h₁.xL.trans h₂.xL, h₁.map.trans h₂.map, h₁.xM.trans h₂.xM⟩

theorem TermsRun.of_levelSteps (hArc : ArcGetMutLaw) {t t' : term.Terms} (h : LevelSteps t t')
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hinst : InstOK t) : TermsRun t t' := by
  obtain ⟨hs, hok', hw', hi', hxL⟩ := h.ok hok hw hinst
  exact ⟨hok', hw', hi', by rw [hs]; exact ArenaExtends.refl _, hxL, LevelSteps.mapKeep hArc h,
    by rw [hs]; exact ArenaExtends.refl _⟩

end Layered.Session
