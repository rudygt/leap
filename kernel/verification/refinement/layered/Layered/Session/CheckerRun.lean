import Layered.Session.Core
import Layered.Session.MapKeep
import Layered.Check.CheckEq
import Layered.Check.Checker
import Layered.Check.TermStep

/-!
# What a checker run keeps of its terms

A checker grows its terms by scope writes, locals and level interning, and an engine call leaves them alone (`EnginePost.sameT`). `TermsRun t t'` collects what such growth keeps: terms whose store, level arena and instantiation cache are well formed, which keep every older term and level cell, and whose term, level and level-map arenas keep their backing.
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
  xN : TermArenasExtend t.scope t'.scope
  xL : ArenaExtends t.u.levels t'.u.levels
  map : MapKeep t t'
  backing : TermsBackingKept t t'

theorem TermsRun.trans {a b c : term.Terms} (h₁ : TermsRun a b) (h₂ : TermsRun b c) : TermsRun a c where
  store := h₂.store
  levels := h₂.levels
  inst := h₂.inst
  xN := h₁.xN.trans h₂.xN
  xL := h₁.xL.trans h₂.xL
  map := h₁.map.trans h₂.map
  backing := h₁.backing.trans h₂.backing

theorem TermsRun.of_levelSteps (hArc : ArcGetMutLaw) {t t' : term.Terms} (h : LevelSteps t t')
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hinst : InstOK t) : TermsRun t t' := by
  obtain ⟨hs, hok', hw', hi', hxL⟩ := h.ok hok hw hinst
  have hg : TermArenaGrowth t t' := LevelSteps.arena_growth h
  refine ⟨hok', hw', hi', ?_, hxL, LevelSteps.mapKeep hArc h, ?_⟩
  · rw [hs]; exact TermArenasExtend.refl _
  · exact ⟨by rw [hg.scope.packed.base], by rw [hg.scope.extra.base], by rw [hg.scope.level_args.base],
      by rw [hg.scope.wide_masks.base], by rw [hg.scope.nats.base], by rw [hg.scope.strs.base],
      by rw [hg.scope.free_bounds.base], by rw [hg.levels.base], LevelSteps.mapKeep hArc h⟩

end Layered.Session
