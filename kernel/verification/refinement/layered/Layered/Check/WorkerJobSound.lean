import Layered.Check.BuiltinsValidateFrame
import Layered.Check.WorkerCalls
import Layered.Check.CheckSoundness
import Layered.Check.TermStep
import Layered.Check.VerdictProvenance
import Layered.Check.DeclDerivesCert
import Layered.Check.ParseSoundness

/-! Metalean typing and environment extension for the derivations returned by a worker. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement (arenaLen)
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Layered.Nbe Layered.Nbe.Sound

namespace Layered.Check

/-- The queued declaration's type and value are in the batch's term arena. Its derivations
in a private worker extension therefore restrict to the original batch reader. -/
theorem DeclDerivesCert.restrict {parent child : term.Terms} {reader ctx known rows} {decl : env.Decl} {value : Option U32} {thm : Bool}
    (store : StoreOK parent.u.levels parent.scope) (levels : LevelArenaWF parent.u.levels)
    (envOK : EnvOK parent reader ctx rows)
    (nodes : TermArenasExtend parent.scope child.scope)
    (univs : ArenaExtends parent.u.levels child.u.levels)
    (typeBound : decl.ty.val < termLen parent.scope)
    (valueBound : ∀ v, value = some v → v.val < termLen parent.scope)
    (cert : DeclDerivesCert (staticWorld child reader ctx known) decl value thm) :
    DeclDerivesCert (staticWorld parent reader ctx known) decl value thm := by
  obtain ⟨Δ, τ, u, empty, safe, params, inferred, sort, prop, checked⟩ := cert
  have locals : LocalsInBase (termLen parent.scope) Δ := fun lid l hl => by
    rw [empty lid] at hl
    cases hl
  obtain ⟨inferred', bounded⟩ := derives_restrict_arenas store levels envOK nodes univs inferred locals
    ⟨trivial, typeBound⟩
  exact ⟨Δ, τ, u, empty, safe, params, inferred', (derives_restrict_arenas store levels envOK nodes univs
    sort locals bounded).1, prop, fun v hv => (derives_restrict_arenas store levels envOK nodes univs
    (checked v hv) locals ⟨trivial, valueBound v hv, typeBound⟩).1⟩

theorem DeclDerivesCert.metalean_sound {W : World} {g : GenContextC} {d : env.Decl}
    {value : Option U32} {thm : Bool} (cert : DeclDerivesCert W d value thm)
    (known : GenKnownMatch W g) : DeclMetaleanSound W g d value thm := by
  obtain ⟨Δ, τ, u, empty, safe, params, inferred, sort, prop, checked⟩ := cert
  intro L agree ps safeL
  obtain ⟨lv, ty, den, tele, typing, prop', unique, values⟩ :=
    closedDerivations_metalean_sound known empty safe inferred sort prop checked L agree (ps.trans params.symm) safeL
  refine ⟨lv, ty, den, tele, typing, prop', .snoc L.hE (.«axiom» ⟨lv, typing⟩), unique, ?_⟩
  intro v hv
  obtain ⟨body, denV, teleV, typingV, uniqV⟩ := values v hv
  exact ⟨body, denV, teleV, typingV, .snoc L.hE (.«def» ⟨lv, typing⟩ typingV),
    .snoc L.hE (.«opaque» typingV ⟨lv, typing⟩), uniqV⟩

end Layered.Check
