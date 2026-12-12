import Layered.Check.EnvInvariant
import LeapRefinement.Image.WriterSource

/-!
# The writer's input invariants from the environment's

An environment whose declaration map has rows (`EnvRows`) and no flat part is a writer input of the
fresh branch (`writerInputOK_of_rows`): every looked-up declaration sits at its own key. A base
without a flat part has no image cache, so any family covers it (`provAt_of_none`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Check

theorem writerInputOK_of_rows {input : parse.Input} {rows : U32 → Option env.Decl}
    (hr : EnvRows input.env rows) (hf : input.env.decls.flat = none) : Leap.Image.WriterInputOK input :=
  ⟨fun k d hk => hr.names k d (Result.ok_injective ((hr.map k).symm.trans hk)),
    fun fa hfa => by rw [hf] at hfa; cases hfa⟩
/-- A base without a flat part reads through no cache: it is in every family. -/
theorem provAt_of_none {T : Type} (inst : storage.PageRecord T) (image : alloc.sync.Arc flat.Image) (len : Usize)
    {b : storage.Base T} (h : b.flat = none) : Leap.Image.ProvAt inst image len b :=
  fun _ _ hf _ => by rw [h] at hf; cases hf
end Layered.Check
