module

public import LeapRefinement.Transfer.Twin.VerifiedUniverse

/-! Transfer lemmas for the `verified_level_scope` sources: a twin run on a cursor of legal replies is the source
equation. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

@[expose] public section

namespace Leap.Host.Transfer

/-- `verified_level_scope.allowed` walks the level tree under `index`, reading each node from the arena; a `Max` or
`IMax` node descends into both operands, the second only when the first is allowed. -/
theorem verified_level_scope.allowed_src
    {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ} {indexv : U32} {params : Slice U32}
    (hw : ArenaWF source) {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_level_scope.allowed source indexv params).eval
      (Leap.Host.Twin.Body.Kernel.verified_level_scope.allowed source indexv params).entry q = ok (r, rest)) :
    Kernel.verified_level_scope.allowed source indexv params = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_level_scope.allowed.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (ArenaWF source → AllReplies (LegalReply pureClosures own) q →
        Kernel.verified_level_scope.allowed source indexv params = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : Kernel.verified_arena.Arena Kernel.level_ast.Univ × U32 × Slice U32)
        (q : Cursor pureSignature) (w : Bool) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (ArenaWF p.1 → AllReplies (LegalReply pureClosures own) q →
            Kernel.verified_level_scope.allowed p.1 p.2.1 p.2.2 = ok w)) _ ?_
      () (source, indexv, params) q r rest h
    intro _ ⟨src, i0, ps⟩ callCore hcall q' w' mid' hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x q0 w0 mid0 hs => (hcall j x q0 w0 mid0 hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hw' hq'
    dsimp only at hw' hrun ⊢
    rw [Kernel.verified_level_scope.allowed]
    obtain ⟨i, hi, hrun⟩ := bind_lift_ok hrun
    rw [hi, bind_ok]
    obtain ⟨o, mid1, hu, hrun⟩ := bind_body_ok hrun
    have hu' : verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord src i = ok o :=
      arena_try_get_transfer .Univ hw'.base hq' hu
    obtain ⟨pre, hpre1⟩ := body_prefix _ _ hu
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := by
      rw [hpre1] at hq'; exact allReplies_suffix hq'
    cases o with
    | none => simpa only [hi, hu', bind_ok] using (MBody.evalWith_lift_ok hrun).1
    | some node =>
      dsimp only at hrun ⊢
      cases node with
      | Zero =>
        dsimp only at hrun ⊢
        obtain ⟨s, hs, hrun⟩ := bind_lift_ok hrun
        cases Result.ok_injective hs
        simp only [hi, hu', bind_ok] at ⊢
        try dsimp only at ⊢
        exact (MBody.evalWith_lift_ok hrun).1
      | Param nm =>
        dsimp only at hrun ⊢
        obtain ⟨s, hs, hrun⟩ := bind_lift_ok hrun
        obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        simp only [hi, hu', bind_ok, hb] at ⊢
        try dsimp only at ⊢
        exact (MBody.evalWith_lift_ok hrun).1
      | Succ child =>
        dsimp only at hrun ⊢
        by_cases hc : child < i0
        · rw [dif_pos hc] at hrun
          obtain ⟨s, midX, hbr, hrun⟩ := MBody.evalWith_bind_ok hrun
          obtain ⟨b1, mid2, hc1, hbr⟩ := bind_call_ok hbr
          have hcA : (∃ used, mid1 = used ++ mid2) ∧
              (ArenaWF src → AllReplies (LegalReply pureClosures own) mid1 →
                Kernel.verified_level_scope.allowed src child ps = ok b1) :=
            hcall () (src, child, ps) _ _ _ hc1
          obtain ⟨hv, hmid⟩ := MBody.evalWith_lift_ok hbr
          cases Result.ok_injective hv
          subst hmid
          dsimp only at hrun ⊢
          simpa only [hi, hu', bind_ok, if_pos hc, (hcA.2 hw' hq1)]
            using (MBody.evalWith_lift_ok hrun).1
        · rw [dif_neg hc] at hrun
          obtain ⟨s, hs, hrun⟩ := bind_lift_ok hrun
          cases Result.ok_injective hs
          dsimp only at hrun ⊢
          simpa only [hi, hu', bind_ok, if_neg hc] using (MBody.evalWith_lift_ok hrun).1
      | Max p1 p2 =>
        dsimp only at hrun ⊢
        obtain ⟨s, hs, hrun⟩ := bind_lift_ok hrun
        cases Result.ok_injective hs
        dsimp only at hrun ⊢
        simp only [hi, hu', bind_ok] at ⊢
        try dsimp only at ⊢
        show (if p1 < i0 then (if p2 < i0 then
            Std.bind (Kernel.verified_level_scope.allowed src p1 ps)
              (fun b1 => if b1 = true then Kernel.verified_level_scope.allowed src p2 ps else ok false)
            else ok false) else ok false) = ok w'
        by_cases h1 : p1 < i0
        · rw [dif_pos h1] at hrun
          try dsimp only at hrun
          by_cases h2 : p2 < i0
          · rw [dif_pos h2] at hrun
            try dsimp only at hrun
            obtain ⟨b1, mid2, hc1, hrun⟩ := bind_call_ok hrun
            have hcA : (∃ used, mid1 = used ++ mid2) ∧
                (ArenaWF src → AllReplies (LegalReply pureClosures own) mid1 →
                  Kernel.verified_level_scope.allowed src p1 ps = ok b1) :=
              hcall () (src, p1, ps) _ _ _ hc1
            obtain ⟨⟨u2, hu2⟩, hcA'⟩ := hcA
            have hb1 : Kernel.verified_level_scope.allowed src p1 ps = ok b1 := hcA' hw' hq1
            have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
            by_cases hbt : b1 = true
            · rw [dif_pos hbt] at hrun
              try dsimp only at hrun
              have hc2 : callCore () (src, p2, ps) mid2 = ok (w', mid') := MBody.evalWith_call_ok hrun
              have hcB : (∃ used, mid2 = used ++ mid') ∧
                  (ArenaWF src → AllReplies (LegalReply pureClosures own) mid2 →
                    Kernel.verified_level_scope.allowed src p2 ps = ok w') :=
                hcall () (src, p2, ps) _ _ _ hc2
              rw [if_pos h1, if_pos h2, hb1]
              first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok] | simp only [Aeneas.Std.bind_tc_ok, bind_ok]
              rw [if_pos hbt]
              exact hcB.2 hw' hq2
            · rw [dif_neg hbt] at hrun
              try dsimp only at hrun
              rw [if_pos h1, if_pos h2, hb1]
              first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok] | simp only [Aeneas.Std.bind_tc_ok, bind_ok]
              rw [if_neg hbt]
              exact (MBody.evalWith_lift_ok hrun).1
          · rw [dif_neg h2] at hrun
            try dsimp only at hrun
            rw [if_pos h1, if_neg h2]
            exact (MBody.evalWith_lift_ok hrun).1
        · rw [dif_neg h1] at hrun
          try dsimp only at hrun
          rw [if_neg h1]
          exact (MBody.evalWith_lift_ok hrun).1
      | IMax q1 q2 =>
        dsimp only at hrun ⊢
        obtain ⟨s, hs, hrun⟩ := bind_lift_ok hrun
        cases Result.ok_injective hs
        dsimp only at hrun ⊢
        simp only [hi, hu', bind_ok] at ⊢
        try dsimp only at ⊢
        show (if q1 < i0 then (if q2 < i0 then
            Std.bind (Kernel.verified_level_scope.allowed src q1 ps)
              (fun b1 => if b1 = true then Kernel.verified_level_scope.allowed src q2 ps else ok false)
            else ok false) else ok false) = ok w'
        by_cases h1 : q1 < i0
        · rw [dif_pos h1] at hrun
          try dsimp only at hrun
          by_cases h2 : q2 < i0
          · rw [dif_pos h2] at hrun
            try dsimp only at hrun
            obtain ⟨b1, mid2, hc1, hrun⟩ := bind_call_ok hrun
            have hcA : (∃ used, mid1 = used ++ mid2) ∧
                (ArenaWF src → AllReplies (LegalReply pureClosures own) mid1 →
                  Kernel.verified_level_scope.allowed src q1 ps = ok b1) :=
              hcall () (src, q1, ps) _ _ _ hc1
            obtain ⟨⟨u2, hu2⟩, hcA'⟩ := hcA
            have hb1 : Kernel.verified_level_scope.allowed src q1 ps = ok b1 := hcA' hw' hq1
            have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
            by_cases hbt : b1 = true
            · rw [dif_pos hbt] at hrun
              try dsimp only at hrun
              have hc2 : callCore () (src, q2, ps) mid2 = ok (w', mid') := MBody.evalWith_call_ok hrun
              have hcB : (∃ used, mid2 = used ++ mid') ∧
                  (ArenaWF src → AllReplies (LegalReply pureClosures own) mid2 →
                    Kernel.verified_level_scope.allowed src q2 ps = ok w') :=
                hcall () (src, q2, ps) _ _ _ hc2
              rw [if_pos h1, if_pos h2, hb1]
              first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok] | simp only [Aeneas.Std.bind_tc_ok, bind_ok]
              rw [if_pos hbt]
              exact hcB.2 hw' hq2
            · rw [dif_neg hbt] at hrun
              try dsimp only at hrun
              rw [if_pos h1, if_pos h2, hb1]
              first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok] | simp only [Aeneas.Std.bind_tc_ok, bind_ok]
              rw [if_neg hbt]
              exact (MBody.evalWith_lift_ok hrun).1
          · rw [dif_neg h2] at hrun
            try dsimp only at hrun
            rw [if_pos h1, if_neg h2]
            exact (MBody.evalWith_lift_ok hrun).1
        · rw [dif_neg h1] at hrun
          try dsimp only at hrun
          rw [if_neg h1]
          exact (MBody.evalWith_lift_ok hrun).1
  exact key.2 hw hq

/-- `term.Universes.level_allowed` is the level scope check on the store's universes. -/
theorem term.Universes.level_allowed_src {self : term.Universes} {l : U32} {params : Slice U32}
    (hw : ArenaWF self.levels) {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.level_allowed self l params).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.level_allowed self l params).entry q = ok (r, rest)) :
    term.Universes.level_allowed self l params = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.level_allowed.eq_body] at h
  exact verified_level_scope.allowed_src hw hq h

end Leap.Host.Transfer
