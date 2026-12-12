import Layered.Check.EngineWorld
import Layered.Nbe.Physical.InvBatchC1

/-! # Provenance of the native verifier's positive cache entries -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe.Physical
open Lean.Order

namespace Layered.Check

private theorem cells_of_values {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (ha : ArenaWF a) (hb : ArenaWF b) (h : arenaVals a = arenaVals b) :
    arenaCell a = arenaCell b := by
  funext i
  rw [arenaCell_eq_vals ha, arenaCell_eq_vals hb, h]

theorem TermArenasEq.refl (a : scope_backend.Storage) : TermArenasEq a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TermArenasEq.symm {a b : scope_backend.Storage} (h : TermArenasEq a b) : TermArenasEq b a :=
  ⟨h.packed.symm, h.extra.symm, h.level_args.symm, h.wide_masks.symm, h.nats.symm, h.strs.symm⟩

theorem TermArenasEq.trans {a b c : scope_backend.Storage} (h : TermArenasEq a b) (k : TermArenasEq b c) :
    TermArenasEq a c :=
  ⟨h.packed.trans k.packed, h.extra.trans k.extra, h.level_args.trans k.level_args,
    h.wide_masks.trans k.wide_masks, h.nats.trans k.nats, h.strs.trans k.strs⟩

/-- Stores whose term arenas hold the same values extend each other cell for cell. -/
theorem TermArenasEq.extends {a b : scope_backend.Storage} (h : TermArenasEq a b) (wa : TermStoreWF a)
    (wb : TermStoreWF b) : TermArenasExtend a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i x hx
  · rwa [← cells_of_values wa.packed wb.packed h.packed]
  · rwa [← cells_of_values wa.extra wb.extra h.extra]
  · rwa [← cells_of_values wa.level_args wb.level_args h.level_args]
  · rwa [← cells_of_values wa.wide_masks wb.wide_masks h.wide_masks]
  · rwa [← cells_of_values wa.nats wb.nats h.nats]
  · rwa [← cells_of_values wa.strs wb.strs h.strs]

/-- Stores whose term arenas hold the same values read the same terms. -/
theorem TermArenasEq.cells_eq {a b : scope_backend.Storage} (h : TermArenasEq a b) (wa : TermStoreWF a)
    (wb : TermStoreWF b) : termCell a = termCell b := by
  have x := h.extends wa wb
  have y := h.symm.extends wb wa
  funext i
  cases ha : termCell a i with
  | none =>
    cases hb : termCell b i with
    | none => rfl
    | some v => rw [y.cells i v hb] at ha; cases ha
  | some v => exact (x.cells i v ha).symm

private theorem env_at_cells {t t' : term.Terms} {ev ctx rows}
    (he : EnvOK t ev ctx rows) (hn : termCell t'.scope = termCell t.scope)
    (hl : arenaLen t'.u.levels = arenaLen t.u.levels) : EnvOK t' ev ctx rows :=
  { he with
    tyClosed := by simpa only [TermClosed, hn] using he.tyClosed
    valueClosed := by simpa only [TermClosed, hn] using he.valueClosed
    rhsClosed := by simpa only [TermClosed, hn] using he.rhsClosed
    resLevel := by simpa only [hl] using he.resLevel }

theorem NativeMatch.of_equal_cells {t t' : term.Terms} {ev ctx n}
    (hx : TermArenasEq t'.scope t.scope) (hw : TermStoreWF t.scope) (hw' : TermStoreWF t'.scope)
    (hl : arenaCell t'.u.levels = arenaCell t.u.levels)
    (h : NativeMatch t ev ctx n) : NativeMatch t' ev ctx n :=
  h.grow (hx.symm.extends hw hw') (fun _ _ hy => hl ▸ hy)
    (.refl _) (.refl _) (fun _ _ _ p => p) (fun _ d hd => ⟨d, hd, RowKept.refl d⟩)

private theorem authorization_cells (vf : VerifierFrame) {t ev ctx rows kn vs n b t' vs'}
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (he : EnvOK t ev ctx rows) (hk : nbe.Known.new ev ctx = Result.ok kn)
    (hr : KnownResolutions ev ctx kn) (hc : DeclsClosed t ev) (hv : VerdictsOK t ev ctx vs)
    (ha : native.authorized t ev ctx vs n = Result.ok (b, t', vs')) :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    EnvOK t' ev ctx rows ∧ DeclsClosed t' ev ∧
    termCell t'.scope = termCell t.scope ∧ arenaCell t'.u.levels = arenaCell t.u.levels ∧
    TermArenasEq t'.scope t.scope ∧ PackingKeep t t' := by
  obtain ⟨hs', hl', hi', hx, hlevels, -, pk⟩ := vf _ _ _ _ _ _ _ _ _ _ hs hl hi he hk hr hc hv ha
  have hn' := hx.cells_eq hs'.terms.store hs.terms.store
  have hl'len := congrArg List.length hlevels
  rw [arenaVals_length hl'.mem, arenaVals_length hl.mem] at hl'len
  exact ⟨hs', hl', hi', env_at_cells he hn' hl'len, hc.of_cells hn', hn', cells_of_values hl'.mem hl.mem hlevels,
    hx, pk⟩

unseal Result in
/-- An approximation that returns a value agrees with the fixed point at that call. -/
private theorem returned_of_le {α : Type} {x y : Result α} {out : α}
    (h : x ⊑ y) (hx : x = Result.ok out) : y = Result.ok out := by
  subst x
  change Data.Coinductive.ITree.ret out ⊑ y at h
  rcases (Data.Coinductive.ITree.le_unfold _ _).mp h with h | ⟨r, h, hy⟩ | ⟨i, a, b, h, hy, hr⟩
  · exact (div_not_ok h.symm).elim
  · exact (Result.ok_injective h) ▸ hy
  · exact (vis_not_ok h.symm).elim


private theorem induct_below {α : Type} [CCPO α] {f : α → α} {hf : monotone f}
    (P : α → Prop) (hadm : admissible P)
    (step : ∀ x, x ⊑ fix f hf → P x → P (f x)) : P (fix f hf) := by
  refine (fix_induct hf (fun x => x ⊑ fix f hf ∧ P x)
    (admissible_and _ _ (fun _ hc hs => csup_le hc hs) hadm) ?_).2
  intro x hx
  exact ⟨(fix_eq hf).symm ▸ hf _ _ hx.1, step x hx.1 hx.2⟩

private abbrev VerdictReturn := Bool × term.Terms × NativeVerdicts
private abbrev LoopReturn := Sum (term.Terms × NativeVerdicts) VerdictReturn
private abbrev VerdictCall := term.Terms → NativeVerdicts → U32 → Result VerdictReturn
private abbrev LoopCall := term.Terms → NativeVerdicts → U32 → native.Op → native.Closure →
  Slice native.Op → Usize → Result LoopReturn
private abbrev Calls := VerdictCall ×' VerdictCall ×' LoopCall

noncomputable local instance : CCPO VerdictCall := by
  repeat first | refine @instCCPOPi _ _ (fun _ => ?_) | exact inferInstance

noncomputable local instance : CCPO LoopCall := by
  repeat first | refine @instCCPOPi _ _ (fun _ => ?_) | exact inferInstance

private def loopVerdicts : LoopReturn → NativeVerdicts
  | .inl (_, vs) | .inr (_, _, vs) => vs

private abbrev AtEntry (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (rows : U32 → Option env.Decl) (vs : NativeVerdicts) (p : Prop) : Prop :=
  StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t → EnvOK t ev ctx rows →
  DeclsClosed t ev → VerdictsOK t ev ctx vs → p

private def AuthSpec (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl) (f : VerdictCall) : Prop :=
  ∀ t vs n b t' vs', f t vs n = Result.ok (b, t', vs') →
    AtEntry t ev ctx rows vs (VerdictsOK t ev ctx vs' ∧ (b = true → NativeMatch t ev ctx n))

private def VerifySpec (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl) (f : VerdictCall) : Prop :=
  ∀ t vs n b t' vs', f t vs n = Result.ok (b, t', vs') → AtEntry t ev ctx rows vs (VerdictsOK t ev ctx vs')

private def LoopSpec (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl) (f : LoopCall) : Prop :=
  ∀ t vs n op closure deps i out, f t vs n op closure deps i = Result.ok out →
    AtEntry t ev ctx rows vs (VerdictsOK t ev ctx (loopVerdicts out))

private def VerdictSpecs (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl) (fs : Calls) : Prop :=
  AuthSpec ev ctx rows fs.1 ∧ VerifySpec ev ctx rows fs.2.1 ∧ LoopSpec ev ctx rows fs.2.2

private theorem verdictSpecs_admissible (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl) :
    @admissible Calls inferInstance (VerdictSpecs ev ctx rows) :=
  admissible_and _ _ (admissible_pprod_fst (AuthSpec ev ctx rows) (by unfold AuthSpec; admissible_call_eq_ok))
    (admissible_pprod_snd _ (admissible_and _ _
      (admissible_pprod_fst (VerifySpec ev ctx rows) (by unfold VerifySpec; admissible_call_eq_ok))
      (admissible_pprod_snd (LoopSpec ev ctx rows) (by unfold LoopSpec; admissible_call_eq_ok))))

private theorem verifier_receipts (vf : VerifierFrame) {ev ctx kn}
    (rows : U32 → Option env.Decl) (hk : nbe.Known.new ev ctx = Result.ok kn) (hr : KnownResolutions ev ctx kn) :
    VerdictSpecs ev ctx rows (native.authorized.mutual ev ctx) := by
  unfold native.authorized.mutual
  apply induct_below (VerdictSpecs ev ctx rows) (verdictSpecs_admissible ev ctx rows)
  intro fs hle ih
  have authBelow : ∀ t vs n, fs.1 t vs n ⊑ native.authorized t ev ctx vs n := by delta native.authorized; exact hle.1
  have verifyBelow : ∀ t vs n, fs.2.1 t vs n ⊑ native.verify t ev ctx vs n := by delta native.verify; exact hle.2.1
  obtain ⟨authIH, verifyIH, loopIH⟩ := ih
  refine ⟨?_, ?_, ?_⟩
  · intro t vs n b t' vs' h hs hl hi he hc hv
    dsimp only at h
    obtain ⟨o, hget, h⟩ := bind_eq_ok h
    cases o with
    | some ans =>
      cases Result.ok_injective h
      exact ⟨hv, fun hy => hv n (hy ▸ hashmap_get_mem_u32 hget)⟩
    | none =>
      obtain ⟨⟨ans, t1, vs1⟩, hverify, h⟩ := bind_eq_ok h
      obtain ⟨⟨old, vs2⟩, hins, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have receipts := verifyIH _ _ _ _ _ _ hverify hs hl hi he hc hv
      have win : b = true → NativeMatch t ev ctx n := by
        intro yes
        exact .run hs hl hi he hk hr hc hv (yes ▸ returned_of_le (verifyBelow _ _ _) hverify)
      refine ⟨fun m hm => ?_, win⟩
      rcases hashmap_insert_mem_u32 hins m true hm with ⟨rfl, hy⟩ | hold
      · exact win hy.symm
      · exact receipts m hold
  · intro t vs n b t' vs' h hs hl hi he hc hv
    dsimp only at h
    obtain ⟨s, _, h⟩ := bind_eq_ok h
    obtain ⟨text, _, h⟩ := bind_eq_ok h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | none => cases Result.ok_injective h; exact hv
    | some op =>
      obtain ⟨m, _, h⟩ := bind_eq_ok h
      obtain ⟨d, _, h⟩ := bind_eq_ok h
      cases d with
      | none => cases Result.ok_injective h; exact hv
      | some decl =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h <;> try (cases Result.ok_injective h; exact hv)
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h <;> try (cases Result.ok_injective h; exact hv)
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h <;> try (cases Result.ok_injective h; exact hv)
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h <;> try (cases Result.ok_injective h; exact hv)
        obtain ⟨closure, _, h⟩ := bind_eq_ok h
        cases closure with
        | none => cases Result.ok_injective h; exact hv
        | some cl =>
          obtain ⟨deps, _, h⟩ := bind_eq_ok h
          obtain ⟨out, hloop, h⟩ := bind_eq_ok h
          have hp := loopIH _ _ _ _ _ _ _ _ hloop hs hl hi he hc hv
          rcases out with ⟨t1, vs1⟩ | ⟨ans, t1, vs1⟩ <;> cases Result.ok_injective h <;> exact hp
  · intro t vs n op closure deps i out h hs hl hi he hc hv
    dsimp only at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨dep, _, h⟩ := bind_eq_ok h
      cases dep with
      | none => cases Result.ok_injective h; exact hv
      | some d =>
        obtain ⟨⟨yes, t1, vs1⟩, ha, h⟩ := bind_eq_ok h
        have hvs := (authIH _ _ _ _ _ _ ha hs hl hi he hc hv).1
        cases yes with
        | true =>
          obtain ⟨i', _, h⟩ := bind_eq_ok h
          obtain ⟨hs1, hl1, hi1, he1, hc1, -, hlev, hx, -⟩ :=
            authorization_cells vf hs hl hi he hk hr hc hv (returned_of_le (authBelow _ _ _) ha)
          have hv1 : VerdictsOK t1 ev ctx vs1 := fun m hm =>
            NativeMatch.of_equal_cells hx hs.terms.store hs1.terms.store hlev (hvs m hm)
          have hnext := loopIH _ _ _ _ _ _ _ _ h hs1 hl1 hi1 he1 hc1 hv1
          exact fun m hm => NativeMatch.of_equal_cells hx.symm hs1.terms.store hs.terms.store hlev.symm (hnext m hm)
        | false => cases Result.ok_injective h; exact hvs
    · obtain ⟨known, _, h⟩ := bind_eq_ok h
      split at h <;> try (cases Result.ok_injective h; exact hv)
      split at h <;> try (cases Result.ok_injective h; exact hv)
      split at h <;> try (cases Result.ok_injective h; exact hv)
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact hv


/-- Each positive cache entry after authorization, including a recursively verified dependency,
has a receipt at the returned terms. -/
theorem authorized_verdicts (vf : VerifierFrame) {t ev ctx rows kn vs n b t' vs'}
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (he : EnvOK t ev ctx rows) (hk : nbe.Known.new ev ctx = Result.ok kn)
    (hr : KnownResolutions ev ctx kn) (hc : DeclsClosed t ev) (hv : VerdictsOK t ev ctx vs)
    (ha : native.authorized t ev ctx vs n = Result.ok (b, t', vs')) :
    VerdictsOK t' ev ctx vs' ∧ (b = true → NativeMatch t' ev ctx n) := by
  obtain ⟨cache, root⟩ := (verifier_receipts vf rows hk hr).1 t vs n b t' vs' (by delta native.authorized at ha; exact ha) hs hl hi he hc hv
  obtain ⟨hs', _, _, _, _, -, hlev, hx, -⟩ := authorization_cells vf hs hl hi he hk hr hc hv ha
  exact ⟨fun m hm => NativeMatch.of_equal_cells hx hs.terms.store hs'.terms.store hlev (cache m hm),
    fun yes => NativeMatch.of_equal_cells hx hs.terms.store hs'.terms.store hlev (root yes)⟩


/-- Recording a slice of operations preserves receipts for the map and all its new positive entries, the metadata
arena's values and the store's packing. -/
theorem record_frame_verdicts (vf : VerifierFrame) {t ev ctx rows kn vs t' vs' operations}
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (he : EnvOK t ev ctx rows) (hk : nbe.Known.new ev ctx = Result.ok kn)
    (hr : KnownResolutions ev ctx kn) (hc : DeclsClosed t ev) (hv : VerdictsOK t ev ctx vs)
    (h : native.record t ev ctx vs operations = Result.ok (t', vs')) : StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      EnvOK t' ev ctx rows ∧ termCell t'.scope = termCell t.scope ∧
      arenaCell t'.u.levels = arenaCell t.u.levels ∧ VerdictsOK t' ev ctx vs' ∧
      TermArenasEq t'.scope t.scope ∧ PackingKeep t t' := by
  suffices loop : ∀ t vs i t' vs', native.record_loop operations t ev ctx vs i = Result.ok (t', vs') →
      AtEntry t ev ctx rows vs (StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
        EnvOK t' ev ctx rows ∧ termCell t'.scope = termCell t.scope ∧
        arenaCell t'.u.levels = arenaCell t.u.levels ∧ VerdictsOK t' ev ctx vs' ∧
        TermArenasEq t'.scope t.scope ∧ PackingKeep t t') from
    loop _ _ _ _ _ h hs hl hi he hc hv
  clear h hs hl hi he hc hv t vs t' vs'
  partial_induct native.record_loop
  intro next ih t vs i t' vs' h hs hl hi he hc hv
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _, _⟩, ha, h⟩ := bind_eq_ok h
    obtain ⟨_, _, hnext⟩ := bind_eq_ok h
    obtain ⟨hs1, hl1, hi1, he1, hc1, hn, hlev, hm, pk⟩ := authorization_cells vf hs hl hi he hk hr hc hv ha
    obtain ⟨hs2, hl2, hi2, he2, hn2, hlev2, hv2, hm2, pk2⟩ :=
      ih _ _ _ _ _ hnext hs1 hl1 hi1 he1 hc1 (authorized_verdicts vf hs hl hi he hk hr hc hv ha).1
    exact ⟨hs2, hl2, hi2, he2, hn2.trans hn, hlev2.trans hlev, hv2, hm2.trans hm, pk.trans pk2⟩
  · cases Result.ok_injective h
    exact ⟨hs, hl, hi, he, rfl, rfl, hv, TermArenasEq.refl _, .refl _⟩


/-- Every positive entry after recording has a receipt at the returned terms. -/
theorem record_verdicts (vf : VerifierFrame) {t ev ctx rows kn vs t' vs' operations}
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (he : EnvOK t ev ctx rows) (hk : nbe.Known.new ev ctx = Result.ok kn)
    (hr : KnownResolutions ev ctx kn) (hc : DeclsClosed t ev) (hv : VerdictsOK t ev ctx vs)
    (h : native.record t ev ctx vs operations = Result.ok (t', vs')) : VerdictsOK t' ev ctx vs' := by
  exact (record_frame_verdicts vf hs hl hi he hk hr hc hv h).2.2.2.2.2.2.1


end Layered.Check
