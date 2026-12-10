module

public import Model.Inductive.FieldExchange

/-!
# Primary and auxiliary `RowFieldExchange` (IT §8 X) and `blockOf_pubCtor_typeEq`

Provides:
- `ClosedAt` propagation through `Reads`, `ExposeStepT`, `UnannotatesT`, `FieldWalkT`, `bindRaw`,
  and `OpenTerm.close`;
- `publicIhCoreIdx_blockDecor_prim` and `publicIhCoreIdx_blockDecor_aux` (`publicIhCoreIdx` is
  the identity on `blockDecor`);
- `blockOf_aux_rowFieldExchange` (`RowFieldExchange` for auxiliary `(.inr a, c)`);
- `blockOf_primary_rowFieldExchange` (`RowFieldExchange` for primary `(.inl s, c)` via the
  3-phase proof using `clean_extMap_eq_collapse`);
- `blockOf_pubCtor_typeEq` (`ctorHeadSpec.type ≡ primMap (pubCtor s c).ty`).
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (famIndTerm famAuxTerm head_map_trans CtxEquivNoRec)
open Leap.SessionTheory (FormerEv EntryEv ExitEv CtorEv PubCtorEv SessionHead
  famAxSigs famAxPrefix famAxHeadOf famAxConst classifyFamAxHead unstepFamAxHead
  axEnvPrefix axEnvPrefix_sigs
  CtxEquiv Ren.toSubst posFields RowFieldExchange teleTake teleAt paramVars closedTele
  sigsPrefix_eq block_map params_map posFields_map)

private theorem tele_le {α : Nat → Type} : ∀ {a b : Nat}, Tele α a b → a ≤ b
  | _, _, .nil => le_rfl
  | _, _, .snoc t _ => Nat.le_succ_of_le (tele_le t)

private theorem ctx_get_append_left {ζ : Sigs} {ℓ a b : Nat}
    (G₁ : Ctx ζ ℓ 0 a) (G₂ : Ctx ζ ℓ a b) (v : Var a) (hle : a ≤ b) :
    (G₁ ++ G₂).get (v.castLE hle) = (G₁.get v).rename (Fin.castLE hle) := by
  induction G₂ with
  | nil => exact (Expr.rename_id _).symm
  | snoc G₂' A ih =>
    have hle' : a ≤ _ := tele_le G₂'
    have h1 : v.castLE hle = (v.castLE hle').castSucc := Fin.ext rfl
    change ((G₁ ++ G₂').snoc A).get (v.castLE hle) = _
    rw [h1, Ctx.get_castSucc, ih hle']
    simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
    congr 1; funext u; apply Fin.ext; simp [Ren.comp, Ren.wkFrom, Nat.lt_of_lt_of_le u.isLt hle']

private theorem ctx_get_teleTake_castLE {ζ : Sigs} {ℓ a n : Nat}
    (G₁ : Ctx ζ ℓ 0 a) (Φ : Ctx ζ ℓ a (a + n)) (m : Nat) (hm : m ≤ n) (v : Var (a + m)) :
    ((G₁ ++ teleTake Φ m hm).get v).rename (Fin.castLE (Nat.add_le_add_left hm a)) =
      (G₁ ++ Φ).get (v.castLE (Nat.add_le_add_left hm a)) := by
  have hgen : ∀ (d : Nat) {c : Nat} (hac : a ≤ c) (Ψ : Ctx ζ ℓ a (c + d)) (w : Var c),
      ((G₁ ++ (Tele.split hac d Ψ).1).get w).rename (Fin.castLE (Nat.le_add_right c d)) =
        (G₁ ++ Ψ).get (w.castLE (Nat.le_add_right c d)) := by
    intro d; induction d with
    | zero => intro _ _ _ _; exact Expr.rename_id _
    | succ d ihd =>
      intro c hac Ψ w; cases Ψ with
      | nil => omega
      | snoc Ψ' A =>
        have h1 := ihd hac Ψ' w
        have hEq : w.castLE (Nat.le_add_right c (d + 1)) = (w.castLE (Nat.le_add_right c d)).castSucc := Fin.ext rfl
        rw [hEq]
        change ((G₁ ++ (Tele.split hac d Ψ').1).get w).rename _ = ((G₁ ++ Ψ').snoc A).get _
        rw [Ctx.get_castSucc, ← h1, Expr.wk, Expr.wkFrom, Expr.rename_rename]
        congr 1; funext u; apply Fin.ext; simp [Ren.comp, Ren.wkFrom, Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right c d)]
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Ψ : Ctx ζ ℓ a n₁) (w : Var n₂),
      (G₁ ++ Ψ.castEnd hn).get w = ((G₁ ++ Ψ).get (w.cast hn.symm)).rename (Fin.cast hn) := by
    intro _ _ hn _ _; subst hn; exact (Expr.rename_id _).symm
  unfold teleTake
  have h := hgen (n - m) (Nat.le_add_right a m) (Φ.castEnd (by omega)) v
  rw [hcast (show a + n = a + m + (n - m) by omega)] at h
  have hren : ∀ (e : Expr ζ ℓ (a + n)),
      (e.rename (Fin.cast (show a + n = a + m + (n - m) by omega))).rename
        (Fin.cast (show a + m + (n - m) = a + n by omega)) = e := by
    intro e; rw [Expr.rename_rename]; exact Expr.rename_id e
  have h2 := congrArg (Expr.rename (Fin.cast (show a + m + (n - m) = a + n by omega))) h
  rw [Expr.rename_rename, hren] at h2
  exact h2

private theorem ctxWF_to_teleWF {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ : Nat} :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, (E[Γ] ⊢[K] ok) → TeleWFR E K (fun _ => True) .nil Γ
  | 0, .nil, _ => .nil
  | _ + 1, .snoc Γ A, h => by
    cases h with | snoc hΓ hA =>
      obtain ⟨u, hA⟩ := hA
      exact .snoc (ctxWF_to_teleWF hΓ) ⟨u, trivial, by simpa [Tele.nil_append] using hA⟩

private theorem teleWFR_mono {ζ : Sigs} {E : Env ζ} {K₁ K₂ : HeadRuleSet ζ} {ℓ a : Nat}
    {P : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 a} (hK : ∀ {σ} (η : Head ζ σ) r, K₁.allow η r → K₂.allow η r) :
    ∀ {b : Nat} {Δ : Ctx ζ ℓ a b}, TeleWFR E K₁ P Γ Δ → TeleWFR E K₂ P Γ Δ
  | _, .nil, .nil => .nil
  | _, .snoc _ _, .snoc hΔ ⟨u, hPu, hA⟩ => .snoc (teleWFR_mono hK hΔ) ⟨u, hPu, hA.mono hK⟩

private theorem teleWF_teleTake {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a (a + n)}
    (hΔ : TeleWF E (fun _ => True) Γ Δ) :
    ∀ (m : Nat) (hm : m ≤ n), TeleWF E (fun _ => True) Γ (teleTake Δ m hm) := by
  have hgo : ∀ (d : Nat) {c : Nat} {Ψ : Ctx ζ ℓ a (c + d)} (hac : a ≤ c),
      TeleWF E (fun _ => True) Γ Ψ → TeleWF E (fun _ => True) Γ (Tele.split hac d Ψ).1 := by
    intro d; induction d with
    | zero => intro _ _ _ h; exact h
    | succ d ihd =>
      intro _ Ψ hac h; cases Ψ with
      | nil => omega
      | snoc Ψ' _ => cases h with | snoc h' _ => exact ihd hac h'
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) {Ψ : Ctx ζ ℓ a n₁},
      TeleWF E (fun _ => True) Γ Ψ → TeleWF E (fun _ => True) Γ (Ψ.castEnd hn) := by
    intro _ _ hn _ h; subst hn; exact h
  intro m hm; exact hgo (n - m) (Nat.le_add_right a m) (hcast (by omega) hΔ)

private theorem teleWF_teleAt {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a (a + n)}
    (hΔ : TeleWF E (fun _ => True) Γ Δ) (i : Fin n) :
    ∃ uA, E[Γ ++ teleTake Δ i.val i.isLt.le] ⊢ teleAt Δ i : .sort uA := by
  have h1 := teleWF_teleTake hΔ (i.val + 1) i.isLt
  have h2 := teleTake_succ Δ i
  have hgo : ∀ {b : Nat} (Ψ₁ : Ctx ζ ℓ a (b + 1)) (Ψ₂ : Ctx ζ ℓ a b) (A : Expr ζ ℓ b),
      TeleWF E (fun _ => True) Γ Ψ₁ → Ψ₁ = Ψ₂.snoc A →
      ∃ uA, E[Γ ++ Ψ₂] ⊢ A : .sort uA := by
    intro b Ψ₁ Ψ₂ A hΨ hEq
    cases hΨ with
    | nil => exact absurd hEq (by intro h; cases h)
    | snoc _ hty =>
      cases hEq; obtain ⟨uA, _, huA⟩ := hty; exact ⟨uA, huA⟩
  exact hgo _ _ _ h1 h2

private theorem subst_liftN_id {ζ : Sigs} {ℓ a : Nat} :
    ∀ k : Nat, Subst.liftN (Subst.id : Subst ζ ℓ a a) k = Subst.id
  | 0 => rfl
  | k + 1 => by change (Subst.liftN Subst.id k).lift = Subst.id; rw [subst_liftN_id k]; exact Subst.lift_id

private theorem ctx_substN_id {ζ : Sigs} {ℓ : Nat}
    (a k : Nat) (Δ : Ctx ζ ℓ a (a + k)) : Ctx.substN Subst.id k Δ = Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ A ih =>
    change (Ctx.substN Subst.id k Δ).snoc (A.subst (Subst.liftN Subst.id k)) = Δ.snoc A
    rw [ih, subst_liftN_id k, Expr.subst_id]

private theorem ctx_pi_rename {ζ : Sigs} {ℓ a b : Nat} (ρ : Ren a b)
    {k : Nat} (Δ : Ctx ζ ℓ a (a + k)) (body : Expr ζ ℓ (a + k)) :
    (Δ.pi body).rename ρ = (Ctx.renameN ρ Δ).pi (body.rename (ρ.liftN k)) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ' A ih =>
    change (Ctx.pi (.forallE A body) Δ').rename ρ =
      Ctx.pi (.forallE (A.rename (ρ.liftN k)) (body.rename (ρ.liftN (k + 1)))) (Ctx.renameN ρ Δ')
    exact ih (.forallE A body)

private theorem ctx_map_renameN {ζ₁ ζ₂ : Sigs} {ℓ a b : Nat} (pre : ζ₁ ⟶ ζ₂) (ρ : Ren a b)
    {k : Nat} (Δ : Ctx ζ₁ ℓ a (a + k)) :
    Ctx.map pre (Ctx.renameN ρ Δ) = Ctx.renameN ρ (Ctx.map pre Δ) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ' A ih =>
    change (Ctx.map pre (Ctx.renameN ρ Δ')).snoc ((A.rename (ρ.liftN k)).map pre) =
      (Ctx.renameN ρ (Ctx.map pre Δ')).snoc ((A.map pre).rename (ρ.liftN k))
    rw [ih, Expr.map_rename]

private theorem ren_liftN_castAdd {m n : Nat} (ρ : Ren m n) :
    ∀ (k : Nat) (v : Var m), Ren.liftN ρ k (v.castAdd k) = (ρ v).castAdd k
  | 0, _ => rfl
  | k + 1, v => by
    change (Ren.liftN ρ k).lift (v.castAdd k).castSucc = ((ρ v).castAdd k).castSucc
    rw [Ren.lift_castSucc, ren_liftN_castAdd ρ k v]

private theorem expr_instSelf_liftSelf_here {ζ : Sigs} {σ : IndSig} {ℓ n : Nat}
    (e : Expr (ζ.snoc (.inductive σ)) ℓ n) :
    (e.mapHead ((Sigs.Prefix.step Sigs.Prefix.refl).toHeadRen.liftSelf (.inductive σ))).instSelf .here = e := by
  have h := Expr.instSelf_prefix_liftSelf (sig₀ := .inductive σ) (Sigs.Prefix.refl (ζ := ζ.snoc (.inductive σ))) e
  have hid : Expr.map Sigs.Prefix.refl e = e := (Expr.functor ℓ n).map_id_apply (ζ.snoc (.inductive σ)) e
  exact h.trans hid

private theorem sortType_rename {ζ : Sigs} {σ : IndSig} {ℓ m n : Nat}
    (I : Inductive ζ σ) (η : Head ζ (.inductive σ)) (s : σ.SortIdx)
    (ls : Fin σ.nlevels → Level ℓ) (ps : Fin σ.nparams → Expr ζ ℓ m)
    (is : Fin (σ.allNindices s) → Expr ζ ℓ m) (ρ : Ren m n) :
    (I.sortType η s ls ps is).rename ρ =
      I.sortType η s ls (fun q => (ps q).rename ρ) (fun i => (is i).rename ρ) := by
  cases s with
  | inl s' => rfl
  | inr a' =>
    simp only [Inductive.sortType, Expr.rename, Inductive.auxParams, Expr.subst_rename]; rfl

private theorem axMapCtx_teleTake {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ a n : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ' : Nat} → (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    (Φ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a (a + n)) (m : Nat) (hm : m ≤ n) :
    axMapCtx pre target (teleTake Φ m hm) = teleTake (axMapCtx pre target Φ) m hm := by
  have hsplit : ∀ (d : Nat) {c : Nat} (hac : a ≤ c) (Ψ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a (c + d)),
      axMapCtx pre target (Tele.split hac d Ψ).1 = (Tele.split hac d (axMapCtx pre target Ψ)).1 := by
    intro d; induction d with
    | zero => intro _ _ _; rfl
    | succ d ihd =>
      intro _ hac Ψ; cases Ψ with
      | nil => omega
      | snoc Ψ' A => exact ihd hac Ψ'
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Ψ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a n₁),
      axMapCtx pre target (Ψ.castEnd hn) = (axMapCtx pre target Ψ).castEnd hn := by
    intro _ _ hn _; subst hn; rfl
  unfold teleTake; rw [hsplit, hcast]

private theorem axMapCtx_entry {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ a n : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ' : Nat} → (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    (Φ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a (a + n)) (g : Fin n) :
    axMap pre target (teleAt Φ g) = teleAt (axMapCtx pre target Φ) g := by
  have h1 := teleTake_succ Φ g
  have h2 := teleTake_succ (axMapCtx pre target Φ) g
  have h3 := congrArg (axMapCtx pre target) h1
  rw [axMapCtx_teleTake] at h3
  change teleTake (axMapCtx pre target Φ) (g.val + 1) _ =
    (axMapCtx pre target (teleTake Φ g.val g.isLt.le)).snoc (axMap pre target (teleAt Φ g)) at h3
  rw [axMapCtx_teleTake, h2] at h3
  exact congrArg (fun (Ψ : Ctx ζ₁ ℓ a (a + g.val + 1)) => match Ψ with | .snoc _ A => A) h3.symm

private theorem ctx_map_teleTake {ζ₁ ζ₂ : Sigs} {ℓ a n : Nat} (pre : ζ₁ ⟶ ζ₂)
    (Φ : Ctx ζ₁ ℓ a (a + n)) (m : Nat) (hm : m ≤ n) :
    Ctx.map pre (teleTake Φ m hm) = teleTake (Ctx.map pre Φ) m hm := by
  have hsplit : ∀ (d : Nat) {c : Nat} (hac : a ≤ c) (Ψ : Ctx ζ₁ ℓ a (c + d)),
      Ctx.map pre (Tele.split hac d Ψ).1 = (Tele.split hac d (Ctx.map pre Ψ)).1 := by
    intro d; induction d with
    | zero => intro _ _ _; rfl
    | succ d ihd =>
      intro _ hac Ψ; cases Ψ with
      | nil => omega
      | snoc Ψ' A => exact ihd hac Ψ'
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Ψ : Ctx ζ₁ ℓ a n₁),
      Ctx.map pre (Ψ.castEnd hn) = (Ctx.map pre Ψ).castEnd hn := by
    intro _ _ hn _; subst hn; rfl
  unfold teleTake; rw [hsplit, hcast]

private theorem teleAt_map {ζ₁ ζ₂ : Sigs} {ℓ a n : Nat} (pre : ζ₁ ⟶ ζ₂)
    (Φ : Ctx ζ₁ ℓ a (a + n)) (g : Fin n) :
    (teleAt Φ g).map pre = teleAt (Φ.map pre) g := by
  have h1 := teleTake_succ Φ g
  have h2 := teleTake_succ (Φ.map pre) g
  have h3 := congrArg (Ctx.map pre) h1
  rw [ctx_map_teleTake] at h3
  change teleTake (Φ.map pre) (g.val + 1) _ =
    ((teleTake Φ g.val g.isLt.le).map pre).snoc ((teleAt Φ g).map pre) at h3
  rw [ctx_map_teleTake, h2] at h3
  exact congrArg (fun (Ψ : Ctx ζ₂ ℓ a (a + g.val + 1)) => match Ψ with | .snoc _ A => A) h3.symm

private theorem ctx_get_substN_right {ζ : Sigs} {ℓ m n : Nat}
    (Γ₂ : Ctx ζ ℓ 0 n) (Γ₁ : Ctx ζ ℓ 0 m) (σ : Subst ζ ℓ m n) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ m (m + k)) (j : Fin k),
      (Γ₂ ++ Ctx.substN σ k Δ).get ⟨n + j.val, by omega⟩ =
        ((Γ₁ ++ Δ).get ⟨m + j.val, by omega⟩).subst (σ.liftN k)
  | 0, .nil, j => j.elim0
  | k + 1, .snoc Δ A, j => by
    cases j using Fin.lastCases with
    | last =>
      have h1 : (⟨n + (Fin.last k).val, by simp⟩ : Var (n + (k + 1))) = Fin.last (n + k) := Fin.ext (by simp)
      have h2 : (⟨m + (Fin.last k).val, by simp⟩ : Var (m + (k + 1))) = Fin.last (m + k) := Fin.ext (by simp)
      rw [h1, h2]
      change ((Γ₂ ++ Ctx.substN σ k Δ).snoc (A.subst (σ.liftN k))).get (Fin.last (n + k)) =
        (((Γ₁ ++ Δ).snoc A).get (Fin.last (m + k))).subst ((σ.liftN k).lift)
      rw [Ctx.get_last, Ctx.get_last, Expr.wk_subst_lift]
    | cast j =>
      have h1 : (⟨n + j.castSucc.val, by omega⟩ : Var (n + (k + 1))) =
          (⟨n + j.val, by omega⟩ : Var (n + k)).castSucc := Fin.ext (by simp)
      have h2 : (⟨m + j.castSucc.val, by omega⟩ : Var (m + (k + 1))) =
          (⟨m + j.val, by omega⟩ : Var (m + k)).castSucc := Fin.ext (by simp)
      rw [h1, h2]
      change ((Γ₂ ++ Ctx.substN σ k Δ).snoc (A.subst (σ.liftN k))).get (⟨n + j.val, by omega⟩ : Var (n + k)).castSucc =
        (((Γ₁ ++ Δ).snoc A).get (⟨m + j.val, by omega⟩ : Var (m + k)).castSucc).subst ((σ.liftN k).lift)
      rw [Ctx.get_castSucc, Ctx.get_castSucc, ctx_get_substN_right Γ₂ Γ₁ σ Δ j, Expr.wk_subst_lift]

private theorem ordBefore_mono_len {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j) :
    ∀ {m₁ m₂ : Nat}, m₁ ≤ m₂ → (ev.ordBefore m₁).length ≤ (ev.ordBefore m₂).length := by
  intro m₁ m₂ hle
  induction hle with
  | refl => exact le_rfl
  | step h ih =>
    rename_i k
    by_cases hk : k < ev.nf
    · have hs := ev.ordBefore_succ ⟨k, hk⟩
      change (ev.ordBefore (k + 1)).length = (ev.ordBefore k).length + if ev.isRec ⟨k, hk⟩ then 0 else 1 at hs
      simp only [Nat.succ_eq_add_one]; omega
    · have hEq : ev.ordBefore (k + 1) = ev.ordBefore k := by
        unfold CtorEv.ordBefore; congr 1; funext x
        have h1 : x.val < k + 1 ↔ x.val < k := by have := x.isLt; omega
        simp [h1]
      simp only [Nat.succ_eq_add_one, hEq]; exact ih

private theorem collapseSubst_ordField (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j) :
    ∀ (m : Nat) (hm : m ≤ ev.nf) (g' : Fin ev.nf) (hg' : g'.val < m) (hord : ev.isRec g' = false),
      collapseSubst P ev m hm ⟨fe.np + g'.val, by omega⟩ =
        .var ⟨fe.np + (ev.ordBefore g'.val).length, by
          have hs := ev.ordBefore_succ g'
          have hle := ordBefore_mono_len ev (Nat.succ_le_of_lt hg')
          change (ev.ordBefore (g'.val + 1)).length = (ev.ordBefore g'.val).length + if ev.isRec g' then 0 else 1 at hs
          rw [hord] at hs; simp only [Nat.succ_eq_add_one, Bool.false_eq_true, ↓reduceIte] at hs hle ⊢; omega⟩
  | 0, _, _, hg', _ => absurd hg' (Nat.not_lt_zero _)
  | m + 1, hm, g', hg', hord => by
    have hlt_ord : (ev.ordBefore g'.val).length < (ev.ordBefore (m + 1)).length := by
      have hs := ev.ordBefore_succ g'
      have hle := ordBefore_mono_len ev (Nat.succ_le_of_lt hg')
      change (ev.ordBefore (g'.val + 1)).length = (ev.ordBefore g'.val).length + if ev.isRec g' then 0 else 1 at hs
      rw [hord] at hs; simp only [Nat.succ_eq_add_one, Bool.false_eq_true, ↓reduceIte] at hs hle ⊢; omega
    cases hExit : ev.exit ⟨m, hm⟩ with
    | ordinary O hconv =>
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + 1 := by
        have hs := ev.ordBefore_succ ⟨m, hm⟩
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec ⟨m, hm⟩ then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, hExit]
      have hfun : collapseSubst P ev (m + 1) hm = fun v =>
          if hv : v.val < fe.np + m then
            (collapseSubst P ev m (Nat.le_of_succ_le hm) ⟨v.val, hv⟩).rename (Fin.castLE (by rw [hlen]; omega))
          else
            .var ⟨fe.np + (ev.ordBefore m).length, by rw [hlen]; omega⟩ := by
        conv_lhs => unfold collapseSubst
        dsimp only; split
        · rfl
        · rename_i hE; rw [hExit] at hE; cases hE
      rw [hfun]
      by_cases hEq : g'.val = m
      · have hnot : ¬ (fe.np + g'.val < fe.np + m) := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg Expr.var (Fin.ext (by simp [hEq]))
      · have hlt : fe.np + g'.val < fe.np + m := by omega
        simp only [hlt, ↓reduceDIte]
        rw [collapseSubst_ordField P ev m (Nat.le_of_succ_le hm) g' (by omega) hord]
        rfl
    | recursive arity Δ t κ hΔ hconv =>
      have hne : g'.val ≠ m := by
        intro hEq
        have hrec : ev.isRec g' = true := by
          have hgEq : g' = ⟨m, hm⟩ := Fin.ext hEq
          rw [hgEq]; simp [CtorEv.isRec, hExit]
        rw [hrec] at hord; cases hord
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length := by
        have hs := ev.ordBefore_succ ⟨m, hm⟩
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec ⟨m, hm⟩ then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, hExit]
      have hfun : collapseSubst P ev (m + 1) hm = fun v =>
          if hv : v.val < fe.np + m then
            (collapseSubst P ev m (Nat.le_of_succ_le hm) ⟨v.val, hv⟩).rename (Fin.cast (by rw [hlen]))
          else
            ((Ctx.substN (collapseSubst P ev m (Nat.le_of_succ_le hm)) arity
              (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ)).lam
                (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level)).rename (Fin.cast (by rw [hlen])) := by
        conv_lhs => unfold collapseSubst
        dsimp only; split
        · rename_i hE; rw [hExit] at hE; cases hE
        · rename_i arity' Δ' _ _ _ _ hE; rw [hExit] at hE; cases hE; rfl
      rw [hfun]
      have hlt : fe.np + g'.val < fe.np + m := by omega
      simp only [hlt, ↓reduceDIte]
      rw [collapseSubst_ordField P ev m (Nat.le_of_succ_le hm) g' (by omega) hord]
      rfl

/-! ### 1. `ClosedAt` propagation from `OpenedCtorT` and `FieldWalkAtT` -/

theorem reads_closedAt {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Term} {e : Expr ζ ps.length n}
    (hr : Reads E R ρ ps hnd Ξ φ t e) : t.ClosedAt n := by
  induction hr with
  | bound h => exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ ihd ihb => exact ⟨ihd, ihb⟩
  | pi _ _ ihd ihb => exact ⟨ihd, ihb⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | proj _ _ _ _ _ _ _ _ _ ihs => exact ihs

theorem term_toOpen_closedAt {d : Nat} {t : Term} (h : t.ClosedAt d) : t.toOpen.ClosedAt d := by
  induction t generalizing d with
  | bound _ => exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | pi _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ _ ihs => exact ihs h

theorem openTerm_close_closedAt (priv : Nat → Name) {d : Nat} {t : OpenTerm}
    (h : t.ClosedAt d) : (OpenTerm.close priv t).ClosedAt d := by
  induction t generalizing d with
  | bound _ => exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | pi _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ _ ihs => exact ihs h

theorem openTerm_closedAt_mono {Hd : Type} {d₁ d₂ : Nat} {t : OpenTermH Hd}
    (hle : d₁ ≤ d₂) (h : t.ClosedAt d₁) : t.ClosedAt d₂ := by
  induction t generalizing d₁ d₂ with
  | bound i => exact Nat.lt_of_lt_of_le h hle
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf hle h.1, iha hle h.2⟩
  | lam _ _ iht ihb => exact ⟨iht hle h.1, ihb (Nat.succ_le_succ hle) h.2⟩
  | pi _ _ iht ihb => exact ⟨iht hle h.1, ihb (Nat.succ_le_succ hle) h.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht hle h.1, ihv hle h.2.1, ihb (Nat.succ_le_succ hle) h.2.2⟩
  | proj _ _ _ ihs => exact ihs hle h

theorem openTerm_closedAt_mapVars {Hd : Type}
    {fb : Nat → Nat → OpenTermH Hd} {ff : Nat → Nat → OpenTermH Hd}
    {t : OpenTermH Hd} {k d₁ d₂ : Nat}
    (hfb : ∀ s i, i < d₁ + s → (fb (k + s) i).ClosedAt (d₂ + s))
    (hff : ∀ s x, (ff (k + s) x).ClosedAt (d₂ + s))
    (ht : t.ClosedAt d₁) : (t.mapVars fb ff k).ClosedAt d₂ := by
  have hgo : ∀ (t : OpenTermH Hd) (s : Nat),
      t.ClosedAt (d₁ + s) → (t.mapVars fb ff (k + s)).ClosedAt (d₂ + s) := by
    intro t; induction t with
    | bound i => intro s hi; exact hfb s i hi
    | free x => intro s _; exact hff s x
    | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
    | app _ _ ihf iha => intro s ⟨h1, h2⟩; exact ⟨ihf s h1, iha s h2⟩
    | lam _ _ iht ihb =>
      intro s ⟨h1, h2⟩
      exact ⟨iht s h1, by simpa only [Nat.add_assoc] using ihb (s + 1) (by simpa only [Nat.add_assoc] using h2)⟩
    | pi _ _ iht ihb =>
      intro s ⟨h1, h2⟩
      exact ⟨iht s h1, by simpa only [Nat.add_assoc] using ihb (s + 1) (by simpa only [Nat.add_assoc] using h2)⟩
    | letE _ _ _ iht ihv ihb =>
      intro s ⟨h1, h2, h3⟩
      exact ⟨iht s h1, ihv s h2,
        by simpa only [Nat.add_assoc] using ihb (s + 1) (by simpa only [Nat.add_assoc] using h3)⟩
    | proj _ _ _ ihs => intro s hs; exact ihs s hs
  simpa using hgo t 0 ht

theorem openTerm_closedAt_shift {Hd : Type} {t : OpenTermH Hd} {n d : Nat}
    (ht : t.ClosedAt d) : (t.shift n).ClosedAt (d + n) := by
  unfold OpenTermH.shift
  apply openTerm_closedAt_mapVars (d₁ := d) (d₂ := d + n)
  · intro s i hi; split
    · change i < d + n + s; omega
    · change i + n < d + n + s; omega
  · intro _ _; trivial
  · exact ht

theorem openTerm_closedAt_substOne {Hd : Type} {t v : OpenTermH Hd} {k d : Nat}
    (ht : t.ClosedAt (d + 1)) (hv : v.ClosedAt 0) (hkd : k ≤ d) :
    (t.substOne v k).ClosedAt d := by
  unfold OpenTermH.substOne
  apply openTerm_closedAt_mapVars (d₁ := d + 1) (d₂ := d)
  · intro s i hi; split
    · change i < d + s; omega
    · split
      · exact openTerm_closedAt_mono (by omega) (openTerm_closedAt_shift hv)
      · change i - 1 < d + s; omega
  · intro _ _; trivial
  · exact ht

theorem openTerm_closedAt_apps {Hd : Type} {d : Nat} {f : OpenTermH Hd} {xs : List (OpenTermH Hd)}
    (hf : f.ClosedAt d) (hxs : ∀ x ∈ xs, x.ClosedAt d) : (f.apps xs).ClosedAt d := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    exact ih ⟨hf, hxs x List.mem_cons_self⟩ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

theorem openTerm_closedAt_spine {Hd : Type} {d : Nat} :
    ∀ {t : OpenTermH Hd}, t.ClosedAt d → t.spine.1.ClosedAt d ∧ ∀ a ∈ t.spine.2, a.ClosedAt d
  | .app f a, ⟨hf, ha⟩ => by
    have ⟨h1, h2⟩ := openTerm_closedAt_spine hf
    refine ⟨h1, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h | h
    · exact h2 x h
    · simp only [List.mem_singleton] at h; subst h; exact ha
  | .bound _, h | .free _, h | .sort _, h | .const _ _, h | .lam _ _, h | .pi _ _, h
  | .letE _ _ _, h | .proj _ _ _, h | .natLit _, h | .strLit _, h =>
    ⟨h, fun _ hx => by cases hx⟩

theorem openTerm_closedAt_substLevels {Hd : Type} {ps : List Name} {us : List ULevel}
    {d : Nat} {t : OpenTermH Hd} (h : t.ClosedAt d) : (t.substLevels ps us).ClosedAt d := by
  induction t generalizing d with
  | bound _ => exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | pi _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ _ ihs => exact ihs h

theorem openTerm_closedAt_lvlMapEq {Hd : Type} {d : Nat} {t₁ t₂ : OpenTermH Hd}
    (heq : OpenTermH.LvlMapEq t₁ t₂) (ht : t₁.ClosedAt d) : t₂.ClosedAt d := by
  induction heq generalizing d with
  | bound => exact ht
  | free | sort _ | const _ | natLit | strLit => trivial
  | app _ _ ihf iha => exact ⟨ihf ht.1, iha ht.2⟩
  | lam _ _ iht ihb => exact ⟨iht ht.1, ihb ht.2⟩
  | pi _ _ iht ihb => exact ⟨iht ht.1, ihb ht.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht ht.1, ihv ht.2.1, ihb ht.2.2⟩
  | proj _ ihs => exact ihs ht

theorem openTerm_closedAt_abstractOne {Hd : Type} {d : Nat} {x : Nat} {t : OpenTermH Hd}
    (ht : t.ClosedAt d) : (t.abstractOne x).ClosedAt (d + 1) := by
  unfold OpenTermH.abstractOne
  apply openTerm_closedAt_mapVars (d₁ := d) (d₂ := d + 1)
  · intro s i hi; change i < d + 1 + s; omega
  · intro s j; split
    · change 0 + s < d + 1 + s; omega
    · trivial
  · exact ht

theorem openTerm_closedAt_bindRaw {Hd : Type} {lambda : Bool} :
    ∀ {bs : List (OpenBinderH Hd)} {body : OpenTermH Hd},
      (∀ b ∈ bs, b.2.ClosedAt 0) → body.ClosedAt 0 →
      (OpenTermH.bindRaw lambda bs body).ClosedAt 0
  | [], _, _, hbody => hbody
  | p :: bs, body, hbs, hbody => by
    have h1 := hbs p List.mem_cons_self
    have h2 := openTerm_closedAt_bindRaw (lambda := lambda)
      (fun b hb => hbs b (List.mem_cons_of_mem _ hb)) hbody
    cases lambda <;> exact ⟨h1, openTerm_closedAt_abstractOne h2⟩

theorem openTerm_closedAt_exposeStep (P : Pred) {x y : OpenTerm}
    (h : ExposeStepT P.rows x y) (hx : x.ClosedAt 0) : y.ClosedAt 0 := by
  have ⟨hhd, hargs⟩ := openTerm_closedAt_spine hx
  rcases h with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
    ⟨n, us, rest, r, v, hints, V', hsp, hrmem, _, hrkind, hrU, hrP, _, hlvl, rfl⟩
  · rw [hsp] at hhd hargs
    exact openTerm_closedAt_apps
      (openTerm_closedAt_substOne hhd.2 (hargs v List.mem_cons_self) (Nat.le_refl 0))
      (fun a ha => hargs a (List.mem_cons_of_mem _ ha))
  · rw [hsp] at hhd hargs
    exact openTerm_closedAt_apps (openTerm_closedAt_substOne hhd.2.2 hhd.2.1 (Nat.le_refl 0)) hargs
  · rw [hsp] at hargs
    obtain ⟨_, _, _, _, _, _, _, _, _, hdef, _, _, _, _⟩ := P.denotes.reads r hrmem
    obtain ⟨v₀, hvD, _, _, _⟩ := hdef v hints hrkind hrU hrP
    have hvCl : v.toOpen.ClosedAt 0 := term_toOpen_closedAt (reads_closedAt hvD)
    exact openTerm_closedAt_apps (openTerm_closedAt_lvlMapEq hlvl (openTerm_closedAt_substLevels hvCl)) hargs

theorem openTerm_closedAt_unannotates {unary binary : List Name}
    {x y : OpenTerm} (h : UnannotatesT unary binary x y) (hx : x.ClosedAt 0) : y.ClosedAt 0 := by
  induction h with
  | done _ => exact hx
  | strip hga _ ih =>
    apply ih
    unfold OpenTerm.gadgetArg at hga
    have ⟨_, hargs⟩ := openTerm_closedAt_spine hx
    split at hga <;> try cases hga
    · rename_i hsp; rw [hsp] at hargs
      split at hga <;> cases hga; exact hargs _ List.mem_cons_self
    · rename_i hsp; rw [hsp] at hargs
      split at hga <;> cases hga; exact hargs _ List.mem_cons_self

theorem openTerm_closedAt_fieldWalk (P : Pred) {Avoid Indep : OpenTerm → Prop}
    {unary binary : List Name} {x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm}
    (hw : FieldWalkT P.rows Avoid Indep unary binary x bs z) :
    x.ClosedAt 0 → (∀ b ∈ bs, b.2.ClosedAt 0) ∧ z.ClosedAt 0 := by
  induction hw with
  | done => intro hx; exact ⟨fun _ h => (by cases h), hx⟩
  | expose hstep _ ih => intro hx; exact ih (openTerm_closedAt_exposeStep P hstep hx)
  | peel hun _ _ _ ih =>
    intro hx
    have ⟨hbs, hz⟩ := ih (openTerm_closedAt_substOne hx.2 trivial (Nat.le_refl 0))
    exact ⟨fun b hb => (List.mem_cons.mp hb).elim (fun h => h ▸ openTerm_closedAt_unannotates hun hx.1) (hbs b), hz⟩

theorem fieldWalk_closedAt (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry)) (c : Fin (ctorsOfT syn.outss j.val))
    (g : Fin (syn.fields j c).length) :
    (∀ a ∈ syn.args j c g, a.2.ClosedAt 0) ∧ (syn.tails j c g).ClosedAt 0 := by
  have hOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c g
  have hFCl : ((syn.fields j c)[g]).2.ClosedAt 0 := hOpen.2.2.2.2.2.2.1 _ (List.getElem_mem g.isLt)
  exact openTerm_closedAt_fieldWalk P hWalk.1 hFCl

theorem openTerm_mentions_bindRaw_false {active : List SessionHead} {lambda : Bool} :
    ∀ {bs : List OpenBinderT} {body : OpenTerm},
      (∀ b ∈ bs, OpenTerm.mentions active b.2 = false) →
      OpenTerm.mentions active body = false →
      OpenTerm.mentions active (OpenTermH.bindRaw lambda bs body) = false := by
  have habst : ∀ (t : OpenTerm) (x d : Nat),
      OpenTerm.mentions active t = false →
      OpenTerm.mentions active (t.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d) = false := by
    intro t; induction t with
    | bound _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _ h; exact h
    | free _ => intro x d _; simp only [OpenTermH.mapVars]; split <;> rfl
    | app _ _ ih1 ih2 =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTerm.mentions, Bool.or_eq_false_iff] at h ⊢
      exact ⟨ih1 x d h.1, ih2 x d h.2⟩
    | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTerm.mentions, Bool.or_eq_false_iff] at h ⊢
      exact ⟨ih1 x d h.1, ih2 x (d + 1) h.2⟩
    | letE _ _ _ ih1 ih2 ih3 =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTerm.mentions, Bool.or_eq_false_iff] at h ⊢
      exact ⟨⟨ih1 x d h.1.1, ih2 x d h.1.2⟩, ih3 x (d + 1) h.2⟩
    | proj _ _ _ ih =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTerm.mentions, Bool.or_eq_false_iff] at h ⊢
      exact ⟨h.1, ih x d h.2⟩
  intro bs; induction bs with
  | nil => intro body _ hb; exact hb
  | cons p bs ih =>
    intro body hbs hb
    have h1 := hbs p List.mem_cons_self
    have h2 := ih (fun b hmem => hbs b (List.mem_cons_of_mem _ hmem)) hb
    cases lambda
    · change OpenTerm.mentions active (p.2.pi ((OpenTermH.bindRaw false bs body).abstractOne p.1)) = false
      simp only [OpenTerm.mentions, h1, Bool.false_or]
      exact habst _ _ 0 h2
    · change OpenTerm.mentions active (p.2.lam ((OpenTermH.bindRaw true bs body).abstractOne p.1)) = false
      simp only [OpenTerm.mentions, h1, Bool.false_or]
      exact habst _ _ 0 h2

theorem openTerm_freeIn_bindRaw_false {y : Nat} {lambda : Bool} :
    ∀ {bs : List OpenBinderT} {body : OpenTerm},
      (∀ b ∈ bs, b.2.freeIn y = false) → body.freeIn y = false →
      (OpenTermH.bindRaw lambda bs body).freeIn y = false := by
  have habst : ∀ (t : OpenTerm) (x d : Nat),
      t.freeIn y = false →
      (t.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d).freeIn y = false := by
    intro t; induction t with
    | bound _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _ h; exact h
    | free z =>
      intro x d h; simp only [OpenTermH.mapVars]; split
      · rfl
      · exact h
    | app _ _ ih1 ih2 =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTermH.freeIn, Bool.or_eq_false_iff] at h ⊢
      exact ⟨ih1 x d h.1, ih2 x d h.2⟩
    | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTermH.freeIn, Bool.or_eq_false_iff] at h ⊢
      exact ⟨ih1 x d h.1, ih2 x (d + 1) h.2⟩
    | letE _ _ _ ih1 ih2 ih3 =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTermH.freeIn, Bool.or_eq_false_iff] at h ⊢
      exact ⟨⟨ih1 x d h.1.1, ih2 x d h.1.2⟩, ih3 x (d + 1) h.2⟩
    | proj _ _ _ ih => intro x d h; exact ih x d h
  intro bs; induction bs with
  | nil => intro body _ hb; exact hb
  | cons p bs ih =>
    intro body hbs hb
    have h1 := hbs p List.mem_cons_self
    have h2 := ih (fun b hmem => hbs b (List.mem_cons_of_mem _ hmem)) hb
    cases lambda
    · change (p.2.pi ((OpenTermH.bindRaw false bs body).abstractOne p.1)).freeIn y = false
      simp only [OpenTermH.freeIn, h1, Bool.false_or]
      exact habst _ _ 0 h2
    · change (p.2.lam ((OpenTermH.bindRaw true bs body).abstractOne p.1)).freeIn y = false
      simp only [OpenTermH.freeIn, h1, Bool.false_or]
      exact habst _ _ 0 h2

theorem openTerm_fieldWalk_avoid_indep {rows₀ : List Row} {Avoid Indep : OpenTerm → Prop}
    {unary binary : List Name} :
    ∀ {x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm},
      FieldWalkT rows₀ Avoid Indep unary binary x bs z →
      ∀ b ∈ bs, Avoid b.2 ∧ Indep b.2
  | _, _, _, .done, _, h => by cases h
  | _, _, _, .expose _ hrest, b, hb => openTerm_fieldWalk_avoid_indep hrest b hb
  | _, _, _, .peel _ hav hind hrest, b, hb =>
    (List.mem_cons.mp hb).elim (fun h => h ▸ ⟨hav, hind⟩) (openTerm_fieldWalk_avoid_indep hrest b)

theorem openTerm_close_freeOK (priv : Nat → Name) {Q : Nat → Prop} {t : OpenTerm}
    (h : ∀ x, t.freeIn x = true → Q x) : (OpenTerm.close priv t).FreeOK Q := by
  induction t with
  | free x => exact h x (by simp [OpenTermH.freeIn])
  | bound _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha =>
    exact ⟨ihf fun x hx => h x (by simp [OpenTermH.freeIn, hx]),
           iha fun x hx => h x (by simp [OpenTermH.freeIn, hx])⟩
  | lam _ _ ihd ihb =>
    exact ⟨ihd fun x hx => h x (by simp [OpenTermH.freeIn, hx]),
           ihb fun x hx => h x (by simp [OpenTermH.freeIn, hx])⟩
  | pi _ _ ihd ihb =>
    exact ⟨ihd fun x hx => h x (by simp [OpenTermH.freeIn, hx]),
           ihb fun x hx => h x (by simp [OpenTermH.freeIn, hx])⟩
  | letE _ _ _ iht ihv ihb =>
    exact ⟨iht fun x hx => h x (by simp [OpenTermH.freeIn, hx]),
           ihv fun x hx => h x (by simp [OpenTermH.freeIn, hx]),
           ihb fun x hx => h x (by simp [OpenTermH.freeIn, hx])⟩
  | proj _ _ _ ihs => exact ihs h

theorem primary_fieldWalk_avoidsPriv_args_tail (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).length) :
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    (∀ a ∈ syn.args j cExp g, a.2.AvoidsPriv bev.priv) ∧
    (syn.tails j cExp g).AvoidsPriv bev.priv := by
  intro j cExp
  have hPnone : ∀ a, P.ρ.coord (bev.priv a) = none := fun a =>
    coord_none_of_not_mem_rows P (bev.priv_fresh a).1
  have hFAv : ((syn.fields j cExp)[g]).2.AvoidsPriv bev.priv :=
    (primary_fields_ret_avoidsPriv P b syn bev hlay s c).1 _ (List.getElem_mem g.isLt)
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp g
  have hgo : ∀ {Avoid Indep : OpenTerm → Prop} {x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm},
      FieldWalkT P.rows Avoid Indep syn.unaryGadgets syn.binaryGadgets x bs z →
      x.AvoidsPriv bev.priv → (∀ a ∈ bs, a.2.AvoidsPriv bev.priv) ∧ z.AvoidsPriv bev.priv := by
    intro Avoid Indep x bs z hw
    induction hw with
    | done => intro hx; exact ⟨fun _ h => (by cases h), hx⟩
    | expose hstep _ ih => intro hx; exact ih (avoidsPriv_exposeStep P hPnone hstep hx)
    | peel hun _ _ _ ih =>
      intro hx
      have ⟨hbs, hz⟩ := ih (avoidsPriv_substOne hx.2 trivial)
      exact ⟨fun a ha => (List.mem_cons.mp ha).elim (fun h => h ▸ avoidsPriv_unannotates hun hx.1) (hbs a), hz⟩
  exact hgo hWalk.1 hFAv

/-! ### 2. `publicIhCoreIdx` is the identity on `blockDecor` -/

theorem list_filter_finRange_strictMono (n : Nat) (p : Fin n → Bool) :
    ∀ {i j : Nat} (hi : i < ((List.finRange n).filter p).length)
      (hj : j < ((List.finRange n).filter p).length),
      i < j → (((List.finRange n).filter p)[i]'hi).val < (((List.finRange n).filter p)[j]'hj).val := by
  have hpw : ((List.finRange n).filter p).Pairwise (fun a b : Fin n => a.val < b.val) := by
    apply List.Pairwise.filter
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [hij]
  intro i j hi hj hij
  exact (List.pairwise_iff_getElem.mp hpw) i j hi hj hij

theorem mergeSort_finRange_id {n : Nat} (key : Fin n → Nat)
    (hmono : ∀ a b : Fin n, a.val < b.val → key a < key b) :
    (List.finRange n).mergeSort (fun f₁ f₂ =>
      key f₁ < key f₂ || (key f₁ == key f₂ && f₁.val ≤ f₂.val)) = List.finRange n := by
  let le : Fin n → Fin n → Bool := fun f₁ f₂ =>
    key f₁ < key f₂ || (key f₁ == key f₂ && f₁.val ≤ f₂.val)
  have hle_iff : ∀ a b : Fin n, le a b = true ↔ a.val ≤ b.val := by
    intro a b
    dsimp only [le]
    by_cases hlt : a.val < b.val
    · have hk := hmono a b hlt
      simp [hk, Nat.le_of_lt hlt]
    · by_cases heq : a.val = b.val
      · have hfeq : a = b := Fin.ext heq; subst hfeq; simp
      · have hgt : b.val < a.val := by omega
        have hk := hmono b a hgt
        have h1 : ¬ (key a < key b) := by omega
        have h3 : ¬ (a.val ≤ b.val) := by omega
        simp [h1, h3]
  have hperm := List.mergeSort_perm (List.finRange n) le
  have hsorted : ((List.finRange n).mergeSort le).Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort (le := le)
      (fun a b c h1 h2 => (hle_iff a c).mpr (Nat.le_trans ((hle_iff a b).mp h1) ((hle_iff b c).mp h2)))
      (fun a b => by
        by_cases h : a.val ≤ b.val
        · exact Bool.or_eq_true_iff.mpr (Or.inl ((hle_iff a b).mpr h))
        · exact Bool.or_eq_true_iff.mpr (Or.inr ((hle_iff b a).mpr (by omega))))
      (List.finRange n)
  have hsorted1 : ((List.finRange n).mergeSort le).Pairwise (fun a b => a.val ≤ b.val) :=
    hsorted.imp fun h => (hle_iff _ _).mp h
  have hsorted2 : (List.finRange n).Pairwise (fun a b => a.val ≤ b.val) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp; omega
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => Fin.ext (Nat.le_antisymm h1 h2)) hsorted1 hsorted2 hperm

theorem publicIhCoreIdx_blockDecor_prim (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (k : Fin ((blockSig P b syn bev).allCtorNIhs (.inl s) c)) :
    publicIhCoreIdx (blockDecor P b syn bev) (.inl s) c k = k := by
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  have hkey : ∀ f : Fin ev.recFields.length,
      (((blockDecor P b syn bev).ctorPerm (.inl s) c).toLean
        ((blockSig P b syn bev).allCtorIhFieldPos (.inl s) c f)).val = ev.recFields[f].val := by
    intro f
    have hge : ¬ (ev.ordFields.length + f.val < ev.ordFields.length) := by omega
    simp [ev, blockDecor, CtorEv.stablePerm, IndSig.allCtorIhFieldPos]
  have hord : publicIhOrder (blockDecor P b syn bev) (.inl s) c =
      List.finRange ((blockSig P b syn bev).allCtorNIhs (.inl s) c) := by
    unfold publicIhOrder
    have hfn : (fun f₁ f₂ : Fin ((blockSig P b syn bev).allCtorNIhs (.inl s) c) =>
        let p₁ := (((blockDecor P b syn bev).ctorPerm (.inl s) c).toLean
          ((blockSig P b syn bev).allCtorIhFieldPos (.inl s) c f₁)).val
        let p₂ := (((blockDecor P b syn bev).ctorPerm (.inl s) c).toLean
          ((blockSig P b syn bev).allCtorIhFieldPos (.inl s) c f₂)).val
        p₁ < p₂ || (p₁ == p₂ && f₁.val ≤ f₂.val)) =
      (fun f₁ f₂ => (ev.recFields[f₁]).val < (ev.recFields[f₂]).val ||
        ((ev.recFields[f₁]).val == (ev.recFields[f₂]).val && f₁.val ≤ f₂.val)) := by
      funext f₁ f₂; simp [hkey]
    rw [hfn]
    exact mergeSort_finRange_id (fun f : Fin ev.recFields.length => (ev.recFields[f]).val)
      (fun f₁ f₂ hlt => list_filter_finRange_strictMono ev.nf ev.isRec f₁.isLt f₂.isLt hlt)
  simp [publicIhCoreIdx, hord]

theorem publicIhCoreIdx_blockDecor_aux (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs (.inr a) c)) :
    publicIhCoreIdx (blockDecor P b syn bev) (.inr a) c k = k := by
  let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
  have hkey : ∀ f : Fin ev.recFields.length,
      (((blockDecor P b syn bev).ctorPerm (.inr a) c).toLean
        ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c f)).val = ev.recFields[f].val := by
    intro f
    have hinv := ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).left_inv
      ((ev.recFields[f]).cast (bev.dims_aux_nf a c))
    simpa [blockDecor, blockSig, IndSig.allCtorIhFieldPos] using congrArg Fin.val hinv
  have hord : publicIhOrder (blockDecor P b syn bev) (.inr a) c =
      List.finRange ((blockSig P b syn bev).allCtorNIhs (.inr a) c) := by
    unfold publicIhOrder
    have hfn : (fun f₁ f₂ : Fin ((blockSig P b syn bev).allCtorNIhs (.inr a) c) =>
        let p₁ := (((blockDecor P b syn bev).ctorPerm (.inr a) c).toLean
          ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c f₁)).val
        let p₂ := (((blockDecor P b syn bev).ctorPerm (.inr a) c).toLean
          ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c f₂)).val
        p₁ < p₂ || (p₁ == p₂ && f₁.val ≤ f₂.val)) =
      (fun f₁ f₂ => (ev.recFields[f₁]).val < (ev.recFields[f₂]).val ||
        ((ev.recFields[f₁]).val == (ev.recFields[f₂]).val && f₁.val ≤ f₂.val)) := by
      funext f₁ f₂; simp [hkey]
    rw [hfn]
    exact mergeSort_finRange_id (fun f : Fin ev.recFields.length => (ev.recFields[f]).val)
      (fun f₁ f₂ hlt => list_filter_finRange_strictMono ev.nf ev.isRec f₁.isLt f₂.isLt hlt)
  simp [publicIhCoreIdx, hord]

/-! ### 3. Auxiliary `RowFieldExchange` (`blockOf_aux_rowFieldExchange`) -/

/-- Target-index identity under `toPubSubst` / `toPosSubst`: substituting `toPubSubst` into
`allTargetIndex` at positional field variables yields `allTargetIndex` at public field variables. -/
theorem allTargetIndex_subst_toPub {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (dec : IndBlockDecor E η) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (k : Fin (ι.allNindices s)) :
    let arity := ι.allCtorArity s c
    let p := dec.ctorPerm s c
    let toPubSubst : Subst ζ ι.nlevels (ι.nparams + arity) (ι.nparams + arity) := fun v =>
      if h : v.val < ι.nparams then .var v
      else .var ⟨ι.nparams + (p.toLean ⟨v.val - ι.nparams, by omega⟩).val,
        by have := (p.toLean ⟨v.val - ι.nparams, by omega⟩).isLt; omega⟩
    let psPub : Fin ι.nparams → Expr ζ ι.nlevels (ι.nparams + arity) := fun q => .var ⟨q.val, by omega⟩
    let fdsPub : Fin (ι.allCtorNfields s c) → Expr ζ ι.nlevels (ι.nparams + arity) := fun f =>
      .var ⟨ι.nparams + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let psPos : Fin ι.nparams → Expr ζ ι.nlevels (ι.nparams + arity) := fun q => .var ⟨q.val, by omega⟩
    let fdsPos : Fin (ι.allCtorNfields s c) → Expr ζ ι.nlevels (ι.nparams + arity) := fun f =>
      .var ⟨ι.nparams + f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩
    (E.allTargetIndex η Level.param psPos s c fdsPos k).subst toPubSubst =
      E.allTargetIndex η Level.param psPub s c fdsPub k := by
  cases s with
  | inl s₀ =>
    simp only [Env.allTargetIndex, Ctor.targetIndex_subst]
    congr 1
    · funext q; simp [q.isLt]
    · funext f; simp [show ¬ (ι.nparams + f.val < ι.nparams) by omega]
  | inr a =>
    simp only [Env.allTargetIndex, Ctor.targetIndex_subst, Inductive.auxParams_subst]
    congr 1
    · funext q; simp
    · funext f; simp [show ¬ (ι.nparams + f.val < ι.nparams) by omega]

theorem allTargetIndex_subst_toPos {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (dec : IndBlockDecor E η) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (k : Fin (ι.allNindices s)) :
    let arity := ι.allCtorArity s c
    let p := dec.ctorPerm s c
    let toPosSubst : Subst ζ ι.nlevels (ι.nparams + arity) (ι.nparams + arity) := fun v =>
      if h : v.val < ι.nparams then .var v
      else .var ⟨ι.nparams + (p.toMeta ⟨v.val - ι.nparams, by omega⟩).val,
        by have := (p.toMeta ⟨v.val - ι.nparams, by omega⟩).isLt; omega⟩
    let psPub : Fin ι.nparams → Expr ζ ι.nlevels (ι.nparams + arity) := fun q => .var ⟨q.val, by omega⟩
    let fdsPub : Fin (ι.allCtorNfields s c) → Expr ζ ι.nlevels (ι.nparams + arity) := fun f =>
      .var ⟨ι.nparams + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let psPos : Fin ι.nparams → Expr ζ ι.nlevels (ι.nparams + arity) := fun q => .var ⟨q.val, by omega⟩
    let fdsPos : Fin (ι.allCtorNfields s c) → Expr ζ ι.nlevels (ι.nparams + arity) := fun f =>
      .var ⟨ι.nparams + f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩
    (E.allTargetIndex η Level.param psPub s c fdsPub k).subst toPosSubst =
      E.allTargetIndex η Level.param psPos s c fdsPos k := by
  intro arity p toPosSubst psPub fdsPub psPos fdsPos
  have hfp : ∀ f : Fin (ι.allCtorNfields s c),
      (fdsPub f).subst toPosSubst = fdsPos f := by
    intro f
    have h1 := p.right_inv ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩
    simp only [fdsPub, fdsPos, Expr.subst, toPosSubst,
      show ¬ (ι.nparams + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val < ι.nparams) by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left]
    exact congrArg Expr.var (Fin.ext (by simp [congrArg Fin.val h1]))
  cases s with
  | inl s₀ =>
    simp only [Env.allTargetIndex, Ctor.targetIndex_subst]
    congr 1
    · funext q; simp [psPub, psPos, toPosSubst, q.isLt]
    · funext f; exact hfp f
  | inr a =>
    simp only [Env.allTargetIndex, Ctor.targetIndex_subst, Inductive.auxParams_subst]
    congr 1
    · funext q; simp [psPub, psPos, toPosSubst]
    · funext f; exact hfp (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1)

/-- Lift a substitution through `Subst.liftN` of `auxParams` in `E₁`. -/
private theorem subst_liftN_auxParams_comm {ζ : Sigs} {ℓ a b arity : Nat}
    (auxP : Fin b → Expr ζ ℓ a) (f : Fin arity → Fin arity) :
    let sub1 : Subst ζ ℓ (b + arity) (b + arity) := fun w =>
      if h : w.val < b then .var w
      else .var ⟨b + (f ⟨w.val - b, by omega⟩).val, by have := (f ⟨w.val - b, by omega⟩).isLt; omega⟩
    let sub2 : Subst ζ ℓ (a + arity) (a + arity) := fun w =>
      if h : w.val < a then .var w
      else .var ⟨a + (f ⟨w.val - a, by omega⟩).val, by have := (f ⟨w.val - a, by omega⟩).isLt; omega⟩
    ∀ w : Var (b + arity),
      (sub1 w).subst (Subst.liftN auxP arity) =
        (Subst.liftN auxP arity w).subst sub2 := by
  intro sub1 sub2 w
  have hca : ∀ (k : Nat) (q : Fin b),
      Subst.liftN auxP k (q.castAdd k) = (auxP q).rename (Fin.castAdd k) := by
    intro k; induction k with
    | zero => intro q; change auxP q = (auxP q).rename Ren.id; exact (Expr.rename_id _).symm
    | succ k ihk =>
      intro q; change (Subst.liftN auxP k).lift (q.castAdd k).castSucc = _
      rw [Subst.lift_castSucc, ihk q]
      simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
      congr 1; funext u; ext; simp [Ren.comp, Ren.wkFrom, show u.val < a + k by omega]
  have hna : ∀ (k : Nat) (j : Fin k),
      Subst.liftN auxP k (Fin.natAdd b j) = .var (Fin.natAdd a j) := by
    intro k; induction k with
    | zero => intro j; exact j.elim0
    | succ k ihk =>
      intro j; cases j using Fin.lastCases with
      | last =>
        change (Subst.liftN auxP k).lift (Fin.natAdd b (Fin.last k)) = _
        rw [show Fin.natAdd b (Fin.last k) = Fin.last (b + k) from Fin.ext (by simp), Subst.lift_last]
        exact congrArg Expr.var (Fin.ext (by simp))
      | cast j =>
        change (Subst.liftN auxP k).lift (Fin.natAdd b j.castSucc) = _
        rw [show Fin.natAdd b j.castSucc = (Fin.natAdd b j).castSucc from Fin.ext (by simp),
          Subst.lift_castSucc, ihk j]
        simp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, (Fin.natAdd a j).isLt, ↓reduceDIte]
        exact congrArg Expr.var (Fin.ext (by simp))
  by_cases hw : w.val < b
  · have hw1 : w = (⟨w.val, hw⟩ : Fin b).castAdd arity := Fin.ext rfl
    simp only [sub1, hw, ↓reduceDIte, Expr.subst]
    rw [hw1, hca arity ⟨w.val, hw⟩, Expr.rename_subst]
    rw [← Expr.subst_id ((auxP ⟨w.val, hw⟩).rename (Fin.castAdd arity)), Expr.rename_subst]
    congr 1; funext u; simp only [Subst.precomp, sub2, Subst.id, Fin.val_castAdd, u.isLt, ↓reduceDIte]
  · have hwLt : w.val - b < arity := by omega
    have hw1 : w = Fin.natAdd b ⟨w.val - b, hwLt⟩ := Fin.ext (by simp; omega)
    have h2 : (⟨b + (f ⟨w.val - b, hwLt⟩).val, by have := (f ⟨w.val - b, hwLt⟩).isLt; omega⟩ : Var (b + arity)) =
        Fin.natAdd b (f ⟨w.val - b, hwLt⟩) := Fin.ext (by simp)
    simp only [sub1, hw, ↓reduceDIte, Expr.subst]
    rw [h2]; conv_rhs => rw [hw1]
    rw [hna arity, hna arity]
    simp only [Expr.subst, sub2, Fin.val_natAdd, show ¬ (a + (w.val - b) < a) by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left]
    exact congrArg Expr.var (Fin.ext (by simp))

/-- **Auxiliary `RowFieldExchange` (`blockOf_aux_rowFieldExchange`):** carries the container's
`RowFieldExchange` along `stepSig`, `e.us`, and `auxParams` into `E₁`. -/
theorem blockOf_aux_rowFieldExchange (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    RowFieldExchange (P.E.snoc (.inductive (blockOf P b syn bev))) .here
      (blockDecor P b syn bev) (.inr a) c := by
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  let dec := blockDecor P b syn bev
  let e := bev.entry a
  let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
  let arity := e.J.allCtorArity (.inl e.sort) c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hK : HeadRuleSet.MapsTo stepSig (.all : HeadRuleSet P.ζ) .all :=
    HeadRuleSet.MapsTo.all_right _ _
  -- Container's `RowFieldExchange` from `P.denotes.reads`:
  have hContLay := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a
  obtain ⟨rC, hrCmem, hrCnm, _, _, _, _, _, _, _, _, _, hrCkind, _⟩ := hContLay
  obtain ⟨_, _, _, _, hrco, _, _, _, _, _, hrf, _, _, _⟩ := P.denotes.reads rC hrCmem
  obtain ⟨ιC, ηC, sC, decC, hrcEq, hdecC, _, _, _, _, _, hrfeC, _, _⟩ :=
    hrf _ _ _ _ _ _ _ _ _ hrCkind
  have hcoE := (bev.reads.2.2.2.2.2.1 a).1
  rw [← hrCnm, hrco] at hcoE
  rw [hrcEq] at hcoE; cases hcoE
  have hdecEq : decC = bev.entryDecor a := by
    have h1 := bev.entryDecor_eq a; rw [hdecC] at h1; cases h1; rfl
  subst hdecEq
  have hrfe := hrfeC c
  -- `pubCtx` and `posCtx` are both `I.params.map stepSig ++ Ctx.substN (auxParams a) arity (...)`!
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  have hPosEq : posFields E₁ .here (.inr a) c =
      Ctx.substN (auxParams P b syn bev a) arity
        (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) := by
    unfold posFields
    rw [aux_allFieldTele_eq_substN_posFields P b syn bev a c]
    have hcastInv : ∀ {n₁ n₂ : Nat} (h : n₁ = n₂)
        (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
        (G.castEnd h).castEnd h.symm = G := by intro _ _ h _; subst h; rfl
    rw [hcastInv, Ctx.map_instL]; rfl
  have hPubEq : dec.srcFields (.inr a) c =
      Ctx.substN (auxParams P b syn bev a) arity
        ((((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us}) := by
    rw [blockDecor_srcFields_inr_eq, Ctx.map_instL]
  have hParamsWF : E₁[I.params.map stepSig] ⊢ ok := by
    have hps : preStep.sigs = stepSig := rfl
    have h1 := (bev.fe.params_wf.map preStep).appendCtxWF .nil
    rw [hps] at h1; simpa [I, blockOf, Tele.nil_append] using h1
  have hAuxPSub : E₁[I.params.map stepSig] ⊢ auxParams P b syn bev a ⊣
      ((P.E.get e.η).block.params.map stepSig){e.us} := by
    have hdSub := entryEv_d_substWF P b syn bev a
    let prePubEnv := axEnvPrefix P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
      b.types.length (Nat.le_refl _)
    have hpsPub : (bev.fe.pubEnv.get (e.η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.params =
        (P.E.get e.η).block.params.map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
      have h := params_map prePubEnv e.η
      rwa [axEnvPrefix_sigs] at h
    intro q
    have hq := (primMap_defeq P b syn bev (hdSub q)).mono (K₂ := .all) (fun _ _ _ => trivial)
    rw [hpsPub] at hq
    have hctx : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length) = I.params.map stepSig := by
      simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
      exact axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params
    have hty : primMap P b syn bev (((((P.E.get e.η).block.params.map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).get q).subst e.d) =
        ((((P.E.get e.η).block.params.map stepSig){e.us}).get q).subst (auxParams P b syn bev a) := by
      rw [primMap, ← axMap_subst]
      congr 1
      rw [← Ctx.map_instL, Ctx.get_map, axMap_of_prefix, ← Ctx.get_map, Ctx.map_instL]
    rw [hctx, hty] at hq
    exact hq
  -- Lift container's `pubCtx`, `posCtx`, `toPubSubst`, `toPosSubst`, and entry `TypeEq` along `stepSig`, `e.us`, `auxParams`:
  have hPubWF_C : TeleWF E₁ (fun _ => True) (((P.E.get e.η).block.params.map stepSig){e.us})
      ((((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us}) := by
    have h1 := ((hrfe.1.map preStep hK).instLevel e.us)
    have hps : preStep.sigs = stepSig := rfl
    rw [hps, Ctx.map_append, Ctx.instL_append] at h1
    exact (teleWF_append_inv0 (ctxWF_to_teleWF h1)).2
  have hPosWF_C : TeleWF E₁ (fun _ => True) (((P.E.get e.η).block.params.map stepSig){e.us})
      (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) := by
    have h1 := ((hrfe.2.1.map preStep hK).instLevel e.us)
    have hps : preStep.sigs = stepSig := rfl
    rw [hps, Ctx.map_append, Ctx.instL_append] at h1
    exact (teleWF_append_inv0 (ctxWF_to_teleWF h1)).2
  have hSubPub : E₁[I.params.map stepSig ++ dec.srcFields (.inr a) c] ⊢
      Subst.liftN (auxParams P b syn bev a) arity ⊣
      ((P.E.get e.η).block.params.map stepSig){e.us} ++
        ((((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us}) := by
    rw [hPubEq]; exact SubstEqR.liftN hPubWF_C hAuxPSub
  have hSubPos : E₁[I.params.map stepSig ++ posFields E₁ .here (.inr a) c] ⊢
      Subst.liftN (auxParams P b syn bev a) arity ⊣
      ((P.E.get e.η).block.params.map stepSig){e.us} ++
        (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) := by
    rw [hPosEq]; exact SubstEqR.liftN hPosWF_C hAuxPSub
  have hPubCtxWF : E₁[(E₁.get .here).block.params ++ dec.srcFields (.inr a) c] ⊢ ok := by
    rw [hParamsEq, hPubEq]
    exact (teleWFR_substN hAuxPSub hPubWF_C).appendCtxWF hParamsWF
  have hPosCtxWF : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c] ⊢ ok := by
    rw [hParamsEq, hPosEq]
    exact (teleWFR_substN hAuxPSub hPosWF_C).appendCtxWF hParamsWF
  -- Helper to lift `TypeEq` between `C_ctx₁` and `C_ctx₂` under `Subst.liftN auxParams`:
  have hArityC : arity = e.J.allCtorArity (.inl e.sort) c := rfl
  let toPubC : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (e.J.nparams + arity) (e.J.nparams + arity) := fun w =>
    if h : w.val < e.J.nparams then .var w
    else .var ⟨e.J.nparams + (perm.toLean ⟨w.val - e.J.nparams, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) w.isLt⟩).val,
      Nat.add_lt_add_left (perm.toLean _).isLt e.J.nparams⟩
  let toPosC : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (e.J.nparams + arity) (e.J.nparams + arity) := fun w =>
    if h : w.val < e.J.nparams then .var w
    else .var ⟨e.J.nparams + (perm.toMeta ⟨w.val - e.J.nparams, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) w.isLt⟩).val,
      Nat.add_lt_add_left (perm.toMeta _).isLt e.J.nparams⟩
  let toPubI : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c)
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c) := fun w =>
    if h : w.val < (blockSig P b syn bev).nparams then .var w
    else .var ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).val,
      by have := ((dec.ctorPerm (.inr a) c).toLean ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).isLt; omega⟩
  let toPosI : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c)
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c) := fun w =>
    if h : w.val < (blockSig P b syn bev).nparams then .var w
    else .var ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toMeta ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).val,
      by have := ((dec.ctorPerm (.inr a) c).toMeta ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).isLt; omega⟩
  have hArityEq : (blockSig P b syn bev).allCtorArity (.inr a) c = arity := rfl
  have hToPubWF : E₁[(E₁.get .here).block.params ++ dec.srcFields (.inr a) c] ⊢
      toPubI ⊣ (E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c := by
    rw [hParamsEq]
    have hToPubC_m : E₁[((P.E.get e.η).block.params.map stepSig){e.us} ++
        ((((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us})] ⊢ toPubC ⊣
        ((P.E.get e.η).block.params.map stepSig){e.us} ++
          (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) := by
      intro w
      have h1 := ((hrfe.2.2.1 w).map preStep hK).instLevel e.us
      have hps : preStep.sigs = stepSig := rfl
      rw [hps, Ctx.map_append, Ctx.instL_append, Expr.map_subst, Expr.instL_subst] at h1
      have hfn : InstLevel.inst e.us (Subst.map stepSig (fun v : Var (e.J.nparams + arity) =>
          if h : v.val < e.J.nparams then (Expr.var v : Expr P.ζ e.J.nlevels (e.J.nparams + arity))
          else Expr.var ⟨e.J.nparams + (perm.toLean ⟨v.val - e.J.nparams, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) v.isLt⟩).val,
            Nat.add_lt_add_left (perm.toLean _).isLt e.J.nparams⟩)) = toPubC := by
        funext v; dsimp only [InstLevel.inst, Subst.map, toPubC]; split <;> rfl
      have hvar : InstLevel.inst e.us (Expr.map stepSig (if h : w.val < e.J.nparams then
          (Expr.var w : Expr P.ζ e.J.nlevels (e.J.nparams + arity))
          else Expr.var ⟨e.J.nparams + (perm.toLean ⟨w.val - e.J.nparams, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) w.isLt⟩).val,
            Nat.add_lt_add_left (perm.toLean _).isLt e.J.nparams⟩)) = toPubC w := by
        dsimp only [toPubC]; split <;> rfl
      have hget : InstLevel.inst e.us (Expr.map stepSig (Ctx.get w ((P.E.get e.η).block.params ++ posFields P.E e.η (.inl e.sort) c))) =
          Ctx.get w (((P.E.get e.η).block.params.map stepSig){e.us} ++ ((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) := by
        rw [← Ctx.get_map, Ctx.get_instL, Ctx.map_append, Ctx.instL_append]
      rw [hfn, hvar, hget] at h1; exact h1
    intro v
    by_cases hv : v.val < bev.fe.np
    · simp only [toPubI, hv, ↓reduceDIte]
      have hgetL : (I.params.map stepSig ++ posFields E₁ .here (.inr a) c).get v =
          ((I.params.map stepSig).get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
        have hv1 : v = (⟨v.val, hv⟩ : Var bev.fe.np).castLE (Nat.le_add_right _ _) := Fin.ext rfl
        conv_lhs => rw [hv1]
        exact ctx_get_append_left _ _ _ _
      have hgetR : (I.params.map stepSig ++ dec.srcFields (.inr a) c).get v =
          ((I.params.map stepSig).get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
        have hv1 : v = (⟨v.val, hv⟩ : Var bev.fe.np).castLE (Nat.le_add_right _ _) := Fin.ext rfl
        conv_lhs => rw [hv1]
        exact ctx_get_append_left _ _ _ _
      have hrenSub : (((I.params.map stepSig).get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _))).subst toPubI =
          ((I.params.map stepSig).get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
        rw [Expr.rename_subst, ← Expr.subst_vars]
        congr 1; funext u; simp [Subst.precomp, toPubI, u.isLt]
      rw [hgetL, hrenSub, ← hgetR]
      exact (hParamsEq ▸ hPubCtxWF).var v
    · have hfLt : v.val - bev.fe.np < arity := by
        have := v.isLt; change v.val < bev.fe.np + arity at this; omega
      let w₀ : Var (e.J.nparams + arity) := ⟨e.J.nparams + (v.val - bev.fe.np), by omega⟩
      have h1 := (hToPubC_m w₀).substitution hSubPub
      have hsubL : (toPubC w₀).subst (Subst.liftN (auxParams P b syn bev a) arity) = toPubI v := by
        have hcomm := subst_liftN_auxParams_comm (auxParams P b syn bev a) perm.toLean w₀
        rw [hcomm]
        have hna : ∀ (k : Nat) (j : Fin k),
            Subst.liftN (auxParams P b syn bev a) k (Fin.natAdd e.J.nparams j) = .var (Fin.natAdd bev.fe.np j) := by
          intro k; induction k with
          | zero => intro j; exact j.elim0
          | succ k ihk =>
            intro j; cases j using Fin.lastCases with
            | last =>
              change (Subst.liftN (auxParams P b syn bev a) k).lift (Fin.natAdd e.J.nparams (Fin.last k)) = _
              rw [show Fin.natAdd e.J.nparams (Fin.last k) = Fin.last (e.J.nparams + k) from Fin.ext (by simp), Subst.lift_last]
              exact congrArg Expr.var (Fin.ext (by simp))
            | cast j =>
              change (Subst.liftN (auxParams P b syn bev a) k).lift (Fin.natAdd e.J.nparams j.castSucc) = _
              rw [show Fin.natAdd e.J.nparams j.castSucc = (Fin.natAdd e.J.nparams j).castSucc from Fin.ext (by simp),
                Subst.lift_castSucc, ihk j]
              simp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, (Fin.natAdd bev.fe.np j).isLt, ↓reduceDIte]
              exact congrArg Expr.var (Fin.ext (by simp))
        have hw1 : w₀ = Fin.natAdd e.J.nparams ⟨v.val - bev.fe.np, hfLt⟩ := Fin.ext (by simp [w₀])
        rw [hw1, hna arity]; simp only [Expr.subst, toPubI, Fin.val_natAdd, hv, ↓reduceDIte,
          show ¬ (bev.fe.np + (v.val - bev.fe.np) < bev.fe.np) by omega, Nat.add_sub_cancel_left]
        rfl
      have hsubR : (((((P.E.get e.η).block.params.map stepSig){e.us} ++
          ((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}).get w₀).subst toPubC).subst
          (Subst.liftN (auxParams P b syn bev a) arity) =
          ((I.params.map stepSig ++ posFields E₁ .here (.inr a) c).get v).subst toPubI := by
        rw [Expr.subst_subst]
        have hvEq : v = ⟨bev.fe.np + (v.val - bev.fe.np), by omega⟩ := Fin.ext (by simp; omega)
        conv_rhs => rw [hvEq, hPosEq]
        rw [ctx_get_substN_right (I.params.map stepSig) _ (auxParams P b syn bev a) _ ⟨v.val - bev.fe.np, hfLt⟩,
          Expr.subst_subst]
        congr 1; funext u
        exact subst_liftN_auxParams_comm (auxParams P b syn bev a) perm.toLean u
      rw [hsubL, hsubR] at h1; exact h1
  have hToPosWF : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c] ⊢
      toPosI ⊣ (E₁.get .here).block.params ++ dec.srcFields (.inr a) c := by
    have ⟨hEx, _⟩ := aux_field_exchange_noRec P b syn bev hlay a c
    have h1 : E₁[I.params.map stepSig ++ E₁.allFieldTele .here Level.param .var (.inr a) c] ⊢
        Ren.toSubst (auxToPosRen (Nat.le_refl arity) (Nat.add_assoc _ _ _).symm perm) ⊣
        I.params.map stepSig ++ dec.srcFields (.inr a) c :=
      fun w => (hEx w).mono (K₂ := .all) (fun _ _ _ => trivial)
    rw [hParamsEq]
    have hcastSub : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁)
        (σ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + arity) n₁),
        (E₁[G] ⊢ σ ⊣ I.params.map stepSig ++ dec.srcFields (.inr a) c) →
        E₁[G.castEnd hn] ⊢ (fun w => (σ w).rename (Fin.cast hn)) ⊣ I.params.map stepSig ++ dec.srcFields (.inr a) c := by
      intro n₁ _ hn _ _ h; subst hn
      have hfid : ∀ x : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁,
          x.rename (Fin.cast (rfl : n₁ = n₁)) = x := fun x => Expr.rename_id x
      simpa only [Tele.castEnd, cast_eq, hfid] using h
    have hG : (I.params.map stepSig ++ E₁.allFieldTele .here Level.param .var (.inr a) c).castEnd (Nat.add_assoc _ _ _) =
        I.params.map stepSig ++ posFields E₁ .here (.inr a) c := by
      unfold posFields
      have hcastApp : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
          (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
          (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
          (G₁ ++ G₂).castEnd hn = G₁ ++ G₂.castEnd hn := by intro _ _ hn _ _; subst hn; rfl
      exact hcastApp _ _ _
    have h2 := hcastSub (Nat.add_assoc _ _ _) _ _ h1
    rw [hG] at h2
    have hfn : (fun w : Var (bev.fe.np + arity) =>
        (Ren.toSubst (auxToPosRen (Nat.le_refl arity) (Nat.add_assoc _ _ _).symm perm) w).rename
          (Fin.cast (Nat.add_assoc _ _ _))) = toPosI := by
      funext w
      dsimp only [Ren.toSubst, auxToPosRen, Perm.invRen, toPosI]
      by_cases hw : w.val < bev.fe.np
      · simp [hw]
      · simp [hw]; rfl
    rwa [hfn] at h2
  have hInv1 : ∀ v : Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c),
      (toPubI v).subst toPosI = .var v := by
    intro v; dsimp only [toPubI, toPosI]
    by_cases hv : v.val < (blockSig P b syn bev).nparams
    · simp [hv]
    · simp only [hv, ↓reduceDIte, Expr.subst,
        show ¬ ((blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨v.val - (blockSig P b syn bev).nparams, by have := v.isLt; omega⟩).val <
          (blockSig P b syn bev).nparams) by omega, Nat.add_sub_cancel_left]
      have h1 := (dec.ctorPerm (.inr a) c).right_inv ⟨v.val - (blockSig P b syn bev).nparams, by have := v.isLt; omega⟩
      exact congrArg Expr.var (Fin.ext (by simp [congrArg Fin.val h1]; dsimp [blockSig] at hv ⊢; omega))
  have hInv2 : ∀ v : Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c),
      (toPosI v).subst toPubI = .var v := by
    intro v; dsimp only [toPubI, toPosI]
    by_cases hv : v.val < (blockSig P b syn bev).nparams
    · simp [hv]
    · simp only [hv, ↓reduceDIte, Expr.subst,
        show ¬ ((blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toMeta ⟨v.val - (blockSig P b syn bev).nparams, by have := v.isLt; omega⟩).val <
          (blockSig P b syn bev).nparams) by omega, Nat.add_sub_cancel_left]
      have h1 := (dec.ctorPerm (.inr a) c).left_inv ⟨v.val - (blockSig P b syn bev).nparams, by have := v.isLt; omega⟩
      exact congrArg Expr.var (Fin.ext (by simp [congrArg Fin.val h1]; dsimp [blockSig] at hv ⊢; omega))
  have hEntry : ∀ f : Fin ((blockSig P b syn bev).allCtorArity (.inr a) c),
      TypeEqR E₁ .all ((E₁.get .here).block.params ++ dec.srcFields (.inr a) c)
        (((E₁.get .here).block.params ++ dec.srcFields (.inr a) c).get
          ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean f).val, by have := ((dec.ctorPerm (.inr a) c).toLean f).isLt; omega⟩)
        ((((E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c).get
          ⟨(blockSig P b syn bev).nparams + f.val, by have := f.isLt; omega⟩).subst toPubI) ∧
      TypeEqR E₁ .all ((E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c)
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c).get
          ⟨(blockSig P b syn bev).nparams + f.val, by have := f.isLt; omega⟩)
        ((((E₁.get .here).block.params ++ dec.srcFields (.inr a) c).get
          ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean f).val, by have := ((dec.ctorPerm (.inr a) c).toLean f).isLt; omega⟩).subst toPosI) := by
    intro f
    have hRev : TypeEqR E₁ .all ((E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c)
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c).get
          ⟨(blockSig P b syn bev).nparams + f.val, by have := f.isLt; omega⟩)
        ((((E₁.get .here).block.params ++ dec.srcFields (.inr a) c).get
          ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean f).val, by have := ((dec.ctorPerm (.inr a) c).toLean f).isLt; omega⟩).subst toPosI) := by
      have ⟨_, hExF⟩ := aux_field_exchange_noRec P b syn bev hlay a c
      have h1 := (hExF f).mono (K₂ := .all) (fun _ _ _ => trivial)
      rw [hParamsEq]
      have hcastTEq : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
          (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁)
          (A B : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁),
          (E₁[G] ⊢ A ≡ B typ) →
          E₁[G.castEnd hn] ⊢ A.rename (Fin.cast hn) ≡ B.rename (Fin.cast hn) typ := by
        intro n₁ _ hn _ _ _ h; subst hn
        have hfid : ∀ x : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁,
            x.rename (Fin.cast (rfl : n₁ = n₁)) = x := fun x => Expr.rename_id x
        simpa only [Tele.castEnd, cast_eq, hfid] using h
      have h2 := hcastTEq (Nat.add_assoc _ _ _) _ _ _ h1
      have hG : (I.params.map stepSig ++ E₁.allFieldTele .here Level.param .var (.inr a) c).castEnd (Nat.add_assoc _ _ _) =
          I.params.map stepSig ++ posFields E₁ .here (.inr a) c := by
        unfold posFields
        have hcastApp : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
            (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
            (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
            (G₁ ++ G₂).castEnd hn = G₁ ++ G₂.castEnd hn := by intro _ _ hn _ _; subst hn; rfl
        exact hcastApp _ _ _
      have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
          (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁)
          (v : Var n₁),
          (G.get v).rename (Fin.cast hn) = Ctx.get (v.cast hn) (G.castEnd hn) := by
        intro n₁ _ hn _ _; subst hn
        have hfid : Fin.cast (rfl : n₁ = n₁) = Ren.id := rfl
        rw [hfid, Expr.rename_id]; rfl
      rw [hgetCast, hG, Expr.rename_rename, ← Expr.subst_vars] at h2
      have hfn2 : (fun w : Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c) =>
          (Expr.var (Ren.comp (Fin.cast (Nat.add_assoc _ _ _))
            (auxToPosRen (Nat.le_refl arity) (Nat.add_assoc _ _ _).symm perm) w) :
            Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
              ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c))) = toPosI := by
        funext w; dsimp only [Ren.comp, auxToPosRen, Perm.invRen, toPosI]
        by_cases hw : w.val < bev.fe.np
        · simp [hw, blockSig]
        · simp only [hw, ↓reduceDIte, blockSig, dec, blockDecor, perm]
          exact congrArg Expr.var (Fin.ext (by simp [hw, e]))
      rw [hfn2] at h2
      exact h2
    refine ⟨?_, hRev⟩
    have hFwd := (hRev.substitution hToPubWF).symm
    rw [Expr.subst_subst] at hFwd
    have hCompId : Subst.comp toPosI toPubI = Subst.id := funext fun v => hInv2 v
    rw [hCompId, Expr.subst_id] at hFwd
    exact hFwd
  have hTarget : ∀ k : Fin ((blockSig P b syn bev).allNindices (.inr a)),
      (∃ tyPub, E₁[(E₁.get .here).block.params ++ dec.srcFields (.inr a) c] ⊢
        E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inr a) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩).val,
            by have := ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩).isLt; omega⟩) k ≡
        (E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inr a) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, by dsimp [IndSig.allCtorArity]; omega⟩) k).subst toPubI : tyPub) ∧
      (∃ tyPos, E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c] ⊢
        E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inr a) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, by dsimp [IndSig.allCtorArity]; omega⟩) k ≡
        (E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inr a) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩).val,
            by have := ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩).isLt; omega⟩) k).subst toPosI : tyPos) := by
    intro k
    have hPosTarget : ∃ tyPos, E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c] ⊢
        E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inr a) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, by dsimp [IndSig.allCtorArity]; omega⟩) k : tyPos := by
      -- From `hrfe.2.2.2.2.2.2.2.1` lifted along `stepSig`, `e.us`, and `hSubPos`!
      obtain ⟨_, ⟨tyC, htyC⟩⟩ := hrfe.2.2.2.2.2.2.2.1 (k.cast e.nidx_eq.symm)
      have h1 := (htyC.left.map preStep hK).instLevel e.us
      have hps : preStep.sigs = stepSig := rfl
      rw [hps, Ctx.map_append, Ctx.instL_append] at h1
      have h1 := h1.substitution hSubPos
      refine ⟨((tyC.map stepSig){e.us}).subst (Subst.liftN (auxParams P b syn bev a) arity), ?_⟩
      -- Note `allTargetIndex (.inr a) c` at `psPos`, `fdsPos` is `(allTargetIndex e.η (.inl e.sort) c).map stepSig {e.us} .subst (Subst.liftN auxParams)`:
      rw [hParamsEq]
      have hEq : (((P.E.allTargetIndex e.η Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩) (.inl e.sort) c
            (fun f => .var ⟨e.J.nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)) _⟩) (k.cast e.nidx_eq.symm)).map stepSig){e.us}).subst
            (Subst.liftN (auxParams P b syn bev a) arity) =
          E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩) (.inr a) c
            (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)) _⟩) k := by
        simp only [Env.allTargetIndex, Ctor.targetIndex, Expr.map_subst, Expr.instL_subst,
          Expr.subst_subst, Expr.map_instL, Expr.instL_instL]
        have hblk : (E₁.get (.there e.η)).block = (P.E.get e.η).block.map stepSig :=
          block_map preStep e.η
        have hti : (((E₁.get ((E₁.get .here).block.auxSorts a).head).block.ctors
              ((E₁.get .here).block.auxSorts a).sort
              (c.cast ((E₁.get .here).block.auxSorts a).nctors_eq.symm)).targetIndices
              (k.cast ((E₁.get .here).block.auxSorts a).nindices_eq.symm)) =
            (((P.E.get e.η).block.ctors e.sort c).targetIndices (k.cast e.nidx_eq.symm)).map stepSig := by
          change (((E₁.get (.there e.η)).block.ctors e.sort (c.cast rfl)).targetIndices (k.cast e.nidx_eq.symm)) = _
          rw [hblk]; rfl
        rw [hti]
        have hlsEq : InstLevel.inst e.us (Level.param : Fin e.J.nlevels → Level e.J.nlevels) =
            (E₁.get .here).block.auxLevels a Level.param := by
          funext j; change e.us j = (e.us j){Level.param}; exact (Level.inst_id _).symm
        rw [hlsEq]
        congr 1; funext v; cases v using Fin.addCases with
        | left q =>
          simp only [Subst.comp, InstLevel.inst, Subst.map, Fin.append_left, Expr.map, Expr.instL,
            Expr.subst]
          have hca : ∀ (m : Nat) (q : Fin e.J.nparams),
              Subst.liftN (auxParams P b syn bev a) m (q.castAdd m) =
                (auxParams P b syn bev a q).rename (Fin.castAdd m) := by
            intro m; induction m with
            | zero => intro q; change auxParams P b syn bev a q = (auxParams P b syn bev a q).rename Ren.id; exact (Expr.rename_id _).symm
            | succ m ihm =>
              intro q; change (Subst.liftN (auxParams P b syn bev a) m).lift (q.castAdd m).castSucc = _
              rw [Subst.lift_castSucc, ihm q]
              simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
              congr 1; funext u; ext; simp [Ren.comp, Ren.wkFrom, show u.val < bev.fe.np + m by omega]
          have hqCast : (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ : Var (e.J.nparams + arity)) = q.castAdd arity := Fin.ext rfl
          rw [hqCast, hca arity q, ← Expr.subst_vars]
          erw [Fin.append_left]
          have haux : (((E₁.get .here).block.auxSorts a).params q).instSelf .here = auxParams P b syn bev a q :=
            expr_instSelf_liftSelf_here (auxParams P b syn bev a q)
          simp only [Inductive.auxParams, haux, Expr.instL_param]; rfl
        | right f =>
          simp only [Subst.comp, InstLevel.inst, Subst.map, Fin.append_right, Expr.map, Expr.instL, Expr.subst]
          have hna : ∀ (m : Nat) (j : Fin m),
              Subst.liftN (auxParams P b syn bev a) m (Fin.natAdd e.J.nparams j) = .var (Fin.natAdd bev.fe.np j) := by
            intro m; induction m with
            | zero => intro j; exact j.elim0
            | succ m ihm =>
              intro j; cases j using Fin.lastCases with
              | last =>
                change (Subst.liftN (auxParams P b syn bev a) m).lift (Fin.natAdd e.J.nparams (Fin.last m)) = _
                rw [show Fin.natAdd e.J.nparams (Fin.last m) = Fin.last (e.J.nparams + m) from Fin.ext (by simp), Subst.lift_last]
                exact congrArg Expr.var (Fin.ext (by simp))
              | cast j =>
                change (Subst.liftN (auxParams P b syn bev a) m).lift (Fin.natAdd e.J.nparams j.castSucc) = _
                rw [show Fin.natAdd e.J.nparams j.castSucc = (Fin.natAdd e.J.nparams j).castSucc from Fin.ext (by simp),
                  Subst.lift_castSucc, ihm j]
                simp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, (Fin.natAdd bev.fe.np j).isLt, ↓reduceDIte]
                exact congrArg Expr.var (Fin.ext (by simp))
          have hfCast : (⟨e.J.nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)) _⟩ : Var (e.J.nparams + arity)) =
              Fin.natAdd e.J.nparams ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩ := Fin.ext (by simp)
          rw [hfCast, hna arity]
          change Expr.var (Fin.natAdd bev.fe.np _) =
            Fin.append _ (fun f => Expr.var ⟨bev.fe.np + f.val, _⟩) (Fin.natAdd _ f)
          rw [Fin.append_right]; exact congrArg Expr.var (Fin.ext (by simp))
      rwa [hEq] at h1
    obtain ⟨tyPos, htyPos⟩ := hPosTarget
    refine ⟨⟨tyPos.subst toPubI, ?_⟩, ⟨tyPos, ?_⟩⟩
    · have hsub := htyPos.substitution hToPubWF
      have hEq := allTargetIndex_subst_toPub dec (.inr a) c k
      exact hEq ▸ hsub
    · have hEq := allTargetIndex_subst_toPos dec (.inr a) c k
      exact hEq ▸ htyPos
  refine ⟨hPubCtxWF, hPosCtxWF, hToPubWF, hToPosWF, hInv1, hInv2, hEntry, hTarget, ?_, ?_⟩
  · intro q
    exact (hEntry ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c (publicIhCoreIdx dec (.inr a) c q))).1
  · intro q₁ q₂ hlt
    rw [publicIhCoreIdx_blockDecor_aux, publicIhCoreIdx_blockDecor_aux]
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    have hkey : ∀ f : Fin ev.recFields.length,
        (((blockDecor P b syn bev).ctorPerm (.inr a) c).toLean ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c f)).val =
          ev.recFields[f].val := fun f => by
      have hinv := ((bev.entryDecor a).ctorPerm (.inl e.sort) c).left_inv
        ((ev.recFields[f]).cast (bev.dims_aux_nf a c))
      simpa [blockDecor, blockSig, IndSig.allCtorIhFieldPos] using congrArg Fin.val hinv
    change (((blockDecor P b syn bev).ctorPerm (.inr a) c).toLean ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c q₁)).val <
      (((blockDecor P b syn bev).ctorPerm (.inr a) c).toLean ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c q₂)).val
    dsimp only; rw [hkey q₁, hkey q₂]
    exact list_filter_finRange_strictMono ev.nf ev.isRec q₁.isLt q₂.isLt hlt

/-! ### 4. Primary `RowFieldExchange` (`blockOf_primary_rowFieldExchange`) -/

private theorem ordBefore_lt_of_lt {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (m : Nat) (g : Fin ev.nf) (hg : g.val < m) (hord : ev.isRec g = false) :
    (ev.ordBefore g.val).length < (ev.ordBefore m).length := by
  have hs := ev.ordBefore_succ g
  have h1 : (ev.ordBefore (g.val + 1)).length = (ev.ordBefore g.val).length + 1 := by
    rw [hs]; simp [hord]
  have hmono : ∀ a b, a ≤ b → (ev.ordBefore a).length ≤ (ev.ordBefore b).length := by
    intro a b hab
    have hEq : ev.ordBefore a = (ev.ordBefore b).filter (fun i => decide (i.val < a)) := by
      simp only [CtorEv.ordBefore, List.filter_filter]
      congr 1; funext x
      by_cases h1 : x.val < a <;> by_cases h2 : x.val < b <;> by_cases hr : ev.isRec x <;>
        (simp_all; try omega)
    rw [hEq]; exact List.length_filter_le _ _
  have h2 := hmono (g.val + 1) m hg
  omega

private theorem ordBefore_getElem_eq_ordFields {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (m : Nat) (f : Nat) (hf : f < (ev.ordBefore m).length) :
    (ev.ordFields[f]'(Nat.lt_of_lt_of_le hf (ev.ordBefore_le_ordFields m))) = (ev.ordBefore m)[f]'hf ∧
    ((ev.ordBefore m)[f]'hf).val < m := by
  have hmem : (ev.ordBefore m)[f]'hf ∈ ev.ordBefore m := List.getElem_mem hf
  have hmemF := List.mem_filter.mp hmem
  have hlt : ((ev.ordBefore m)[f]'hf).val < m := by
    have := (Bool.and_eq_true _ _).mp hmemF.2
    exact decide_eq_true_eq.mp this.1
  have hord : ev.isRec ((ev.ordBefore m)[f]'hf) = false := by
    have := (Bool.and_eq_true _ _).mp hmemF.2
    simpa using this.2
  -- Show `(ev.ordBefore m)[f] = ev.ordFields[f]` because `ev.ordBefore m` is a prefix of `ev.ordFields`:
  have hsplit : ev.ordFields = ev.ordBefore m ++
      (List.finRange ev.nf).filter (fun g => decide (m ≤ g.val) && !ev.isRec g) := by
    have hgen : ∀ (l : List (Fin ev.nf)),
        (∀ i₁ i₂ (hi1 : i₁ < l.length) (hi2 : i₂ < l.length), i₁ < i₂ → (l[i₁]'hi1).val < (l[i₂]'hi2).val) →
        l.filter (fun g => !ev.isRec g) =
          l.filter (fun g => decide (g.val < m) && !ev.isRec g) ++
          l.filter (fun g => decide (m ≤ g.val) && !ev.isRec g) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hmono
        have hmono' : ∀ i₁ i₂ (hi1 : i₁ < xs.length) (hi2 : i₂ < xs.length),
            i₁ < i₂ → (xs[i₁]'hi1).val < (xs[i₂]'hi2).val := fun i₁ i₂ hi1 hi2 hij => by
          simpa using hmono (i₁ + 1) (i₂ + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2) (Nat.succ_lt_succ hij)
        by_cases hx : x.val < m
        · cases hr : ev.isRec x <;> simp [hx, hr, Nat.not_le_of_lt hx, ih hmono']
        · have hxge : m ≤ x.val := Nat.le_of_not_lt hx
          have hall : ∀ y ∈ xs, m ≤ y.val := by
            intro y hy; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
            have := hmono 0 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk) (Nat.zero_lt_succ k)
            simp at this; omega
          have hnil : xs.filter (fun g => decide (g.val < m) && !ev.isRec g) = [] := by
            rw [List.filter_eq_nil_iff]; intro y hy; simp [Nat.not_lt_of_ge (hall y hy)]
          have hright : xs.filter (fun g => decide (m ≤ g.val) && !ev.isRec g) = xs.filter (fun g => !ev.isRec g) :=
            List.filter_congr fun y hy => by simp [hall y hy]
          cases hr : ev.isRec x <;> simp [hx, hxge, hr, hnil, hright]
    exact hgen (List.finRange ev.nf) (fun i₁ i₂ hi1 hi2 hij => by simp [hij])
  have heq : ev.ordFields[f]'(Nat.lt_of_lt_of_le hf (ev.ordBefore_le_ordFields m)) = (ev.ordBefore m)[f]'hf := by
    have h1 : (ev.ordBefore m ++ (List.finRange ev.nf).filter (fun g => decide (m ≤ g.val) && !ev.isRec g))[f]'(by rw [← hsplit]; exact Nat.lt_of_lt_of_le hf (ev.ordBefore_le_ordFields m)) =
        (ev.ordBefore m)[f]'hf := List.getElem_append_left hf
    simpa only [hsplit] using h1
  exact ⟨heq, hlt⟩

/-- Free-variable map for collapsed ordinary contexts matching `localMapT xs (np + m + k)`. -/
def ordLocalMap {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat} {fe : FormerEv E₀ ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j) (m : Nat) (_hm : m ≤ ev.nf) (k : Nat)
    (xs : List Nat) (x : Nat) : Option (Var (fe.np + (ev.ordBefore m).length + k)) :=
  match xs.idxOf? x with
  | none => none
  | some idx =>
    if h1 : idx < fe.np then some ⟨idx, by omega⟩
    else if h2 : idx < fe.np + m then
      let g' : Fin ev.nf := ⟨idx - fe.np, by omega⟩
      if hord : ev.isRec g' = false then
        some ⟨fe.np + (ev.ordBefore g'.val).length, by
          have := ordBefore_lt_of_lt ev m g' (by dsimp [g']; omega) hord; omega⟩
      else none
    else if h3 : idx < fe.np + m + k then
      some ⟨fe.np + (ev.ordBefore m).length + (idx - (fe.np + m)), by omega⟩
    else none

/-- Prefix substitution from `ordCtx P ev m hm` into `stageCtx↾m` (`bev.fe.np + m`). -/
def toPubPrefix {ζ : Sigs} {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (m : Nat) (_hm : m ≤ ev.nf) :
    Subst ζ ℓ (fe.np + (ev.ordBefore m).length) (fe.np + m) :=
  fun v =>
    if hv : v.val < fe.np then .var ⟨v.val, by omega⟩
    else
      let f := v.val - fe.np
      have hf : f < (ev.ordBefore m).length := by omega
      .var ⟨fe.np + ((ev.ordBefore m)[f]'hf).val, by
        have := (ordBefore_getElem_eq_ordFields ev m f hf).2; omega⟩

private theorem subst_liftN_var_ge {ζ : Sigs} {ℓ a b : Nat} (σ : Subst ζ ℓ a b) :
    ∀ (k : Nat) (i : Fin k),
      σ.liftN k (Fin.natAdd a i) = .var (Fin.natAdd b i)
  | 0, i => i.elim0
  | k + 1, i => by
    cases i using Fin.lastCases with
    | last =>
      change (σ.liftN k).lift (Fin.natAdd a (Fin.last k)) = _
      rw [show Fin.natAdd a (Fin.last k) = Fin.last (a + k) from Fin.ext (by simp), Subst.lift_last]
      exact congrArg Expr.var (Fin.ext (by simp))
    | cast i =>
      change (σ.liftN k).lift (Fin.natAdd a i.castSucc) = _
      rw [show Fin.natAdd a i.castSucc = (Fin.natAdd a i).castSucc from Fin.ext (by simp),
        Subst.lift_castSucc, subst_liftN_var_ge σ k i]
      simp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, (Fin.natAdd b i).isLt, ↓reduceDIte]
      exact congrArg Expr.var (Fin.ext (by simp))

private theorem subst_liftN_castAdd {ζ : Sigs} {ℓ a b : Nat} (σ : Subst ζ ℓ a b) :
    ∀ (k : Nat) (v : Var a),
      σ.liftN k (v.castAdd k) = (σ v).rename (Fin.castAdd k)
  | 0, v => by change σ v = (σ v).rename Ren.id; exact (Expr.rename_id _).symm
  | k + 1, v => by
    change (σ.liftN k).lift (v.castAdd k).castSucc = _
    rw [Subst.lift_castSucc, subst_liftN_castAdd σ k v]
    simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
    congr 1; funext u; ext; simp [Ren.comp, Ren.wkFrom, show u.val < b + k by omega]

theorem ordLocalMap_spec (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {j : Fin (b.types.length + syn.registry.length)} {cExp : Fin (ctorsOfT syn.outss j.val)}
    (m : Nat) (hm : m ≤ (bev.ctor j cExp).nf)
    (k : Nat) (extra : List Nat) (t : OpenTerm)
    (_hNd : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst ++ extra).Nodup)
    (hIndep : ∀ y ∈ recIdsBeforeT (syn.fields j cExp) (syn.exits j cExp) m, t.freeIn y = false) :
    let ev := bev.ctor j cExp
    let xs := syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst ++ extra
    (OpenTerm.close bev.priv t).FreeOK (fun x =>
      ∀ v₁, localMapT xs (bev.fe.np + m + k) x = some v₁ →
        ∃ v₂, ordLocalMap ev m hm k xs x = some v₂ ∧
          (collapseSubst P ev m hm).liftN k v₁ = .var v₂) ∧
    (∀ x v₁ v₂, localMapT xs (bev.fe.np + m + k) x = some v₁ →
      ordLocalMap ev m hm k xs x = some v₂ →
      (Expr.var v₁ : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + m + k)) =
        (toPubPrefix ev m hm).liftN k v₂) := by
  intro ev xs
  have hnp : (syn.P.map Prod.fst).length = bev.fe.np := by
    have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp [h1, bev.np_eq]
  have hmlen : ((syn.fields j cExp).take m).length = m := by
    have h1 := bev.dims_ctor j cExp; simp; rw [← h1]; exact hm
  have hExitMatch : ∀ (g' : Fin ev.nf),
      ev.isRec g' = true →
      ∃ t' idx', syn.exits j cExp ⟨g'.val, by rw [← bev.dims_ctor]; exact g'.isLt⟩ = .recursive t' idx' := by
    intro g' hrec
    have hex := bev.reads.2.2.1 j cExp ⟨g'.val, by rw [← bev.dims_ctor]; exact g'.isLt⟩
    dsimp only at hex
    cases hs : syn.exits j cExp ⟨g'.val, by rw [← bev.dims_ctor]; exact g'.isLt⟩ with
    | ordinary =>
      rw [hs] at hex
      cases he : ev.exit g' with
      | ordinary _ _ => simp [CtorEv.isRec, he] at hrec
      | recursive _ _ _ _ _ _ => simp [ev, he] at hex
    | recursive t' idx' => exact ⟨t', idx', rfl⟩
  refine ⟨openTerm_close_freeOK bev.priv ?_, ?_⟩
  · intro x hfx v₁ hloc
    unfold localMapT at hloc
    cases hidx : xs.idxOf? x with
    | none => rw [hidx] at hloc; cases hloc
    | some idx =>
      simp only [hidx] at hloc
      split at hloc
      · next hlt =>
        cases hloc
        by_cases h1 : idx < bev.fe.np
        · refine ⟨⟨idx, by omega⟩, by simp [ordLocalMap, hidx, h1], ?_⟩
          have hv1 : (⟨idx, hlt⟩ : Var (bev.fe.np + m + k)) = (⟨idx, by omega⟩ : Var (bev.fe.np + m)).castAdd k := Fin.ext rfl
          rw [hv1, subst_liftN_castAdd, collapseSubst_param P ev m hm ⟨idx, h1⟩]
          rfl
        · by_cases h2 : idx < bev.fe.np + m
          · let g' : Fin ev.nf := ⟨idx - bev.fe.np, by dsimp [ev]; omega⟩
            have hord : ev.isRec g' = false := by
              by_contra hne
              have hrec : ev.isRec g' = true := Bool.eq_true_of_not_eq_false hne
              obtain ⟨t', idx', hex⟩ := hExitMatch g' hrec
              -- Show `x ∈ recIdsBeforeT ... m`:
              have hltXs : idx < xs.length := (List.idxOf?_eq_some_iff.mp hidx).1
              have hxEq : xs[idx]'hltXs = x := (List.idxOf?_eq_some_iff.mp hidx).2.1
              have hg'Lt : g'.val < (syn.fields j cExp).length := by rw [← bev.dims_ctor]; exact g'.isLt
              have hxsGet : xs[idx]'hltXs = ((syn.fields j cExp)[g'.val]'hg'Lt).1 := by
                have hlen1 : idx < (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst).length := by
                  simp only [List.length_append, List.length_map, hnp, hmlen]; omega
                dsimp only [xs]
                rw [List.getElem_append_left hlen1, List.getElem_append_right (by omega)]
                simp [hnp, g']
              have hxF : x = ((syn.fields j cExp)[g'.val]'hg'Lt).1 := by rw [← hxEq, hxsGet]
              have hxMem : x ∈ recIdsBeforeT (syn.fields j cExp) (syn.exits j cExp) m := by
                unfold recIdsBeforeT
                rw [List.mem_filterMap]
                refine ⟨⟨g'.val, hg'Lt⟩, List.mem_finRange _, ?_⟩
                have hg'm : g'.val < m := by dsimp [g']; omega
                simp [hg'm, hex, hxF]
              have hfFalse := hIndep x hxMem
              rw [hfx] at hfFalse; cases hfFalse
            refine ⟨⟨bev.fe.np + (ev.ordBefore g'.val).length, by
              have := ordBefore_lt_of_lt ev m g' (by dsimp [g']; omega) hord; omega⟩,
              by simp [ordLocalMap, hidx, h1, h2, g', hord], ?_⟩
            have hv1 : (⟨idx, hlt⟩ : Var (bev.fe.np + m + k)) =
                (⟨bev.fe.np + g'.val, by dsimp [g']; omega⟩ : Var (bev.fe.np + m)).castAdd k :=
              Fin.ext (by dsimp [g']; omega)
            rw [hv1, subst_liftN_castAdd, collapseSubst_ordField P ev m hm g' (by dsimp [g']; omega) hord]
            rfl
          · refine ⟨⟨bev.fe.np + (ev.ordBefore m).length + (idx - (bev.fe.np + m)), by omega⟩,
              by simp [ordLocalMap, hidx, h1, h2, hlt], ?_⟩
            have hv1 : (⟨idx, hlt⟩ : Var (bev.fe.np + m + k)) =
                Fin.natAdd (bev.fe.np + m) ⟨idx - (bev.fe.np + m), by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hv1, subst_liftN_var_ge]; rfl
      · cases hloc
  · intro x v₁ v₂ hloc hord
    unfold localMapT at hloc; unfold ordLocalMap at hord
    cases hidx : xs.idxOf? x with
    | none => rw [hidx] at hloc; cases hloc
    | some idx =>
      simp only [hidx] at hloc hord
      split at hloc
      · next hlt =>
        cases hloc
        by_cases h1 : idx < bev.fe.np
        · simp only [h1, ↓reduceDIte, Option.some.injEq] at hord
          subst hord
          have hv2 : (⟨idx, by omega⟩ : Var (bev.fe.np + (ev.ordBefore m).length + k)) =
              (⟨idx, by omega⟩ : Var (bev.fe.np + (ev.ordBefore m).length)).castAdd k := Fin.ext rfl
          rw [hv2, subst_liftN_castAdd]
          simp [toPubPrefix, h1]
        · by_cases h2 : idx < bev.fe.np + m
          · let g' : Fin ev.nf := ⟨idx - bev.fe.np, by dsimp [ev]; omega⟩
            simp only [h1, h2, ↓reduceDIte] at hord
            split at hord
            · next hord' =>
              cases hord
              have hltOrd := ordBefore_lt_of_lt ev m g' (by dsimp [g']; omega) hord'
              have hv2 : (⟨bev.fe.np + (ev.ordBefore g'.val).length, by omega⟩ :
                  Var (bev.fe.np + (ev.ordBefore m).length + k)) =
                  (⟨bev.fe.np + (ev.ordBefore g'.val).length, by omega⟩ :
                    Var (bev.fe.np + (ev.ordBefore m).length)).castAdd k := Fin.ext rfl
              rw [hv2, subst_liftN_castAdd]
              simp only [toPubPrefix, show ¬ (bev.fe.np + (ev.ordBefore g'.val).length < bev.fe.np) by omega,
                ↓reduceDIte, Nat.add_sub_cancel_left]
              have hget := (ordBefore_getElem_eq_ordFields ev m (ev.ordBefore g'.val).length hltOrd).1
              have hget2 := ev.ordFields_get_ordBefore g' hord'
              have hval : ((ev.ordBefore m)[(ev.ordBefore g'.val).length]'hltOrd).val = g'.val := by
                rw [← hget]; exact congrArg Fin.val hget2
              exact congrArg Expr.var (Fin.ext (by simp [hval, g']; omega))
            · cases hord
          · simp only [h1, h2, hlt, ↓reduceDIte, Option.some.injEq] at hord
            subst hord
            have hv2 : (⟨bev.fe.np + (ev.ordBefore m).length + (idx - (bev.fe.np + m)), by omega⟩ :
                Var (bev.fe.np + (ev.ordBefore m).length + k)) =
                Fin.natAdd (bev.fe.np + (ev.ordBefore m).length) ⟨idx - (bev.fe.np + m), by omega⟩ :=
              Fin.ext (by simp)
            rw [hv2, subst_liftN_var_ge]
            exact congrArg Expr.var (Fin.ext (by simp; omega))
      · cases hloc

/-- Helper: `CtxEquiv` of prefix `teleTake` from full `CtxEquiv`. -/
private theorem ctxEquiv_teleTake {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {G : Ctx ζ ℓ 0 a} {Φ₁ Φ₂ : Ctx ζ ℓ a (a + n)}
    (hEq : CtxEquiv E (G ++ Φ₁) (G ++ Φ₂)) :
    ∀ (m : Nat) (hm : m ≤ n), CtxEquiv E (G ++ teleTake Φ₁ m hm) (G ++ teleTake Φ₂ m hm) := by
  have hprefix : ∀ {b : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 b} (k : Nat) (hk : k ≤ b),
      CtxEquiv E Γ₁ Γ₂ → CtxEquiv E (Tele.split (Nat.zero_le _) (b - k) (Γ₁.castEnd (by omega : b = k + (b - k)))).1
        (Tele.split (Nat.zero_le _) (b - k) (Γ₂.castEnd (by omega : b = k + (b - k)))).1 := by
    intro b Γ₁ Γ₂ k hk h
    have hsplit : ∀ (d : Nat) {c : Nat} {A₁ A₂ : Ctx ζ ℓ 0 (c + d)},
        CtxEquiv E A₁ A₂ → CtxEquiv E (Tele.split (Nat.zero_le _) d A₁).1 (Tele.split (Nat.zero_le _) d A₂).1 := by
      intro d; induction d with
      | zero => intro c A₁ A₂ hA; exact hA
      | succ d ihd =>
        intro c A₁ A₂ hA
        cases A₁ with | snoc A₁' t₁ =>
        cases A₂ with | snoc A₂' t₂ =>
        cases hA with | snoc h' _ =>
        exact ihd h'
    have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) {A₁ A₂ : Ctx ζ ℓ 0 n₁},
        CtxEquiv E A₁ A₂ → CtxEquiv E (A₁.castEnd hn) (A₂.castEnd hn) := by
      intro _ _ hn _ _ hA; subst hn; exact hA
    exact hsplit (b - k) (hcast (by omega) h)
  intro m hm
  have h1 := hprefix (a + m) (by omega) hEq
  have hSplitApp : ∀ (Φ : Ctx ζ ℓ a (a + n)),
      (Tele.split (Nat.zero_le _) (a + n - (a + m)) ((G ++ Φ).castEnd (by omega))).1 =
        G ++ teleTake Φ m hm := by
    intro Φ
    unfold teleTake
    have hsub : a + n - (a + m) = n - m := by omega
    have hgen : ∀ (d : Nat) (h1 : a + n = a + m + d) (h2 : a + n = a + m + d),
        (Tele.split (Nat.zero_le _) d ((G ++ Φ).castEnd h1)).1 =
          G ++ (Tele.split (Nat.le_add_right a m) d (Φ.castEnd h2)).1 := by
      intro d; induction d with
      | zero =>
        intro h1 h2
        have hnm : n = m := by omega
        subst hnm; rfl
      | succ d ihd =>
        intro h1 h2
        have hgo : ∀ {e : Nat} (he : e = a + m + (d + 1)) (Ψ : Ctx ζ ℓ a e),
            (Tele.split (Nat.zero_le _) (d + 1) ((G ++ Ψ).castEnd he)).1 =
              G ++ (Tele.split (Nat.le_add_right a m) (d + 1) (Ψ.castEnd he)).1 := by
          intro e he Ψ; subst he
          cases Ψ with
          | snoc Ψ' A =>
            change (Tele.split (Nat.zero_le _) d (G ++ Ψ')).1 = G ++ (Tele.split (Nat.le_add_right a m) d Ψ').1
            have hgo2 : ∀ (r : Nat) {e' : Nat} (he' : e' = a + m + r) (Θ : Ctx ζ ℓ a e'),
                (Tele.split (Nat.zero_le _) r ((G ++ Θ).castEnd he')).1 =
                  G ++ (Tele.split (Nat.le_add_right a m) r (Θ.castEnd he')).1 := by
              intro r; induction r with
              | zero => intro e' he' Θ; subst he'; rfl
              | succ r ihr =>
                intro e' he' Θ; subst he'
                cases Θ with
                | snoc Θ' B => exact ihr rfl Θ'
            exact hgo2 d rfl Ψ'
        exact hgo h1 Φ
    have h2 := hgen (n - m) (by omega) (by omega)
    have h3 : ∀ (d1 d2 : Nat) (hd : d1 = d2) (hd1 : a + n = a + m + d1) (hd2 : a + n = a + m + d2),
        (Tele.split (Nat.zero_le _) d1 ((G ++ Φ).castEnd hd1)).1 =
          (Tele.split (Nat.zero_le _) d2 ((G ++ Φ).castEnd hd2)).1 := by
      intro d1 _ hd _ _; subst hd; rfl
    rw [h3 (a + n - (a + m)) (n - m) hsub (by omega) (by omega), h2]
  rwa [hSplitApp Φ₁, hSplitApp Φ₂] at h1

private abbrev primStagePref (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (m : Nat) (hm : m ≤ (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (bev.fe.np + m) :=
  ((blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)) ++
    teleTake (extMapCtx P b syn bev (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).Φ) m hm

private theorem primStagePref_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (m : Nat) (hm : m ≤ (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    primStagePref P b syn bev s c m hm =
      extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).Φ m hm) := by
  unfold primStagePref extMapCtx
  rw [axMapCtx_append]
  congr 1
  · simp only [FormerEv.paramsUp]
    exact (axMapCtx_of_prefix (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) (extTerm P b syn bev) bev.fe.params).symm
  · exact (axMapCtx_teleTake (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) (extTerm P b syn bev) _ m hm).symm

private theorem primStagePref_wf (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (m : Nat) (hm : m ≤ (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    (P.E.snoc (.inductive (blockOf P b syn bev)))[primStagePref P b syn bev s c m hm] ⊢ ok := by
  rw [primStagePref_eq]
  have h1 := (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ctxWF_prefix m hm
  have h2 := (teleWFR_mono (K₂ := .all) (fun _ _ _ => trivial) (extMap_teleWF P b syn bev hlay (ctxWF_to_teleWF h1))).appendCtxWF .nil
  simpa [extMapCtx, axMapCtx, Tele.nil_append] using h2

private theorem prim_ordPhase (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    ∀ (m : Nat) (hm : m ≤ ev.nf),
      (E₁[primStagePref P b syn bev s c m hm] ⊢ toPubPrefix ev m hm ⊣ (ordCtx P ev m hm).map stepSig) ∧
      (∀ (g : Fin ev.nf) (_hg : g.val < m) (hord : ev.isRec g = false),
        E₁[primStagePref P b syn bev s c g.val g.isLt.le] ⊢
          extMap P b syn bev (teleAt ev.Φ g) ≡
            ((collapseExpr P ev g.val g.isLt.le (ev.ordValAux g hord)).map stepSig).subst
              (toPubPrefix ev g.val g.isLt.le) typ) := by
  intro I E₁ stepSig j cExp ev
  let stagePref := primStagePref P b syn bev s c
  have hStagePrefEq := primStagePref_eq P b syn bev s c
  have hStagePrefWF := primStagePref_wf P b syn bev hlay s c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  intro m; induction m with
    | zero =>
      intro hm
      refine ⟨?_, fun _ hg _ => absurd hg (Nat.not_lt_zero _)⟩
      have hst0 : stagePref 0 hm = I.params.map stepSig := by
        dsimp only [stagePref, primStagePref]; rw [teleTake_zero]; rfl
      intro v
      have hv : v.val < bev.fe.np := by
        have := v.isLt; simp [CtorEv.ordBefore_zero] at this; exact this
      simp only [toPubPrefix, hv, ↓reduceDIte]
      have hsubId : (((ordCtx P ev 0 hm).map stepSig).get v).subst (toPubPrefix ev 0 hm) =
          (stagePref 0 hm).get ⟨v.val, by omega⟩ := by
        have h1 : ∀ (a : Nat) (ha : a = 0)
            (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (bev.fe.np + a))
            (σ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + a) (bev.fe.np + 0))
            (hG : G₁ = (I.params.map stepSig).castEnd (congrArg (bev.fe.np + ·) ha.symm))
            (hσ : ∀ w : Var (bev.fe.np + a), σ w = .var ⟨w.val, by omega⟩)
            (w : Var (bev.fe.np + a)),
            (G₁.get w).subst σ = (I.params.map stepSig).get ⟨w.val, by have := w.isLt; dsimp [blockSig]; omega⟩ := by
          intro a ha G₁ σ hG hσ w; subst ha; subst hG
          have hσId : σ = Subst.id := funext fun u => by simpa [Subst.id] using hσ u
          rw [hσId, Expr.subst_id]; rfl
        rw [hst0]
        exact h1 (ev.ordBefore 0).length (by simp [CtorEv.ordBefore_zero])
          ((ordCtx P ev 0 hm).map stepSig) (toPubPrefix ev 0 hm)
          (by simp [ordCtx, Ctx.map, Tele.map_castEnd, I, blockOf])
          (fun w => by simp [toPubPrefix, show w.val < bev.fe.np by have := w.isLt; simp [CtorEv.ordBefore_zero] at this; exact this]) v
      rw [hsubId]
      exact (hStagePrefWF 0 hm).var ⟨v.val, by omega⟩
    | succ m ihm =>
      intro hm
      have ⟨hSubM, hConvM⟩ := ihm (Nat.le_of_succ_le hm)
      let g : Fin ev.nf := ⟨m, hm⟩
      have hStageSucc : primStagePref P b syn bev s c (m + 1) hm = (primStagePref P b syn bev s c m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g)) := by
        dsimp only [primStagePref]
        rw [teleTake_succ (extMapCtx P b syn bev ev.Φ) g]
        change (I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) m _).snoc _ = _
        congr 1
        rw [extMap, extMapCtx, axMapCtx_entry]
      cases hExit : ev.exit g with
      | recursive arityR Δ t' κ hΔ hconv =>
        have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length := by
          have hs := ev.ordBefore_succ g
          change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec g then 0 else 1 at hs
          rw [hs]; simp [CtorEv.isRec, hExit]
        have hordEq : ordCtx P ev (m + 1) hm = (ordCtx P ev m (Nat.le_of_succ_le hm)).castEnd (congrArg (bev.fe.np + ·) hlen.symm) := by
          conv_lhs => unfold ordCtx
          dsimp only
          split
          · rename_i hE; rw [hExit] at hE; cases hE
          · rfl
        refine ⟨?_, fun g' hg' hord' => ?_⟩
        · intro v
          rw [hStageSucc]
          have hv' : v.val < bev.fe.np + (ev.ordBefore m).length := by omega
          have h1 := Defeq.wk (extMap P b syn bev (teleAt ev.Φ g)) (hSubM ⟨v.val, hv'⟩)
          have hL : (toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev m (Nat.le_of_succ_le hm) ⟨v.val, hv'⟩).wk =
              toPubPrefix ev (m + 1) hm v := by
            dsimp only [toPubPrefix]
            by_cases hvp : v.val < bev.fe.np
            · simp [hvp, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, show v.val < bev.fe.np + m by omega]
            · simp only [hvp, ↓reduceDIte, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
              have hf1 : v.val - bev.fe.np < (ev.ordBefore m).length := by omega
              have hf2 : v.val - bev.fe.np < (ev.ordBefore (m + 1)).length := by omega
              have hEq1 := (ordBefore_getElem_eq_ordFields ev m (v.val - bev.fe.np) hf1).1
              have hEq2 := (ordBefore_getElem_eq_ordFields ev (m + 1) (v.val - bev.fe.np) hf2).1
              have hval : ((ev.ordBefore m)[v.val - bev.fe.np]'hf1).val = ((ev.ordBefore (m + 1))[v.val - bev.fe.np]'hf2).val := by
                rw [← hEq1, ← hEq2]
              have hltM : bev.fe.np + ((ev.ordBefore m)[v.val - bev.fe.np]'hf1).val < bev.fe.np + m := by
                have := (ordBefore_getElem_eq_ordFields ev m (v.val - bev.fe.np) hf1).2; omega
              simp only [hltM, ↓reduceDIte]
              exact congrArg Expr.var (Fin.ext (by simp [hval]))
          have hR : ((((ordCtx P ev m (Nat.le_of_succ_le hm)).map stepSig).get ⟨v.val, hv'⟩).subst
                (toPubPrefix ev m (Nat.le_of_succ_le hm))).wk =
              (((ordCtx P ev (m + 1) hm).map stepSig).get v).subst (toPubPrefix ev (m + 1) hm) := by
            rw [hordEq]
            have hmapCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx P.ζ syn.universes.length 0 n₁),
                Ctx.map stepSig (G.castEnd hn) = (Ctx.map stepSig G).castEnd hn := by
              intro _ _ hn _; subst hn; rfl
            rw [hmapCast]
            have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁) (w : Var n₂),
                Ctx.get w (G.castEnd hn) = (Ctx.get (w.cast hn.symm) G).rename (Fin.cast hn) := by
              intro _ _ hn _ _; subst hn; exact (Expr.rename_id _).symm
            rw [hgetCast, Expr.rename_subst, Expr.wk, Expr.wkFrom, Expr.subst_rename]
            congr 1; funext u
            have hu1 := hL; dsimp only [Subst.precomp]
            -- Direct pointwise check on `u`:
            by_cases hup : u.val < bev.fe.np
            · simp only [Subst.rename, toPubPrefix, hup, Fin.val_cast, ↓reduceDIte, Expr.rename, Ren.wkFrom, show u.val < bev.fe.np + m by omega]; rfl
            · simp only [Subst.rename, toPubPrefix, hup, Fin.val_cast, ↓reduceDIte, Expr.rename, Ren.wkFrom]
              have hf1 : u.val - bev.fe.np < (ev.ordBefore m).length := by omega
              have hf2 : u.val - bev.fe.np < (ev.ordBefore (m + 1)).length := by omega
              have hEq1 := (ordBefore_getElem_eq_ordFields ev m (u.val - bev.fe.np) hf1).1
              have hEq2 := (ordBefore_getElem_eq_ordFields ev (m + 1) (u.val - bev.fe.np) hf2).1
              have hval : ((ev.ordBefore m)[u.val - bev.fe.np]'hf1).val = ((ev.ordBefore (m + 1))[u.val - bev.fe.np]'hf2).val := by
                rw [← hEq1, ← hEq2]
              have hltM : bev.fe.np + ((ev.ordBefore m)[u.val - bev.fe.np]'hf1).val < bev.fe.np + m := by
                have := (ordBefore_getElem_eq_ordFields ev m (u.val - bev.fe.np) hf1).2; omega
              rw [dite_eq_left hltM]
              exact congrArg Expr.var (Fin.ext (by simp [hval]))
          rw [hL, hR] at h1; exact h1
        · have hg'lt : g'.val < m := by
            by_contra hge
            have hEq : g' = g := Fin.ext (show g'.val = m by omega)
            subst hEq; have : ev.isRec g = true := by simp [CtorEv.isRec, hExit]
            rw [hord'] at this; cases this
          exact hConvM g' hg'lt hord'
      | ordinary O hconv =>
        have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + 1 := by
          have hs := ev.ordBefore_succ g
          change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec g then 0 else 1 at hs
          rw [hs]; simp [CtorEv.isRec, hExit]
        have hordG : ev.isRec g = false := by simp [CtorEv.isRec, hExit]
        -- Compare `extMap (teleAt ev.Φ g)` with `((collapseExpr P ev m _ O).map stepSig).subst (toPubPrefix ev m _)` in `stagePref m _`:
        have hConvG : E₁[stagePref m (Nat.le_of_succ_le hm)] ⊢
            extMap P b syn bev (teleAt ev.Φ g) ≡
              ((collapseExpr P ev m (Nat.le_of_succ_le hm) O).map stepSig).subst
                (toPubPrefix ev m (Nat.le_of_succ_le hm)) typ := by
          -- Step 1: `extMap (teleAt ev.Φ g) ≡ extMap O` from `ev.ann_conv g` and `hconv`:
          have h1 : E₁[stagePref m (Nat.le_of_succ_le hm)] ⊢
              extMap P b syn bev (teleAt ev.Φ g) ≡ extMap P b syn bev O typ := by
            dsimp only [stagePref]; rw [hStagePrefEq m (Nat.le_of_succ_le hm)]
            exact (extMap_typeEq P b syn bev hlay (.single ⟨ev.u g, (ev.ann_conv g).symm.trans hconv⟩)).mono
              (fun _ _ _ => trivial)
          -- Step 2: `extMap O ≡ ((collapseExpr ... O).map stepSig).subst (toPubPrefix ev m _)` via `clean_extMap_eq_collapse`:
          have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
            ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
          have hExRead := bev.reads.2.2.1 j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
          dsimp only at hExRead
          have hsOrd : syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ = .ordinary := by
            cases hs : syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ with
            | ordinary => rfl
            | recursive _ _ => rw [hs] at hExRead; simp [ev, hExit] at hExRead
          rw [hsOrd] at hExRead
          have hRdO : Reads bev.fe.expEnv .all
              (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
              syn.universes bev.universes_nodup
              (LocalTele.ofCtx ((bev.fe.paramsUp (b.types.length + syn.registry.length) ++
                teleTake ev.Φ m (Nat.le_of_succ_le hm)) ++
                (.nil : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length (bev.fe.np + m) (bev.fe.np + m))))
              (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst) (bev.fe.np + m))
              (OpenTerm.close bev.priv (OpenTermH.bindRaw false
                (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)
                (syn.tails j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩))) O := by
            have hEq : (bev.ctor j cExp).exit ⟨g.val, g.isLt⟩ = .ordinary O hconv := hExit
            rw [hEq] at hExRead
            simpa only [Tele.append_nil] using hExRead.1
          let tO : OpenTerm := OpenTermH.bindRaw false
            (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)
            (syn.tails j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)
          have ⟨hArgsCl, hTailCl⟩ := fieldWalk_closedAt P b syn hlay j cExp
            ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
          have htO_cl : (OpenTerm.close bev.priv tO).ClosedAt 0 :=
            openTerm_close_closedAt bev.priv (openTerm_closedAt_bindRaw hArgsCl hTailCl)
          have ⟨hArgsAv, hTailAv⟩ := primary_fieldWalk_avoidsPriv_args_tail P b syn bev hlay s c
            ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
          have htO_avP : tO.AvoidsPriv bev.priv := avoidsPriv_bindRaw hArgsAv hTailAv
          have hTailClean := hWalk.2.1; rw [hsOrd] at hTailClean
          have htO_men : OpenTerm.mentions _ tO = false :=
            openTerm_mentions_bindRaw_false
              (fun a ha => (openTerm_fieldWalk_avoid_indep hWalk.1 a ha).1) hTailClean.1
          have htO_indep : ∀ y ∈ recIdsBeforeT (syn.fields j cExp) (syn.exits j cExp) m, tO.freeIn y = false :=
            fun y hy => openTerm_freeIn_bindRaw_false
              (fun a ha => (openTerm_fieldWalk_avoid_indep hWalk.1 a ha).2 y hy) (hTailClean.2 y hy)
          have htO_av := avoidsPriv_close_avoidsNames P b syn bev tO htO_avP htO_men
          have hNdM : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst ++ []).Nodup := by
            have hOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
            have hNdFull := hOpen.2.2.2.2.1
            have hsub : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst).Sublist
                (syn.P.map Prod.fst ++ (syn.fields j cExp).map Prod.fst) :=
              List.Sublist.append (List.Sublist.refl _) ((List.take_sublist m _).map _)
            simpa using hNdFull.sublist hsub
          have ⟨hFrCol, hPhiEq⟩ := ordLocalMap_spec P b syn bev hlay m (Nat.le_of_succ_le hm) 0 ([] : List Nat) tO hNdM htO_indep
          have hClean := clean_extMap_eq_collapse P b syn bev hlay m (Nat.le_of_succ_le hm)
            (d := 0) (k := 0) (Δ := .nil) (Γ := stagePref m (Nat.le_of_succ_le hm))
            (ρ_exp := Subst.id) (σ_col := toPubPrefix ev m (Nat.le_of_succ_le hm))
            (φ₁ := localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst) (bev.fe.np + m))
            (φ₂ := ordLocalMap ev m (Nat.le_of_succ_le hm) 0 (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst))
            (t := OpenTerm.close bev.priv tO) (e := O) (T := .sort (ev.u g))
            hE₁ (hStagePrefWF m (Nat.le_of_succ_le hm)) .nil
            (by rw [Tele.append_nil, ← hStagePrefEq m (Nat.le_of_succ_le hm)]; exact SubstWF.id (hStagePrefWF m (Nat.le_of_succ_le hm)))
            hSubM (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
            htO_cl
            (by simpa [List.append_nil] using hFrCol)
            (fun x v₁ v₂ h1 h2 => Or.inl (by exact hPhiEq x v₁ v₂ (by simpa [List.append_nil] using h1) (by simpa [List.append_nil] using h2)))
            htO_av hRdO hconv.right
          simp only [Expr.subst_id, extMap, axMap] at hClean
          exact h1.trans (.single ⟨ev.u g, hClean⟩)
        -- Now extend `hSubM` to `m + 1` and record `hConvG`:
        refine ⟨?_, fun g' hg' hord' => ?_⟩
        · have hordSucc : ordCtx P ev (m + 1) hm =
              ((ordCtx P ev m (Nat.le_of_succ_le hm)).snoc
                (collapseExpr P ev m (Nat.le_of_succ_le hm) O)).castEnd (congrArg (bev.fe.np + ·) hlen.symm) := by
            conv_lhs => unfold ordCtx
            dsimp only
            split
            · rename_i O' hconv' hE; rw [hExit] at hE; cases hE; rfl
            · rename_i hE; rw [hExit] at hE; cases hE
          intro v
          rw [hStageSucc]
          by_cases hlast : v.val < bev.fe.np + (ev.ordBefore m).length
          · have h1 := Defeq.wk (extMap P b syn bev (teleAt ev.Φ g)) (hSubM ⟨v.val, hlast⟩)
            have hL : (toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev m (Nat.le_of_succ_le hm) ⟨v.val, hlast⟩).wk =
                toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev (m + 1) hm v := by
              dsimp only [toPubPrefix]
              by_cases hvp : v.val < bev.fe.np
              · simp [hvp, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, show v.val < bev.fe.np + m by omega]
              · simp only [hvp, ↓reduceDIte, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
                have hf1 : v.val - bev.fe.np < (ev.ordBefore m).length := by omega
                have hf2 : v.val - bev.fe.np < (ev.ordBefore (m + 1)).length := by omega
                have hEq1 := (ordBefore_getElem_eq_ordFields ev m (v.val - bev.fe.np) hf1).1
                have hEq2 := (ordBefore_getElem_eq_ordFields ev (m + 1) (v.val - bev.fe.np) hf2).1
                have hval : ((ev.ordBefore m)[v.val - bev.fe.np]'hf1).val = ((ev.ordBefore (m + 1))[v.val - bev.fe.np]'hf2).val := by
                  rw [← hEq1, ← hEq2]
                have hltM : bev.fe.np + ((ev.ordBefore m)[v.val - bev.fe.np]'hf1).val < bev.fe.np + m := by
                  have := (ordBefore_getElem_eq_ordFields ev m (v.val - bev.fe.np) hf1).2; omega
                simp only [hltM, ↓reduceDIte]
                exact congrArg Expr.var (Fin.ext (by simp [hval]))
            have hR : ((((ordCtx P ev m (Nat.le_of_succ_le hm)).map stepSig).get ⟨v.val, hlast⟩).subst
                  (toPubPrefix ev m (Nat.le_of_succ_le hm))).wk =
                (((ordCtx P ev (m + 1) hm).map stepSig).get v).subst (toPubPrefix ev (m + 1) hm) := by
              have hmapCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx P.ζ syn.universes.length 0 n₁),
                  Ctx.map stepSig (G.castEnd hn) = (Ctx.map stepSig G).castEnd hn := by
                intro _ _ hn _; subst hn; rfl
              have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁) (w : Var n₂),
                  Ctx.get w (G.castEnd hn) = (Ctx.get (w.cast hn.symm) G).rename (Fin.cast hn) := by
                intro _ _ hn _ _; subst hn; exact (Expr.rename_id _).symm
              rw [hordSucc, hmapCast, hgetCast]
              have hwCast : v.cast (congrArg (bev.fe.np + ·) hlen.symm).symm = (⟨v.val, hlast⟩ : Var _).castSucc := Fin.ext rfl
              rw [hwCast]
              change _ = (((((ordCtx P ev m (Nat.le_of_succ_le hm)).map stepSig).snoc _).get
                (⟨v.val, hlast⟩ : Var _).castSucc).rename _).subst _
              rw [Ctx.get_castSucc, Expr.rename_subst, Expr.wk, Expr.wkFrom, Expr.wk, Expr.wkFrom,
                Expr.rename_subst, Expr.subst_rename]
              congr 1; funext u
              by_cases hup : u.val < bev.fe.np
              · simp [Subst.rename, Subst.precomp, toPubPrefix, hup, Expr.rename, Ren.wkFrom, show u.val < bev.fe.np + m by omega]
              · simp only [Subst.rename, Subst.precomp, toPubPrefix, hup, u.isLt, Fin.val_cast, Fin.val_castSucc, ↓reduceDIte, Expr.rename, Ren.wkFrom]
                have hf1 : u.val - bev.fe.np < (ev.ordBefore m).length := by omega
                have hf2 : u.val - bev.fe.np < (ev.ordBefore (m + 1)).length := by omega
                have hEq1 := (ordBefore_getElem_eq_ordFields ev m (u.val - bev.fe.np) hf1).1
                have hEq2 := (ordBefore_getElem_eq_ordFields ev (m + 1) (u.val - bev.fe.np) hf2).1
                have hval : ((ev.ordBefore m)[u.val - bev.fe.np]'hf1).val = ((ev.ordBefore (m + 1))[u.val - bev.fe.np]'hf2).val := by
                  rw [← hEq1, ← hEq2]
                have hltM : bev.fe.np + ((ev.ordBefore m)[u.val - bev.fe.np]'hf1).val < bev.fe.np + m := by
                  have := (ordBefore_getElem_eq_ordFields ev m (u.val - bev.fe.np) hf1).2; omega
                simp only [hltM, ↓reduceDIte]
                apply congrArg Expr.var; apply Fin.ext; exact congrArg (bev.fe.np + ·) hval
            rw [hL, hR] at h1; exact h1
          · have hvEq : v.val = bev.fe.np + (ev.ordBefore m).length := by omega
            have hL : toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev (m + 1) hm v =
                .var (Fin.last (bev.fe.np + m)) := by
              have hnotp : ¬ (v.val < bev.fe.np) := by omega
              simp only [toPubPrefix, hnotp, ↓reduceDIte]
              have hf : v.val - bev.fe.np = (ev.ordBefore m).length := by omega
              have hlt1 : v.val - bev.fe.np < (ev.ordBefore (m + 1)).length := by omega
              have hEq1 := (ordBefore_getElem_eq_ordFields ev (m + 1) (v.val - bev.fe.np) hlt1).1
              have hEq2 : ev.ordFields[(ev.ordBefore m).length]'(ev.ordBefore_lt_ordFields g hordG) = g :=
                ev.ordFields_get_ordBefore g hordG
              have hval : ((ev.ordBefore (m + 1))[v.val - bev.fe.np]'hlt1).val = m := by
                rw [← hEq1]; simp only [hf]; exact congrArg Fin.val hEq2
              exact congrArg Expr.var (Fin.ext (by simp [hval]))
            have hR : (((ordCtx P ev (m + 1) hm).map stepSig).get v).subst (toPubPrefix ev (m + 1) hm) =
                (((collapseExpr P ev m (Nat.le_of_succ_le hm) O).map stepSig).subst
                  (toPubPrefix ev m (Nat.le_of_succ_le hm))).wk := by
              have hmapCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx P.ζ syn.universes.length 0 n₁),
                  Ctx.map stepSig (G.castEnd hn) = (Ctx.map stepSig G).castEnd hn := by
                intro _ _ hn _; subst hn; rfl
              have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁) (w : Var n₂),
                  Ctx.get w (G.castEnd hn) = (Ctx.get (w.cast hn.symm) G).rename (Fin.cast hn) := by
                intro _ _ hn _ _; subst hn; exact (Expr.rename_id _).symm
              rw [hordSucc, hmapCast, hgetCast]
              have hwLast : v.cast (congrArg (bev.fe.np + ·) hlen.symm).symm = Fin.last (bev.fe.np + (ev.ordBefore m).length) :=
                Fin.ext (by simp [hvEq])
              rw [hwLast]
              change (((((ordCtx P ev m (Nat.le_of_succ_le hm)).map stepSig).snoc _).get (Fin.last _)).rename _).subst _ = _
              rw [Ctx.get_last, Expr.rename_subst, Expr.wk, Expr.wkFrom, Expr.wk, Expr.wkFrom,
                Expr.rename_subst, Expr.subst_rename]
              congr 1; funext u
              by_cases hup : u.val < bev.fe.np
              · simp [Subst.rename, Subst.precomp, toPubPrefix, hup, Expr.rename, Ren.wkFrom, show u.val < bev.fe.np + m by omega]
              · simp only [Subst.rename, Subst.precomp, toPubPrefix, hup, u.isLt, Fin.val_cast, Fin.val_castSucc, ↓reduceDIte, Expr.rename, Ren.wkFrom]
                have hf1 : u.val - bev.fe.np < (ev.ordBefore m).length := by omega
                have hf2 : u.val - bev.fe.np < (ev.ordBefore (m + 1)).length := by omega
                have hEq1 := (ordBefore_getElem_eq_ordFields ev m (u.val - bev.fe.np) hf1).1
                have hEq2 := (ordBefore_getElem_eq_ordFields ev (m + 1) (u.val - bev.fe.np) hf2).1
                have hval : ((ev.ordBefore m)[u.val - bev.fe.np]'hf1).val = ((ev.ordBefore (m + 1))[u.val - bev.fe.np]'hf2).val := by
                  rw [← hEq1, ← hEq2]
                have hltM : bev.fe.np + ((ev.ordBefore m)[u.val - bev.fe.np]'hf1).val < bev.fe.np + m := by
                  have := (ordBefore_getElem_eq_ordFields ev m (u.val - bev.fe.np) hf1).2; omega
                simp only [hltM, ↓reduceDIte]
                apply congrArg Expr.var; apply Fin.ext; exact congrArg (bev.fe.np + ·) hval.symm
            rw [hL, hR]
            have hvar : E₁[(stagePref m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g))] ⊢
                .var (Fin.last (bev.fe.np + m)) : (extMap P b syn bev (teleAt ev.Φ g)).wk := by
              have hv := (hStageSucc ▸ hStagePrefWF (m + 1) hm).var (Fin.last (bev.fe.np + m))
              rwa [Ctx.get_last] at hv
            have hConvWk : E₁[(stagePref m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g))] ⊢
                (extMap P b syn bev (teleAt ev.Φ g)).wk ≡
                (((collapseExpr P ev m (Nat.le_of_succ_le hm) O).map stepSig).subst
                  (toPubPrefix ev m (Nat.le_of_succ_le hm))).wk typ := by
              have hgoWk : ∀ {A B}, (E₁[stagePref m (Nat.le_of_succ_le hm)] ⊢ A ≡ B typ) →
                  E₁[(stagePref m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g))] ⊢ A.wk ≡ B.wk typ := by
                intro A B h; induction h with
                | single h => obtain ⟨u, hd⟩ := h; exact .single ⟨u, hd.wk _⟩
                | tail _ h ih => obtain ⟨u, hd⟩ := h; exact .tail ih ⟨u, hd.wk _⟩
              exact hgoWk hConvG
            exact typeEqR_retype hConvWk hvar
        · by_cases hlt : g'.val < m
          · exact hConvM g' hlt hord'
          · have hEq : g' = g := Fin.ext (by change g'.val = m; omega)
            subst hEq
            have hvalEq : ev.ordValAux g hord' = O := by
              unfold CtorEv.ordValAux
              split
              · rename_i O' hconv' hE; rw [hExit] at hE; cases hE; rfl
              · rename_i hE; rw [hExit] at hE; cases hE
            rw [hvalEq]; exact hConvG

private def primRecPosExpr (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (r : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).recFields.length) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordBefore
        ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).recFields[r]).val).length) :=
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let g := ev.recFields[r]
  let arityR := ev.recArity r
  let t' := ev.recTargetFin r
  let Δpos : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + (ev.ordBefore g.val).length) (bev.fe.np + (ev.ordBefore g.val).length + arityR) :=
    (collapseTele P ev g.val g.isLt.le (ev.recTele r)).map stepSig
  let κpos : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length t')) →
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (ev.ordBefore g.val).length + arityR) := fun i =>
    let κ_i := ev.recIndices r (i.cast (blockSig_allNindices_toSortIdx P b syn bev t'))
    ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) κ_i).subst
      ((collapseSubst P ev g.val g.isLt.le).liftN arityR)).map stepSig
  let psPos : Fin (blockSig P b syn bev).nparams →
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (ev.ordBefore g.val).length + arityR) :=
    fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
  Δpos.pi ((E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t')
    Level.param psPos κpos)

/-- **Phase 2:** for every recursive field `r : Fin ev.recFields.length`, prove the prefix conversion in `primStagePref g.val _`. -/
private theorem prim_recPhase (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    ∀ (r : Fin ev.recFields.length),
      let g := ev.recFields[r]
      E₁[primStagePref P b syn bev s c g.val g.isLt.le] ⊢
        extMap P b syn bev (teleAt ev.Φ g) ≡
          (primRecPosExpr P b syn bev s c r).subst (toPubPrefix ev g.val g.isLt.le) typ := by
  intro I E₁ j cExp ev
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  let stagePref := primStagePref P b syn bev s c
  have hStagePrefEq := primStagePref_eq P b syn bev s c
  have hStagePrefWF := primStagePref_wf P b syn bev hlay s c
  have hOrdPhase := prim_ordPhase P b syn bev hlay s c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  intro r g
  let arityR := ev.recArity r
  let t' := ev.recTargetFin r
  let Δpos : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + (ev.ordBefore g.val).length) (bev.fe.np + (ev.ordBefore g.val).length + arityR) :=
    (collapseTele P ev g.val g.isLt.le (ev.recTele r)).map stepSig
  let κpos : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length t')) →
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (ev.ordBefore g.val).length + arityR) := fun i =>
    let κ_i := ev.recIndices r (i.cast (blockSig_allNindices_toSortIdx P b syn bev t'))
    ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) κ_i).subst
      ((collapseSubst P ev g.val g.isLt.le).liftN arityR)).map stepSig
  let psPos : Fin (blockSig P b syn bev).nparams →
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (ev.ordBefore g.val).length + arityR) :=
    fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
  change E₁[primStagePref P b syn bev s c g.val g.isLt.le] ⊢
    extMap P b syn bev (teleAt ev.Φ g) ≡
      (Δpos.pi ((E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t')
        Level.param psPos κpos)).subst (toPubPrefix ev g.val g.isLt.le) typ
  have hbase : bev.fe.np + (ev.ordBefore g.val).length ≤ bev.fe.np + ev.ordFields.length :=
    Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) _
  have hrecG : ev.isRec g = true := ev.recFields_get_isRec r
  have ⟨hΔ, hconv⟩ := recExit_spec ev g hrecG
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have hExRead := bev.reads.2.2.1 j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  dsimp only at hExRead
  -- Extract recursive exit reads from `hExRead`:
  have hExitMatch : ∃ tSyn idxSyn,
      syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ = .recursive tSyn idxSyn ∧
      (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length = arityR ∧
      (match tSyn with | .inl s₀ => s₀.val | .inr a₀ => b.types.length + a₀.val) = t'.val ∧
      (∀ (i : Fin arityR) (hi : i.val < (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length),
        Reads bev.fe.expEnv .all
          (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
          syn.universes bev.universes_nodup
          (LocalTele.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ teleTake (ev.recTele r) i.val i.isLt.le))
          (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take i.val).map Prod.fst)
            (bev.fe.np + g.val + i.val))
          (OpenTerm.close bev.priv ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)[i.val]'hi).2)
          (teleAt (ev.recTele r) i)) ∧
      (∀ (i : Fin (bev.fe.nidx t')) (hi : i.val < idxSyn.length),
        Reads bev.fe.expEnv .all
          (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
          syn.universes bev.universes_nodup
          (LocalTele.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ ev.recTele r))
          (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst)
            (bev.fe.np + g.val + arityR))
          (OpenTerm.close bev.priv (idxSyn[i.val]'hi)) (ev.recIndices r i)) := by
    cases hs : syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ with
    | ordinary =>
      rw [hs] at hExRead
      cases he : ev.exit g with
      | ordinary _ _ => simp [CtorEv.isRec, he] at hrecG
      | recursive _ _ _ _ _ _ => simp [ev, he] at hExRead
    | recursive tSyn idxSyn =>
      rw [hs] at hExRead
      cases he : ev.exit g with
      | ordinary _ _ => simp [CtorEv.isRec, he] at hrecG
      | recursive a0 Δ0 t0 κ0 _ _ =>
        simp only [ev, he] at hExRead
        have h1 : arityR = a0 := by
          dsimp only [arityR, CtorEv.recArity, CtorEv.recExit, CtorEv.recExitAux, g]
          split
          · rename_i hE; rw [he] at hE; cases hE
          · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
        have h2 : t' = t0 := by
          dsimp only [t', CtorEv.recTargetFin, CtorEv.recExit, CtorEv.recExitAux, g]
          split
          · rename_i hE; rw [he] at hE; cases hE
          · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
        have h3 : HEq (ev.recTele r) Δ0 := by
          dsimp only [CtorEv.recTele, CtorEv.recExit, CtorEv.recExitAux, g]
          split
          · rename_i hE; rw [he] at hE; cases hE
          · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
        have h4 : HEq (ev.recIndices r) κ0 := by
          dsimp only [CtorEv.recIndices, CtorEv.recExit, CtorEv.recExitAux, g]
          split
          · rename_i hE; rw [he] at hE; cases hE
          · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
        subst h1; subst h2; cases h3; cases h4
        exact ⟨tSyn, idxSyn, rfl, hExRead.1, hExRead.2.1, fun i hi => (hExRead.2.2.1 i hi).1,
          fun i hi => (hExRead.2.2.2 i hi).1⟩
  obtain ⟨tSyn, idxSyn, hsRec, hArgsLen, htSynVal, hArgsRd, hIdxRd⟩ := hExitMatch
  have ⟨hArgsCl, hTailCl⟩ := fieldWalk_closedAt P b syn hlay j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have ⟨hArgsAv, hTailAv⟩ := primary_fieldWalk_avoidsPriv_args_tail P b syn bev hlay s c
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have hTailExit := hWalk.2.1; rw [hsRec] at hTailExit
  obtain ⟨hdTail, _, hTailSp, hIdxLen, hIdxClean⟩ := hTailExit
  -- Step 2a: By induction on `k ≤ arityR`, prove `CtxEquiv` of `extMapCtx (teleTake Δ k)` and `SubstN (toPubPrefix g) (teleTake Δpos k)`,
  -- together with `SubstWF` of `(toPubPrefix g).liftN k`!
  have hSubG := (hOrdPhase g.val g.isLt.le).1
  have hΔstep : ∀ (k : Nat) (hk : k ≤ arityR),
      CtxEquiv E₁ (stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k hk)
        (stagePref g.val g.isLt.le ++ Ctx.substN (toPubPrefix ev g.val g.isLt.le) k (teleTake Δpos k hk)) ∧
      (E₁[stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k hk] ⊢
        (toPubPrefix ev g.val g.isLt.le).liftN k ⊣
        (ordCtx P ev g.val g.isLt.le ++ teleTake (collapseTele P ev g.val g.isLt.le (ev.recTele r)) k hk).map stepSig) := by
    intro k; induction k with
    | zero =>
      intro hk
      refine ⟨?_, ?_⟩
      · rw [teleTake_zero, teleTake_zero]; exact ctxEquiv_refl (hStagePrefWF g.val g.isLt.le)
      · rw [teleTake_zero, teleTake_zero]; exact hSubG
    | succ k ihk =>
      intro hk
      have ⟨hCtxK, hSubK⟩ := ihk (Nat.le_of_succ_le hk)
      let i : Fin arityR := ⟨k, hk⟩
      have hiArgs : k < (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length := by omega
      let tA : OpenTerm := ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)[k]'hiArgs).2
      have htA_cl : (OpenTerm.close bev.priv tA).ClosedAt 0 :=
        openTerm_close_closedAt bev.priv (hArgsCl _ (List.getElem_mem hiArgs))
      have htA_avP : tA.AvoidsPriv bev.priv := hArgsAv _ (List.getElem_mem hiArgs)
      have ⟨htA_men, htA_indep⟩ := openTerm_fieldWalk_avoid_indep hWalk.1 _ (List.getElem_mem hiArgs)
      have htA_av := avoidsPriv_close_avoidsNames P b syn bev tA htA_avP htA_men
      have hNdK : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
          ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst).Nodup := by
        have hNdFull := hWalk.2.2.1
        have hsub : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst).Sublist
            (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
              (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst) :=
          List.Sublist.append (List.Sublist.refl _) ((List.take_sublist k _).map _)
        exact hNdFull.sublist hsub
      have ⟨hFrCol, hPhiEq⟩ := ordLocalMap_spec P b syn bev hlay g.val g.isLt.le k
        (((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst)
        tA hNdK htA_indep
      have hΔK_wf : TeleWF bev.fe.expEnv (fun _ => True)
          (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ g.val g.isLt.le)
          (teleTake (ev.recTele r) k (Nat.le_of_succ_le hk)) :=
        teleWF_teleTake hΔ k (Nat.le_of_succ_le hk)
      have hAtTy : ∃ uA, bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
          teleTake ev.Φ g.val g.isLt.le ++ teleTake (ev.recTele r) k (Nat.le_of_succ_le hk)] ⊢
          teleAt (ev.recTele r) i : .sort uA := teleWF_teleAt hΔ i
      obtain ⟨uA, huA⟩ := hAtTy
      have hΓK_eq : stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k (Nat.le_of_succ_le hk) =
          extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ teleTake (ev.recTele r) k (Nat.le_of_succ_le hk)) := by
        dsimp only [stagePref]; rw [hStagePrefEq g.val g.isLt.le]; unfold extMapCtx; rw [← axMapCtx_teleTake, ← axMapCtx_append]
      have hΓK_wf : E₁[stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k (Nat.le_of_succ_le hk)] ⊢ ok := by
        rw [hΓK_eq]
        have h1 := hΔK_wf.appendCtxWF (ev.ctxWF_prefix g.val g.isLt.le)
        have h2 := (teleWFR_mono (K₂ := .all) (fun _ _ _ => trivial) (extMap_teleWF P b syn bev hlay (ctxWF_to_teleWF h1))).appendCtxWF .nil
        simpa [extMapCtx, axMapCtx, Tele.nil_append, CtorEv.recTele, CtorEv.recExit, g] using h2
      have hColTake : collapseTele P ev g.val g.isLt.le (teleTake (ev.recTele r) k (Nat.le_of_succ_le hk)) =
          teleTake (collapseTele P ev g.val g.isLt.le (ev.recTele r)) k (Nat.le_of_succ_le hk) := by
        have hgen : ∀ (n : Nat) (hn : n ≤ arityR),
            collapseTele P ev g.val g.isLt.le (teleTake (ev.recTele r) n hn) =
              teleTake (collapseTele P ev g.val g.isLt.le (ev.recTele r)) n hn := by
          intro n; induction n with
          | zero => intro hn; rw [teleTake_zero, teleTake_zero]; rfl
          | succ n ihn =>
            intro hn
            rw [teleTake_succ (ev.recTele r) ⟨n, hn⟩, teleTake_succ (collapseTele P ev g.val g.isLt.le (ev.recTele r)) ⟨n, hn⟩]
            change (collapseTele P ev g.val g.isLt.le (teleTake (ev.recTele r) n _)).snoc _ = _
            rw [ihn (Nat.le_of_succ_le hn)]
            congr 1
            -- Both equal `(axMap collapseTerm (teleAt (ev.recTele r) ⟨n, hn⟩)).subst (collapseSubst.liftN n)`:
            have hEntrySubstN : ∀ {ζ' : Sigs} {ℓ' a₁ a₂ k₀ : Nat}
                (σ : Subst ζ' ℓ' a₁ a₂) (Θ : Ctx ζ' ℓ' a₁ (a₁ + k₀)) (q : Fin k₀),
                teleAt (Ctx.substN σ k₀ Θ) q = (teleAt Θ q).subst (σ.liftN q.val) := by
              intro ζ' ℓ' a₁ a₂ k₀ σ Θ; induction k₀ with
              | zero => intro q; exact q.elim0
              | succ k₀ ihk0 =>
                cases Θ with | snoc Θ' B =>
                intro q; cases q using Fin.lastCases with
                | last =>
                  have h1 := teleTake_succ (Ctx.substN σ (k₀ + 1) (Θ'.snoc B)) (Fin.last k₀)
                  simp only [Fin.val_last] at h1; rw [teleTake_full] at h1
                  have h2 := teleTake_succ (Θ'.snoc B) (Fin.last k₀)
                  simp only [Fin.val_last] at h2; rw [teleTake_full] at h2
                  have hA1 : teleAt (Ctx.substN σ (k₀ + 1) (Θ'.snoc B)) (Fin.last k₀) = B.subst (σ.liftN k₀) :=
                    congrArg (fun (Ψ : Ctx ζ' ℓ' a₂ (a₂ + k₀ + 1)) => match Ψ with | .snoc _ A => A) h1.symm
                  have hA2 : teleAt (Θ'.snoc B) (Fin.last k₀) = B :=
                    congrArg (fun (Ψ : Ctx ζ' ℓ' a₁ (a₁ + k₀ + 1)) => match Ψ with | .snoc _ A => A) h2.symm
                  rw [hA1, hA2]; rfl
                | cast q =>
                  have htake1 : teleTake (Ctx.substN σ (k₀ + 1) (Θ'.snoc B)) (q.val + 1) (Nat.le_succ_of_le q.isLt) =
                      teleTake (Ctx.substN σ k₀ Θ') (q.val + 1) q.isLt := by
                    have hsn : ∀ {r' : Nat} (Ψ : Ctx ζ' ℓ' a₂ (a₂ + r')) (A : Expr ζ' ℓ' (a₂ + r')) (p' : Nat) (hp' : p' ≤ r'),
                        teleTake (Ψ.snoc A) p' (Nat.le_succ_of_le hp') = teleTake Ψ p' hp' := by
                      intro r' Ψ A p' hp'; induction p' with
                      | zero => rw [teleTake_zero, teleTake_zero]
                      | succ p' ihp =>
                        rw [teleTake_succ (Ψ.snoc A) ⟨p', Nat.le_succ_of_le hp'⟩, teleTake_succ Ψ ⟨p', hp'⟩,
                          ihp (Nat.le_of_succ_le hp'), teleTake_entry, teleTake_entry]
                        simp [Ctx.entry, show p' ≠ r' by omega]
                    exact hsn (Ctx.substN σ k₀ Θ') _ (q.val + 1) q.isLt
                  have htake2 : teleTake (Θ'.snoc B) (q.val + 1) (Nat.le_succ_of_le q.isLt) =
                      teleTake Θ' (q.val + 1) q.isLt := by
                    have hsn : ∀ {r' : Nat} (Ψ : Ctx ζ' ℓ' a₁ (a₁ + r')) (A : Expr ζ' ℓ' (a₁ + r')) (p' : Nat) (hp' : p' ≤ r'),
                        teleTake (Ψ.snoc A) p' (Nat.le_succ_of_le hp') = teleTake Ψ p' hp' := by
                      intro r' Ψ A p' hp'; induction p' with
                      | zero => rw [teleTake_zero, teleTake_zero]
                      | succ p' ihp =>
                        rw [teleTake_succ (Ψ.snoc A) ⟨p', Nat.le_succ_of_le hp'⟩, teleTake_succ Ψ ⟨p', hp'⟩,
                          ihp (Nat.le_of_succ_le hp'), teleTake_entry, teleTake_entry]
                        simp [Ctx.entry, show p' ≠ r' by omega]
                    exact hsn Θ' B (q.val + 1) q.isLt
                  have hEq1 : teleAt (Ctx.substN σ (k₀ + 1) (Θ'.snoc B)) q.castSucc = teleAt (Ctx.substN σ k₀ Θ') q := by
                    have h1 := teleTake_succ (Ctx.substN σ (k₀ + 1) (Θ'.snoc B)) q.castSucc
                    have h2 := teleTake_succ (Ctx.substN σ k₀ Θ') q
                    exact congrArg (fun (Ψ : Ctx ζ' ℓ' a₂ (a₂ + q.val + 1)) => match Ψ with | .snoc _ A => A) (h1.symm.trans (htake1.trans h2))
                  have hEq2 : teleAt (Θ'.snoc B) q.castSucc = teleAt Θ' q := by
                    have h1 := teleTake_succ (Θ'.snoc B) q.castSucc
                    have h2 := teleTake_succ Θ' q
                    exact congrArg (fun (Ψ : Ctx ζ' ℓ' a₁ (a₁ + q.val + 1)) => match Ψ with | .snoc _ A => A) (h1.symm.trans (htake2.trans h2))
                  rw [hEq1, hEq2]; exact ihk0 Θ' q
            rw [collapseTele, hEntrySubstN, ← axMapCtx_entry]
        exact hgen k (Nat.le_of_succ_le hk)
      have hCleanA := clean_extMap_eq_collapse P b syn bev hlay g.val g.isLt.le
        (d := 0) (k := k) (Δ := teleTake (ev.recTele r) k (Nat.le_of_succ_le hk))
        (Γ := stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k (Nat.le_of_succ_le hk))
        (ρ_exp := Subst.id) (σ_col := (toPubPrefix ev g.val g.isLt.le).liftN k)
        (φ₁ := localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
          ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst) (bev.fe.np + g.val + k))
        (φ₂ := ordLocalMap ev g.val g.isLt.le k (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
          ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst))
        (t := OpenTerm.close bev.priv tA) (e := teleAt (ev.recTele r) i) (T := .sort uA)
        hE₁ hΓK_wf hΔK_wf
        (by rw [← hΓK_eq]; exact SubstWF.id hΓK_wf)
        (by rw [hColTake]; exact hSubK)
        (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
        htA_cl hFrCol (fun x v₁ v₂ h1 h2 => Or.inl (hPhiEq x v₁ v₂ h1 h2)) htA_av
        (hArgsRd i hiArgs) huA
      simp only [Expr.subst_id, extMap, axMap] at hCleanA
      -- `hCleanA` gives `extMap (teleAt (ev.recTele r) i) ≡ (teleAt Δpos i).subst ((toPubPrefix g).liftN k) : .sort uA`!
      have hAtΔpos : teleAt Δpos i =
          ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (teleAt (ev.recTele r) i)).subst
            ((collapseSubst P ev g.val g.isLt.le).liftN k)).map stepSig := by
        dsimp only [Δpos]
        rw [← teleAt_map, collapseTele]
        have h1 : teleAt (Ctx.substN (collapseSubst P ev g.val g.isLt.le) arityR
            (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) (ev.recTele r))) i =
            (teleAt (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) (ev.recTele r)) i).subst
              ((collapseSubst P ev g.val g.isLt.le).liftN k) := by
          have hEntry : ∀ {ζ' : Sigs} {ℓ' a₁ a₂ k₀ : Nat}
              (σ : Subst ζ' ℓ' a₁ a₂) (Θ : Ctx ζ' ℓ' a₁ (a₁ + k₀)) (q : Fin k₀),
              teleAt (Ctx.substN σ k₀ Θ) q = (teleAt Θ q).subst (σ.liftN q.val) := by
            intro ζ' ℓ' a₁ a₂ k₀ σ Θ; induction k₀ with
            | zero => intro q; exact q.elim0
            | succ k₀ ihk0 =>
              cases Θ with | snoc Θ' B =>
              intro q; cases q using Fin.lastCases with
              | last =>
                have h1 := teleTake_succ (Ctx.substN σ (k₀ + 1) (Θ'.snoc B)) (Fin.last k₀)
                simp only [Fin.val_last] at h1; rw [teleTake_full] at h1
                have h2 := teleTake_succ (Θ'.snoc B) (Fin.last k₀)
                simp only [Fin.val_last] at h2; rw [teleTake_full] at h2
                have hA1 : teleAt (Ctx.substN σ (k₀ + 1) (Θ'.snoc B)) (Fin.last k₀) = B.subst (σ.liftN k₀) :=
                  congrArg (fun (Ψ : Ctx ζ' ℓ' a₂ (a₂ + k₀ + 1)) => match Ψ with | .snoc _ A => A) h1.symm
                have hA2 : teleAt (Θ'.snoc B) (Fin.last k₀) = B :=
                  congrArg (fun (Ψ : Ctx ζ' ℓ' a₁ (a₁ + k₀ + 1)) => match Ψ with | .snoc _ A => A) h2.symm
                rw [hA1, hA2]; rfl
              | cast q =>
                have hsn : ∀ {a₀ r' : Nat} (Ψ : Ctx ζ' ℓ' a₀ (a₀ + r')) (A : Expr ζ' ℓ' (a₀ + r')) (p' : Nat) (hp' : p' ≤ r'),
                    teleTake (Ψ.snoc A) p' (Nat.le_succ_of_le hp') = teleTake Ψ p' hp' := by
                  intro a₀ r' Ψ A p' hp'; induction p' with
                  | zero => rw [teleTake_zero, teleTake_zero]
                  | succ p' ihp =>
                    rw [teleTake_succ (Ψ.snoc A) ⟨p', Nat.le_succ_of_le hp'⟩, teleTake_succ Ψ ⟨p', hp'⟩,
                      ihp (Nat.le_of_succ_le hp'), teleTake_entry, teleTake_entry]
                    simp [Ctx.entry, show p' ≠ r' by omega]
                have hEq1 : teleAt (Ctx.substN σ (k₀ + 1) (Θ'.snoc B)) q.castSucc = teleAt (Ctx.substN σ k₀ Θ') q := by
                  have h1 := teleTake_succ (Ctx.substN σ (k₀ + 1) (Θ'.snoc B)) q.castSucc
                  have h2 := teleTake_succ (Ctx.substN σ k₀ Θ') q
                  exact congrArg (fun (Ψ : Ctx ζ' ℓ' a₂ (a₂ + q.val + 1)) => match Ψ with | .snoc _ A => A)
                    (h1.symm.trans ((hsn _ _ (q.val + 1) q.isLt).trans h2))
                have hEq2 : teleAt (Θ'.snoc B) q.castSucc = teleAt Θ' q := by
                  have h1 := teleTake_succ (Θ'.snoc B) q.castSucc
                  have h2 := teleTake_succ Θ' q
                  exact congrArg (fun (Ψ : Ctx ζ' ℓ' a₁ (a₁ + q.val + 1)) => match Ψ with | .snoc _ A => A)
                    (h1.symm.trans ((hsn _ _ (q.val + 1) q.isLt).trans h2))
                rw [hEq1, hEq2]; exact ihk0 Θ' q
          exact hEntry _ _ i
        rw [h1, ← axMapCtx_entry]
      have hSucc1 : teleTake (extMapCtx P b syn bev (ev.recTele r)) (k + 1) hk =
          (teleTake (extMapCtx P b syn bev (ev.recTele r)) k (Nat.le_of_succ_le hk)).snoc
            (extMap P b syn bev (teleAt (ev.recTele r) i)) := by
        rw [teleTake_succ _ i]; unfold extMap extMapCtx; rw [← axMapCtx_entry]
      have hSucc2 : Ctx.substN (toPubPrefix ev g.val g.isLt.le) (k + 1) (teleTake Δpos (k + 1) hk) =
          (Ctx.substN (toPubPrefix ev g.val g.isLt.le) k (teleTake Δpos k (Nat.le_of_succ_le hk))).snoc
            ((teleAt Δpos i).subst ((toPubPrefix ev g.val g.isLt.le).liftN k)) := by
        rw [teleTake_succ Δpos i]; rfl
      have hSucc3 : (ordCtx P ev g.val g.isLt.le ++ teleTake (collapseTele P ev g.val g.isLt.le (ev.recTele r)) (k + 1) hk).map stepSig =
          ((ordCtx P ev g.val g.isLt.le ++ teleTake (collapseTele P ev g.val g.isLt.le (ev.recTele r)) k (Nat.le_of_succ_le hk)).map stepSig).snoc
            (teleAt Δpos i) := by
        rw [teleTake_succ _ i, Tele.append_snoc]
        change ((ordCtx P ev g.val g.isLt.le ++ teleTake (collapseTele P ev g.val g.isLt.le (ev.recTele r)) k (Nat.le_of_succ_le hk)).map stepSig).snoc
          ((teleAt (collapseTele P ev g.val g.isLt.le (ev.recTele r)) i).map stepSig) = _
        rw [teleAt_map]
      rw [hSucc1, hSucc2, hSucc3]
      refine ⟨.snoc hCtxK (.single ⟨uA, by rwa [hAtΔpos]⟩), ?_⟩
      have hliftSucc : ((toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev g.val g.isLt.le).liftN (k + 1)) =
          ((toPubPrefix ev g.val g.isLt.le).liftN k).lift := rfl
      intro v; cases v using Fin.lastCases with
      | last =>
        have hwf1 : E₁[(stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k (Nat.le_of_succ_le hk)).snoc
            (extMap P b syn bev (teleAt (ev.recTele r) i))] ⊢ ok :=
          hΓK_wf.snoc ⟨uA, hCleanA.left⟩
        have hvLast := hwf1.var (Fin.last _)
        rw [Ctx.get_last] at hvLast
        have hlastVal : ((toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev g.val g.isLt.le).liftN (k + 1)) (Fin.last _) = .var (Fin.last _) := by
          rw [hliftSucc]; exact Subst.lift_last _
        rw [hlastVal, Ctx.get_last, hliftSucc, Expr.wk_subst_lift]
        have hCleanA' : E₁[stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k (Nat.le_of_succ_le hk)] ⊢
            extMap P b syn bev (teleAt (ev.recTele r) i) ≡
            (teleAt Δpos i).subst ((toPubPrefix ev g.val g.isLt.le).liftN k) : .sort uA := by
          rwa [← hAtΔpos] at hCleanA
        have hAtWk := Defeq.wk (extMap P b syn bev (teleAt (ev.recTele r) i)) hCleanA'
        exact Defeq.defeqDF hAtWk hvLast
      | cast v =>
        have hcastVal : ((toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev g.val g.isLt.le).liftN (k + 1)) v.castSucc =
            (((toPubPrefix ev g.val g.isLt.le).liftN k) v).wk := by
          rw [hliftSucc]; exact Subst.lift_castSucc _ _
        rw [hcastVal, Ctx.get_castSucc, hliftSucc, Expr.wk_subst_lift]
        exact Defeq.wk _ (hSubK v)
  obtain ⟨hCtxΔ, hSubΔ⟩ := hΔstep arityR le_rfl
  rw [teleTake_full, teleTake_full] at hCtxΔ hSubΔ
  have hΓΔ_eq : stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r) =
      extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le ++ ev.recTele r) := by
    dsimp only [stagePref]; rw [hStagePrefEq g.val g.isLt.le]; unfold extMapCtx; rw [← axMapCtx_append]
  have hΓΔ_wf : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢ ok := by
    rw [hΓΔ_eq]
    have h1 := hΔ.appendCtxWF (ev.ctxWF_prefix g.val g.isLt.le)
    have h2 := (teleWFR_mono (K₂ := .all) (fun _ _ _ => trivial) (extMap_teleWF P b syn bev hlay (ctxWF_to_teleWF h1))).appendCtxWF .nil
    have h3 : E₁[extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le ++ (ev.recExitAux g hrecG).tele)] ⊢ ok := by
      simpa [extMapCtx, axMapCtx, Tele.nil_append] using h2
    exact h3
  -- Step 2b: Convert `extMap (ev.recIndices r i)` to `(κpos i).subst ((toPubPrefix g).liftN arityR)` via `clean_extMap_eq_collapse`!
  have hΓΔ_exp_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le ++ ev.recTele r] ⊢ ok :=
    (bev.fe.exp_to_tele_teleWF hΔ).appendCtxWF (bev.fe.exp_to_tele_ctxWF (ev.ctxWF_prefix g.val g.isLt.le))
  have ⟨uBody, hBody⟩ := pi_body_sort (bev.fe.exp_to_tele hconv.right)
  have ⟨hArgs_tele, _⟩ := famAx_apps_inv P.wf bev.fe hΓΔ_exp_wf t'
    (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices r) hBody
  have hIdxSub_exp : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
      Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) (fun i => extMap P b syn bev (ev.recIndices r i)) ⊣
      (bev.fe.params ++ bev.fe.indices t').map stepSig := by
    intro w
    have hw0 := (extMap_defeq P b syn bev hlay (bev.fe.tele_to_exp (hArgs_tele w))).mono (K₂ := .all) (fun _ _ _ => trivial)
    rw [← hΓΔ_eq] at hw0
    have hsubEq : (fun v => extMap P b syn bev (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices r) v)) =
        Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) (fun i => extMap P b syn bev (ev.recIndices r i)) := by
      funext v; cases v using Fin.addCases with
      | left q => simp [Fin.append_left, paramVars, extMap, axMap]; rfl
      | right i => simp [Fin.append_right]
    have htyEq : extMap P b syn bev ((((bev.fe.params ++ bev.fe.indices t').map
          (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get w).subst
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices r))) =
        (((bev.fe.params ++ bev.fe.indices t').map stepSig).get w).subst
          (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) (fun i => extMap P b syn bev (ev.recIndices r i))) := by
      rw [extMap, ← axMap_subst, Ctx.get_map, axMap_of_prefix, ← Ctx.get_map]
      exact congrArg (Expr.subst · _) hsubEq
    have hvEq := congrFun hsubEq w
    rw [hvEq, htyEq] at hw0; exact hw0
  have hIdxConv : ∀ i : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length t')),
      let i' := i.cast (blockSig_allNindices_toSortIdx P b syn bev t')
      E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
        extMap P b syn bev (ev.recIndices r i') ≡
        (κpos i).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR) :
        E₁.allIndexType .here Level.param (toSortIdx b.types.length syn.registry.length t')
          (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩) (fun k' => extMap P b syn bev (ev.recIndices r (k'.cast (blockSig_allNindices_toSortIdx P b syn bev t')))) i := by
    intro i i'
    have hiLen : i'.val < idxSyn.length := by
      have h1 := i'.isLt; have h2 := bev.dims_idx t'
      have h3 : idxSyn.length = syn.arity t'.val := by
        cases tSyn with
        | inl s₀ => simpa only [← htSynVal] using hIdxLen
        | inr a₀ => simpa only [← htSynVal] using hIdxLen
      rw [h3, ← h2]; exact h1
    let tI : OpenTerm := idxSyn[i'.val]'hiLen
    have hSubArg : tI ∈ (syn.tails j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).spine.2 := by
      rw [hTailSp]; exact List.mem_append_right _ (List.getElem_mem hiLen)
    have htI_cl : (OpenTerm.close bev.priv tI).ClosedAt 0 :=
      openTerm_close_closedAt bev.priv ((openTerm_closedAt_spine hTailCl).2 tI hSubArg)
    have htI_avP : tI.AvoidsPriv bev.priv := (avoidsPriv_spine hTailAv).2 tI hSubArg
    have ⟨htI_men, htI_indep⟩ := hIdxClean tI (List.getElem_mem hiLen)
    have htI_av := avoidsPriv_close_avoidsNames P b syn bev tI htI_avP htI_men
    have ⟨hFrCol, hPhiEq⟩ := ordLocalMap_spec P b syn bev hlay g.val g.isLt.le arityR
      ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst)
      tI hWalk.2.2.1 htI_indep
    have hiExpTy := bev.fe.tele_to_exp (hArgs_tele (Fin.natAdd bev.fe.np i'))
    simp only [Fin.append_right] at hiExpTy
    have hCleanI := clean_extMap_eq_collapse P b syn bev hlay g.val g.isLt.le
      (d := 0) (k := arityR) (Δ := ev.recTele r)
      (Γ := stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r))
      (ρ_exp := Subst.id) (σ_col := (toPubPrefix ev g.val g.isLt.le).liftN arityR)
      (φ₁ := localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
        (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst) (bev.fe.np + g.val + arityR))
      (φ₂ := ordLocalMap ev g.val g.isLt.le arityR (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
        (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst))
      (t := OpenTerm.close bev.priv tI) (e := ev.recIndices r i')
      (T := (((bev.fe.params ++ bev.fe.indices t').map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get
        (Fin.natAdd bev.fe.np i')).subst (Fin.append (paramVars bev.fe.np _) (ev.recIndices r)))
      hE₁ hΓΔ_wf hΔ
      (by rw [← hΓΔ_eq]; exact SubstWF.id hΓΔ_wf)
      hSubΔ (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      htI_cl hFrCol (fun x v₁ v₂ h1 h2 => Or.inl (hPhiEq x v₁ v₂ h1 h2)) htI_av
      (hIdxRd i' hiLen) hiExpTy
    simp only [Expr.subst_id] at hCleanI
    have htyI := allIndexType_of_substWF P b syn bev hlay t'
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
      (fun k' => extMap P b syn bev (ev.recIndices r (k'.cast (blockSig_allNindices_toSortIdx P b syn bev t'))))
      (by
        have hSubNoRec0 : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢[.noRec]
            Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
              (fun k' => extMap P b syn bev (ev.recIndices r k')) ⊣
            (bev.fe.params ++ bev.fe.indices t').map stepSig := by
          intro w
          have hw0 := extMap_defeq P b syn bev hlay (bev.fe.tele_to_exp (hArgs_tele w))
          rw [← hΓΔ_eq] at hw0
          have hsubEq : (fun v => extMap P b syn bev (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices r) v)) =
              Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
                (fun k' => extMap P b syn bev (ev.recIndices r k')) := by
            funext v; cases v using Fin.addCases with
            | left q => simp [Fin.append_left, paramVars, extMap, axMap]; rfl
            | right k' => simp [Fin.append_right]
          have htyEq : extMap P b syn bev ((((bev.fe.params ++ bev.fe.indices t').map
                (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get w).subst
                (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices r))) =
              (((bev.fe.params ++ bev.fe.indices t').map stepSig).get w).subst
                (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
                  (fun k' => extMap P b syn bev (ev.recIndices r k'))) := by
            rw [extMap, ← axMap_subst, Ctx.get_map, axMap_of_prefix, ← Ctx.get_map]
            exact congrArg (Expr.subst · _) hsubEq
          have hvEq := congrFun hsubEq w
          rw [hvEq, htyEq] at hw0; exact hw0
        have hCastEq : (fun k' : Fin (bev.fe.nidx t') =>
              extMap P b syn bev (ev.recIndices r ((k'.cast (blockSig_allNindices_toSortIdx P b syn bev t').symm).cast
                (blockSig_allNindices_toSortIdx P b syn bev t')))) =
            (fun k' => extMap P b syn bev (ev.recIndices r k')) := funext fun _ => rfl
        rw [hCastEq]; exact hSubNoRec0) i
    exact Defeq.retype hE₁ hΓΔ_wf hCleanI (htyI.mono (K₂ := .all) (fun _ _ _ => trivial))
  -- Step 2c: Assemble `extMap (teleAt ev.Φ g) ≡ (Δpos.pi (sortType ...)).subst (toPubPrefix ev g.val _)`!
  have h1 : E₁[stagePref g.val g.isLt.le] ⊢
      extMap P b syn bev (teleAt ev.Φ g) ≡
      (extMapCtx P b syn bev (ev.recTele r)).pi
        (((extTerm P b syn bev t' Level.param).wkClosed).apps
          (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
            (fun i => extMap P b syn bev (ev.recIndices r i)))) typ := by
    have hconvAt := (ev.ann_conv g).symm.trans hconv
    have hSt := (extMap_typeEq P b syn bev hlay (.single ⟨ev.u g, hconvAt⟩)).mono (K₂ := .all) (fun _ _ _ => trivial)
    rw [← hStagePrefEq g.val g.isLt.le] at hSt
    have hEqR : extMap P b syn bev ((ev.recTele r).pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t').apps
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices r)))) =
        (extMapCtx P b syn bev (ev.recTele r)).pi
          (((extTerm P b syn bev t' Level.param).wkClosed).apps
            (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
              (fun i => extMap P b syn bev (ev.recIndices r i)))) := by
      rw [extMap, axMap_pi, axMap_apps]
      congr 1; congr 1
      · exact axMap_const_fam stepSig (extTerm P b syn bev) t' Level.param
      · funext v; cases v using Fin.addCases with
        | left q => simp [Fin.append_left, paramVars, axMap]; rfl
        | right i => simp [Fin.append_right, extMap]
    exact hEqR ▸ hSt
  have hBeta : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
      (((extTerm P b syn bev t' Level.param).wkClosed).apps
        (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
          (fun i => extMap P b syn bev (ev.recIndices r i)))) ≡
      (E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t')
        Level.param (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩)
        (fun i => extMap P b syn bev (ev.recIndices r (i.cast (blockSig_allNindices_toSortIdx P b syn bev t')))) :
      .sort bev.fe.level := by
    have hSubNoRec : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢[.noRec]
        Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
          (fun i => extMap P b syn bev (ev.recIndices r i)) ⊣
        Ctx.map stepSig (bev.fe.params ++ bev.fe.indices t') := by
      intro w
      have hw0 := extMap_defeq P b syn bev hlay (bev.fe.tele_to_exp (hArgs_tele w))
      rw [← hΓΔ_eq] at hw0
      have hsubEq : (fun v => extMap P b syn bev (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices r) v)) =
          Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
            (fun i => extMap P b syn bev (ev.recIndices r i)) := by
        funext v; cases v using Fin.addCases with
        | left q => simp [Fin.append_left, paramVars, extMap, axMap]; rfl
        | right i => simp [Fin.append_right]
      have htyEq : extMap P b syn bev ((((bev.fe.params ++ bev.fe.indices t').map
            (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get w).subst
            (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices r))) =
          (((bev.fe.params ++ bev.fe.indices t').map stepSig).get w).subst
            (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
              (fun i => extMap P b syn bev (ev.recIndices r i))) := by
        rw [extMap, ← axMap_subst, Ctx.get_map, axMap_of_prefix, ← Ctx.get_map]
        exact congrArg (Expr.subst · _) hsubEq
      have hvEq := congrFun hsubEq w
      rw [hvEq, htyEq] at hw0; exact hw0
    have hCastEq : (fun i : Fin (bev.fe.nidx t') =>
          extMap P b syn bev (ev.recIndices r ((i.cast (blockSig_allNindices_toSortIdx P b syn bev t').symm).cast
            (blockSig_allNindices_toSortIdx P b syn bev t')))) =
        (fun i => extMap P b syn bev (ev.recIndices r i)) := funext fun _ => rfl
    have hb := (extTerm_apps_defeqNoRec P b syn bev hlay t'
      (fun q => .var ⟨q.val, by omega⟩)
      (fun i => extMap P b syn bev (ev.recIndices r (i.cast (blockSig_allNindices_toSortIdx P b syn bev t'))))
      (by rw [hCastEq]; exact hSubNoRec)).mono (K₂ := .all) (fun _ _ _ => trivial)
    exact hb
  have hSortCongr : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
      (E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t')
        Level.param (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩)
        (fun i => extMap P b syn bev (ev.recIndices r (i.cast (blockSig_allNindices_toSortIdx P b syn bev t')))) ≡
      ((E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t')
        Level.param psPos κpos).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR) :
      .sort bev.fe.level := by
    have hps : ∀ q : Fin (blockSig P b syn bev).nparams,
        E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
          .var ⟨q.val, by dsimp [blockSig]; omega⟩ ≡ (psPos q).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR) :
          (E₁.get .here).block.paramType Level.param (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩) q := by
      intro q
      have hqEq : (psPos q).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR) = .var ⟨q.val, by dsimp [blockSig]; omega⟩ := by
        have h1 : (⟨q.val, by dsimp [blockSig]; omega⟩ : Var (bev.fe.np + (ev.ordBefore g.val).length + arityR)) =
            (⟨q.val, by have := q.isLt; dsimp [blockSig] at this; omega⟩ : Var (bev.fe.np + (ev.ordBefore g.val).length)).castAdd arityR := Fin.ext rfl
        dsimp only [psPos]; rw [Expr.subst, h1, subst_liftN_castAdd]
        simp [toPubPrefix, show q.val < bev.fe.np from q.isLt]
      rw [hqEq]
      have hget := hIdxSub_exp (Fin.castAdd (bev.fe.nidx t') q)
      simp only [Fin.append_left] at hget
      have htyEq : (((bev.fe.params ++ bev.fe.indices t').map stepSig).get (Fin.castAdd (bev.fe.nidx t') q)).subst
            (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) (fun i => extMap P b syn bev (ev.recIndices r i))) =
          (E₁.get .here).block.paramType Level.param (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩) q := by
        have hca : Fin.castAdd (bev.fe.nidx t') q = q.castLE (Nat.le_add_right _ _) := Fin.ext rfl
        rw [Ctx.map_append, hca, ctx_get_append_left]
        simp only [Inductive.paramType, hParamsEq, Ctx.get_eq_entry_rename _ _ q.val q.isLt rfl,
          Expr.rename_rename, Expr.rename_subst, Expr.instL_param]
        congr 1; funext v; simp [Subst.precomp, Ren.comp]
      rwa [htyEq] at hget
    have hSortGen : ∀ (s1 : (blockSig P b syn bev).SortIdx)
        (κ1 : Fin ((blockSig P b syn bev).allNindices s1) → Expr _ _ _)
        (κ2 : Fin ((blockSig P b syn bev).allNindices s1) → Expr _ _ _),
        (∀ i, E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
          κ1 i ≡ (κ2 i).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR) :
          E₁.allIndexType .here Level.param s1
            (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) κ1 i) →
        E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
          (E₁.get .here).block.sortType .here s1 Level.param
            (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) κ1 ≡
          ((E₁.get .here).block.sortType .here s1 Level.param psPos κ2).subst
            ((toPubPrefix ev g.val g.isLt.le).liftN arityR) : .sort bev.fe.level := by
      intro s1 κ1 κ2 hIC
      cases s1 with
      | inl s' =>
        have hlvl : (E₁.get .here).block.level = bev.fe.level := rfl
        have hInd := Defeq.indDF hps hIC
        simpa only [Inductive.sortType, Expr.subst, Level.inst_id, hlvl] using hInd
      | inr a' =>
        simp only [Inductive.sortType, Expr.subst, Inductive.auxParams_subst]
        have hAuxP : ∀ q, E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
            (E₁.get .here).block.auxParams .here a' Level.param
              (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) q ≡
            (E₁.get .here).block.auxParams .here a' Level.param (fun q => (psPos q).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR)) q :
            (E₁.get (.there (bev.entry a').η)).block.paramType (bev.entry a').us
              ((E₁.get .here).block.auxParams .here a' Level.param
                (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩)) q := by
          intro q
          have hpsEq : (fun q => (psPos q).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR)) =
              (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) := by
            funext q0
            have h1 : (⟨q0.val, Nat.lt_of_lt_of_le q0.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩ : Var (bev.fe.np + (ev.ordBefore g.val).length + arityR)) =
                (⟨q0.val, Nat.lt_of_lt_of_le q0.isLt (Nat.le_add_right _ _)⟩ : Var (bev.fe.np + (ev.ordBefore g.val).length)).castAdd arityR := Fin.ext rfl
            dsimp only [psPos]; rw [Expr.subst, h1, subst_liftN_castAdd]
            simp [toPubPrefix, show q0.val < bev.fe.np from q0.isLt]
          rw [hpsEq]
          have hpa := (auxSort_params_typed P b syn bev a' q).mono (K₂ := .all) (fun _ _ _ => trivial)
          have hwkSub : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
              (fun q : Fin bev.fe.np => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) ⊣
              I.params.map stepSig := by
            intro q0
            have h := hIdxSub_exp (Fin.castAdd (bev.fe.nidx t') q0)
            simp only [Fin.append_left] at h
            have hget : ((bev.fe.params ++ bev.fe.indices t').map stepSig).get (Fin.castAdd (bev.fe.nidx t') q0) =
                ((I.params.map stepSig).get q0).rename (Fin.castAdd (bev.fe.nidx t')) := by
              have hca : Fin.castAdd (bev.fe.nidx t') q0 = q0.castLE (Nat.le_add_right _ _) := Fin.ext rfl
              rw [Ctx.map_append, hca, ctx_get_append_left]; rfl
            rw [hget, Expr.rename_subst] at h
            have hpre : Subst.precomp (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩)
                  (fun i => extMap P b syn bev (ev.recIndices r i))) (Fin.castAdd (bev.fe.nidx t')) =
                (fun q : Fin bev.fe.np => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) := by
              funext u; exact Fin.append_left _ _ u
            rwa [hpre] at h
          have hsub := hpa.substitution hwkSub
          have hEq1 : ∀ q' : Fin (bev.entry a').J.nparams,
              (auxParams P b syn bev a' q').subst
                (fun p : Fin bev.fe.np => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩) =
              (E₁.get .here).block.auxParams .here a' Level.param
                (fun p => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩) q' := by
            intro q'
            have haux : (((E₁.get .here).block.auxSorts a').params q').instSelf .here = auxParams P b syn bev a' q' :=
              expr_instSelf_liftSelf_here (auxParams P b syn bev a' q')
            dsimp only [Inductive.auxParams]; rw [haux, Expr.instL_param]
          let qJ : Fin (bev.entry a').J.nparams := q
          have hsub' : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
              (auxParams P b syn bev a' qJ).subst
                (fun p : Fin bev.fe.np => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩) :
              ((E₁.get (bev.entry a').η.there).block.paramType (bev.entry a').us (auxParams P b syn bev a') qJ).subst
                (fun p : Fin bev.fe.np => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩) := hsub
          have hpt := Inductive.paramType_subst (I := (E₁.get (bev.entry a').η.there).block)
            (ls := (bev.entry a').us) (ps := auxParams P b syn bev a') (f := qJ)
            (fun p : Fin bev.fe.np => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩)
          have hEqFun : (fun i : Fin (bev.entry a').J.nparams => (auxParams P b syn bev a' i).subst
                (fun p : Fin bev.fe.np => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩)) =
              (E₁.get .here).block.auxParams .here a' Level.param
                (fun p => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩) :=
            funext hEq1
          rw [hpt, hEqFun, hEq1 qJ] at hsub'
          exact hsub'
        have hAuxP' : ∀ q, E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
            (E₁.get .here).block.auxParams .here a' Level.param
              (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) q ≡
            (E₁.get .here).block.auxParams .here a' Level.param (fun q => (psPos q).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR)) q :
            (E₁.get ((E₁.get .here).block.auxSorts a').head).block.paramType
              ((E₁.get .here).block.auxLevels a' Level.param)
              ((E₁.get .here).block.auxParams .here a' Level.param
                (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩)) q := by
          intro q
          have h1 := hAuxP q
          have hlsEq : (E₁.get .here).block.auxLevels a' Level.param = (bev.entry a').us := by
            funext k; exact Level.inst_id _
          rw [hlsEq]; exact h1
        have hauxLvl : (E₁.get ((E₁.get .here).block.auxSorts a').head).block.level{(E₁.get .here).block.auxLevels a' Level.param} = bev.fe.level := by
          have hlsEq : (E₁.get .here).block.auxLevels a' Level.param = (bev.entry a').us := by
            funext k; exact Level.inst_id _
          rw [hlsEq]
          have hblk : (E₁.get (.there (bev.entry a').η)).block = (P.E.get (bev.entry a').η).block.map stepSig :=
            block_map preStep (bev.entry a').η
          change (E₁.get (.there (bev.entry a').η)).block.level{(bev.entry a').us} = bev.fe.level
          rw [hblk]; exact (bev.entry a').level_eq
        have hInd := Defeq.indDF (η := ((E₁.get .here).block.auxSorts a').head)
          (s := ((E₁.get .here).block.auxSorts a').sort)
          (ls := (E₁.get .here).block.auxLevels a' Level.param) hAuxP'
          (fun i => hIC (i.cast ((E₁.get .here).block.auxSorts a').nindices_eq))
        rwa [hauxLvl] at hInd
    exact hSortGen (toSortIdx b.types.length syn.registry.length t') _ _ hIdxConv
  have hPi := ctxEquiv_pi_congr hCtxΔ hΓΔ_wf (Relation.TransGen.single ⟨bev.fe.level, hBeta.trans hSortCongr⟩)
  rw [Ctx.pi_subst]
  exact h1.trans hPi

private theorem prim_posGetOrd (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
    ∀ (g : Fin ev.nf) (hordG : ev.isRec g = false) (fPos : Fin arity),
      fPos.val = (ev.ordBefore g.val).length →
      ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
          ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ =
        ((collapseExpr P ev g.val g.isLt.le (ev.ordValAux g hordG)).map stepSig).rename
          (fun v : Var (bev.fe.np + (ev.ordBefore g.val).length) =>
            ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (Nat.le_trans (ev.ordBefore_le_ordFields g.val) (Nat.le_add_right _ _)) bev.fe.np)⟩) := by
  intro I E₁ stepSig ev arity g hordG fPos hfPosVal
  have hfOrd : fPos.val < ev.ordFields.length := hfPosVal ▸ ev.ordBefore_lt_ordFields g hordG
  have hgEq : g = ev.ordFields[fPos.val]'hfOrd := by
    simpa only [hfPosVal] using (ev.ordFields_get_ordBefore g hordG).symm
  rw [Ctx.get_eq_entry_rename _ _ (bev.fe.np + fPos.val) (Nat.add_lt_add_left fPos.isLt bev.fe.np) rfl,
    Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right bev.fe.np fPos.val) (Nat.add_lt_add_left fPos.isLt bev.fe.np)]
  have hEntryOrd : (posFields E₁ .here (.inl s) c).entry (Nat.le_add_right bev.fe.np fPos.val)
        (Nat.add_lt_add_left fPos.isLt bev.fe.np) =
      (((collapseExpr P ev g.val g.isLt.le (ev.ordValAux g hordG)).rename
        (Fin.cast (congrArg (bev.fe.np + ·) hfPosVal.symm))).map stepSig) := by
    have hcastEnt : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
        (h1 : bev.fe.np ≤ bev.fe.np + fPos.val) (h2 : bev.fe.np + fPos.val < n₂),
        Ctx.entry (G.castEnd hn) h1 h2 = Ctx.entry G h1 (hn ▸ h2) := by intro _ _ hn _ _ _; subst hn; rfl
    simp only [posFields, Env.allFieldTele, Ctor.fieldTele]
    rw [hcastEnt, Ctx.entry_append_left _ _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hfOrd bev.fe.np)]
    have hEnt := Ctor.ordinaryFieldTeleAux_entry ((E₁.get .here).block.ctors s c) .here Level.param .var
      ((blockSig P b syn bev).ctors s c).nfields le_rfl ⟨fPos.val, hfOrd⟩
    have hliftId : Subst.liftN (Expr.var : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (blockSig P b syn bev).nparams _) fPos.val = Subst.id := by
      exact subst_liftN_id fPos.val
    rw [Ctor.ordinaryFieldTele, hEnt, hliftId, Expr.instL_param, Expr.subst_id]
    have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
    rw [hblk]
    simp only [Inductive.map, Ctor.map, Field.map, I, blockOf, CtorEv.ordVal]
    congr 1
    have hdep : ∀ (g1 g2 : Fin ev.nf) (hg : g1 = g2) (h1 : ev.isRec g1 = false) (h2 : ev.isRec g2 = false)
        (hc1 : bev.fe.np + (ev.ordBefore g1.val).length = bev.fe.np + fPos.val)
        (hc2 : bev.fe.np + (ev.ordBefore g2.val).length = bev.fe.np + fPos.val),
        (collapseExpr P ev g1.val g1.isLt.le (ev.ordValAux g1 h1)).rename (Fin.cast hc1) =
        (collapseExpr P ev g2.val g2.isLt.le (ev.ordValAux g2 h2)).rename (Fin.cast hc2) := by
      intro g1 _ hg _ _ _ _; subst hg; rfl
    exact hdep _ _ hgEq.symm _ _ _ _
  rw [hEntryOrd, Expr.map_rename, Expr.rename_rename]; rfl

private theorem prim_posGetRec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
    ∀ (rIdx : Fin ev.recFields.length) (fPos : Fin arity),
      fPos.val = ev.ordFields.length + rIdx.val →
      ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
          ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ =
        (primRecPosExpr P b syn bev s c rIdx).rename
          (fun v : Var (bev.fe.np + (ev.ordBefore (ev.recFields[rIdx]).val).length) =>
            ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (Nat.le_trans (ev.ordBefore_le_ordFields (ev.recFields[rIdx]).val) (Nat.le_add_right _ _)) bev.fe.np)⟩) := by
  intro I E₁ ev arity rIdx fPos hfPosVal
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let g := ev.recFields[rIdx]
  have hnp1 : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hnf1 : ((blockSig P b syn bev).ctors s c).nfields = ev.ordFields.length := rfl
  have hnr1 : ((blockSig P b syn bev).ctors s c).nrecFields = ev.recFields.length := rfl
  rw [Ctx.get_eq_entry_rename _ _ (bev.fe.np + fPos.val) (Nat.add_lt_add_left fPos.isLt bev.fe.np) rfl,
    Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right bev.fe.np fPos.val) (Nat.add_lt_add_left fPos.isLt bev.fe.np)]
  have hcastEnt : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
      (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
      (h1 : bev.fe.np ≤ bev.fe.np + fPos.val) (h2 : bev.fe.np + fPos.val < n₂),
      Ctx.entry (G.castEnd hn) h1 h2 = Ctx.entry G h1 (hn ▸ h2) := by intro _ _ hn _ _ _; subst hn; rfl
  simp only [posFields, Env.allFieldTele, Ctor.fieldTele]
  rw [hcastEnt, Ctx.entry_append_right _ _ (Nat.le_add_right _ _)
    (by change bev.fe.np + ev.ordFields.length ≤ bev.fe.np + fPos.val; omega)
    (by change bev.fe.np + fPos.val < bev.fe.np + ev.ordFields.length + ev.recFields.length; have := rIdx.isLt; omega)]
  have hidxEq : bev.fe.np + fPos.val = bev.fe.np + ev.ordFields.length + rIdx.val := by omega
  have hgo : ∀ {p1 p2 : Nat} (hp : p1 = p2)
      (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + ev.ordFields.length) (bev.fe.np + ev.ordFields.length + ev.recFields.length))
      (h1 : bev.fe.np + ev.ordFields.length ≤ p1) (h2 : p1 < bev.fe.np + ev.ordFields.length + ev.recFields.length),
      Ctx.entry G h1 h2 = (Ctx.entry G (hp ▸ h1) (hp ▸ h2)).rename (Fin.cast hp.symm) := by
    intro p1 p2 hp _ _ _; subst hp; exact (Expr.rename_id _).symm
  rw [hgo hidxEq]
  have hRecEnt : Ctx.entry (p := bev.fe.np + ev.ordFields.length + rIdx.val)
      (((E₁.get .here).block.ctors s c).recursiveFieldTeleAux (E₁.get .here).block .here Level.param
        (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields)
        (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0)
        ((blockSig P b syn bev).ctors s c).nrecFields le_rfl)
      (Nat.le_add_right _ _) (Nat.add_lt_add_left rIdx.isLt _) =
      ((((E₁.get .here).block.ctors s c).recursive rIdx).instantiatedType (E₁.get .here).block .here Level.param
        (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields) Subst.id).rename (Fin.castAdd rIdx.val) := by
    have hSubId : Fin.append (fun i : Fin (blockSig P b syn bev).nparams =>
          (Expr.var i : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (blockSig P b syn bev).nparams).wkN ((blockSig P b syn bev).ctors s c).nfields)
        (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0) = Subst.id := by
      funext v; cases v using Fin.addCases with
      | left q => simp [Fin.append_left, Expr.wkN_eq_rename, Subst.id]; rfl
      | right f => simp [Fin.append_right, Expr.boundVars, Subst.id]
    simp only [Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes]
    rw [hSubId, Expr.wkN_eq_rename]; rfl
  rw [hRecEnt, Expr.rename_rename, Expr.rename_rename]
  have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
  have hInstEq : (((E₁.get .here).block.ctors s c).recursive rIdx).instantiatedType (E₁.get .here).block .here Level.param
        (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields) Subst.id =
      ((((collapseTele P ev g.val g.isLt.le (ev.recTele rIdx)).map stepSig).pi
        ((E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length (ev.recTargetFin rIdx))
          Level.param (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩)
          (fun i => ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
            (ev.recIndices rIdx (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).subst
            ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity rIdx))).map stepSig))).rename
        (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np))) := by
    simp only [RecField.instantiatedType, RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id,
      Ctx.instL_param, ctx_pi_rename]
    have htele : (((E₁.get .here).block.ctors s c).recursive rIdx).tele =
        Ctx.renameN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np))
          ((collapseTele P ev g.val g.isLt.le (ev.recTele rIdx)).map stepSig) := by
      rw [hblk]; simp only [Inductive.map, Ctor.map, RecField.map, I, blockOf, ctx_map_renameN]; rfl
    have hidxF : ∀ i, ((((E₁.get .here).block.ctors s c).recursive rIdx).indices i).instSelf .here =
        (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
          (ev.recIndices rIdx (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).subst
          ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity rIdx))).map stepSig).rename
          (Ren.liftN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np)) (ev.recArity rIdx)) := by
      intro i; rw [hblk]
      simp only [Inductive.map, Ctor.map, RecField.map, I, blockOf]
      have hstep := expr_instSelf_liftSelf_here (σ := blockSig P b syn bev)
        ((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
          (ev.recIndices rIdx (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).subst
          ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity rIdx))).rename
          (Ren.liftN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np)) (ev.recArity rIdx))).map stepSig)
      simpa only [Expr.map_rename] using hstep
    rw [htele, sortType_rename]; congr 1; congr 1
    · funext q
      have h1 : (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩ : Var (bev.fe.np + (ev.ordBefore g.val).length + ev.recArity rIdx)) =
          (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ : Var (bev.fe.np + (ev.ordBefore g.val).length)).castAdd (ev.recArity rIdx) := Fin.ext rfl
      rw [h1, Expr.rename, ren_liftN_castAdd, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename]; rfl
    · funext i; rw [Expr.instL_param]; exact hidxF i
  rw [hInstEq, Expr.rename_rename]; rfl

private theorem blockSig_allCtorArity_inl (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    (blockSig P b syn bev).allCtorArity (.inl s) c =
      (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf :=
  (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields

private def primPrefixVar {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {s : Fin b.types.length} {c : Fin (b.types[s]).ctors.length}
    {m : Nat} (hm : m ≤ (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (v : Var (bev.fe.np + m)) :
    Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c) :=
  ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (hm.trans (blockSig_allCtorArity_inl P b syn bev s c).symm.le) bev.fe.np)⟩

private abbrev primToPubI (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c)
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c) :=
  let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
  fun v =>
    if h : v.val < (blockSig P b syn bev).nparams then .var v
    else .var ⟨(blockSig P b syn bev).nparams + (p.toLean ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).val,
      by have := (p.toLean ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).isLt; omega⟩

private abbrev primToPosI (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c)
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c) :=
  let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
  fun v =>
    if h : v.val < (blockSig P b syn bev).nparams then .var v
    else .var ⟨(blockSig P b syn bev).nparams + (p.toMeta ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).val,
      by have := (p.toMeta ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).isLt; omega⟩

private theorem prim_stageEntry_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let dec := blockDecor P b syn bev
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := dec.ctorPerm (.inl s) c
    let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
    let stageCtx : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (bev.fe.np + ev.nf) :=
      I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ
    ∀ (f : Fin arity), f.val < ev.ordFields.length →
      E₁[stageCtx] ⊢ stageCtx.get ⟨bev.fe.np + (p.toLean f).val, Nat.add_lt_add_left ((p.toLean f).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩ ≡
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst
          (fun w => (primToPubI P b syn bev s c w).rename (Fin.cast (congrArg (bev.fe.np + ·) ev.ordFields_add_recFields))) typ := by
  intro I E₁ stepSig dec ev p arity stageCtx f hfOrd
  have hArityNf : arity = ev.nf := ev.ordFields_add_recFields
  have hStagePrefWF := primStagePref_wf P b syn bev hlay s c
  have hOrdPhase := prim_ordPhase P b syn bev hlay s c
  have hPosGetOrd := prim_posGetOrd P b syn bev s c
  let stagePref := primStagePref P b syn bev s c
  let toPubI := primToPubI P b syn bev s c
  let g : Fin ev.nf := (p.toLean f).cast hArityNf
  have hwkSub : E₁[stageCtx] ⊢ (fun v : Var (bev.fe.np + g.val) => .var (v.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega))) ⊣ stagePref g.val g.isLt.le := by
    intro v
    have hget : stageCtx.get (v.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega)) =
        ((stagePref g.val g.isLt.le).get v).rename (Fin.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega)) := by
      exact (ctx_get_teleTake_castLE (I.params.map stepSig) (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le v).symm
    rw [← Expr.subst_vars] at hget; rw [← hget]
    exact (by
      have := hStagePrefWF ev.nf le_rfl
      dsimp only [stagePref, primStagePref] at this
      rwa [teleTake_full] at this : E₁[stageCtx] ⊢ ok).var (v.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega))
  have hgEq : g = ev.ordFields[f.val]'hfOrd := by
    apply Fin.ext
    change (ev.stablePerm.toLean f).val = (ev.ordFields[f.val]'hfOrd).val
    simp only [CtorEv.stablePerm, Fin.val_cast, hfOrd, ↓reduceDIte]
  have hordG : ev.isRec g = false := hgEq ▸ ev.ordFields_get_isRec ⟨f.val, hfOrd⟩
  have h1 := ((hOrdPhase ev.nf le_rfl).2 g g.isLt hordG).substitution hwkSub
  have hL : (extMap P b syn bev (teleAt ev.Φ g)).subst (fun v : Var (bev.fe.np + g.val) => .var (v.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega))) =
      stageCtx.get ⟨bev.fe.np + (p.toLean f).val, Nat.add_lt_add_left ((p.toLean f).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩ := by
    rw [Expr.subst_vars, Ctx.get_eq_entry_rename _ _ (bev.fe.np + g.val) (Nat.add_lt_add_left g.isLt _) rfl,
      Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right bev.fe.np g.val) (Nat.add_lt_add_left g.isLt _)]
    congr 1; rw [extMap, extMapCtx, axMapCtx_entry, teleTake_entry]
  have hR : (((collapseExpr P ev g.val g.isLt.le (ev.ordValAux g hordG)).map stepSig).subst
        (toPubPrefix ev g.val g.isLt.le)).subst (fun v : Var (bev.fe.np + g.val) => .var (v.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega))) =
      (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst
        (fun w => (toPubI w).rename (Fin.cast (congrArg (bev.fe.np + ·) hArityNf))) := by
    rw [Expr.subst_subst]
    have hfOrdBefore : (ev.ordBefore g.val).length = f.val := by
      rw [hgEq]; exact ev.ordBefore_ordFields_get ⟨f.val, hfOrd⟩
    rw [hPosGetOrd g hordG f hfOrdBefore.symm, Expr.rename_subst]
    congr 1; funext v
    by_cases hvp : v.val < bev.fe.np
    · simp [Subst.comp, Subst.precomp, toPubPrefix, toPubI, primToPubI, hvp]
    · simp only [Subst.comp, Subst.precomp, toPubPrefix, toPubI, primToPubI, hvp, ↓reduceDIte, Expr.subst, Expr.rename]
      have hf1 : v.val - bev.fe.np < (ev.ordBefore g.val).length := by omega
      have hEq1 := congrArg Fin.val (ordBefore_getElem_eq_ordFields ev g.val (v.val - bev.fe.np) hf1).1
      have hlt2 : v.val - bev.fe.np < ev.ordFields.length := by omega
      have hpEq : (p.toLean ⟨v.val - bev.fe.np, Nat.lt_of_lt_of_le hlt2 (Nat.le_add_right _ _)⟩).val = (ev.ordFields[v.val - bev.fe.np]'hlt2).val := by
        change (ev.stablePerm.toLean ⟨v.val - bev.fe.np, Nat.lt_of_lt_of_le hlt2 (Nat.le_add_right _ _)⟩).val = _
        simp only [CtorEv.stablePerm, Fin.val_cast, hlt2, ↓reduceDIte]
      exact congrArg Expr.var (Fin.ext (by change bev.fe.np + ((ev.ordBefore g.val)[v.val - bev.fe.np]'hf1).val = bev.fe.np + (p.toLean _).val; rw [hpEq, hEq1]))
  rwa [hL, hR] at h1

private theorem prim_stageEntry_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let dec := blockDecor P b syn bev
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := dec.ctorPerm (.inl s) c
    let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
    let stageCtx : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (bev.fe.np + ev.nf) :=
      I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ
    ∀ (f : Fin arity), ¬ f.val < ev.ordFields.length →
      E₁[stageCtx] ⊢ stageCtx.get ⟨bev.fe.np + (p.toLean f).val, Nat.add_lt_add_left ((p.toLean f).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩ ≡
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst
          (fun w => (primToPubI P b syn bev s c w).rename (Fin.cast (congrArg (bev.fe.np + ·) ev.ordFields_add_recFields))) typ := by
  intro I E₁ stepSig dec ev p arity stageCtx f hfOrd
  have hArityNf : arity = ev.nf := ev.ordFields_add_recFields
  have hStagePrefWF := primStagePref_wf P b syn bev hlay s c
  have hRecPhase := prim_recPhase P b syn bev hlay s c
  have hPosGetRec := prim_posGetRec P b syn bev s c
  let stagePref := primStagePref P b syn bev s c
  let toPubI := primToPubI P b syn bev s c
  let rIdx : Fin ev.recFields.length := ⟨f.val - ev.ordFields.length, by have := f.isLt; change f.val < ev.ordFields.length + ev.recFields.length at this; omega⟩
  let gR : Fin ev.nf := ev.recFields[rIdx]
  have hgEq : (p.toLean f).val = gR.val := by
    change (ev.stablePerm.toLean f).val = (ev.recFields[rIdx]).val
    simp only [CtorEv.stablePerm, Fin.val_cast, hfOrd, ↓reduceDIte]; rfl
  have hwkSubR : E₁[stageCtx] ⊢ (fun v : Var (bev.fe.np + gR.val) =>
      .var (v.castLE (show bev.fe.np + gR.val ≤ bev.fe.np + ev.nf by omega))) ⊣
      stagePref gR.val gR.isLt.le := by
    intro v
    have hget : stageCtx.get (v.castLE (show bev.fe.np + gR.val ≤ bev.fe.np + ev.nf by omega)) =
        ((stagePref gR.val gR.isLt.le).get v).rename (Fin.castLE (show bev.fe.np + gR.val ≤ bev.fe.np + ev.nf by omega)) := by
      exact (ctx_get_teleTake_castLE (I.params.map stepSig) (extMapCtx P b syn bev ev.Φ) gR.val gR.isLt.le v).symm
    rw [← Expr.subst_vars] at hget; rw [← hget]
    exact (by
      have := hStagePrefWF ev.nf le_rfl
      dsimp only [stagePref, primStagePref] at this
      rwa [teleTake_full] at this : E₁[stageCtx] ⊢ ok).var (v.castLE (show bev.fe.np + gR.val ≤ bev.fe.np + ev.nf by omega))
  have h1 := (hRecPhase rIdx).substitution hwkSubR
  have hL : (extMap P b syn bev (teleAt ev.Φ gR)).subst
        (fun v : Var (bev.fe.np + gR.val) => .var (v.castLE (show bev.fe.np + gR.val ≤ bev.fe.np + ev.nf by omega))) =
      stageCtx.get ⟨bev.fe.np + (p.toLean f).val, Nat.add_lt_add_left ((p.toLean f).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩ := by
    have hidx : (⟨bev.fe.np + (p.toLean f).val, Nat.add_lt_add_left ((p.toLean f).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩ : Var (bev.fe.np + ev.nf)) =
        ⟨bev.fe.np + gR.val, Nat.add_lt_add_left gR.isLt bev.fe.np⟩ := Fin.ext (by simp [hgEq])
    rw [hidx, Expr.subst_vars, Ctx.get_eq_entry_rename _ _ (bev.fe.np + gR.val) (Nat.add_lt_add_left gR.isLt _) rfl,
      Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right bev.fe.np gR.val) (Nat.add_lt_add_left gR.isLt _)]
    congr 1; rw [extMap, extMapCtx, axMapCtx_entry, teleTake_entry]
  have hR : ((primRecPosExpr P b syn bev s c rIdx).subst
        (toPubPrefix ev gR.val gR.isLt.le)).subst
        (fun v : Var (bev.fe.np + gR.val) => .var (v.castLE (show bev.fe.np + gR.val ≤ bev.fe.np + ev.nf by omega))) =
      (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst
        (fun w => (toPubI w).rename (Fin.cast (congrArg (bev.fe.np + ·) hArityNf))) := by
    rw [Expr.subst_subst]
    rw [hPosGetRec rIdx f (by change f.val = ev.ordFields.length + (f.val - ev.ordFields.length); omega), Expr.rename_subst]
    congr 1; funext v
    by_cases hvp : v.val < bev.fe.np
    · simp [Subst.comp, Subst.precomp, toPubPrefix, toPubI, primToPubI, hvp]
    · simp only [Subst.comp, Subst.precomp, toPubPrefix, toPubI, primToPubI, hvp, ↓reduceDIte, Expr.subst, Expr.rename]
      have hf1 : v.val - bev.fe.np < (ev.ordBefore gR.val).length := by omega
      have hEq1 := congrArg Fin.val (ordBefore_getElem_eq_ordFields ev gR.val (v.val - bev.fe.np) hf1).1
      have hlt2 : v.val - bev.fe.np < ev.ordFields.length :=
        Nat.lt_of_lt_of_le hf1 (ev.ordBefore_le_ordFields _)
      have hpEq : (p.toLean ⟨v.val - bev.fe.np, Nat.lt_of_lt_of_le hlt2 (Nat.le_add_right _ _)⟩).val = (ev.ordFields[v.val - bev.fe.np]'hlt2).val := by
        change (ev.stablePerm.toLean ⟨v.val - bev.fe.np, Nat.lt_of_lt_of_le hlt2 (Nat.le_add_right _ _)⟩).val = _
        simp only [CtorEv.stablePerm, Fin.val_cast, hlt2, ↓reduceDIte]
      exact congrArg Expr.var (Fin.ext (by change bev.fe.np + ((ev.ordBefore gR.val)[v.val - bev.fe.np]'hf1).val = bev.fe.np + (p.toLean _).val; rw [hpEq, hEq1]))
  rwa [hL, hR] at h1

private theorem prim_stageEntry (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let dec := blockDecor P b syn bev
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := dec.ctorPerm (.inl s) c
    let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
    let stageCtx : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (bev.fe.np + ev.nf) :=
      I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ
    ∀ (f : Fin arity),
      E₁[stageCtx] ⊢ stageCtx.get ⟨bev.fe.np + (p.toLean f).val, Nat.add_lt_add_left ((p.toLean f).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩ ≡
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst
          (fun w => (primToPubI P b syn bev s c w).rename (Fin.cast (congrArg (bev.fe.np + ·) ev.ordFields_add_recFields))) typ := by
  intro I E₁ stepSig dec ev p arity stageCtx f
  by_cases hfOrd : f.val < ev.ordFields.length
  · exact prim_stageEntry_ord P b syn bev hlay s c f hfOrd
  · exact prim_stageEntry_rec P b syn bev hlay s c f hfOrd

private theorem prim_toPosStage_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
    ∀ (g : Fin ev.nf), ev.isRec g = false →
      (E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) ⊣
        primStagePref P b syn bev s c g.val g.isLt.le) →
      let fPos := p.toMeta (g.cast ev.ordFields_add_recFields.symm)
      E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (extMap P b syn bev (teleAt ev.Φ g)).subst (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) ≡
        ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
          ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ typ := by
  intro I E₁ ev p g hordG hSubPrev fPos
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hArityNf : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  have h1 := ((prim_ordPhase P b syn bev hlay s c ev.nf le_rfl).2 g g.isLt hordG).substitution hSubPrev
  have hR : (((collapseExpr P ev g.val g.isLt.le (ev.ordValAux g hordG)).map stepSig).subst
        (toPubPrefix ev g.val g.isLt.le)).subst (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) =
      ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
        ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ := by
    rw [Expr.subst_subst]
    have hfPosVal : fPos.val = (ev.ordBefore g.val).length := by
      change (ev.stablePerm.toMeta (g.cast hArityNf.symm)).val = _
      have hgC : (g.cast hArityNf.symm).cast hArityNf = g := rfl
      simp [CtorEv.stablePerm, hgC, hordG]
    rw [prim_posGetOrd P b syn bev s c g hordG fPos hfPosVal, ← Expr.subst_vars]
    congr 1; funext v
    by_cases hvp : v.val < bev.fe.np
    · simp [Subst.comp, toPubPrefix, primToPosI, primPrefixVar, hvp]
    · simp only [Subst.comp, toPubPrefix, primToPosI, primPrefixVar, hvp, ↓reduceDIte, Expr.subst,
        show ¬ (bev.fe.np + ((ev.ordBefore g.val)[v.val - bev.fe.np]'(by omega)).val < bev.fe.np) by omega,
        Nat.add_sub_cancel_left]
      have hf1 : v.val - bev.fe.np < (ev.ordBefore g.val).length := by omega
      have hEq1 := (ordBefore_getElem_eq_ordFields ev g.val (v.val - bev.fe.np) hf1).1
      have hltOrd : v.val - bev.fe.np < ev.ordFields.length :=
        Nat.lt_of_lt_of_le hf1 (ev.ordBefore_le_ordFields g.val)
      have htoMeta : (p.toMeta ⟨((ev.ordBefore g.val)[v.val - bev.fe.np]'hf1).val,
          Nat.lt_of_lt_of_eq ((ev.ordBefore g.val)[v.val - bev.fe.np]'hf1).isLt hArityNf.symm⟩).val = v.val - bev.fe.np := by
        have hOrdE := ev.ordFields_get_isRec ⟨v.val - bev.fe.np, hltOrd⟩
        have hPosE := ev.ordBefore_ordFields_get ⟨v.val - bev.fe.np, hltOrd⟩
        have hFinEq : (⟨((ev.ordBefore g.val)[v.val - bev.fe.np]'hf1).val,
            Nat.lt_of_lt_of_eq ((ev.ordBefore g.val)[v.val - bev.fe.np]'hf1).isLt hArityNf.symm⟩ : Fin _).cast hArityNf =
            ev.ordFields[v.val - bev.fe.np]'hltOrd := Fin.ext (congrArg Fin.val hEq1.symm)
        change (ev.stablePerm.toMeta _).val = _
        simp only [CtorEv.stablePerm, hFinEq]
        have hOrdE' : ev.isRec (ev.ordFields[v.val - bev.fe.np]'hltOrd) = false := hOrdE
        rw [dite_eq_left hOrdE']
        exact hPosE
      exact congrArg Expr.var (Fin.ext (by change bev.fe.np + (p.toMeta _).val = v.val; rw [htoMeta]; omega))
  rwa [hR] at h1

private theorem prim_toPosStage_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
    ∀ (rIdx : Fin ev.recFields.length),
      let g := ev.recFields[rIdx]
      (E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) ⊣
        primStagePref P b syn bev s c g.val g.isLt.le) →
      let fPos := p.toMeta (g.cast ev.ordFields_add_recFields.symm)
      E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (extMap P b syn bev (teleAt ev.Φ g)).subst (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) ≡
        ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
          ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ typ := by
  intro I E₁ ev p rIdx g hSubPrev fPos
  have hArityNf : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  have hrecG : ev.isRec g = true := ev.recFields_get_isRec rIdx
  have hordG : ev.isRec g ≠ false := by rw [hrecG]; decide
  have h1 := (prim_recPhase P b syn bev hlay s c rIdx).substitution hSubPrev
  have hR : ((primRecPosExpr P b syn bev s c rIdx).subst
        (toPubPrefix ev g.val g.isLt.le)).subst
        (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) =
      ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
        ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ := by
    rw [Expr.subst_subst]
    have hfPosVal : fPos.val = ev.ordFields.length + rIdx.val := by
      change (ev.stablePerm.toMeta (g.cast hArityNf.symm)).val = _
      have hgC : (g.cast hArityNf.symm).cast hArityNf = g := rfl
      have hrb : (ev.recBefore g.val).length = rIdx.val := ev.recBefore_recFields_get rIdx
      simp [CtorEv.stablePerm, hgC, hordG, hrb]
    rw [prim_posGetRec P b syn bev s c rIdx fPos hfPosVal, ← Expr.subst_vars]
    congr 1; funext v
    by_cases hvp : v.val < bev.fe.np
    · simp [Subst.comp, toPubPrefix, primToPosI, primPrefixVar, hvp]
    · simp only [Subst.comp, toPubPrefix, primToPosI, primPrefixVar, hvp, ↓reduceDIte, Expr.subst,
        show ¬ (bev.fe.np + ((ev.ordBefore g.val)[v.val - bev.fe.np]'(by omega)).val < bev.fe.np) by omega,
        Nat.add_sub_cancel_left]
      have hf1 : v.val - bev.fe.np < (ev.ordBefore g.val).length := by omega
      have hEq1 := (ordBefore_getElem_eq_ordFields ev g.val (v.val - bev.fe.np) hf1).1
      have hltOrd : v.val - bev.fe.np < ev.ordFields.length :=
        Nat.lt_of_lt_of_le hf1 (ev.ordBefore_le_ordFields g.val)
      have htoMeta : (p.toMeta ⟨((ev.ordBefore g.val)[v.val - bev.fe.np]'hf1).val,
          Nat.lt_of_lt_of_eq ((ev.ordBefore g.val)[v.val - bev.fe.np]'hf1).isLt hArityNf.symm⟩).val = v.val - bev.fe.np := by
        have hOrdE := ev.ordFields_get_isRec ⟨v.val - bev.fe.np, hltOrd⟩
        have hPosE := ev.ordBefore_ordFields_get ⟨v.val - bev.fe.np, hltOrd⟩
        have hFinEq : (⟨((ev.ordBefore g.val)[v.val - bev.fe.np]'hf1).val,
            Nat.lt_of_lt_of_eq ((ev.ordBefore g.val)[v.val - bev.fe.np]'hf1).isLt hArityNf.symm⟩ : Fin _).cast hArityNf =
            ev.ordFields[v.val - bev.fe.np]'hltOrd := Fin.ext (congrArg Fin.val hEq1.symm)
        change (ev.stablePerm.toMeta _).val = _
        simp only [CtorEv.stablePerm, hFinEq]
        have hOrdE' : ev.isRec (ev.ordFields[v.val - bev.fe.np]'hltOrd) = false := hOrdE
        rw [dite_eq_left hOrdE']
        exact hPosE
      exact congrArg Expr.var (Fin.ext (by change bev.fe.np + (p.toMeta _).val = v.val; rw [htoMeta]; omega))
  rwa [hR] at h1

private theorem prim_toPosStage (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    ∀ (m : Nat) (hm : m ≤ ev.nf),
      E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (fun v : Var (bev.fe.np + m) => primToPosI P b syn bev s c (primPrefixVar hm v)) ⊣
        primStagePref P b syn bev s c m hm := by
  intro I E₁ ev
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let dec := blockDecor P b syn bev
  let p := dec.ctorPerm (.inl s) c
  let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hArityNf : arity = ev.nf := ev.ordFields_add_recFields
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  have hPosCtxWF : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢ ok := by
    have h1 := (ctorCanonVarsR (hE₁.inductiveWF .here) (s := s) (c := c) (ls := (Level.param : Fin syn.universes.length → Level syn.universes.length))).1
    have hEq : (E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c =
        (E₁.get .here).block.params{(Level.param : Fin syn.universes.length → Level syn.universes.length)} ++
          ((((E₁.get .here).block.ctors s c).fieldTele (E₁.get .here).block .here Level.param .var).castEnd (Nat.add_assoc ..)) := by
      simp [posFields, Ctx.instL_param, Env.allFieldTele]
    rwa [hEq]
  let stagePref := primStagePref P b syn bev s c
  let toPosI := primToPosI P b syn bev s c
  intro m; induction m with
  | zero =>
    intro hm v
    have hvp : v.val < bev.fe.np := by omega
    have hst0 : stagePref 0 hm = I.params.map stepSig := by dsimp only [stagePref, primStagePref]; rw [teleTake_zero]; rfl
    simp only [primToPosI, primPrefixVar, show v.val < (blockSig P b syn bev).nparams from hvp, ↓reduceDIte]
    have hget : ((primStagePref P b syn bev s c 0 hm).get v).subst (fun w : Var (bev.fe.np + 0) => primToPosI P b syn bev s c (primPrefixVar hm w)) =
        ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get (primPrefixVar hm v) := by
      have hv1 : primPrefixVar hm v = (⟨v.val, hvp⟩ : Var (blockSig P b syn bev).nparams).castLE (Nat.le_add_right _ _) := Fin.ext rfl
      rw [show primStagePref P b syn bev s c 0 hm = I.params.map stepSig from hst0, ← hParamsEq, hv1, ctx_get_append_left]
      rw [← Expr.subst_vars]; congr 1; funext u
      simp [primToPosI, primPrefixVar, show u.val < (blockSig P b syn bev).nparams from u.isLt]; rfl
    change E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢ Expr.var (primPrefixVar hm v) :
      ((primStagePref P b syn bev s c 0 hm).get v).subst (fun w : Var (bev.fe.np + 0) => primToPosI P b syn bev s c (primPrefixVar hm w))
    rw [hget]; exact hPosCtxWF.var (primPrefixVar hm v)
  | succ m ihm =>
    intro hm
    have hSubPrev := ihm (Nat.le_of_succ_le hm)
    let g : Fin ev.nf := ⟨m, hm⟩
    have hStageSucc : primStagePref P b syn bev s c (m + 1) hm =
        (primStagePref P b syn bev s c m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g)) := by
      dsimp only [primStagePref]; rw [teleTake_succ _ g]
      change (I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) m _).snoc _ = _
      congr 1; rw [extMap, extMapCtx, axMapCtx_entry]
    let fPos : Fin arity := p.toMeta (g.cast hArityNf.symm)
    have hLastConv : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (extMap P b syn bev (teleAt ev.Φ g)).subst (fun w : Var (bev.fe.np + m) => toPosI (primPrefixVar (Nat.le_of_succ_le hm) w)) ≡
        ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
          ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ typ := by
      by_cases hordG : ev.isRec g = false
      · exact prim_toPosStage_ord P b syn bev hlay s c g hordG hSubPrev
      · have hrecG : ev.isRec g = true := Bool.eq_true_of_not_eq_false hordG
        let rIdx : Fin ev.recFields.length := ⟨(ev.recBefore g.val).length, ev.recBefore_lt_recFields g hrecG⟩
        have hgEq : ev.recFields[rIdx] = g := ev.recFields_get_recBefore g hrecG
        have hSubPrevR : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
            (fun w : Var (bev.fe.np + (ev.recFields[rIdx]).val) => toPosI (primPrefixVar (ev.recFields[rIdx]).isLt.le w)) ⊣
            stagePref (ev.recFields[rIdx]).val (ev.recFields[rIdx]).isLt.le := by
          have hgoS : ∀ (g1 g2 : Fin ev.nf) (hg : g1 = g2),
              (E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
                (fun v : Var (bev.fe.np + g1.val) => toPosI (primPrefixVar g1.isLt.le v)) ⊣ stagePref g1.val g1.isLt.le) →
              E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
                (fun v : Var (bev.fe.np + g2.val) => toPosI (primPrefixVar g2.isLt.le v)) ⊣ stagePref g2.val g2.isLt.le := by
            intro g1 _ hg h; subst hg; exact h
          exact hgoS g (ev.recFields[rIdx]) hgEq.symm hSubPrev
        have hgo : ∀ (g1 g2 : Fin ev.nf) (hg : g1 = g2),
            (E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
              (extMap P b syn bev (teleAt ev.Φ g1)).subst (fun w : Var (bev.fe.np + g1.val) => toPosI (primPrefixVar g1.isLt.le w)) ≡
              ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
                ⟨bev.fe.np + (p.toMeta (g1.cast hArityNf.symm)).val, Nat.add_lt_add_left (p.toMeta (g1.cast hArityNf.symm)).isLt bev.fe.np⟩ typ) →
            E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
              (extMap P b syn bev (teleAt ev.Φ g2)).subst (fun w : Var (bev.fe.np + g2.val) => toPosI (primPrefixVar g2.isLt.le w)) ≡
              ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
                ⟨bev.fe.np + (p.toMeta (g2.cast hArityNf.symm)).val, Nat.add_lt_add_left (p.toMeta (g2.cast hArityNf.symm)).isLt bev.fe.np⟩ typ := by
          intro g1 _ hg h; subst hg; exact h
        exact hgo (ev.recFields[rIdx]) g hgEq (prim_toPosStage_rec P b syn bev hlay s c rIdx hSubPrevR)
    intro v; rw [hStageSucc]
    cases v using Fin.lastCases with
    | last =>
      have hnotp : ¬ (bev.fe.np + m < bev.fe.np) := by omega
      have hEqL : primToPosI P b syn bev s c (primPrefixVar hm (Fin.last (bev.fe.np + m))) =
          .var ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ := by
        simp only [primToPosI, primPrefixVar, Fin.val_last, show ¬ (bev.fe.np + m < (blockSig P b syn bev).nparams) from hnotp, ↓reduceDIte]
        apply congrArg Expr.var; apply Fin.ext
        have harg : (⟨bev.fe.np + m - (blockSig P b syn bev).nparams, by change bev.fe.np + m - bev.fe.np < arity; omega⟩ : Fin arity) = g.cast hArityNf.symm :=
          Fin.ext (by change bev.fe.np + m - bev.fe.np = m; omega)
        change bev.fe.np + (p.toMeta _).val = bev.fe.np + fPos.val
        rw [harg]
      change E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        primToPosI P b syn bev s c (primPrefixVar hm (Fin.last (bev.fe.np + m))) :
        (((primStagePref P b syn bev s c m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g))).get (Fin.last (bev.fe.np + m))).subst
          (fun v => primToPosI P b syn bev s c (primPrefixVar hm v))
      rw [hEqL, Ctx.get_last, Expr.wk, Expr.wkFrom, Expr.rename_subst]
      have hsub : (extMap P b syn bev (teleAt ev.Φ g)).subst
            (Subst.precomp (fun v => primToPosI P b syn bev s c (primPrefixVar hm v)) (Ren.wkFrom (bev.fe.np + m))) =
          (extMap P b syn bev (teleAt ev.Φ g)).subst (fun w : Var (bev.fe.np + m) => toPosI (primPrefixVar (Nat.le_of_succ_le hm) w)) := by
        congr 1; funext w; simp [Subst.precomp, Ren.wkFrom, primPrefixVar, toPosI]
      rw [hsub]
      exact hLastConv.symm.conv (hPosCtxWF.var ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩)
    | cast v =>
      change E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        primToPosI P b syn bev s c (primPrefixVar hm v.castSucc) :
        (((primStagePref P b syn bev s c m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g))).get v.castSucc).subst
          (fun v => primToPosI P b syn bev s c (primPrefixVar hm v))
      rw [Ctx.get_castSucc, Expr.wk, Expr.wkFrom, Expr.rename_subst]
      have hsub : ((primStagePref P b syn bev s c m (Nat.le_of_succ_le hm)).get v).subst
            (Subst.precomp (fun w => primToPosI P b syn bev s c (primPrefixVar hm w)) (Ren.wkFrom (bev.fe.np.add m))) =
          ((primStagePref P b syn bev s c m (Nat.le_of_succ_le hm)).get v).subst (fun w : Var (bev.fe.np + m) => primToPosI P b syn bev s c (primPrefixVar (Nat.le_of_succ_le hm) w)) := by
        congr 1; funext w; simp [Subst.precomp, Ren.wkFrom, primPrefixVar]
      rw [hsub]; exact hSubPrev v

/-- **Primary `RowFieldExchange` (`blockOf_primary_rowFieldExchange`):** IT §8 X for primary
constructors `(.inl s, c)`, assembling Phase 3 from `prim_ordPhase` and `prim_recPhase`. -/
theorem blockOf_primary_rowFieldExchange (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    RowFieldExchange (P.E.snoc (.inductive (blockOf P b syn bev))) .here
      (blockDecor P b syn bev) (.inl s) c := by
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  let dec := blockDecor P b syn bev
  let j := Fin.castAdd syn.registry.length s
  let cExp := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  let p := dec.ctorPerm (.inl s) c
  let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hArityNf : arity = ev.nf := ev.ordFields_add_recFields
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  let stageCtx : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (bev.fe.np + ev.nf) :=
    I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ
  let stagePref := primStagePref P b syn bev s c
  have hStagePrefWF := primStagePref_wf P b syn bev hlay s c
  have hStagePub : CtxEquiv E₁ stageCtx
      (I.params.map stepSig ++ (dec.srcFields (.inl s) c).castEnd (congrArg (bev.fe.np + ·) hArityNf)) := by
    have h1 := prim_ctxEquivNoRec P b syn bev hlay s c
    have hweaken : ∀ {n : Nat} {G₁ G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
        CtxEquivNoRec P.E I G₁ G₂ → CtxEquiv E₁ G₁ G₂ := by
      intro n G₁ G₂ h
      induction h with
      | nil => exact .nil
      | snoc _ ht ih => exact .snoc ih (ht.mono (K₂ := .all) (fun _ _ _ => trivial))
    exact hweaken h1
  have hPubCtxWF : E₁[(E₁.get .here).block.params ++ dec.srcFields (.inl s) c] ⊢ ok := by
    rw [hParamsEq]
    have hStageFullWF : E₁[stageCtx] ⊢ ok := by
      have h1 := hStagePrefWF ev.nf le_rfl
      dsimp only [stagePref, primStagePref] at h1
      rwa [teleTake_full] at h1
    have h1 := ctxEquiv_wf_right hStagePub hStageFullWF
    have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
        (E₁[G₁ ++ G₂.castEnd hn] ⊢ ok) → (E₁[G₁ ++ G₂] ⊢ ok) := by
      intro _ _ hn _ _ h; subst hn; exact h
    exact hcast (congrArg (bev.fe.np + ·) hArityNf) _ _ h1
  have hPosCtxWF : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢ ok := by
    have h1 := (ctorCanonVarsR (hE₁.inductiveWF .here) (s := s) (c := c) (ls := (Level.param : Fin syn.universes.length → Level syn.universes.length))).1
    have hEq : (E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c =
        (E₁.get .here).block.params{(Level.param : Fin syn.universes.length → Level syn.universes.length)} ++
          ((((E₁.get .here).block.ctors s c).fieldTele (E₁.get .here).block .here Level.param .var).castEnd (Nat.add_assoc ..)) := by
      simp [posFields, Ctx.instL_param, Env.allFieldTele]
    rwa [hEq]
  have hOrdPhase := prim_ordPhase P b syn bev hlay s c
  have hRecPhase := prim_recPhase P b syn bev hlay s c
  -- **Phase 3:** assemble `toPubSubst`, `toPosSubst`, inverse equations, per-field `TypeEq`, target indices, and IHs!
  have hNp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hArityDef : arity = ev.ordFields.length + ev.recFields.length := rfl
  let toPubI := primToPubI P b syn bev s c
  let toPosI := primToPosI P b syn bev s c
  have hInv1 : ∀ v : Var ((blockSig P b syn bev).nparams + arity), (toPubI v).subst toPosI = .var v := by
    intro v; dsimp only [toPubI, toPosI, primToPubI, primToPosI]
    by_cases hv : v.val < (blockSig P b syn bev).nparams
    · simp [hv]
    · simp only [hv, ↓reduceDIte, Expr.subst]
      have hge : ¬ ((blockSig P b syn bev).nparams + (p.toLean ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).val < (blockSig P b syn bev).nparams) := by omega
      rw [dite_eq_right (fun h => absurd h hge)]
      apply congrArg Expr.var; apply Fin.ext
      have hfin : (⟨(blockSig P b syn bev).nparams + (p.toLean ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).val -
          (blockSig P b syn bev).nparams, by omega⟩ : Fin arity) =
          p.toLean ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      have hinv := congrArg Fin.val (p.right_inv ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩)
      dsimp only; rw [hfin, hinv]; dsimp only; omega
  have hInv2 : ∀ v : Var ((blockSig P b syn bev).nparams + arity), (toPosI v).subst toPubI = .var v := by
    intro v; dsimp only [toPubI, toPosI, primToPubI, primToPosI]
    by_cases hv : v.val < (blockSig P b syn bev).nparams
    · simp [hv]
    · simp only [hv, ↓reduceDIte, Expr.subst]
      have hge : ¬ ((blockSig P b syn bev).nparams + (p.toMeta ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).val < (blockSig P b syn bev).nparams) := by omega
      rw [dite_eq_right (fun h => absurd h hge)]
      apply congrArg Expr.var; apply Fin.ext
      have hfin : (⟨(blockSig P b syn bev).nparams + (p.toMeta ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).val -
          (blockSig P b syn bev).nparams, by omega⟩ : Fin arity) =
          p.toMeta ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      have hinv := congrArg Fin.val (p.left_inv ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩)
      dsimp only; rw [hfin, hinv]; dsimp only; omega
  have hStageEntry := prim_stageEntry P b syn bev hlay s c
  -- Transport `hStageEntry` from `stageCtx` to `pubCtx` along `hStagePub`:
  have hPubEntry : ∀ f : Fin arity,
      E₁[(E₁.get .here).block.params ++ dec.srcFields (.inl s) c] ⊢
        ((E₁.get .here).block.params ++ dec.srcFields (.inl s) c).get ⟨(blockSig P b syn bev).nparams + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩ ≡
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨(blockSig P b syn bev).nparams + f.val, by have := f.isLt; omega⟩).subst toPubI typ := by
    intro f
    have h1 := typeEq_map_ctx (ctxEquiv_toRight hStagePub) (hStageEntry f)
    have hgetEq := ctxEquiv_get_eq hStagePub ⟨bev.fe.np + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩
    have h2 := (typeEq_map_ctx (ctxEquiv_toRight hStagePub) hgetEq).symm.trans h1
    rw [hParamsEq]
    have huncast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
        (A B : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁),
        (E₁[G₁ ++ G₂.castEnd hn] ⊢ A.rename (Fin.cast hn) ≡ B.rename (Fin.cast hn) typ) →
        E₁[G₁ ++ G₂] ⊢ A ≡ B typ := by
      intro _ _ hn _ _ _ _ h; subst hn
      have hrid : ∀ {n : Nat} (e : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n),
          e.rename (Fin.cast rfl) = e := fun e => Expr.rename_id e
      simp only [Tele.castEnd, hrid] at h; exact h
    apply huncast (congrArg (bev.fe.np + ·) hArityNf)
    have hL : ((I.params.map stepSig ++ dec.srcFields (.inl s) c).get ⟨bev.fe.np + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩).rename
          (Fin.cast (congrArg (bev.fe.np + ·) hArityNf)) =
        (I.params.map stepSig ++ (dec.srcFields (.inl s) c).castEnd (congrArg (bev.fe.np + ·) hArityNf)).get
          ⟨bev.fe.np + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩ := by
      have hcastGet : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
          (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
          (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁) (w : Var n₁),
          ((G₁ ++ G₂).get w).rename (Fin.cast hn) = (G₁ ++ G₂.castEnd hn).get (w.cast hn) := by
        intro _ _ hn _ _ _; subst hn; exact Expr.rename_id _
      exact hcastGet (congrArg (bev.fe.np + ·) hArityNf) _ _ _
    have hR : ((((I.params.map stepSig ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst toPubI).rename
          (Fin.cast (congrArg (bev.fe.np + ·) hArityNf))) =
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst
          (fun w => (toPubI w).rename (Fin.cast (congrArg (bev.fe.np + ·) hArityNf))) := by
      rw [← hParamsEq, Expr.subst_rename]; rfl
    rw [hL, hR]; exact h2
  -- Derive `toPubI` `SubstWF` directly from `hPubEntry`!
  have hToPubWF : E₁[(E₁.get .here).block.params ++ dec.srcFields (.inl s) c] ⊢
      toPubI ⊣ (E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c := by
    intro v
    by_cases hv : v.val < (blockSig P b syn bev).nparams
    · simp only [toPubI, primToPubI, hv, ↓reduceDIte]
      have hgetL : ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get v =
          ((E₁.get .here).block.params.get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
        have hv1 : v = (⟨v.val, hv⟩ : Var _).castLE (Nat.le_add_right _ _) := Fin.ext rfl
        conv_lhs => rw [hv1]
        exact ctx_get_append_left _ _ _ _
      have hgetR : ((E₁.get .here).block.params ++ dec.srcFields (.inl s) c).get v =
          ((E₁.get .here).block.params.get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
        have hv1 : v = (⟨v.val, hv⟩ : Var _).castLE (Nat.le_add_right _ _) := Fin.ext rfl
        conv_lhs => rw [hv1]
        exact ctx_get_append_left _ _ _ _
      have hsubId : (((E₁.get .here).block.params.get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _))).subst toPubI =
          ((E₁.get .here).block.params.get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
        rw [Expr.rename_subst, ← Expr.subst_vars]; congr 1; funext u; simp [Subst.precomp, toPubI, primToPubI, u.isLt]
      rw [hgetL, hsubId, ← hgetR]; exact hPubCtxWF.var v
    · let f : Fin arity := ⟨v.val - (blockSig P b syn bev).nparams, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hv) v.isLt⟩
      have hvEq : v = ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left f.isLt _⟩ := Fin.ext (by simp [f]; omega)
      simp only [toPubI, primToPubI, hv, ↓reduceDIte]
      have hres := (hPubEntry f).conv (hPubCtxWF.var ⟨(blockSig P b syn bev).nparams + (p.toLean f).val, Nat.add_lt_add_left (p.toLean f).isLt _⟩)
      have hgoal : ∀ (w : Var ((blockSig P b syn bev).nparams + arity)),
          w = ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left f.isLt _⟩ →
          E₁[(E₁.get .here).block.params ++ dec.srcFields (.inl s) c] ⊢
            .var ⟨(blockSig P b syn bev).nparams + (p.toLean f).val, Nat.add_lt_add_left (p.toLean f).isLt _⟩ :
            (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get w).subst toPubI := by
        intro w hw; subst hw; exact hres
      exact hgoal v hvEq
  have hToPosWF : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
      toPosI ⊣ (E₁.get .here).block.params ++ dec.srcFields (.inl s) c := by
    have h1 := prim_toPosStage P b syn bev hlay s c ev.nf le_rfl
    dsimp only [primStagePref] at h1
    rw [teleTake_full] at h1
    have h2 := ctxEquiv_substWF_left hStagePub h1
    rw [hParamsEq]
    intro v
    have hv := h2 (v.cast (congrArg (bev.fe.np + ·) hArityNf))
    have hcastGet : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁) (w : Var n₁),
        (G₁ ++ G₂.castEnd hn).get (w.cast hn) = ((G₁ ++ G₂).get w).rename (Fin.cast hn) := by
      intro _ _ hn _ _ _; subst hn; exact (Expr.rename_id _).symm
    rw [hcastGet, Expr.rename_subst] at hv
    have hsubEq : Subst.precomp (fun w : Var ((blockSig P b syn bev).nparams + ev.nf) => primToPosI P b syn bev s c (primPrefixVar le_rfl w))
          (Fin.cast (congrArg ((blockSig P b syn bev).nparams + ·) hArityNf)) = toPosI := by
      funext w; rfl
    rw [hsubEq] at hv
    exact hv
  have hEntry : ∀ f : Fin arity,
      TypeEqR E₁ .all ((E₁.get .here).block.params ++ dec.srcFields (.inl s) c)
        (((E₁.get .here).block.params ++ dec.srcFields (.inl s) c).get ⟨(blockSig P b syn bev).nparams + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩)
        ((((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨(blockSig P b syn bev).nparams + f.val, by have := f.isLt; omega⟩).subst toPubI) ∧
      TypeEqR E₁ .all ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c)
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨(blockSig P b syn bev).nparams + f.val, by have := f.isLt; omega⟩)
        ((((E₁.get .here).block.params ++ dec.srcFields (.inl s) c).get ⟨(blockSig P b syn bev).nparams + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩).subst toPosI) := by
    intro f
    refine ⟨hPubEntry f, ?_⟩
    have hRev := ((hPubEntry f).substitution hToPosWF).symm
    rw [Expr.subst_subst] at hRev
    have hCompId : Subst.comp toPubI toPosI = Subst.id := funext fun v => hInv1 v
    rw [hCompId, Expr.subst_id] at hRev
    exact hRev
  have hTarget : ∀ k : Fin ((blockSig P b syn bev).allNindices (.inl s)),
      (∃ tyPub, E₁[(E₁.get .here).block.params ++ dec.srcFields (.inl s) c] ⊢
        E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inl s) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
            by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩) k ≡
        (E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inl s) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩) k).subst toPubI : tyPub) ∧
      (∃ tyPos, E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inl s) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩) k ≡
        (E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inl s) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
            by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩) k).subst toPosI : tyPos) := by
    intro k
    have hPosTy : ∃ tyPos, E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inl s) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩) k : tyPos := by
      have hCtorWF := (blockOf_wf P b syn bev hlay).ctors s c
      have hSubOrd : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
          Fin.append (fun q : Fin (blockSig P b syn bev).nparams => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
            (fun f : Fin ((blockSig P b syn bev).ctors s c).nfields => .var ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)) _⟩) ⊣
          (I.params ++ (I.ctors s c).ordinaryTele).map stepSig := by
        intro v
        have hwk : ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩ =
            (((I.params ++ (I.ctors s c).ordinaryTele).map stepSig).get v).rename
              (Fin.castLE (Nat.add_le_add_left (Nat.le_add_right _ _) _)) := by
          have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
          have hOrdId : ((E₁.get .here).block.ctors s c).ordinaryFieldTele .here Level.param .var =
              (I.ctors s c).ordinaryTele.map stepSig := by
            rw [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux, Ctx.instL_param]
            change Ctx.substN Subst.id _ _ = _
            rw [ctx_substN_id _ _, hblk]
            exact (Ctor.ordinaryTeleAux_map stepSig (I.ctors s c) _ le_rfl).symm
          have hPosSplit : (E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c =
              (((I.params ++ (I.ctors s c).ordinaryTele).map stepSig) ++
                (((E₁.get .here).block.ctors s c).recursiveFieldTeleAux (E₁.get .here).block .here Level.param
                  (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields)
                  (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0)
                  ((blockSig P b syn bev).ctors s c).nrecFields le_rfl)).castEnd (Nat.add_assoc ..) := by
            simp only [posFields, Env.allFieldTele, Ctor.fieldTele]
            have hcastApp : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
                (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (blockSig P b syn bev).nparams)
                (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (blockSig P b syn bev).nparams n₁),
                G₁ ++ G₂.castEnd hn = (G₁ ++ G₂).castEnd hn := by intro _ _ hn _ _; subst hn; rfl
            rw [hcastApp, ← Tele.append_assoc, hParamsEq, hOrdId, Ctx.map_append]
          have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
              (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁) (w : Var n₂),
              Ctx.get w (G.castEnd hn) = (Ctx.get (w.cast hn.symm) G).rename (Fin.cast hn) := by
            intro _ _ hn _ _; subst hn; exact (Expr.rename_id _).symm
          rw [hPosSplit, hgetCast]
          have hvCast : (⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩ : Var ((blockSig P b syn bev).nparams + (((blockSig P b syn bev).ctors s c).nfields + ((blockSig P b syn bev).ctors s c).nrecFields))).cast (Nat.add_assoc ..).symm =
              v.castLE (Nat.le_add_right _ _) := Fin.ext rfl
          rw [hvCast, ctx_get_append_left, Expr.rename_rename]; rfl
        have hsubEq : (((I.params ++ (I.ctors s c).ordinaryTele).map stepSig).get v).subst
              (Fin.append (fun q : Fin (blockSig P b syn bev).nparams => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ (((blockSig P b syn bev).ctors s c).nfields + ((blockSig P b syn bev).ctors s c).nrecFields))⟩)
                (fun f : Fin ((blockSig P b syn bev).ctors s c).nfields => .var ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ ((blockSig P b syn bev).ctors s c).nrecFields)) _⟩)) =
            (((I.params ++ (I.ctors s c).ordinaryTele).map stepSig).get v).rename
              (Fin.castLE (Nat.add_le_add_left (Nat.le_add_right _ ((blockSig P b syn bev).ctors s c).nrecFields) _)) := by
          rw [← Expr.subst_vars]; congr 1; funext u; cases u using Fin.addCases with
          | left q => simp [Fin.append_left]; rfl
          | right f => simp [Fin.append_right]; rfl
        have hvEq : Fin.append (fun q : Fin (blockSig P b syn bev).nparams =>
              (Expr.var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ (((blockSig P b syn bev).ctors s c).nfields + ((blockSig P b syn bev).ctors s c).nrecFields))⟩ :
                Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length ((blockSig P b syn bev).nparams + (((blockSig P b syn bev).ctors s c).nfields + ((blockSig P b syn bev).ctors s c).nrecFields))))
              (fun f : Fin ((blockSig P b syn bev).ctors s c).nfields =>
                Expr.var ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ ((blockSig P b syn bev).ctors s c).nrecFields)) _⟩) v =
            Expr.var ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (Nat.le_add_right _ ((blockSig P b syn bev).ctors s c).nrecFields) _)⟩ := by
          cases v using Fin.addCases with
          | left q => simp [Fin.append_left]
          | right f => simp [Fin.append_right]
        rw [hvEq, hsubEq, ← hwk]
        exact hPosCtxWF.var ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
      have hti := ((hCtorWF.targetIndices k).map preStep).substitution hSubOrd
      have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
      have htiEq : (((I.ctors s c).targetIndices k).map stepSig).subst
            (Fin.append (fun q : Fin (blockSig P b syn bev).nparams => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ (((blockSig P b syn bev).ctors s c).nfields + ((blockSig P b syn bev).ctors s c).nrecFields))⟩)
              (fun f : Fin ((blockSig P b syn bev).ctors s c).nfields => .var ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ ((blockSig P b syn bev).ctors s c).nrecFields)) _⟩)) =
          E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ (((blockSig P b syn bev).ctors s c).nfields + ((blockSig P b syn bev).ctors s c).nrecFields))⟩) (.inl s) c
            (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ ((blockSig P b syn bev).ctors s c).nrecFields)) _⟩) k := by
        simp only [Env.allTargetIndex, Ctor.targetIndex, hblk, Inductive.map, Ctor.map, Expr.instL_param]
      have hps : preStep.sigs = stepSig := rfl
      rw [hps, htiEq] at hti
      exact ⟨_, hti⟩
    obtain ⟨tyPos, htyPos⟩ := hPosTy
    refine ⟨⟨tyPos.subst toPubI, ?_⟩, ⟨tyPos, ?_⟩⟩
    · have hsub := htyPos.substitution hToPubWF
      exact (allTargetIndex_subst_toPub dec (.inl s) c k) ▸ hsub
    · exact (allTargetIndex_subst_toPos dec (.inl s) c k) ▸ htyPos
  refine ⟨hPubCtxWF, hPosCtxWF, hToPubWF, hToPosWF, hInv1, hInv2, hEntry, hTarget, ?_, ?_⟩
  · intro q
    exact (hEntry ((blockSig P b syn bev).allCtorIhFieldPos (.inl s) c (publicIhCoreIdx dec (.inl s) c q))).1
  · intro q₁ q₂ hlt
    rw [publicIhCoreIdx_blockDecor_prim, publicIhCoreIdx_blockDecor_prim]
    have hkey : ∀ f : Fin ev.recFields.length,
        (p.toLean ((blockSig P b syn bev).allCtorIhFieldPos (.inl s) c f)).val = ev.recFields[f].val := fun f => by
      have hge : ¬ (ev.ordFields.length + f.val < ev.ordFields.length) := by omega
      change (ev.stablePerm.toLean ⟨ev.ordFields.length + f.val, _⟩).val = ev.recFields[f].val
      simp only [CtorEv.stablePerm, Fin.val_cast, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
      rfl
    dsimp only; rw [hkey q₁, hkey q₂]
    exact list_filter_finRange_strictMono ev.nf ev.isRec q₁.isLt q₂.isLt hlt

/-! ### 5. Constructor head-spec type equivalence (`blockOf_pubCtor_typeEq`) -/

/-- **Constructor signature equivalence (`blockOf_pubCtor_typeEq`):**
`(ctorHeadSpec E₁ .here s c Level.param (dec.ctorPerm (.inl s) c) (dec.srcFields (.inl s) c)).type`
is convertible in `E₁[.nil]` to `primMap (bev.pubCtor s c).ty`. -/
theorem blockOf_pubCtor_typeEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    E₁[.nil] ⊢
      (ctorHeadSpec E₁ .here s c Level.param (dec.ctorPerm (.inl s) c) (dec.srcFields (.inl s) c)).type ≡
      primMap P b syn bev (bev.pubCtor s c).ty typ := by
  intro I E₁ dec
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let j := Fin.castAdd syn.registry.length s
  let cExp := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  let pubEv := bev.pubCtor s c
  let p := dec.ctorPerm (.inl s) c
  let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hArityNf : arity = ev.nf := ev.ordFields_add_recFields
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  have hStageCtx : CtxEquiv E₁
      (I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ)
      (I.params.map stepSig ++ (dec.srcFields (.inl s) c).castEnd (congrArg (bev.fe.np + ·) hArityNf)) := by
    have h1 := prim_ctxEquivNoRec P b syn bev hlay s c
    have hweaken : ∀ {n : Nat} {G₁ G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
        CtxEquivNoRec P.E I G₁ G₂ → CtxEquiv E₁ G₁ G₂ := by
      intro n G₁ G₂ h; induction h with
      | nil => exact .nil
      | snoc _ ht ih => exact .snoc ih (ht.mono (K₂ := .all) (fun _ _ _ => trivial))
    exact hweaken h1
  have hrfe := blockOf_primary_rowFieldExchange P b syn bev hlay s c
  have hPubWF := hrfe.1
  have hToPubWF := hrfe.2.2.1
  -- Step 1: `primMapCtx pubEv.cparams ≡ I.params.map stepSig`:
  have hCparamsEq : CtxEquiv E₁ (I.params.map stepSig) (primMapCtx P b syn bev pubEv.cparams) := by
    have hpubC : CtxEquiv bev.fe.pubEnv (bev.fe.paramsUp b.types.length) pubEv.cparams := by
      have hgo : ∀ (k : Nat) (hk : k ≤ bev.fe.np),
          CtxEquiv bev.fe.pubEnv (teleTake (closedTele (bev.fe.paramsUp b.types.length)) k hk)
            (teleTake (closedTele pubEv.cparams) k hk) := by
        intro k; induction k with
        | zero => intro _; rw [teleTake_zero, teleTake_zero]; exact .nil
        | succ k ihk =>
          intro hk
          rw [teleTake_succ _ ⟨k, hk⟩, teleTake_succ _ ⟨k, hk⟩]
          exact .snoc (ihk (Nat.le_of_succ_le hk)) (.single ⟨pubEv.uP ⟨k, hk⟩, (pubEv.cparams_conv ⟨k, hk⟩).symm⟩)
      have hfull := hgo bev.fe.np le_rfl
      rw [teleTake_full, teleTake_full] at hfull
      have hunc : ∀ {n₁ n₂ : Nat} (h : n₁ = n₂)
          (G₁ G₂ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length 0 n₁),
          CtxEquiv bev.fe.pubEnv (G₁.castEnd h) (G₂.castEnd h) →
          CtxEquiv bev.fe.pubEnv G₁ G₂ := by
        intro _ _ h _ _ hc; subst h; exact hc
      exact hunc _ _ _ hfull
    have h1 := primMap_ctxEquiv P b syn bev hpubC
    have hL : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length) = I.params.map stepSig := by
      simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
      exact axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params
    have hweaken : ∀ {n : Nat} {G₁ G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
        CtxEquivNoRec P.E I G₁ G₂ → CtxEquiv E₁ G₁ G₂ := by
      intro n G₁ G₂ h; induction h with
      | nil => exact .nil
      | snoc _ ht ih => exact .snoc ih (ht.mono (K₂ := .all) (fun _ _ _ => trivial))
    rw [hL] at h1; exact hweaken h1
  have hFullCtxEq : CtxEquiv E₁
      ((E₁.get .here).block.params{(Level.param : Fin syn.universes.length → Level syn.universes.length)} ++ dec.srcFields (.inl s) c)
      (primMapCtx P b syn bev pubEv.cparams ++ dec.srcFields (.inl s) c) := by
    rw [Ctx.instL_param, hParamsEq]
    have hgo : ∀ {m : Nat} (F' : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np m),
        (E₁[I.params.map stepSig ++ F'] ⊢ ok) →
        CtxEquiv E₁ (I.params.map stepSig ++ F') (primMapCtx P b syn bev pubEv.cparams ++ F') := by
      intro m F'; induction F' with
      | nil => intro _; exact hCparamsEq
      | snoc F' A ih =>
        intro hok'; cases hok' with | snoc hwf hA => exact .snoc (ih hwf) (.single hA)
    exact hgo (dec.srcFields (.inl s) c) (hParamsEq ▸ hPubWF)
  -- Step 2: Compare return types in `pubCtx` (depth `bev.fe.np + arity`):
  have hNp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hRetConv : E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢
      (.ind .here s Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
        (fun i => ((E₁.get .here).block.ctors s c).targetIndex Level.param
          (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
          (fun f => .var ⟨bev.fe.np + (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).val,
            Nat.add_lt_add_left ((p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩) i)) ≡
      (primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
        (Fin.cast (congrArg (bev.fe.np + ·) (bev.nf_eq s c))) typ := by
    have ⟨_, hRetRest⟩ := prim_restore_ctxEquiv P b syn bev hlay s c
    have hRetPrim := (primMap_typeEq P b syn bev hRetRest).mono (K₂ := .all) (fun _ _ _ => trivial)
    have hCtxL : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++ restoreMapCtx P b syn bev ev.Φ) =
        I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ := by
      rw [primMapCtx, axMapCtx_append, ← primMapCtx, ← primMapCtx, primMapCtx_restoreMapCtx_eq_extMapCtx]
      congr 1; simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
      exact axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params
    rw [hCtxL, primMap_restoreMap_eq_extMap, primMap, ← axMap_rename] at hRetPrim
    -- Now `hRetPrim : extMap evRet ≡ (primMap pubRet).rename _`!
    -- Show `extMap evRet ≡ .ind .here s Level.param ps (extMap ∘ ev.is)` via `extTerm_apps_defeqNoRec`:
    have hΓFull_wf : E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢ ok := by
      have h1 := primStagePref_wf P b syn bev hlay s c ev.nf le_rfl
      dsimp only [primStagePref] at h1
      rwa [teleTake_full] at h1
    have hExpFull_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ] ⊢ ok := by
      have h1 := ev.ctxWF_prefix ev.nf le_rfl; rw [teleTake_full] at h1
      exact bev.fe.exp_to_tele_ctxWF h1
    have ⟨_, hRetBody⟩ := pi_body_sort (bev.fe.exp_to_tele ev.ty_conv.right)
    rw [Tele.nil_append] at hRetBody
    have ⟨hRetSub_exp, _⟩ := famAx_apps_inv P.wf bev.fe hExpFull_wf j
      (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is hRetBody
    have hRetSub_noRec : E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢[.noRec]
        Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
          (fun i => extMap P b syn bev (ev.is i)) ⊣
        Ctx.map stepSig (bev.fe.params ++ bev.fe.indices j) := by
      intro w
      have hw0 := extMap_defeq P b syn bev hlay (bev.fe.tele_to_exp (hRetSub_exp w))
      have hEq : extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ) =
          I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ := by
        rw [extMapCtx, axMapCtx_append, ← extMapCtx, ← extMapCtx]; congr 1
        simp only [extMapCtx, FormerEv.paramsUp, I, blockOf]
        exact axMapCtx_of_prefix stepSig (extTerm P b syn bev) bev.fe.params
      rw [hEq] at hw0
      have hsubEq : (fun v => extMap P b syn bev (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is v)) =
          Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
            (fun i => extMap P b syn bev (ev.is i)) := by
        funext v; cases v using Fin.addCases with
        | left q => simp [Fin.append_left, paramVars, extMap, axMap]; rfl
        | right i => simp [Fin.append_right]
      have htyEq : extMap P b syn bev ((((bev.fe.params ++ bev.fe.indices j).map
            (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get w).subst
            (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is)) =
          (((bev.fe.params ++ bev.fe.indices j).map stepSig).get w).subst
            (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
              (fun i => extMap P b syn bev (ev.is i))) := by
        rw [extMap, ← axMap_subst, Ctx.get_map, axMap_of_prefix, ← Ctx.get_map]
        exact congrArg (Expr.subst · _) hsubEq
      rw [congrFun hsubEq w, htyEq] at hw0; exact hw0
    have hBetaRet := (extTerm_apps_defeqNoRec P b syn bev hlay j
      (fun q => .var ⟨q.val, by omega⟩)
      (fun i => extMap P b syn bev (ev.is (i.cast (blockSig_allNindices_toSortIdx P b syn bev j))))
      hRetSub_noRec).mono (K₂ := .all) (fun _ _ _ => trivial)
    have hExtRetEq : extMap P b syn bev ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) j).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is)) =
        ((extTerm P b syn bev j Level.param).wkClosed).apps
          (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
            (fun i => extMap P b syn bev (ev.is ((i.cast (blockSig_allNindices_toSortIdx P b syn bev j).symm).cast (blockSig_allNindices_toSortIdx P b syn bev j))))) := by
      rw [extMap, axMap_apps]; congr 1
      · unfold famAxConst
        exact axMap_const_fam stepSig (extTerm P b syn bev) j Level.param
      · funext v; cases v using Fin.addCases with
        | left q => simp [Fin.append_left, paramVars, axMap]; rfl
        | right i => simp [Fin.append_right, extMap]
    -- Compare each `extMap (ev.is i)` with `targetIndex ... fdsPub i` via `clean_extMap_eq_collapse` on `ReturnReadsT`!
    have hRetLay := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    obtain ⟨hdR, idxR, _, hRetSp, hIdxRLen, hIdxRClean⟩ := hRetLay
    have hOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    have hRetCl : (syn.ret j cExp).ClosedAt 0 := hOpen.2.2.2.2.2.2.2
    have hRetAv : (syn.ret j cExp).AvoidsPriv bev.priv := (primary_fields_ret_avoidsPriv P b syn bev hlay s c).2
    have hSubFullOrd : E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢
        toPubPrefix ev ev.nf le_rfl ⊣ (ordCtx P ev ev.nf le_rfl).map stepSig := by
      have h1 := (prim_ordPhase P b syn bev hlay s c ev.nf le_rfl).1
      dsimp only [primStagePref] at h1
      rwa [teleTake_full] at h1
    have hIdxEq : ∀ i : Fin ((blockSig P b syn bev).nindices s),
        E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢
          extMap P b syn bev (ev.is i) ≡
          ((E₁.get .here).block.ctors s c).targetIndex Level.param
            (fun q => .var ⟨q.val, by omega⟩)
            (fun f => .var ⟨bev.fe.np + (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).val,
              Nat.add_lt_add_left (Nat.lt_of_lt_of_eq (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).isLt hArityNf) bev.fe.np⟩) i :
          (E₁.get .here).block.indexType Level.param s (fun q => .var ⟨q.val, by omega⟩)
            (fun i' => extMap P b syn bev (ev.is i')) i := by
      intro i
      obtain ⟨hiRd, hRdI⟩ := bev.reads.2.2.2.1 j cExp i
      have hDropEq : (syn.ret j cExp).spine.2.drop b.params = idxR := by
        have h1 : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hRetSp, List.drop_append_of_le_length (by simp [OpenTermH.vars, h1])]
        simp [OpenTermH.vars, h1]
      let tI : OpenTerm := ((syn.ret j cExp).spine.2.drop b.params)[i.val]'hiRd
      have htI_mem : tI ∈ idxR := hDropEq ▸ List.getElem_mem hiRd
      have htI_sub : tI ∈ (syn.ret j cExp).spine.2 := List.mem_of_mem_drop (List.getElem_mem hiRd)
      have htI_cl : (OpenTerm.close bev.priv tI).ClosedAt 0 :=
        openTerm_close_closedAt bev.priv ((openTerm_closedAt_spine hRetCl).2 tI htI_sub)
      have htI_avP : tI.AvoidsPriv bev.priv := (avoidsPriv_spine hRetAv).2 tI htI_sub
      have ⟨htI_men, htI_indep⟩ := hIdxRClean tI htI_mem
      have htI_av := avoidsPriv_close_avoidsNames P b syn bev tI htI_avP htI_men
      have hTakeFull : (syn.fields j cExp).take ev.nf = syn.fields j cExp := by
        rw [bev.dims_ctor j cExp, List.take_length]
      have hNdFull : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take ev.nf).map Prod.fst ++ []).Nodup := by
        simpa [hTakeFull] using hOpen.2.2.2.2.1
      have ⟨hFrCol, hPhiEq⟩ := ordLocalMap_spec P b syn bev hlay ev.nf le_rfl 0 ([] : List Nat) tI hNdFull
        (by rw [← bev.dims_ctor j cExp] at htI_indep; exact htI_indep)
      have hiExpTy := bev.fe.tele_to_exp (hRetSub_exp (Fin.natAdd bev.fe.np i))
      simp only [Fin.append_right] at hiExpTy
      have htk : teleTake (bev.ctor j cExp).Φ ev.nf le_rfl = ev.Φ := teleTake_full ev.Φ
      have hCleanI := clean_extMap_eq_collapse P b syn bev hlay ev.nf le_rfl
        (d := 0) (k := 0) (Δ := .nil) (Γ := I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ)
        (ρ_exp := Subst.id) (σ_col := toPubPrefix ev ev.nf le_rfl)
        (φ₁ := localMapT (syn.P.map Prod.fst ++ (syn.fields j cExp).map Prod.fst) (bev.fe.np + ev.nf))
        (φ₂ := ordLocalMap ev ev.nf le_rfl 0 (syn.P.map Prod.fst ++ (syn.fields j cExp).map Prod.fst))
        (t := OpenTerm.close bev.priv tI) (e := ev.is i)
        (T := (((bev.fe.params ++ bev.fe.indices j).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get
          (Fin.natAdd bev.fe.np i)).subst (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is))
        hE₁ hΓFull_wf .nil
        (by
          have hEq : extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake (bev.ctor j cExp).Φ ev.nf le_rfl ++ (.nil : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length (bev.fe.np + ev.nf) (bev.fe.np + ev.nf))) =
              I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ := by
            rw [htk, Tele.append_nil, extMapCtx, axMapCtx_append]; congr 1
            simp only [FormerEv.paramsUp, I, blockOf]
            exact axMapCtx_of_prefix stepSig (extTerm P b syn bev) bev.fe.params
          rw [hEq]; exact SubstWF.id hΓFull_wf)
        hSubFullOrd (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
        htI_cl (by
          have hxs : syn.P.map Prod.fst ++ ((syn.fields j cExp).take ev.nf).map Prod.fst ++ [] =
              syn.P.map Prod.fst ++ (syn.fields j cExp).map Prod.fst := by rw [hTakeFull, List.append_nil]
          change Term.FreeOK _ _
          simpa only [hxs, Nat.add_zero] using hFrCol)
        (fun x v₁ v₂ h1 h2 => Or.inl (by
          have hxs : syn.P.map Prod.fst ++ ((syn.fields j cExp).take ev.nf).map Prod.fst ++ [] =
              syn.P.map Prod.fst ++ (syn.fields j cExp).map Prod.fst := by rw [hTakeFull, List.append_nil]
          exact hPhiEq x v₁ v₂ (by simpa only [hxs, Nat.add_zero] using h1) (by simpa only [hxs, Nat.add_zero] using h2)))
        htI_av (by rw [htk, Tele.append_nil]; exact hRdI.1)
        (by rw [htk, Tele.append_nil]; exact hiExpTy)
      simp only [Expr.subst_id] at hCleanI
      -- Identify RHS with `targetIndex ... fdsPub i`:
      have hTargetEq : (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (ev.is i)).subst
            (collapseSubst P ev ev.nf le_rfl)).map stepSig).subst (toPubPrefix ev ev.nf le_rfl) =
          ((E₁.get .here).block.ctors s c).targetIndex Level.param
            (fun q => .var ⟨q.val, by omega⟩)
            (fun f => .var ⟨bev.fe.np + (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).val,
              Nat.add_lt_add_left (Nat.lt_of_lt_of_eq (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).isLt hArityNf) bev.fe.np⟩) i := by
        have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
        simp only [Ctor.targetIndex, hblk, Inductive.map, Ctor.map, I, blockOf, Expr.instL_param, collapseExpr]
        rw [Expr.map_rename, Expr.rename_subst]
        congr 1; funext v
        by_cases hvp : v.val < bev.fe.np
        · have hvLeft : Fin.cast (congrArg (bev.fe.np + ·) (congrArg List.length ev.ordBefore_full)) v =
              Fin.castAdd ev.ordFields.length ⟨v.val, hvp⟩ := Fin.ext rfl
          rw [Subst.precomp, hvLeft, Fin.append_left]
          simp [toPubPrefix, hvp]
        · simp only [Subst.precomp, toPubPrefix, hvp, ↓reduceDIte]
          have hfLt : v.val - bev.fe.np < (ev.ordBefore ev.nf).length := by omega
          have hEq1 := congrArg Fin.val (ordBefore_getElem_eq_ordFields ev ev.nf (v.val - bev.fe.np) hfLt).1
          have hfOrd : v.val - bev.fe.np < ev.ordFields.length := by rw [← ev.ordBefore_full]; exact hfLt
          have hvRight : Fin.cast (congrArg (bev.fe.np + ·) (congrArg List.length ev.ordBefore_full)) v =
              Fin.natAdd bev.fe.np ⟨v.val - bev.fe.np, hfOrd⟩ := Fin.ext (by simp; omega)
          rw [hvRight, Fin.append_right]
          have hpEq : (p.toLean ⟨v.val - bev.fe.np, Nat.lt_of_lt_of_le hfOrd (Nat.le_add_right _ _)⟩).val =
              (ev.ordFields[v.val - bev.fe.np]'hfOrd).val := by
            change (ev.stablePerm.toLean ⟨v.val - bev.fe.np, Nat.lt_of_lt_of_le hfOrd (Nat.le_add_right _ _)⟩).val = _
            simp only [CtorEv.stablePerm, Fin.val_cast, hfOrd, ↓reduceDIte]
          exact congrArg Expr.var (Fin.ext (by change bev.fe.np + ((ev.ordBefore ev.nf)[v.val - bev.fe.np]'hfLt).val = bev.fe.np + (p.toLean _).val; rw [hpEq, hEq1]))
      change E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢
        extMap P b syn bev (ev.is i) ≡
        (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (ev.is i)).subst
            (collapseSubst P ev ev.nf le_rfl)).map stepSig).subst (toPubPrefix ev ev.nf le_rfl) : _ at hCleanI
      rw [hTargetEq] at hCleanI
      have hTyI := (allIndexType_of_substWF P b syn bev hlay j
        (fun q => .var ⟨q.val, by omega⟩)
        (fun i' => extMap P b syn bev (ev.is (i'.cast (blockSig_allNindices_toSortIdx P b syn bev j))))
        hRetSub_noRec (i.cast (by rw [toSortIdx_castAdd]))).mono (K₂ := .all) (fun _ _ _ => trivial)
      have hGoalTy : E₁.allIndexType .here Level.param (toSortIdx b.types.length syn.registry.length j)
            (fun q => .var ⟨q.val, by omega⟩)
            (fun i' => extMap P b syn bev (ev.is (i'.cast (blockSig_allNindices_toSortIdx P b syn bev j))))
            (i.cast (by rw [toSortIdx_castAdd])) =
          (E₁.get .here).block.indexType Level.param s (fun q => .var ⟨q.val, by omega⟩)
            (fun i' => extMap P b syn bev (ev.is i')) i := by
        have hgo : ∀ (s1 : (blockSig P b syn bev).SortIdx) (hs1 : s1 = .inl s),
            E₁.allIndexType .here Level.param s1 (fun q => .var ⟨q.val, by omega⟩)
              (fun i' => extMap P b syn bev (ev.is (i'.cast (by rw [hs1])))) (i.cast (by rw [hs1])) =
            (E₁.get .here).block.indexType Level.param s (fun q => .var ⟨q.val, by omega⟩)
              (fun i' => extMap P b syn bev (ev.is i')) i := by
          intro s1 hs1; subst hs1; rfl
        exact hgo _ (toSortIdx_castAdd b.types.length syn.registry.length s)
      rw [hGoalTy] at hTyI
      exact Defeq.retype hE₁ hΓFull_wf hCleanI hTyI
    have hpsFull : ∀ q : Fin (blockSig P b syn bev).nparams,
        E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢
          .var ⟨q.val, by omega⟩ :
          (E₁.get .here).block.paramType Level.param (fun q => .var ⟨q.val, by omega⟩) q := by
      intro q
      have h := (hRetSub_noRec (Fin.castAdd (bev.fe.nidx j) q)).mono (K₂ := .all) (fun _ _ _ => trivial)
      simp only [Fin.append_left] at h
      have htyEq : (((bev.fe.params ++ bev.fe.indices j).map stepSig).get (Fin.castAdd (bev.fe.nidx j) q)).subst
            (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
              (fun i => extMap P b syn bev (ev.is i))) =
          (E₁.get .here).block.paramType Level.param (fun q => .var ⟨q.val, by omega⟩) q := by
        have hca : Fin.castAdd (bev.fe.nidx j) q = q.castLE (Nat.le_add_right _ _) := Fin.ext rfl
        rw [Ctx.map_append, hca, ctx_get_append_left]
        simp only [Inductive.paramType, hParamsEq, Ctx.get_eq_entry_rename _ _ q.val q.isLt rfl,
          Expr.rename_rename, Expr.rename_subst, Expr.instL_param]
        congr 1; funext v
        have hca2 : Ren.comp (Fin.castLE (Nat.le_add_right bev.fe.np (bev.fe.nidx j)))
            (fun slot : Var q.val => slot.castLE (Nat.le_of_lt q.isLt)) v =
            Fin.castAdd (bev.fe.nidx j) (v.castLE (Nat.le_of_lt q.isLt)) := Fin.ext rfl
        rw [Subst.precomp, hca2, Fin.append_left]
      rwa [htyEq] at h
    have hIndCongr : E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢
        .ind .here s Level.param (fun q => .var ⟨q.val, by omega⟩) (fun i => extMap P b syn bev (ev.is i)) ≡
        .ind .here s Level.param (fun q => .var ⟨q.val, by omega⟩)
          (fun i => ((E₁.get .here).block.ctors s c).targetIndex Level.param
            (fun q => .var ⟨q.val, by omega⟩)
            (fun f => .var ⟨bev.fe.np + (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).val,
              Nat.add_lt_add_left (Nat.lt_of_lt_of_eq (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).isLt hArityNf) bev.fe.np⟩) i) :
        .sort bev.fe.level := by
      have hlvl : (E₁.get .here).block.level = bev.fe.level := rfl
      simpa only [Level.inst_id, hlvl] using Defeq.indDF hpsFull hIdxEq
    have hSortJ : (E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length j)
          Level.param (fun q => .var ⟨q.val, by omega⟩)
          (fun i => extMap P b syn bev (ev.is (i.cast (blockSig_allNindices_toSortIdx P b syn bev j)))) =
        .ind .here s Level.param (fun q => .var ⟨q.val, by omega⟩) (fun i => extMap P b syn bev (ev.is i)) := by
      have hgo : ∀ (s1 : (blockSig P b syn bev).SortIdx) (hs1 : s1 = .inl s),
          (E₁.get .here).block.sortType .here s1 Level.param (fun q => .var ⟨q.val, by omega⟩)
            (fun i => extMap P b syn bev (ev.is (i.cast (by rw [hs1])))) =
          .ind .here s Level.param (fun q => .var ⟨q.val, by omega⟩) (fun i => extMap P b syn bev (ev.is i)) := by
        intro s1 hs1; subst hs1; rfl
      exact hgo _ (toSortIdx_castAdd b.types.length syn.registry.length s)
    rw [← hExtRetEq, hSortJ] at hBetaRet
    exact (Relation.TransGen.single ⟨bev.fe.level, hIndCongr.symm.trans hBetaRet.symm⟩).trans hRetPrim
  -- Assemble the full Π conversion in `E₁[.nil]`:
  have hPubRetConv : E₁[(E₁.get .here).block.params{(Level.param : Fin syn.universes.length → Level syn.universes.length)} ++ dec.srcFields (.inl s) c] ⊢
      (ctorHeadSpec E₁ .here s c Level.param p (dec.srcFields (.inl s) c)).ret ≡
      (primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
        (Fin.cast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm))) typ := by
    have h1 := typeEq_map_ctx (ctxEquiv_toRight hStageCtx) hRetConv
    rw [Ctx.instL_param, hParamsEq]
    have huncast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
        (A B : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁),
        (E₁[G₁ ++ G₂.castEnd hn] ⊢ A.rename (Fin.cast hn) ≡ B.rename (Fin.cast hn) typ) →
        E₁[G₁ ++ G₂] ⊢ A ≡ B typ := by
      intro _ _ hn _ _ _ _ h; subst hn
      simpa only [Tele.castEnd, show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id] using h
    apply huncast (congrArg (bev.fe.np + ·) hArityNf)
    have hL : ((ctorHeadSpec E₁ .here s c Level.param p (dec.srcFields (.inl s) c)).ret).rename
          (Fin.cast (congrArg (bev.fe.np + ·) hArityNf)) =
        .ind .here s Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
          (fun i => ((E₁.get .here).block.ctors s c).targetIndex Level.param
            (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
            (fun f => .var ⟨bev.fe.np + (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).val,
              Nat.add_lt_add_left ((p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).cast hArityNf).isLt bev.fe.np⟩) i) := by
      simp only [ctorHeadSpec, Expr.rename, Ctor.targetIndex, Expr.subst_rename]
      congr 1; funext i; congr 1; funext v; cases v using Fin.addCases with
      | left q => simp [Subst.rename, Fin.append_left]
      | right f => simp [Subst.rename, Fin.append_right]; rfl
    have hR : ((primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
          (Fin.cast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm)))).rename
          (Fin.cast (congrArg (bev.fe.np + ·) hArityNf)) =
        (primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
          (Fin.cast (congrArg (bev.fe.np + ·) (bev.nf_eq s c))) := by
      rw [Expr.rename_rename]; rfl
    rw [hL, hR]; exact h1
  have hPiEq : E₁[.nil] ⊢
      ((E₁.get .here).block.params{(Level.param : Fin syn.universes.length → Level syn.universes.length)} ++ dec.srcFields (.inl s) c).pi
        (ctorHeadSpec E₁ .here s c Level.param p (dec.srcFields (.inl s) c)).ret ≡
      (primMapCtx P b syn bev pubEv.cparams ++ dec.srcFields (.inl s) c).pi
        ((primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
          (Fin.cast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm)))) typ := by
    have h := ctxEquiv_pi_congr (Γ₀ := (.nil : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 0))
      (by simpa only [Tele.nil_append] using hFullCtxEq)
      (by simpa only [Tele.nil_append, Ctx.instL_param] using hPubWF)
      (by simpa only [Tele.nil_append] using hPubRetConv)
    exact h
  have hRHS : (primMapCtx P b syn bev pubEv.cparams ++ dec.srcFields (.inl s) c).pi
        ((primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
          (Fin.cast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm)))) =
      primMap P b syn bev pubEv.ty := by
    rw [pubEv.ty_shape]
    change (primMapCtx P b syn bev pubEv.cparams ++ dec.srcFields (.inl s) c).pi _ =
      axMap stepSig (primTerm P b syn bev) ((pubEv.cparams ++ pubEv.W).pi _)
    rw [axMap_pi, axMapCtx_append]
    have hpiCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
        (B : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁),
        (G₁ ++ G₂.castEnd hn).pi (B.rename (Fin.cast hn)) = (G₁ ++ G₂).pi B := by
      intro _ _ hn G₁ G₂ B; subst hn
      rw [show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id]; rfl
    exact hpiCast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm))
      (primMapCtx P b syn bev pubEv.cparams) (primMapCtx P b syn bev pubEv.W)
      (primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW)))
  simpa only [HeadSpec.type, ctorHeadSpec, hRHS] using hPiEq

end Model
