module

public import SessionTheory.World

/-!
# Query observations and their postcondition

The signed query postcondition `QueryPost` over views: the operands are read through the public
table of the settled cut at the cells before the call, the result at the cells after it.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

variable {H : Type} (index : H → Nat)

inductive QueryKind where
  | whnf
  | infer
  | defEq
  deriving DecidableEq

inductive QueryResultView (H : Type) where
  | expr (handle : H)
  | flag (value : Bool)

/-- A query observation: kind, universe parameters, operands, binder count, result and the cells
before and after the call. -/
structure QueryView (H : Type) where
  kind : QueryKind
  params : List H
  arg1 : H
  arg2 : Option H
  n : Nat
  result : QueryResultView H
  before : Cells H
  after : Cells H

/-- Peel the first `n` written λ/let binders of the tree at `e`. -/
def peelWrittenBinders (nodes : Nat → Option (NodeView H)) :
    Nat → H → Option (List (H ⊕ (H × H)) × H)
  | 0, e => some ([], e)
  | n + 1, e =>
    match nodes (index e) with
    | some (.lam t b) =>
      (peelWrittenBinders nodes n b).map fun (bs, body) => (.inl t :: bs, body)
    | some (.letE t v b) =>
      (peelWrittenBinders nodes n b).map fun (bs, body) => (.inr (t, v) :: bs, body)
    | _ => none

/-- Peel `n` written Π binders. -/
def peelWrittenPis (nodes : Nat → Option (NodeView H)) : Nat → H → Option (List H × H)
  | 0, e => some ([], e)
  | n + 1, e =>
    match nodes (index e) with
    | some (.pi t b) =>
      (peelWrittenPis nodes n b).map fun (doms, body) => (t :: doms, body)
    | _ => none

/-- Peel `n` written λ binders. -/
def peelWrittenLams (nodes : Nat → Option (NodeView H)) : Nat → H → Option (List H × H)
  | 0, e => some ([], e)
  | n + 1, e =>
    match nodes (index e) with
    | some (.lam t b) =>
      (peelWrittenLams nodes n b).map fun (doms, body) => (t :: doms, body)
    | _ => none

/-- Safe scoped query universe test. -/
inductive SafeScopedUniv (levels : Nat → Option (LevelView H)) (ps : List H) : H → Prop where
  | zero {l} : levels (index l) = some .zero → SafeScopedUniv levels ps l
  | param {l p} : levels (index l) = some (.param p) → p ∈ ps → SafeScopedUniv levels ps l
  | succ {l a} : levels (index l) = some (.succ a) → SafeScopedUniv levels ps a →
      SafeScopedUniv levels ps l
  | max {l a b} : levels (index l) = some (.max a b) →
      SafeScopedUniv levels ps a → SafeScopedUniv levels ps b → SafeScopedUniv levels ps l
  | imax {l a b} : levels (index l) = some (.imax a b) →
      SafeScopedUniv levels ps a → SafeScopedUniv levels ps b → SafeScopedUniv levels ps l

/-- Safe scoped query expression test; a literal needs only the support names it uses. -/
inductive SafeScopedExpr {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable H E pre) (c : Cells H) (ps : List H) : Nat → H → Prop where
  | bound {d e idx} : c.node (index e) = some (.bound idx) → idx < d →
      SafeScopedExpr B c ps d e
  | sort {d e l} : c.node (index e) = some (.sort l) →
      SafeScopedUniv index c.level ps l → SafeScopedExpr B c ps d e
  | const {d e k us} : c.node (index e) = some (.const k us) →
      (∃ occ rc, B.resolve k = some occ ∧ B.coord occ = some rc) →
      (∀ l ∈ us, SafeScopedUniv index c.level ps l) →
      SafeScopedExpr B c ps d e
  | app {d e f a} : c.node (index e) = some (.app f a) →
      SafeScopedExpr B c ps d f → SafeScopedExpr B c ps d a →
      SafeScopedExpr B c ps d e
  | lam {d e t b} : c.node (index e) = some (.lam t b) →
      SafeScopedExpr B c ps d t → SafeScopedExpr B c ps (d + 1) b →
      SafeScopedExpr B c ps d e
  | pi {d e t b} : c.node (index e) = some (.pi t b) →
      SafeScopedExpr B c ps d t → SafeScopedExpr B c ps (d + 1) b →
      SafeScopedExpr B c ps d e
  | letE {d e t v b} : c.node (index e) = some (.letE t v b) →
      SafeScopedExpr B c ps d t → SafeScopedExpr B c ps d v →
      SafeScopedExpr B c ps (d + 1) b → SafeScopedExpr B c ps d e
  | proj {d e o idx s} : c.node (index e) = some (.proj o idx s) →
      (∃ occ rc, B.resolve o = some occ ∧ B.coord occ = some rc) →
      SafeScopedExpr B c ps d s → SafeScopedExpr B c ps d e
  | natLit {d e k} : c.node (index e) = some (.natLit k) →
      (∃ o₁ rc₁, B.support `Nat.zero = some o₁ ∧ B.coord o₁ = some rc₁) →
      (k > 0 → ∃ o₂ rc₂, B.support `Nat.succ = some o₂ ∧ B.coord o₂ = some rc₂) →
      SafeScopedExpr B c ps d e
  | strLit {d e s} : c.node (index e) = some (.strLit s) →
      (∀ nm ∈ [`String.ofList, `List.nil, `Char],
        ∃ o rc, B.support nm = some o ∧ B.coord o = some rc) →
      (s.toList ≠ [] →
        (∀ nm ∈ [`List.cons, `Char.ofNat, `Nat.zero],
          ∃ o rc, B.support nm = some o ∧ B.coord o = some rc) ∧
        ((∃ ch ∈ s.toList, ch.toNat > 0) →
          ∃ o rc, B.support `Nat.succ = some o ∧ B.coord o = some rc)) →
      SafeScopedExpr B c ps d e

/-- Reading of a list of peeled written λ/let binders into a local telescope. -/
inductive PeelTeleDenotes {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable H E pre) (c : Cells H) (ps : List H) (hnodup : ps.Nodup) :
    List (H ⊕ (H × H)) → {n m : Nat} → LocalTele ζ ps.length n m → Prop where
  | nil : PeelTeleDenotes E B c ps hnodup List.nil .nil
  | snocVar {bs n m} {Ξ : LocalTele ζ ps.length n m} {t A} :
      PeelTeleDenotes E B c ps hnodup bs Ξ →
      ExprDenotes index E .all B c.node c.level ps hnodup Ξ (fun _ => none) t A →
      PeelTeleDenotes E B c ps hnodup (bs ++ [.inl t]) (Ξ.snocVar A)
  | snocLet {bs n m} {Ξ : LocalTele ζ ps.length n m} {t v A V} :
      PeelTeleDenotes E B c ps hnodup bs Ξ →
      ExprDenotes index E .all B c.node c.level ps hnodup Ξ (fun _ => none) t A →
      ExprDenotes index E .all B c.node c.level ps hnodup Ξ (fun _ => none) v V →
      PeelTeleDenotes E B c ps hnodup (bs ++ [.inr (t, v)]) (Ξ.snocLet A V)

/-- Each returned domain reads coherently in the cells after the call and converts to the
source binder's domain. -/
inductive ReturnedDomainsMatch {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (BPost : BindingTable H E pre) (post : Cells H) (ps : List H) (hnodup : ps.Nodup) :
    {n m : Nat} → LocalTele ζ ps.length n m → List H → Prop where
  | nil :
      ReturnedDomainsMatch E BPost post ps hnodup .nil List.nil
  | snocVar {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {A : Expr ζ ps.length n}
      {doms : List H} {d : H} {D : Expr ζ ps.length n} {u : Level ps.length} :
      ReturnedDomainsMatch E BPost post ps hnodup Ξ doms →
      TypedRead index E .all BPost post.node post.level ps hnodup Ξ (fun _ => none)
        d D (.sort u) →
      E[Ξ.toCtx] ⊢ D.subst Ξ.letSubst ≡ A.subst Ξ.letSubst : .sort u →
      ReturnedDomainsMatch E BPost post ps hnodup (Ξ.snocVar A) (doms ++ [d])
  | snocLet {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {A v : Expr ζ ps.length n}
      {doms : List H} {d : H} {D : Expr ζ ps.length n} {u : Level ps.length} :
      ReturnedDomainsMatch E BPost post ps hnodup Ξ doms →
      TypedRead index E .all BPost post.node post.level ps hnodup Ξ (fun _ => none)
        d D (.sort u) →
      E[Ξ.toCtx] ⊢ D.subst Ξ.letSubst ≡ A.subst Ξ.letSubst : .sort u →
      ReturnedDomainsMatch E BPost post ps hnodup (Ξ.snocLet A v) (doms ++ [d])

/-- The signed query postcondition in world `W`, the operands read at `BPre` and the answer at
`BPost`. -/
noncomputable def QueryPostWith (W : TWorld) (BPre BPost : BindingTable H W.E W.pre)
    (obs : QueryView H) : Prop :=
  let pre := obs.before
  let post := obs.after
  let params := obs.params
  ∀ (hnodup : params.Nodup),
    SafeScopedExpr index BPre pre params 0 obs.arg1 →
    (∀ b, obs.arg2 = some b → SafeScopedExpr index BPre pre params 0 b) →
    ∀ (bs₁ : List (H ⊕ (H × H))) (body₁ : H),
      peelWrittenBinders index pre.node obs.n obs.arg1 = some (bs₁, body₁) →
      ∀ (m : Nat) (Ξ : LocalTele W.ζ params.length obs.n m),
        PeelTeleDenotes index W.E BPre pre params hnodup bs₁ Ξ →
        LocalTeleWF W.E Ξ →
        match obs.kind, obs.result with
        | .infer, .expr res =>
          ∃ (piDoms : List H) (resBody : H)
            (e T : Expr W.ζ params.length obs.n) (uT : Level params.length),
            peelWrittenPis index post.node obs.n res = some (piDoms, resBody) ∧
            ReturnedDomainsMatch index W.E BPost post params hnodup Ξ piDoms ∧
            TypedRead index W.E .all BPost post.node post.level params hnodup Ξ (fun _ => none)
              resBody T (.sort uT) ∧
            TypedRead index W.E .all BPre pre.node pre.level params hnodup Ξ (fun _ => none)
              body₁ e (T.subst Ξ.letSubst) ∧
            W.E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT ∧
            W.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T.subst Ξ.letSubst
        | .whnf, .expr res =>
          ∀ (e : Expr W.ζ params.length obs.n) (T : Expr W.ζ params.length m),
            ExprDenotes index W.E .all BPre pre.node pre.level params hnodup Ξ (fun _ => none) body₁ e →
            W.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T →
            ∃ (lamDoms : List H) (resBody : H) (w : Expr W.ζ params.length obs.n),
              peelWrittenLams index post.node obs.n res = some (lamDoms, resBody) ∧
              ReturnedDomainsMatch index W.E BPost post params hnodup Ξ lamDoms ∧
              TypedRead index W.E .all BPost post.node post.level params hnodup Ξ (fun _ => none)
                resBody w T ∧
              W.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst ≡ w.subst Ξ.letSubst : T
        | .defEq, .flag true =>
          ∀ (b : H), obs.arg2 = some b →
            ∀ (bs₂ : List (H ⊕ (H × H))) (body₂ : H),
              peelWrittenBinders index pre.node obs.n b = some (bs₂, body₂) →
              ∀ (e₁ e₂ : Expr W.ζ params.length obs.n) (T : Expr W.ζ params.length m),
                ExprDenotes index W.E .all BPre pre.node pre.level params hnodup Ξ (fun _ => none) body₁ e₁ →
                ExprDenotes index W.E .all BPre pre.node pre.level params hnodup Ξ (fun _ => none) body₂ e₂ →
                W.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T →
                W.E[Ξ.toCtx] ⊢ e₂.subst Ξ.letSubst : T →
                W.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T
        | .defEq, .flag false => True
        | _, _ => False

/-- The signed query postcondition at settled cut `h` in world `W`. -/
noncomputable def QueryPostT (h : Cut H) (W : TWorld) (obs : QueryView H) : Prop :=
  QueryPostWith index W (W.pub index h obs.before) (W.pub index h obs.after) obs

end Leap.SessionTheory
