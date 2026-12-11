module

public import ModuleTheory.Placement
public import SessionTheory.Block
public import SessionTheory.Tables

/-! # Exact structural readings of induction-hypothesis witnesses -/

@[expose] public section

namespace Leap.SessionTheory

open Leap.EndStatement

variable {H : Type} {index : H → Nat}

private theorem forall₂_transport {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop}
    {T : α → γ → Prop} (trans : ∀ a b c, R a b → S b c → T a c)
    {xs : List α} {ys : List β} {zs : List γ}
    (hxy : List.Forall₂ R xs ys) (hyz : List.Forall₂ S ys zs) : List.Forall₂ T xs zs := by
  induction hxy generalizing zs with
  | nil => cases hyz; exact .nil
  | cons hxy _ ih =>
    cases hyz with
    | cons hyz tail => exact .cons (trans _ _ _ hxy hyz) (ih tail)

theorem UnivTreeEq.read_left {a b : Cells H} {x y : H} {raw : RawUniv}
    (eq : UnivTreeEq index a b x y) (read : RawUnivTreeDenotes index b y raw) :
    RawUnivTreeDenotes index a x raw := by
  induction eq generalizing raw with
  | zero hx hy =>
    cases read <;> simp_all only [Option.some.injEq, reduceCtorEq]
    exact .zero hx
  | param hx hy names =>
    cases read with
    | param hy' name =>
      rw [hy] at hy'
      cases Option.some.inj hy'
      obtain ⟨nm, left, right⟩ := names
      exact .param hx ((nameDenotes_det index right name) ▸ left)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | succ hx hy _ ih =>
    cases read with
    | succ hy' read =>
      rw [hy] at hy'
      cases Option.some.inj hy'
      exact .succ hx (ih read)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | max hx hy _ _ ih₁ ih₂ =>
    cases read with
    | max hy' read₁ read₂ =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl⟩ := LevelView.max.inj (Option.some.inj hy')
      exact .max hx (ih₁ read₁) (ih₂ read₂)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | imax hx hy _ _ ih₁ ih₂ =>
    cases read with
    | imax hy' read₁ read₂ =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl⟩ := LevelView.imax.inj (Option.some.inj hy')
      exact .imax hx (ih₁ read₁) (ih₂ read₂)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]

theorem ExprTreeEq.read_left {a b : Cells H} {x y : H} {raw : RawExpr}
    (eq : ExprTreeEq index a b x y) (read : RawExprTreeDenotes index b y raw) :
    RawExprTreeDenotes index a x raw := by
  induction eq generalizing raw with
  | free hx hy => cases read <;> simp_all only [Option.some.injEq, reduceCtorEq]
  | bound hx hy =>
    cases read with
    | bound hy' =>
      rw [hy] at hy'
      cases Option.some.inj hy'
      exact .bound hx
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | sort hx hy eq =>
    cases read with
    | sort hy' read =>
      rw [hy] at hy'
      cases Option.some.inj hy'
      exact .sort hx (eq.read_left read)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | const hx hy names levels =>
    cases read with
    | const hy' name read =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl⟩ := NodeView.const.inj (Option.some.inj hy')
      obtain ⟨nm, left, right⟩ := names
      exact .const hx ((nameDenotes_det index right name) ▸ left)
        (forall₂_transport (fun _ _ _ => UnivTreeEq.read_left) levels read)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | app hx hy _ _ ih₁ ih₂ =>
    cases read with
    | app hy' read₁ read₂ =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl⟩ := NodeView.app.inj (Option.some.inj hy')
      exact .app hx (ih₁ read₁) (ih₂ read₂)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | lam hx hy _ _ ih₁ ih₂ =>
    cases read with
    | lam hy' read₁ read₂ =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl⟩ := NodeView.lam.inj (Option.some.inj hy')
      exact .lam hx (ih₁ read₁) (ih₂ read₂)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | pi hx hy _ _ ih₁ ih₂ =>
    cases read with
    | pi hy' read₁ read₂ =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl⟩ := NodeView.pi.inj (Option.some.inj hy')
      exact .pi hx (ih₁ read₁) (ih₂ read₂)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | letE hx hy _ _ _ ih₁ ih₂ ih₃ =>
    cases read with
    | letE hy' read₁ read₂ read₃ =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl, rfl⟩ := NodeView.letE.inj (Option.some.inj hy')
      exact .letE hx (ih₁ read₁) (ih₂ read₂) (ih₃ read₃)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | proj hx hy names _ ih =>
    cases read with
    | proj hy' name read =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl, rfl⟩ := NodeView.proj.inj (Option.some.inj hy')
      obtain ⟨nm, left, right⟩ := names
      exact .proj hx ((nameDenotes_det index right name) ▸ left) (ih read)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | natLit hx hy =>
    cases read with
    | natLit hy' =>
      rw [hy] at hy'
      cases Option.some.inj hy'
      exact .natLit hx
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | strLit hx hy =>
    cases read with
    | strLit hy' =>
      rw [hy] at hy'
      cases Option.some.inj hy'
      exact .strLit hx
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]

theorem exprTrees_read_left {a b : Cells H} {xs ys : List H} {raw : List RawExpr}
    (eq : List.Forall₂ (ExprTreeEq index a b) xs ys)
    (read : List.Forall₂ (RawExprTreeDenotes index b) ys raw) :
    List.Forall₂ (RawExprTreeDenotes index a) xs raw :=
  forall₂_transport (fun _ _ _ => ExprTreeEq.read_left) eq read

theorem rawUnivTreeDenotes_det {a : Cells H} {k : H} {u v : RawUniv}
    (left : RawUnivTreeDenotes index a k u) (right : RawUnivTreeDenotes index a k v) : u = v := by
  induction left generalizing v <;> cases right <;> grind only [nameDenotes_det]

theorem forall₂_right_eq {α β : Type} {R : α → β → Prop}
    (unique : ∀ {x y z}, R x y → R x z → y = z) {xs : List α} {ys zs : List β}
    (left : List.Forall₂ R xs ys) (right : List.Forall₂ R xs zs) : ys = zs := by
  induction left generalizing zs with
  | nil => cases right; rfl
  | cons hleft _ ih =>
    cases right with
    | cons hright tail => rw [unique hleft hright, ih tail]

theorem rawExprTreeDenotes_det {a : Cells H} {k : H} {u v : RawExpr}
    (left : RawExprTreeDenotes index a k u) (right : RawExprTreeDenotes index a k v) : u = v := by
  have univLists : ∀ {ks us vs}, List.Forall₂ (RawUnivTreeDenotes index a) ks us →
      List.Forall₂ (RawUnivTreeDenotes index a) ks vs → us = vs :=
    forall₂_right_eq (R := RawUnivTreeDenotes index a) (fun h₁ h₂ => rawUnivTreeDenotes_det h₁ h₂)
  induction left generalizing v <;> cases right <;> grind only
    [nameDenotes_det, rawUnivTreeDenotes_det]

theorem rawExprTreesDenotes_det {a : Cells H} {ks : List H} {us vs : List RawExpr}
    (left : List.Forall₂ (RawExprTreeDenotes index a) ks us)
    (right : List.Forall₂ (RawExprTreeDenotes index a) ks vs) : us = vs :=
  forall₂_right_eq (R := RawExprTreeDenotes index a) (fun h₁ h₂ => rawExprTreeDenotes_det h₁ h₂) left right

/-- Structural declaration names at constants and projections follow their read-site route. -/
def _root_.Leap.EndStatement.RawExpr.mapDecl (rename : Lean.Name → Lean.Name) : RawExpr → RawExpr
  | .bound i => .bound i
  | .sort u => .sort u
  | .const n us => .const (rename n) us
  | .app f x => .app (f.mapDecl rename) (x.mapDecl rename)
  | .lam d b => .lam (d.mapDecl rename) (b.mapDecl rename)
  | .pi d b => .pi (d.mapDecl rename) (b.mapDecl rename)
  | .letE t v b => .letE (t.mapDecl rename) (v.mapDecl rename) (b.mapDecl rename)
  | .proj n i x => .proj (rename n) i (x.mapDecl rename)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

end Leap.SessionTheory

namespace Leap.ModuleTheory

open Leap.SessionTheory
open Leap.EndStatement

theorem rawUnivTreeDenotes_placed {a b : Cells Nat} {ρ : Reloc} {root : Nat}
    (cells : ∀ {i value}, Below a.level LevelView.children root i → a.level i = some value →
      b.level (ρ.level i) = some (LevelView.reloc ρ value))
    (names : ∀ {i p n}, Below a.level LevelView.children root i → a.level i = some (.param p) →
      NameDenotes id a.key p n → NameDenotes id b.key (ρ.name p) n)
    {i : Nat} {raw : RawUniv} (read : RawUnivTreeDenotes id a i raw)
    (below : Below a.level LevelView.children root i) : RawUnivTreeDenotes id b (ρ.level i) raw := by
  induction read with
  | zero cell => exact .zero (cells below cell)
  | param cell name => exact .param (cells below cell) (names below cell name)
  | succ cell _ ih => exact .succ (cells below cell) (ih (.child below cell (by simp [LevelView.children])))
  | max cell _ _ ih₁ ih₂ =>
    exact .max (cells below cell) (ih₁ (.child below cell (by simp [LevelView.children])))
      (ih₂ (.child below cell (by simp [LevelView.children])))
  | imax cell _ _ ih₁ ih₂ =>
    exact .imax (cells below cell) (ih₁ (.child below cell (by simp [LevelView.children])))
      (ih₂ (.child below cell (by simp [LevelView.children])))

/-- Relocate a raw tree while preserving structural parameter names and routing declaration names. -/
theorem rawExprTreeDenotes_placed {a b : Cells Nat} {ρ : Reloc} {root : Nat}
    {rename : Lean.Name → Lean.Name} (placement : TreePlaced a b ρ root)
    (constName : ∀ {i p us n}, Below a.node NodeView.children root i → a.node i = some (.const p us) →
      NameDenotes id a.key p n → NameDenotes id b.key (ρ.decl p) (rename n))
    (projName : ∀ {i p f arg n}, Below a.node NodeView.children root i → a.node i = some (.proj p f arg) →
      NameDenotes id a.key p n → NameDenotes id b.key (ρ.decl p) (rename n))
    (paramName : ∀ {i cell l j p n}, Below a.node NodeView.children root i → a.node i = some cell →
      l ∈ NodeView.levels cell → Below a.level LevelView.children l j → a.level j = some (.param p) →
      NameDenotes id a.key p n → NameDenotes id b.key (ρ.name p) n)
    {i : Nat} {raw : RawExpr} (read : RawExprTreeDenotes id a i raw)
    (below : Below a.node NodeView.children root i) :
    RawExprTreeDenotes id b (ρ.node i) (raw.mapDecl rename) := by
  have level {i cell l u} (below : Below a.node NodeView.children root i)
      (atCell : a.node i = some cell) (mem : l ∈ NodeView.levels cell)
      (read : RawUnivTreeDenotes id a l u) : RawUnivTreeDenotes id b (ρ.level l) u :=
    rawUnivTreeDenotes_placed (placement.level below atCell mem)
      (paramName below atCell mem) read .root
  induction read with
  | bound cell => exact .bound (index := id) (placement.node below cell)
  | sort cell read =>
    exact .sort (index := id) (placement.node below cell) (level below cell (by simp [NodeView.levels]) read)
  | @const _ _ ls _ _ cell name read =>
    refine .const (index := id) (placement.node below cell) (constName below cell name) ?_
    have each : ∀ l ∈ ls, ∀ {u}, RawUnivTreeDenotes id a l u → RawUnivTreeDenotes id b (ρ.level l) u :=
      fun l mem {_} read => level below cell (show l ∈ NodeView.levels (.const _ ls) from mem) read
    clear cell name below
    induction read with
    | nil => exact .nil
    | cons rel _ ih =>
      exact .cons (each _ (List.mem_cons_self ..) rel) (ih fun l mem => each l (List.mem_cons_of_mem _ mem))
  | app cell _ _ ih₁ ih₂ =>
    exact .app (index := id) (placement.node below cell) (ih₁ (.child below cell (by simp [NodeView.children])))
      (ih₂ (.child below cell (by simp [NodeView.children])))
  | lam cell _ _ ih₁ ih₂ =>
    exact .lam (index := id) (placement.node below cell) (ih₁ (.child below cell (by simp [NodeView.children])))
      (ih₂ (.child below cell (by simp [NodeView.children])))
  | pi cell _ _ ih₁ ih₂ =>
    exact .pi (index := id) (placement.node below cell) (ih₁ (.child below cell (by simp [NodeView.children])))
      (ih₂ (.child below cell (by simp [NodeView.children])))
  | letE cell _ _ _ ih₁ ih₂ ih₃ =>
    exact .letE (index := id) (placement.node below cell) (ih₁ (.child below cell (by simp [NodeView.children])))
      (ih₂ (.child below cell (by simp [NodeView.children])))
      (ih₃ (.child below cell (by simp [NodeView.children])))
  | proj cell name _ ih =>
    exact .proj (index := id) (placement.node below cell) (projName below cell name)
      (ih (.child below cell (by simp [NodeView.children])))
  | natLit cell => exact .natLit (index := id) (placement.node below cell)
  | strLit cell => exact .strLit (index := id) (placement.node below cell)

end Leap.ModuleTheory
