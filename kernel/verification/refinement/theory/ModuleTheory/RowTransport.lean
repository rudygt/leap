module

public import ModuleTheory.ReadingTransport
public import ModuleTheory.Placement
public import ModuleTheory.FieldTransport
public import ModuleTheory.RowClauses
public import ModuleTheory.Coupling
public import SessionTheory.Rows

/-!
# Row readings along a placement (N4)

`rowReads_placed`: the reading of an installed row moves along a world morphism to the placed row
in relocated cells. The type, value and rule trees are read by `reads_placed`, their projection
certificates by `projTeleOK_placed`; handles of the kind resolve, through the target's tables at
the corresponding sites, to placements with the mapped coordinates; numbers and flags are kept;
the universe parameters are renamed, so every reading at the source's parameter arity is cast to
the target's.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- The read site of the placed row that corresponds to a site of the source row. -/
def RowReadSite.reloc (ρ : Reloc) : RowReadSite Nat → RowReadSite Nat
  | .signature => .signature
  | .value => .value
  | .formerCtor j => .formerCtor j
  | .formerLevel => .formerLevel
  | .owner => .owner
  | .ruleCtor rule => .ruleCtor (RuleView.reloc ρ rule)
  | .ruleRhs rule => .ruleRhs (RuleView.reloc ρ rule)

/-- The placed row of a relocation. -/
def RowView.reloc (ρ : Reloc) (d : RowView Nat) : RowView Nat where
  name := ρ.decl d.name
  params := d.params.map ρ.name
  ty := ρ.node d.ty
  kind := KindView.reloc ρ d.kind
  unsafeFlag := d.unsafeFlag
  partialFlag := d.partialFlag
  identity := d.identity.map (IdentityView.reloc ρ)

theorem RowPlaced.eq {a b : Cells Nat} {ρ : Reloc} {d d' : RowView Nat} (row : RowPlaced a b ρ d d') :
    d' = RowView.reloc ρ d := by
  obtain ⟨⟨name, params, ty⟩, kind, unsafeFlag, partialFlag, identity⟩ := d'
  obtain ⟨hname, hparams, hty, hkind, hunsafe, hpartial, hidentity, -, -⟩ := row
  dsimp only at hname hparams hty hkind hunsafe hpartial hidentity
  subst hname hparams hty hkind hunsafe hpartial hidentity
  rfl

/-! ### Arity casts -/

section Arity

variable {ζ : Sigs} {E : Env ζ}

theorem arityExpr_instL {u v n ℓ : Nat} (h : u = v) (e : Expr ζ u n) (σ : Param v → Level ℓ) :
    InstLevel.inst σ (arityExpr h e) = InstLevel.inst (fun i => σ (Fin.cast h i)) e := by
  subst h
  rfl

theorem typedInst_arity {u v ℓ : Nat} (h : u = v) {t : Expr ζ ℓ 0} {e : Expr ζ u 0}
    {ls : List (Level ℓ)} (hu : ls.length = u) (hv : ls.length = v)
    (typed : E[.nil] ⊢ t : e{fun i : Param u => ls[i.val]'(by omega)}) :
    E[.nil] ⊢ t : (arityExpr h e){fun i : Param v => ls[i.val]'(by omega)} := by
  subst h
  exact typed

theorem defeqInst_arity {u v ℓ : Nat} (h : u = v) {t : Expr ζ ℓ 0} {e₁ e₂ : Expr ζ u 0}
    {ls : List (Level ℓ)} (hu : ls.length = u) (hv : ls.length = v)
    (conv : E[.nil] ⊢ t ≡ e₁{fun i : Param u => ls[i.val]'(by omega)} :
      e₂{fun i : Param u => ls[i.val]'(by omega)}) :
    E[.nil] ⊢ t ≡ (arityExpr h e₁){fun i : Param v => ls[i.val]'(by omega)} :
      (arityExpr h e₂){fun i : Param v => ls[i.val]'(by omega)} := by
  subst h
  exact conv

theorem level_cast_eval {k u v : Nat} (h₁ : k = u) (h₂ : u = v) (l : Level k) (ν : Param v → Nat) :
    ((h₁.trans h₂) ▸ l : Level v).eval ν = (h₁ ▸ l : Level u).eval (fun i => ν (Fin.cast h₂ i)) := by
  subst h₂
  subst h₁
  rfl

theorem ruleRedexPi_arity {u v : Nat} (h : u = v) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level u} {l : Level u} {ls' : Fin ι.nlevels → Level v} {l' : Level v}
    (hls : ∀ j, ls' j = h ▸ ls j) (hl : l' = h ▸ l)
    {dec : IndBlockDecor E η} {t : ι.SortIdx} {c : Fin (ι.allNctors t)} {e : Expr ζ u 0}
    (typed : E[.nil] ⊢ e : publicRuleRedexPiType E η ls l dec t c) :
    E[.nil] ⊢ arityExpr h e : publicRuleRedexPiType E η ls' l' dec t c := by
  subst h
  obtain rfl : ls' = ls := funext hls
  subst hl
  exact typed

theorem ruleRedexSat_arity {u v : Nat} (h : u = v) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level u} {l : Level u} {ls' : Fin ι.nlevels → Level v} {l' : Level v}
    (hls : ∀ j, ls' j = h ▸ ls j) (hl : l' = h ▸ l)
    {dec : IndBlockDecor E η} {t : ι.SortIdx} {c : Fin (ι.allNctors t)} {e : Expr ζ u 0}
    (conv : E[publicRuleRedexCtx E η ls l dec t c] ⊢ e.wkClosed.apps (fun w => .var w) ≡
      publicRuleSaturatedRedex E η ls l dec t c : publicRuleRedexRet E η ls dec t c) :
    E[publicRuleRedexCtx E η ls' l' dec t c] ⊢ (arityExpr h e).wkClosed.apps (fun w => .var w) ≡
      publicRuleSaturatedRedex E η ls' l' dec t c : publicRuleRedexRet E η ls' dec t c := by
  subst h
  obtain rfl : ls' = ls := funext hls
  subst hl
  exact conv

theorem param_cast {u v : Nat} (h : u = v) (i : Fin u) :
    (h ▸ (Level.param i : Level u) : Level v) = .param (Fin.cast h i) := by
  subst h
  rfl

theorem zero_cast {u v : Nat} (h : u = v) : (h ▸ (Level.zero : Level u) : Level v) = .zero := by
  subst h
  rfl

def arityLevel {u v : Nat} (h : u = v) (l : Level u) : Level v := h ▸ l

theorem typed_arity {u v : Nat} (h : u = v) {e : Expr ζ u 0} {l : Level u}
    (typed : E[.nil] ⊢ e : .sort l) : E[.nil] ⊢ arityExpr h e : .sort (arityLevel h l) := by
  subst h
  exact typed

theorem typedAt_arity {u v : Nat} (h : u = v) {e t : Expr ζ u 0}
    (typed : E[.nil] ⊢ e : t) : E[.nil] ⊢ arityExpr h e : arityExpr h t := by
  subst h
  exact typed

theorem projTeleOK_arity {H : Type} {index : H → Nat} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable H E pre} {nodes : Nat → Option (NodeView H)} {root : H} {u v : Nat}
    (h : u = v) {t : Expr ζ u 0} (hok : ProjTeleOK index E B nodes root t) :
    ProjTeleOK index E B nodes root (arityExpr h t) := by
  subst h
  exact hok

theorem arityTele_nil {u v : Nat} (h : u = v) : arityTele h (.nil : LocalTele ζ u 0 0) = .nil := by
  subst h
  rfl

end Arity

theorem Below.trans' {α : Type} {cells : Nat → Option α} {children : α → List Nat} {root i j : Nat}
    (h₁ : Below cells children root i) (h₂ : Below cells children i j) : Below cells children root j := by
  induction h₂ with
  | root => exact h₁
  | child _ hc hj ih => exact .child ih hc hj

/-! ### Raw trees under a relocation -/

section Raw

variable {a b : Cells Nat} {ρ : Reloc} {root : Nat}

/-- Every node of the source tree is a cell. -/
def TreeTotal (a : Cells Nat) (root : Nat) : Prop :=
  ∀ i, Below a.node NodeView.children root i → ∃ cell, a.node i = some cell

theorem placed_cell (placed : TreePlaced a b ρ root) (total : TreeTotal a root) {e : Nat}
    (below : Below a.node NodeView.children root e) {cell' : NodeView Nat}
    (h : b.node (ρ.node e) = some cell') : ∃ cell, a.node e = some cell ∧ cell' = NodeView.reloc ρ cell := by
  obtain ⟨cell, hc⟩ := total e below
  exact ⟨cell, hc, Option.some.inj (h.symm.trans (placed.node below hc))⟩

theorem nodesAvoids_placed (placed : TreePlaced a b ρ root) {e i : Nat}
    (below : Below a.node NodeView.children root e) (h : NodesAvoids id a.node e i) :
    NodesAvoids id b.node (ρ.node e) i := by
  induction h with
  | bound hn hne => exact .bound (placed.node below hn) hne
  | free hn => exact .free (placed.node below hn)
  | sort hn => exact .sort (placed.node below hn)
  | const hn => exact .const (placed.node below hn)
  | nat hn => exact .nat (placed.node below hn)
  | str hn => exact .str (placed.node below hn)
  | app hn _ _ ihf iha =>
    exact .app (placed.node below hn) (ihf (.child below hn (by simp [NodeView.children])))
      (iha (.child below hn (by simp [NodeView.children])))
  | lam hn _ _ ihd ihb =>
    exact .lam (placed.node below hn) (ihd (.child below hn (by simp [NodeView.children])))
      (ihb (.child below hn (by simp [NodeView.children])))
  | pi hn _ _ ihd ihb =>
    exact .pi (placed.node below hn) (ihd (.child below hn (by simp [NodeView.children])))
      (ihb (.child below hn (by simp [NodeView.children])))
  | letE hn _ _ _ iht ihv ihb =>
    exact .letE (placed.node below hn) (iht (.child below hn (by simp [NodeView.children])))
      (ihv (.child below hn (by simp [NodeView.children])))
      (ihb (.child below hn (by simp [NodeView.children])))
  | proj hn _ ihs => exact .proj (placed.node below hn) (ihs (.child below hn (by simp [NodeView.children])))

theorem nodesAvoids_of_placed (placed : TreePlaced a b ρ root) (total : TreeTotal a root) {y i : Nat}
    (h : NodesAvoids id b.node y i) :
    ∀ {e}, Below a.node NodeView.children root e → y = ρ.node e → NodesAvoids id a.node e i := by
  induction h with
  | bound hn hne =>
    intro e below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, NodeView.bound.injEq, reduceCtorEq] at hcell
    subst hcell
    exact .bound hc hne
  | free hn =>
    intro e below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, reduceCtorEq] at hcell
    exact .free hc
  | sort hn =>
    intro e below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, reduceCtorEq] at hcell
    exact .sort hc
  | const hn =>
    intro e below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, reduceCtorEq] at hcell
    exact .const hc
  | nat hn =>
    intro e below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, reduceCtorEq] at hcell
    exact .nat hc
  | str hn =>
    intro e below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, reduceCtorEq] at hcell
    exact .str hc
  | app hn _ _ ihf iha =>
    intro e below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, NodeView.app.injEq, reduceCtorEq] at hcell
    obtain ⟨rfl, rfl⟩ := hcell
    exact .app hc (ihf (.child below hc (by simp [NodeView.children])) rfl)
      (iha (.child below hc (by simp [NodeView.children])) rfl)
  | lam hn _ _ ihd ihb =>
    intro e below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, NodeView.lam.injEq, reduceCtorEq] at hcell
    obtain ⟨rfl, rfl⟩ := hcell
    exact .lam hc (ihd (.child below hc (by simp [NodeView.children])) rfl)
      (ihb (.child below hc (by simp [NodeView.children])) rfl)
  | pi hn _ _ ihd ihb =>
    intro e below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, NodeView.pi.injEq, reduceCtorEq] at hcell
    obtain ⟨rfl, rfl⟩ := hcell
    exact .pi hc (ihd (.child below hc (by simp [NodeView.children])) rfl)
      (ihb (.child below hc (by simp [NodeView.children])) rfl)
  | letE hn _ _ _ iht ihv ihb =>
    intro e below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, NodeView.letE.injEq, reduceCtorEq] at hcell
    obtain ⟨rfl, rfl, rfl⟩ := hcell
    exact .letE hc (iht (.child below hc (by simp [NodeView.children])) rfl)
      (ihv (.child below hc (by simp [NodeView.children])) rfl)
      (ihb (.child below hc (by simp [NodeView.children])) rfl)
  | proj hn _ ihs =>
    intro e below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, NodeView.proj.injEq, reduceCtorEq] at hcell
    obtain ⟨-, -, rfl⟩ := hcell
    exact .proj hc (ihs (.child below hc (by simp [NodeView.children])) rfl)

theorem piBodyAt_placed (placed : TreePlaced a b ρ root) {t k x : Nat}
    (below : Below a.node NodeView.children root t) (h : PiBodyAt id a.node t k x) :
    PiBodyAt id b.node (ρ.node t) k (ρ.node x) ∧ Below a.node NodeView.children root x := by
  induction h with
  | zero hn =>
    exact ⟨.zero (placed.node below hn), .child below hn (by simp [NodeView.children])⟩
  | succ hn _ ih =>
    obtain ⟨h', bx⟩ := ih (.child below hn (by simp [NodeView.children]))
    exact ⟨.succ (placed.node below hn) h', bx⟩

theorem piBodyAt_of_placed (placed : TreePlaced a b ρ root) (total : TreeTotal a root) {y k z : Nat}
    (h : PiBodyAt id b.node y k z) :
    ∀ {t}, Below a.node NodeView.children root t → y = ρ.node t →
      ∃ x, z = ρ.node x ∧ Below a.node NodeView.children root x ∧ PiBodyAt id a.node t k x := by
  induction h with
  | zero hn =>
    intro t below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, NodeView.pi.injEq, reduceCtorEq] at hcell
    obtain ⟨rfl, rfl⟩ := hcell
    exact ⟨_, rfl, .child below hc (by simp [NodeView.children]), .zero hc⟩
  | succ hn _ ih =>
    intro t below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, NodeView.pi.injEq, reduceCtorEq] at hcell
    obtain ⟨rfl, rfl⟩ := hcell
    obtain ⟨x, hx, bx, hp⟩ := ih (.child below hc (by simp [NodeView.children])) rfl
    exact ⟨x, hx, bx, .succ hc hp⟩

theorem piDomainAt_placed (placed : TreePlaced a b ρ root) {t k x : Nat}
    (below : Below a.node NodeView.children root t) (h : PiDomainAt id a.node t k x) :
    PiDomainAt id b.node (ρ.node t) k (ρ.node x) ∧ Below a.node NodeView.children root x := by
  induction h with
  | zero hn =>
    exact ⟨.zero (placed.node below hn), .child below hn (by simp [NodeView.children])⟩
  | succ hn _ ih =>
    obtain ⟨h', bx⟩ := ih (.child below hn (by simp [NodeView.children]))
    exact ⟨.succ (placed.node below hn) h', bx⟩

theorem piDomainAt_of_placed (placed : TreePlaced a b ρ root) (total : TreeTotal a root) {y k z : Nat}
    (h : PiDomainAt id b.node y k z) :
    ∀ {t}, Below a.node NodeView.children root t → y = ρ.node t →
      ∃ x, z = ρ.node x ∧ Below a.node NodeView.children root x ∧ PiDomainAt id a.node t k x := by
  induction h with
  | zero hn =>
    intro t below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, NodeView.pi.injEq, reduceCtorEq] at hcell
    obtain ⟨rfl, rfl⟩ := hcell
    exact ⟨_, rfl, .child below hc (by simp [NodeView.children]), .zero hc⟩
  | succ hn _ ih =>
    intro t below hy
    subst hy
    obtain ⟨cell, hc, hcell⟩ := placed_cell placed total below hn
    cases cell <;> simp only [NodeView.reloc, NodeView.pi.injEq, reduceCtorEq] at hcell
    obtain ⟨rfl, rfl⟩ := hcell
    obtain ⟨x, hx, bx, hp⟩ := ih (.child below hc (by simp [NodeView.children])) rfl
    exact ⟨x, hx, bx, .succ hc hp⟩

theorem rawUses_placed (placed : TreePlaced a b ρ root) (total : TreeTotal a root) {t np f : Nat}
    (below : Below a.node NodeView.children root t) :
    RawUses id b.node (ρ.node t) np f ↔ RawUses id a.node t np f := by
  constructor
  · rintro ⟨z, hz, hnot⟩
    obtain ⟨x, rfl, bx, hx⟩ := piBodyAt_of_placed placed total hz below rfl
    exact ⟨x, hx, fun hav => hnot (nodesAvoids_placed placed bx hav)⟩
  · rintro ⟨x, hx, hnot⟩
    obtain ⟨hx', bx⟩ := piBodyAt_placed placed below hx
    exact ⟨_, hx', fun hav => hnot (nodesAvoids_of_placed placed total hav bx rfl)⟩

theorem rawSupport_placed (placed : TreePlaced a b ρ root) (total : TreeTotal a root) {t np g j : Nat}
    (below : Below a.node NodeView.children root t) :
    RawSupport id b.node (ρ.node t) np g j ↔ RawSupport id a.node t np g j := by
  constructor
  · intro h
    induction h with
    | direct hj hd hnot =>
      obtain ⟨x, rfl, bx, hx⟩ := piDomainAt_of_placed placed total hd below rfl
      exact .direct hj hx fun hav => hnot (nodesAvoids_placed placed bx hav)
    | trans _ hj hd hnot ih =>
      obtain ⟨x, rfl, bx, hx⟩ := piDomainAt_of_placed placed total hd below rfl
      exact .trans ih hj hx fun hav => hnot (nodesAvoids_placed placed bx hav)
  · intro h
    induction h with
    | direct hj hd hnot =>
      obtain ⟨hd', bx⟩ := piDomainAt_placed placed below hd
      exact .direct hj hd' fun hav => hnot (nodesAvoids_of_placed placed total hav bx rfl)
    | trans _ hj hd hnot ih =>
      obtain ⟨hd', bx⟩ := piDomainAt_placed placed below hd
      exact .trans ih hj hd' fun hav => hnot (nodesAvoids_of_placed placed total hav bx rfl)

/-- A level tree placed constructor by constructor evaluates to the source's value at the renamed
parameters. -/
theorem rawUnivEval_placed {l : Nat} {u : Lvl Nat}
    (levels : ∀ v lv, Below a.level LevelView.children l v → a.level v = some lv →
      b.level (ρ.level v) = some (LevelView.reloc ρ lv))
    (h : RawUnivEval id a.level l u) :
    RawUnivEval id b.level (ρ.level l) (fun φ => u (φ ∘ ρ.name)) := by
  induction h with
  | zero hn => exact .zero (levels _ _ .root hn)
  | param hn => exact .param (levels _ _ .root hn)
  | succ hn _ ih =>
    exact .succ (levels _ _ .root hn) (ih fun v lv hv hlv =>
      levels v lv (Below.trans' (.child .root hn (by simp [LevelView.children])) hv) hlv)
  | max hn _ _ iha ihb =>
    exact .max (levels _ _ .root hn)
      (iha fun v lv hv hlv =>
        levels v lv (Below.trans' (.child .root hn (by simp [LevelView.children])) hv) hlv)
      (ihb fun v lv hv hlv =>
        levels v lv (Below.trans' (.child .root hn (by simp [LevelView.children])) hv) hlv)
  | imax hn _ _ iha ihb =>
    exact .imax (levels _ _ .root hn)
      (iha fun v lv hv hlv =>
        levels v lv (Below.trans' (.child .root hn (by simp [LevelView.children])) hv) hlv)
      (ihb fun v lv hv hlv =>
        levels v lv (Below.trans' (.child .root hn (by simp [LevelView.children])) hv) hlv)

theorem Below.head {α : Type} {cells : Nat → Option α} {children : α → List Nat} {root j : Nat}
    (h : Below cells children root j) :
    j = root ∨ ∃ cell k, cells root = some cell ∧ k ∈ children cell ∧ Below cells children k j := by
  induction h with
  | root => exact .inl rfl
  | child _ hc hj ih =>
    right
    rcases ih with rfl | ⟨cell', k, hr, hk, hb'⟩
    · exact ⟨_, _, hc, hj, .root⟩
    · exact ⟨cell', k, hr, hk, .child hb' hc hj⟩

/-- A reading reaches only cells. -/
theorem exprDenotes_total {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable Nat E pre} {a : Cells Nat} {ps : List Nat} {hn : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele ζ ps.length n m} {free : Nat → Option (Var n)} {e : Nat} {t : Expr ζ ps.length n}
    (read : ExprDenotes id E K B a.node a.level ps hn Ξ free e t) : TreeTotal a e := by
  induction read with
  | bound _ hn =>
    intro i hb
    rcases hb.head with rfl | ⟨_, _, hr, hk, _⟩
    · exact ⟨_, hn⟩
    · cases hr.symm.trans hn
      simp [NodeView.children] at hk
  | free hn =>
    intro i hb
    rcases hb.head with rfl | ⟨_, _, hr, hk, _⟩
    · exact ⟨_, hn⟩
    · cases hr.symm.trans hn
      simp [NodeView.children] at hk
  | sort hn =>
    intro i hb
    rcases hb.head with rfl | ⟨_, _, hr, hk, _⟩
    · exact ⟨_, hn⟩
    · cases hr.symm.trans hn
      simp [NodeView.children] at hk
  | const hn =>
    intro i hb
    rcases hb.head with rfl | ⟨_, _, hr, hk, _⟩
    · exact ⟨_, hn⟩
    · cases hr.symm.trans hn
      simp [NodeView.children] at hk
  | natLit hn =>
    intro i hb
    rcases hb.head with rfl | ⟨_, _, hr, hk, _⟩
    · exact ⟨_, hn⟩
    · cases hr.symm.trans hn
      simp [NodeView.children] at hk
  | strLit hn =>
    intro i hb
    rcases hb.head with rfl | ⟨_, _, hr, hk, _⟩
    · exact ⟨_, hn⟩
    · cases hr.symm.trans hn
      simp [NodeView.children] at hk
  | app hn _ _ ihf iha =>
    intro i hb
    rcases hb.head with rfl | ⟨_, _, hr, hk, hb'⟩
    · exact ⟨_, hn⟩
    · cases hr.symm.trans hn
      simp only [NodeView.children, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact ihf i hb'
      · exact iha i hb'
  | lam hn _ _ ihd ihb =>
    intro i hb
    rcases hb.head with rfl | ⟨_, _, hr, hk, hb'⟩
    · exact ⟨_, hn⟩
    · cases hr.symm.trans hn
      simp only [NodeView.children, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact ihd i hb'
      · exact ihb i hb'
  | pi hn _ _ ihd ihb =>
    intro i hb
    rcases hb.head with rfl | ⟨_, _, hr, hk, hb'⟩
    · exact ⟨_, hn⟩
    · cases hr.symm.trans hn
      simp only [NodeView.children, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact ihd i hb'
      · exact ihb i hb'
  | letE hn _ _ _ iht ihv ihb =>
    intro i hb
    rcases hb.head with rfl | ⟨_, _, hr, hk, hb'⟩
    · exact ⟨_, hn⟩
    · cases hr.symm.trans hn
      simp only [NodeView.children, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · exact iht i hb'
      · exact ihv i hb'
      · exact ihb i hb'
  | proj hn _ _ _ _ _ _ _ _ _ _ ih =>
    intro i hb
    rcases hb.head with rfl | ⟨_, _, hr, hk, hb'⟩
    · exact ⟨_, hn⟩
    · cases hr.symm.trans hn
      simp only [NodeView.children, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      exact ih i hb'

/-- The written constructor telescope reads its cells only through the raw uses and supports of the
written fields. -/
theorem writtenCtorTele_nodes {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable Nat E pre} {n₁ n₂ : Nat → Option (NodeView Nat)} {t₁ t₂ : Nat}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {hi : IsEmpty (Fin (ι.nindices s))} {dec : IndBlockDecor E η} {ty : Expr ζ ι.nlevels 0}
    (huse : ∀ f, RawUses id n₂ t₂ ι.nparams f ↔ RawUses id n₁ t₁ ι.nparams f)
    (hsup : ∀ g j, RawSupport id n₂ t₂ ι.nparams g j ↔ RawSupport id n₁ t₁ ι.nparams g j)
    (h : WrittenCtorTele id E η B n₁ t₁ s c hi dec ty) : WrittenCtorTele id E η B n₂ t₂ s c hi dec ty := by
  obtain ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, hd, huses, hsupp⟩ := h
  refine ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, hd, fun f hf => (huse f).trans (huses f hf), fun g => ?_⟩
  obtain ⟨m, ΓS, incl, A, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hsupp g
  refine ⟨m, ΓS, incl, A, τ, h1, h2, fun j hj => (hsup _ _).trans (h3 j hj), h4, h5, h6, ?_, h8⟩
  intro q' hq' hqf hmen
  obtain ⟨hlt, hs, hu, rest⟩ := h7 q' hq' hqf hmen
  exact ⟨hlt, (hsup _ _).mpr hs, (huse _).mpr hu, rest⟩

end Raw

/-! ### Kinds of a relocated row -/

section Kinds

variable {ρ : Reloc} {k : KindView Nat}

theorem reloc_definition {val : Nat} {hints : Metalean.Export.Hints}
    (h : KindView.reloc ρ k = .definition val hints) :
    ∃ v, val = ρ.node v ∧ k = .definition v hints := by
  cases k <;> simp only [KindView.reloc, KindView.definition.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl⟩

theorem reloc_quotient {q : String} (h : KindView.reloc ρ k = .quotient q) : k = .quotient q := by
  cases k <;> simp only [KindView.reloc, KindView.quotient.injEq, reduceCtorEq] at h
  rw [h]

theorem reloc_former {np ni : Nat} {ctors : List Nat} {rec refl : Bool} {nst : Nat} {all : List Nat}
    {res idx : Nat} (h : KindView.reloc ρ k = .former np ni ctors rec refl nst all res idx) :
    ∃ ctors₀ all₀ res₀ idx₀, ctors = ctors₀.map ρ.decl ∧ all = all₀.map ρ.decl ∧ res = ρ.level res₀ ∧
      idx = ρ.level idx₀ ∧ k = .former np ni ctors₀ rec refl nst all₀ res₀ idx₀ := by
  cases k <;> simp only [KindView.reloc, KindView.former.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem reloc_ctor {ind np nf : Nat} (h : KindView.reloc ρ k = .ctor ind np nf) :
    ∃ ind₀, ind = ρ.decl ind₀ ∧ k = .ctor ind₀ np nf := by
  cases k <;> simp only [KindView.reloc, KindView.ctor.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl⟩

theorem reloc_recursor {np ni nm nmin : Nat} {rules : List (RuleView Nat)} {kflag : Bool} {ind : Nat}
    (h : KindView.reloc ρ k = .recursor np ni nm nmin rules kflag ind) :
    ∃ rules₀ ind₀, rules = rules₀.map (RuleView.reloc ρ) ∧ ind = ρ.decl ind₀ ∧
      k = .recursor np ni nm nmin rules₀ kflag ind₀ := by
  cases k <;> simp only [KindView.reloc, KindView.recursor.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

end Kinds

/-! ### The placed reading -/

section Placed

variable {L₁ L₂ : LogicalWorld Nat} {r : HeadRen L₁.ζ L₂.ζ}
  {f₁ : RowReadSite Nat → RowFieldWorld L₁} {f₂ : RowReadSite Nat → RowFieldWorld L₂}
  {a b : Cells Nat} {ρ : Reloc}

/-- The declaration operands of a row's kind: a former's constructors, a constructor's or recursor's
parent, and a recursor's rule constructors. -/
def RowView.kindDecls (d : RowView Nat) : List Nat :=
  match d.kind with
  | .former _ _ ctors .. => ctors
  | .ctor parent .. => [parent]
  | .recursor _ _ _ _ rules _ parent => parent :: rules.map (·.ctor)
  | _ => []

/-- The cells a field world reads: its node and level tables. The counts and the key table are
placeholders that nothing may read; tree and level placements read only nodes and levels. -/
def _root_.Leap.SessionTheory.RowFieldWorld.cells {L : LogicalWorld Nat} (w : RowFieldWorld L) : Cells Nat :=
  ⟨0, 0, 0, fun _ => none, w.levels, w.nodes⟩

/-- How the source's and target's read sites are related: at every site, every tree the row reads is
placed between the two sites' cells with its bindings, and every level root of the row is placed
between them; every declaration operand of the kind resolves to a placement with the mapped
coordinate, and the logical tables' decorations follow the head map. -/
structure SitesPlaced (r : HeadRen L₁.ζ L₂.ζ) (f₁ : RowReadSite Nat → RowFieldWorld L₁)
    (f₂ : RowReadSite Nat → RowFieldWorld L₂) (ρ : Reloc) (d : RowView Nat) : Prop where
  trees : ∀ site, RowReadSite.InRow d site → ∀ root ∈ RowView.termRoots d,
    TreePlaced (f₁ site).cells (f₂ (RowReadSite.reloc ρ site)).cells ρ root ∧
    TreeBindingsPlaced (f₁ site).cells ρ root (f₁ site).table (f₂ (RowReadSite.reloc ρ site)).table r
  levels : ∀ site, RowReadSite.InRow d site → ∀ root ∈ RowView.levelRoots d,
    LevelsPlaced (f₁ site).cells (f₂ (RowReadSite.reloc ρ site)).cells ρ root
  operands : ∀ site, RowReadSite.InRow d site → ∀ n ∈ RowView.kindDecls d, ∀ p rc,
    (f₁ site).table.resolve n = some p →
    L₁.B.coord p = some rc →
    ∃ p', (f₂ (RowReadSite.reloc ρ site)).table.resolve (ρ.decl n) = some p' ∧
      L₂.B.coord p' = some (roleCoordMapHead r rc)
  decor : ∀ {ι} (η : Head L₁.ζ (.inductive ι)),
    L₂.B.indDecor (r.apply η) = (L₁.B.indDecor η).map (indBlockDecorMapHead r)

/-- N4: the reading of a row moves to the placed row. -/
theorem rowReads_placed (hE : EnvMap L₁.E L₂.E r) {d d' : RowView Nat} {o o' : Placement}
    (row : d' = RowView.reloc ρ d) (hm : d'.params.Nodup)
    (sites : SitesPlaced r f₁ f₂ ρ d)
    (atRow : ∀ rc, L₁.B.coord o = some rc → L₂.B.coord o' = some (roleCoordMapHead r rc))
    (reads : RowReadsWith id L₁ f₁ d o) : RowReadsWith id L₂ f₂ d' o' := by
  subst row
  obtain ⟨rc, hnd, ty₀, u, hco, htyD, htyP, htyTy, hden, hdef, hind, hctor, hrec, hquot⟩ := reads
  have hlen : d.params.length = (d.params.map ρ.name).length := (List.length_map _).symm
  obtain ⟨sigPlaced, sigBindings⟩ := sites.trees .signature trivial d.ty (List.mem_cons_self ..)
  have sigRead := reads_placed hE (MapsToHeadRen.all_right .all r) sigPlaced sigBindings hm
    htyD .root
  dsimp only [localTeleMapHead] at sigRead
  rw [arityTele_nil] at sigRead
  refine ⟨roleCoordMapHead r rc, hm, arityExpr hlen (ty₀.mapHead r), arityLevel hlen u,
    atRow rc hco, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sigRead
  · apply projTeleOK_arity
    exact projTeleOK_placed hE sigPlaced sigBindings htyP .root
  · exact typed_arity hlen (by simpa [Expr.mapHead] using defeq_mapHead hE htyTy)
  · intro ℓ ls hlen'
    obtain ⟨t, hdt, htty⟩ := hden ls (hlen'.trans hlen.symm)
    refine ⟨t.mapHead r, denoteCoord_mapHead hE sigBindings.decor hdt, ?_⟩
    have mapped := defeq_mapHead hE htty
    rw [Expr.mapHead_instL] at mapped
    exact typedInst_arity hlen (hlen'.trans hlen.symm) hlen' mapped
  · intro val hints hk hu hp
    obtain ⟨v, rfl, hk₀⟩ := reloc_definition hk
    obtain ⟨v₀, hvD, hvP, hvTy, hunf⟩ := hdef v hints hk₀ hu hp
    have hvRoot : v ∈ RowView.termRoots d := by simp [RowView.termRoots, hk₀]
    have inValue : RowReadSite.InRow d .value := by simp [RowReadSite.InRow, hk₀]
    obtain ⟨valPlaced, valBindings⟩ := sites.trees .value inValue v hvRoot
    have valRead := reads_placed hE (MapsToHeadRen.all_right .all r) valPlaced valBindings hm
      hvD .root
    dsimp only [localTeleMapHead] at valRead
    rw [arityTele_nil] at valRead
    refine ⟨arityExpr hlen (v₀.mapHead r), ?_, ?_, typedAt_arity hlen (defeq_mapHead hE hvTy), ?_⟩
    · exact valRead
    · apply projTeleOK_arity
      exact projTeleOK_placed hE valPlaced valBindings hvP .root
    · intro ℓ ls hlen' t lsFun hdt
      obtain ⟨t₀, hdt₀, -⟩ := hden ls (hlen'.trans hlen.symm)
      cases (denoteCoord_mapHead hE sigBindings.decor hdt₀).symm.trans hdt
      have mapped := defeq_mapHead hE (hunf ls (hlen'.trans hlen.symm) t₀ hdt₀)
      rw [Expr.mapHead_instL, Expr.mapHead_instL] at mapped
      exact defeqInst_arity hlen (hlen'.trans hlen.symm) hlen' mapped
  · intro np ni ctors rec refl nst all res idx hk
    obtain ⟨ctors₀, all₀, res₀, idx₀, rfl, rfl, rfl, rfl, hk₀⟩ := reloc_former hk
    obtain ⟨ι, η, sSort, dec, rfl, hdec, hnp, hni, hall, ⟨hct, hctors⟩, hnorec, htm, hnonprop,
      ⟨u_res, hEq, hraw, hlvD⟩⟩ := hind np ni ctors₀ rec refl nst all₀ res₀ idx₀ hk₀
    have hblk := hE.get_block η
    have hdec' : L₂.B.indDecor (r.apply η) = some (indBlockDecorMapHead r dec) := by
      rw [sites.decor η, hdec]; rfl
    refine ⟨ι, r.apply η, sSort, indBlockDecorMapHead r dec, rfl, hdec', hnp, hni,
      by simpa using hall, ⟨by simpa using hct, ?_⟩, hnorec,
      fun c => rowFieldExchange_mapHead hE (htm c), ?_,
      ⟨fun φ => u_res (φ ∘ ρ.name), hEq.trans hlen, ?_, ?_⟩⟩
    · intro j hj
      have hj₀ : j < ctors₀.length := by simpa using hj
      obtain ⟨occC, hresC, hcoC⟩ := hctors j hj₀
      obtain ⟨p', hres', hco'⟩ := sites.operands (.formerCtor j)
        (by simp [RowReadSite.InRow, hk₀, hj₀]) _ (by simp [RowView.kindDecls, hk₀]) occC _ hresC hcoC
      refine ⟨p', ?_, hco'⟩
      rw [List.getElem_map]
      exact hres'
    · intro hne0
      have hne0' : (L₁.E.get η).block.level ≠ .zero := by
        simpa [hblk, inductiveMapHead] using hne0
      obtain ⟨hord, hrecf⟩ := hnonprop hne0'
      refine ⟨fun s' c f => by simpa [hblk, inductiveMapHead, ctorMapHead, fieldMapHead] using hord s' c f,
        fun s' c rf => ?_⟩
      obtain ⟨u_r, hty_r, hle_r⟩ := hrecf s' c rf
      have hty_r' := defeq_mapHead hE hty_r
      refine ⟨u_r, ?_, by simpa [hblk, inductiveMapHead] using hle_r⟩
      rw [recFieldBaseType_mapHead (hE := hE)] at hty_r'
      simpa [hblk, inductiveMapHead, ctorMapHead, ctor_ordinaryTele_mapHead, Ctx.mapHead_append] using hty_r'
    · exact rawUnivEval_placed (sites.levels .formerLevel (by simp [RowReadSite.InRow, hk₀]) res₀
        (by simp [RowView.levelRoots, hk₀])) hraw
    · have hlvl : (L₂.E.get (r.apply η)).block.level = (L₁.E.get η).block.level := by
        rw [hblk]; rfl
      intro ν φ hφ
      rw [hlvl]
      refine Eq.trans ?_ (level_cast_eval hEq hlen (L₁.E.get η).block.level ν).symm
      apply hlvD
      intro i
      have := hφ (Fin.cast hlen i)
      simpa only [RowView.reloc, Function.comp, Fin.getElem_fin, Fin.val_cast, List.getElem_map]
        using this
  · intro ind np nf hk
    obtain ⟨ind₀, rfl, hk₀⟩ := reloc_ctor hk
    obtain ⟨ι, η, sSort, c, occInd, rfl, hresInd, hcoInd, hnp, hnf, hprop⟩ := hctor ind₀ np nf hk₀
    have hblk := hE.get_block η
    obtain ⟨p', hres', hco'⟩ := sites.operands .owner
      (by simp [RowReadSite.InRow, hk₀]) _ (by simp [RowView.kindDecls, hk₀]) occInd _ hresInd hcoInd
    refine ⟨ι, r.apply η, sSort, c, p', rfl, hres', hco', hnp, hnf, ?_⟩
    intro hl0 huniq hi dec₂ hdec₂
    rw [sites.decor η] at hdec₂
    obtain ⟨dec₁, hdec₁, rfl⟩ := Option.map_eq_some_iff.mp hdec₂
    obtain ⟨hEq, hwct⟩ := hprop (by simpa [hblk, inductiveMapHead] using hl0) huniq hi dec₁ hdec₁
    refine ⟨hEq.trans hlen, ?_⟩
    have htyD' := htyD
    have total := exprDenotes_total (a := (f₁ .signature).cells) htyD'
    have hwct₁ := writtenCtorTele_mapHead id hE (B₂ := (f₂ .signature).table) hwct
    have hwct₂ := writtenCtorTele_nodes (n₂ := (f₂ .signature).nodes) (t₂ := ρ.node d.ty)
      (fun f => rawUses_placed sigPlaced total .root) (fun g j => rawSupport_placed sigPlaced total .root)
      hwct₁
    have key : ∀ (n m : Nat) (h' : ι.nlevels = n) (hl : n = m) (e : Expr L₁.ζ n 0),
        WrittenCtorTele id L₂.E (r.apply η) (f₂ .signature).table (f₂ .signature).nodes (ρ.node d.ty) sSort c hi
          (indBlockDecorMapHead r dec₁) ((h' ▸ e : Expr L₁.ζ ι.nlevels 0).mapHead r) →
        WrittenCtorTele id L₂.E (r.apply η) (f₂ .signature).table (f₂ .signature).nodes (ρ.node d.ty) sSort c hi
          (indBlockDecorMapHead r dec₁) ((h'.trans hl) ▸ arityExpr hl (e.mapHead r)) := by
      intro n m h' hl e hw
      subst hl
      subst h'
      exact hw
    exact key _ _ hEq hlen ty₀ hwct₂
  · intro np ni nm nmin rules kflag ind hk
    obtain ⟨rules₀, ind₀, rfl, rfl, hk₀⟩ := reloc_recursor hk
    obtain ⟨ι, η, sSort, dec, occInd, hpsLen, rfl, hdec, hresInd, hcoInd, hnp, hni, hnm, hnmin,
      hkProp, hrules⟩ := hrec np ni nm nmin rules₀ kflag ind₀ hk₀
    have hblk := hE.get_block η
    have hdec' : L₂.B.indDecor (r.apply η) = some (indBlockDecorMapHead r dec) := by
      rw [sites.decor η, hdec]; rfl
    obtain ⟨rcInd, hrcInd⟩ : ∃ rc₀, L₁.B.coord occInd = some rc₀ := by
      cases sSort with
      | inl s => exact ⟨_, hcoInd⟩
      | inr a => exact ⟨_, hcoInd⟩
    obtain ⟨pInd, hresInd', hcoInd'⟩ := sites.operands .owner
      (by simp [RowReadSite.InRow, hk₀]) ind₀ (by simp [RowView.kindDecls, hk₀]) occInd rcInd hresInd hrcInd
    refine ⟨ι, r.apply η, sSort, indBlockDecorMapHead r dec, pInd, hlen.symm.trans hpsLen, rfl, hdec',
      hresInd', ?_, hnp, hni, hnm, hnmin, by simpa [hblk, inductiveMapHead] using hkProp, ?_⟩
    · cases sSort with
      | inl s =>
        obtain rfl := Option.some.inj (hrcInd.symm.trans hcoInd)
        exact hcoInd'
      | inr a =>
        obtain rfl := Option.some.inj (hrcInd.symm.trans hcoInd)
        change L₂.B.coord pInd = some (.ind ((L₂.E.get (r.apply η)).block.auxSorts a).head
          ((L₂.E.get (r.apply η)).block.auxSorts a).sort)
        rw [hblk]
        exact hcoInd'
    · intro ls l rule hrule
      obtain ⟨rule₀, hrule₀, rfl⟩ := List.mem_map.mp hrule
      obtain ⟨c, occC, rhs₀, hnf, hresC, hcoC, hrhsD, hrhsP, hrhsTy, hrhsEq⟩ := hrules rule₀ hrule₀
      dsimp only at hrhsD hrhsP
      have hrhsRoot : rule₀.rhs ∈ RowView.termRoots d := by
        simp only [RowView.termRoots, hk₀]
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map_of_mem (f := fun rule => rule.rhs) hrule₀))
      have inRhs : RowReadSite.InRow d (.ruleRhs rule₀) := by simp [RowReadSite.InRow, hk₀, hrule₀]
      have inCtor : RowReadSite.InRow d (.ruleCtor rule₀) := by simp [RowReadSite.InRow, hk₀, hrule₀]
      obtain ⟨rhsPlaced, rhsBindings⟩ := sites.trees (.ruleRhs rule₀) inRhs rule₀.rhs hrhsRoot
      have rhsRead := reads_placed hE (MapsToHeadRen.all_right .all r) rhsPlaced rhsBindings hm
        hrhsD .root
      dsimp only [localTeleMapHead] at rhsRead
      rw [arityTele_nil] at rhsRead
      have hls : ∀ j, ls j = hlen ▸ (if hop : dec.onlyProp = true then
          (Level.param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩ : Level d.params.length)
          else .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩) := by
        intro j
        dsimp only [ls, indBlockDecorMapHead]
        by_cases hop : dec.onlyProp = true
        · simp only [hop, ↓reduceDIte, param_cast]; rfl
        · simp only [hop, Bool.false_eq_true, ↓reduceDIte, param_cast]; rfl
      have hl : l = hlen ▸ (if hop : dec.onlyProp = true then (Level.zero : Level d.params.length)
          else .param ⟨0, by simp [hop] at hpsLen; omega⟩) := by
        dsimp only [l, indBlockDecorMapHead]
        by_cases hop : dec.onlyProp = true
        · simp only [hop, ↓reduceDIte, zero_cast]; rfl
        · simp only [hop, Bool.false_eq_true, ↓reduceDIte, param_cast]; rfl
      have hcoMain : ∃ rc₀, L₁.B.coord occC = some rc₀ := by
        cases sSort with
        | inl s => exact ⟨_, hcoC⟩
        | inr a => exact ⟨_, hcoC.1⟩
      obtain ⟨rc₀, hrc₀⟩ := hcoMain
      have hdecl : rule₀.ctor ∈ RowView.kindDecls d := by
        simp only [RowView.kindDecls, hk₀]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun rule => rule.ctor) hrule₀)
      obtain ⟨p', hres', hco'⟩ := sites.operands (.ruleCtor rule₀) inCtor rule₀.ctor hdecl occC rc₀ hresC hrc₀
      refine ⟨c, p', arityExpr hlen (rhs₀.mapHead r), hnf, hres', ?_, ?_, ?_, ?_, ?_⟩
      · cases sSort with
        | inl s =>
          rw [hcoC] at hrc₀
          cases hrc₀
          exact hco'
        | inr a =>
          obtain ⟨hcoC1, haux⟩ := hcoC
          rw [hcoC1] at hrc₀
          cases hrc₀
          have hAuxLift : ∀ (B₂ : Inductive L₂.ζ ι),
              B₂ = inductiveMapHead r (L₁.E.get η).block →
              let aux := B₂.auxSorts a
              let c_aux := c.cast aux.nctors_eq.symm
              L₂.B.coord p' = some (.ctor aux.head aux.sort c_aux) ∧
              ∀ dec_aux, L₂.B.indDecor aux.head = some dec_aux →
                (∀ (j : Fin (ι.allCtorArity (.inr a) c)),
                  (((indBlockDecorMapHead (E₂ := L₂.E) r dec).ctorPerm (.inr a) c).toMeta j).val =
                    ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, by
                      have hj := j.isLt; have h := aux.ctorArity_eq c
                      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields,
                        c_aux] at hj h ⊢
                      omega⟩).val) ∧
                ((indBlockDecorMapHead (E₂ := L₂.E) r dec).srcFields (.inr a) c =
                  (Ctx.substN (B₂.auxParams (r.apply η) a Level.param .var)
                    (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
                    ((dec_aux.srcFields (.inl aux.sort) c_aux){B₂.auxLevels a Level.param})).castEnd
                    (by
                      have h := aux.ctorArity_eq c
                      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields,
                        c_aux] at h ⊢
                      omega)) := by
            intro B₂ hB₂; subst hB₂
            refine ⟨hco', fun dec_aux₂ hdec_aux₂ => ?_⟩
            have hdecInj : ∀ {ι'} (η' : Head L₁.ζ (.inductive ι'))
                (dec₂ : IndBlockDecor L₂.E (r.apply η')), L₂.B.indDecor (r.apply η') = some dec₂ →
                ∃ dec₁, L₁.B.indDecor η' = some dec₁ ∧ dec₂ = indBlockDecorMapHead r dec₁ :=
              fun η' dec₂ h => by
                rw [sites.decor η'] at h
                exact (Option.map_eq_some_iff.mp h).imp fun _ h => ⟨h.1, h.2.symm⟩
            obtain ⟨dec_aux₁, hdec_aux₁, rfl⟩ :=
              hdecInj ((L₁.E.get η).block.auxSorts a).head dec_aux₂ hdec_aux₂
            obtain ⟨hperm, hsrc⟩ := haux dec_aux₁ hdec_aux₁
            refine ⟨fun j => hperm j, ?_⟩
            simp only [indBlockDecorMapHead, hsrc, ctx_castEnd_mapHead]
            congr 1
            rw [Ctx.mapHead_substN, Ctx.mapHead_instL]
            congr 1
            funext q
            exact inductive_auxParams_mapHead ((L₁.E.get η).block) r η a Level.param .var q
          exact hAuxLift (L₂.E.get (r.apply η)).block hblk
      · dsimp only
        exact rhsRead
      · dsimp only
        apply projTeleOK_arity
        exact projTeleOK_placed hE rhsPlaced rhsBindings hrhsP .root
      · have hty' := defeq_mapHead hE hrhsTy
        rw [publicRuleRedexPiType_mapHead hE] at hty'
        exact ruleRedexPi_arity hlen hls hl hty'
      · have hEq' := defeq_mapHead hE hrhsEq
        rw [publicRuleRedexCtx_mapHead hE, publicRuleRedexRet_mapHead hE,
          publicRuleSaturatedRedex_mapHead hE, expr_apps_mapHead, expr_wkClosed_mapHead] at hEq'
        exact ruleRedexSat_arity hlen hls hl hEq'
  · intro q hk
    obtain ⟨η, h1, h2, h3, h4⟩ := hquot q (reloc_quotient hk)
    exact ⟨r.apply η, fun h => by rw [h1 h]; rfl, fun h => by rw [h2 h]; rfl,
      fun h => by rw [h3 h]; rfl, fun h => by rw [h4 h]; rfl⟩

end Placed

end Leap.ModuleTheory
