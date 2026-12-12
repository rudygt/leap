module

public import ModuleTheory.Coupling
public import ModuleTheory.ReadingTransport

/-! # Operand resolution under placement of a captured field -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

/-- The declarations and spellings tested at a site follow the placement of
its captured bindings. -/
structure RefsPlacedAt (φ : Placement → Placement) (ρ : Reloc) (source target : Capture Nat)
    (operands : Nat → Prop) (spellings : Lean.Name → Prop) : Prop where
  resolve : ∀ {n o}, operands n → resolveAt source n = some o → resolveAt target (ρ.decl n) = some (φ o)
  support : ∀ {s o}, spellings s → supportAt source s = some o → supportAt target s = some (φ o)

def TreeDeclOperand (a : Cells Nat) (root n : Nat) : Prop :=
  ∃ i cell, Below a.node NodeView.children root i ∧ a.node i = some cell ∧ n ∈ NodeView.declarations cell

def TreeSpelling (a : Cells Nat) (root : Nat) (s : Lean.Name) : Prop :=
  ∃ i cell, Below a.node NodeView.children root i ∧ a.node i = some cell ∧ s ∈ NodeView.spellings cell

abbrev TreeRefsPlaced (φ : Placement → Placement) (ρ : Reloc) (source target : Capture Nat) (root : Nat) :=
  RefsPlacedAt φ ρ source target (TreeDeclOperand source.cells root) (TreeSpelling source.cells root)

/-- The captured resolver is itself the head reading for installed operands. -/
def OccurrenceHead (c : Capture Nat) (n : Nat) (o : Placement) : Prop := resolveAt c n = some o

theorem occurrenceHead_unique (c : Capture Nat) {n : Nat} {s t : Placement}
    (left : OccurrenceHead c n s) (right : OccurrenceHead c n t) : s = t :=
  Option.some.inj (left.symm.trans right)

theorem TreeRefsPlaced.const {φ : Placement → Placement} {ρ : Reloc} {source target : Capture Nat} {root : Nat}
    (h : TreeRefsPlaced φ ρ source target root) {i n : Nat} {us : List Nat} {o : Placement}
    (below : Below source.cells.node NodeView.children root i)
    (cell : source.cells.node i = some (.const n us)) (read : OccurrenceHead source n o) :
    OccurrenceHead target (ρ.decl n) (φ o) :=
  h.resolve ⟨i, _, below, cell, by simp [NodeView.declarations]⟩ read

theorem TreeRefsPlaced.proj {φ : Placement → Placement} {ρ : Reloc} {source target : Capture Nat} {root : Nat}
    (h : TreeRefsPlaced φ ρ source target root) {i n field subject : Nat} {o : Placement}
    (below : Below source.cells.node NodeView.children root i)
    (cell : source.cells.node i = some (.proj n field subject)) (read : OccurrenceHead source n o) :
    OccurrenceHead target (ρ.decl n) (φ o) :=
  h.resolve ⟨i, _, below, cell, by simp [NodeView.declarations]⟩ read

/-- The public tables preserve each demanded binding and the meaning of its
coordinate along a world morphism. -/
theorem RefsPlacedAt.pub {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {ρ : Reloc} {source target : Capture Nat} {a : Cells Nat} {root : Nat}
    (h : RefsPlacedAt φ ρ source target (TreeDeclOperand a root) (TreeSpelling a root)) :
    TreeBindingsPlaced a ρ root (TWorld.pubAt Ws source) (TWorld.pubAt Wt target) m.ρ where
  seed := m.seed
  decor := fun η d hd => by
    change Wt.indDecor (m.ρ.apply η) = _
    rw [m.decor η, show Ws.indDecor η = some d from hd]
    rfl
  decl := fun below cell n hn o rc read role => ⟨φ o, h.resolve ⟨_, _, below, cell, hn⟩ read, m.coord _ _ role⟩
  support := fun below cell s hs o rc read role =>
    ⟨φ o, h.support ⟨_, _, below, cell, hs⟩ read, m.coord _ _ role⟩

/-- The checker keeps the same correspondence after filtering out missing coordinates. -/
theorem TreeRefsPlaced.chk {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {ρ : Reloc} {source target : Capture Nat} {root : Nat} (h : TreeRefsPlaced φ ρ source target root) :
    TreeBindingsPlaced source.cells ρ root (TWorld.chkAt Ws source) (TWorld.chkAt Wt target) m.ρ where
  seed := m.seed
  decor := fun η d hd => by
    change Wt.indDecor (m.ρ.apply η) = _
    rw [m.decor η, show Ws.indDecor η = some d from hd]
    rfl
  decl := by
    intro i cell below atCell n hn o rc read role
    have readPublic := (onCoordinates_eq_some.mp read).1
    have targetRole := m.coord _ _ role
    exact ⟨φ o, onCoordinates_eq_some.mpr ⟨h.resolve ⟨i, cell, below, atCell, hn⟩ readPublic,
      by simp [targetRole]⟩, targetRole⟩
  support := by
    intro i cell below atCell s hs o rc read role
    have readPublic := (onCoordinates_eq_some.mp read).1
    have targetRole := m.coord _ _ role
    exact ⟨φ o, onCoordinates_eq_some.mpr ⟨h.support ⟨i, cell, below, atCell, hs⟩ readPublic,
      by simp [targetRole]⟩, targetRole⟩

/-- A stage-F table can be built from unique recorded family tests and the
fresh family placements. Inherited bindings keep their predecessor routes. -/
theorem familyStageTableAt_exists {H : Type} {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} (before : BindingTable H E pre)
    {ι : IndSig} (I : Inductive ζ ι) (decor : IndBlockDecor (E.snoc (.inductive I)) .here)
    (occ : Nat → Placement) (family : H → Fin ι.nsorts → Prop)
    (spelling : Lean.Name → Fin ι.nsorts → Prop)
    (occInj : Function.Injective fun s : Fin ι.nsorts => occ s.val)
    (vacant : ∀ s : Fin ι.nsorts, before.coord (occ s.val) = none)
    (familyUnique : ∀ slot s t, family slot s → family slot t → s = t)
    (spellingUnique : ∀ name s t, spelling name s → spelling name t → s = t) :
    ∃ B, FamilyStageTableAt before I decor occ family spelling B := by
  classical
  let step : E.as ⟶ (E.snoc (.inductive I)).as := .step .refl
  let route {α : Type} (test : α → Fin ι.nsorts → Prop) (fallback : α → Option Placement) (x : α) :=
    if h : ∃ s, test x s then some (occ h.choose.val) else fallback x
  have routeSpec {α : Type} (test : α → Fin ι.nsorts → Prop) (fallback : α → Option Placement)
      (exactly : ∀ x s t, test x s → test x t → s = t) (x : α) (o : Placement) :
      route test fallback x = some o ↔ (∃ s, test x s ∧ o = occ s.val) ∨
        ((¬ ∃ s, test x s) ∧ fallback x = some o) := by
    unfold route
    split
    · rename_i selected
      simp only [Option.some.injEq, selected, not_true_eq_false, false_and, or_false]
      constructor
      · intro same
        exact ⟨selected.choose, selected.choose_spec, same.symm⟩
      · rintro ⟨s, hit, rfl⟩
        rw [exactly x _ s selected.choose_spec hit]
    · rename_i miss
      simp only [miss, not_false_eq_true, true_and]
      exact ⟨fun h => .inr h, fun h => h.elim (fun ⟨s, hs, _⟩ => (miss ⟨s, hs⟩).elim) id⟩
  let coord (o : Placement) : Option (RoleCoord (ζ := ζ.snoc (.inductive ι))) :=
    if h : ∃ s : Fin ι.nsorts, o = occ s.val then some (.ind .here h.choose)
    else (before.coord o).map (fun rc => rc.map step.sigs)
  have coordSpec (o : Placement) (rc : RoleCoord (ζ := ζ.snoc (.inductive ι))) :
      coord o = some rc ↔ (∃ s : Fin ι.nsorts, o = occ s.val ∧ rc = .ind .here s) ∨
        (∃ rc₀, before.coord o = some rc₀ ∧ rc = rc₀.map step.sigs) := by
    unfold coord
    split
    · rename_i selected
      have empty : before.coord o = none := by rw [selected.choose_spec]; exact vacant selected.choose
      simp only [Option.some.injEq, empty, reduceCtorEq, false_and, exists_false, or_false]
      constructor
      · intro same
        exact ⟨selected.choose, selected.choose_spec, same.symm⟩
      · rintro ⟨s, same, rfl⟩
        rw [occInj (selected.choose_spec.symm.trans same)]
    · rename_i miss
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨prior, old, rfl⟩
        exact .inr ⟨prior, old, rfl⟩
      · rintro (⟨s, hs, _⟩ | ⟨prior, old, rfl⟩)
        · exact (miss ⟨s, hs⟩).elim
        · exact ⟨prior, old, rfl⟩
  have seedPosition :
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
        (Env.Prefix.trans pre step).sigs).position =
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position := rfl
  refine ⟨{ resolve := route family before.resolve
            coord := coord
            indDecor := fun η => match η with
              | .here => some decor
              | .there old => (before.indDecor old).map (IndBlockDecor.map step)
            coordInj := ?_
            seedPriv := ?_
            support := fun k => if k ∈ fixedSpellings then route spelling before.support k else none },
    rfl, fun _ => rfl, coordSpec, routeSpec _ _ familyUnique, ?_⟩
  · intro o p rc ho hp
    rcases (coordSpec o rc).mp ho with ⟨s, rfl, rfl⟩ | ⟨old, hOld, rfl⟩
    · rcases (coordSpec p _).mp hp with ⟨t, rfl, same⟩ | ⟨prior, _, same⟩
      · have : s = t := by simpa only [RoleCoord.ind.injEq, heq_eq_eq, true_and] using same
        rw [this]
      · have impossible := congrArg RoleCoord.entryIndex same
        rw [roleCoord_entryIndex_map] at impossible
        exact (Nat.ne_of_gt (roleCoord_entryIndex_lt prior) impossible).elim
    · rcases (coordSpec p _).mp hp with ⟨t, _, same⟩ | ⟨prior, hPrior, same⟩
      · have impossible := congrArg RoleCoord.entryIndex same
        rw [roleCoord_entryIndex_map] at impossible
        exact (Nat.ne_of_lt (roleCoord_entryIndex_lt old) impossible).elim
      · cases roleCoord_map_step_inj same
        exact before.coordInj _ _ _ hOld hPrior
  · intro o rc seen
    rw [seedPosition]
    rcases (coordSpec o rc).mp seen with ⟨s, _, rfl⟩ | ⟨prior, read, rfl⟩
    · exact Nat.ne_of_gt (head_position_lt _)
    · rw [roleCoord_entryIndex_map]
      exact before.seedPriv _ _ read
  · intro k o
    by_cases fixed : k ∈ fixedSpellings
    · simp only [fixed, ite_true, true_and]
      exact routeSpec _ _ spellingUnique _ _
    · simp [fixed]

/-- A placed pair of family-stage tables agrees on every occupied coordinate
and its block decoration. Fixed-spelling support also follows when the
family test and its predecessor fallback agree. -/
theorem familyStageTables_placed {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {source target : Capture Nat}
    {ι : IndSig} {I : Inductive Ws.ζ ι} {J : Inductive Wt.ζ ι}
    {occS occT : Nat → Placement} (occ : ∀ s : Fin ι.nsorts, occT s.val = φ (occS s.val))
    {dS : IndBlockDecor (Ws.E.snoc (.inductive I)) .here}
    {dT : IndBlockDecor (Wt.E.snoc (.inductive J)) .here}
    (decor : dT = indBlockDecorMapHead (m.ρ.liftSelf (.inductive ι)) dS)
    {B₁ : BindingTable Nat (Ws.E.snoc (.inductive I)) (Env.Prefix.trans Ws.pre (.step .refl))}
    {B₂ : BindingTable Nat (Wt.E.snoc (.inductive J)) (Env.Prefix.trans Wt.pre (.step .refl))}
    {famS famT : Nat → Fin ι.nsorts → Prop} {spellS spellT : Lean.Name → Fin ι.nsorts → Prop}
    (familyS : FamilyStageTableAt (TWorld.pubAt Ws source) I dS occS famS spellS B₁)
    (familyT : FamilyStageTableAt (TWorld.pubAt Wt target) J dT occT famT spellT B₂) :
    (∀ o rc, B₁.coord o = some rc → B₂.coord (φ o) = some (roleCoordMapHead (m.ρ.liftSelf (.inductive ι)) rc)) ∧
    DecorPlaced B₁ B₂ (m.ρ.liftSelf (.inductive ι)) ∧
    (∀ k o, (∀ s, spellT k s ↔ spellS k s) →
      (∀ p, (TWorld.pubAt Ws source).support k = some p → (TWorld.pubAt Wt target).support k = some (φ p)) →
      B₁.support k = some o → B₂.support k = some (φ o)) := by
  obtain ⟨newS, decS, coordS, _, supportS⟩ := familyS
  obtain ⟨newT, decT, coordT, _, supportT⟩ := familyT
  let extended := m.ρ.liftSelf (.inductive ι)
  have coord {o rc} (selected : B₁.coord o = some rc) :
      B₂.coord (φ o) = some (roleCoordMapHead extended rc) := by
    rcases (coordS _ _).mp selected with ⟨s, rfl, rfl⟩ | ⟨rc₀, before, rfl⟩
    · exact (coordT _ _).2 (.inl ⟨s, (occ s).symm, rfl⟩)
    · refine (coordT _ _).2 (.inr ⟨roleCoordMapHead m.ρ rc₀, m.coord _ _ before, ?_⟩)
      cases rc₀ <;> rfl
  refine ⟨fun _ _ => coord, ?_, ?_⟩
  · intro ι' η d hdec
    cases η with
    | here =>
      rw [newS] at hdec
      cases Option.some.inj hdec
      exact newT.trans (congrArg some decor)
    | there η =>
      rw [decS] at hdec
      obtain ⟨d₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp hdec
      change B₂.indDecor (.there (m.ρ.apply η)) = _
      rw [decT, show (TWorld.pubAt Wt target).indDecor (m.ρ.apply η) = _ from m.decor η,
        show Ws.indDecor η = some d₀ from h₀]
      cases d₀
      simp only [Option.map_some, indBlockDecorMapHead, IndBlockDecor.map,
        Ctx.map_eq_mapHead, Ctx.mapHead_comp]
      rw [show (m.ρ.liftSelf (.inductive ι)).comp
          (Env.Prefix.step (E₁ := Ws.E) (entry := .inductive I) .refl).sigs.toHeadRen =
          (Env.Prefix.step (E₁ := Wt.E) (entry := .inductive J) .refl).sigs.toHeadRen.comp m.ρ
        from liftSelf_step m.ρ (.inductive ι)]
      rfl
  · intro k o test inherited read
    obtain ⟨fixed, binding⟩ := (supportS _ _).mp read
    refine (supportT _ _).2 ⟨fixed, ?_⟩
    rcases binding with ⟨s, isFamily, rfl⟩ | ⟨miss, inheritedRead⟩
    · exact .inl ⟨s, (test s).mpr isFamily, (occ s).symm⟩
    · exact .inr ⟨fun ⟨s, selected⟩ => miss ⟨s, (test s).mp selected⟩, inherited o inheritedRead⟩

/-- At stage F, family slots take priority and inherited slots follow the
predecessor capture. The two tests agree on the tree's actual operands and
literal spellings, including the misses that select the inherited binding. -/
theorem RefsPlacedAt.family {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {ρ : Reloc} {source target : Capture Nat} {a : Cells Nat} {root : Nat}
    (h : RefsPlacedAt φ ρ source target (TreeDeclOperand a root) (TreeSpelling a root))
    {ι : IndSig} {I : Inductive Ws.ζ ι} {J : Inductive Wt.ζ ι}
    {occS occT : Nat → Placement} (occ : ∀ s : Fin ι.nsorts, occT s.val = φ (occS s.val))
    {dS : IndBlockDecor (Ws.E.snoc (.inductive I)) .here}
    {dT : IndBlockDecor (Wt.E.snoc (.inductive J)) .here}
    (decor : dT = indBlockDecorMapHead (m.ρ.liftSelf (.inductive ι)) dS)
    {B₁ : BindingTable Nat (Ws.E.snoc (.inductive I)) (Env.Prefix.trans Ws.pre (.step .refl))}
    {B₂ : BindingTable Nat (Wt.E.snoc (.inductive J)) (Env.Prefix.trans Wt.pre (.step .refl))}
    {famS famT : Nat → Fin ι.nsorts → Prop} {spellS spellT : Lean.Name → Fin ι.nsorts → Prop}
    (familyS : FamilyStageTableAt (TWorld.pubAt Ws source) I dS occS famS spellS B₁)
    (familyT : FamilyStageTableAt (TWorld.pubAt Wt target) J dT occT famT spellT B₂)
    (fam : ∀ n, TreeDeclOperand a root n → ∀ s, famT (ρ.decl n) s ↔ famS n s)
    (spell : ∀ k, TreeSpelling a root k → ∀ s, spellT k s ↔ spellS k s) :
    TreeBindingsPlaced a ρ root B₁ B₂ (m.ρ.liftSelf (.inductive ι)) := by
  obtain ⟨coord, mapDecor, support⟩ := familyStageTables_placed m occ decor familyS familyT
  have resolveS := familyS.2.2.2.1
  have resolveT := familyT.2.2.2.1
  refine ⟨congrArg Head.there m.seed, mapDecor, ?_, ?_⟩
  · intro i cell below atCell n within o rc read selected
    have readHere : TreeDeclOperand a root n := ⟨i, cell, below, atCell, within⟩
    refine ⟨φ o, (resolveT _ _).2 ?_, coord _ _ selected⟩
    rcases (resolveS _ _).mp read with ⟨s, isFamily, rfl⟩ | ⟨miss, inherited⟩
    · exact .inl ⟨s, (fam n readHere s).mpr isFamily, (occ s).symm⟩
    · exact .inr ⟨fun ⟨s, selected⟩ => miss ⟨s, (fam n readHere s).mp selected⟩,
        h.resolve readHere inherited⟩
  · intro i cell below atCell name within o rc read selected
    have readHere : TreeSpelling a root name := ⟨i, cell, below, atCell, within⟩
    exact ⟨φ o, support name o (spell name readHere) (fun _ => h.support readHere) read, coord _ _ selected⟩

end Leap.ModuleTheory
