import Layered.Session.TermBuilders
import Layered.Nbe.Physical.InvBatchC1
import Layered.Terms.AbstractRange
import Layered.Check.GenerateInner
import Layered.Check.TermsPrivExt

/-!
# The physical core across a diagnostic import

Importing a worker's diagnostic into the owner's terms rebuilds every expression and universe the diagnostic refers to, children before parents, through the owner's ordinary node, constant and level builders, memoizing each source handle's target. Each builder call has children among the target's cells, so the owner's physical core is kept and its old cells stay where they were.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check Layered.Nbe Layered.Nbe.Physical

namespace Layered.Session

/-- Every target of a memo table lies below `n`. -/
def MemoBelow (m : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (n : Nat) : Prop :=
  ∀ s d, (s, d) ∈ m.contents.entries → d.val < n

theorem MemoBelow.mono {m : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n n' : Nat} (h : MemoBelow m n) (hn : n ≤ n') : MemoBelow m n' :=
  fun s d hm => Nat.lt_of_lt_of_le (h s d hm) hn

theorem MemoBelow.insert {m m' : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n : Nat} {k v : U32} {old : Option U32} (h : MemoBelow m n) (hv : v.val < n)
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = Result.ok (old, m')) : MemoBelow m' n := by
  intro s d hm
  rcases hashmap_insert_mem_u32 hins s d hm with ⟨-, rfl⟩ | hold
  · exact hv
  · exact h s d hold

/-- A memo lookup that returns lies below the memo's bound. -/
theorem MemoBelow.index {m : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n : Nat} {k v : U32} (h : MemoBelow m n)
    (hx : std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index core.cmp.EqU32
      U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32) core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k = Result.ok v) : v.val < n := by
  unfold std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index at hx
  obtain ⟨found, hf, hx⟩ := bind_eq_ok hx
  cases found with
  | none => simp at hx
  | some w =>
    cases Result.ok_injective hx
    exact h k _ (hashmap_get_mem_u32 hf)

/-- The state maintained by the diagnostic importer in its target terms. -/
structure ImportTermsOK (terms : term.Terms) : Prop where
  store : StoreOK terms.u.levels terms.scope
  levels : LevelArenaWF terms.u.levels
  inst : InstOK terms

/-- The target keeps every old cell, and memoized handles are live target handles. -/
structure ImporterOK (entry : term.Terms) (i : error.Importer) : Prop where
  terms : ImportTermsOK i.target
  nodesKept : ArenaExtends entry.scope.nodes i.target.scope.nodes
  metasKept : ArenaExtends entry.scope.meta i.target.scope.meta
  levelsKept : ArenaExtends entry.u.levels i.target.u.levels
  mapKept : i.target.u.map.base.flat = entry.u.map.base.flat
  exprs : MemoBelow i.exprs (arenaLen i.target.scope.nodes)
  levels : MemoBelow i.levels (arenaLen i.target.u.levels)

/-- A later importer state: same source, no fewer target cells. -/
structure ImporterGrows (i i' : error.Importer) : Prop where
  source : i'.source = i.source
  nodes : arenaLen i.target.scope.nodes ≤ arenaLen i'.target.scope.nodes
  levels : arenaLen i.target.u.levels ≤ arenaLen i'.target.u.levels

theorem ImporterGrows.refl (i : error.Importer) : ImporterGrows i i := ⟨rfl, le_refl _, le_refl _⟩

theorem ImporterGrows.trans {i₁ i₂ i₃ : error.Importer} (h₁ : ImporterGrows i₁ i₂) (h₂ : ImporterGrows i₂ i₃) :
    ImporterGrows i₁ i₃ :=
  ⟨h₂.source.trans h₁.source, le_trans h₁.nodes h₂.nodes, le_trans h₁.levels h₂.levels⟩

variable {entry : term.Terms}

/-! ### One builder call -/

/-- Building a level into the target and memoizing it keeps the importer invariant. -/
theorem ImporterOK.levelStep (hArc : ArcGetMutLaw) {i : error.Importer} (hi : ImporterOK entry i)
    {node : level_ast.Univ} {out : U32} {u : term.Universes} {l : U32} {old : Option U32}
    {hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hu : term.Universes.level i.target.u node = Result.ok (out, u))
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher i.levels l out = Result.ok (old, hm)) :
    ImporterOK entry { i with target := { i.target with u }, levels := hm } ∧
      ImporterGrows i { i with target := { i.target with u }, levels := hm } := by
  have hl : term.Terms.level i.target node = Result.ok (out, { i.target with u }) := by
    unfold term.Terms.level
    rw [hu, bind_ok]
    rfl
  obtain ⟨_, store, hlw', inst, hx, hcell⟩ := terms_level_ok hi.terms.store hi.terms.levels hi.terms.inst hl
  have terms : ImportTermsOK { i.target with u } := ⟨store, hlw', inst⟩
  have hlen : arenaLen i.target.u.levels ≤ arenaLen u.levels :=
    arenaLen_le_of_extends hi.terms.levels.mem hlw'.mem hx
  refine ⟨⟨terms, hi.nodesKept, hi.metasKept, ArenaExtends.trans hi.levelsKept hx, (universes_level_flat hArc hu).trans hi.mapKept, hi.exprs,
    (hi.levels.mono hlen).insert (arenaCell_some_lt hlw'.mem hcell) hins⟩, rfl, le_refl _, hlen⟩

/-- Building a node with live children into the target and memoizing it keeps the importer invariant. -/
theorem ImporterOK.nodeStep {i : error.Importer} (hi : ImporterOK entry i)
    {node : expr_ast.Node} {out : U32} {t' : term.Terms} {e : U32} {old : Option U32}
    {hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global} {nc : Nat}
    (hlive : NodeHandlesLive nc (arenaLen i.target.u.levels) (arenaLen i.target.scope.nodes) node)
    (hn : term.Terms.node i.target node = Result.ok (out, t'))
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher i.exprs e out = Result.ok (old, hm)) :
    ImporterOK entry { i with target := t', exprs := hm } ∧ ImporterGrows i { i with target := t', exprs := hm } := by
  obtain ⟨raw, decoded⟩ := rawOfNode_live hi.terms.store hlive
  obtain ⟨store, hx, hu, _⟩ := terms_node_store_ok hi.terms.store decoded hn
  obtain ⟨_, _, _, ⟨_, hold, _⟩, _, _⟩ := terms_node_spec hi.terms.store.terms.wf hn
  have scope := terms_node_scope hn
  have inst : InstOK t' := by
    obtain ⟨values, same, memo⟩ := hi.terms.inst
    refine ⟨values, ?_, ?_⟩
    · rw [scope]; exact same
    · rw [scope]; exact memo.mono hx (ArenaExtends.refl _)
  have terms : ImportTermsOK t' := ⟨store, hu.symm ▸ hi.terms.levels, inst⟩
  have hlen : arenaLen i.target.scope.nodes ≤ arenaLen t'.scope.nodes :=
    arenaLen_le_of_extends hi.terms.store.terms.nodesWF store.terms.nodesWF hx
  have metaGrowth := terms_node_meta_ext hi.terms.store.terms.metasWF store.terms.metasWF hn
  refine ⟨⟨terms, hi.nodesKept.trans hx, hi.metasKept.trans metaGrowth, by rw [hu]; exact hi.levelsKept,
    by rw [hu]; exact hi.mapKept,
    (hi.exprs.mono hlen).insert (arenaCell_some_lt store.terms.nodesWF hold) hins,
    by rw [hu]; exact hi.levels⟩, rfl, hlen, by rw [hu]⟩

/-! ### The universe importer -/

/-- Every returned run of the universe importer keeps the importer invariant. -/
theorem level_loop_ok (hArc : ArcGetMutLaw) :
    ∀ (ret : alloc.vec.Vec (U32 × Bool)) (i i' : error.Importer),
      ImporterOK entry i → error.Importer.level_loop ret i = Result.ok i' →
      ImporterOK entry i' ∧ ImporterGrows i i' := by
  partial_induct error.Importer.level_loop
  intro loop ih ret i i' hi h
  obtain ⟨⟨o, ret1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨hi, .refl _⟩
  | some p =>
    obtain ⟨l, ready⟩ := p
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · exact ih ret1 i i' hi h
    · obtain ⟨i1, _, h⟩ := bind_eq_ok h
      obtain ⟨node, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨node1, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨out, u⟩, hu, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        obtain ⟨h1, g1⟩ := hi.levelStep hArc hu hins
        obtain ⟨h2, g2⟩ := ih ret1 _ i' h1 h
        exact ⟨h2, g1.trans g2⟩
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨todo, _, h⟩ := bind_eq_ok h
        exact ih todo i i' hi h

/-- Importing a universe keeps the importer invariant and returns an occupied target level. -/
theorem importer_level_ok (hArc : ArcGetMutLaw) {i i' : error.Importer} {root out : U32}
    (hi : ImporterOK entry i) (h : error.Importer.level i root = Result.ok (out, i')) :
    ImporterOK entry i' ∧ ImporterGrows i i' ∧ out.val < arenaLen i'.target.u.levels := by
  unfold error.Importer.level at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨i2, hloop, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨h1, g1⟩ := level_loop_ok hArc _ i _ hi hloop
  exact ⟨h1, g1, h1.levels.index ho⟩

/-! ### The expression importer -/

theorem vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = Result.ok v') :
    v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- The universe arguments built from a slice are canonical: a present vector is nonempty. -/
theorem universe_args_canonical {us : Slice U32} {ua : expr_ast.universe_args.UniverseArgs}
    (h : term.universe_args us = Result.ok ua) : UniverseArgsCanonical ua := by
  intro v hv
  subst hv
  unfold term.universe_args expr_ast.universe_args.UniverseArgs.from_slice at h
  obtain ⟨copied, _, h⟩ := bind_eq_ok h
  unfold expr_ast.universe_args.UniverseArgs.new at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.is_empty at hb
  cases Result.ok_injective hb
  split at h
  · cases Result.ok_injective h
  · rename_i hne
    simp only [lift, bind_ok] at h
    cases Result.ok_injective h
    intro hv
    apply hne
    simp_all [alloc.sync.Arc.new]

/-- Importing the universe arguments of a constant keeps the importer invariant and returns occupied target levels. -/
theorem const_levels_loop_ok (hArc : ArcGetMutLaw) (root : U32) (todo : alloc.vec.Vec (U32 × Bool))
    (e : U32) (ready : Bool) (e1 : U32) (ready1 : Bool) (n n1 : U32) (us : expr_ast.universe_args.UniverseArgs)
    (s : Slice U32) (t t1 : term.Terms) :
    ∀ (iter : core.slice.iter.Iter U32) (self : error.Importer) (imported : alloc.vec.Vec U32)
      (self' : error.Importer) (imported' : alloc.vec.Vec U32),
      ImporterOK entry self → (∀ x ∈ imported.val, x.val < arenaLen self.target.u.levels) →
      error.Importer.expr_loop0_loop0 iter self root todo e ready e1 ready1 n n1 us imported s t t1 =
        Result.ok (self', imported') →
      ImporterOK entry self' ∧ ImporterGrows self self' ∧
        ∀ x ∈ imported'.val, x.val < arenaLen self'.target.u.levels := by
  partial_induct error.Importer.expr_loop0_loop0
  intro loop ih iter self imported self' imported' hi him h
  beta_reduce at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hi, .refl _, him⟩
  | some level =>
    obtain ⟨⟨x, self1⟩, hl, h⟩ := bind_eq_ok h
    obtain ⟨imp1, hp, h⟩ := bind_eq_ok h
    obtain ⟨h1, g1, hx⟩ := importer_level_ok hArc hi hl
    have him1 : ∀ y ∈ imp1.val, y.val < arenaLen self1.target.u.levels := by
      rw [vec_push_val hp]
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact Nat.lt_of_lt_of_le (him y hy) g1.levels
      · simp only [List.mem_singleton] at hy
        subst hy
        exact hx
    obtain ⟨h2, g2, him2⟩ := ih iter1 self1 imp1 self' imported' h1 him1 h
    exact ⟨h2, g1.trans g2, him2⟩

/-- Every returned run of the expression importer keeps the importer invariant. -/
theorem expr_loop_ok (hArc : ArcGetMutLaw) :
    ∀ (ret : alloc.vec.Vec (U32 × Bool)) (i : error.Importer) (root : U32) (t : term.Terms) (i' : error.Importer),
      ImporterOK entry i → error.Importer.expr_loop0 ret i root t = Result.ok i' →
      ImporterOK entry i' ∧ ImporterGrows i i' := by
  partial_induct error.Importer.expr_loop0
  intro loop ih ret i root t i' hi h
  obtain ⟨⟨o, ret1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨hi, .refl _⟩
  | some p =>
    obtain ⟨e, ready⟩ := p
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hS : (∃ i1 todo, s = .inl (i1, todo) ∧ ImporterOK entry i1 ∧ ImporterGrows i i1) ∨
        (∃ i1 r2 v t2, s = .inr (i1, r2, v, t2) ∧ ImporterOK entry i1 ∧ ImporterGrows i i1) := by
      split at hs
      · cases Result.ok_injective hs
        exact .inl ⟨i, ret1, rfl, hi, .refl _⟩
      · obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        obtain ⟨i1, _, hs⟩ := bind_eq_ok hs
        obtain ⟨n, hn, hs⟩ := bind_eq_ok hs
        obtain ⟨node, hcl, hs⟩ := bind_eq_ok hs
        rw [node_clone] at hcl
        cases Result.ok_injective hcl
        obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
        have hsEq : s2 = s := by split at hs <;> exact Result.ok_injective hs
        subst hsEq
        split at hs2
        · obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
          have hS3 : (∃ self todo node1, s3 = .inl (self, todo, node1) ∧ ImporterOK entry self ∧
                ImporterGrows i self ∧ ∃ nc, NodeHandlesLive nc (arenaLen self.target.u.levels)
                  (arenaLen self.target.scope.nodes) node1) ∨
              (∃ i3 todo, s3 = .inr (i3, todo) ∧ ImporterOK entry i3 ∧ ImporterGrows i i3) := by
            cases n with
            | «Sort» l =>
              obtain ⟨⟨i2, self⟩, hl, hs3⟩ := bind_eq_ok hs3
              cases Result.ok_injective hs3
              obtain ⟨h1, g1, hx⟩ := importer_level_ok hArc hi hl
              exact .inl ⟨_, _, _, rfl, h1, g1, 0, hx⟩
            | Const n1 us =>
              obtain ⟨s4, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨iter, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨i3, us1⟩, hloop, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨out, t1⟩, hcst, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨_, hm⟩, hins, hs3⟩ := bind_eq_ok hs3
              cases Result.ok_injective hs3
              obtain ⟨h1, g1, him⟩ := const_levels_loop_ok hArc _ _ _ _ _ _ _ _ _ _ _ _ _ i _ _ _ hi
                (fun x hx => by simp [alloc.vec.Vec.with_capacity] at hx) hloop
              unfold term.Terms.constant at hcst
              obtain ⟨ua, hua, hcst⟩ := bind_eq_ok hcst
              have hlive : NodeHandlesLive (n1.val + 1) (arenaLen i3.target.u.levels)
                  (arenaLen i3.target.scope.nodes) (.Const n1 ua) := by
                refine ⟨Nat.lt_succ_self _, universe_args_canonical hua, ?_⟩
                cases ua with
                | none => trivial
                | some v =>
                  intro u hu
                  have hl := universe_args_toList hua
                  simp only [UniverseArgs.toList] at hl
                  rw [hl] at hu
                  exact him u (by simpa [alloc.vec.Vec.deref] using hu)
              obtain ⟨h2, g2⟩ := h1.nodeStep hlive hcst hins
              exact .inr ⟨_, _, rfl, h2, g1.trans g2⟩
            | App a b1 =>
              obtain ⟨i2, ha, hs3⟩ := bind_eq_ok hs3
              obtain ⟨i3, hb, hs3⟩ := bind_eq_ok hs3
              cases Result.ok_injective hs3
              exact .inl ⟨_, _, _, rfl, hi, .refl _, 0, hi.exprs.index ha, hi.exprs.index hb⟩
            | Lam a b1 =>
              obtain ⟨i2, ha, hs3⟩ := bind_eq_ok hs3
              obtain ⟨i3, hb, hs3⟩ := bind_eq_ok hs3
              cases Result.ok_injective hs3
              exact .inl ⟨_, _, _, rfl, hi, .refl _, 0, hi.exprs.index ha, hi.exprs.index hb⟩
            | Pi a b1 =>
              obtain ⟨i2, ha, hs3⟩ := bind_eq_ok hs3
              obtain ⟨i3, hb, hs3⟩ := bind_eq_ok hs3
              cases Result.ok_injective hs3
              exact .inl ⟨_, _, _, rfl, hi, .refl _, 0, hi.exprs.index ha, hi.exprs.index hb⟩
            | Let a b1 c =>
              obtain ⟨i2, ha, hs3⟩ := bind_eq_ok hs3
              obtain ⟨i3, hb, hs3⟩ := bind_eq_ok hs3
              obtain ⟨i4, hc, hs3⟩ := bind_eq_ok hs3
              cases Result.ok_injective hs3
              exact .inl ⟨_, _, _, rfl, hi, .refl _, 0, hi.exprs.index ha, hi.exprs.index hb, hi.exprs.index hc⟩
            | Proj n1 i2 a =>
              obtain ⟨i3, ha, hs3⟩ := bind_eq_ok hs3
              cases Result.ok_injective hs3
              exact .inl ⟨_, _, _, rfl, hi, .refl _, n1.val + 1, Nat.lt_succ_self _, hi.exprs.index ha⟩
            | Bound _ | Free _ | Nat _ | Str _ =>
              cases Result.ok_injective hs3
              exact .inl ⟨_, _, _, rfl, hi, .refl _, 0, trivial⟩
          rcases hS3 with ⟨self, todo, node1, rfl, h1, g1, nc, hlive⟩ | ⟨i3, todo, rfl, h1, g1⟩
          · obtain ⟨⟨out, t2⟩, hnode, hs2⟩ := bind_eq_ok hs2
            obtain ⟨⟨_, hm⟩, hins, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            obtain ⟨h2, g2⟩ := h1.nodeStep hlive hnode hins
            exact .inr ⟨_, _, _, _, rfl, h2, g1.trans g2⟩
          · cases Result.ok_injective hs2
            exact .inl ⟨i3, todo, rfl, h1, g1⟩
        · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨todo, _, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact .inl ⟨i, todo, rfl, hi, .refl _⟩
    rcases hS with ⟨i1, todo, rfl, h1, g1⟩ | ⟨i1, r2, v, t2, rfl, h1, g1⟩
    · obtain ⟨h2, g2⟩ := ih todo i1 root t i' h1 h
      exact ⟨h2, g1.trans g2⟩
    · obtain ⟨h2, g2⟩ := ih v i1 r2 t2 i' h1 h
      exact ⟨h2, g1.trans g2⟩

/-- Importing an expression keeps the importer invariant. -/
theorem importer_expr_ok (hArc : ArcGetMutLaw) {i i' : error.Importer} {root out : U32}
    (hi : ImporterOK entry i) (h : error.Importer.expr i root = Result.ok (out, i')) :
    ImporterOK entry i' ∧ ImporterGrows i i' := by
  unfold error.Importer.expr at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨i2, hloop, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact expr_loop_ok hArc _ i _ _ _ hi hloop

/-! ### Diagnostics -/

theorem localDeclaration_import_ok (hArc : ArcGetMutLaw) {ld ld' : error.LocalDeclaration} {i i' : error.Importer}
    (hi : ImporterOK entry i) (h : error.LocalDeclaration.import_exprs ld i = Result.ok (ld', i')) :
    ImporterOK entry i' ∧ ImporterGrows i i' := by
  unfold error.LocalDeclaration.import_exprs at h
  obtain ⟨⟨_, i1⟩, hx, h⟩ := bind_eq_ok h
  obtain ⟨hi1, g1⟩ := importer_expr_ok hArc hi hx
  obtain ⟨⟨i2, _⟩, hv, h⟩ := bind_eq_ok h
  have h2 : ImporterOK entry i2 ∧ ImporterGrows i i2 := by
    split at hv
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hv)
      exact ⟨hi1, g1⟩
    · obtain ⟨⟨_, i3⟩, hx3, hv⟩ := bind_eq_ok hv
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hv)
      obtain ⟨hi3, g3⟩ := importer_expr_ok hArc hi1 hx3
      exact ⟨hi3, g1.trans g3⟩
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact h2
  · obtain ⟨⟨_, i3⟩, hx3, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hi3, g3⟩ := importer_expr_ok hArc h2.1 hx3
    exact ⟨hi3, h2.2.trans g3⟩

theorem localContext_loop0_ok (hArc : ArcGetMutLaw) :
    ∀ (iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration) (i : error.Importer)
      (locals : alloc.vec.Vec error.LocalDeclaration) (i' : error.Importer) (locals' : alloc.vec.Vec error.LocalDeclaration),
      ImporterOK entry i → error.LocalContext.import_exprs_loop0 iter i locals = Result.ok (i', locals') →
      ImporterOK entry i' ∧ ImporterGrows i i' := by
  partial_induct error.LocalContext.import_exprs_loop0
  intro loop ih iter i locals i' locals' hi h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨d, rfl, -⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hi, .refl _⟩
  · obtain ⟨⟨_, i1⟩, hd, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨hi1, g1⟩ := localDeclaration_import_ok hArc hi hd
    obtain ⟨hi2, g2⟩ := ih iter1 i1 _ i' locals' hi1 h
    exact ⟨hi2, g1.trans g2⟩

theorem localContext_loop1_ok (hArc : ArcGetMutLaw) :
    ∀ (iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration) (i : error.Importer)
      (bound : alloc.vec.Vec error.LocalDeclaration) (i' : error.Importer) (bound' : alloc.vec.Vec error.LocalDeclaration),
      ImporterOK entry i → error.LocalContext.import_exprs_loop1 iter i bound = Result.ok (i', bound') →
      ImporterOK entry i' ∧ ImporterGrows i i' := by
  partial_induct error.LocalContext.import_exprs_loop1
  intro loop ih iter i bound i' bound' hi h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨d, rfl, -⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hi, .refl _⟩
  · obtain ⟨⟨_, i1⟩, hd, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨hi1, g1⟩ := localDeclaration_import_ok hArc hi hd
    obtain ⟨hi2, g2⟩ := ih iter1 i1 _ i' bound' hi1 h
    exact ⟨hi2, g1.trans g2⟩

theorem localContext_import_ok (hArc : ArcGetMutLaw) {lc lc' : error.LocalContext} {i i' : error.Importer}
    (hi : ImporterOK entry i) (h : error.LocalContext.import_exprs lc i = Result.ok (lc', i')) :
    ImporterOK entry i' ∧ ImporterGrows i i' := by
  unfold error.LocalContext.import_exprs at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨i1, _⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨i3, _⟩, h1, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hi1, g1⟩ := localContext_loop0_ok hArc _ i _ _ _ hi h0
  obtain ⟨hi3, g3⟩ := localContext_loop1_ok hArc _ i1 _ _ _ hi1 h1
  exact ⟨hi3, g1.trans g3⟩

set_option hygiene false in
/-- Peel the importer calls of a sequence, keeping the invariant `hi` and the growth `gacc`. -/
local macro "import_chain" : tactic => `(tactic|
  repeat (
    obtain ⟨⟨_, _⟩, hx, h⟩ := bind_eq_ok h
    first
      | (obtain ⟨hi, g⟩ := importer_expr_ok hArc hi hx; have gacc := gacc.trans g; clear hx g)
      | (obtain ⟨hi, g⟩ := localContext_import_ok hArc hi hx; have gacc := gacc.trans g; clear hx g)))

set_option hygiene false in
local macro "import_close" : tactic => `(tactic| (
  import_chain
  first
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨hi, gacc⟩)
    | (simp at h; done)))

theorem kernelException_import_ok (hArc : ArcGetMutLaw) {ke ke' : error.KernelException} {i i' : error.Importer}
    (hi : ImporterOK entry i) (h : error.KernelException.import_exprs ke i = Result.ok (ke', i')) :
    ImporterOK entry i' ∧ ImporterGrows i i' := by
  unfold error.KernelException.import_exprs at h
  have gacc : ImporterGrows i i := .refl _
  revert h
  split <;> intro h <;> first | import_close | (revert h; split <;> intro h <;> import_close)

theorem signatures_import_ok (hArc : ArcGetMutLaw) :
    ∀ (v : alloc.vec.Vec declaration.Signature) (i : error.Importer) (index : Usize)
      (v' : alloc.vec.Vec declaration.Signature) (i' : error.Importer),
      ImporterOK entry i → error.ErrorDiagnostic.import_loop v i index = Result.ok (v', i') →
      ImporterOK entry i' ∧ ImporterGrows i i' := by
  partial_induct error.ErrorDiagnostic.import_loop
  intro loop ih v i index v' i' hi h
  beta_reduce at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, i1⟩, hx, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨hi1, g1⟩ := importer_expr_ok hArc hi hx
    obtain ⟨hi2, g2⟩ := ih _ i1 _ v' i' hi1 h
    exact ⟨hi2, g1.trans g2⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hi, .refl _⟩

/-- Importing a diagnostic grows only terms, retaining each node and level already present. -/
theorem import_diag_terms_ok (hArc : ArcGetMutLaw) {e e' : error_ast.Error error.Diagnostic} {t' : term.Terms}
    (hc : ImportTermsOK entry) (h : error.ErrorDiagnostic.import e entry = Result.ok (e', t')) :
    ImportTermsOK t' ∧ ArenaExtends entry.scope.nodes t'.scope.nodes ∧ ArenaExtends entry.u.levels t'.u.levels ∧
      t'.u.map.base.flat = entry.u.map.base.flat ∧ ArenaExtends entry.scope.meta t'.scope.meta := by
  unfold error.ErrorDiagnostic.import at h
  obtain ⟨⟨d, back⟩, _, h⟩ := bind_eq_ok h
  replace h : (match d.storage with
    | none => Result.ok (back d, entry)
    | some storage1 => do
      let (t, _) ← core.mem.take term.Terms.Insts.CoreDefaultDefault entry
      let hm ←
        std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 U32
          rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let levelMemo ←
        std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 U32
          rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let ke ← error.KernelException.Insts.CoreCloneClone.clone storage1.exception
      let ke1 ← error.KernelException.Insts.CoreCloneClone.clone ke
      let (ke2, importer) ←
        error.KernelException.import_exprs ke1 { source := storage1.terms, target := t, exprs := hm, levels := levelMemo }
      let v ← alloc.vec.CloneVec.clone declaration.Signature.Insts.CoreCloneClone storage1.provisional_constants
      let (v1, i) ← error.ErrorDiagnostic.import_loop v importer 0#usize
      Result.ok (back { d with exception := ke2, provisional_constants := v1 }, i.target)) =
      Result.ok (e', t') := h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hc, ArenaExtends.refl _, ArenaExtends.refl _, rfl, ArenaExtends.refl _⟩
  · rename_i st _
    obtain ⟨⟨t, _⟩, htk, h⟩ := bind_eq_ok h
    have htEq : t = entry := by
      unfold core.mem.take at htk
      obtain ⟨_, _, htk⟩ := bind_eq_ok htk
      exact (Prod.mk.inj (Result.ok_injective htk)).1.symm
    subst t
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
    rw [hhm, bind_ok] at h
    have hmE : hm.contents.entries = [] := by
      unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
      obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
      cases Result.ok_injective hhm
      rfl
    have hm0 : ∀ n, MemoBelow hm n := fun _ s d hmem => by rw [hmE] at hmem; cases hmem
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, imp⟩, hke, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, i⟩, hsig, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have h0 : ImporterOK entry { source := st.terms, target := entry, exprs := hm, levels := hm } :=
      ⟨hc, ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _, rfl, hm0 _, hm0 _⟩
    obtain ⟨h1, -⟩ := kernelException_import_ok hArc h0 hke
    obtain ⟨h2, -⟩ := signatures_import_ok hArc _ imp _ _ i h1 hsig
    exact ⟨h2.terms, h2.nodesKept, h2.levelsKept, h2.mapKept, h2.metasKept⟩

theorem InputCore.importDiag (hArc : ArcGetMutLaw) {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {e e' : error_ast.Error error.Diagnostic} {t' : term.Terms}
    (hc : InputCore inp rows k) (h : error.ErrorDiagnostic.import e inp.t = Result.ok (e', t')) :
    InputCore { inp with t := t' } rows k ∧ ArenaExtends inp.t.scope.nodes t'.scope.nodes ∧
      ArenaExtends inp.t.u.levels t'.u.levels := by
  obtain ⟨terms, nodes, levels, levelMap, _⟩ := import_diag_terms_ok hArc ⟨hc.store, hc.levels, hc.inst⟩ h
  exact ⟨hc.ofTerms terms.store terms.levels terms.inst nodes levels (levelMap.trans hc.unpacked.2.2.2.1), nodes, levels⟩

end Layered.Session
