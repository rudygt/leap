import Layered.Check.ValidateAllLits

/-!
# The Roots `validate_all` Marks (`inductive.rs:981-1000`)

The dependency walk marks the root it starts from, unless the root is a leaf with nothing to check, and never
unmarks a node. So once `validate_all` has walked the type of every name of the block and the right-hand side of
every rule, each of them is marked in the table in use.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A root the table in use marks, or a leaf with no constant, child or literal. -/
def RootMarked (a : parse.Input) (r : U32) : Prop :=
  DepMarked a r ∨ QuietLeaf (arenaCell a.t.scope.nodes) r

private theorem owner_index' {v : alloc.vec.Vec U32} {i : Usize} {x : U32}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = Result.ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  cases hg : v.val[i.val]? with
  | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
  | some y => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; cases Result.ok_injective h; rfl

/-- The recording walk's loop keeps every mark and ends with the root marked or a quiet leaf. -/
theorem dep_for_loop_marks (owner_id : U32) (is_job : Bool) (hid : owner_id ≠ core.num.U32.MAX)
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (s0 : parse.Input) (root : U32) (todo : alloc.vec.Vec U32) (self : parse.Input)
    (h : parse.Input.check_dependencies_for_loop_loop todo self owner_id is_job = Result.ok out)
    (hok : out.1 = .Ok ()) (hwf : InMemoryArenaWF self.t.scope.nodes) (ht : self.t = s0.t) :
    (∀ u, Marked self.dep_graph.owner u → Marked out.2.1.dep_graph.owner u) ∧
      ((Marked self.dep_graph.owner root ∨ root ∈ todo.val ∨ QuietLeaf (arenaCell s0.t.scope.nodes) root) →
        Marked out.2.1.dep_graph.owner root ∨ QuietLeaf (arenaCell s0.t.scope.nodes) root) := by
  let nodes := arenaCell s0.t.scope.nodes
  let P := fun (a : parse.Input) (xs : List U32) => a.t = s0.t →
    (∀ u, Marked a.dep_graph.owner u → Marked out.2.1.dep_graph.owner u) ∧
      ((Marked a.dep_graph.owner root ∨ root ∈ xs ∨ QuietLeaf nodes root) →
        Marked out.2.1.dep_graph.owner root ∨ QuietLeaf nodes root)
  refine dep_for_loop_induct owner_id is_job hid P ?_ ?_ todo self h hok hwf ht
  · intro a eq _
    subst eq
    exact ⟨fun _ hu => hu, fun rt => rt.elim .inl (fun h => h.elim (fun h => absurd h List.not_mem_nil) .inr)⟩
  · intro a b tail next e ht' _ _ _ _ hst ih hta
    have hcellA : arenaCell a.t.scope.nodes = nodes := by rw [hta]
    obtain ⟨mono, rootIh⟩ := ih (ht'.trans hta)
    rcases hst with ⟨hown, hnext, hee⟩ | ⟨v, hv, hlen, hset, x, hx, -, hnext⟩
    · refine ⟨fun u hu => mono u (by rw [hown]; exact hu), fun rt => rootIh ?_⟩
      rw [hown, hnext]
      rcases rt with h1 | h1 | h1
      · exact .inl h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact .inr (.inl h2)
        · rw [List.mem_singleton.mp h2]
          rcases hee with h3 | h3
          · exact .inl h3
          · exact .inr (.inr (hcellA ▸ h3))
      · exact .inr (.inr h1)
    · have hmk := fun w => marked_set (owner := a.dep_graph.owner) (owner' := b.dep_graph.owner) hv hlen hset (u := w)
      refine ⟨fun u hu => mono u ((hmk u).mpr (.inr hu)), fun rt => rootIh ?_⟩
      rcases rt with h1 | h1 | h1
      · exact .inl ((hmk root).mpr (.inr h1))
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact .inr (.inl (by rw [hnext]; exact List.mem_append_left _ h2))
        · rw [List.mem_singleton.mp h2]; exact .inl ((hmk e).mpr (.inl rfl))
      · exact .inr (.inr h1)

/-- `check_dependencies_for` (`parse.rs:1552-1576`) keeps every mark and marks its root, unless the root is a quiet
leaf. -/
theorem dep_for_marks {self self' : parse.Input} {root owner_id : U32} (hid : owner_id ≠ core.num.U32.MAX)
    (hwf : InMemoryArenaWF self.t.scope.nodes)
    (h : parse.Input.check_dependencies_for self root owner_id = Result.ok (.Ok (), self')) :
    (∀ u, Marked self.dep_graph.owner u → Marked self'.dep_graph.owner u) ∧
      (Marked self'.dep_graph.owner root ∨ QuietLeaf (arenaCell self.t.scope.nodes) root) := by
  unfold parse.Input.check_dependencies_for at h
  obtain ⟨sc, hsc, h⟩ := bind_eq_ok h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hsc
  cases Result.ok_injective hsc
  obtain ⟨nn, -, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hmv : ∀ u, Marked v u ↔ Marked self.dep_graph.owner u := by
    split at hv
    · rename_i hlt
      have hle : self.dep_graph.owner.val.length ≤ nn.val := by
        have h1 : (alloc.vec.Vec.len self.dep_graph.owner).val < nn.val := hlt
        exact Nat.le_of_lt (by simpa [alloc.vec.Vec.len] using h1)
      exact marked_resize hle hv
    · cases Result.ok_injective hv; exact fun _ => Iff.rfl
  generalize hnj0 : parse.NON_JOB_OWNER = nj0 at h
  obtain ⟨nj, hnj, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  simp only [lift] at hi2
  cases Result.ok_injective hi2
  obtain ⟨rp, hrp, h⟩ := bind_eq_ok h
  have hrp' := owner_index' hrp
  rw [U32.cast_Usize_val_eq] at hrp'
  obtain ⟨s1, hs1, hk⟩ := bind_eq_ok h
  have fast : ∀ (x : parse.Input), s1 = .inr (.Ok (), x) → (∀ u, Marked x.dep_graph.owner u ↔ Marked v u) →
      rp ≠ core.num.U32.MAX →
      (∀ u, Marked self.dep_graph.owner u → Marked self'.dep_graph.owner u) ∧
        (Marked self'.dep_graph.owner root ∨ QuietLeaf (arenaCell self.t.scope.nodes) root) := by
    intro x he hm hne
    subst he
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
    exact ⟨fun u hu => (hm u).mpr ((hmv u).mpr hu), .inl ((hm root).mpr ⟨rp, hrp', hne⟩)⟩
  have slow : s1 = .inl () →
      (∀ u, Marked self.dep_graph.owner u → Marked self'.dep_graph.owner u) ∧
        (Marked self'.dep_graph.owner root ∨ QuietLeaf (arenaCell self.t.scope.nodes) root) := by
    intro he
    subst he
    obtain ⟨⟨tk, v1⟩, -, hk⟩ := bind_eq_ok hk
    obtain ⟨todo1, htc, hk⟩ := bind_eq_ok hk
    have htc' : todo1.val = [] := by unfold alloc.vec.Vec.clear at htc; cases Result.ok_injective htc; rfl
    obtain ⟨todo2, htp, hk⟩ := bind_eq_ok hk
    have htp' : todo2.val = [root] := by rw [vec_push htp, htc']; rfl
    obtain ⟨⟨result, self1, todo3⟩, hl, hk⟩ := bind_eq_ok hk
    obtain ⟨hres, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
    unfold parse.Input.check_dependencies_for_loop at hl
    obtain ⟨mono, rootF⟩ := dep_for_loop_marks owner_id _ hid self root todo2 _ hl hres hwf rfl
    exact ⟨fun u hu => mono u ((hmv u).mpr hu), rootF (.inr (.inl (by rw [htp']; exact List.mem_singleton_self _)))⟩
  split at hs1
  · split at hs1
    · rename_i heq
      cases Result.ok_injective hs1
      exact fast _ rfl (fun _ => Iff.rfl) (heq ▸ hid)
    · generalize hcu0 : parse.CHECKED_UNOWNED = cu at hs1
      change (do let i3 ← cu; if rp < i3 then _ else _) = Result.ok s1 at hs1
      obtain ⟨i3, hi3, hs1⟩ := bind_eq_ok hs1
      split at hs1
      · rename_i hlt
        have hne : rp ≠ core.num.U32.MAX := fun he => by
          subst he
          have hb1 : i3.val < 2 ^ 32 := by have := i3.hmax; simpa using this
          have hb2 : (core.num.U32.MAX).val = 2 ^ 32 - 1 := rfl
          have hb3 : (core.num.U32.MAX).val < i3.val := hlt
          omega
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨nd, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨bc, -, hs1⟩ := bind_eq_ok hs1
        split at hs1
        · exact slow (Result.ok_injective hs1).symm
        · obtain ⟨dg, hre, hs1⟩ := bind_eq_ok hs1
          exact fast _ (Result.ok_injective hs1).symm (fun u => by rw [record_edge_owner hre]) hne
      · exact slow (Result.ok_injective hs1).symm
  · split at hs1
    · rename_i hne
      cases Result.ok_injective hs1
      exact fast _ rfl (fun _ => Iff.rfl) (by simpa using hne)
    · exact slow (Result.ok_injective hs1).symm

/-- The plain walk (`parse.rs:1529-1545`, loop `:1577-1621`) keeps every mark and marks its root. -/
theorem plain_dep_marks {a b : parse.Input} {root : U32} (plain : a.recording_deps = false)
    (wf : InMemoryArenaWF a.t.scope.nodes)
    (call : parse.Input.check_dependencies a root = Result.ok (.Ok (), b)) :
    (∀ u, MarkedB a.dependencies u → MarkedB b.dependencies u) ∧ MarkedB b.dependencies root := by
  unfold parse.Input.check_dependencies at call
  simp only [plain, Bool.false_eq_true, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨deps, cover, call⟩ := bind_eq_ok call
  obtain ⟨⟨old, marked⟩, mark, call⟩ := bind_eq_ok call
  obtain ⟨ht, -, -, -, -, markedAt, -⟩ := mark_dependency_ok mark
  have markEq (u) : MarkedB marked.dependencies u ↔ u = root ∨ MarkedB a.dependencies u := by
    rw [markedAt]
    simp only [MarkedB, memo_cover_flag cover]
  have atRoot := (markEq root).2 (.inl rfl)
  have keep : ∀ u, MarkedB a.dependencies u → MarkedB marked.dependencies u := fun u hu => (markEq u).2 (.inr hu)
  cases old with
  | true =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨keep, atRoot⟩
  | false =>
    obtain ⟨⟨_, v⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨cleared, _, call⟩ := bind_eq_ok call
    obtain ⟨todo, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨r, visited, rest⟩, walk, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    have mono := depB_loop_induct (out := (.Ok (), visited, rest))
      (fun inp _ => ∀ u, MarkedB inp.dependencies u → MarkedB visited.dependencies u)
      (fun _ eq u hu => by subst eq; exact hu)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ marks _ _ _ ih u hu => ih u (marks.1 u hu)) todo _ walk rfl (ht ▸ wf)
    exact ⟨fun u hu => mono u (keep u hu), mono root atRoot⟩

/-- `check_dependencies` in either mode keeps every mark and leaves its root marked or a quiet leaf. -/
theorem dep_marks {a b : parse.Input} {root : U32} (wf : InMemoryArenaWF a.t.scope.nodes) (hdc : DepClosed a)
    (call : parse.Input.check_dependencies a root = Result.ok (.Ok (), b)) :
    (∀ u, DepMarked a u → DepMarked b u) ∧ RootMarked b root := by
  obtain ⟨ht, -, -, hr, -, -, -⟩ := dep_ok wf hdc call
  have hq : QuietLeaf (arenaCell a.t.scope.nodes) root → RootMarked b root := fun h => .inr (by rw [ht]; exact h)
  cases hra : a.recording_deps with
  | false =>
    obtain ⟨mono, atRoot⟩ := plain_dep_marks hra wf call
    have hrb : b.recording_deps = false := hr.trans hra
    refine ⟨fun u hu => ?_, .inl ?_⟩
    · simp only [DepMarked, hra, hrb, Bool.false_eq_true, ↓reduceIte] at hu ⊢
      exact mono u hu
    · simp only [DepMarked, hrb, Bool.false_eq_true, ↓reduceIte]
      exact atRoot
  | true =>
    have hrb : b.recording_deps = true := hr.trans hra
    unfold parse.Input.check_dependencies at call
    simp only [hra, ↓reduceIte] at call
    generalize hnj0 : parse.NON_JOB_OWNER = nj0 at call
    obtain ⟨i, hi, call⟩ := bind_eq_ok call
    obtain ⟨mono, atRoot⟩ := dep_for_marks (non_job_owner_ne (hnj0.trans hi)) wf call
    refine ⟨fun u hu => ?_, ?_⟩
    · simp only [DepMarked, hra, hrb, ↓reduceIte] at hu ⊢
      exact mono u hu
    · rcases atRoot with h | h
      · exact .inl (by simp only [DepMarked, hrb, ↓reduceIte]; exact h)
      · exact hq h

theorem RootMarked.mono {a b : parse.Input} {r : U32} (h : RootMarked a r) (hm : ∀ u, DepMarked a u → DepMarked b u)
    (hx : ArenaExtends a.t.scope.nodes b.t.scope.nodes) : RootMarked b r := by
  rcases h with h | ⟨x, hx', hc, hn, hs, hk⟩
  · exact .inl (hm r h)
  · exact .inr ⟨x, hx _ _ hx', hc, hn, hs, hk⟩

/-- `validate_all`'s walk over a recursor's rules (`inductive.rs:988-992`): every rule right-hand side ends marked
or a quiet leaf, and every mark stays. -/
theorem validate_rules_marks {n0 : U32} {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (input : parse.Input) res,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o =
        Result.ok res → ∀ inp', res = Sum.inl inp' → InMemoryArenaWF input.t.scope.nodes → DepClosed input →
        DepClosed inp' ∧ inp'.t = input.t ∧ inp'.env = input.env ∧ inp'.views = input.views ∧
        (∀ u, DepMarked input u → DepMarked inp' u) ∧ ∀ r ∈ sliceRest iter, RootMarked inp' r.rhs := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input res h inp' hres hwf hdc
  obtain ⟨⟨o1, iter2⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o1 with
  | none =>
    cases Result.ok_injective h1
    cases hres
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho.symm
    exact ⟨hdc, rfl, rfl, rfl, fun _ hu => hu, by rw [hnil]; intro r hr; cases hr⟩
  | some rule =>
    simp only at h1
    have hcons : sliceRest iter = rule :: sliceRest iter2 := by
      rw [hrest]; exact (List.cons_head?_tail ho.symm).symm
    obtain ⟨⟨r, input1⟩, hcd, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    cases r with
    | Err _ =>
      cases Result.ok_injective h2
      cases hres
    | Ok u =>
      cases u
      obtain ⟨h1t, h1e, h1v, -, hdc1, -, -⟩ := dep_ok hwf hdc hcd
      obtain ⟨mono1, root1⟩ := dep_marks hwf hdc hcd
      obtain ⟨hdc', ht', he', hv', mono', hall⟩ := ih iter2 input1 res h2 inp' hres (by rw [h1t]; exact hwf) hdc1
      refine ⟨hdc', ht'.trans h1t, he'.trans h1e, hv'.trans h1v, fun u hu => mono' u (mono1 u hu),
        fun r hr => ?_⟩
      rw [hcons] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact root1.mono mono' (by rw [ht']; exact ArenaExtends.refl _)
      · exact hall r hr

/-- `inductive::validate_all`'s loop (`inductive.rs:981-1000`): the type of every name it revisits, and every rule
right-hand side of a recursor among them, ends marked or a quiet leaf. -/
theorem validate_all_loop_marks (hbv : BuiltinsValidateFrame) {rows : U32 → Option env.Decl} :
    ∀ (it : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (inp : parse.Input) res,
      inductive.validate_all_loop0 it inp = Result.ok res → res.1 = .Ok () →
      EnvRows inp.env rows → StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      DepClosed inp →
      (∀ u, DepMarked inp u → DepMarked res.2 u) ∧ ArenaExtends inp.t.scope.nodes res.2.t.scope.nodes ∧
      ∀ n ∈ it.remaining, ∀ d, rows n = some d →
        RootMarked res.2 d.ty ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
          RootMarked res.2 r.rhs := by
  partial_induct inductive.validate_all_loop0
  intro loop ih it inp res h hok hrows hsok hlw hinst hdc
  obtain ⟨⟨o, it1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next at hnext
  split at hnext
  · rename_i hrem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact ⟨fun _ hu => hu, ArenaExtends.refl _, fun n hn => by simp [hrem] at hn⟩
  rename_i x xs hrem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
  simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, lift, bind_ok] at h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  have hx := hrows.map x
  unfold lookupDeclInMap at hx
  rw [hx] at ho1
  cases Result.ok_injective ho1
  cases hrx : rows x with
  | none =>
    simp only [hrx, core.option.Option.ok_or_else] at h
    unwind h
    all_goals (cases Result.ok_injective h; cases hok)
  | some val =>
  simp only [hrx, core.option.Option.ok_or_else, bind_ok, alloc.sync.Arc.clone] at h
  obtain ⟨⟨r1, input1⟩, hdep, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r1 with
  | Err e => cases Result.ok_injective h; cases hok
  | Ok u =>
  cases u
  obtain ⟨h1t, h1e, h1v, -, hdc1, -, -⟩ := dep_ok hsok.terms.nodesWF hdc hdep
  obtain ⟨mono1, root1⟩ := dep_marks hsok.terms.nodesWF hdc hdep
  try dsimp only at h
  obtain ⟨sk, hsk, h⟩ := bind_eq_ok h
  have hskr : ∀ q, sk = Sum.inr q → q.1 ≠ .Ok () := by
    intro q hq
    subst hq
    split at hsk
    · obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
      obtain ⟨s1, hs1, hsk⟩ := bind_eq_ok hsk
      split at hsk
      · cases Result.ok_injective hsk
      · cases Result.ok_injective hsk
        exact (validate_rules_frame _ _ _ hs1).2 _ rfl
    · cases Result.ok_injective hsk
  have hsk' : ∀ p, sk = Sum.inl p → DepClosed p.1 ∧ p.1.t = inp.t ∧ p.1.env = inp.env ∧
      p.1.views = inp.views ∧ p.2 = ⟨xs⟩ ∧ (∀ u, DepMarked input1 u → DepMarked p.1 u) ∧
      ∀ np ni nm nmin rules k ind, val.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
        RootMarked p.1 r.rhs := by
    intro p hp
    subst hp
    split at hsk
    · rename_i i i1 i2 i3 rules b i4 hk
      obtain ⟨it2, hit2, hsk⟩ := bind_eq_ok hsk
      obtain ⟨s1, hs1, hsk⟩ := bind_eq_ok hsk
      split at hsk
      · cases Result.ok_injective hsk
        simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, core.slice.Slice.iter]
          at hit2
        cases Result.ok_injective hit2
        obtain ⟨hdc2, ht2, he2, hv2, mono2, hall⟩ :=
          validate_rules_marks _ _ _ hs1 _ rfl (by rw [h1t]; exact hsok.terms.nodesWF) hdc1
        refine ⟨hdc2, ht2.trans h1t, he2.trans h1e, hv2.trans h1v, rfl, mono2,
          fun np ni nm nmin rules' k ind hk' r hr => ?_⟩
        rw [hk] at hk'
        cases hk'
        exact hall r (by simp only [sliceRest, List.drop_zero]; exact hr)
      · cases Result.ok_injective hsk
    · rename_i hne
      cases Result.ok_injective hsk
      exact ⟨hdc1, h1t, h1e, h1v, rfl, fun _ hu => hu,
        fun np ni nm nmin rules k ind hk' => absurd hk' (hne _ _ _ _ _ _ _)⟩
  split at h
  · rename_i p
    obtain ⟨input2, iter2⟩ := p
    obtain ⟨hdc2, ht2, he2, hv2, hiter, mono2, hrules⟩ := hsk' _ rfl
    subst hiter
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨ctx3, input3⟩, hcap, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hshape3, -⟩ := input_context_progress hcap
    rw [hshape3] at h
    obtain ⟨⟨r2, t2⟩, hval, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h hval
    cases r2 with
    | Err e => cases Result.ok_injective h; cases hok
    | Ok _ =>
    try dsimp only at h
    obtain ⟨hok3, hlw3, hinst3, hxN3, -⟩ :=
      hbv _ _ _ _ _ _ hval (by rw [ht2]; exact hsok) (by rw [ht2]; exact hlw) (by rw [ht2]; exact hinst)
    have hsok2 : StoreOK input2.t.u.levels input2.t.scope := by rw [ht2]; exact hsok
    have hdc3 : DepClosed { input2 with t := t2 } :=
      DepClosed.grow hdc2 hsok2 hxN3 (fun n hn => (declared_congr rfl rfl).mpr hn) rfl rfl rfl
    obtain ⟨monoR, xR, hrest⟩ :=
      ih _ _ _ h hok (show EnvRows input2.env rows by rw [he2]; exact hrows) hok3 hlw3 hinst3 hdc3
    have hx' : ArenaExtends inp.t.scope.nodes t2.scope.nodes := by rw [← ht2]; exact hxN3
    have monoAll : ∀ u, DepMarked inp u → DepMarked res.2 u := fun u hu => monoR u (mono2 u (mono1 u hu))
    have x1 : ArenaExtends input1.t.scope.nodes res.2.t.scope.nodes := by rw [h1t]; exact hx'.trans xR
    have x2 : ArenaExtends input2.t.scope.nodes res.2.t.scope.nodes := by rw [ht2]; exact hx'.trans xR
    refine ⟨monoAll, hx'.trans xR, ?_⟩
    intro n hn d hd
    simp only [hrem, List.mem_cons] at hn
    rcases hn with rfl | hn
    · rw [hrx] at hd
      cases hd
      exact ⟨root1.mono (fun u hu => monoR u (mono2 u hu)) x1,
        fun np ni nm nmin rules k ind hk r hr => (hrules np ni nm nmin rules k ind hk r hr).mono monoR x2⟩
    · exact hrest n hn d hd
  · cases Result.ok_injective h
    exact absurd hok (hskr _ rfl)

/-- `inductive::validate_all` (`inductive.rs:981-1000`): the type of every name of `used`, and every rule right-hand
side of a recursor among them, ends marked or a quiet leaf, and every mark stays. -/
theorem validate_all_marks (hbv : BuiltinsValidateFrame) {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : inductive.validate_all inp used = Result.ok (.Ok (), inp')) (hrows : EnvRows inp.env rows)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hdc : DepClosed inp) :
    (∀ u, DepMarked inp u → DepMarked inp' u) ∧ ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧
      ∀ n, SetMem used n → ∀ d, rows n = some d → RootMarked inp' d.ty ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
          RootMarked inp' r.rhs := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  obtain ⟨mono, hx, hall⟩ := validate_all_loop_marks hbv _ _ _ h rfl hrows hok hlw hinst hdc
  exact ⟨mono, hx, fun n hn => hall n ((KernelModel.setOrder_perm used).mem_iff.mpr hn)⟩

end Layered.Check
