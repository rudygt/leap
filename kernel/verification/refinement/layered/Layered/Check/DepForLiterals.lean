import Layered.Check.RawReaders

/-!
# Literal Support of the Recording Dependency Walk (`parse.rs:1552-1730`)

The recording walk marks a node in the owner table once it has checked it: a natural literal after its support
names were spelled, a string literal after the string package was found, and every other node after its children
were pushed. So a node the walk marks has its literals' support spelled below it, provided the nodes it found marked
already had.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The literal support names a node needs spelled. -/
def LitSpelled (ev : env.Environment) : expr_ast.Node → Prop
  | .Nat _ => ∀ nm ∈ natLitNames, Spelled ev nm
  | .Str _ => ∀ nm ∈ strLitNames, Spelled ev nm
  | _ => True

/-- A node with no children that is not a literal. -/
def QuietLeaf (nodes : Nat → Option expr_ast.Node) (e : U32) : Prop :=
  ∃ x, nodes e.val = some x ∧ nodeChildren x = ([]) ∧ (∀ k, x ≠ .Nat k) ∧ (∀ s, x ≠ .Str s) ∧ nodeConsts x = ([])

/-- The literal check of a popped node: it was marked already, or it is a node whose literal the walk checked. -/
abbrev ForLit (a b : parse.Input) (e : U32) : Prop :=
  (Marked a.dep_graph.owner e ∧ b.string_package = a.string_package) ∨
    ∃ x, arenaCell a.t.scope.nodes e.val = some x ∧ WalkLiteral a b x

/-- The marking step on a popped node: it keeps the owner table, the node being marked or a quiet leaf, or it marks
the node and pushes its children. -/
abbrev ForStep (a b : parse.Input) (tail next : List U32) (e : U32) : Prop :=
  (b.dep_graph.owner = a.dep_graph.owner ∧ next = tail ∧
      (Marked a.dep_graph.owner e ∨ QuietLeaf (arenaCell a.t.scope.nodes) e)) ∨
    (∃ v, v ≠ core.num.U32.MAX ∧ e.val < a.dep_graph.owner.val.length ∧
      b.dep_graph.owner.val = a.dep_graph.owner.val.set e.val v ∧
      ∃ x, arenaCell a.t.scope.nodes e.val = some x ∧
        (Marked a.dep_graph.owner e ∨ ∀ n ∈ nodeConsts x, Declared a n) ∧
        next = tail ++ nodeChildren x)

private theorem owner_index {v : alloc.vec.Vec U32} {i : Usize} {x : U32}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = Result.ok x) : v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  cases hg : v.val[i.val]? with
  | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
  | some y => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; cases Result.ok_injective h; rfl

private theorem owner_set {v : alloc.vec.Vec U32} {i : Usize} {x : U32} {back : U32 → alloc.vec.Vec U32}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v i = Result.ok (x, back)) :
    ∀ y, (back y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x0, hx0, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact fun z => alloc.vec.Vec.set_val_eq v i z

private theorem push_val {v v' : alloc.vec.Vec U32} {x : U32}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := vec_push h

/-- Induction over the nodes actually popped by a successful recording walk (`parse.rs:1622-1730`). Each step
supplies its literal check and its marking. -/
theorem dep_for_loop_induct (owner_id : U32) (is_job : Bool) (hid : owner_id ≠ core.num.U32.MAX)
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (P : parse.Input → List U32 → Prop)
    (done_ : ∀ a, out.2.1 = a → P a ([]))
    (step : ∀ (a b : parse.Input) (tail next : List U32) (e : U32),
      b.t = a.t → b.env = a.env → b.views = a.views → b.recording_deps = a.recording_deps →
      ForLit a b e → ForStep a b tail next e → P b next → P a (tail ++ [e])) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input),
      parse.Input.check_dependencies_for_loop_loop todo self owner_id is_job = Result.ok out → out.1 = .Ok () →
      InMemoryArenaWF self.t.scope.nodes → P self todo.val := by
  partial_induct parse.Input.check_dependencies_for_loop_loop
  intro loop ih todo self h hok hwf
  obtain ⟨⟨o, todo1⟩, hpop, h⟩ := bind_eq_ok h
  obtain ⟨htd, ho⟩ := vec_pop_last hpop
  cases o with
  | none =>
    rw [List.getLast?_eq_none_iff.mp ho.symm]
    exact done_ self (congrArg (·.2.1) (Result.ok_injective h)).symm
  | some e =>
    have htodo : todo.val = todo1.val ++ [e] := by
      rw [htd]
      exact (List.dropLast_append_getLast? e ho.symm).symm
    rw [htodo]
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    simp only [lift] at hidx
    cases Result.ok_injective hidx
    obtain ⟨prev, hprev, h⟩ := bind_eq_ok h
    have hprev' := owner_index hprev
    rw [U32.cast_Usize_val_eq] at hprev'
    have hlen : e.val < self.dep_graph.owner.val.length := (List.getElem?_eq_some_iff.mp hprev').1
    have hmk : prev ≠ core.num.U32.MAX → Marked self.dep_graph.owner e := fun hne => ⟨prev, hprev', hne⟩
    have cont : ∀ (self' : parse.Input) (todo' : alloc.vec.Vec U32),
        loop todo' self' owner_id is_job = Result.ok out →
        self'.t = self.t → self'.env = self.env → self'.views = self.views →
        self'.recording_deps = self.recording_deps → ForLit self self' e →
        ForStep self self' todo1.val todo'.val e →
        P self (todo1.val ++ [e]) := by
      intro self' todo' hrec ht he hv hrd hl hst
      exact step self self' todo1.val todo'.val e ht he hv hrd hl hst (ih todo' self' hrec hok (by rw [ht]; exact hwf))
    have herr : ∀ {e1 : error_ast.Error error.Diagnostic} {x : parse.Input} {v : alloc.vec.Vec U32},
        (Result.ok (.Err e1, x, v) : Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
          parse.Input × alloc.vec.Vec U32)) = Result.ok out → False := fun h => by
      cases Result.ok_injective h; cases hok
    have hset : ∀ {y : U32} {back : U32 → alloc.vec.Vec U32} (w : U32),
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) self.dep_graph.owner
          (UScalar.cast .Usize e) = Result.ok (y, back) →
        (back w).val = self.dep_graph.owner.val.set e.val w := fun w hm => by
      rw [owner_set hm w, U32.cast_Usize_val_eq]
    obtain ⟨sv, hs, h⟩ := bind_eq_ok h
    cases is_job with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      split at hs
      · rename_i hne
        cases Result.ok_injective hs
        exact cont self todo1 h rfl rfl rfl rfl (.inl ⟨hmk (by simpa using hne), rfl⟩) (.inl ⟨rfl, rfl, .inl (hmk (by simpa using hne))⟩)
      · rename_i hmax
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hs1
        cases Result.ok_injective hs1
        obtain ⟨nd, hnd, hs⟩ := bind_eq_ok hs
        have hcell := arena_index_cell hwf hnd
        rw [U32.cast_Usize_val_eq] at hcell
        obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
        obtain ⟨s3, hs3, hs⟩ := bind_eq_ok hs
        have hpush2 : ∀ {t0 t1 t2 : alloc.vec.Vec U32} {a b : U32}, alloc.vec.Vec.push t0 a = Result.ok t1 →
            alloc.vec.Vec.push t1 b = Result.ok t2 → t2.val = t0.val ++ [a, b] := fun h1 h2 => by
          rw [push_val h2, push_val h1]; simp
        cases nd with
        | Const n1 us =>
          obtain ⟨r, hr, hs2⟩ := bind_eq_ok hs2
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact (herr h).elim
          | Ok d =>
            obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact cont _ todo1 h rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩) (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell,
              .inr (fun n hn => by simp only [nodeConsts, List.mem_singleton] at hn; subst hn; exact ⟨d, hr⟩),
              by simp [nodeChildren]⟩)
        | App a b | Lam a b | Pi a b =>
          cases Result.ok_injective hs2
          obtain ⟨⟨y, back⟩, hmut, hs3⟩ := bind_eq_ok hs3
          obtain ⟨i, hi, hs3⟩ := bind_eq_ok hs3
          obtain ⟨t3, hp3, hs3⟩ := bind_eq_ok hs3
          obtain ⟨t4, hp4, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3; cases Result.ok_injective hs
          exact cont _ t4 h rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩) (.inr ⟨i, checked_unowned_ne hi, hlen, hset i hmut, _, hcell,
            .inr (by simp [nodeConsts]), by rw [hpush2 hp3 hp4]; rfl⟩)
        | Let a b c =>
          obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
          obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
          obtain ⟨t2, hp2, hs2⟩ := bind_eq_ok hs2
          obtain ⟨t3, hp3, hs2⟩ := bind_eq_ok hs2
          obtain ⟨t4, hp4, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
          exact cont _ t4 h rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩) (.inr ⟨i, checked_unowned_ne hi, hlen, hset i hmut, _, hcell,
            .inr (by simp [nodeConsts]),
            by rw [push_val hp4, push_val hp3, push_val hp2]; simp [nodeChildren]⟩)
        | Proj n1 k a =>
          obtain ⟨r, hr, hs2⟩ := bind_eq_ok hs2
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact (herr h).elim
          | Ok d =>
            obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
            obtain ⟨t2, hp2, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact cont _ t2 h rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩) (.inr ⟨i, checked_unowned_ne hi, hlen, hset i hmut, _, hcell,
              .inr (fun n hn => by simp only [nodeConsts, List.mem_singleton] at hn; subst hn; exact ⟨d, hr⟩),
              by rw [push_val hp2]; simp [nodeChildren]⟩)
        | Nat k =>
          obtain ⟨sl, hsl0, hs2⟩ := bind_eq_ok hs2
          simp only [lift] at hsl0
          cases Result.ok_injective hsl0
          obtain ⟨r, hrl, hs2⟩ := bind_eq_ok hs2
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact (herr h).elim
          | Ok u =>
            cases u
            obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact cont _ todo1 h rfl rfl rfl rfl (.inr ⟨_, hcell, rfl, hrl⟩) (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell,
              .inr (by simp [nodeConsts]), by simp [nodeChildren]⟩)
        | Str k =>
          obtain ⟨⟨r, self1⟩, hsl, hs2⟩ := bind_eq_ok hs2
          obtain ⟨b, rfl⟩ := string_literal_support_package hsl
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact (herr h).elim
          | Ok u =>
            cases u
            obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact cont _ todo1 h rfl rfl rfl rfl (.inr ⟨_, hcell, _, hsl, rfl⟩) (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell,
              .inr (by simp [nodeConsts]), by simp [nodeChildren]⟩)
        | Bound k | Free k | «Sort» k =>
          cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
          exact cont self todo1 h rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩) (.inl ⟨rfl, rfl, .inr ⟨_, hcell, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), rfl⟩⟩)
    | true =>
      simp only [↓reduceIte] at hs
      split at hs
      · rename_i heq
        cases Result.ok_injective hs
        exact cont self todo1 h rfl rfl rfl rfl (.inl ⟨hmk (heq ▸ hid), rfl⟩) (.inl ⟨rfl, rfl, .inl (hmk (heq ▸ hid))⟩)
      · obtain ⟨s1, hs1, hj0⟩ := bind_eq_ok hs
        simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hs1
        cases Result.ok_injective hs1
        obtain ⟨nd, hnd, hj1⟩ := bind_eq_ok hj0
        have hcell := arena_index_cell hwf hnd
        rw [U32.cast_Usize_val_eq] at hcell
        obtain ⟨s2, hs2, hj2⟩ := bind_eq_ok hj1
        -- the final answer from the shape of the node step
        have fin_inl : ∀ x todo', sv = .inl (x, todo') → loop todo' x owner_id true = Result.ok out := by
          intro x todo' he; subst he; exact h
        have fin_job : ∀ x todo', sv = .inr (.inl (x, todo', owner_id, true)) →
            loop todo' x owner_id true = Result.ok out := by
          intro x todo' he; subst he; exact h
        have fin_err : ∀ t, sv = .inr (.inr t) → (∃ e1, t.1 = .Err e1) → False := by
          intro t he ht; subst he
          obtain ⟨e1, he1⟩ := ht
          have := (Result.ok_injective h)
          subst this
          rw [he1] at hok; cases hok
        have route_edge : ∀ dg todo', s2 = .inr (.inl (dg, todo')) →
            sv = .inl ({ self with dep_graph := dg }, todo') := by
          intro dg todo' he; subst he
          obtain ⟨r3, hr3, hk3⟩ := bind_eq_ok hj2
          have e3 := Result.ok_injective hr3; subst e3
          obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
          have e4 := Result.ok_injective hr4; subst e4
          exact (Result.ok_injective hk4).symm
        have route_set : ∀ x todo', s2 = .inr (.inr (.inl (x, todo'))) →
            sv = .inr (.inl (x, todo', owner_id, true)) := by
          intro x todo' he; subst he
          obtain ⟨r3, hr3, hk3⟩ := bind_eq_ok hj2
          have e3 := Result.ok_injective hr3; subst e3
          obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
          have e4 := Result.ok_injective hr4; subst e4
          exact (Result.ok_injective hk4).symm
        have route_err : ∀ t, s2 = .inr (.inr (.inr t)) → sv = .inr (.inr t) := by
          intro t he; subst he
          obtain ⟨r3, hr3, hk3⟩ := bind_eq_ok hj2
          have e3 := Result.ok_injective hr3; subst e3
          obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
          have e4 := Result.ok_injective hr4; subst e4
          exact (Result.ok_injective hk4).symm
        have hlt_ne : ∀ {i : U32}, prev < i → prev ≠ core.num.U32.MAX := fun {i} hp he => by
          subst he
          have h1 : i.val < 2 ^ 32 := by have := i.hmax; simpa using this
          have h2 : (core.num.U32.MAX).val = 2 ^ 32 - 1 := rfl
          have h3 : (core.num.U32.MAX).val < i.val := hp
          omega
        have hpush2 : ∀ {t0 t1 t2 : alloc.vec.Vec U32} {a b : U32}, alloc.vec.Vec.push t0 a = Result.ok t1 →
            alloc.vec.Vec.push t1 b = Result.ok t2 → t2.val = t0.val ++ [a, b] := fun h1 h2 => by
          rw [push_val h2, push_val h1]; simp
        cases nd with
        | App a b | Lam a b | Pi a b =>
          have e2 := Result.ok_injective hs2
          subst e2
          obtain ⟨r3, hr3, hk3⟩ := bind_eq_ok hj2
          generalize hcu0 : parse.CHECKED_UNOWNED = cu at hr3
          change (do let i ← cu; if prev < i then _ else _) = Result.ok r3 at hr3
          obtain ⟨i, hi, hr3⟩ := bind_eq_ok hr3
          split at hr3
          · rename_i hlt
            obtain ⟨dg, hre, hr3⟩ := bind_eq_ok hr3
            have e3 := Result.ok_injective hr3; subst e3
            obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
            have e4 := Result.ok_injective hr4; subst e4
            have hsv := (Result.ok_injective hk4).symm
            exact cont _ todo1 (fin_inl _ _ hsv) rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩)
              (.inl ⟨record_edge_owner hre, rfl, .inl (hmk (hlt_ne hlt))⟩)
          · obtain ⟨⟨y, back⟩, hmut, hr3⟩ := bind_eq_ok hr3
            obtain ⟨t3, hp3, hr3⟩ := bind_eq_ok hr3
            obtain ⟨t4, hp4, hr3⟩ := bind_eq_ok hr3
            have e3 := Result.ok_injective hr3; subst e3
            obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
            have e4 := Result.ok_injective hr4; subst e4
            have hsv := (Result.ok_injective hk4).symm
            exact cont _ t4 (fin_job _ _ hsv) rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩) (.inr ⟨owner_id, hid, hlen, hset owner_id hmut, _, hcell,
              .inr (by simp [nodeConsts]), by rw [hpush2 hp3 hp4]; rfl⟩)
        | Const n1 us =>
          obtain ⟨s5, hs5, hc2⟩ := bind_eq_ok hs2
          cases s5 with
          | inl p =>
            obtain ⟨v, todo2⟩ := p
            have hown : todo2 = todo1 ∧ ((v = self.dep_graph.owner ∧ prev ≠ core.num.U32.MAX) ∨
                ∃ i, i ≠ core.num.U32.MAX ∧ v.val = self.dep_graph.owner.val.set e.val i ∧ Declared self n1) := by
              split at hs5
              · obtain ⟨r, hr, hs5⟩ := bind_eq_ok hs5
                cases r with
                | Err _ => cases Result.ok_injective hs5
                | Ok d =>
                  obtain ⟨⟨y, back⟩, hmut, hs5⟩ := bind_eq_ok hs5
                  obtain ⟨i, hi, hs5⟩ := bind_eq_ok hs5
                  cases Result.ok_injective hs5
                  exact ⟨rfl, .inr ⟨i, non_job_owner_ne hi, hset i hmut, d, hr⟩⟩
              · rename_i hpm
                cases Result.ok_injective hs5
                exact ⟨rfl, .inl ⟨rfl, hpm⟩⟩
            obtain ⟨htd2, hv⟩ := hown
            subst htd2
            obtain ⟨_, -, hc2⟩ := bind_eq_ok hc2
            obtain ⟨o1, -, hc2⟩ := bind_eq_ok hc2
            have hfin : ∀ dg : parse.DepGraph, dg.owner = v →
                s2 = .inr (.inr (.inl ({ self with dep_graph := dg }, todo2))) → P self (todo2.val ++ [e]) := by
              intro dg hdg hs2'
              have hl := fin_job _ _ (route_set _ _ hs2')
              rcases hv with ⟨rfl, hpm⟩ | ⟨i, hi, hvs, hdcl⟩
              · exact cont _ todo2 hl rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩) (.inl ⟨hdg, rfl, .inl (hmk hpm)⟩)
              · exact cont _ todo2 hl rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩) (.inr ⟨i, hi, hlen, by rw [hdg, hvs], _, hcell,
                  .inr (fun n hn => by simp only [nodeConsts, List.mem_singleton] at hn; subst hn; exact hdcl),
                  by simp [nodeChildren]⟩)
            cases o1 with
            | none => exact hfin _ rfl (Result.ok_injective hc2).symm
            | some dep =>
              obtain ⟨dg, hre, hc2⟩ := bind_eq_ok hc2
              exact hfin dg (record_edge_owner hre) (Result.ok_injective hc2).symm
          | inr t =>
            have hte : ∃ e1, t.1 = .Err e1 := by
              split at hs5
              · obtain ⟨r, -, hs5⟩ := bind_eq_ok hs5
                cases r with
                | Err e1 => cases Result.ok_injective hs5; exact ⟨e1, rfl⟩
                | Ok _ =>
                  obtain ⟨_, -, hs5⟩ := bind_eq_ok hs5
                  obtain ⟨_, -, hs5⟩ := bind_eq_ok hs5
                  cases Result.ok_injective hs5
              · cases Result.ok_injective hs5
            exact (fin_err t (route_err t (Result.ok_injective hc2).symm) hte).elim
        | Let a b c =>
          generalize hcu0 : parse.CHECKED_UNOWNED = cu at hs2
          change (do let i ← cu; if prev < i then _ else _) = Result.ok s2 at hs2
          obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
          split at hs2
          · rename_i hlt
            obtain ⟨dg, hre, hs2⟩ := bind_eq_ok hs2
            exact cont _ todo1 (fin_inl _ _ (route_edge _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩)
              (.inl ⟨record_edge_owner hre, rfl, .inl (hmk (hlt_ne hlt))⟩)
          · obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨t2, hp2, hs2⟩ := bind_eq_ok hs2
            obtain ⟨t3, hp3, hs2⟩ := bind_eq_ok hs2
            obtain ⟨t4, hp4, hs2⟩ := bind_eq_ok hs2
            exact cont _ t4 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩)
              (.inr ⟨owner_id, hid, hlen, hset owner_id hmut, _, hcell, .inr (by simp [nodeConsts]),
                by rw [push_val hp4, push_val hp3, push_val hp2]; simp [nodeChildren]⟩)
        | Proj n1 k a =>
          generalize hcu0 : parse.CHECKED_UNOWNED = cu at hs2
          change (do let i ← cu; if prev < i then _ else _) = Result.ok s2 at hs2
          obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
          split at hs2
          · rename_i hlt
            obtain ⟨dg, hre, hs2⟩ := bind_eq_ok hs2
            exact cont _ todo1 (fin_inl _ _ (route_edge _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩)
              (.inl ⟨record_edge_owner hre, rfl, .inl (hmk (hlt_ne hlt))⟩)
          · obtain ⟨s5, hs5, hc2⟩ := bind_eq_ok hs2
            cases s5 with
            | inl todo2 =>
              have hd : todo2 = todo1 ∧ (Marked self.dep_graph.owner e ∨ Declared self n1) := by
                split at hs5
                · obtain ⟨r, hr, hs5⟩ := bind_eq_ok hs5
                  cases r with
                  | Err _ => cases Result.ok_injective hs5
                  | Ok d => cases Result.ok_injective hs5; exact ⟨rfl, .inr ⟨d, hr⟩⟩
                · rename_i hpm
                  cases Result.ok_injective hs5; exact ⟨rfl, .inl (hmk hpm)⟩
              obtain ⟨htd2, hdc⟩ := hd
              subst htd2
              obtain ⟨⟨y, back⟩, hmut, hc2⟩ := bind_eq_ok hc2
              obtain ⟨_, -, hc2⟩ := bind_eq_ok hc2
              obtain ⟨o1, -, hc2⟩ := bind_eq_ok hc2
              obtain ⟨dg, hdg, hc2⟩ := bind_eq_ok hc2
              obtain ⟨t3, hp3, hc2⟩ := bind_eq_ok hc2
              have hown : dg.owner = back owner_id := by
                cases o1 with
                | none => cases Result.ok_injective hdg; rfl
                | some _ => exact record_edge_owner hdg
              exact cont _ t3 (fin_job _ _ (route_set _ _ (Result.ok_injective hc2).symm)) rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩)
                (.inr ⟨owner_id, hid, hlen, by rw [hown, hset owner_id hmut], _, hcell,
                  (hdc.imp id fun hd n hn => by simp only [nodeConsts, List.mem_singleton] at hn; subst hn; exact hd),
                  by rw [push_val hp3]; simp [nodeChildren]⟩)
            | inr t =>
              have hte : ∃ e1, t.1 = .Err e1 := by
                split at hs5
                · obtain ⟨r, -, hs5⟩ := bind_eq_ok hs5
                  cases r with
                  | Err e1 => cases Result.ok_injective hs5; exact ⟨e1, rfl⟩
                  | Ok _ => cases Result.ok_injective hs5
                · cases Result.ok_injective hs5
              exact (fin_err t (route_err t (Result.ok_injective hc2).symm) hte).elim
        | Nat k =>
          change (if prev = core.num.U32.MAX then _ else _) = Result.ok s2 at hs2
          split at hs2
          · obtain ⟨sl, hsl0, hs2⟩ := bind_eq_ok hs2
            simp only [lift] at hsl0
            cases Result.ok_injective hsl0
            obtain ⟨r, hrl, hs2⟩ := bind_eq_ok hs2
            cases r with
            | Err e1 =>
              exact (fin_err _ (route_err _ (Result.ok_injective hs2).symm) ⟨e1, rfl⟩).elim
            | Ok u =>
              cases u
              obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
              obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
              exact cont _ todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl (.inr ⟨_, hcell, rfl, hrl⟩)
                (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell, .inr (by simp [nodeConsts]),
                  by simp [nodeChildren]⟩)
          · rename_i hpm
            exact cont self todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl (.inl ⟨hmk hpm, rfl⟩)
              (.inl ⟨rfl, rfl, .inl (hmk hpm)⟩)
        | Str k =>
          change (if prev = core.num.U32.MAX then _ else _) = Result.ok s2 at hs2
          split at hs2
          · obtain ⟨⟨r, self1⟩, hsl, hs2⟩ := bind_eq_ok hs2
            obtain ⟨b, rfl⟩ := string_literal_support_package hsl
            cases r with
            | Err e1 =>
              exact (fin_err _ (route_err _ (Result.ok_injective hs2).symm) ⟨e1, rfl⟩).elim
            | Ok u =>
              cases u
              obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
              obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
              exact cont _ todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl (.inr ⟨_, hcell, _, hsl, rfl⟩)
                (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell, .inr (by simp [nodeConsts]),
                  by simp [nodeChildren]⟩)
          · rename_i hpm
            exact cont self todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl (.inl ⟨hmk hpm, rfl⟩)
              (.inl ⟨rfl, rfl, .inl (hmk hpm)⟩)
        | Bound k | Free k | «Sort» k =>
          exact cont self todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl (.inr ⟨_, hcell, rfl⟩)
            (.inl ⟨rfl, rfl, .inr ⟨_, hcell, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), rfl⟩⟩)

/-- The literal receipts of a recording walk over the worklist `todo`: each node it marked is marked by `M0` or has
its literal support spelled and its children marked, pending, or quiet leaves. -/
def ForPending (ev : env.Environment) (nodes : Nat → Option expr_ast.Node) (M0 : U32 → Prop) (a : parse.Input)
    (todo : List U32) : Prop :=
  (a.string_package = true → ∀ nm ∈ strLitNames, Spelled ev nm) ∧
  ∀ u, Marked a.dep_graph.owner u → M0 u ∨ ∃ x, nodes u.val = some x ∧ LitSpelled ev x ∧
    ∀ c ∈ nodeChildren x, Marked a.dep_graph.owner c ∨ c ∈ todo ∨ QuietLeaf nodes c

theorem walk_lit {a b : parse.Input} {x : expr_ast.Node} (tables : NameTablesOK a.env)
    (cached : a.string_package = true → ∀ nm ∈ strLitNames, Spelled a.env nm) (step : WalkLiteral a b x) :
    LitSpelled a.env x ∧ (b.string_package = true → ∀ nm ∈ strLitNames, Spelled a.env nm) := by
  cases x with
  | Nat _ => exact ⟨nat_dependencies_spelled tables step.2, fun h => cached (step.1 ▸ h)⟩
  | Str _ =>
    obtain ⟨c, call, flag⟩ := step
    have result := string_support_spelled tables cached call
    exact ⟨result, fun _ => result⟩
  | _ => exact ⟨trivial, fun h => cached (step ▸ h)⟩

/-- The recording walk keeps its literal receipts and ends with the root marked or a quiet leaf. -/
theorem dep_for_loop_literals (owner_id : U32) (is_job : Bool) (hid : owner_id ≠ core.num.U32.MAX)
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (s0 : parse.Input) (hnt : NameTablesOK s0.env) (M0 : U32 → Prop) (root : U32)
    (todo : alloc.vec.Vec U32) (self : parse.Input)
    (h : parse.Input.check_dependencies_for_loop_loop todo self owner_id is_job = Result.ok out) (hok : out.1 = .Ok ())
    (hwf : InMemoryArenaWF self.t.scope.nodes) (ht : self.t = s0.t) (he : self.env = s0.env)
    (hp : ForPending s0.env (arenaCell s0.t.scope.nodes) M0 self todo.val)
    (hr : Marked self.dep_graph.owner root ∨ root ∈ todo.val ∨ QuietLeaf (arenaCell s0.t.scope.nodes) root) :
    ForPending s0.env (arenaCell s0.t.scope.nodes) M0 out.2.1 ([]) ∧
      (Marked out.2.1.dep_graph.owner root ∨ QuietLeaf (arenaCell s0.t.scope.nodes) root) := by
  let nodes := arenaCell s0.t.scope.nodes
  let P := fun (a : parse.Input) (xs : List U32) => a.t = s0.t → a.env = s0.env →
    ForPending s0.env nodes M0 a xs → (Marked a.dep_graph.owner root ∨ root ∈ xs ∨ QuietLeaf nodes root) →
    ForPending s0.env nodes M0 out.2.1 ([]) ∧ (Marked out.2.1.dep_graph.owner root ∨ QuietLeaf nodes root)
  refine dep_for_loop_induct owner_id is_job hid P ?_ ?_ todo self h hok hwf ht he hp hr
  · intro a eq _ _ pend rt
    subst eq
    exact ⟨pend, rt.elim .inl (fun h => h.elim (fun h => absurd h List.not_mem_nil) .inr)⟩
  · intro a b tail next e ht' he' _ _ hl hst ih hta hea pend rt
    have htb : b.t = s0.t := ht'.trans hta
    have heb : b.env = s0.env := he'.trans hea
    have hcellA : arenaCell a.t.scope.nodes = nodes := by rw [hta]
    -- the literal check of `e` and the flag of `b`
    have lit : (Marked a.dep_graph.owner e ∧ b.string_package = a.string_package) ∨
        ∃ x, nodes e.val = some x ∧ LitSpelled s0.env x ∧
          (b.string_package = true → ∀ nm ∈ strLitNames, Spelled s0.env nm) := by
      rcases hl with hm | ⟨x, hx, w⟩
      · exact .inl hm
      · have w' := walk_lit (hea ▸ hnt) (fun hf nm mem => hea ▸ pend.1 hf nm mem) w
        rw [hea] at w'
        exact .inr ⟨x, hcellA ▸ hx, w'⟩
    have flag : b.string_package = true → ∀ nm ∈ strLitNames, Spelled s0.env nm := by
      rcases lit with ⟨-, hf⟩ | ⟨-, -, -, hf⟩
      · exact fun h => pend.1 (hf ▸ h)
      · exact hf
    apply ih htb heb
    · refine ⟨flag, fun u hu => ?_⟩
      rcases hst with ⟨hown, hnext, hee⟩ | ⟨v, hv, hlen, hset, x, hx, -, hnext⟩
      · rw [hown] at hu
        rcases pend.2 u hu with h0 | ⟨y, hy, hys, hch⟩
        · exact .inl h0
        · refine .inr ⟨y, hy, hys, fun c hc => ?_⟩
          rw [hown, hnext]
          rcases hch c hc with h1 | h1 | h1
          · exact .inl h1
          · rcases List.mem_append.mp h1 with h2 | h2
            · exact .inr (.inl h2)
            · rw [List.mem_singleton.mp h2]
              rcases hee with h3 | h3
              · exact .inl h3
              · exact .inr (.inr (hcellA ▸ h3))
          · exact .inr (.inr h1)
      · have hmk := fun w => marked_set (owner := a.dep_graph.owner) (owner' := b.dep_graph.owner) hv hlen hset (u := w)
        have hxs : nodes e.val = some x := hcellA ▸ hx
        rcases (hmk u).mp hu with rfl | hu0
        · -- the popped node, now marked
          have hlx : M0 u ∨ LitSpelled s0.env x := by
            rcases lit with ⟨hm, -⟩ | ⟨x', hx', hls, -⟩
            · rcases pend.2 u hm with h0 | ⟨y, hy, hys, -⟩
              · exact .inl h0
              · rw [hxs] at hy; cases hy; exact .inr hys
            · rw [hxs] at hx'; cases hx'; exact .inr hls
          rcases hlx with h0 | hls
          · exact .inl h0
          · exact .inr ⟨x, hxs, hls, fun c hc => .inr (.inl (by rw [hnext]; exact List.mem_append_right _ hc))⟩
        · rcases pend.2 u hu0 with h0 | ⟨y, hy, hys, hch⟩
          · exact .inl h0
          · refine .inr ⟨y, hy, hys, fun c hc => ?_⟩
            rcases hch c hc with h1 | h1 | h1
            · exact .inl ((hmk c).mpr (.inr h1))
            · rcases List.mem_append.mp h1 with h2 | h2
              · exact .inr (.inl (by rw [hnext]; exact List.mem_append_left _ h2))
              · rw [List.mem_singleton.mp h2]; exact .inl ((hmk e).mpr (.inl rfl))
            · exact .inr (.inr h1)
    · rcases hst with ⟨hown, hnext, hee⟩ | ⟨v, hv, hlen, hset, x, hx, -, hnext⟩
      · rw [hown, hnext]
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
        rcases rt with h1 | h1 | h1
        · exact .inl ((hmk root).mpr (.inr h1))
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact .inr (.inl (by rw [hnext]; exact List.mem_append_left _ h2))
          · rw [List.mem_singleton.mp h2]; exact .inl ((hmk e).mpr (.inl rfl))
        · exact .inr (.inr h1)

/-- With nothing pending, a literal below a marked node has its support spelled, given the same for the nodes
marked by `M0`. -/
theorem ForPending.memo {ev : env.Environment} {nodes : Nat → Option expr_ast.Node} {M0 : U32 → Prop}
    {a : parse.Input} (hp : ForPending ev nodes M0 a ([]))
    (hold : ∀ m nm, M0 m → LiteralAt nodes m nm → Spelled ev nm) {r : U32} {nm : Lean.Name}
    (hm : Marked a.dep_graph.owner r) (hl : LiteralAt nodes r nm) : Spelled ev nm := by
  obtain ⟨e, below, needs⟩ := hl
  have reach : Marked a.dep_graph.owner e ∨ (∃ m, M0 m ∧ NodeBelow nodes m e) ∨ QuietLeaf nodes e := by
    clear needs
    induction below with
    | root => exact .inl hm
    | @child e1 x c _ cell mem ih =>
      rcases ih with h1 | ⟨m, h0, hb⟩ | ⟨y, hy, hch, -, -, -⟩
      · rcases hp.2 e1 h1 with h0 | ⟨y, hy, -, hch⟩
        · exact .inr (.inl ⟨e1, h0, .child .root cell mem⟩)
        · rw [cell] at hy; cases hy
          rcases hch c mem with h2 | h2 | h2
          · exact .inl h2
          · cases h2
          · exact .inr (.inr h2)
      · exact .inr (.inl ⟨m, h0, .child hb cell mem⟩)
      · rw [cell] at hy; cases hy; rw [hch] at mem; cases mem
  rcases reach with h1 | ⟨m, h0, hb⟩ | ⟨y, hy, -, hn, hs, -⟩
  · rcases hp.2 e h1 with h0 | ⟨y, hy, hys, -⟩
    · exact hold e nm h0 ⟨e, .root, needs⟩
    · rcases needs with ⟨⟨k, cell⟩, mem⟩ | ⟨⟨s, cell⟩, mem⟩
      · rw [cell] at hy; cases hy; exact hys nm mem
      · rw [cell] at hy; cases hy; exact hys nm mem
  · exact hold m nm h0 ⟨e, hb, needs⟩
  · rcases needs with ⟨⟨k, cell⟩, -⟩ | ⟨⟨s, cell⟩, -⟩
    · rw [cell] at hy; cases hy; exact absurd rfl (hn k)
    · rw [cell] at hy; cases hy; exact absurd rfl (hs s)

/-- A quiet leaf has no literal below it. -/
theorem QuietLeaf.no_literal {nodes : Nat → Option expr_ast.Node} {r : U32} (hq : QuietLeaf nodes r) (nm : Lean.Name) :
    ¬ LiteralAt nodes r nm := by
  rintro ⟨e, below, needs⟩
  obtain ⟨y, hy, hch, hn, hs, -⟩ := hq
  have he : e = r := by
    clear needs
    induction below with
    | root => rfl
    | child _ cell mem ih =>
      subst ih
      rw [cell] at hy; cases hy; rw [hch] at mem; cases mem
  subst he
  rcases needs with ⟨⟨k, cell⟩, -⟩ | ⟨⟨s, cell⟩, -⟩
  · rw [cell] at hy; cases hy; exact hn k rfl
  · rw [cell] at hy; cases hy; exact hs s rfl

/-- `check_dependencies_for` (`parse.rs:1552-1576`): when it accepts in recording mode, the owner marks keep their
literal support and every literal below the root has its support spelled. -/
theorem dep_for_literals {self self' : parse.Input} {root owner_id : U32} (hid : owner_id ≠ core.num.U32.MAX)
    (hrec : self.recording_deps = true) (hnt : NameTablesOK self.env) (hwf : InMemoryArenaWF self.t.scope.nodes)
    (hdc : DepClosed self) (hlit : LiteralAdmission self)
    (h : parse.Input.check_dependencies_for self root owner_id = Result.ok (.Ok (), self')) :
    LiteralAdmission self' ∧ ∀ nm, LiteralAt (arenaCell self.t.scope.nodes) root nm → Spelled self.env nm := by
  have hlc : LocalClosed self (arenaCell self.t.scope.nodes) self.dep_graph.owner ([]) := by
    unfold DepClosed at hdc
    simp only [hrec, ↓reduceIte] at hdc
    exact hdc.1
  obtain ⟨ht', he', -, hr', -, -, -⟩ := dep_for_ok hid hwf hlc h
  let nodes := arenaCell self.t.scope.nodes
  let M0 := Marked self.dep_graph.owner
  have hold : ∀ m nm, M0 m → LiteralAt nodes m nm → Spelled self.env nm := fun m nm hm hl =>
    hlit.memo m nm (by simp only [DepMarked, hrec, ↓reduceIte]; exact hm) hl
  -- the outcome: receipts at the end and the root marked or quiet
  suffices post : ForPending self.env nodes M0 self' ([]) ∧ (Marked self'.dep_graph.owner root ∨ QuietLeaf nodes root) by
    have lit' : LiteralAdmission self' := by
      refine ⟨fun hf nm mem => he' ▸ post.1.1 hf nm mem, fun r nm hm hl => ?_⟩
      have hm' : Marked self'.dep_graph.owner r := by
        simpa only [DepMarked, hr', hrec, ↓reduceIte] using hm
      rw [ht'] at hl
      exact he' ▸ post.1.memo hold hm' hl
    refine ⟨lit', fun nm hl => ?_⟩
    rcases post.2 with hm | hq
    · exact post.1.memo hold hm hl
    · exact absurd hl (hq.no_literal nm)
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
  have hrp' := owner_index hrp
  rw [U32.cast_Usize_val_eq] at hrp'
  obtain ⟨s1, hs1, hk⟩ := bind_eq_ok h
  have fast : ∀ (x : parse.Input), s1 = .inr (.Ok (), x) → x.string_package = self.string_package →
      (∀ u, Marked x.dep_graph.owner u ↔ Marked v u) → rp ≠ core.num.U32.MAX →
      ForPending self.env nodes M0 self' ([]) ∧ (Marked self'.dep_graph.owner root ∨ QuietLeaf nodes root) := by
    intro x he hf hm hne
    subst he
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
    exact ⟨⟨fun h' => hlit.cached (hf ▸ h'), fun u hu => .inl ((hmv u).mp ((hm u).mp hu))⟩,
      .inl ((hm root).mpr ⟨rp, hrp', hne⟩)⟩
  have slow : s1 = .inl () →
      ForPending self.env nodes M0 self' ([]) ∧ (Marked self'.dep_graph.owner root ∨ QuietLeaf nodes root) := by
    intro he
    subst he
    obtain ⟨⟨tk, v1⟩, -, hk⟩ := bind_eq_ok hk
    obtain ⟨todo1, htc, hk⟩ := bind_eq_ok hk
    have htc' : todo1.val = [] := by unfold alloc.vec.Vec.clear at htc; cases Result.ok_injective htc; rfl
    obtain ⟨todo2, htp, hk⟩ := bind_eq_ok hk
    have htp' : todo2.val = [root] := by rw [push_val htp, htc']; rfl
    obtain ⟨⟨result, self1, todo3⟩, hl, hk⟩ := bind_eq_ok hk
    obtain ⟨hres, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
    unfold parse.Input.check_dependencies_for_loop at hl
    exact dep_for_loop_literals owner_id _ hid self hnt M0 root todo2 _ hl hres hwf rfl rfl
      ⟨hlit.cached, fun u hu => .inl ((hmv u).mp hu)⟩ (.inr (.inl (by rw [htp']; exact List.mem_singleton_self _)))
  split at hs1
  · split at hs1
    · rename_i heq
      cases Result.ok_injective hs1
      exact fast _ rfl rfl (fun _ => Iff.rfl) (heq ▸ hid)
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
          exact fast _ (Result.ok_injective hs1).symm rfl (fun u => by rw [record_edge_owner hre]) hne
      · exact slow (Result.ok_injective hs1).symm
  · split at hs1
    · rename_i hne
      cases Result.ok_injective hs1
      exact fast _ rfl rfl (fun _ => Iff.rfl) (by simpa using hne)
    · exact slow (Result.ok_injective hs1).symm

end Layered.Check
