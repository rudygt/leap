import Layered.Check.QuotientDecls
import Layered.Check.ValidateAllDeps
import Layered.Check.DepForLiterals

/-!
# The Literals `validate_all` Checks (`inductive.rs:981-1000`)

`validate_all` runs the dependency walk over the type of every name of the block and over the right-hand side of
every rule of a recursor among them. The walk checks the literal support of every literal below each root, so the
roots' literals are spelled, and the marks keep their literal support.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `check_dependencies` (`parse.rs:1529-1545`) in either mode: the marks keep their literal support and every
literal below the root has its support spelled. -/
theorem dep_literals {self self' : parse.Input} {root : U32} (hnt : NameTablesOK self.env)
    (hwf : TermStoreWF self.t.scope) (hdc : DepClosed self) (hlit : LiteralAdmission self)
    (h : parse.Input.check_dependencies self root = Result.ok (.Ok (), self')) :
    LiteralAdmission self' ∧ ∀ nm, LiteralAt (termCell self.t.scope) root nm → Spelled self.env nm := by
  cases hr : self.recording_deps with
  | false =>
    obtain ⟨-, kept, rootLiterals⟩ := plain_dependencies_literals hr hnt hwf hdc hlit h
    exact ⟨kept, rootLiterals⟩
  | true =>
    unfold parse.Input.check_dependencies at h
    simp only [hr, ↓reduceIte] at h
    obtain ⟨marked, hmarked, h⟩ := bind_eq_ok h
    cases marked with
    | false => exact dep_mono_literals hr hnt hwf hdc hlit h
    | true =>
      cases Result.ok_injective h
      have rootMarked : DepMarked self root := by
        simpa only [DepMarked, hr, ↓reduceIte] using (deps_ok_iff hmarked).mp rfl
      exact ⟨hlit, fun nm encountered => hlit.memo root nm rootMarked encountered⟩

/-- `validate_all`'s walk over a recursor's rules (`inductive.rs:988-992`): every rule right-hand side has the
support of its literals spelled. -/
theorem validate_rules_lits {n0 : U32} {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (input : parse.Input) res,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o =
        Result.ok res → ∀ inp', res = Sum.inl inp' → TermStoreWF input.t.scope → NameTablesOK input.env →
        DepClosed input → LiteralAdmission input →
        DepClosed inp' ∧ LiteralAdmission inp' ∧ inp'.t = input.t ∧ inp'.env = input.env ∧
        inp'.views = input.views ∧
        ∀ r ∈ sliceRest iter, ∀ nm, LiteralAt (termCell input.t.scope) r.rhs nm → Spelled input.env nm := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input res h inp' hres hwf hnt hdc hlit
  obtain ⟨⟨o1, iter2⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o1 with
  | none =>
    cases Result.ok_injective h1
    cases hres
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho.symm
    exact ⟨hdc, hlit, rfl, rfl, rfl, by rw [hnil]; intro r hr; cases hr⟩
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
      obtain ⟨hlit1, hroot⟩ := dep_literals hnt hwf hdc hlit hcd
      obtain ⟨hdc', hlit', ht', he', hv', hall⟩ :=
        ih iter2 input1 res h2 inp' hres (by rw [h1t]; exact hwf) (by rw [h1e]; exact hnt) hdc1 hlit1
      refine ⟨hdc', hlit', ht'.trans h1t, he'.trans h1e, hv'.trans h1v, fun r hr nm hl => ?_⟩
      rw [hcons] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hroot nm hl
      · rw [← h1e]
        exact hall r hr nm (by rw [h1t]; exact hl)

/-- `inductive::validate_all`'s loop (`inductive.rs:981-1000`): the type of every name it revisits, and every rule
right-hand side of a recursor among them, has the support of its literals spelled, and the marks keep their literal
support. -/
theorem validate_all_loop_lits (hbv : BuiltinsValidateFrame) {rows : U32 → Option env.Decl} :
    ∀ (it : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (inp : parse.Input) res,
      inductive.validate_all_loop0 it inp = Result.ok res → res.1 = .Ok () →
      EnvRows inp.env rows → StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      NameTablesOK inp.env → DepClosed inp → LiteralAdmission inp →
      LiteralAdmission res.2 ∧
      ∀ n ∈ it.remaining, ∀ d, rows n = some d →
        (∀ nm, LiteralAt (termCell inp.t.scope) d.ty nm → Spelled inp.env nm) ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ lnm,
          LiteralAt (termCell inp.t.scope) r.rhs lnm → Spelled inp.env lnm := by
  partial_induct inductive.validate_all_loop0
  intro loop ih it inp res h hok hrows hsok hlw hinst hnt hdc hlit
  obtain ⟨⟨o, it1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next at hnext
  split at hnext
  · rename_i hrem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact ⟨hlit, fun n hn => by simp [hrem] at hn⟩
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
  obtain ⟨h1t, h1e, h1v, -, hdc1, -, -⟩ := dep_ok hsok.terms.store hdc hdep
  obtain ⟨hlit1, hroot1⟩ := dep_literals hnt hsok.terms.store hdc hlit hdep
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
  have hsk' : ∀ p, sk = Sum.inl p → DepClosed p.1 ∧ LiteralAdmission p.1 ∧ p.1.t = inp.t ∧ p.1.env = inp.env ∧
      p.1.views = inp.views ∧ p.2 = ⟨xs⟩ ∧
      ∀ np ni nm nmin rules k ind, val.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ lnm,
        LiteralAt (termCell inp.t.scope) r.rhs lnm → Spelled inp.env lnm := by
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
        obtain ⟨hdc2, hlit2, ht2, he2, hv2, hall⟩ :=
          validate_rules_lits _ _ _ hs1 _ rfl (by rw [h1t]; exact hsok.terms.store) (by rw [h1e]; exact hnt)
            hdc1 hlit1
        refine ⟨hdc2, hlit2, ht2.trans h1t, he2.trans h1e, hv2.trans h1v, rfl,
          fun np ni nm nmin rules' k ind hk' r hr lnm hl => ?_⟩
        rw [hk] at hk'
        cases hk'
        rw [← h1e]
        exact hall r (by simp only [sliceRest, List.drop_zero]; exact hr) lnm (by rw [h1t]; exact hl)
      · cases Result.ok_injective hsk
    · rename_i hne
      cases Result.ok_injective hsk
      exact ⟨hdc1, hlit1, h1t, h1e, h1v, rfl, fun np ni nm nmin rules k ind hk' => absurd hk' (hne _ _ _ _ _ _ _)⟩
  split at h
  · rename_i p
    obtain ⟨input2, iter2⟩ := p
    obtain ⟨hdc2, hlit2, ht2, he2, hv2, hiter, hrules⟩ := hsk' _ rfl
    subst hiter
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨ctx3, _, h⟩ := bind_eq_ok h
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
    obtain ⟨hlitR, hrest⟩ :=
      ih _ _ _ h hok (show EnvRows input2.env rows by rw [he2]; exact hrows) hok3 hlw3 hinst3
        (by rw [he2]; exact hnt) hdc3
        (LiteralAdmission.grow_cells hsok2 hdc2 hlit2 hxN3 (fun _ hu => hu) rfl (fun _ _ sp => sp))
    have hx' : TermArenasExtend inp.t.scope t2.scope := by rw [← ht2]; exact hxN3
    refine ⟨hlitR, ?_⟩
    intro n hn d hd
    simp only [hrem, List.mem_cons] at hn
    rcases hn with rfl | hn
    · rw [hrx] at hd
      cases hd
      exact ⟨hroot1, hrules⟩
    · obtain ⟨a1, a2⟩ := hrest n hn d hd
      have hlm : ∀ {root : U32} {lnm : Lean.Name}, LiteralAt (termCell inp.t.scope) root lnm →
          LiteralAt (termCell t2.scope) root lnm := by
        intro root lnm ⟨e, below, needs⟩
        refine ⟨e, ?_, ?_⟩
        · clear needs
          induction below with
          | root => exact .root
          | child _ cell mem ih => exact .child ih (hx'.cells _ _ cell) mem
        · rcases needs with ⟨⟨k, cell⟩, mem⟩ | ⟨⟨s, cell⟩, mem⟩
          · exact .inl ⟨⟨k, hx'.cells _ _ cell⟩, mem⟩
          · exact .inr ⟨⟨s, hx'.cells _ _ cell⟩, mem⟩
      have he' : ({ input2 with t := t2 } : parse.Input).env = inp.env := he2
      exact ⟨fun lnm hl => he' ▸ a1 lnm (hlm hl),
        fun np ni nm nmin rules k ind hk r hr lnm hl => he' ▸ a2 np ni nm nmin rules k ind hk r hr lnm (hlm hl)⟩
  · cases Result.ok_injective h
    exact absurd hok (hskr _ rfl)

/-- `inductive::validate_all` (`inductive.rs:981-1000`): the type of every name of `used`, and every rule right-hand
side of a recursor among them, has the support of its literals spelled, and the marks keep their literal support. -/
theorem validate_all_lits (hbv : BuiltinsValidateFrame) {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : inductive.validate_all inp used = Result.ok (.Ok (), inp')) (hrows : EnvRows inp.env rows)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hnt : NameTablesOK inp.env) (hdc : DepClosed inp) (hlit : LiteralAdmission inp) :
    LiteralAdmission inp' ∧ ∀ n, SetMem used n → ∀ d, rows n = some d →
      (∀ nm, LiteralAt (termCell inp.t.scope) d.ty nm → Spelled inp.env nm) ∧
      ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ lnm,
        LiteralAt (termCell inp.t.scope) r.rhs lnm → Spelled inp.env lnm := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  obtain ⟨hlit', hall⟩ := validate_all_loop_lits hbv _ _ _ h rfl hrows hok hlw hinst hnt hdc hlit
  exact ⟨hlit', fun n hn => hall n ((KernelModel.setOrder_perm used).mem_iff.mpr hn)⟩

end Layered.Check
