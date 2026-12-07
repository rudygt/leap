import Layered.Check.ValidateAllMarks
import Layered.Check.CheckBlock

/-!
# Closed Declarations across an Inductive Block

`check_block` ends with `validate_all`, which walks the type of every name of the block and the right-hand side of
every rule of its recursors. The walk leaves each root marked, and a marked root names only declared constants (the
marks are closed) and has its literals' support spelled (the marks' literal support). With the block's metadata
naming its own rows, and the earlier rows kept, the declarations stay closed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A marked root of closed marks names only declared constants. -/
theorem RootMarked.consts {b : parse.Input} {r : U32} (hdc : DepClosed b) (h : RootMarked b r) {n : U32}
    (hn : ConstReach (arenaCell b.t.scope.nodes) r n) : Declared b n := by
  rcases h with hm | ⟨x, hx, hch, -, -, hk⟩
  · unfold DepClosed at hdc
    unfold DepMarked at hm
    cases hr : b.recording_deps
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hdc hm
      exact hdc.reach hn hm
    · simp only [hr, ↓reduceIte] at hdc hm
      exact hdc.1.reach hn hm
  · exfalso
    cases hn with
    | here hx' hn' =>
      rw [hx] at hx'; cases hx'
      rw [hk] at hn'; cases hn'
    | child hx' hc _ =>
      rw [hx] at hx'; cases hx'
      rw [hch] at hc; cases hc

/-- A marked root has its literals' support spelled. -/
theorem RootMarked.literals {b : parse.Input} {r : U32} (hlit : LiteralAdmission b) (h : RootMarked b r)
    {nm : Lean.Name} (hl : LiteralAt (arenaCell b.t.scope.nodes) r nm) : Spelled b.env nm := by
  rcases h with hm | hq
  · exact hlit.memo r nm hm hl
  · exact absurd hl (hq.no_literal nm)

/-- `install_inductive_metadata` and `validate_all` (`inductive.rs:795-797`): every name of `used` with a row has
its type and its rules' right-hand sides marked or quiet leaves, and every mark stays. -/
theorem block_tail_marks (hbv : BuiltinsValidateFrame) {inX input5 out : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {res : U32}
    {ils : alloc.vec.Vec U32} {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hinst : inductive.install_inductive_metadata inX (alloc.vec.Vec.deref inds) recursive reflexive nested res
      (alloc.vec.Vec.deref ils) = Result.ok input5)
    (hval : inductive.validate_all input5 used = Result.ok (.Ok (), out)) {R : U32 → Option env.Decl}
    (hokR : StoreOK inX.t.u.levels inX.t.scope) (hlwR : LevelArenaWF inX.t.u.levels) (hinstR : InstOK inX.t)
    (hER : EnvOK inX.t inX.env synthetic.Context.LIVE R) (hres' : res.val < arenaLen inX.t.u.levels)
    (hfsR : ∀ i ∈ inds.val, DeclFacts inX.t inX.env i.d) (hdc4 : DepClosed inX) :
    ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
      EnvRows out.env (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
      ∀ n, SetMem used n → ∀ d,
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n = some d →
        RootMarked out d.ty ∧ ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ r ∈ rules.val, RootMarked out r.rhs := by
  obtain ⟨hinp5, -, -, -, -, ds, hds, hE5⟩ := install_inductive_metadata_ok hinst hER hres'
    (fun i hi => hfsR i (by rw [vec_deref_val] at hi; exact hi))
  rw [vec_deref_val, vec_deref_val] at hds
  have ht5 : input5.t = inX.t := by rw [hinp5]
  have hdc5 : DepClosed input5 :=
    DepClosed.grow hdc4 hokR (by rw [ht5]; exact ArenaExtends.refl _)
      (fun n hn => declared_of_rows hE5.table (by rw [hinp5]) hn (foldl_update_isSome _ _ _ (declared_rows hER.table hn)))
      (by rw [hinp5]) (by rw [hinp5]) (by rw [hinp5])
  obtain ⟨-, -, hall⟩ := validate_all_marks hbv hval hE5.table (by rw [ht5]; exact hokR) (by rw [ht5]; exact hlwR)
    (by rw [ht5]; exact hinstR) hdc5
  obtain ⟨hev6, -⟩ := validate_all_safe hval hE5.table hE5.namesWF
  exact ⟨ds, hds, hev6 ▸ hE5.table, hall⟩

/-- Rows that keep the earlier rows, whose new rows are closed in the final store and environment, over spellings that
stay, keep the declarations closed: the earlier rows through the store's growth (their roots are closed terms of the
earlier store), the new rows by their own closure. -/
theorem DeclsClosed.of_rows {t0 t : term.Terms} {ev0 ev : env.Environment} {ctx : synthetic.Context}
    {rows R : U32 → Option env.Decl} (hdc : DeclsClosed t0 ev0) (henv0 : EnvOK t0 ev0 ctx rows)
    (hx : ArenaExtends t0.scope.nodes t.scope.nodes) (hrows : EnvRows ev R)
    (hkeep : ∀ n d, rows n = some d → R n = some d)
    (hspell : ∀ nm ∈ strLitNames, Spelled ev0 nm → Spelled ev nm)
    (hnew : ∀ n d, R n = some d → rows n = none →
      (d.«partial» = true → plainKind d.kind) ∧ (∀ m ∈ declMeta d, ∃ x, R m = some x) ∧
      ∀ root ∈ declRoots d, (∀ c, ConstReach (arenaCell t.scope.nodes) root c → ∃ x, R c = some x) ∧
        ∀ nm, LiteralAt (arenaCell t.scope.nodes) root nm → Spelled ev nm) :
    DeclsClosed t ev := by
  have hg := hdc.grow henv0 hx
  have src {m d} (hit : lookupDeclInMap ev.decls m = Result.ok (some d)) :
      R m = some d ∧ (rows m = some d ∨ rows m = none) := by
    have hR := Result.ok_injective ((hrows.map m).symm.trans hit)
    refine ⟨hR, ?_⟩
    cases hr : rows m with
    | none => exact .inr rfl
    | some d' => exact .inl (by rw [← Option.some.inj ((hkeep m d' hr).symm.trans hR)])
  have old {m d} (hr : rows m = some d) : lookupDeclInMap ev0.decls m = Result.ok (some d) := by
    rw [henv0.table.map]; exact congrArg _ hr
  have lift {n} : (∃ d', lookupDeclInMap ev0.decls n = Result.ok (some d')) →
      ∃ d', lookupDeclInMap ev.decls n = Result.ok (some d') := by
    rintro ⟨d', hd'⟩
    have hr := Result.ok_injective ((henv0.table.map n).symm.trans hd')
    exact ⟨d', by rw [hrows.map]; exact congrArg _ (hkeep n d' hr)⟩
  have liftR {n} : (∃ x, R n = some x) → ∃ d', lookupDeclInMap ev.decls n = Result.ok (some d') := by
    rintro ⟨x, hx'⟩
    exact ⟨x, by rw [hrows.map]; exact congrArg _ hx'⟩
  have spellN {nm} (hnm : nm ∈ natLitNames) : Spelled ev0 nm → Spelled ev nm :=
    hspell nm (natLit_strLit _ hnm)
  constructor
  · intro n d hit hp
    obtain ⟨hR, hr | hr⟩ := src hit
    · exact hg.partialShape n d (old hr) hp
    · exact (hnew n d hR hr).1 hp
  · intro m d hit root mem c reach
    obtain ⟨hR, hr | hr⟩ := src hit
    · exact lift (hg.consts m d (old hr) root mem c reach)
    · exact liftR (((hnew m d hR hr).2.2 root mem).1 c reach)
  · intro m d hit c mem
    obtain ⟨hR, hr | hr⟩ := src hit
    · exact lift (hg.blockMeta m d (old hr) c mem)
    · exact liftR ((hnew m d hR hr).2.1 c mem)
  · intro m d hit root mem e k below cell nm hm
    obtain ⟨hR, hr | hr⟩ := src hit
    · exact spellN hm (hg.nat m d (old hr) root mem e k below cell nm hm)
    · exact ((hnew m d hR hr).2.2 root mem).2 nm ⟨e, below, .inl ⟨⟨k, cell⟩, hm⟩⟩
  · intro m d hit root mem e s below cell nm hm
    obtain ⟨hR, hr | hr⟩ := src hit
    · exact hspell nm hm (hg.str m d (old hr) root mem e s below cell nm hm)
    · exact ((hnew m d hR hr).2.2 root mem).2 nm ⟨e, below, .inr ⟨⟨s, cell⟩, hm⟩⟩

/-- `generate_nested` (`inductive.rs:3069-3119`) on acceptance on the generated route, from the facts
`check_block_generated_ok` gives at its input: every row it adds is a member or a generated declaration, is neither
partial nor a definition, and its metadata names members or generated declarations; and its output satisfies what
`generate_inner_ok` gives on the route without nesting, read at the generation's output, with the types' facts. A named
obligation, taken as a hypothesis. -/
def GenerateNestedOK : Prop :=
  NestedPassFrame → RecursorNamesAuthFrame → BuiltinsValidateFrame → AuthorizedMono → ComputationRulesFrame →
  VerifierFrame →
  ∀ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (input3 out4 : parse.Input)
    (recnames : alloc.vec.Vec U32) (v : alloc.vec.Vec env.Decl × Bool × Bool × Usize × U32 × alloc.vec.Vec U32)
    (rows : U32 → Option env.Decl) (kn : nbe.Known) (G : Ghost),
    StoreOK input3.t.u.levels input3.t.scope → LevelArenaWF input3.t.u.levels → InstOK input3.t →
    EnvOK input3.t input3.env synthetic.Context.LIVE rows → NameTablesOK input3.env →
    nbe.Known.new input3.env synthetic.Context.LIVE = Result.ok kn →
    CachedContextOK input3 → input3.context_reset = false →
    input3.context_source = (input3.env.synthetic_installs, input3.views.current, input3.views.generation) →
    input3.env.name_map.flat = none → input3.views.current = none →
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      input3.views.local = Result.ok 0#usize →
    HolderOK input3.t input3.env input3.checks.verdict_known input3.checks.native →
    HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2 →
    StoreInv (staticWorld input3.t input3.env input3.context input3.context.known) G input3.checks input3.env →
    DeclsClosed input3.t input3.env →
    (∀ x ∈ inds.val, x.d.ty.val < arenaLen input3.t.scope.nodes ∧ DeclFacts input3.t input3.env x.d) →
    (∀ c ∈ ctors.val, c.d.ty.val < arenaLen input3.t.scope.nodes ∧ DeclFacts input3.t input3.env c.d ∧
      c.fields.val ≤ 2 ^ 32) →
    (∀ c ∈ ctors.val, ∀ x ∈ inds.val, c.d.unsafe_ = x.d.unsafe_) → inds.val ≠ ([]) →
    inds.val.length ≤ recnames.val.length → (∀ rn ∈ recnames.val, RecGood input3.env rn) →
    (∀ n ∈ blockNames inds.val ctors.val ([]), env.Environment.taken input3.env n = Result.ok false) →
    (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧
      rn ∉ blockNames inds.val ctors.val ([])) →
    (∀ x ∈ inds.val, x.d.«partial» = false) → (∀ c ∈ ctors.val, c.d.«partial» = false) →
    (∀ x ∈ inds.val, ∀ n ∈ x.ctors.val, ∃ c ∈ ctors.val, c.d.name = n) →
    (∀ c ∈ ctors.val, ∃ x ∈ inds.val, x.d.name = c.induct) →
    inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      (alloc.vec.Vec.deref recnames) .Generated = Result.ok (.Ok v, out4) →
    (∀ (rowsI R : U32 → Option env.Decl), EnvRows input3.env rowsI → EnvRows out4.env R →
      ∀ n d, R n = some d → rowsI n = none →
        (n ∈ blockNames inds.val ctors.val ([]) ∨ n ∈ v.1.val.map (·.name)) ∧ d.«partial» = false ∧
        (∀ val hints, d.kind ≠ .Definition val hints) ∧
        ∀ m ∈ declMeta d, m ∈ blockNames inds.val ctors.val ([]) ∨ m ∈ v.1.val.map (·.name)) ∧
    StoreOK out4.t.u.levels out4.t.scope ∧ LevelArenaWF out4.t.u.levels ∧ InstOK out4.t ∧
      v.2.2.2.2.1.val < arenaLen out4.t.u.levels ∧
      ArenaExtends input3.t.scope.nodes out4.t.scope.nodes ∧ ArenaExtends input3.t.u.levels out4.t.u.levels ∧
      ArenaExtends input3.env.names out4.env.names ∧ NameTablesOK out4.env ∧
      nbe.Known.new out4.env synthetic.Context.LIVE = nbe.Known.new input3.env synthetic.Context.LIVE ∧
      (∀ W', NativeOK W' ⟨out4.checks, out4.env⟩ → StoreInv W' Ghost.init out4.checks out4.env) ∧
      HolderOK out4.t out4.env out4.checks.verdict_known out4.checks.native ∧
      (∀ x ∈ inds.val, DeclFacts out4.t out4.env x.d) ∧
      ∃ R, EnvOK out4.t out4.env synthetic.Context.LIVE R ∧ ∀ n d, rows n = some d → R n = some d

theorem forall₂_mem_in {α β : Type} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, P a b
  | _, _, .nil, _, hb => by cases hb
  | _, _, .cons h t, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, hp⟩ := forall₂_mem_in t b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hp⟩

theorem foldl_update_cases {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (ds : List α) {R : U32 → Option env.Decl} {n : U32} {d : env.Decl},
      ds.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (key x) (some (val x))) R n = some d →
      (∃ x ∈ ds, key x = n ∧ val x = d) ∨ R n = some d := by
  intro ds
  induction ds with
  | nil => intro R n d h; exact .inr h
  | cons x xs ih =>
    intro R n d h
    rcases ih h with ⟨y, hy, hk, hv⟩ | hR
    · exact .inl ⟨y, List.mem_cons_of_mem _ hy, hk, hv⟩
    · beta_reduce at hR
      by_cases hn : n = key x
      · subst hn
        simp only [Function.update_self, Option.some.injEq] at hR
        exact .inl ⟨x, List.mem_cons_self, rfl, hR⟩
      · rw [Function.update_of_ne hn] at hR
        exact .inr hR

theorem foldl_update_keep {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (ds : List α) {R : U32 → Option env.Decl} {n : U32}, (∀ x ∈ ds, key x ≠ n) →
      ds.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (key x) (some (val x))) R n = R n := by
  intro ds
  induction ds with
  | nil => intro R n _; rfl
  | cons x xs ih =>
    intro R n hk
    rw [List.foldl_cons, ih (fun y hy => hk y (List.mem_cons_of_mem _ hy))]
    exact Function.update_of_ne (fun h => hk x List.mem_cons_self h.symm) _ _

/-- The tail of `check_block` (`install_inductive_metadata`, `validate_all`) keeps the declarations closed: the earlier
rows grow with the store; a member's metadata row and every row the block adds is walked by `validate_all`, so its
constants are declared and its literals spelled through the marks, and its metadata names rows of the block. -/
theorem block_tail_declsClosed (hbv : BuiltinsValidateFrame) {input out4 input5 out : parse.Input}
    {ctx : synthetic.Context} {rows R : U32 → Option env.Decl}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {decls : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {nested : Usize} {res : U32} {ils : alloc.vec.Vec U32}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hdc : DeclsClosed input.t input.env) (henv : EnvOK input.t input.env ctx rows)
    (hinst : inductive.install_inductive_metadata out4 (alloc.vec.Vec.deref inds) recursive reflexive nested res
      (alloc.vec.Vec.deref ils) = Result.ok input5)
    (hval : inductive.validate_all input5 used = Result.ok (.Ok (), out))
    (hused : ∀ n, n ∈ blockNames inds.val ctors.val ([]) ∨ n ∈ decls.val.map (·.name) → SetMem used n)
    (hokR : StoreOK out4.t.u.levels out4.t.scope) (hlwR : LevelArenaWF out4.t.u.levels) (hinstR : InstOK out4.t)
    (hER : EnvOK out4.t out4.env synthetic.Context.LIVE R) (hres : res.val < arenaLen out4.t.u.levels)
    (hfsR : ∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d) (hdc4 : DepClosed out4)
    (hdepOut : DepClosed out) (hlitOut : LiteralAdmission out)
    (hkeep : ∀ n d, rows n = some d → R n = some d)
    (hfreshB : ∀ n ∈ blockNames inds.val ctors.val ([]), rows n = none)
    (hnew : ∀ n d, R n = some d → rows n = none →
      (n ∈ blockNames inds.val ctors.val ([]) ∨ n ∈ decls.val.map (·.name)) ∧ d.«partial» = false ∧
      (∀ val hints, d.kind ≠ .Definition val hints) ∧
      ∀ m ∈ declMeta d, m ∈ blockNames inds.val ctors.val ([]) ∨ m ∈ decls.val.map (·.name))
    (hindMeta : ∀ i ∈ inds.val, i.d.«partial» = false ∧ (∀ n ∈ i.ctors.val, n ∈ blockNames inds.val ctors.val ([])) ∧
      ∀ n ∈ i.all.val, n ∈ blockNames inds.val ctors.val ([]))
    (hx : ArenaExtends input.t.scope.nodes out.t.scope.nodes)
    (hspell : ∀ nm ∈ strLitNames, Spelled input.env nm → Spelled out.env nm) :
    DeclsClosed out.t out.env := by
  obtain ⟨ds, hds, hrowsOut, hmarks⟩ := block_tail_marks hbv hinst hval hokR hlwR hinstR hER hres hfsR hdc4
  obtain ⟨ds', -, -, -, -, -, -, -, -, -, -, -, -, hE', -, hcov⟩ :=
    block_tail_ok hbv hinst hval R hokR hlwR hinstR hER hres hfsR
  let R' := ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R
  have same : ∀ n, ds'.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R n =
      R' n := fun n => Result.ok_injective ((hE'.table.map n).symm.trans (hrowsOut.map n))
  have covered : ∀ n, n ∈ blockNames inds.val ctors.val ([]) ∨ n ∈ decls.val.map (·.name) → ∃ x, R' n = some x := by
    intro n hn
    obtain ⟨d, hd, -⟩ := hcov n (hused n hn)
    exact ⟨d, (same n).symm.trans hd⟩
  have declaredR : ∀ c, Declared out c → ∃ x, R' c = some x := fun c hc => declared_rows hrowsOut hc
  -- the members' names are block names
  have indName : ∀ i ∈ inds.val, i.d.name ∈ blockNames inds.val ctors.val ([]) := fun i hi => by
    simp only [blockNames, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨i, hi, rfl⟩)
  have rootsOf : ∀ n d, R' n = some d → n ∈ blockNames inds.val ctors.val ([]) ∨ n ∈ decls.val.map (·.name) →
      (∀ val hints, d.kind ≠ .Definition val hints) →
      ∀ root ∈ declRoots d, (∀ c, ConstReach (arenaCell out.t.scope.nodes) root c → ∃ x, R' c = some x) ∧
        ∀ nm, LiteralAt (arenaCell out.t.scope.nodes) root nm → Spelled out.env nm := by
    intro n d hd hn hnodef root mem
    obtain ⟨mty, mrules⟩ := hmarks n (hused n hn) d hd
    have hm : RootMarked out root := by
      unfold declRoots at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact mty
      · cases hk : d.kind with
        | Definition val hints => exact absurd hk (hnodef val hints)
        | Recursor np ni nm nmin rules k ind =>
          rw [hk] at mem
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
          exact mrules np ni nm nmin rules k ind hk r hr
        | _ => rw [hk] at mem; cases mem
    exact ⟨fun c hc => declaredR c (hm.consts hdepOut hc), fun nm hl => hm.literals hlitOut hl⟩
  refine DeclsClosed.of_rows hdc henv hx hrowsOut (fun n d hd => ?_) hspell (fun n d hR' hrn => ?_)
  · have hne : ∀ x ∈ ds, x.name ≠ n := by
      intro x hx hxn
      obtain ⟨ik, hik, ident, rfl⟩ := forall₂_mem_in hds x hx
      have hi : ik.1 ∈ inds.val := (List.of_mem_zip hik).1
      rw [hfreshB _ (by simpa [← hxn] using indName ik.1 hi)] at hd
      cases hd
    exact (foldl_update_keep (·.name) id ds (R := R) hne).trans (hkeep n d hd)
  · rcases foldl_update_cases (·.name) id ds (R := R) hR' with ⟨x, hx, hxn, hxd⟩ | hRn
    · simp only [id] at hxd
      subst hxd
      obtain ⟨ik, hik, ident, rfl⟩ := forall₂_mem_in hds x hx
      have hi : ik.1 ∈ inds.val := (List.of_mem_zip hik).1
      obtain ⟨hp, hctors, hall⟩ := hindMeta ik.1 hi
      refine ⟨fun h => (by rw [hp] at h; cases h), fun m hm => ?_, ?_⟩
      · simp only [declMeta, List.mem_append] at hm
        rcases hm with hm | hm
        · exact covered m (.inl (hctors m hm))
        · exact covered m (.inl (hall m hm))
      · exact rootsOf n _ hR' (.inl (by rw [← hxn]; exact indName ik.1 hi)) (fun _ _ h => by cases h)
    · obtain ⟨hname, hp, hnodef, hmeta⟩ := hnew n d hRn hrn
      exact ⟨fun h => (by rw [hp] at h; cases h), fun m hm => covered m (hmeta m hm), rootsOf n d hR' hname hnodef⟩

end Layered.Check
