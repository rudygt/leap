import Layered.Check.RawReaders
import Layered.Check.NdjsonFootprint
import Layered.Check.DeclInsertDeps
import Layered.Check.DepForLiterals
import Layered.Check.InstallUninterpreted
import Layered.Check.CommitRewind
import Layered.Check.NdjsonInstall
import Layered.Check.FlushFields
import Layered.Session.Declare
import LeapRefinement.Models.Host
import LeapRefinement.Host.DiagnosticMapErr

/-!
# Closed Declarations across `install` (`parse.rs:1121-1239`)

`install` admits a row only after walking its type and its value: the dependency walk of a safe row checks every
constant and literal below each root against the marks, and the structural walk of an unsafe or partial row checks
them without marks, letting a definition's body name the row itself. So the installed row's constants are declared
once it is inserted and its literals' support names are spelled; every older row keeps its declarations and
spellings, and the marks stay closed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Models
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### The structural walk (`check_uninterpreted_expr`, `parse.rs:1375-1457`) -/

/-- What the structural walk checks of a node it pops: each constant is declared or a member of the scope, and the
literal support is spelled. -/
abbrev UninterpGood (inp : parse.Input) (scope : List (U32 × Usize)) (x : expr_ast.Node) : Prop :=
  (∀ n ∈ nodeConsts x, Declared inp n ∨ ∃ p ∈ scope, p.1 = n) ∧ LitSpelled inp.env x

/-- Every visited node is a checked node whose children are visited or pending. -/
def UClosed (inp : parse.Input) (scope : List (U32 × Usize))
    (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) (todo : List U32) :
    Prop :=
  ∀ u, hashSetMem seen u → ∃ x, termCell inp.t.scope u.val = some x ∧ UninterpGood inp scope x ∧
    ∀ c ∈ nodeChildren x, hashSetMem seen c ∨ c ∈ todo

abbrev USeen := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

theorem useen_insert {seen seen1 : USeen} {e : U32} {b : Bool}
    (h : std.collections.hash.set.HashSet.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher seen e = Result.ok (b, seen1)) :
    (b = false → hashSetMem seen e) ∧ ∀ u, hashSetMem seen1 u ↔ u = e ∨ hashSetMem seen u := by
  obtain ⟨hfr, hmem, hother⟩ := hashSet_insert_spec _ _ _ eqSpec_u32 _ _ _ _ h
  refine ⟨fun hb => ?_, fun u => ?_⟩
  · subst hb
    unfold hashSetMem
    cases hl : (seen.map.contents.lookup e) with
    | none => rw [hl] at hfr; cases hfr
    | some _ => rfl
  · by_cases hu : u = e
    · subst hu; exact ⟨fun _ => .inl rfl, fun _ => hmem⟩
    · rw [hother u hu]; exact ⟨.inr, fun h => h.resolve_left hu⟩

/-- Popping a visited node keeps the walk closed. -/
theorem uclosed_skip {inp : parse.Input} {scope : List (U32 × Usize)} {seen seen1 : USeen} {tail : List U32}
    {e root : U32} (hcl : UClosed inp scope seen (tail ++ [e])) (he : hashSetMem seen e)
    (hmem : ∀ u, hashSetMem seen1 u ↔ u = e ∨ hashSetMem seen u)
    (hroot : hashSetMem seen root ∨ root ∈ tail ++ [e]) :
    UClosed inp scope seen1 tail ∧ (hashSetMem seen1 root ∨ root ∈ tail) := by
  have back : ∀ u, hashSetMem seen1 u → hashSetMem seen u := fun u hu =>
    ((hmem u).mp hu).elim (fun h => h ▸ he) id
  have fwd : ∀ u, hashSetMem seen u → hashSetMem seen1 u := fun u hu => (hmem u).mpr (.inr hu)
  have step : ∀ c, hashSetMem seen c ∨ c ∈ tail ++ [e] → hashSetMem seen1 c ∨ c ∈ tail := by
    intro c hc
    rcases hc with hc | hc
    · exact .inl (fwd c hc)
    · rcases List.mem_append.mp hc with hc | hc
      · exact .inr hc
      · rw [List.mem_singleton.mp hc]; exact .inl (fwd e he)
  refine ⟨fun u hu => ?_, step root hroot⟩
  obtain ⟨x, hx, hg, hch⟩ := hcl u (back u hu)
  exact ⟨x, hx, hg, fun c hc => step c (hch c hc)⟩

/-- Checking a fresh node and pushing its children keeps the walk closed. -/
theorem uclosed_fresh {inp : parse.Input} {scope : List (U32 × Usize)} {seen seen1 : USeen} {tail todo' : List U32}
    {e root : U32} {x : expr_ast.Node} (hcl : UClosed inp scope seen (tail ++ [e]))
    (hmem : ∀ u, hashSetMem seen1 u ↔ u = e ∨ hashSetMem seen u)
    (hx : termCell inp.t.scope e.val = some x) (hg : UninterpGood inp scope x)
    (htail : ∀ c ∈ tail, c ∈ todo') (hch : ∀ c ∈ nodeChildren x, c ∈ todo')
    (hroot : hashSetMem seen root ∨ root ∈ tail ++ [e]) :
    UClosed inp scope seen1 todo' ∧ (hashSetMem seen1 root ∨ root ∈ todo') := by
  have fwd : ∀ u, hashSetMem seen u → hashSetMem seen1 u := fun u hu => (hmem u).mpr (.inr hu)
  have step : ∀ c, hashSetMem seen c ∨ c ∈ tail ++ [e] → hashSetMem seen1 c ∨ c ∈ todo' := by
    intro c hc
    rcases hc with hc | hc
    · exact .inl (fwd c hc)
    · rcases List.mem_append.mp hc with hc | hc
      · exact .inr (htail c hc)
      · rw [List.mem_singleton.mp hc]; exact .inl ((hmem e).mpr (.inl rfl))
  refine ⟨fun u hu => ?_, step root hroot⟩
  rcases (hmem u).mp hu with rfl | hu
  · exact ⟨x, hx, hg, fun c hc => .inr (hch c hc)⟩
  · obtain ⟨y, hy, hg', hch'⟩ := hcl u hu
    exact ⟨y, hy, hg', fun c hc => step c (hch' c hc)⟩

/-- A closed walk with nothing pending: every constant below a visited node is declared or in scope. -/
theorem UClosed.reach {inp : parse.Input} {scope : List (U32 × Usize)} {seen : USeen}
    (h : UClosed inp scope seen ([])) {u n : U32} (hr : ConstReach (termCell inp.t.scope) u n) :
    hashSetMem seen u → Declared inp n ∨ ∃ p ∈ scope, p.1 = n := by
  induction hr with
  | here hx hn =>
    intro hm
    obtain ⟨x, hx', hg, -⟩ := h _ hm
    rw [hx] at hx'; cases hx'
    exact hg.1 _ hn
  | child hx hc _ ih =>
    intro hm
    obtain ⟨x, hx', -, hch⟩ := h _ hm
    rw [hx] at hx'; cases hx'
    exact ih ((hch _ hc).resolve_right List.not_mem_nil)

/-- A closed walk with nothing pending: every literal below a visited node has its support spelled. -/
theorem UClosed.literal {inp : parse.Input} {scope : List (U32 × Usize)} {seen : USeen}
    (h : UClosed inp scope seen ([])) {u : U32} (hm : hashSetMem seen u) {nm : Lean.Name}
    (hl : LiteralAt (termCell inp.t.scope) u nm) : Spelled inp.env nm := by
  obtain ⟨e, below, needs⟩ := hl
  have hit : hashSetMem seen e := by
    clear needs
    induction below with
    | root => exact hm
    | child _ cell mem ih =>
      obtain ⟨x, hx, -, hch⟩ := h _ ih
      rw [cell] at hx; cases hx
      exact (hch _ mem).resolve_right List.not_mem_nil
  obtain ⟨x, hx, hg, -⟩ := h _ hit
  rcases needs with ⟨⟨k, cell⟩, mem⟩ | ⟨⟨s, cell⟩, mem⟩
  · rw [cell] at hx; cases hx; exact hg.2 nm mem
  · rw [cell] at hx; cases hx; exact hg.2 nm mem

theorem scope_find {scope : Slice (U32 × Usize)} {nm : U32} {p : U32 × Usize} {it' : core.slice.iter.Iter (U32 × Usize)}
    {it : core.slice.iter.Iter (U32 × Usize)} (hit : core.slice.Slice.iter scope = Result.ok it)
    (h : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find
      parse.Input.check_uninterpreted_expr.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0PairU32UsizeBool
      it nm = Result.ok (some p, it')) : ∃ q ∈ scope.val, q.1 = nm := by
  sorry

/-- The structural walk's loop returns an error input only with an error. -/
theorem uninterp_loop_inr (params : Slice U32) (scope : Slice (U32 × Usize)) (root : U32) (rej : Bool)
    (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (seen : USeen)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rej m seen = Result.ok res →
      ∀ p, res = .inr p → ∃ e, p.1 = .Err e := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res h p hp
  unwind h using [check_uninterpreted_expr_loop0_loop0_eq']
  all_goals first
    | (cases Result.ok_injective h; cases hp; done)
    | (cases Result.ok_injective h; cases hp; exact ⟨_, rfl⟩)
    | exact ih _ _ _ _ h p hp

/-- The structural walk's loop (`parse.rs:1391-1457`): when it returns, the visited set is closed, contains the
root, and the input differs from the start only in its string-package flag, which is set only after the string
support was checked. -/
theorem uninterp_loop_ok (inp0 : parse.Input) (params : Slice U32) (scope : Slice (U32 × Usize)) (root : U32)
    (rej : Bool) (m : scope_backend.Meta) (hnt : NameTablesOK inp0.env) (hwf : TermStoreWF inp0.t.scope) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (seen : USeen)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rej m seen = Result.ok res →
      ∀ out, res = .inl out → SPOnly self inp0 →
      (self.string_package = true → ∀ nm ∈ strLitNames, Spelled inp0.env nm) →
      UClosed inp0 scope.val seen todo.val → (hashSetMem seen root ∨ root ∈ todo.val) →
      SPOnly out inp0 ∧ (out.string_package = true → ∀ nm ∈ strLitNames, Spelled inp0.env nm) ∧
        ∃ seen' : USeen, UClosed inp0 scope.val seen' ([]) ∧ hashSetMem seen' root := by
  sorry

/-- `check_uninterpreted_expr` (`parse.rs:1375-1457`): when it accepts, every constant below the root is declared or
a member of the scope, every literal below it has its support spelled, and only the string-package flag changes,
set only after the string support was checked. -/
theorem uninterp_ok {self self' : parse.Input} {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)}
    {rej : Bool} (hnt : NameTablesOK self.env) (hwf : TermStoreWF self.t.scope)
    (hc : self.string_package = true → ∀ nm ∈ strLitNames, Spelled self.env nm)
    (h : parse.Input.check_uninterpreted_expr self root params scope rej = Result.ok (.Ok (), self')) :
    SPOnly self' self ∧ (self'.string_package = true → ∀ nm ∈ strLitNames, Spelled self.env nm) ∧
      (∀ n, ConstReach (termCell self.t.scope) root n → Declared self n ∨ ∃ p ∈ scope.val, p.1 = n) ∧
      (∀ nm, LiteralAt (termCell self.t.scope) root nm → Spelled self.env nm) := by
  sorry

/-! ### The checks of `install` -/

/-- What the checks of `install` keep: the input's core, the dependency mode, and closed marks with their literal
support. -/
structure IChecked (inp s : parse.Input) : Prop where
  core : InputInstallCoreEq s inp
  mode : s.recording_deps = inp.recording_deps
  closed : DepClosed s
  literals : LiteralAdmission s

/-- A root whose constants are declared or are the row `self` itself, and whose literals have their support
spelled. -/
def RootOK (inp : parse.Input) (self root : U32) : Prop :=
  (∀ n, ConstReach (termCell inp.t.scope) root n → Declared inp n ∨ n = self) ∧
    ∀ nm, LiteralAt (termCell inp.t.scope) root nm → Spelled inp.env nm

theorem LiteralAdmission.tables {a b : parse.Input} (eq : DepTablesEq b a) (flag : b.string_package = a.string_package)
    (lit : LiteralAdmission a) : LiteralAdmission b := by
  obtain ⟨ht, he, _, hr, ho, hd⟩ := eq
  refine ⟨fun h => he ▸ lit.cached (flag ▸ h), fun root nm marked literal => ?_⟩
  apply he ▸ lit.memo root nm _ (ht ▸ literal)
  simpa only [DepMarked, hr, ho, hd] using marked

theorem IChecked.t {inp s : parse.Input} (hk : IChecked inp s) : s.t = inp.t := hk.core.1

theorem IChecked.env {inp s : parse.Input} (hk : IChecked inp s) : s.env = inp.env := hk.core.2.1

theorem IChecked.views {inp s : parse.Input} (hk : IChecked inp s) : s.views = inp.views := by
  sorry

theorem IChecked.declared {inp s : parse.Input} (hk : IChecked inp s) {n : U32} (h : Declared s n) : Declared inp n :=
  (declared_congr hk.views hk.env).mp h

theorem IChecked.tables {inp s s' : parse.Input} (hk : IChecked inp s) (hc : InputInstallCoreEq s' s)
    (ht : DepTablesEq s' s) (flag : s'.string_package = s.string_package) : IChecked inp s' :=
  ⟨hc.trans hk.core, ht.2.2.2.1.trans hk.mode, hk.closed.tables ht, LiteralAdmission.tables ht flag hk.literals⟩

private theorem universe_scope_flag {a b : parse.Input} {root : U32} {params : Slice U32} {nm : U32}
    (call : parse.Input.check_universe_scope a root params nm = Result.ok (.Ok (), b)) :
    b.string_package = a.string_package := by
  have fastWithin {i j : parse.Input} {root params flag} (h : parse.Input.params_within_fast i root params = Result.ok (flag, j)) :
      j.string_package = i.string_package := by
    change (restoreUniverseScopeCaches i j).string_package = _
    rw [params_within_fast_frame h]
  unfold parse.Input.check_universe_scope at call
  unwind call using [fastWithin]
  all_goals first
    | (simp at call; done)
    | (cases (Prod.mk.inj (Result.ok_injective call)).1; done)
    | (cases Result.ok_injective call; clear_steps; simp_all only)

theorem IChecked.scope {inp s s' : parse.Input} {root : U32} {params : Slice U32} {nm : U32} (hk : IChecked inp s)
    (h : parse.Input.check_universe_scope s root params nm = Result.ok (.Ok (), s')) : IChecked inp s' :=
  hk.tables (check_universe_scope_install_core h) (universe_scope_tables h) (universe_scope_flag h)

theorem IChecked.dep {inp s s' : parse.Input} {root self : U32} (hk : IChecked inp s) (hplain : inp.recording_deps = false)
    (hnt : NameTablesOK inp.env) (hwf : TermStoreWF inp.t.scope)
    (h : parse.Input.check_dependencies s root = Result.ok (.Ok (), s')) : IChecked inp s' ∧ RootOK inp self root := by
  have ht := hk.t
  have he := hk.env
  have hwf' : TermStoreWF s.t.scope := ht ▸ hwf
  obtain ⟨-, -, -, hr, hdc', hreach, -⟩ := dep_ok hwf' hk.closed h
  obtain ⟨-, hlit', hroot⟩ := plain_dependencies_literals (hk.mode.trans hplain) (he ▸ hnt) hwf' hk.closed hk.literals h
  refine ⟨⟨(check_dependencies_install_core h).trans hk.core, hr.trans hk.mode, hdc', hlit'⟩,
    fun n hn => .inl (hk.declared (hreach n (ht ▸ hn))), fun nm hl => he ▸ hroot nm (ht ▸ hl)⟩

theorem IChecked.dep_mono {inp s s' : parse.Input} {root self : U32} (hk : IChecked inp s)
    (hrec : s.recording_deps = true)
    (hnt : NameTablesOK inp.env) (hwf : TermStoreWF inp.t.scope)
    (h : parse.Input.check_dependencies_monotonic s root = Result.ok (.Ok (), s')) :
    IChecked inp s' ∧ RootOK inp self root := by
  sorry

theorem IChecked.uninterp {inp s s' : parse.Input} {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)}
    {rej : Bool} (hk : IChecked inp s) (hnt : NameTablesOK inp.env) (hwf : TermStoreWF inp.t.scope)
    (h : parse.Input.check_uninterpreted_expr s root params scope rej = Result.ok (.Ok (), s')) :
    IChecked inp s' ∧ (∀ n, ConstReach (termCell inp.t.scope) root n → Declared inp n ∨ ∃ p ∈ scope.val, p.1 = n) ∧
      ∀ nm, LiteralAt (termCell inp.t.scope) root nm → Spelled inp.env nm := by
  have ht := hk.t
  have he := hk.env
  obtain ⟨⟨sp, hsp⟩, hc', hreach, hlits⟩ := uninterp_ok (he ▸ hnt) (ht ▸ hwf) hk.literals.cached h
  have core' := check_uninterpreted_expr_install_core h
  subst hsp
  refine ⟨⟨core'.trans hk.core, hk.mode, hk.closed.tables ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hc', fun root nm m l => hk.literals.memo root nm m l⟩⟩, fun n hn => ?_, fun nm hl => he ▸ hlits nm (ht ▸ hl)⟩
  rcases hreach n (ht ▸ hn) with hd | hs
  · exact .inl (hk.declared hd)
  · exact .inr hs

/-! ### Inserting the row -/

theorem map_err_ok_inv {T E F O : Type} {inst : core.ops.function.FnOnce O E F} {r : core.result.Result T E}
    {f : O} {y : T} (h : core.result.Result.map_err inst r f = Result.ok (.Ok y)) : r = .Ok y := by
  cases r with
  | Ok v => cases Result.ok_injective h; rfl
  | Err e =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

theorem spelled_insert {a b : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl} {nm : Lean.Name}
    (hrows : EnvRows a rows) (call : Kernel.env.Environment.insert a d = Result.ok (.Ok (), b)) (sp : Spelled a nm) :
    Spelled b nm := by
  obtain ⟨n, x, lookup, denotes, row⟩ := sp
  obtain ⟨fresh, env', _, names, keys, _⟩ := env_insert_rows hrows call
  have found := Result.ok_injective ((hrows.map n).symm.trans row)
  have different : n ≠ d.name := by rintro rfl; rw [fresh] at found; cases found
  exact ⟨n, x, by simpa only [nameGet, names] using lookup, keys ▸ denotes, by
    rw [env'.map, Function.update_of_ne different, found]⟩

/-- Inserting a fresh plain row keeps the declarations closed when the row's constants are declared, or are the row
itself, and its literals are spelled. -/
theorem DeclsClosed.insert_row {t : term.Terms} {a b : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl}
    (h : DeclsClosed t a) (hrows : EnvRows a rows) (out : EnvRows b (Function.update rows d.name (some d)))
    (fresh : rows d.name = none) (map : b.name_map = a.name_map) (keys : b.name_keys = a.name_keys)
    (part : d.«partial» = true → plainKind d.kind) (hmeta : declMeta d = [])
    (consts : ∀ root ∈ declRoots d, ∀ n, ConstReach (termCell t.scope) root n →
      (∃ x, rows n = some x) ∨ n = d.name)
    (literals : ∀ root ∈ declRoots d, ∀ nm, LiteralAt (termCell t.scope) root nm → Spelled a nm) :
    DeclsClosed t b := by
  have keep {n x} (hw : rows n = some x) : lookupDeclInMap b.decls n = Result.ok (some x) := by
    have ne : n ≠ d.name := by rintro rfl; rw [fresh] at hw; cases hw
    rw [out.map, Function.update_of_ne ne, hw]
  have self_row : lookupDeclInMap b.decls d.name = Result.ok (some d) := by
    rw [out.map, Function.update_self]
  have liftRow {n x} (hit : lookupDeclInMap a.decls n = Result.ok (some x)) :=
    keep (Result.ok_injective ((hrows.map n).symm.trans hit))
  have liftExists {n} : (∃ x, lookupDeclInMap a.decls n = Result.ok (some x)) →
      ∃ x, lookupDeclInMap b.decls n = Result.ok (some x) :=
    fun ⟨x, hit⟩ => ⟨x, liftRow hit⟩
  have spell {nm} : Spelled a nm → Spelled b nm := by
    rintro ⟨n, x, text, den, row⟩
    exact ⟨n, x, by simpa only [nameGet, map] using text, keys ▸ den, liftRow row⟩
  have source {m x} (hit : lookupDeclInMap b.decls m = Result.ok (some x)) :
      x = d ∨ lookupDeclInMap a.decls m = Result.ok (some x) := by
    have hx := Result.ok_injective ((out.map m).symm.trans hit)
    by_cases ne : m = d.name
    · subst m; simp only [Function.update_self, Option.some.injEq] at hx; exact .inl hx.symm
    · exact .inr (by rw [hrows.map, ← Function.update_of_ne ne (some d) rows, hx])
  constructor
  · intro n x hit hp; rcases source hit with rfl | old
    · exact part hp
    · exact h.partialShape n x old hp
  · intro m x hit root mem n dep; rcases source hit with rfl | old
    · rcases consts root mem n dep with ⟨x', hx⟩ | rfl
      · exact ⟨x', keep hx⟩
      · exact ⟨_, self_row⟩
    · exact liftExists (h.consts m x old root mem n dep)
  · intro m x hit n mem; rcases source hit with rfl | old
    · rw [hmeta] at mem; cases mem
    · exact liftExists (h.blockMeta m x old n mem)
  · intro m x hit root mem e k below cell nm need; apply spell
    rcases source hit with rfl | old
    · exact literals root mem nm ⟨e, below, .inl ⟨⟨k, cell⟩, need⟩⟩
    · exact h.nat m x old root mem e k below cell nm need
  · intro m x hit root mem e val below cell nm need; apply spell
    rcases source hit with rfl | old
    · exact literals root mem nm ⟨e, below, .inr ⟨⟨val, cell⟩, need⟩⟩
    · exact h.str m x old root mem e val below cell nm need

/-- The three facts after inserting a checked plain row into the environment of the checked input `s`, into an input
`b` that keeps the cells, views and dependency tables of `s`. -/
theorem insert_facts {inp s b : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hrows : EnvRows inp.env rows) (hdc : DeclsClosed inp.t inp.env)
    (hts : s.t = inp.t) (hes : s.env = inp.env) (hcl : DepClosed s) (hlt : LiteralAdmission s)
    (plain : plainKind d.kind) (hroots : ∀ root ∈ declRoots d, RootOK inp d.name root)
    (hins : Kernel.env.Environment.insert s.env d = Result.ok (.Ok (), b.env))
    (ht : b.t = s.t) (hv : b.views = s.views) (hr : b.recording_deps = s.recording_deps)
    (hsm : b.stream_memo = s.stream_memo) (hd : b.dependencies = s.dependencies)
    (hf : b.string_package = s.string_package) :
    DeclsClosed b.t b.env ∧ DepClosed b ∧ LiteralAdmission b := by
  sorry

/-! ### A full batch -/

theorem settle_map_err_ok {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {t t' : term.Terms}
    (h : core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t')) : r = .Ok () ∧ t' = t := by
  cases r with
  | Ok u =>
    rw [Leap.Host.mapErrDiag_ok] at h
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  | Err e =>
    rw [Leap.Host.mapErrDiag_err] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

/-- Checking the queued jobs (`parse.rs`) keeps the three facts: it keeps the cells, the declarations, the name
tables and the views, may only reset the stream memo, and keeps the string-package flag. -/
theorem check_queued_facts (hArc : ArcBaseGetMutLaw) {a b : parse.Input} {budgets : Usize × Usize}
    {useNsLex : Bool}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (hdc : DeclsClosed a.t a.env) (hdep : DepClosed a) (hlit : LiteralAdmission a)
    (h : parse.Input.check_queued_with_order a budgets useNsLex = Result.ok (.Ok (), b)) :
    DeclsClosed b.t b.env ∧ DepClosed b ∧ LiteralAdmission b := by
  sorry

theorem fingerprint_flag {self self' : parse.Input} {e : U32}
    {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (h : declaration.identical.fingerprint_of self e = Result.ok (r, self')) :
    self'.string_package = self.string_package := by
  unfold declaration.identical.fingerprint_of at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

/-! ### `install` -/

/-- `install` (`parse.rs:1121-1239`) keeps the declarations closed, the dependency marks closed and their literal
support: the installed row's type and value were walked, its kind is plain and holds the walked value, and a
definition's body may name the row itself only on the structural walk of an unsafe or partial row, where the
inserted row declares it. -/
theorem install_declsClosed (hArc : ArcBaseGetMutLaw) {inp out : parse.Input} {d : env.Decl} {value : Option U32}
    {thm fp : Bool} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (henv : EnvOK inp.t inp.env ctx rows)
    (hdc : DeclsClosed inp.t inp.env) (hdep : DepClosed inp) (hlit : LiteralAdmission inp)
    (hkind : d.kind = .Axiom ∨ (∃ v hh, d.kind = .Definition v hh ∧ value = some v) ∨ d.kind = .Opaque)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), out)) :
    DeclsClosed out.t out.env ∧ DepClosed out ∧ LiteralAdmission out := by
  sorry

end Layered.Check
