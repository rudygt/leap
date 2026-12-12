import Layered.Check.CheckBlock
import Layered.Check.MetaStore
import Layered.Check.AddTyped
import Layered.Check.DeclareFrames
import Layered.Check.MemberFlags
import Layered.Check.BlockDecls
import Layered.Check.BlockSpell
import Layered.Check.MutualDecls

/-!
# A block of generated recursors without nesting

`inductive::check_block` (`inductive.rs:719-764`) on a block of generated recursors whose nested pass finds no nested occurrence runs `generate_inner` on the pass's input, installs the formers' metadata and validates the block. From an input satisfying the invariants, with the entry's checking store satisfying the store invariant in every world authorizing its verdict map, the output satisfies the invariants, its verdict map holds receipts for its key (`HolderOK.of_provenance`: its positive verdicts come from the entry's stores, and its rows keep the entry's), over rows that keep every earlier row and add rows named by the block's types, its constructors and its recursors (`BlockRows`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The rows a block leaves: every earlier row stays, and every new row has one of the names `fresh`. -/
def BlockRows (rows R : U32 → Option env.Decl) (fresh : List U32) : Prop :=
  (∀ n d, rows n = some d → R n = some d) ∧ ∀ n d, R n = some d → rows n = none → n ∈ fresh

/-- A closed term of a store lies in every store extending it. -/
theorem TermClosed.lt {t t' : term.Terms} {e : U32} (h : TermClosed t e)
    (hx : TermArenasExtend t.scope t'.scope) (hw : TermStoreWF t'.scope) :
    e.val < termLen t'.scope := by
  obtain ⟨raw, hr, -⟩ := h
  obtain ⟨x, hx0, -⟩ := rawDenotes_children hr
  exact termCell_some_lt hw.packed (hx.cells _ _ hx0)

/-- A verdict map whose positive entries come from a store or from the base verdicts, each under its own key
(`VerdictsFrom`), has receipts wherever both sources have them, over grown terms and an environment that keeps
every row. -/
theorem HolderOK.of_provenance {t t' : term.Terms} {ev ev' : env.Environment} {s s' : nbe.Store}
    {base : nbe.Known × NativeVerdicts}
    (hs : HolderOK t ev s.verdict_known s.native) (hb : HolderOK t ev base.1 base.2) (hprov : VerdictsFrom s' s base)
    (hxN : TermArenasExtend t.scope t'.scope) (hxL : ArenaExtends t.u.levels t'.u.levels)
    (hkeys : IndexExtends ev.name_keys ev'.name_keys) (hnames : IndexExtends ev.names ev'.names)
    (hrows : RowsKept ev ev') : HolderOK t' ev' s'.verdict_known s'.native := by
  intro ctx heads m hm
  rcases hprov m hm with ⟨hm0, hk⟩ | ⟨hm0, hk⟩
  · exact HolderOK.grow hs hxN hxL hkeys hnames hrows ctx (hk ▸ heads) m hm0
  · exact HolderOK.grow hb hxN hxL hkeys hnames hrows ctx (hk ▸ heads) m hm0

/-- In well-formed arenas, index lookups that carry over carry every cell over. -/
theorem ArenaExtends.of_index {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (ha : ArenaWF a)
    (hb : ArenaWF b) (h : IndexExtends a b) : ArenaExtends a b := by
  intro i x hx
  have hmax : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
    simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
    have : 0 < 2 ^ System.Platform.numBits := by positivity
    omega
  have hi : i < 2 ^ UScalarTy.Usize.numBits := by
    have := (ha.some_lt hx).trans_le ha.bounded
    omega
  have hc : arenaCell a (UScalar.ofNatCore i hi : Usize).val = some x := by
    rw [UScalar.ofNatCore_val_eq]; exact hx
  have hb' := Leap.EndStatement.arenaCell_of_index (h _ _ (arena_index_of_cell ha hc))
  rwa [UScalar.ofNatCore_val_eq] at hb'

/-- Every type has a row among the inductive rows `generate_inner` folds. -/
theorem indRows_present {np : Usize} {recursive : Bool} {names : Slice U32} {res : U32}
    {inds : List inductive.Ind} {ils : List U32} {ds : List env.Decl}
    (hds : List.Forall₂ (IndRow np recursive names res) (inds.zip ils) ds) (hlen : ils.length = inds.length)
    (R : U32 → Option env.Decl) :
    ∀ i ∈ inds, ∃ d, ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R
      i.d.name = some d := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
  have hik : (inds[j], ils[j]'(by omega)) ∈ inds.zip ils := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp [List.length_zip, hlen, hj], by simp⟩
  obtain ⟨d, hd, nv, ident, -, rfl⟩ := forall₂_mem_left' hds hik
  exact foldl_update_member (·.name) (fun x => x) ds R _ hd

/-- `inductive::check_block` (`inductive.rs:719-764`) on a block of generated recursors whose nested pass
finds no nesting: the output satisfies the invariants, its checking store satisfies the store invariant in every
world authorizing its verdict map, its verdict map holds receipts for its key, and its rows keep the input's and add rows named by the block's types,
constructors and recursor names. -/
theorem check_block_flat_ok (hRA : RecursorNamesAuthFrame) (hbv : BuiltinsValidateFrame)
    (hauth : AuthorizedMono) (hccr : ComputationRulesFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env input.context rows)
    (hKI : nbe.Known.new input.env input.context = Result.ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (names : NameMapTotal input.env) (route : SpellingRouteTotal input)
    (checks : HolderOK input.t input.env input.package_verdicts.1 input.package_verdicts.2)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (hntI : NameTablesOK input.env) (hcI : input.env.compact_name_intern = none)
    (hnp : header.np.val < 2 ^ 32)
    (hhdr : header.names.val = inds.val.map (·.d.name))
    (hfs : ∀ i ∈ inds.val, i.d.«partial» = false ∧ i.d.name.val < arenaLen input.env.names)
    (hcfs : ∀ c ∈ ctors.val, c.d.«partial» = false ∧ c.d.name.val < arenaLen input.env.names ∧
      c.fields.val ≤ 2 ^ 32)
    (h : inductive.check_block input inds ctors header .Generated = Result.ok (.Ok (), out)) :
    ∃ (store : nbe.Store) (recorded after : parse.Input) (checked : nbe.Store) (input3 : parse.Input)
      (recnames : alloc.vec.Vec U32),
      parse.Input.take_package_store input = Result.ok (store, recorded) ∧
      inductive.check_block_with_store recorded store inds ctors header .Generated = Result.ok (.Ok (), after, checked) ∧
      out = { after with package_verdicts := (checked.verdict_known, checked.native) } ∧
      (∃ input1' : parse.Input, InputFrame recorded input1' ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      (inductive.may_have_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
        Result.ok false →
      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
      TermArenasExtend input.t.scope out.t.scope ∧ ArenaExtends input.t.u.levels out.t.u.levels ∧
      ArenaExtends input.env.names out.env.names ∧ NameTablesOK out.env ∧
      HeadsKept input.env input.context out.env out.context ∧
      HolderOK out.t out.env out.package_verdicts.1 out.package_verdicts.2 ∧
      (DepClosed input → Layered.Session.LiteralAdmission out → (∀ c ∈ ctors.val, c.d.name ∈ inds.val.flatMap (·.ctors.val)) →
        (inds.val.flatMap (·.ctors.val)).length = ctors.val.length →
        (∀ c ∈ ctors.val, ∃ x ∈ inds.val, x.d.name = c.induct) → DeclsClosed out.t out.env) ∧
      ∃ R, EnvOK out.t out.env out.context R ∧
        BlockRows rows R (blockNames inds.val ctors.val ([]) ++ recnames.val) ∧
        (DepClosed input → DepClosed out ∧ out.recording_deps = input.recording_deps ∧
          (input.recording_deps = false → out.stream_memo = input.stream_memo)) ∧
        out.env.compact_name_intern = none) := by
  sorry

/-- `inductive::add_typed` (`inductive.rs:678-718`) on a typed block that `may_have_nested` finds flat:
the block's types and constructors are read from the block, and the output satisfies the invariants, its verdict map holds
receipts for its key, and its rows keep the
input's and add rows named by the block's types, constructors and recursor names. -/
theorem add_typed_flat_ok (hRA : RecursorNamesAuthFrame) (hbv : BuiltinsValidateFrame)
    (hauth : AuthorizedMono) (hccr : ComputationRulesFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {block : declaration.InductiveBlock} {kn : nbe.Known}
    (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env input.context rows)
    (hKI : nbe.Known.new input.env input.context = Result.ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (names : NameMapTotal input.env) (route : SpellingRouteTotal input)
    (checks : HolderOK input.t input.env input.package_verdicts.1 input.package_verdicts.2)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (hntI : NameTablesOK input.env) (hcI : input.env.compact_name_intern = none)
    (h : inductive.add_typed input block = Result.ok (.Ok (), out)) :
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader)
      (input1 : parse.Input) (store : nbe.Store) (recorded after : parse.Input) (checked : nbe.Store)
      (input3 : parse.Input) (recnames : alloc.vec.Vec U32),
      (∀ ind ∈ inds.val, ∃ tyb ∈ block.types.val, IndFromBlock input block.params tyb ind) ∧
      (∀ c ∈ ctors.val, ∃ tyb ∈ block.types.val, ∃ cb ∈ tyb.constructors.val,
        CtorFromBlock input block.params tyb.signature.name cb c) ∧
      inductive.block_header input (alloc.vec.Vec.deref inds) = Result.ok (.Ok header, input1) ∧
      inductive.check_block input1 inds ctors header .Generated = Result.ok (.Ok (), out) ∧
      parse.Input.take_package_store input1 = Result.ok (store, recorded) ∧
      inductive.check_block_with_store recorded store inds ctors header .Generated = Result.ok (.Ok (), after, checked) ∧
      out = { after with package_verdicts := (checked.verdict_known, checked.native) } ∧
      (∃ input1' : parse.Input, InputFrame recorded input1' ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      (inductive.may_have_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
        Result.ok false →
        StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
        TermArenasExtend input.t.scope out.t.scope ∧ ArenaExtends input.t.u.levels out.t.u.levels ∧
        ArenaExtends input.env.names out.env.names ∧ NameTablesOK out.env ∧
        HeadsKept input.env input.context out.env out.context ∧
        HolderOK out.t out.env out.package_verdicts.1 out.package_verdicts.2 ∧
        (DepClosed input → Layered.Session.LiteralAdmission out → DeclsClosed out.t out.env) ∧
        ∃ R, EnvOK out.t out.env out.context R ∧
          BlockRows rows R (blockNames inds.val ctors.val ([]) ++ recnames.val) ∧
          (DepClosed input → DepClosed out ∧ out.recording_deps = input.recording_deps ∧
            (input.recording_deps = false → out.stream_memo = input.stream_memo)) ∧
          out.env.compact_name_intern = none) := by
  sorry

end Layered.Check
