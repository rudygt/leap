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
    (hx : ArenaExtends t.scope.nodes t'.scope.nodes) (hw : InMemoryArenaWF t'.scope.nodes) :
    e.val < arenaLen t'.scope.nodes := by
  obtain ⟨raw, hr, -⟩ := h
  obtain ⟨x, hx0, -⟩ := rawDenotes_children hr
  exact arenaCell_some_lt hw (hx _ _ hx0)

/-- A verdict map whose positive entries come from a store or from the base verdicts, each under its own key
(`VerdictsFrom`), has receipts wherever both sources have them, over grown terms and an environment that keeps
every row. -/
theorem HolderOK.of_provenance {t t' : term.Terms} {ev ev' : env.Environment} {s s' : nbe.Store}
    {base : nbe.Known × NativeVerdicts}
    (hs : HolderOK t ev s.verdict_known s.native) (hb : HolderOK t ev base.1 base.2) (hprov : VerdictsFrom s' s base)
    (hxN : ArenaExtends t.scope.nodes t'.scope.nodes) (hxL : ArenaExtends t.u.levels t'.u.levels)
    (hkeys : IndexExtends ev.name_keys ev'.name_keys) (hnames : IndexExtends ev.names ev'.names)
    (hrows : RowsKept ev ev') : HolderOK t' ev' s'.verdict_known s'.native := by
  intro ctx heads m hm
  rcases hprov m hm with ⟨hm0, hk⟩ | ⟨hm0, hk⟩
  · exact HolderOK.grow hs hxN hxL hkeys hnames hrows ctx (hk ▸ heads) m hm0
  · exact HolderOK.grow hb hxN hxL hkeys hnames hrows ctx (hk ▸ heads) m hm0

/-- In well-formed arenas, index lookups that carry over carry every cell over. -/
theorem ArenaExtends.of_index {α : Type} {a b : verified_arena.Arena α} (ha : InMemoryArenaWF a)
    (hb : InMemoryArenaWF b) (h : IndexExtends a b) : ArenaExtends a b := by
  intro i x hx
  have hmax : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
    simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
    have : 0 < 2 ^ System.Platform.numBits := by positivity
    omega
  have hi : i < 2 ^ UScalarTy.Usize.numBits := by
    have := (arenaCell_some_lt ha hx).trans_le ha.bounded
    omega
  have hc : arenaCell a (UScalar.ofNatCore i hi : Usize).val = some x := by
    rw [UScalar.ofNatCore_val_eq]; exact hx
  have hb' := arena_index_cell hb (h _ _ (arena_index_of_cell ha hc))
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
theorem check_block_flat_ok (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame) (hbv : BuiltinsValidateFrame)
    (hauth : AuthorizedMono) (hccr : ComputationRulesFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (unpacked : input.env.name_map.flat = none) (idle : input.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash input.views.local = Result.ok 0#usize)
    (checks : HolderOK input.t input.env input.checks.verdict_known input.checks.native)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (guard : ∀ W' ev', NativeOK W' ⟨input.checks, ev'⟩ → StoreInv W' Ghost.init input.checks ev')
    (hntI : NameTablesOK input.env) (hnp : header.np.val < 2 ^ 32)
    (hhdr : header.names.val = inds.val.map (·.d.name))
    (hfs : ∀ i ∈ inds.val, i.d.«partial» = false ∧ i.d.name.val < arenaLen input.env.names)
    (hcfs : ∀ c ∈ ctors.val, c.d.«partial» = false ∧ c.d.name.val < arenaLen input.env.names ∧
      c.fields.val ≤ 2 ^ 32)
    (h : inductive.check_block input inds ctors header .Generated = Result.ok (.Ok (), out)) :
    ∃ (recorded input3 : parse.Input) (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested) (inp2 : parse.Input),
      parse.Input.record_package_verdicts input = Result.ok recorded ∧
      (∃ input1' : parse.Input, InputFrame recorded input1' ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      (∃ (nst : inductive.Nested) (inp1' : parse.Input),
        inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) = Result.ok (.Ok nst, inp1') ∧
        inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2)) ∧
      (nst1.mapping.val = [] →
      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
      ArenaExtends input.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends input.t.u.levels out.t.u.levels ∧
      ArenaExtends input.env.names out.env.names ∧ NameTablesOK out.env ∧
      nbe.Known.new out.env synthetic.Context.LIVE = nbe.Known.new input.env synthetic.Context.LIVE ∧
      (∀ W', NativeOK W' ⟨out.checks, out.env⟩ → StoreInv W' Ghost.init out.checks out.env) ∧
      HolderOK out.t out.env out.checks.verdict_known out.checks.native ∧
      (DepClosed input → Layered.Session.LiteralAdmission out → GenerateNestedOK →
        (∀ c ∈ ctors.val, c.d.name ∈ inds.val.flatMap (·.ctors.val)) →
        (inds.val.flatMap (·.ctors.val)).length = ctors.val.length →
        (∀ c ∈ ctors.val, ∃ x ∈ inds.val, x.d.name = c.induct) → DeclsClosed out.t out.env) ∧
      ∃ R, EnvOK out.t out.env synthetic.Context.LIVE R ∧
        BlockRows rows R (blockNames inds.val ctors.val ([]) ++ recnames.val) ∧
        (DepClosed input → DepClosed out ∧ out.recording_deps = input.recording_deps ∧
          (input.recording_deps = false → out.dep_graph.owner = input.dep_graph.owner))) := by
  obtain ⟨recorded, hrec, hrecE, hrecN, -, input3, recnames, nst1, inp2, out4, decls, recursive, reflexive, nested, res,
    ils, i0, hi0, hcI, hcC, hnd, htk, hfI, hfC, hlenR, hrnF, ht3, -, hnx3, hE3, hK3, hcache3, hrst3, hsrc3, hflat3, hcur3,
    hloc3, hhold3, hbase3, hnt3, hrecR, hd3, hok3, hlw3, hinst3, hxN3, hxL3, hres, hgn, hnest, hP, htail, hcalls,
    G3, hstI3⟩ :=
    check_block_generated_ok hNP hRA hbv vf hokI hlwI hinstI hEI hKI cached hclosed unpacked idle localLen checks
      base guard hntI hnp h
  refine ⟨recorded, input3, recnames, nst1, inp2, hrec, hres, hnest, fun hmap => ?_⟩
  obtain ⟨hnn, hgi, hinp2, hxN2, hxL2, hok2, hlw2, hinst2, hhold2, G2, hst2⟩ := hP hmap
  subst hnn
  have he2 : inp2.env = input3.env := by rw [hinp2]
  have hctx2 : inp2.context = input3.context := by rw [hinp2]
  have hb2 : inp2.base_verdicts = input3.base_verdicts := by rw [hinp2]
  have hE3t : EnvOK input3.t input3.env synthetic.Context.LIVE rows := by rw [ht3]; exact hE3
  have hxN02 : ArenaExtends input.t.scope.nodes inp2.t.scope.nodes := hxN3.trans hxN2
  have hxL02 : ArenaExtends input.t.u.levels inp2.t.u.levels := hxL3.trans hxL2
  have hnm02 : ArenaExtends input.env.names inp2.env.names := by rw [he2]; exact hnx3
  have hw2 : InMemoryArenaWF inp2.env.names := by rw [he2]; exact hnt3.1
  -- the run of `generate_inner`
  obtain ⟨t, i, ps, levels, formerParams, local1, binders1, local2, binders2, formCtorNames, shapes, onlyProp, k,
    recPs, elim, p1, ck1, end1, before2, p2, ck2, end2, before3, p3, ck3, end3, t4, e4, p4, ck4, end4, depCtx,
    depInput, known, without, declared, checked, hat0, hps, -, hl1, hb1, hl2, hb2', hpl, hws, hfd, hrec, hdci, hc2,
    hcc, hdc, hc4, heo, hk, hbr, hws7, hrd, hdep, -, -, hwr, hdcl, hcr, hir⟩ := generate_inner_calls hgi
  subst hps hl1 hb1 hl2 hb2'
  have dI : ∀ {x : inductive.Ind}, x ∈ (alloc.vec.Vec.deref inds).val → x ∈ inds.val := fun hx => by
    rwa [vec_deref_val] at hx
  have dC : ∀ {x : inductive.Ctor}, x ∈ (alloc.vec.Vec.deref ctors).val → x ∈ ctors.val := fun hx => by
    rwa [vec_deref_val] at hx
  have dR : ∀ {x : U32}, x ∈ (alloc.vec.Vec.deref recnames).val → x ∈ recnames.val := fun hx => by
    rwa [vec_deref_val] at hx
  have hiv : (alloc.vec.Vec.deref inds).val[0]? = some i := by simpa using Layered.Nbe.slice_index_usize_eq hat0
  have T : CacheTrack inp2 inp2 :=
    CacheTrack.start (by rw [hinp2]; exact hcache3) (by rw [hinp2]; exact hrst3) (by rw [hinp2]; exact hsrc3)
      (SpellingRouteTotal.idle (by rw [hinp2]; exact hcur3) (by rw [hinp2]; exact hloc3))
      (by rw [he2]; exact hflat3)
      (by rw [he2]; exact hE3.table) (by rw [he2]; exact hnt3)
  -- a member with a reserved name is safe: the run's `validate_all` reads the member's row, which carries the
  -- members' shared flag, and `builtins::validate` refuses an unsafe row with a reserved name
  have hsafeR : ∀ dd : env.Decl, (dd ∈ inds.val.map (·.d) ∨ dd ∈ ctors.val.map (·.d)) →
      ∀ text, arenaCell input.env.names dd.name.val = some text → text ∈ reservedTexts → dd.unsafe_ = false := by
    intro dd hdd text hcell hrsv
    cases hu : dd.unsafe_ with
    | false => rfl
    | true =>
      exfalso
      have hU : dd.unsafe_ = i0.d.unsafe_ := by
        rcases hdd with hdd | hdd
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hdd; exact (hfI x hx).1
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hdd; exact (hfC x hx).1
      have hn : dd.name ∈ blockNames inds.val ctors.val ([]) := by
        simp only [blockNames, List.mem_append, List.mem_map]
        rcases hdd with hdd | hdd
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hdd; exact .inl (.inl ⟨x, hx, rfl⟩)
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hdd; exact .inl (.inr ⟨x, hx, rfl⟩)
      obtain ⟨used1, input5, hinst5, hval5, hmem5⟩ := hcalls
      have habs : lookupDeclInMap inp2.env.decls dd.name = Result.ok none := by
        rw [he2, hE3.table.map, taken_false_rows hEI.table (htk _ hn)]
      obtain ⟨hwG, hnkG⟩ := generate_inner_flags (U := i0.d.unsafe_) (R := rows)
        (fun x hx => (hfI x (dI hx)).1) (fun c hc => (hfC c (dC hc)).1) (by rw [he2]; exact hE3.table) hgi
      have T4 := generate_inner_track hgi ⟨inp2, T⟩
      obtain ⟨R4, hR4⟩ := T4.rows
      have hnt4 : NameTablesOK out4.env := T4.elim fun _ T => T.tables
      obtain ⟨⟨R5, hR5⟩, hwI, hnI⟩ := install_inductive_metadata_flags (U := i0.d.unsafe_)
        (fun x hx => (hfI x (dI hx)).1) hR4 hinst5
      obtain ⟨-, -, -, hs5, -⟩ := validate_all_safe hval5 hR5 (by rw [hnI]; exact hnt4.1)
      obtain ⟨d, hd5, hsd⟩ := hs5 _ (hmem5 _ (.inl hn))
      have hx5 : ArenaExtends input.env.names input5.env.names := by
        rw [hnI]
        exact hnx3.trans (by rw [← he2]; exact (hnkG (by rw [he2]; exact hnt3.1)).2)
      have hdsafe := (hsd text (hx5 _ _ hcell) hrsv).1
      rcases (hwG.trans hwI) _ _ (by rw [hR5.map, hd5]) with hold | hflag
      · rw [habs] at hold; cases Result.ok_injective hold
      · rw [hdsafe, ← hU, hu] at hflag; cases hflag
  have hfs' : ∀ x ∈ inds.val, DeclFacts input.t input.env x.d := fun x hx =>
    ⟨hcI x hx, fun text hc ht => ⟨hsafeR x.d (.inl (List.mem_map_of_mem hx)) text hc ht, (hfs x hx).1⟩, (hfs x hx).2⟩
  have hcfs' : ∀ c ∈ ctors.val, DeclFacts input.t input.env c.d ∧ c.fields.val ≤ 2 ^ 32 := fun c hc =>
    ⟨⟨hcC c hc, fun text h1 h2 => ⟨hsafeR c.d (.inr (List.mem_map_of_mem hc)) text h1 h2, (hcfs c hc).1⟩,
      (hcfs c hc).2.1⟩, (hcfs c hc).2.2⟩
  obtain ⟨-, -, -, -, ds, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hds, hilsLen, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hokO, hlwO, hinstO, hresO, hxNO, hxLO, -, -, -, -, -, hnmO, hntO, hknO, hstO, -, hkeepO, hEO, hDeclRec, hDeclNames, hfromO, hkeysO, -⟩ :=
    generate_inner_ok nativeAuthorizedFrame hauth hccr (inp := inp2) (inds := alloc.vec.Vec.deref inds)
      (ctors := alloc.vec.Vec.deref ctors) (recnames := alloc.vec.Vec.deref recnames) (G := G2) hok2 hlw2 hinst2
      (by rw [he2]; exact hE3t.grow hxN2 hlw3.mem hlw2.mem hxL2) (by rw [he2]; exact hnt3)
      (fun x hx => (hcI x (dI hx)).lt hxN02 hok2.terms.nodesWF)
      (fun c hc => (hcC c (dC hc)).lt hxN02 hok2.terms.nodesWF)
      (fun x hx => (hfs' x (dI hx)).grow hxN02 hntI.1 hw2 hnm02)
      (fun c hc => ⟨(hcfs' c (dC hc)).1.grow hxN02 hntI.1 hw2 hnm02, (hcfs' c (dC hc)).2⟩)
      (fun c hc i hi => (hfC c (dC hc)).1.trans (hfI i (dI hi)).1.symm)
      (by rw [vec_deref_val, vec_deref_val, hlenR, hhdr, List.length_map])
      (fun n hn => by rw [he2]; exact (hrecR n (dR hn)).1)
      (fun _ n _ hn _ text hc ht => absurd ht
        ((hrecR n (dR (List.mem_of_getElem? hn))).2 text (by rw [← he2]; exact hc)))
      p1 p2 p3 p4 hiv hpl hws hfd hrec hdci hc2 hcc hdc hc4 heo hk hbr hws7 hrd hdep hwr hdcl hcr hir T
      (by rw [he2]; exact hhold2)
      (by
        rw [he2, hb2]
        exact HolderOK.grow hbase3 hxN2 hxL2 (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _))
      (by rw [he2, hctx2]; exact hst2)
  -- the metadata rows and the validation
  have hw4 : InMemoryArenaWF out4.env.names := hntO.1
  have hindF : ∀ x ∈ inds.val, DeclFacts out4.t out4.env x.d := fun x hx =>
    (hfs' x hx).grow (hxN02.trans hxNO) hntI.1 hw4 (hnm02.trans hnmO)
  obtain ⟨dsMeta, hMeta, hckO, hnO, hmO, hkF, -, hntF, hokF, hlwF, hinstF, hxNF, hxLF, hEF, hdepF, -⟩ :=
    htail _ hokO hlwO hinstO hEO hresO hindF
  rw [vec_deref_val] at hds hilsLen
  rw [vec_deref_val] at hEO hkeepO hEF hDeclNames
  have hstF := storeInv_of_meta_replace (inds := inds) (ctors := ctors) hckO hstO hds hMeta hDeclRec hEO hEF
  -- the dependency table through `generate_inner`, which keeps the dependency fields, and the block's tail
  have hd4 : DepFields out4 input :=
    (generate_inner_outer_eq hgi).2.trans
      ((show DepFields inp2 input3 by rw [hinp2]; exact DepFields.refl _).trans hd3)
  have hdc4 : DepClosed input → DepClosed out4 := fun hdc =>
    DepClosed.grow hdc hokI (hxN02.trans hxNO) (fun n hn => declared_of_rows hEO.table hd4.1 hn
      (foldl_update_isSome _ _ _ (foldl_update_isSome _ _ _ (foldl_update_isSome _ _ _
        (declared_rows hEI.table hn))))) hd4.2.1 hd4.2.2.2 hd4.2.2.1
  have hDep : DepClosed input → DepClosed out ∧ out.recording_deps = input.recording_deps ∧
      (input.recording_deps = false → out.dep_graph.owner = input.dep_graph.owner) := by
    intro hdc
    obtain ⟨hdcO, hrO, hoO⟩ := hdepF (hdc4 hdc)
    exact ⟨hdcO, hrO.trans hd4.2.1, fun h0 => (hoO (hd4.2.1.trans h0)).trans hd4.2.2.2⟩
  -- the earlier rows reach the output: the metadata rows replace the types' rows only, which were untaken
  have hkeepOut : ∀ n d, rows n = some d → lookupDeclInMap out.env.decls n = Result.ok (some d) := by
    intro n d hd
    rw [hEF.table.map]
    congr 1
    have hfresh : ∀ x ∈ dsMeta, x.name ≠ n := by
      intro x hx hxn
      obtain ⟨ik, hik, hmr⟩ := forall₂_mem_right' hMeta hx
      obtain ⟨_, rfl⟩ := hmr
      have hin : ik.1.d.name ∈ blockNames inds.val ctors.val ([]) := by
        simp only [blockNames, List.mem_append, List.mem_map]
        exact .inl (.inl ⟨ik.1, (List.of_mem_zip hik).1, rfl⟩)
      have := taken_false_rows hEI.table (htk _ hin)
      rw [show ik.1.d.name = n from hxn, hd] at this
      cases this
    rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsMeta _ n hfresh]
    exact hkeepO n d hd
  -- the declarations stay closed: `validate_all` walks every name of the block, the generated rows name the block,
  -- and the literal support stays spelled
  have hDC : DepClosed input → Layered.Session.LiteralAdmission out → GenerateNestedOK →
      (∀ c ∈ ctors.val, c.d.name ∈ inds.val.flatMap (·.ctors.val)) →
      (inds.val.flatMap (·.ctors.val)).length = ctors.val.length →
      (∀ c ∈ ctors.val, ∃ x ∈ inds.val, x.d.name = c.induct) → DeclsClosed out.t out.env := by
    intro hdcI hlitOut hGNO hm hl hlink2
    have hlink1 := ordered_ctors_member_link hnd hm hl
    obtain ⟨input1', hfr, hrrn⟩ := hres
    have he1 : input1'.env = input.env := hfr.1.trans hrecE
    have hst : NameStep input.env input3.env := by
      have h1 := reserved_recursor_names_nameStep (by rw [he1]; exact hntI) hrrn
      rwa [he1] at h1
    have hlt : ∀ n ∈ blockNames inds.val ctors.val ([]), n.val < arenaLen input.env.names := by
      intro n hn
      simp only [blockNames, List.map_nil, List.append_nil, List.mem_append, List.mem_map] at hn
      rcases hn with ⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩
      · exact (hfs x hx).2
      · exact (hcfs c hc).2.1
    have htk3 : ∀ n ∈ blockNames inds.val ctors.val ([]), env.Environment.taken input3.env n = Result.ok false := by
      intro n hn
      obtain ⟨k, hk⟩ := arenaCell_of_lt hntI.2.1 (by rw [← hntI.2.2.1]; exact hlt n hn)
      exact taken_env hst.1.1 (hst.key_index hntI hk) (htk n hn)
    have hrecNot : ∀ rn ∈ recnames.val, rn ∉ blockNames inds.val ctors.val ([]) := by
      intro rn hrn hb
      obtain ⟨-, hnh, hnc⟩ := hrnF rn hrn
      simp only [blockNames, List.map_nil, List.append_nil, List.mem_append, List.mem_map] at hb
      rcases hb with ⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩
      · exact hnh (by rw [hhdr]; exact List.mem_map_of_mem hx)
      · exact hnc c hc rfl
    -- the front facts at `input3`: the input's, across recording the package verdicts and reserving the recursor names
    have hdc3 : DeclsClosed input3.t input3.env :=
      (DeclsClosed.of_cells hclosed (by rw [ht3]; exact hrecN)).intern hntI hnt3 hst.1.1 hst.2.2.2.1 hst.2.2.2.2
        hst.2.1
    have hnew := (hGNO hNP hRA hbv hauth hccr vf inds ctors input3 out4 recnames _ rows kn G3 hok3 hlw3 hinst3 hE3t
      hnt3 hK3 hcache3 hrst3 hsrc3 hflat3 hcur3 hloc3 hhold3 hbase3 hstI3 hdc3
      (fun x hx => ⟨(hcI x hx).lt hxN3 hok3.terms.nodesWF, (hfs' x hx).grow hxN3 hntI.1 hnt3.1 hnx3⟩)
      (fun c hc => ⟨(hcC c hc).lt hxN3 hok3.terms.nodesWF, (hcfs' c hc).1.grow hxN3 hntI.1 hnt3.1 hnx3,
        (hcfs' c hc).2⟩)
      (fun c hc x hx => (hfC c hc).1.trans (hfI x hx).1.symm) (fun he => by simp [he] at hi0)
      (le_of_eq (by rw [hlenR, hhdr, List.length_map])) hrecR htk3 (fun rn hrn => ⟨(hrnF rn hrn).1, hrecNot rn hrn⟩)
      (fun x hx => (hfs x hx).1) (fun c hc => (hcfs c hc).1) hlink1 hlink2 hgn).1 rows _ hE3.table hEO.table
    have hindMeta : ∀ x ∈ inds.val, x.d.«partial» = false ∧
        (∀ n ∈ x.ctors.val, n ∈ blockNames inds.val ctors.val ([])) ∧
        ∀ n ∈ x.all.val, n ∈ blockNames inds.val ctors.val ([]) := by
      intro x hx
      refine ⟨(hfs x hx).1, fun n hn => ?_, fun n hn => ?_⟩
      · obtain ⟨c, hc, rfl⟩ := hlink1 x hx n hn
        simp only [blockNames, List.mem_append, List.mem_map]
        exact .inl (.inr ⟨c, hc, rfl⟩)
      · rw [(hfI x hx).2.2.2, hhdr] at hn
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
        simp only [blockNames, List.mem_append, List.mem_map]
        exact .inl (.inl ⟨y, hy, rfl⟩)
    have hp : ∀ x ∈ (alloc.vec.Vec.deref inds).val, ∃ y, lookupDeclInMap out4.env.decls x.d.name = Result.ok (some y) := by
      intro x hx
      obtain ⟨d0, hd0⟩ := indRows_present hds hilsLen rows x (dI hx)
      obtain ⟨d1, hd1⟩ := foldl_update_isSome (fun c : inductive.Ctor => c.d.name) (ctorRow i.params) ctors.val
        ⟨d0, hd0⟩
      obtain ⟨d2, hd2⟩ := foldl_update_isSome (fun d : env.Decl => d.name) (fun d => d) decls.val ⟨d1, hd1⟩
      exact ⟨d2, (hEO.table.map _).trans (congrArg Result.ok hd2)⟩
    have hkeys : ArenaExtends input3.env.name_keys out.env.name_keys := by
      have h1 := ArenaExtends.of_index (by rw [he2]; exact hnt3.2.1) hntO.2.1 hkeysO
      rw [he2] at h1
      rw [hkF]
      exact h1
    obtain ⟨used1, input5, hinst5, hval5, hmem5⟩ := hcalls
    have hspell := check_block_spelled hntI hrecE hfr hrrn he2 T hgi hinst5 hp hval5 hkeys
      (fun n d hd => ⟨d, hkeepOut n d (Result.ok_injective ((hE3.table.map n).symm.trans hd))⟩)
    exact block_tail_declsClosed hbv hclosed hEI hinst5 hval5 hmem5 hokO hlwO hinstO hEO hresO hindF (hdc4 hdcI)
      (hDep hdcI).1 hlitOut hkeepO (fun n hn => taken_false_rows hEI.table (htk n hn)) hnew hindMeta
      ((hxN02.trans hxNO).trans hxNF) hspell
  refine ⟨hokF, hlwF, hinstF, (hxN02.trans hxNO).trans hxNF, (hxL02.trans hxLO).trans hxLF,
    by rw [hnO]; exact hnm02.trans hnmO, hntF hntO,
    by rw [known_new_name_map hmO, hknO, he2, hK3, hKI], hstF,
    -- the positive verdicts come from the entry's stores, whose receipts reach the output: its rows keep the entry's
    HolderOK.of_provenance (ev := inp2.env) (s := inp2.checks) (base := inp2.base_verdicts) (by rw [he2]; exact hhold2)
      (by
        rw [he2, hb2]
        exact HolderOK.grow hbase3 hxN2 hxL2 (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _))
      (by rw [hckO]; exact hfromO) (hxNO.trans hxNF) (hxLO.trans hxLF) (by rw [hkF]; exact hkeysO)
      (IndexExtends.of_extends (by rw [hnO]; exact hnmO)) (rowsKept_of_rows (by rw [he2]; exact hE3.table) hEF.table ?keep),
    hDC, _, hEF, ⟨?keep, ?fresh⟩, hDep⟩
  case keep =>
    intro n d hd
    exact Result.ok_injective ((hEF.table.map n).symm.trans (hkeepOut n d hd))
  case fresh =>
    intro n d hd hn
    have hind : ∀ ik ∈ inds.val.zip ils.val,
        ik.1.d.name ∈ blockNames inds.val ctors.val ([]) ++ recnames.val := fun ik hik => by
      have hm := (List.of_mem_zip hik).1
      simp only [blockNames, List.mem_append, List.mem_map]
      exact .inl (.inl (.inl ⟨ik.1, hm, rfl⟩))
    rcases foldl_update_mem_or (·.name) (fun x => x) dsMeta _ n d hd with ⟨x, hx, hxn, -⟩ | ⟨h1, -⟩
    · obtain ⟨ik, hik, ⟨_, rfl⟩⟩ := forall₂_mem_right' hMeta hx
      rw [← hxn]
      exact hind ik hik
    rcases foldl_update_mem_or (·.name) (fun x => x) decls.val _ n d h1 with ⟨x, hx, hxn, -⟩ | ⟨h2, -⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [← hxn]
      exact List.mem_append_right _ (List.mem_of_getElem? (hDeclNames j hj))
    rcases foldl_update_mem_or (·.d.name) (ctorRow i.params) ctors.val _ n d h2 with
      ⟨c, hc, hcn, -⟩ | ⟨h3, -⟩
    · rw [← hcn]
      simp only [blockNames, List.mem_append, List.mem_map]
      exact .inl (.inl (.inr ⟨c, hc, rfl⟩))
    rcases foldl_update_mem_or (·.name) (fun x => x) ds _ n d h3 with ⟨x, hx, hxn, -⟩ | ⟨h4, -⟩
    · obtain ⟨ik, hik, ⟨_, _, _, rfl⟩⟩ := forall₂_mem_right' hds hx
      rw [← hxn]
      exact hind ik hik
    · rw [hn] at h4; cases h4


/-- `inductive::add_typed` (`inductive.rs:678-718`) on a typed block whose nested pass finds no nesting:
the block's types and constructors are read from the block, and the output satisfies the invariants, its
checking store satisfies the store invariant in every world authorizing its verdict map, its verdict map holds
receipts for its key, and its rows keep the
input's and add rows named by the block's types, constructors and recursor names. -/
theorem add_typed_flat_ok (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame) (hbv : BuiltinsValidateFrame)
    (hauth : AuthorizedMono) (hccr : ComputationRulesFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {block : declaration.InductiveBlock} {kn : nbe.Known}
    (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (unpacked : input.env.name_map.flat = none) (idle : input.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash input.views.local = Result.ok 0#usize)
    (checks : HolderOK input.t input.env input.checks.verdict_known input.checks.native)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (guard : ∀ W' ev', NativeOK W' ⟨input.checks, ev'⟩ → StoreInv W' Ghost.init input.checks ev')
    (hntI : NameTablesOK input.env)
    (h : inductive.add_typed input block = Result.ok (.Ok (), out)) :
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader)
      (input1 recorded input3 : parse.Input) (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested)
      (inp2 : parse.Input),
      (∀ ind ∈ inds.val, ∃ tyb ∈ block.types.val, IndFromBlock input block.params tyb ind) ∧
      (∀ c ∈ ctors.val, ∃ tyb ∈ block.types.val, ∃ cb ∈ tyb.constructors.val,
        CtorFromBlock input block.params tyb.signature.name cb c) ∧
      inductive.block_header input (alloc.vec.Vec.deref inds) = Result.ok (.Ok header, input1) ∧
      inductive.check_block input1 inds ctors header .Generated = Result.ok (.Ok (), out) ∧
      parse.Input.record_package_verdicts input1 = Result.ok recorded ∧
      (∃ input1' : parse.Input, InputFrame recorded input1' ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      (∃ (nst : inductive.Nested) (inp1' : parse.Input),
        inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) = Result.ok (.Ok nst, inp1') ∧
        inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2)) ∧
      (nst1.mapping.val = [] →
        StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
        ArenaExtends input.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends input.t.u.levels out.t.u.levels ∧
        ArenaExtends input.env.names out.env.names ∧ NameTablesOK out.env ∧
        nbe.Known.new out.env synthetic.Context.LIVE = nbe.Known.new input.env synthetic.Context.LIVE ∧
        (∀ W', NativeOK W' ⟨out.checks, out.env⟩ → StoreInv W' Ghost.init out.checks out.env) ∧
        HolderOK out.t out.env out.checks.verdict_known out.checks.native ∧
        (DepClosed input → Layered.Session.LiteralAdmission out → GenerateNestedOK → DeclsClosed out.t out.env) ∧
        ∃ R, EnvOK out.t out.env synthetic.Context.LIVE R ∧
          BlockRows rows R (blockNames inds.val ctors.val ([]) ++ recnames.val) ∧
          (DepClosed input → DepClosed out ∧ out.recording_deps = input.recording_deps ∧
            (input.recording_deps = false → out.dep_graph.owner = input.dep_graph.owner))) := by
  obtain ⟨inds, -, ctors, header, input1, hindsB, hctorsB, hbh, -, hcb, hlink1, hlen1, hlink2⟩ := add_typed_ok h
  obtain ⟨hnames, i0, hi0, hnp, -, hpl, hinp1⟩ := block_header_ok hbh
  obtain ⟨hsc, hok1, hlw1, hinst1, hxL⟩ := (terms_param_levels_steps hpl).ok hokI hlwI hinstI
  have hxN : ArenaExtends input.t.scope.nodes input1.t.scope.nodes := by rw [hsc]; exact ArenaExtends.refl _
  have he1 : input1.env = input.env := by rw [hinp1]
  have hck1 : input1.checks = input.checks := by rw [hinp1]
  have hnp' : header.np.val < 2 ^ 32 := by
    obtain ⟨tyb, -, -, hp0, -⟩ := hindsB i0 (List.mem_of_getElem? (by simpa [vec_deref_val] using hi0))
    rw [hnp, hp0]
    exact block.params.hBounds
  obtain ⟨recorded, input3, recnames, nst1, inp2, hrec, hres, hnest, hflat⟩ := check_block_flat_ok (input := input1) hNP hRA hbv hauth hccr vf hok1 hlw1 hinst1
    (by rw [he1]; exact hEI.grow hxN hlwI.mem hlw1.mem hxL) (by rw [he1]; exact hKI)
    (by rw [hinp1]; exact cached) (by rw [he1]; exact hclosed.of_cells (by rw [hsc]))
    (by rw [he1]; exact unpacked) (by rw [hinp1]; exact idle) (by rw [hinp1]; exact localLen)
    (by
      rw [he1, hck1]
      exact HolderOK.grow checks hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _))
    (by
      rw [he1, show input1.base_verdicts = input.base_verdicts by rw [hinp1]]
      exact HolderOK.grow base hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _))
    (by rw [hck1]; exact guard) (by rw [he1]; exact hntI) hnp' (by rw [hnames, vec_deref_val])
    (fun x hx => by
      obtain ⟨tyb, htyb, ⟨-, -, -, -, -, hp, ⟨nx, hnx⟩, -⟩, -⟩ := hindsB x hx
      rw [he1]
      exact ⟨hp, arenaCell_some_lt hntI.1 hnx⟩)
    (fun c hc => by
      obtain ⟨tyb, htyb, cb, hcb', ⟨-, -, -, -, -, hp, ⟨nx, hnx⟩, -⟩, -, -, hfl⟩ := hctorsB c hc
      rw [he1]
      exact ⟨hp, arenaCell_some_lt hntI.1 hnx, by rw [hfl]; exact Nat.le_of_lt cb.fields.hBounds⟩)
    hcb
  refine ⟨inds, ctors, header, input1, recorded, input3, recnames, nst1, inp2, hindsB, hctorsB, hbh, hcb, hrec, hres,
    hnest, fun hmap => ?_⟩
  obtain ⟨hokO, hlwO, hinstO, hxNO, hxLO, hnmO, hntO, hknO, hstO, hholdO, hdcO', R, hEO, hrowsO, hdepO⟩ := hflat hmap
  rw [he1] at hnmO hknO
  have hd1 : DepFields input1 input := by rw [hinp1]; exact DepFields.refl _
  have hdc1 : DepClosed input → DepClosed input1 := fun hdc =>
    DepClosed.grow hdc hokI hxN (fun n hn => by rw [hinp1]; exact hn) hd1.2.1 hd1.2.2.2 hd1.2.2.1
  refine ⟨hokO, hlwO, hinstO, hxN.trans hxNO, hxL.trans hxLO, hnmO, hntO, hknO, hstO, hholdO,
    fun hdc hlit hGNO => hdcO' (hdc1 hdc) hlit hGNO hlink1 hlen1 hlink2, R, hEO, hrowsO, fun hdc => ?_⟩
  obtain ⟨hdcO, hrO, hoO⟩ := hdepO (hdc1 hdc)
  exact ⟨hdcO, hrO.trans hd1.2.1, fun h0 => (hoO (hd1.2.1.trans h0)).trans hd1.2.2.2⟩

end Layered.Check
