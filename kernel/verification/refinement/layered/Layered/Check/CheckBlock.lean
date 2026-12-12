import Layered.Check.RecordedStore
import Layered.Check.CheckBlockBasics
import Layered.Check.HolderTransport
import Layered.Check.ValidateAllDeps
import Layered.Check.BlockNameMap

/-!
# Checking an Inductive Block

Verdict recording supplies the input for the block's closedness and literal checks. Recursor name reservation preserves the recorded map. After generation, the inductive metadata rows replace the formers' rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The recursor records a block supplies. -/
def suppliedRecs : inductive.BlockRecords → List inductive.Rec
  | .Generated => []
  | .Export recs => recs.val

private theorem string_support_context {a b : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support a = Result.ok (r, b)) :
    b.context = a.context := by
  obtain ⟨_, rfl⟩ := string_literal_support_package h
  rfl

private theorem dependency_walk_context :
    ∀ todo a out, parse.Input.check_dependencies_loop_loop todo a = Result.ok out →
      out.2.1.context = a.context := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo a out h
  unwind h using [string_support_context]
  all_goals first
    | (cases Result.ok_injective h; first | rfl | assumption)
    | (have same := ih _ _ _ h; first | exact same | exact same.trans ‹_›)

private theorem monotonic_walk_context :
    ∀ todo a out, parse.Input.check_dependencies_monotonic_loop_loop todo a = Result.ok out →
      out.2.1.context = a.context := by
  partial_induct parse.Input.check_dependencies_monotonic_loop_loop
  intro loop ih todo a out h
  unwind h using [string_support_context]
  all_goals first
    | (cases Result.ok_injective h; first | rfl | assumption)
    | (have same := ih _ _ _ h; first | exact same | exact same.trans ‹_›)

private theorem mark_dependency_context {a b : parse.Input} {root : U32} {old : Bool}
    (h : parse.Input.mark_dependency a root = Result.ok (old, b)) :
    b.context = a.context := by
  unfold parse.Input.mark_dependency at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

private theorem check_dependency_context {a b : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies a root = Result.ok (r, b)) :
    b.context = a.context := by
  unfold parse.Input.check_dependencies at h
  cases hrec : a.recording_deps with
  | false =>
    simp only [hrec, Bool.false_eq_true, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨old, marked⟩, hmark, h⟩ := bind_eq_ok h
    have same := mark_dependency_context hmark
    cases old with
    | true => cases Result.ok_injective h; exact same
    | false =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _, _⟩, hwalk, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact (dependency_walk_context _ _ _ hwalk).trans same
  | true =>
    simp only [hrec, ↓reduceIte] at h
    obtain ⟨old, -, h⟩ := bind_eq_ok h
    cases old with
    | true => cases Result.ok_injective h; rfl
    | false =>
      unfold parse.Input.check_dependencies_monotonic at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨res, _, _⟩, hwalk, h⟩ := bind_eq_ok h
      have same := monotonic_walk_context _ _ _ hwalk
      cases res <;> simp only [core.result.Result.is_err, bind_ok] at h
      · cases Result.ok_injective h; exact same
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact same

private theorem validate_rules_context {n0 : U32} {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (inp : parse.Input) out,
      inductive.validate_all_loop0_loop0 iter inp n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o = Result.ok out →
      (litOut out).context = inp.context := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter inp out h
  unwind h using [check_dependency_context]
  all_goals first
    | (cases Result.ok_injective h; first | rfl | assumption)
    | (have same := ih _ _ _ h; first | exact same | exact same.trans ‹_›)

private theorem validate_rules_context' {n0 : U32}
    {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)}
    {iter : core.slice.iter.Iter env.Rule} {inp : parse.Input} {out}
    (h : inductive.validate_all_loop0_loop0 iter inp n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o = Result.ok out) :
    (litOut out).context = inp.context :=
  validate_rules_context _ _ _ h

private theorem validate_loop_context :
    ∀ iter inp out, inductive.validate_all_loop0 iter inp = Result.ok out → out.2.context = inp.context := by
  partial_induct inductive.validate_all_loop0
  intro loop ih iter inp out h
  unwind h using [check_dependency_context, validate_rules_context']
  all_goals try simp only [litOut] at *
  all_goals first
    | (cases Result.ok_injective h; first | rfl | solve_by_elim [Eq.trans])
    | (have := ih _ _ _ h; solve_by_elim [Eq.trans])

/-- Validating the block keeps its captured context. -/
theorem validate_all_context {a b : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.validate_all a used = Result.ok (r, b)) : b.context = a.context := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  exact validate_loop_context _ _ _ h

/-- The tail of `inductive::check_block` (`inductive.rs:593-602`): the metadata rows replace the
formers' and `validate_all` revisits the names `used`. Once the input satisfies the environment
invariant over some rows, the metadata rows keep it, and every name of `used` has a row that is safe
when its text is reserved. -/
theorem block_tail_ok (hbv : BuiltinsValidateFrame) {inX input5 out : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {res : U32}
    {ils : alloc.vec.Vec U32} {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hinst : inductive.install_inductive_metadata inX (alloc.vec.Vec.deref inds) recursive reflexive nested res
      (alloc.vec.Vec.deref ils) = Result.ok input5)
    (hval : inductive.validate_all input5 used = Result.ok (.Ok (), out)) :
    ∀ R : U32 → Option env.Decl, StoreOK inX.t.u.levels inX.t.scope → LevelArenaWF inX.t.u.levels →
      InstOK inX.t → EnvOK inX.t inX.env inX.context R →
      res.val < arenaLen inX.t.u.levels → (∀ i ∈ inds.val, DeclFacts inX.t inX.env i.d) →
      ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
        out.package_verdicts = inX.package_verdicts ∧ out.env.names = inX.env.names ∧ out.env.name_map = inX.env.name_map ∧
        out.env.name_keys = inX.env.name_keys ∧ out.env.name_intern = inX.env.name_intern ∧
        (NameTablesOK inX.env → NameTablesOK out.env) ∧ StoreOK out.t.u.levels out.t.scope ∧
        LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
        TermArenasExtend inX.t.scope out.t.scope ∧ ArenaExtends inX.t.u.levels out.t.u.levels ∧
        EnvOK out.t out.env out.context
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
        (DepClosed inX → DepClosed out ∧ out.recording_deps = inX.recording_deps ∧
          (inX.recording_deps = false → out.stream_memo = inX.stream_memo)) ∧
        ∀ n, SetMem used n →
          ∃ d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n
            = some d ∧ (∀ text, arenaCell out.env.names n.val = some text → text ∈ reservedTexts →
              d.unsafe_ = false ∧ d.«partial» = false) ∧
              ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t out.env ctx d = Result.ok (.Ok (), t') := by
  intro R hokR hlwR hinstR hER hres' hfsR
  obtain ⟨hinp5, hn5, hm5, hk5, hi5, ds, hds, hE5⟩ := install_inductive_metadata_ok hinst hER hres'
    (fun i hi => hfsR i (by rw [vec_deref_val] at hi; exact hi))
  rw [vec_deref_val, vec_deref_val] at hds
  obtain ⟨hev6, hck6, hch6, hsafe6, hvalid6⟩ := validate_all_safe hval hE5.table hE5.namesWF
  have ht5 : input5.t = inX.t := by rw [hinp5]
  have hc5 : input5.package_verdicts = inX.package_verdicts := by rw [hinp5]
  obtain ⟨hok6, hlw6, hinst6, hxN6, hxL6⟩ :=
    hch6.grow hbv (by rw [ht5]; exact hokR) (by rw [ht5]; exact hlwR) (by rw [ht5]; exact hinstR)
  rw [ht5] at hxN6 hxL6
  have hE6 : EnvOK out.t out.env out.context
      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) := by
    have hctx : out.context = inX.context := (validate_all_context hval).trans (by rw [hinp5])
    rw [hev6, hctx]
    exact hE5.grow hxN6 hlwR.mem hlw6.mem hxL6
  refine ⟨ds, hds, by rw [hck6, hc5], by rw [hev6, hn5], by rw [hev6, hm5], by rw [hev6, hk5],
    by rw [hev6, hi5], fun hnt => hnt.congr (by rw [hev6, hn5]) (by rw [hev6, hm5]) (by rw [hev6, hk5])
      (by rw [hev6, hi5]), hok6, hlw6, hinst6, hxN6, hxL6, hE6, fun hdc4 => ?_, fun n hmem => ?_⟩
  · have hdc5 : DepClosed input5 :=
      DepClosed.grow hdc4 hokR (by rw [ht5]; exact TermArenasExtend.refl _)
        (fun n hn => declared_of_rows hE5.table (by rw [hinp5]) hn (foldl_update_isSome _ _ _ (declared_rows hER.table hn)))
        (by rw [hinp5]) (by rw [hinp5]) (by rw [hinp5])
    obtain ⟨hdcO, hrO, hgO⟩ := validate_all_frame hbv hval hE5.table (by rw [ht5]; exact hokR) (by rw [ht5]; exact hlwR)
      (by rw [ht5]; exact hinstR) hdc5
    have hr5 : input5.recording_deps = inX.recording_deps := by rw [hinp5]
    have ho5 : input5.stream_memo = inX.stream_memo := by rw [hinp5]
    exact ⟨hdcO, hrO.trans hr5, fun h0 => (hgO (hr5.trans h0)).trans ho5⟩
  obtain ⟨d, hd, hs⟩ := hsafe6 n hmem
  obtain ⟨d', hd', t, t', c, hv⟩ := hvalid6 n hmem
  obtain rfl := Option.some.inj (hd.symm.trans hd')
  exact ⟨d, hd, fun text hc ht => hs text (by rw [← hev6]; exact hc) ht, t, t', c, by rw [hev6]; exact hv⟩

#print axioms block_tail_ok

private theorem blockMapErrOk {T E F O : Type} {inst : core.ops.function.FnOnce O E F}
    {r : core.result.Result T E} {f : O} {v : T}
    (h : core.result.Result.map_err inst r f = Result.ok (.Ok v)) : r = .Ok v := by
  cases r with
  | Ok _ => cases Result.ok_injective h; rfl
  | Err _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

private theorem matchingRecursionFlags {inds : alloc.vec.Vec inductive.Ind} {recursive reflexive : Bool}
    {it it' : core.slice.iter.Iter inductive.Ind}
    (hi : core.slice.Slice.iter (alloc.vec.Vec.deref inds) = Result.ok it)
    (h : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      inductive.check_block_with_store.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool
      it (recursive, reflexive) = Result.ok (false, it')) :
    ∀ i ∈ inds.val, i.recursive = recursive ∧ i.reflexive = reflexive := by
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  have hall := any_false (Q := fun i : inductive.Ind => i.recursive = recursive ∧ i.reflexive = reflexive)
    (p0 := ((recursive, reflexive) : inductive.check_block_with_store.closure)) slice_pops
    (fun i b c hc => by
      change inductive.check_block_with_store.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool.call_mut
        (recursive, reflexive) i = Result.ok (b, c) at hc
      unfold inductive.check_block_with_store.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool.call_mut at hc
      cases hr : i.recursive <;> cases recursive <;> cases hf : i.reflexive <;> cases reflexive <;>
        (simp_all
         have hc' := Prod.mk.inj (Result.ok_injective hc)
         simp_all)) _ _ _ h rfl
  intro i hi
  exact hall i (by simpa only [sliceRest, List.drop_zero, vec_deref_val] using hi)

/-- `inductive::check_block` (`inductive.rs:559-602`), up to `generate_nested`, for generated or
supplied recursors. The closedness and literal checks use the input returned by verdict recording.
The block's types and supplied recursors are closed, its names distinct and
untaken, its metadata and constructor parameters uniform, and its recursor names fresh; the recursor
names are interned, keeping the environment invariant, the known constants, the store invariant and
the live receipts of the recorded map, and they are unreserved interned names. `generate_nested` runs on the input
with the recursor names. With generated recursors, the generated recursors' names join the names
`validate_all` revisits; with supplied ones, the block's flags match the computed ones and `verify_recs`
runs before the metadata rows. -/
theorem check_block_front (hRA : RecursorNamesAuthFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    {recursors : inductive.BlockRecords} (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env input.context rows)
    (hKI : nbe.Known.new input.env input.context = Result.ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (names : NameMapTotal input.env) (route : SpellingRouteTotal input)
    (checks : HolderOK input.t input.env input.package_verdicts.1 input.package_verdicts.2)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (hntI : NameTablesOK input.env) (hcI : input.env.compact_name_intern = none)
    (hnp : header.np.val < 2 ^ 32)
    (h : inductive.check_block input inds ctors header recursors = Result.ok (.Ok (), out)) :
    ∃ (store : nbe.Store) (recorded after : parse.Input) (checked : nbe.Store),
      parse.Input.take_package_store input = Result.ok (store, recorded) ∧
      inductive.check_block_with_store recorded store inds ctors header recursors = Result.ok (.Ok (), after, checked) ∧
      out = { after with package_verdicts := (checked.verdict_known, checked.native) } ∧ recorded.env = input.env ∧
      termCell recorded.t.scope = termCell input.t.scope ∧
      arenaCell recorded.t.u.levels = arenaCell input.t.u.levels ∧
      StoreOK recorded.t.u.levels recorded.t.scope ∧ LevelArenaWF recorded.t.u.levels ∧ InstOK recorded.t ∧
      EnvOK recorded.t input.env input.context rows ∧ VerdictsOK recorded.t input.env input.context store.native ∧
      HolderOK recorded.t input.env store.verdict_known store.native ∧ CachedContextOK recorded ∧
      recorded.base_verdicts = input.base_verdicts ∧ recorded.views = input.views ∧
      inductive.check_block_closed recorded (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recursors = Result.ok (.Ok ()) ∧
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (checks1 : nbe.Store) (i0 : inductive.Ind)
      (used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (∀ rc ∈ suppliedRecs recursors, TermClosed input.t rc.d.ty ∧
        ∀ np ni nm nmin rules k ind, rc.d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, TermClosed input.t rule.rhs) ∧
      (blockNames inds.val ctors.val (suppliedRecs recursors)).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val (suppliedRecs recursors),
        env.Environment.taken input.env n = Result.ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (termCell input.t.scope) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false)
            (inductive.literal_has_occ input.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.package_verdicts = recorded.package_verdicts ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK recorded.t input3.env input3.context rows ∧
      nbe.Known.new input3.env input3.context = Result.ok kn ∧
      inductive.generate_nested input3 store (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) recursors = Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4, checks1) ∧
      (∃ input1 : parse.Input, input1.t = recorded.t ∧ input1.env = input.env ∧ input1.package_verdicts = recorded.package_verdicts ∧
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧
      (∀ q, SetMem used q ↔ q ∈ blockNames inds.val ctors.val (suppliedRecs recursors)) ∧
      (recursors = .Generated →
        ∃ (used1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
          (input5 : parse.Input),
          (∀ q, SetMem used1 q ↔ SetMem used q ∨ q ∈ decls.val.map (·.name)) ∧
          inductive.install_inductive_metadata out4 (alloc.vec.Vec.deref inds) recursive reflexive nested res
            (alloc.vec.Vec.deref ils) = Result.ok input5 ∧
          inductive.validate_all input5 used1 = Result.ok (.Ok (), after) ∧ checked = checks1) ∧
      (∀ recs, recursors = .Export recs →
        (∀ i ∈ inds.val, i.recursive = recursive ∧ i.reflexive = reflexive) ∧
        ∃ input5 input6 : parse.Input,
          inductive.verify_recs out4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref decls)
            (alloc.vec.Vec.deref header.names) = Result.ok (.Ok (), input5) ∧
          inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive nested res
            (alloc.vec.Vec.deref ils) = Result.ok input6 ∧
          inductive.validate_all input6 used = Result.ok (.Ok (), after)) ∧
      DepFields input3 input ∧
      ∃ (input1 : parse.Input) (s2 : Slice inductive.Ind) (s3 : Slice inductive.Ctor)
        (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
        inductive.check_block_literals recorded s2 s3 recursors = Result.ok (r, input1) ∧
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3) := by
  unfold inductive.check_block at h
  obtain ⟨⟨store, recorded⟩, htaken, h⟩ := bind_eq_ok h
  obtain ⟨⟨answer, after, checked⟩, hblock, h⟩ := bind_eq_ok h
  simp only [parse.Input.return_package_verdicts, nbe.Store.into_verdicts, bind_ok] at h
  obtain ⟨hanswer, hout⟩ := Prod.mk.inj (Result.ok_injective h)
  subst answer

  obtain ⟨henv, hctx, _, _, hframe⟩ :=
    take_package_store_frame vf hokI hlwI hinstI cached.1 hclosed checks base htaken
  obtain ⟨hok, hlw, hinst, hE, hnodes, hlevels, hverdict, hholder, _, _⟩ := hframe hEI
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrecord⟩ := take_package_store_fields htaken
  have hcache : CachedContextOK recorded := by rw [hrecord]; exact cached
  have hdep : DepFields recorded input := by rw [hrecord]; exact DepFields.refl _
  have hbase : recorded.base_verdicts = input.base_verdicts := by rw [hrecord]
  have hviews : recorded.views = input.views := by rw [hrecord]

  have hbody := hblock
  unfold inductive.check_block_with_store at hbody
  obtain ⟨rClosed, hClosed, hbody⟩ := bind_eq_ok hbody
  cases rClosed with
  | Err _ => cases Result.ok_injective hbody
  | Ok _ =>
  obtain ⟨⟨rLit, input1⟩, hlit, hbody⟩ := bind_eq_ok hbody
  cases rLit with
  | Err _ => cases Result.ok_injective hbody
  | Ok _ =>
  obtain ⟨henv1, ht1, hp1, hd1, hc1, _, _⟩ := check_block_literals_input hlit
  obtain ⟨reserved, hreserved, hReserveTail⟩ := bind_eq_ok hbody
  have hshape : match reserved with
    | .inl (i, rs, used) => i = input1 ∧ rs = recursors ∧
        (blockNames inds.val ctors.val (suppliedRecs recursors)).Nodup ∧
        (∀ n ∈ blockNames inds.val ctors.val (suppliedRecs recursors),
          env.Environment.taken input1.env n = Result.ok false) ∧
        ∀ q, SetMem used q ↔ q ∈ blockNames inds.val ctors.val (suppliedRecs recursors)
    | .inr (r, _, _) => r ≠ .Ok () := by
    cases recursors <;> simp only [lift, bind_ok] at hreserved <;>
      obtain ⟨r, hr, hreserved⟩ := bind_eq_ok hreserved <;>
      cases r <;> cases Result.ok_injective hreserved
    all_goals first
      | exact fun h => by cases h
      | refine ⟨rfl, rfl, ?_⟩
        simpa [suppliedRecs, vec_deref_val, Array.to_slice, Std.Array.empty] using reserve_names_sound hr
  rcases reserved with ⟨input2, recursors1, used⟩ | ⟨rBad, _, _⟩
  · obtain ⟨hinput, hrecords, hnodup, htakenNames, hused⟩ := hshape
    subst input2 recursors1
    dsimp only at hReserveTail
    obtain ⟨i0, hi0, hbody⟩ := bind_eq_ok hReserveTail
    obtain ⟨rMeta, hMeta, hbody⟩ := bind_eq_ok hbody
    cases rMeta with
    | Err _ => cases Result.ok_injective hbody
    | Ok _ =>
    obtain ⟨rCtor, hCtor, hbody⟩ := bind_eq_ok hbody
    cases rCtor with
    | Err _ => cases Result.ok_injective hbody
    | Ok _ =>
    obtain ⟨rNested, _, hbody⟩ := bind_eq_ok hbody
    cases rNested with
    | Err _ => cases Result.ok_injective hbody
    | Ok _ =>
    obtain ⟨⟨recnames, input3⟩, hreserve, hbody⟩ := bind_eq_ok hbody
    obtain ⟨rRec, hRec, hbody⟩ := bind_eq_ok hbody
    cases rRec with
    | Err _ => cases Result.ok_injective hbody
    | Ok _ =>
    obtain ⟨⟨rGenerate, out4, checks1⟩, hgenerate, hbody⟩ := bind_eq_ok hbody
    rcases rGenerate with ⟨decls, recursive, reflexive, nested, res, ils⟩ | err
    · obtain ⟨hinds, hctors, hrecs⟩ := check_block_closed_ok hok hClosed
      have hdec : ∀ c ∈ (alloc.vec.Vec.deref ctors).val,
          ∃ raw, RawTermDenotes (termCell input1.t.scope) c.d.ty raw := by
        intro c hc
        obtain ⟨raw, hraw, _⟩ := hctors c hc
        exact ⟨raw, ht1.symm ▸ hraw⟩
      have hUniform := check_ctor_params_sound (by rw [ht1]; exact hok.terms.store) hnp hdec hCtor
      have hE1 : EnvOK recorded.t input1.env input.context rows := by rwa [henv1, henv]
      obtain ⟨hlen, hrecFrame, hxNames, hE3⟩ := reserved_recursor_names_ok hreserve hE1
      have hc3 : input3.context = input.context := by rw [hrecFrame]; exact hc1.trans hctx
      have hnames3 : ArenaExtends input.env.names input3.env.names := by
        rwa [henv1, henv] at hxNames
      obtain ⟨hkn, hnt3, hgood, _⟩ := recursorNamesFrame_of hRA input.context input1 input3
        (alloc.vec.Vec.deref header.names) recnames (by rwa [henv1, henv]) (by rwa [henv1, henv]) hreserve
      refine ⟨store, recorded, after, checked, htaken, hblock, hout.symm, henv, hnodes, hlevels, hok, hlw,
        hinst, hE, hverdict, hholder, hcache, hbase, hviews, hClosed,
        input3, recnames, out4, decls, recursive, reflexive, nested, res, ils, checks1, i0, used,
        vec_index_usize_eq hi0, ?_, ?_, ?_, hnodup, ?_, ?_, ?_,
        by simpa only [vec_deref_val] using hlen, ?_, by rw [hrecFrame]; exact ht1,
        by rw [hrecFrame]; exact hp1, hnames3, by rwa [hc3], by rwa [hc3, hkn, henv1, henv],
        hgenerate, ⟨input1, ht1, henv1.trans henv, hp1, hreserve⟩, hnt3, hgood, hused,
        ?generated, ?supplied, by rw [hrecFrame]; exact hd1.trans hdep, ⟨input1, _, _, _, hlit, hreserve⟩⟩
      · simpa only [TermClosed, hnodes, vec_deref_val] using hinds
      · simpa only [TermClosed, hnodes, vec_deref_val] using hctors
      · cases recursors with
        | Generated => exact fun _ h => by cases h
        | Export recs => simpa only [suppliedRecs, TermClosed, hnodes] using hrecs recs rfl
      · simpa only [henv1, henv] using htakenNames
      · simpa only [vec_deref_val] using check_ind_metadata_sound hMeta
      · simpa only [ht1, hnodes, henv1, henv, vec_deref_val] using hUniform
      · simpa only [vec_deref_val] using check_recursor_names_sound hRec
      case generated =>
        intro hRecursors
        subst recursors
        obtain ⟨iter, hiter, hbody⟩ := bind_eq_ok hbody
        obtain ⟨used1, hused1, hbody⟩ := bind_eq_ok hbody
        obtain ⟨input5, hinstall, hbody⟩ := bind_eq_ok hbody
        obtain ⟨⟨rVal, input6⟩, hvalidate, hbody⟩ := bind_eq_ok hbody
        obtain ⟨mapped, hmap, hbody⟩ := bind_eq_ok hbody
        obtain ⟨hmapped, hp⟩ := Prod.mk.inj (Result.ok_injective hbody)
        obtain ⟨hafter, hchecks⟩ := Prod.mk.inj hp
        have hval := blockMapErrOk (hmap.trans (congrArg Result.ok hmapped))
        subst rVal input6
        have hm := check_block_with_store_loop_mem _ _ _ hused1
        unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
          core.slice.Slice.iter at hiter
        cases Result.ok_injective hiter
        exact ⟨used1, input5, by simpa only [sliceRest, List.drop_zero, alloc.vec.Vec.val] using hm, hinstall, hvalidate, hchecks.symm⟩
      case supplied =>
        intro recs hRecursors
        subst recursors
        obtain ⟨iter, hiter, hbody⟩ := bind_eq_ok hbody
        obtain ⟨⟨bad, iter'⟩, hany, hbody⟩ := bind_eq_ok hbody
        cases bad with
        | true =>
          obtain ⟨_, -, hbody⟩ := bind_eq_ok hbody
          obtain ⟨_, -, hbody⟩ := bind_eq_ok hbody
          cases Result.ok_injective hbody
        | false =>
          have hflags := matchingRecursionFlags hiter hany
          obtain ⟨⟨rVer, input5⟩, hverify, hbody⟩ := bind_eq_ok hbody
          obtain ⟨mapped, hmap, hbody⟩ := bind_eq_ok hbody
          cases mapped with
          | Err _ => cases Result.ok_injective hbody
          | Ok u =>
            cases u
            have hverified := blockMapErrOk hmap
            obtain ⟨input6, hinstall, hbody⟩ := bind_eq_ok hbody
            obtain ⟨⟨rVal, input7⟩, hvalidate, hbody⟩ := bind_eq_ok hbody
            obtain ⟨mv, hmv, hbody⟩ := bind_eq_ok hbody
            obtain ⟨hmv', hp⟩ := Prod.mk.inj (Result.ok_injective hbody)
            have hval := blockMapErrOk (hmv.trans (congrArg Result.ok hmv'))
            have hafter := (Prod.mk.inj hp).1
            subst rVer rVal input7
            exact ⟨hflags, input5, input6, hverify, hinstall, hvalidate⟩
    · cases Result.ok_injective hbody
  · exact False.elim (hshape (Prod.mk.inj (Result.ok_injective hReserveTail)).1)

#print axioms check_block_front

/-- `check_block_front` for generated recursors, with the metadata rows and `validate_all` read off. -/
theorem check_block_front_generated (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame)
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
    (h : inductive.check_block input inds ctors header .Generated = Result.ok (.Ok (), out)) :
    ∃ (store : nbe.Store) (recorded after : parse.Input) (checked : nbe.Store),
      parse.Input.take_package_store input = Result.ok (store, recorded) ∧
      inductive.check_block_with_store recorded store inds ctors header .Generated = Result.ok (.Ok (), after, checked) ∧
      out = { after with package_verdicts := (checked.verdict_known, checked.native) } ∧ recorded.env = input.env ∧
      termCell recorded.t.scope = termCell input.t.scope ∧
      arenaCell recorded.t.u.levels = arenaCell input.t.u.levels ∧
      StoreOK recorded.t.u.levels recorded.t.scope ∧ LevelArenaWF recorded.t.u.levels ∧ InstOK recorded.t ∧
      EnvOK recorded.t input.env input.context rows ∧ VerdictsOK recorded.t input.env input.context store.native ∧
      HolderOK recorded.t input.env store.verdict_known store.native ∧ CachedContextOK recorded ∧
      recorded.base_verdicts = input.base_verdicts ∧ recorded.views = input.views ∧
      inductive.check_block_closed recorded (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated = Result.ok (.Ok ()) ∧
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (checks1 : nbe.Store) (i0 : inductive.Ind),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (blockNames inds.val ctors.val ([] : List _)).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val ([] : List _), env.Environment.taken input.env n = Result.ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (termCell input.t.scope) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false)
            (inductive.literal_has_occ input.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.package_verdicts = recorded.package_verdicts ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK recorded.t input3.env input3.context rows ∧
      nbe.Known.new input3.env input3.context = Result.ok kn ∧
      inductive.generate_nested input3 store (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) .Generated = Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4, checks1) ∧
      (∃ input1 : parse.Input, InputFrame recorded input1 ∧
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧ DepFields input3 input ∧
      (∃ (used1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
          (input5 : parse.Input),
        inductive.install_inductive_metadata out4 (alloc.vec.Vec.deref inds) recursive reflexive nested res
          (alloc.vec.Vec.deref ils) = Result.ok input5 ∧
        inductive.validate_all input5 used1 = Result.ok (.Ok (), after) ∧
        ∀ n, n ∈ blockNames inds.val ctors.val ([] : List _) ∨ n ∈ decls.val.map (·.name) → SetMem used1 n) ∧
      SpellingRouteTotal input3 ∧
      (∀ R : U32 → Option env.Decl, StoreOK out4.t.u.levels out4.t.scope → LevelArenaWF out4.t.u.levels →
        InstOK out4.t → EnvOK out4.t out4.env out4.context R →
        res.val < arenaLen out4.t.u.levels → (∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d) →
        ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
          after.package_verdicts = out4.package_verdicts ∧ after.env.names = out4.env.names ∧ after.env.name_map = out4.env.name_map ∧
          after.env.name_keys = out4.env.name_keys ∧ after.env.name_intern = out4.env.name_intern ∧
          (NameTablesOK out4.env → NameTablesOK after.env) ∧ StoreOK after.t.u.levels after.t.scope ∧ LevelArenaWF after.t.u.levels ∧ InstOK after.t ∧
          TermArenasExtend out4.t.scope after.t.scope ∧ ArenaExtends out4.t.u.levels after.t.u.levels ∧
          EnvOK after.t after.env after.context
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
          (DepClosed out4 → DepClosed out ∧ after.recording_deps = out4.recording_deps ∧
            (out4.recording_deps = false → after.stream_memo = out4.stream_memo)) ∧
          ∀ n, n ∈ blockNames inds.val ctors.val ([] : List _) ∨ n ∈ decls.val.map (·.name) →
            ∃ d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n
              = some d ∧ (∀ text, arenaCell after.env.names n.val = some text → text ∈ reservedTexts →
                d.unsafe_ = false ∧ d.«partial» = false) ∧
                ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t after.env ctx d = Result.ok (.Ok (), t')) ∧
      checked = checks1 := by
  obtain ⟨store, recorded, after, checked, htaken, hchecked, hout, henv, hnodes, hlevels, hstoreR,
    hlevelWF, hinstR, henvR, hvert, hholder, hcache, hbase, hviews, hclosedR, input3, recnames, out4,
    decls, recursive, reflexive, nested, res, ils, checks1, i0, used, hi0, hiClosed, hcClosed, -, hnodup, htakenNames,
    hiMeta, hcUniform, hlen, hfresh, hterms3, hpackage3, hnames3, henv3, hknown3, hgenerate, -, htables3,
    hgood3, hused, generated, -, hdep3, input1, _, _, _, hliterals, hreserve⟩ :=
    check_block_front hRA vf hokI hlwI hinstI hEI hKI cached hclosed names route checks base hntI hcI hnp h
  obtain ⟨used1, input5, hused1, hinstall, hvalidate, hchecks⟩ := generated rfl
  have literalFrame := check_block_literals_input hliterals
  have literalRoute : SpellingRouteTotal input1 :=
    route.of_frame (literalFrame.2.2.2.1.1.trans hviews) (fun _ _ => by rw [literalFrame.1, henv])
  have generatedRoute := reserved_recursor_names_route literalRoute
    (by rw [literalFrame.1, henv]; exact hntI) (by rw [literalFrame.1, henv]; exact hcI) hreserve
  have usedAll : ∀ n, n ∈ blockNames inds.val ctors.val ([] : List _) ∨
      n ∈ decls.val.map (·.name) → SetMem used1 n :=
    fun n hn => (hused1 n).mpr (hn.imp (fun hx => (hused n).mpr hx) id)
  refine ⟨store, recorded, after, checked, htaken, hchecked, hout, henv, hnodes, hlevels, hstoreR,
    hlevelWF, hinstR, henvR, hvert, hholder, hcache, hbase, hviews, hclosedR, input3, recnames, out4,
    decls, recursive, reflexive, nested, res, ils, checks1, i0, hi0, hiClosed, hcClosed, hnodup, htakenNames,
    hiMeta, hcUniform, hlen, hfresh, hterms3, hpackage3, hnames3, henv3, hknown3, hgenerate,
    ⟨input1, literalFrame, hreserve⟩, htables3, hgood3, hdep3, ⟨used1, input5, hinstall, hvalidate, usedAll⟩,
    generatedRoute, ?_, hchecks⟩
  intro R hok hlw hinst hEnv hres hfacts
  obtain ⟨ds, hds, hp, hn, hm, hk, hi, htables, hs, hl, hinst', hxN, hxL, hEnv', hdep, hsafe⟩ :=
    block_tail_ok hbv hinstall hvalidate R hok hlw hinst hEnv hres hfacts
  refine ⟨ds, hds, hp, hn, hm, hk, hi, htables, hs, hl, hinst', hxN, hxL, hEnv', ?_,
    fun n hn => hsafe n (usedAll n hn)⟩
  intro hclosed
  obtain ⟨hclosed', hrecord, hstream⟩ := hdep hclosed
  exact ⟨by rw [hout]; exact hclosed', hrecord, hstream⟩

#print axioms check_block_front_generated

private theorem reservedRecursorNamesTotalLoop :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out →
      NameTablesOK inp.env → inp.env.compact_name_intern = none → NameMapTotal inp.env →
      NameMapTotal out.2.env := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp names out h ht hc total
  obtain ⟨⟨next, _⟩, -, h⟩ := bind_eq_ok h
  cases next with
  | none => cases Result.ok_injective h; exact total
  | some _ =>
    obtain ⟨⟨_, _⟩, hname, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨ht', lookup, -, -⟩ := str_name_tables ht hc hname
    refine ih _ _ _ _ h ht' (str_name_compact hc hname) (fun text => ?_)
    rcases lookup text with same | ⟨_, _, _, found⟩
    · obtain ⟨o, ho⟩ := total text
      exact ⟨o, same.trans ho⟩
    · exact ⟨_, found⟩

private theorem reserveNamesEntry {rows : U32 → Option env.Decl} {input recorded input1 input3 : parse.Input}
    {store : nbe.Store} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (vf : VerifierFrame)
    (hstore : StoreOK input.t.u.levels input.t.scope) (hlevels : LevelArenaWF input.t.u.levels)
    (hinst : InstOK input.t) (hEnv : EnvOK input.t input.env input.context rows)
    (hcache : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (total : NameMapTotal input.env) (route : SpellingRouteTotal input)
    (checks : HolderOK input.t input.env input.package_verdicts.1 input.package_verdicts.2)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (htables : NameTablesOK input.env) (hcompact : input.env.compact_name_intern = none)
    (taken : parse.Input.take_package_store input = Result.ok (store, recorded))
    (hcacheR : CachedContextOK recorded) (hbaseR : recorded.base_verdicts = input.base_verdicts)
    (hframe : InputFrame recorded input1)
    (hreserve : inductive.reserved_recursor_names input1 names = Result.ok (recnames, input3))
    (ht3 : input3.t = recorded.t) (hnames : ArenaExtends input.env.names input3.env.names)
    (hEnv3 : EnvOK recorded.t input3.env input3.context rows) :
    CachedContextOK input3 ∧ NameMapTotal input3.env ∧
      HolderOK input3.t input3.env store.verdict_known store.native ∧
      HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2 ∧
      StoreOK input3.t.u.levels input3.t.scope ∧ LevelArenaWF input3.t.u.levels ∧ InstOK input3.t ∧
      TermArenasExtend input.t.scope input3.t.scope ∧ ArenaExtends input.t.u.levels input3.t.u.levels ∧
      ∃ G, StoreInv (staticWorld input3.t input3.env input3.context input3.context.known) G store input3.env := by
  obtain ⟨envR, ctxR, -, -, frameR⟩ :=
    take_package_store_frame vf hstore hlevels hinst hcache.1 hclosed checks base taken
  obtain ⟨hstoreR, hlevelsR, hinstR, hEnvR, -, hLv, hreceipts, hholder, hArenas, -⟩ := frameR hEnv
  obtain ⟨_, _, _, G, hstoreTaken⟩ := take_package_store_inv vf hstore hlevels hinst hEnv hcache hclosed
    total route checks base taken
  obtain ⟨env1, _, _, dep1, ctx1, gen1, base1⟩ := hframe
  have ctxCache : CachedContextOK input1 := by
    obtain ⟨resolved, dead, bound, spelling⟩ := hcacheR
    refine ⟨by rw [env1, ctx1]; exact resolved, by rw [ctx1]; exact dead,
      by rw [ctx1, gen1]; exact bound, fun text htext o ho => ?_⟩
    rw [env1, ctx1]
    refine spelling text htext o ?_
    unfold parse.views.Input.spelling parse.views.Input.visible_constant at ho ⊢
    rwa [env1, dep1.1] at ho
  have table1 : NameTablesOK input1.env := by rw [env1, envR]; exact htables
  have compact1 : input1.env.compact_name_intern = none := by rw [env1, envR]; exact hcompact
  have total1 : NameMapTotal input1.env := by rw [env1, envR]; exact total
  obtain ⟨cache3, inputEq, _, decls3, keys3⟩ := reserved_recursor_names_cached ctxCache table1 compact1 hreserve
  have read3 : NameMapTotal input3.env := by
    unfold inductive.reserved_recursor_names at hreserve
    obtain ⟨_, -, hreserve⟩ := bind_eq_ok hreserve
    exact reservedRecursorNamesTotalLoop _ input1 _ (recnames, input3) hreserve table1 compact1 total1
  have ctx3 : input3.context = input.context := by rw [inputEq]; exact ctx1.trans ctxR
  have hbase3 : input3.base_verdicts = input.base_verdicts := by rw [inputEq]; exact base1.trans hbaseR
  have hKeys : ArenaExtends input.env.name_keys input3.env.name_keys := by
    rw [← envR, ← env1]
    exact keys3
  have rows3 : RowsKept input.env input3.env := by
    intro n d hd
    exact ⟨d, by rw [decls3, env1, envR]; exact hd, RowKept.refl d⟩
  have hxN := hArenas.symm.extends hstore.terms.store hstoreR.terms.store
  have hxL : ArenaExtends input.t.u.levels recorded.t.u.levels := fun i l h => by rw [hLv]; exact h
  have bridgeN : TermArenasExtend input.t.scope input3.t.scope := ht3 ▸ hxN
  have bridgeL : ArenaExtends input.t.u.levels input3.t.u.levels := ht3 ▸ hxL
  refine ⟨cache3, read3, ?_, ?_, ht3 ▸ hstoreR, ht3 ▸ hlevelsR, ht3 ▸ hinstR, bridgeN, bridgeL, G, ?_⟩
  · rw [ht3]
    exact hholder.grow (.refl _) (.refl _) (.of_extends hKeys) (.of_extends hnames) rows3
  · rw [hbase3]
    exact base.grow bridgeN bridgeL (.of_extends hKeys) (.of_extends hnames) rows3
  · rw [ht3, ctx3]
    exact storeInv_static_grow hcache.2.1 hEnvR (by rwa [ctx3] at hEnv3) hnames hKeys
      (fun _ _ h => h) hreceipts hstoreTaken

/-- `inductive::check_block` (`inductive.rs:559-602`) on a block of generated recursors. The block's
types are closed, its names distinct and untaken, its metadata and constructor parameters uniform, and
its recursor names fresh; the recursor names are interned, keeping the environment invariant, the known
constants and the store invariant. When the nested pass finds no nested occurrence, the block is
`generate_inner`'s run on the input the pass leaves, which satisfies the invariants `generate_inner_ok`
reads; and once that run's output satisfies the environment invariant over some rows, the metadata rows
replacing the formers' keep it. The checking store at the input with the recursor names interned satisfies the
store invariant at its context. -/
theorem check_block_generated_ok (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame)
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
    (h : inductive.check_block input inds ctors header .Generated = Result.ok (.Ok (), out)) :
    ∃ (store : nbe.Store) (recorded after : parse.Input) (checked : nbe.Store),
      parse.Input.take_package_store input = Result.ok (store, recorded) ∧
      inductive.check_block_with_store recorded store inds ctors header .Generated = Result.ok (.Ok (), after, checked) ∧
      out = { after with package_verdicts := (checked.verdict_known, checked.native) } ∧ recorded.env = input.env ∧
      termCell recorded.t.scope = termCell input.t.scope ∧
      arenaCell recorded.t.u.levels = arenaCell input.t.u.levels ∧
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (checks1 : nbe.Store) (i0 : inductive.Ind),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (blockNames inds.val ctors.val ([] : List _)).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val ([] : List _), env.Environment.taken input.env n = Result.ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (termCell input.t.scope) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false)
            (inductive.literal_has_occ input.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.package_verdicts = recorded.package_verdicts ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK recorded.t input3.env input3.context rows ∧
      nbe.Known.new input3.env input3.context = Result.ok kn ∧
      CachedContextOK input3 ∧
      NameMapTotal input3.env ∧ SpellingRouteTotal input3 ∧
      HolderOK input3.t input3.env store.verdict_known store.native ∧
      HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2 ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧ DepFields input3 input ∧
      StoreOK input3.t.u.levels input3.t.scope ∧ LevelArenaWF input3.t.u.levels ∧ InstOK input3.t ∧
      TermArenasExtend input.t.scope input3.t.scope ∧ ArenaExtends input.t.u.levels input3.t.u.levels ∧
      (∃ input1' : parse.Input, InputFrame recorded input1' ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      inductive.generate_nested input3 store (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) .Generated = Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4, checks1) ∧
      (nested = 0#usize → inductive.may_have_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          .Generated = Result.ok false ∧
        inductive.generate input3 store (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4, checks1)) ∧
      (∀ R : U32 → Option env.Decl, StoreOK out4.t.u.levels out4.t.scope → LevelArenaWF out4.t.u.levels →
        InstOK out4.t → EnvOK out4.t out4.env out4.context R →
        res.val < arenaLen out4.t.u.levels → (∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d) →
        ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
          after.package_verdicts = out4.package_verdicts ∧ after.env.names = out4.env.names ∧ after.env.name_map = out4.env.name_map ∧
          after.env.name_keys = out4.env.name_keys ∧ after.env.name_intern = out4.env.name_intern ∧
          (NameTablesOK out4.env → NameTablesOK after.env) ∧ StoreOK after.t.u.levels after.t.scope ∧ LevelArenaWF after.t.u.levels ∧ InstOK after.t ∧
          TermArenasExtend out4.t.scope after.t.scope ∧ ArenaExtends out4.t.u.levels after.t.u.levels ∧
          EnvOK after.t after.env after.context
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
          (DepClosed out4 → DepClosed out ∧ after.recording_deps = out4.recording_deps ∧
            (out4.recording_deps = false → after.stream_memo = out4.stream_memo)) ∧
          ∀ n, n ∈ blockNames inds.val ctors.val ([] : List _) ∨ n ∈ decls.val.map (·.name) →
            ∃ d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n
              = some d ∧ (∀ text, arenaCell after.env.names n.val = some text → text ∈ reservedTexts →
                d.unsafe_ = false ∧ d.«partial» = false) ∧
                ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t after.env ctx d = Result.ok (.Ok (), t')) ∧
      (∃ (used1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
          (input5 : parse.Input),
        inductive.install_inductive_metadata out4 (alloc.vec.Vec.deref inds) recursive reflexive nested res
          (alloc.vec.Vec.deref ils) = Result.ok input5 ∧
        inductive.validate_all input5 used1 = Result.ok (.Ok (), after) ∧
        ∀ n, n ∈ blockNames inds.val ctors.val ([] : List _) ∨ n ∈ decls.val.map (·.name) → SetMem used1 n) ∧
      (∃ G, StoreInv (staticWorld input3.t input3.env input3.context input3.context.known) G store input3.env) ∧
      checked = checks1 := by
  obtain ⟨store, recorded, after, checked, htaken, hchecked, hout, henv, hnodes, hlevels, -, -, -, -, -,
    _, hcacheR, hbaseR, _, _, input3, recnames, out4, decls, recursive, reflexive, nested, res, ils, checks1,
    i0, hi0, hiClosed, hcClosed, hnodup, htakenNames, hiMeta, hcUniform, hlen, hfresh, hterms3, hpackage3,
    hnames3, henv3, hknown3, hgenerate, ⟨input1, hframe, hreserve⟩, htables3, hgood3, hdep3, hcalls, hroute3, htail, hchecks⟩ :=
    check_block_front_generated hRA hbv vf hokI hlwI hinstI hEI hKI cached hclosed names route checks base
      hntI hcI hnp h
  obtain ⟨hcache3, htotal3, hholder3, hbase3, hstore3, hlevels3, hinst3, hxN, hxL, hstoreInv⟩ :=
    reserveNamesEntry vf hokI hlwI hinstI hEI cached hclosed names route checks base hntI hcI htaken hcacheR
      hbaseR hframe hreserve hterms3 hnames3 henv3
  exact ⟨store, recorded, after, checked, htaken, hchecked, hout, henv, hnodes, hlevels, input3, recnames, out4,
    decls, recursive, reflexive, nested, res, ils, checks1, i0, hi0, hiClosed, hcClosed, hnodup, htakenNames,
    hiMeta, hcUniform, hlen, hfresh, hterms3, hpackage3, hnames3, henv3, hknown3, hcache3, htotal3, hroute3,
    hholder3, hbase3, htables3, hgood3, hdep3, hstore3, hlevels3, hinst3, hxN, hxL, ⟨input1, hframe, hreserve⟩,
    hgenerate, generate_nested_flat hgenerate, htail, hcalls, hstoreInv, hchecks⟩

#print axioms check_block_generated_ok

/-- A successful block check with generated recursors preserves total name-map lookups. -/
theorem check_block_generated_name_map_total {input out : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} (total : NameMapTotal input.env)
    (h : inductive.check_block input inds ctors header .Generated = Result.ok (.Ok (), out)) :
    NameMapTotal out.env := by
  unfold inductive.check_block at h
  obtain ⟨⟨store, recorded⟩, htake, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, checkedInput, checkedStore⟩, hcheck, h⟩ := bind_eq_ok h
  obtain ⟨after, hreturn, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have he : recorded.env = input.env := by
    unfold parse.Input.take_package_store at htake
    unwind htake
    all_goals (cases Result.ok_injective htake; rfl)
  have hout : after.env = checkedInput.env := by
    unfold parse.Input.return_package_verdicts at hreturn
    unwind hreturn
    all_goals (cases Result.ok_injective hreturn; rfl)
  rw [hout]
  exact check_block_store_generated_total hcheck (he.symm ▸ total)

/-- `inductive::check_block` (`inductive.rs:559-602`) on a block of supplied recursors: as with generated
recursors, the front facts and, when the nested pass finds no nested occurrence, `generate_inner`'s run on the
pass's input with the invariants `generate_inner_ok` reads; the supplied recursors are closed and their names
untaken, and the tail verifies them against the generated ones, installs the formers' metadata and validates the
block's names. -/
theorem check_block_export_ok (hRA : RecursorNamesAuthFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    {recs : alloc.vec.Vec inductive.Rec}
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
    (h : inductive.check_block input inds ctors header (.Export recs) = Result.ok (.Ok (), out)) :
    ∃ (store : nbe.Store) (recorded after : parse.Input) (checked : nbe.Store),
      parse.Input.take_package_store input = Result.ok (store, recorded) ∧
      inductive.check_block_with_store recorded store inds ctors header (.Export recs) = Result.ok (.Ok (), after, checked) ∧
      out = { after with package_verdicts := (checked.verdict_known, checked.native) } ∧ recorded.env = input.env ∧
      termCell recorded.t.scope = termCell input.t.scope ∧
      arenaCell recorded.t.u.levels = arenaCell input.t.u.levels ∧
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (checks1 : nbe.Store) (i0 : inductive.Ind),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (∀ rc ∈ recs.val, TermClosed input.t rc.d.ty ∧
        ∀ np ni nm nmin rules k ind, rc.d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, TermClosed input.t rule.rhs) ∧
      (blockNames inds.val ctors.val recs.val).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val recs.val, env.Environment.taken input.env n = Result.ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (termCell input.t.scope) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false)
            (inductive.literal_has_occ input.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.package_verdicts = recorded.package_verdicts ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK recorded.t input3.env input3.context rows ∧
      nbe.Known.new input3.env input3.context = Result.ok kn ∧
      CachedContextOK input3 ∧
      NameMapTotal input3.env ∧ SpellingRouteTotal input3 ∧
      HolderOK input3.t input3.env store.verdict_known store.native ∧
      HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2 ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧ DepFields input3 input ∧
      StoreOK input3.t.u.levels input3.t.scope ∧ LevelArenaWF input3.t.u.levels ∧ InstOK input3.t ∧
      TermArenasExtend input.t.scope input3.t.scope ∧ ArenaExtends input.t.u.levels input3.t.u.levels ∧
      (∃ input1' : parse.Input, InputFrame recorded input1' ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      inductive.generate_nested input3 store (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) (.Export recs) = Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4, checks1) ∧
      (nested = 0#usize → inductive.may_have_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (.Export recs) = Result.ok false ∧
        inductive.generate input3 store (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4, checks1)) ∧
      (∀ i ∈ inds.val, i.recursive = recursive ∧ i.reflexive = reflexive) ∧
      ∃ (input5 input6 : parse.Input)
        (used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
        (∀ q, SetMem used q ↔ q ∈ blockNames inds.val ctors.val recs.val) ∧
        inductive.verify_recs out4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref decls)
          (alloc.vec.Vec.deref header.names) = Result.ok (.Ok (), input5) ∧
        inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive nested res
          (alloc.vec.Vec.deref ils) = Result.ok input6 ∧
        inductive.validate_all input6 used = Result.ok (.Ok (), after) := by
  obtain ⟨store, recorded, after, checked, htaken, hchecked, hout, henv, hnodes, hlevels, -, -, -, -, -,
    _, hcacheR, hbaseR, hviews, _, input3, recnames, out4, decls, recursive, reflexive, nested, res, ils, checks1,
    i0, used, hi0, hiClosed, hcClosed, hrClosed, hnodup, htakenNames, hiMeta, hcUniform, hlen, hfresh, hterms3,
    hpackage3, hnames3, henv3, hknown3, hgenerate, -, htables3, hgood3, hused, -, exported, hdep3,
    input1, _, _, _, hliterals, hreserve⟩ :=
    check_block_front hRA vf hokI hlwI hinstI hEI hKI cached hclosed names route checks base hntI hcI hnp h
  have hframe := check_block_literals_input hliterals
  have literalRoute : SpellingRouteTotal input1 :=
    route.of_frame (hframe.2.2.2.1.1.trans hviews) (fun _ _ => by rw [hframe.1, henv])
  have hroute3 := reserved_recursor_names_route literalRoute
    (by rw [hframe.1, henv]; exact hntI) (by rw [hframe.1, henv]; exact hcI) hreserve
  obtain ⟨hcache3, htotal3, hholder3, hbase3, hstore3, hlevels3, hinst3, hxN, hxL, -⟩ :=
    reserveNamesEntry vf hokI hlwI hinstI hEI cached hclosed names route checks base hntI hcI htaken hcacheR
      hbaseR hframe hreserve hterms3 hnames3 henv3
  obtain ⟨hflags, input5, input6, hverify, hinstall, hvalidate⟩ := exported recs rfl
  exact ⟨store, recorded, after, checked, htaken, hchecked, hout, henv, hnodes, hlevels, input3, recnames, out4,
    decls, recursive, reflexive, nested, res, ils, checks1, i0, hi0, hiClosed, hcClosed, hrClosed, hnodup,
    htakenNames, hiMeta, hcUniform, hlen, hfresh, hterms3, hpackage3, hnames3, henv3, hknown3, hcache3, htotal3,
    hroute3, hholder3, hbase3, htables3, hgood3, hdep3, hstore3, hlevels3, hinst3, hxN, hxL,
    ⟨input1, hframe, hreserve⟩, hgenerate, generate_nested_flat hgenerate, hflags, input5, input6, used, hused,
    hverify, hinstall, hvalidate⟩

#print axioms check_block_export_ok


end Layered.Check
