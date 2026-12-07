import Layered.Check.RecordedStore
import Layered.Check.CheckBlockBasics
import Layered.Check.HolderTransport
import Layered.Check.ValidateAllDeps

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

/-- The tail of `inductive::check_block` (`inductive.rs:593-602`): the metadata rows replace the
formers' and `validate_all` revisits the names `used`. Once the input satisfies the environment
invariant over some rows, the metadata rows keep it, and every name of `used` has a row that is safe
when its text is reserved. -/
theorem block_tail_ok (hbv : BuiltinsValidateFrame) {inX input5 out : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {res : U32}
    {ils : alloc.vec.Vec U32} {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hinst : inductive.install_inductive_metadata inX (alloc.vec.Vec.deref inds) recursive reflexive nested res
      (alloc.vec.Vec.deref ils) = ok input5)
    (hval : inductive.validate_all input5 used = ok (.Ok (), out)) :
    ∀ R : U32 → Option env.Decl, StoreOK inX.t.u.levels inX.t.scope → LevelArenaWF inX.t.u.levels →
      InstOK inX.t → EnvOK inX.t inX.env synthetic.Context.LIVE R →
      res.val < arenaLen inX.t.u.levels → (∀ i ∈ inds.val, DeclFacts inX.t inX.env i.d) →
      ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
        out.checks = inX.checks ∧ out.env.names = inX.env.names ∧ out.env.name_map = inX.env.name_map ∧
        out.env.name_keys = inX.env.name_keys ∧ out.env.name_intern = inX.env.name_intern ∧
        (NameTablesOK inX.env → NameTablesOK out.env) ∧ StoreOK out.t.u.levels out.t.scope ∧
        LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
        ArenaExtends inX.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends inX.t.u.levels out.t.u.levels ∧
        EnvOK out.t out.env synthetic.Context.LIVE
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
        (DepClosed inX → DepClosed out ∧ out.recording_deps = inX.recording_deps ∧
          (inX.recording_deps = false → out.dep_graph.owner = inX.dep_graph.owner)) ∧
        ∀ n, SetMem used n →
          ∃ d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n
            = some d ∧ (∀ text, arenaCell out.env.names n.val = some text → text ∈ reservedTexts →
              d.unsafe_ = false ∧ d.«partial» = false) ∧
              ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t out.env ctx d = ok (.Ok (), t') := by
  intro R hokR hlwR hinstR hER hres' hfsR
  obtain ⟨hinp5, hn5, hm5, hk5, hi5, ds, hds, hE5⟩ := install_inductive_metadata_ok hinst hER hres'
    (fun i hi => hfsR i (by rw [vec_deref_val] at hi; exact hi))
  rw [vec_deref_val, vec_deref_val] at hds
  obtain ⟨hev6, hck6, hch6, hsafe6, hvalid6⟩ := validate_all_safe hval hE5.table hE5.namesWF
  have ht5 : input5.t = inX.t := by rw [hinp5]
  have hc5 : input5.checks = inX.checks := by rw [hinp5]
  obtain ⟨hok6, hlw6, hinst6, hxN6, hxL6⟩ :=
    hch6.grow hbv (by rw [ht5]; exact hokR) (by rw [ht5]; exact hlwR) (by rw [ht5]; exact hinstR)
  rw [ht5] at hxN6 hxL6
  have hE6 : EnvOK out.t out.env synthetic.Context.LIVE
      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) := by
    rw [hev6]; exact hE5.grow hxN6 hlwR.mem hlw6.mem hxL6
  refine ⟨ds, hds, by rw [hck6, hc5], by rw [hev6, hn5], by rw [hev6, hm5], by rw [hev6, hk5],
    by rw [hev6, hi5], fun hnt => hnt.congr (by rw [hev6, hn5]) (by rw [hev6, hm5]) (by rw [hev6, hk5])
      (by rw [hev6, hi5]), hok6, hlw6, hinst6, hxN6, hxL6, hE6, fun hdc4 => ?_, fun n hmem => ?_⟩
  · have hdc5 : DepClosed input5 :=
      DepClosed.grow hdc4 hokR (by rw [ht5]; exact ArenaExtends.refl _)
        (fun n hn => declared_of_rows hE5.table (by rw [hinp5]) hn (foldl_update_isSome _ _ _ (declared_rows hER.table hn)))
        (by rw [hinp5]) (by rw [hinp5]) (by rw [hinp5])
    obtain ⟨hdcO, hrO, hgO⟩ := validate_all_frame hbv hval hE5.table (by rw [ht5]; exact hokR) (by rw [ht5]; exact hlwR)
      (by rw [ht5]; exact hinstR) hdc5
    have hr5 : input5.recording_deps = inX.recording_deps := by rw [hinp5]
    have ho5 : input5.dep_graph.owner = inX.dep_graph.owner := by rw [hinp5]
    exact ⟨hdcO, hrO.trans hr5, fun h0 => (congrArg parse.DepGraph.owner (hgO (hr5.trans h0))).trans ho5⟩
  obtain ⟨d, hd, hs⟩ := hsafe6 n hmem
  obtain ⟨d', hd', t, t', c, hv⟩ := hvalid6 n hmem
  obtain rfl := Option.some.inj (hd.symm.trans hd')
  exact ⟨d, hd, fun text hc ht => hs text (by rw [← hev6]; exact hc) ht, t, t', c, by rw [hev6]; exact hv⟩

#print axioms block_tail_ok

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
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (unpacked : input.env.name_map.flat = none) (route : SpellingRouteTotal input)
    (checks : HolderOK input.t input.env input.checks.verdict_known input.checks.native)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (hntI : NameTablesOK input.env) (hnp : header.np.val < 2 ^ 32)
    (h : inductive.check_block input inds ctors header recursors = ok (.Ok (), out)) :
    ∃ (recorded : parse.Input) (ctx : synthetic.Context),
      parse.Input.record_package_verdicts input = ok recorded ∧ recorded.env = input.env ∧
      arenaCell recorded.t.scope.nodes = arenaCell input.t.scope.nodes ∧
      arenaCell recorded.t.u.levels = arenaCell input.t.u.levels ∧
      StoreOK recorded.t.u.levels recorded.t.scope ∧ LevelArenaWF recorded.t.u.levels ∧ InstOK recorded.t ∧
      EnvOK recorded.t input.env ctx rows ∧ VerdictsOK recorded.t input.env ctx recorded.checks.native ∧
      HolderOK recorded.t input.env recorded.checks.verdict_known recorded.checks.native ∧ CachedContextOK recorded ∧
      recorded.context_reset = false ∧
      recorded.context_source = (recorded.env.synthetic_installs, recorded.views.current, recorded.views.generation) ∧
      recorded.base_verdicts = input.base_verdicts ∧ recorded.views = input.views ∧
      inductive.check_block_closed recorded (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recursors = ok (.Ok ()) ∧
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (i0 : inductive.Ind)
      (used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (∀ rc ∈ suppliedRecs recursors, TermClosed input.t rc.d.ty ∧
        ∀ np ni nm nmin rules k ind, rc.d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, TermClosed input.t rule.rhs) ∧
      (blockNames inds.val ctors.val (suppliedRecs recursors)).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val (suppliedRecs recursors),
        env.Environment.taken input.env n = ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (arenaCell input.t.scope.nodes) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false)
            (inductive.literal_has_occ input.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.checks = recorded.checks ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK recorded.t input3.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input3.env synthetic.Context.LIVE = ok kn ∧
      inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) recursors = ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) ∧
      (∃ input1 : parse.Input, input1.t = recorded.t ∧ input1.env = input.env ∧ input1.checks = recorded.checks ∧
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = ok (recnames, input3)) ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧
      (∀ q, SetMem used q ↔ q ∈ blockNames inds.val ctors.val (suppliedRecs recursors)) ∧
      (recursors = .Generated →
        ∃ (used1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
          (input5 : parse.Input),
          (∀ q, SetMem used1 q ↔ SetMem used q ∨ q ∈ decls.val.map (·.name)) ∧
          inductive.install_inductive_metadata out4 (alloc.vec.Vec.deref inds) recursive reflexive nested res
            (alloc.vec.Vec.deref ils) = ok input5 ∧
          inductive.validate_all input5 used1 = ok (.Ok (), out)) ∧
      (∀ recs, recursors = .Export recs →
        (∀ i ∈ inds.val, i.recursive = recursive ∧ i.reflexive = reflexive) ∧
        ∃ input5 input6 : parse.Input,
          inductive.verify_recs out4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref decls)
            (alloc.vec.Vec.deref header.names) = ok (.Ok (), input5) ∧
          inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive nested res
            (alloc.vec.Vec.deref ils) = ok input6 ∧
          inductive.validate_all input6 used = ok (.Ok (), out)) ∧
      DepFields input3 input ∧
      ∃ (input1 : parse.Input) (s2 : Slice inductive.Ind) (s3 : Slice inductive.Ctor)
        (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
        inductive.check_block_literals recorded s2 s3 recursors = ok (r, input1) ∧
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = ok (recnames, input3) := by
  have hRN := recursorNamesFrame_of hRA
  obtain ⟨recorded, ctx, u, store, taken, ops, -, hr, capture, select, -, -, shape, -, clean, -, hokR, hlwR, hiR,
    heC, hn, hl, hvC, holder, hcl, -⟩ :=
    check_block_recorded vf hokI hlwI hinstI hEI cached hclosed unpacked route checks base h
  obtain ⟨ushape, -⟩ := input_context_progress capture
  obtain ⟨ureset, usource, -⟩ := input_context_cached cached capture
  obtain ⟨-, -, -, htk, -⟩ := package_store_fields select
  have he : recorded.env = input.env := by rw [shape, ushape]
  have hrr : recorded.context_reset = false := by rw [shape]; exact ureset
  have hrs : recorded.context_source = (recorded.env.synthetic_installs, recorded.views.current,
      recorded.views.generation) := by rw [shape]; exact usource
  have hrb : recorded.base_verdicts = input.base_verdicts := by rw [shape, ushape]
  have hrv : recorded.views = input.views := by rw [shape, ushape]
  have heR : EnvOK recorded.t input.env synthetic.Context.LIVE rows :=
    hEI.grow (fun i x hx => by rw [hn]; exact hx) hlwI.mem hlwR.mem (fun i x hx => by rw [hl]; exact hx)
  unfold inductive.check_block at h
  obtain ⟨recorded', hr', h⟩ := bind_eq_ok h
  cases Result.ok_injective (hr'.symm.trans hr)
  obtain ⟨r, -, h1⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h1)).1
  | Ok u0 =>
  cases u0
  refine ⟨recorded, ctx, hr, he, hn, hl, hokR, hlwR, hiR, heC, hvC, holder, clean, hrr, hrs, hrb, hrv, hcl, ?_⟩
  try simp only at h1
  obtain ⟨⟨r1, input1⟩, hlit, h2⟩ := bind_eq_ok h1
  try simp only [Aeneas.Std.uncurry_apply_pair] at h2
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h2)).1
  | Ok u1 =>
  cases u1
  try simp only at h2
  obtain ⟨s4, hs4, h3⟩ := bind_eq_ok h2
  have hS4 : ∀ x, s4 = .inl x → x.1 = input1 ∧ x.2.1 = recursors ∧
      ∃ sl : Slice inductive.Rec, sl.val = suppliedRecs recursors ∧
        inductive.reserve_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) sl = ok (.Ok x.2.2) := by
    intro x hx
    subst hx
    cases recursors with
    | Generated =>
      obtain ⟨s7, hs7, hs5⟩ := bind_eq_ok hs4
      obtain ⟨r2, hres, hs6⟩ := bind_eq_ok hs5
      cases r2 with
      | Err _ => cases Result.ok_injective hs6
      | Ok u =>
        cases Result.ok_injective hs6
        simp only [lift] at hs7
        cases Result.ok_injective hs7
        exact ⟨rfl, rfl, _, rfl, hres⟩
    | Export recs =>
      obtain ⟨r2, hres, hs6⟩ := bind_eq_ok hs4
      cases r2 with
      | Err _ => cases Result.ok_injective hs6
      | Ok u =>
        cases Result.ok_injective hs6
        exact ⟨rfl, rfl, _, vec_deref_val recs, hres⟩
  have hS4e : ∀ p, s4 = .inr p → ∃ e, p.1 = .Err e := by
    intro p hp
    subst hp
    cases recursors with
    | Generated =>
      obtain ⟨_, -, hs5⟩ := bind_eq_ok hs4
      obtain ⟨r2, -, hs6⟩ := bind_eq_ok hs5
      cases r2 with
      | Err e => cases Result.ok_injective hs6; exact ⟨e, rfl⟩
      | Ok _ => cases Result.ok_injective hs6
    | Export recs =>
      obtain ⟨r2, -, hs6⟩ := bind_eq_ok hs4
      cases r2 with
      | Err e => cases Result.ok_injective hs6; exact ⟨e, rfl⟩
      | Ok _ => cases Result.ok_injective hs6
  cases s4 with
  | inr p =>
    obtain ⟨e, he⟩ := hS4e p rfl
    have hp := Result.ok_injective h3
    subst hp
    cases he
  | inl x =>
  obtain ⟨input2, recursors1, used⟩ := x
  obtain ⟨h21, h22, sl, hsl, hres⟩ := hS4 _ rfl
  simp only at h21 h22
  subst input2
  subst recursors1
  try simp only at h3
  obtain ⟨i, hi, h4⟩ := bind_eq_ok h3
  obtain ⟨r3, hmeta, h5⟩ := bind_eq_ok h4
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
  | Ok u3 =>
  cases u3
  try simp only at h5
  obtain ⟨r4, hcp, h6⟩ := bind_eq_ok h5
  cases r4 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h6)).1
  | Ok u4 =>
  cases u4
  try simp only at h6
  obtain ⟨r5, -, h7⟩ := bind_eq_ok h6
  cases r5 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h7)).1
  | Ok u5 =>
  cases u5
  try simp only at h7
  obtain ⟨⟨recnames, input3⟩, hrrn, h8⟩ := bind_eq_ok h7
  try simp only [Aeneas.Std.uncurry_apply_pair] at h8
  obtain ⟨r6, hcrn, h9⟩ := bind_eq_ok h8
  cases r6 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h9)).1
  | Ok u6 =>
  cases u6
  try simp only at h9
  obtain ⟨⟨r7, input4⟩, hgn, h10⟩ := bind_eq_ok h9
  try simp only [Aeneas.Std.uncurry_apply_pair] at h10
  cases r7 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h10)).1
  | Ok val =>
  obtain ⟨generated, recursive, reflexive, nested, result, index_levels⟩ := val
  try simp only at h10
  -- the block checks
  obtain ⟨hcI, hcC, hcR⟩ := check_block_closed_ok hokR hcl
  rw [vec_deref_val] at hcI hcC
  obtain ⟨he1, ht1, hc1, hd1, -⟩ := check_block_literals_input hlit
  obtain ⟨hnd, htk, hused⟩ := reserve_names_sound hres
  rw [hsl, vec_deref_val, vec_deref_val] at hnd htk hused
  rw [he1, he] at htk
  have hi0 : inds.val[0]? = some i := by simpa using vec_index hi
  have hmeta' := check_ind_metadata_sound hmeta
  rw [vec_deref_val, vec_deref_val, vec_deref_val] at hmeta'
  have hcp' := check_ctor_params_sound (by rw [ht1]; exact hokR.terms.nodesWF) hnp
    (fun c hc => by
      rw [vec_deref_val] at hc
      obtain ⟨raw, hr, -⟩ := hcC c hc
      exact ⟨raw, by rw [ht1]; exact hr⟩) hcp
  rw [vec_deref_val, vec_deref_val, vec_deref_val, vec_deref_val, ht1, he1] at hcp'
  simp only [TermClosed, hn] at hcI hcC hcR
  simp only [hn, he] at hcp'
  -- the recursor names
  have hE1 : EnvOK input1.t input1.env synthetic.Context.LIVE rows := by rw [ht1, he1, he]; exact heR
  have hnt1 : NameTablesOK input1.env := by rw [he1, he]; exact hntI
  obtain ⟨hlenR, hinp3, hnx3, hE3⟩ := reserved_recursor_names_ok hrrn hE1
  obtain ⟨hKR, hnt3, hrecR, -⟩ := hRN _ _ _ _ hnt1 hrrn
  have hcrn' := check_recursor_names_sound hcrn
  rw [vec_deref_val, vec_deref_val, vec_deref_val] at hcrn'
  have ht3 : input3.t = recorded.t := by rw [hinp3]; exact ht1
  have hc3 : input3.checks = recorded.checks := by rw [hinp3]; exact hc1
  have hK3 : nbe.Known.new input3.env synthetic.Context.LIVE = ok kn := by
    rw [hKR, he1, he]; exact hKI
  rw [vec_deref_val] at hlenR
  rw [he1, he] at hnx3
  rw [ht1] at hE3
  refine ⟨input3, recnames, input4, generated, recursive, reflexive, nested, result, index_levels, i, used,
    hi0, hcI, hcC, fun rc hrc => ?_, hnd, htk, hmeta', hcp', hlenR, hcrn', ht3, hc3, hnx3, hE3, hK3, hgn,
    ⟨input1, ht1, he1.trans he, hc1, hrrn⟩, hnt3, hrecR, hused, fun hG => ?_, fun recs hE => ?_,
    by rw [hinp3]; exact hd1.trans (by rw [shape, ushape]; exact ⟨rfl, rfl, rfl, rfl⟩), input1, _, _, _, hlit, hrrn⟩
  · cases recursors with
    | Generated => cases hrc
    | Export rs =>
      obtain ⟨h1', h2'⟩ := hcR rs rfl rc hrc
      exact ⟨h1', h2'⟩
  · subst hG
    obtain ⟨iter, hiter, h11⟩ := bind_eq_ok h10
    obtain ⟨used1, hloop, h12⟩ := bind_eq_ok h11
    obtain ⟨input5, hinst, h13⟩ := bind_eq_ok h12
    obtain ⟨⟨r8, input6⟩, hval, h14⟩ := bind_eq_ok h13
    try simp only [Aeneas.Std.uncurry_apply_pair] at h14
    obtain ⟨r9, hme, h15⟩ := bind_eq_ok h14
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h15)
    have hval' : inductive.validate_all input5 used1 = ok (.Ok (), input6) := by
      cases r8 with
      | Err _ =>
        unfold core.result.Result.map_err at hme
        obtain ⟨_, _, hme⟩ := bind_eq_ok hme
        cases Result.ok_injective hme
      | Ok u8 => cases u8; exact hval
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hiter
    cases Result.ok_injective hiter
    have hu1 := check_block_loop_mem _ _ _ hloop
    exact ⟨used1, input5, fun q => by rw [hu1 q]; simp [sliceRest, alloc.vec.Vec.val], hinst, hval'⟩
  · subst hE
    obtain ⟨i1, hi1, h11⟩ := bind_eq_ok h10
    obtain ⟨⟨b, c'⟩, hany, h12⟩ := bind_eq_ok h11
    try simp only [Aeneas.Std.uncurry_apply_pair] at h12
    cases b with
    | true =>
      simp only [↓reduceIte] at h12
      unwind h12
      all_goals simp at h12
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h12
    have hflags : ∀ ind ∈ inds.val, ind.recursive = recursive ∧ ind.reflexive = reflexive := by
      unfold core.slice.Slice.iter at hi1
      cases Result.ok_injective hi1
      intro ind hind
      exact any_false (Q := fun i : inductive.Ind => i.recursive = recursive ∧ i.reflexive = reflexive)
        (p0 := (recursive, reflexive)) slice_pops
        (fun x b p' hx => by
          simp only [inductive.check_block.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool.call_mut] at hx
          try simp only [Aeneas.Std.uncurry_apply_pair] at hx
          split at hx
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
            exact ⟨rfl, fun hb => by cases hb⟩
          · rename_i hne
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
            exact ⟨rfl, fun hb => ⟨by simpa using hne, by simpa using hb⟩⟩) _ _ _ hany rfl ind
        (by simpa [sliceRest, vec_deref_val] using hind)
    obtain ⟨⟨r7, input5⟩, hvr, h13⟩ := bind_eq_ok h12
    try simp only [Aeneas.Std.uncurry_apply_pair] at h13
    obtain ⟨r8, hme, h14⟩ := bind_eq_ok h13
    cases r8 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h14)).1
    | Ok u8 =>
    cases u8
    try simp only at h14
    have hvr' : inductive.verify_recs input4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref generated)
        (alloc.vec.Vec.deref header.names) = ok (.Ok (), input5) := by
      cases r7 with
      | Err _ =>
        unfold core.result.Result.map_err at hme
        obtain ⟨_, _, hme⟩ := bind_eq_ok hme
        cases Result.ok_injective hme
      | Ok u7 => cases u7; exact hvr
    obtain ⟨input6, hinst, h15⟩ := bind_eq_ok h14
    obtain ⟨⟨r9, input7⟩, hval, h16⟩ := bind_eq_ok h15
    try simp only [Aeneas.Std.uncurry_apply_pair] at h16
    obtain ⟨r10, hme2, h17⟩ := bind_eq_ok h16
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h17)
    have hval' : inductive.validate_all input6 used = ok (.Ok (), input7) := by
      cases r9 with
      | Err _ =>
        unfold core.result.Result.map_err at hme2
        obtain ⟨_, _, hme2⟩ := bind_eq_ok hme2
        cases Result.ok_injective hme2
      | Ok u9 => cases u9; exact hval
    exact ⟨hflags, input5, input6, hvr', hinst, hval'⟩

#print axioms check_block_front

/-- `check_block_front` for generated recursors, with the metadata rows and `validate_all` read off. -/
theorem check_block_front_generated (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (unpacked : input.env.name_map.flat = none) (route : SpellingRouteTotal input)
    (checks : HolderOK input.t input.env input.checks.verdict_known input.checks.native)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (hntI : NameTablesOK input.env) (hnp : header.np.val < 2 ^ 32)
    (h : inductive.check_block input inds ctors header .Generated = ok (.Ok (), out)) :
    ∃ (recorded : parse.Input) (ctx : synthetic.Context),
      parse.Input.record_package_verdicts input = ok recorded ∧ recorded.env = input.env ∧
      arenaCell recorded.t.scope.nodes = arenaCell input.t.scope.nodes ∧
      arenaCell recorded.t.u.levels = arenaCell input.t.u.levels ∧
      StoreOK recorded.t.u.levels recorded.t.scope ∧ LevelArenaWF recorded.t.u.levels ∧ InstOK recorded.t ∧
      EnvOK recorded.t input.env ctx rows ∧ VerdictsOK recorded.t input.env ctx recorded.checks.native ∧
      HolderOK recorded.t input.env recorded.checks.verdict_known recorded.checks.native ∧ CachedContextOK recorded ∧
      recorded.context_reset = false ∧
      recorded.context_source = (recorded.env.synthetic_installs, recorded.views.current, recorded.views.generation) ∧
      recorded.base_verdicts = input.base_verdicts ∧ recorded.views = input.views ∧
      inductive.check_block_closed recorded (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated = ok (.Ok ()) ∧
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (i0 : inductive.Ind),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (blockNames inds.val ctors.val []).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val [], env.Environment.taken input.env n = ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (arenaCell input.t.scope.nodes) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false)
            (inductive.literal_has_occ input.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.checks = recorded.checks ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK recorded.t input3.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input3.env synthetic.Context.LIVE = ok kn ∧
      inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) .Generated = ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) ∧
      (∃ input1 : parse.Input, InputFrame recorded input1 ∧
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = ok (recnames, input3)) ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧ DepFields input3 input ∧
      (∃ (used1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
          (input5 : parse.Input),
        inductive.install_inductive_metadata out4 (alloc.vec.Vec.deref inds) recursive reflexive nested res
          (alloc.vec.Vec.deref ils) = ok input5 ∧
        inductive.validate_all input5 used1 = ok (.Ok (), out) ∧
        ∀ n, n ∈ blockNames inds.val ctors.val [] ∨ n ∈ decls.val.map (·.name) → SetMem used1 n) ∧
      SpellingRouteTotal input3 ∧
      (∀ R : U32 → Option env.Decl, StoreOK out4.t.u.levels out4.t.scope → LevelArenaWF out4.t.u.levels →
        InstOK out4.t → EnvOK out4.t out4.env synthetic.Context.LIVE R →
        res.val < arenaLen out4.t.u.levels → (∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d) →
        ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
          out.checks = out4.checks ∧ out.env.names = out4.env.names ∧ out.env.name_map = out4.env.name_map ∧
          out.env.name_keys = out4.env.name_keys ∧ out.env.name_intern = out4.env.name_intern ∧
          (NameTablesOK out4.env → NameTablesOK out.env) ∧ StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
          ArenaExtends out4.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends out4.t.u.levels out.t.u.levels ∧
          EnvOK out.t out.env synthetic.Context.LIVE
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
          (DepClosed out4 → DepClosed out ∧ out.recording_deps = out4.recording_deps ∧
            (out4.recording_deps = false → out.dep_graph.owner = out4.dep_graph.owner)) ∧
          ∀ n, n ∈ blockNames inds.val ctors.val [] ∨ n ∈ decls.val.map (·.name) →
            ∃ d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n
              = some d ∧ (∀ text, arenaCell out.env.names n.val = some text → text ∈ reservedTexts →
                d.unsafe_ = false ∧ d.«partial» = false) ∧
                ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t out.env ctx d = ok (.Ok (), t')) := by
  obtain ⟨recorded, ctx, hr, hre, hn, hl, hokR, hlwR, hiR, heC, hvC, holder, clean, hrr, hrs, hrb, hrv, hcl, input3, recnames, out4, decls, recursive, reflexive, nested, res, ils, i0, used, hi0, hcI, hcC, -, hnd, htk,
    hmeta', hcp', hlenR, hcrn', ht3, hc3, hnx3, hE3, hK3, hgn, -, hnt3, hrecR, hused, hG, -, hd3, input1, _, _, _, hlit, hrrn⟩ :=
    check_block_front hRA vf hokI hlwI hinstI hEI hKI cached hclosed unpacked route checks base hntI hnp h
  obtain ⟨used1, input5, hu1, hinst, hval⟩ := hG rfl
  have literalFrame := check_block_literals_input hlit
  have literalRoute : SpellingRouteTotal input1 := route.of_frame
    (literalFrame.2.2.2.1.1.trans hrv) (fun _ _ => by rw [literalFrame.1, hre])
  have generatedRoute := reserved_recursor_names_route literalRoute (by rw [literalFrame.1, hre]; exact hntI) hrrn
  refine ⟨recorded, ctx, hr, hre, hn, hl, hokR, hlwR, hiR, heC, hvC, holder, clean, hrr, hrs, hrb, hrv, hcl, input3, recnames, out4, decls, recursive, reflexive, nested, res, ils, i0, hi0, hcI, hcC, hnd, htk,
    hmeta', hcp', hlenR, hcrn', ht3, hc3, hnx3, hE3, hK3, hgn, ⟨input1, check_block_literals_input hlit, hrrn⟩, hnt3,
    hrecR, hd3,
    ⟨used1, input5, hinst, hval, fun n hn => (hu1 n).mpr (hn.imp (fun hn => (hused n).mpr hn) id)⟩, generatedRoute,
    fun R hokR hlwR hinstR hER hres' hfsR => ?_⟩
  obtain ⟨ds, hds, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hdep, hsafe⟩ :=
    block_tail_ok hbv hinst hval R hokR hlwR hinstR hER hres' hfsR
  exact ⟨ds, hds, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hdep, fun n hn => hsafe n
    ((hu1 n).mpr (hn.imp (fun hn => (hused n).mpr hn) id))⟩

#print axioms check_block_front_generated

/-- `inductive::check_block` (`inductive.rs:559-602`) on a block of generated recursors. The block's
types are closed, its names distinct and untaken, its metadata and constructor parameters uniform, and
its recursor names fresh; the recursor names are interned, keeping the environment invariant, the known
constants and the store invariant. When the nested pass finds no nested occurrence, the block is
`generate_inner`'s run on the input the pass leaves, which satisfies the invariants `generate_inner_ok`
reads; and once that run's output satisfies the environment invariant over some rows, the metadata rows
replacing the formers' keep it. The checking store at the input with the recursor names interned satisfies the
store invariant at its context. -/
theorem check_block_generated_ok (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (unpacked : input.env.name_map.flat = none) (idle : input.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash input.views.local = ok 0#usize)
    (checks : HolderOK input.t input.env input.checks.verdict_known input.checks.native)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (guard : ∀ W' ev', NativeOK W' ⟨input.checks, ev'⟩ → StoreInv W' Ghost.init input.checks ev')
    (hntI : NameTablesOK input.env) (hnp : header.np.val < 2 ^ 32)
    (h : inductive.check_block input inds ctors header .Generated = ok (.Ok (), out)) :
    ∃ recorded : parse.Input, parse.Input.record_package_verdicts input = ok recorded ∧ recorded.env = input.env ∧
      arenaCell recorded.t.scope.nodes = arenaCell input.t.scope.nodes ∧
      arenaCell recorded.t.u.levels = arenaCell input.t.u.levels ∧
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested) (inp2 out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (i0 : inductive.Ind),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (blockNames inds.val ctors.val []).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val [], env.Environment.taken input.env n = ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (arenaCell input.t.scope.nodes) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false)
            (inductive.literal_has_occ input.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.checks = recorded.checks ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK recorded.t input3.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input3.env synthetic.Context.LIVE = ok kn ∧
      CachedContextOK input3 ∧ input3.context_reset = false ∧
      input3.context_source = (input3.env.synthetic_installs, input3.views.current, input3.views.generation) ∧
      input3.env.name_map.flat = none ∧ input3.views.current = none ∧
      storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash input3.views.local = ok 0#usize ∧
      HolderOK input3.t input3.env input3.checks.verdict_known input3.checks.native ∧
      HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2 ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧ DepFields input3 input ∧
      StoreOK input3.t.u.levels input3.t.scope ∧ LevelArenaWF input3.t.u.levels ∧ InstOK input3.t ∧
      ArenaExtends input.t.scope.nodes input3.t.scope.nodes ∧ ArenaExtends input.t.u.levels input3.t.u.levels ∧
      (∃ input1' : parse.Input, InputFrame recorded input1' ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = ok (recnames, input3)) ∧
      inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) .Generated = ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) ∧
      (∃ (nst : inductive.Nested) (inp1' : parse.Input),
        inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) = ok (.Ok nst, inp1') ∧
        inductive.Nested.replace_ctors nst inp1' = ok (.Ok (), nst1, inp2)) ∧
      (nst1.mapping.val = [] → nested = 0#usize ∧
        inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref recnames) = ok (.Ok (decls, recursive, reflexive, res, ils), out4) ∧
          inp2 = { input3 with t := inp2.t, checks := inp2.checks } ∧
          ArenaExtends input3.t.scope.nodes inp2.t.scope.nodes ∧ ArenaExtends input3.t.u.levels inp2.t.u.levels ∧
          StoreOK inp2.t.u.levels inp2.t.scope ∧ LevelArenaWF inp2.t.u.levels ∧ InstOK inp2.t ∧
          HolderOK inp2.t input3.env inp2.checks.verdict_known inp2.checks.native ∧
          ∃ G', StoreInv (staticWorld inp2.t input3.env input3.context input3.context.known) G' inp2.checks
            input3.env) ∧
      (∀ R : U32 → Option env.Decl, StoreOK out4.t.u.levels out4.t.scope → LevelArenaWF out4.t.u.levels →
        InstOK out4.t → EnvOK out4.t out4.env synthetic.Context.LIVE R →
        res.val < arenaLen out4.t.u.levels → (∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d) →
        ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
          out.checks = out4.checks ∧ out.env.names = out4.env.names ∧ out.env.name_map = out4.env.name_map ∧
          out.env.name_keys = out4.env.name_keys ∧ out.env.name_intern = out4.env.name_intern ∧
          (NameTablesOK out4.env → NameTablesOK out.env) ∧ StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
          ArenaExtends out4.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends out4.t.u.levels out.t.u.levels ∧
          EnvOK out.t out.env synthetic.Context.LIVE
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
          (DepClosed out4 → DepClosed out ∧ out.recording_deps = out4.recording_deps ∧
            (out4.recording_deps = false → out.dep_graph.owner = out4.dep_graph.owner)) ∧
          ∀ n, n ∈ blockNames inds.val ctors.val [] ∨ n ∈ decls.val.map (·.name) →
            ∃ d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n
              = some d ∧ (∀ text, arenaCell out.env.names n.val = some text → text ∈ reservedTexts →
                d.unsafe_ = false ∧ d.«partial» = false) ∧
                ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t out.env ctx d = ok (.Ok (), t')) ∧
      (∃ (used1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
          (input5 : parse.Input),
        inductive.install_inductive_metadata out4 (alloc.vec.Vec.deref inds) recursive reflexive nested res
          (alloc.vec.Vec.deref ils) = ok input5 ∧
        inductive.validate_all input5 used1 = ok (.Ok (), out) ∧
        ∀ n, n ∈ blockNames inds.val ctors.val [] ∨ n ∈ decls.val.map (·.name) → SetMem used1 n) ∧
      ∃ G, StoreInv (staticWorld input3.t input3.env input3.context input3.context.known) G input3.checks input3.env := by
  obtain ⟨recorded, ctx, hr, hre, hn, hl, hokR, hlwR, hiR, -, -, holder, clean, hrr, hrs, hrb, hrv, -, input3, recnames,
    input4, generated, recursive, reflexive, nested, result, index_levels, i, hi0, hcI, hcC, hnd, htk, hmeta', hcp',
    hlenR, hcrn', ht3, hc3, hnx3, hE3, hK3, hgn, ⟨input1, hfr1, hrrn⟩, hnt3, hrecR, hd3, hcalls, _, htail⟩ :=
    check_block_front_generated hRA hbv vf hokI hlwI hinstI hEI hKI cached hclosed unpacked
      (SpellingRouteTotal.idle idle localLen) checks base
      hntI hnp h
  have hfr1' := hfr1
  obtain ⟨he1, ht1, hc1, hd1, hcx1, hsrc1, hrst1, hgen1, hbv1⟩ := hfr1
  have hnt1 : NameTablesOK input1.env := by rw [he1, hre]; exact hntI
  have hv1 : input1.views = input.views := hd1.1.trans hrv
  have hsp1 : ∀ text, parse.views.Input.spelling input1 text = parse.views.Input.spelling recorded text := by
    intro text
    unfold parse.views.Input.spelling parse.views.Input.visible_constant
    rw [he1, hd1.1]
  have hcache1 : CachedContextOK input1 := by
    obtain ⟨c1, c2, c3, c4⟩ := clean
    refine ⟨by rw [he1, hcx1]; exact c1, by rw [hcx1]; exact c2, by rw [hcx1, hgen1]; exact c3,
      fun hr0 hs0 text hst o hso => ?_⟩
    rw [he1, hcx1]
    refine c4 (by rw [← hrst1]; exact hr0) (by rw [← hsrc1, ← he1, ← hd1.1]; exact hs0) text hst o ?_
    rw [← hsp1]; exact hso
  obtain ⟨hcache3, hout3, hsyn3, hflat3, hdecl3, hxk3⟩ := reserved_recursor_names_cached hcache1 hnt1 hrrn
  have hv3 : input3.views = input.views := hd3.1
  have hrst3 : input3.context_reset = false := by rw [hout3]; exact hrst1.trans hrr
  have hsrc3 : input3.context_source = (input3.env.synthetic_installs, input3.views.current,
      input3.views.generation) := by
    rw [hsyn3, hv3, ← hv1, show input3.context_source = input1.context_source by rw [hout3], hsrc1, hrs, he1,
      hd1.1]
  have hflat3' : input3.env.name_map.flat = none := by rw [hflat3, he1, hre]; exact unpacked
  have hcur3 : input3.views.current = none := by rw [hv3]; exact idle
  have hloc3 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash input3.views.local = ok 0#usize := by rw [hv3]; exact localLen
  have hrows3 : RowsKept input.env input3.env := fun m d hd => ⟨d, by rw [hdecl3, he1, hre]; exact hd, RowKept.refl d⟩
  have hkeys3 : IndexExtends input.env.name_keys input3.env.name_keys := by
    rw [← hre, ← he1]; exact IndexExtends.of_extends hxk3
  have hhold3 : HolderOK input3.t input3.env input3.checks.verdict_known input3.checks.native := by
    rw [ht3, hc3]
    exact HolderOK.grow holder (ArenaExtends.refl _) (ArenaExtends.refl _) hkeys3 (IndexExtends.of_extends hnx3) hrows3
  have hbase3 : HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2 := by
    rw [show input3.base_verdicts = input.base_verdicts by rw [hout3, hbv1, hrb], ht3]
    exact HolderOK.grow base (fun i x hx => by rw [hn]; exact hx) (fun i x hx => by rw [hl]; exact hx) hkeys3
      (IndexExtends.of_extends hnx3) hrows3
  obtain ⟨hliveR, hER, hvR, G0, hst0⟩ := record_package_store_inv (rows := rows) vf hokI hlwI hinstI hEI cached
    hclosed unpacked (SpellingRouteTotal.idle idle localLen) guard checks base hr
  have hctx3 : input3.context = recorded.context := by rw [hout3]; exact hcx1
  have hxk3' : ArenaExtends input.env.name_keys input3.env.name_keys := by rw [← hre, ← he1]; exact hxk3
  have hst3 : StoreInv (staticWorld input3.t input3.env input3.context input3.context.known) G0 input3.checks
      input3.env := by
    rw [ht3, hc3, hctx3]
    exact storeInv_static_grow hliveR hER (hER.nonlive_grow hliveR hE3 hnx3) hnx3 hxk3' (fun _ _ h => h) hvR hst0
  obtain ⟨nst, nst1, inp1', inp2, hnew, hrc, hflat⟩ := generate_nested_flat hgn
  refine ⟨recorded, hr, hre, hn, hl, input3, recnames, nst1, inp2, input4, generated, recursive, reflexive, nested, result,
    index_levels, i, hi0, hcI, hcC, hnd, htk, hmeta', hcp', hlenR, hcrn', ht3, hc3, hnx3, hE3, hK3, hcache3, hrst3,
    hsrc3, hflat3', hcur3, hloc3, hhold3, hbase3, hnt3, hrecR, hd3,
    by rw [ht3]; exact hokR, by rw [ht3]; exact hlwR, by rw [ht3]; exact hiR,
    fun i x hx => by rw [ht3, hn]; exact hx, fun i x hx => by rw [ht3, hl]; exact hx, ⟨input1, hfr1', hrrn⟩, hgn,
    ⟨nst, inp1', hnew, hrc⟩, fun hmap => ?_, htail, hcalls, G0, hst3⟩
  obtain ⟨hnn, hgi⟩ := hflat hmap
  refine ⟨hnn, hgi, ?_⟩
  exact hNP rows input3 inp1' inp2 _ _ nst nst1 G0 (by rw [ht3]; exact hokR) (by rw [ht3]; exact hlwR)
    (by rw [ht3]; exact hiR) (by rw [ht3]; exact hE3) hflat3' hcur3 hloc3 hcache3 hrst3 hsrc3 hhold3 hbase3 hst3
    hnew hrc hmap
#print axioms check_block_generated_ok

/-- `inductive::check_block` (`inductive.rs:559-602`) on a block of supplied recursors: as with generated
recursors, the front facts and, when the nested pass finds no nested occurrence, `generate_inner`'s run on the
pass's input with the invariants `generate_inner_ok` reads; the supplied recursors are closed and their names
untaken, and the tail verifies them against the generated ones, installs the formers' metadata and validates the
block's names. -/
theorem check_block_export_ok (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    {recs : alloc.vec.Vec inductive.Rec}
    (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (unpacked : input.env.name_map.flat = none) (idle : input.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash input.views.local = ok 0#usize)
    (checks : HolderOK input.t input.env input.checks.verdict_known input.checks.native)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (guard : ∀ W' ev', NativeOK W' ⟨input.checks, ev'⟩ → StoreInv W' Ghost.init input.checks ev')
    (hntI : NameTablesOK input.env) (hnp : header.np.val < 2 ^ 32)
    (h : inductive.check_block input inds ctors header (.Export recs) = ok (.Ok (), out)) :
    ∃ recorded : parse.Input, parse.Input.record_package_verdicts input = ok recorded ∧ recorded.env = input.env ∧
      arenaCell recorded.t.scope.nodes = arenaCell input.t.scope.nodes ∧
      arenaCell recorded.t.u.levels = arenaCell input.t.u.levels ∧
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested) (inp2 out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (i0 : inductive.Ind),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (∀ rc ∈ recs.val, TermClosed input.t rc.d.ty ∧
        ∀ np ni nm nmin rules k ind, rc.d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, TermClosed input.t rule.rhs) ∧
      (blockNames inds.val ctors.val recs.val).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val recs.val, env.Environment.taken input.env n = ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (arenaCell input.t.scope.nodes) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false)
            (inductive.literal_has_occ input.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.checks = recorded.checks ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK recorded.t input3.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input3.env synthetic.Context.LIVE = ok kn ∧
      CachedContextOK input3 ∧ input3.context_reset = false ∧
      input3.context_source = (input3.env.synthetic_installs, input3.views.current, input3.views.generation) ∧
      input3.env.name_map.flat = none ∧ input3.views.current = none ∧
      storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash input3.views.local = ok 0#usize ∧
      HolderOK input3.t input3.env input3.checks.verdict_known input3.checks.native ∧
      HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2 ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧ DepFields input3 input ∧
      StoreOK input3.t.u.levels input3.t.scope ∧ LevelArenaWF input3.t.u.levels ∧ InstOK input3.t ∧
      ArenaExtends input.t.scope.nodes input3.t.scope.nodes ∧ ArenaExtends input.t.u.levels input3.t.u.levels ∧
      (∃ input1' : parse.Input, InputFrame recorded input1' ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = ok (recnames, input3)) ∧
      inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) (.Export recs) = ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) ∧
      (∃ (nst : inductive.Nested) (inp1' : parse.Input),
        inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) = ok (.Ok nst, inp1') ∧
        inductive.Nested.replace_ctors nst inp1' = ok (.Ok (), nst1, inp2)) ∧
      (nst1.mapping.val = [] → nested = 0#usize ∧
        inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref recnames) = ok (.Ok (decls, recursive, reflexive, res, ils), out4) ∧
          inp2 = { input3 with t := inp2.t, checks := inp2.checks } ∧
          ArenaExtends input3.t.scope.nodes inp2.t.scope.nodes ∧ ArenaExtends input3.t.u.levels inp2.t.u.levels ∧
          StoreOK inp2.t.u.levels inp2.t.scope ∧ LevelArenaWF inp2.t.u.levels ∧ InstOK inp2.t ∧
          HolderOK inp2.t input3.env inp2.checks.verdict_known inp2.checks.native ∧
          ∃ G', StoreInv (staticWorld inp2.t input3.env input3.context input3.context.known) G' inp2.checks
            input3.env) ∧
      (∀ i ∈ inds.val, i.recursive = recursive ∧ i.reflexive = reflexive) ∧
      ∃ (input5 input6 : parse.Input)
        (used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
        (∀ q, SetMem used q ↔ q ∈ blockNames inds.val ctors.val recs.val) ∧
        inductive.verify_recs out4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref decls)
          (alloc.vec.Vec.deref header.names) = ok (.Ok (), input5) ∧
        inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive nested res
          (alloc.vec.Vec.deref ils) = ok input6 ∧
        inductive.validate_all input6 used = ok (.Ok (), out) := by
  obtain ⟨recorded, ctx, hr, hre, hn, hl, hokR, hlwR, hiR, -, -, holder, clean, hrr, hrs, hrb, hrv, -, input3, recnames,
    input4, generated, recursive, reflexive, nested, result, index_levels, i, used, hi0, hcI, hcC, hcR, hnd, htk, hmeta',
    hcp', hlenR, hcrn', ht3, hc3, hnx3, hE3, hK3, hgn, -, hnt3, hrecR, hused, -, hExp, hd3, input1, _, _, _, hlit, hrrn⟩ :=
    check_block_front hRA vf hokI hlwI hinstI hEI hKI cached hclosed unpacked
      (SpellingRouteTotal.idle idle localLen) checks base hntI hnp h
  have hfr1 := check_block_literals_input hlit
  have hfr1' := hfr1
  obtain ⟨he1, ht1, hc1, hd1, hcx1, hsrc1, hrst1, hgen1, hbv1⟩ := hfr1
  have hnt1 : NameTablesOK input1.env := by rw [he1, hre]; exact hntI
  have hv1 : input1.views = input.views := hd1.1.trans hrv
  have hsp1 : ∀ text, parse.views.Input.spelling input1 text = parse.views.Input.spelling recorded text := by
    intro text
    unfold parse.views.Input.spelling parse.views.Input.visible_constant
    rw [he1, hd1.1]
  have hcache1 : CachedContextOK input1 := by
    obtain ⟨c1, c2, c3, c4⟩ := clean
    refine ⟨by rw [he1, hcx1]; exact c1, by rw [hcx1]; exact c2, by rw [hcx1, hgen1]; exact c3,
      fun hr0 hs0 text hst o hso => ?_⟩
    rw [he1, hcx1]
    refine c4 (by rw [← hrst1]; exact hr0) (by rw [← hsrc1, ← he1, ← hd1.1]; exact hs0) text hst o ?_
    rw [← hsp1]; exact hso
  obtain ⟨hcache3, hout3, hsyn3, hflat3, hdecl3, hxk3⟩ := reserved_recursor_names_cached hcache1 hnt1 hrrn
  have hv3 : input3.views = input.views := hd3.1
  have hrst3 : input3.context_reset = false := by rw [hout3]; exact hrst1.trans hrr
  have hsrc3 : input3.context_source = (input3.env.synthetic_installs, input3.views.current,
      input3.views.generation) := by
    rw [hsyn3, hv3, ← hv1, show input3.context_source = input1.context_source by rw [hout3], hsrc1, hrs, he1,
      hd1.1]
  have hflat3' : input3.env.name_map.flat = none := by rw [hflat3, he1, hre]; exact unpacked
  have hcur3 : input3.views.current = none := by rw [hv3]; exact idle
  have hloc3 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash input3.views.local = ok 0#usize := by rw [hv3]; exact localLen
  have hrows3 : RowsKept input.env input3.env := fun m d hd => ⟨d, by rw [hdecl3, he1, hre]; exact hd, RowKept.refl d⟩
  have hkeys3 : IndexExtends input.env.name_keys input3.env.name_keys := by
    rw [← hre, ← he1]; exact IndexExtends.of_extends hxk3
  have hhold3 : HolderOK input3.t input3.env input3.checks.verdict_known input3.checks.native := by
    rw [ht3, hc3]
    exact HolderOK.grow holder (ArenaExtends.refl _) (ArenaExtends.refl _) hkeys3 (IndexExtends.of_extends hnx3) hrows3
  have hbase3 : HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2 := by
    rw [show input3.base_verdicts = input.base_verdicts by rw [hout3, hbv1, hrb], ht3]
    exact HolderOK.grow base (fun i x hx => by rw [hn]; exact hx) (fun i x hx => by rw [hl]; exact hx) hkeys3
      (IndexExtends.of_extends hnx3) hrows3
  obtain ⟨hliveR, hER, hvR, G0, hst0⟩ := record_package_store_inv (rows := rows) vf hokI hlwI hinstI hEI cached
    hclosed unpacked (SpellingRouteTotal.idle idle localLen) guard checks base hr
  have hctx3 : input3.context = recorded.context := by rw [hout3]; exact hcx1
  have hxk3' : ArenaExtends input.env.name_keys input3.env.name_keys := by rw [← hre, ← he1]; exact hxk3
  have hst3 : StoreInv (staticWorld input3.t input3.env input3.context input3.context.known) G0 input3.checks
      input3.env := by
    rw [ht3, hc3, hctx3]
    exact storeInv_static_grow hliveR hER (hER.nonlive_grow hliveR hE3 hnx3) hnx3 hxk3' (fun _ _ h => h) hvR hst0
  obtain ⟨nst, nst1, inp1', inp2, hnew, hrc, hflat⟩ := generate_nested_flat (generate_nested_export hgn)
  refine ⟨recorded, hr, hre, hn, hl, input3, recnames, nst1, inp2, input4, generated, recursive, reflexive, nested, result,
    index_levels, i, hi0, hcI, hcC, hcR, hnd, htk, hmeta', hcp', hlenR, hcrn', ht3, hc3, hnx3, hE3, hK3, hcache3, hrst3,
    hsrc3, hflat3', hcur3, hloc3, hhold3, hbase3, hnt3, hrecR, hd3,
    by rw [ht3]; exact hokR, by rw [ht3]; exact hlwR, by rw [ht3]; exact hiR,
    fun i x hx => by rw [ht3, hn]; exact hx, fun i x hx => by rw [ht3, hl]; exact hx, ⟨input1, hfr1', hrrn⟩, hgn,
    ⟨nst, inp1', hnew, hrc⟩, fun hmap => ?_, ?_⟩
  rotate_left
  · obtain ⟨hrr', input5, input6, hvr, hmeta5, hval⟩ := hExp recs rfl
    exact ⟨hrr', input5, input6, used, hused, hvr, hmeta5, hval⟩
  obtain ⟨hnn, hgi⟩ := hflat hmap
  refine ⟨hnn, hgi, ?_⟩
  exact hNP rows input3 inp1' inp2 _ _ nst nst1 G0 (by rw [ht3]; exact hokR) (by rw [ht3]; exact hlwR)
    (by rw [ht3]; exact hiR) (by rw [ht3]; exact hE3) hflat3' hcur3 hloc3 hcache3 hrst3 hsrc3 hhold3 hbase3 hst3
    hnew hrc hmap
#print axioms check_block_export_ok


end Layered.Check
