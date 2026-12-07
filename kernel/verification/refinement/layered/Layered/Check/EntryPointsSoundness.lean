import Layered.Check.PoolGrowth
import Layered.Check.FlushBatchAdmit
import Layered.Check.FlushBatchPrep

/-!
# The M1 entry steps

The inductive declaration step, the M1 entry-step and stream vocabulary (`M1EntryStep`, `M1EntryTrace`) with its stream theorems, and a concrete chaining test over `new`, the builders, `declare` and `flush`. The flush pipeline is in `FlushFrames`, batch admission (`FlushBatchAdmit`) in `FlushBatchAdmit` and declaration submission in `DeclareFrames`.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-- **Entry-Point Inductive Declaration Metalean Soundness (`R1` + `B2` fixed):**
eliminates `hNoMod'` completely and genuinely composes `declare_ok_dispatch_with` +
`inductive_add_typed_metalean_sound` + `inductive_add_typed_outer_eq` + `finish_package_ok`,
exporting ALL chaining fields (`jobs`, `pending`, `pending_batch`, `stores`, `views`, `transaction`,
`transaction_failed = false`, `context`, `StoreInv` on `inp'.checks`) together with the full
`inductive_add_typed_metalean_sound` theorem over `inp1` (`inp'.t = inp1.t ∧ inp'.env = inp1.env`). -/
theorem inductive_declare_entry_sound
    (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame)
    (hccr : ComputationRulesFrame) (hNR : AuthorizedNatReserved)
    {rows : U32 → Option env.Decl} {inp inp' : parse.Input} {block : declaration.InductiveBlock}
    {kn knOut : nbe.Known}
    (hokI : StoreOK inp.t.u.levels inp.t.scope)
    (hlwI : LevelArenaWF inp.t.u.levels)
    (hinstI : InstOK inp.t)
    (hntI : NameTablesOK inp.env)
    (hEI : EnvOK inp.t inp.env inp.context rows)
    (hlive : inp.context.live = false)
    (hKI : nbe.Known.new inp.env synthetic.Context.LIVE = Result.ok kn)
    (vf : VerifierFrame) (cached : CachedContextOK inp) (hclosed : DeclsClosed inp.t inp.env)
    (unpacked : inp.env.name_map.flat = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = Result.ok 0#usize)
    (checks : HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (guard : ∀ W' ev', NativeOK W' ⟨inp.checks, ev'⟩ → StoreInv W' Ghost.init inp.checks ev')
    (hSafeBlock : (∀ tyb ∈ block.types.val, tyb.unsafe_ = false) ∧
      (∀ tyb ∈ block.types.val, ∀ cb ∈ tyb.constructors.val, cb.unsafe_ = false))
    (hNoMod : inp.views.current = none)
    (hFresh : declaration.identical.Input.identical_redeclaration inp (.Inductive block) = Result.ok (.Ok false))
    (h : declaration.Input.declare inp (.Inductive block) = Result.ok (.Ok (), inp'))
    (hKOut : nbe.Known.new inp'.env synthetic.Context.LIVE = Result.ok knOut)
    {g₀ : GenContextC} {K₀ : U32 → Prop} {L₀ : LogicalWorld}
    (hL₀ : WorldAgreesC (staticWorld inp.t inp.env synthetic.Context.LIVE kn) g₀ K₀ L₀)
    (hL₀nd : L₀.nodes = arenaCell inp.t.scope.nodes)
    (hL₀src : L₀.srcLevels = arenaCell inp.t.u.levels) :
    ∃ inp1 : parse.Input,
      inductive.add_typed inp block = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp') ∧
      inp'.t = inp1.t ∧
      inp'.env = inp1.env ∧
      inp'.jobs = inp.jobs ∧
      inp'.pending = inp.pending ∧
      inp'.pending_batch = inp.pending_batch ∧
      inp'.stores = inp.stores ∧
      inp'.views = inp.views ∧
      inp'.transaction = inp.transaction ∧
      inp'.transaction_failed = false ∧
      inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧
      (∀ W' ev', NativeOK W' ⟨inp'.checks, ev'⟩ → StoreInv W' Ghost.init inp'.checks ev') ∧
      HolderOK inp'.t inp'.env inp'.checks.verdict_known inp'.checks.native ∧
      (∀ (rowsFinal : U32 → Option env.Decl),
        ArenaExtends inp.env.names inp'.env.names →
        EnvOK inp'.t inp'.env synthetic.Context.LIVE rowsFinal →
        EnvOK inp'.t inp'.env inp'.context rowsFinal) ∧
      (nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok knOut ∧
       ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
         (header : inductive.BlockHeader) (input1 recorded input3 : parse.Input)
         (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested) (i0 : inductive.Ind),
         inductive.check_block input1 inds ctors header .Generated = Result.ok (.Ok (), inp1) ∧
         (∀ ind ∈ inds.val, ∃ tyb ∈ block.types.val, IndFromBlock inp block.params tyb ind) ∧
         (∀ c ∈ ctors.val, ∃ tyb ∈ block.types.val, ∃ cb ∈ tyb.constructors.val,
           CtorFromBlock inp block.params tyb.signature.name cb c) ∧
         header.names.val = inds.val.map (·.d.name) ∧
         header.np.val < 2 ^ 32 ∧
         input1 = { inp with t := input1.t } ∧
         ArenaExtends inp.t.scope.nodes input1.t.scope.nodes ∧
         ArenaExtends inp.t.u.levels input1.t.u.levels ∧
         parse.Input.record_package_verdicts input1 = Result.ok recorded ∧ recorded.env = input1.env ∧
         arenaCell recorded.t.scope.nodes = arenaCell input1.t.scope.nodes ∧
         arenaCell recorded.t.u.levels = arenaCell input1.t.u.levels ∧
         inds.val[0]? = some i0 ∧
         (∀ i ∈ inds.val, TermClosed input1.t i.d.ty) ∧
         (∀ c ∈ ctors.val, TermClosed input1.t c.d.ty) ∧
         (blockNames inds.val ctors.val ([])).Nodup ∧
         (∀ n ∈ blockNames inds.val ctors.val ([]), env.Environment.taken input1.env n = Result.ok false) ∧
         (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
           i.all.val = header.names.val) ∧
         (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np) ∧
         recnames.val.length = header.names.val.length ∧
         (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧
           rn ∉ header.names.val ∧ ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
         input3.t = recorded.t ∧ input3.checks = recorded.checks ∧
         ArenaExtends input1.env.names input3.env.names ∧
         EnvOK recorded.t input3.env synthetic.Context.LIVE rows ∧
         nbe.Known.new input3.env synthetic.Context.LIVE = Result.ok kn ∧
         (∃ input1' : parse.Input, input1'.t = recorded.t ∧ input1'.env = input1.env ∧ input1'.checks = recorded.checks ∧
           inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
         (∃ (nst : inductive.Nested) (inp1' inp2_0 : parse.Input),
           inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
             Result.ok (.Ok nst, inp1') ∧
           inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2_0)) ∧
         (nst1.mapping.val = [] →
           ∃ (inp2 out4 : parse.Input) (decls : alloc.vec.Vec env.Decl)
             (recursive reflexive : Bool) (nested : Usize) (res : U32) (ils : alloc.vec.Vec U32),
           (nested = 0#usize ∧
           inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
             (alloc.vec.Vec.deref recnames) .Generated =
             Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) ∧
           (∃ (nst : inductive.Nested) (inp1' : parse.Input),
             inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
               Result.ok (.Ok nst, inp1') ∧
             inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2)) ∧
           inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
             (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4) ∧
           inp2.env = input3.env ∧
           ArenaExtends inp.t.scope.nodes inp2.t.scope.nodes ∧
           ArenaExtends inp.t.u.levels inp2.t.u.levels ∧
           ArenaExtends inp.env.names inp2.env.names ∧
           StoreOK inp2.t.u.levels inp2.t.scope ∧ LevelArenaWF inp2.t.u.levels ∧ InstOK inp2.t ∧
           EnvOK inp2.t inp2.env synthetic.Context.LIVE rows ∧
           nbe.Known.new inp2.env synthetic.Context.LIVE = Result.ok kn ∧
           (∃ G', StoreInv (staticWorld inp2.t inp2.env inp2.context inp2.context.known) G' inp2.checks inp2.env) ∧
           CachedContextOK inp2 ∧ inp2.context_reset = false ∧
           inp2.context_source = (inp2.env.synthetic_installs, inp2.views.current, inp2.views.generation) ∧
           NameTablesOK inp2.env ∧
           (∀ rn ∈ recnames.val, rn.val < arenaLen inp2.env.names ∧
             ∀ text, arenaCell inp2.env.names rn.val = some text → text ∉ reservedTexts)) ∧
           (∃ (ck1 : check.Checker) (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (params : alloc.vec.Vec U32)
               (pqs : List (U32 × RawTerm)) (names levels : alloc.vec.Vec U32) (ds : List env.Decl)
               (ck3 : check.Checker) (G3 : Ghost) (Δ3 : Ctx)
               (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
               (ck5 : check.Checker) (G5 : Ghost) (Δ5 : Ctx) (b : Bool) (t7 : term.Terms)
               (ctx1 ctx2 ctx3 : synthetic.Context) (cap1 cap2 cap3 tak1 tak2 tak3 : parse.Input)
               (sel1 sel2 sel3 : nbe.Store),
               (Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧
               WorldExtends (staticWorld inp2.t inp2.env inp2.context inp2.context.known) (engineWorld ck1.en) ∧
               EnvOK ck1.en.t ck1.en.env ck1.en.context rows ∧
               (ck1.en.env = inp2.env ∧ ck3.en.env.name_map = inp2.env.name_map) ∧
               Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
               LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
               List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
               (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
                 i0.params.val ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
               (∀ S, NamesFresh (engineWorld ck1.en) S →
                 (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c → S c = false) →
                 ∀ (s : Fin inds.val.length),
                 ∃ xs, xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
                   FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params (fun c => S c = false)
                     (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul ∧
                   (∀ k (hk : k < xs.length) xi, arenaCell ck1.en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) →
                     ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
                   ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
                     (decide (s.val = 0)) i0.params.val k (xs[k]'hk)) ∧
               (∀ (s : Fin inds.val.length),
                 ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i) ∧
               GadgetsInv ck1.en.t rows ck1.gadgets ∧
               OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs ∧
               params.val.length = i0.params.val ∧
               (∀ i ∈ inds.val.take ils.val.length,
                 i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
               List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
               ils.val.length = inds.val.length) ∧
               ((Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = ctx2 ∧ ck3.en.known = ctx2.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) ∧
               (ctx2 = ctx1 → WorldExtends (engineWorld ck1.en) (engineWorld ck3.en)) ∧
               LevelArenaWF ck3.en.t.u.levels ∧
               ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes ∧
               ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
               Δ3.params = i0.d.params.val ∧ Δ3.unsafe_ = i0.d.unsafe_ ∧ Δ3.partial_ = false ∧
               List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
                 ck0.en.context = ctx2 ∧
                 CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                   (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds.slice
                   (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul .Positive sh) ctors.val shapes.val) ∧
               (Inv (engineWorld ck5.en) G5 Δ5 ck5.en ∧
               (ctx3 = ctx2 → WorldExtends (engineWorld ck3.en) (engineWorld ck5.en)) ∧
               LevelArenaWF ck5.en.t.u.levels ∧
               ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes ∧
               ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
               Δ5.params = i0.d.params.val ∧ Δ5.unsafe_ = i0.d.unsafe_ ∧ Δ5.partial_ = false ∧
               (b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
                 (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
                   RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc ∧
                   FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs)) ∧
               t7.scope = ck5.en.t.scope ∧ t7.instance_params = ck5.en.t.instance_params ∧
               ArenaExtends ck5.en.t.u.levels t7.u.levels ∧
               names.val = inds.val.map (·.d.name)) ∧
               (∃ (t0 : term.Terms) (ck0 : check.Checker) (input1' : parse.Input) (ck2 : check.Checker)
                   (input2' : parse.Input) (ck4 : check.Checker),
                 term.Terms.param_levels inp2.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t0) ∧
                 parse.views.Input.context { inp2 with t := t0 } = Result.ok (ctx1, cap1) ∧
                 parse.Input.package_store cap1 ctx1 = Result.ok (sel1, tak1) ∧
                 check.Checker.with_safety tak1.t tak1.env ctx1 sel1 i0.d.params i0.d.unsafe_ = Result.ok ck0 ∧
                 inductive.check_formers_and_domains ck0 inds.slice ctors.slice i0.params (alloc.vec.Vec.new U32) =
                   Result.ok (.Ok (res, ils), ck1, params) ∧
                 inductive.has_recursive_ctor ck1.en.t tak1.env ctors.slice
                   (alloc.vec.Vec.deref names) = Result.ok recursive ∧
                 inductive.declare_checked_inductives { tak1 with t := ck1.en.t, checks := ck1.en.s } inds.slice
                   ctors.slice (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) =
                   Result.ok (.Ok (), input1') ∧
                 parse.views.Input.context input1' = Result.ok (ctx2, cap2) ∧
                 parse.Input.package_store cap2 ctx2 = Result.ok (sel2, tak2) ∧
                 check.Checker.continuing tak2.t tak2.env ctx2 sel2 i0.d.params
                   i0.d.unsafe_ ck1.en.locals ck1.en.local_binders = Result.ok ck2 ∧
                 inductive.check_ctors ck2 ctors.slice inds.slice (alloc.vec.Vec.deref params)
                   (alloc.vec.Vec.deref levels) res (alloc.vec.Vec.deref names) .Positive =
                   Result.ok (.Ok (reflexive, shapes), ck3) ∧
                 inductive.declare_constructors { tak2 with t := ck3.en.t, checks := ck3.en.s } ctors.slice
                   i0.params = Result.ok (.Ok (), input2') ∧
                 parse.views.Input.context input2' = Result.ok (ctx3, cap3) ∧
                 parse.Input.package_store cap3 ctx3 = Result.ok (sel3, tak3) ∧
                 check.Checker.continuing tak3.t tak3.env ctx3 sel3 i0.d.params
                   i0.d.unsafe_ ck3.en.locals ck3.en.local_binders = Result.ok ck4 ∧
                 inductive.eliminates_only_into_prop ck4 inds.slice ctors.slice (alloc.vec.Vec.deref params) res =
                   Result.ok (.Ok b, ck5)) ∧
               (∃ (ck7 : check.Checker) (G7 : Ghost) (Δ7 : Ctx) (ck8 : check.Checker) (recps : alloc.vec.Vec U32)
                   (kLike : Bool) (elim : U32) (selfRec : inductive.Recursors)
                   (Pv Mv Miv : List (U32 × RawTerm))
                   (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
                   (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)))
                   (ctx4 : synthetic.Context) (cap4 tak4 : parse.Input) (sel4 : nbe.Store),
                   Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧
                   WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) ∧
                   ck7.en.t = t7 ∧
                   (∃ e7, ck7.en.env = e7 ∧
                     parse.views.Input.context { tak3 with t := t7, env := e7, checks := ck5.en.s } = Result.ok (ctx4, cap4) ∧
                     parse.Input.package_store cap4 ctx4 = Result.ok (sel4, tak4) ∧
                     check.Checker.with_safety tak4.t tak4.env ctx4 sel4 recps i0.d.unsafe_ = Result.ok ck7 ∧
                     (b = true → e7 = ck5.en.env ∧ t7 = ck5.en.t) ∧
                     (b = false → ∃ n, inductive.fresh_universe ck5.en.env (alloc.vec.Vec.deref i0.d.params) =
                       Result.ok (n, e7) ∧ term.Terms.level ck5.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7))) ∧
                   inductive.recursor_declarations ck7 inds.slice ctors.slice
                     (alloc.vec.Vec.deref shapes) recnames.slice
                     (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) kLike elim = Result.ok (.Ok decls, ck8) ∧
                   selfRec.names = recnames.slice ∧
                   selfRec.universes = recps.slice ∧
                   selfRec.k = kLike ∧
                   RecDeclCerts rows ds ck5 ck7 ck8 selfRec out4.t.scope.nodes out4.t.u.levels Δ7 inds.val ctors.val i0
                     (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is ∧
                   List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope.nodes Pv Mv Miv
                     (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
                     (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) kLike)
                     decls.val (inds.val.zipIdx 0) ∧
                   (kLike = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
                     ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
                   (b = true → elim = 0#u32 ∧ recps = i0.d.params) ∧
                   (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
                     recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
                   (∃ dsMeta,
                       let rows4 := decls.val.foldl
                         (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                         (ctors.val.foldl
                           (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                             Function.update r c.d.name (some (ctorRow i0.params c)))
                           (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
                       let rowsFinal := dsMeta.foldl
                         (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows4
                       (DepClosed inp → DepClosed inp1 ∧ inp1.recording_deps = inp.recording_deps ∧
                         (inp.recording_deps = false → inp1.dep_graph.owner = inp.dep_graph.owner)) ∧
                       List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta ∧
                       StoreOK inp1.t.u.levels inp1.t.scope ∧ LevelArenaWF inp1.t.u.levels ∧ InstOK inp1.t ∧
                       NameTablesOK inp1.env ∧
                       ArenaExtends inp.t.scope.nodes inp1.t.scope.nodes ∧
                       ArenaExtends inp.t.u.levels inp1.t.u.levels ∧
                       ArenaExtends inp.env.names inp1.env.names ∧
                       ArenaExtends out4.t.scope.nodes inp1.t.scope.nodes ∧
                       ArenaExtends out4.t.u.levels inp1.t.u.levels ∧
                       (inp1.checks = out4.checks ∧
                         nbe.Known.new inp1.env synthetic.Context.LIVE = nbe.Known.new inp.env synthetic.Context.LIVE) ∧
                       (∀ W', NativeOK W' ⟨inp1.checks, inp1.env⟩ → StoreInv W' Ghost.init inp1.checks inp1.env) ∧
                       HolderOK inp1.t inp1.env inp1.checks.verdict_known inp1.checks.native ∧
                       EnvOK inp1.t inp1.env synthetic.Context.LIVE rowsFinal ∧
                       (∀ n, n ∈ blockNames inds.val ctors.val ([]) ∨ n ∈ decls.val.map (·.name) →
                         ∃ d, rowsFinal n = some d ∧
                           ∀ text, arenaCell inp1.env.names n.val = some text → text ∈ reservedTexts →
                             d.unsafe_ = false ∧ d.«partial» = false) ∧
                       nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok knOut ∧
                       ∀ {g₁ g_ck1 : GenContextC} {K₁ : U32 → Prop}
                         (hnd0 : i0.d.params.val.Nodup),
                         GenKnownMatch (engineWorld ck1.en) g_ck1 →
                         WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ)
                           (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
                             (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false) →
                         (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c →
                           CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c) →
                         ∀ {ι : IndSig} (I : Inductive L₀.ζ ι)
                           (h0 : ι.nnested = 0)
                           (hnsorts : ι.nsorts = inds.val.length)
                           (hnparams : ι.nparams = i0.params.val)
                           (hnlevels : ι.nlevels = i0.d.params.val.length)
                           (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val),
                         Fin.sum ι.nctors = ctors.val.length →
                         (inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0) →
                         (∀ (h0' : 0 < ι.nsorts) (c : inductive.Ctor),
                           inds.val.length = 1 → ctors.val = [c] →
                           ι.nctors ⟨0, h0'⟩ = 1 ∧
                             ∀ hc0 : 0 < ι.nctors ⟨0, h0'⟩, ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = c.fields.val) →
                         (∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
                           RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc →
                           FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs →
                           (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
                           (∀ s c (f : Fin (ι.ctors s c).nfields),
                             ((I.ctors s c).ordinary f).level = .zero ∨
                               ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
                           (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero)) →
                         (∀ (Δ_params₀ : Metalean.Ctx L₀.ζ i0.d.params.val.length 0 i0.params.val)
                             (lv₀ : Level i0.d.params.val.length),
                             TeleWF L₀.E (fun _ => True) .nil Δ_params₀ →
                             LvlDenotes i0.d.params.val ul lv₀ →
                             (∀ (s : Fin inds.val.length),
                               ∃ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                                   (i0.params.val + (inds.val[s.val]'s.isLt).indices.val))
                                 (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                                 TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx ∧
                                 ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                                   i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                                 ExprProjTeleOK L₀.E L₀.B (arenaCell ck1.en.t.scope.nodes) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                                 (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ)) →
                             (∀ ν, (hnlevels ▸ I.level).eval ν = lv₀.eval ν) ∧
                             CtxEquiv L₀.E Δ_params₀ (hnlevels ▸ hnparams ▸ I.params) ∧
                             (∀ (s : Fin ι.nsorts),
                               let s' : Fin inds.val.length := ⟨s.val, hnsorts ▸ s.isLt⟩
                               ∀ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                                   (i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val))
                                 (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                                 TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx →
                                 ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                                   i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s'.val]'s'.isLt).d.ty ty' →
                                 (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ) →
                                 CtxEquiv L₀.E (Δ_params₀ ++ Δ_idx)
                                   (hnlevels ▸ (by rw [hnparams, hnindices s] :
                                     ι.nparams + ι.nindices s = i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val) ▸
                                     (I.params ++ I.indices s)) ∧
                                 TeleWF L₀.E (fun _ => True) I.params (I.indices s))) →
                         BlockNamesFresh (engineWorld ck1.en) (fun c => ∃ occ, L₀.B.resolve c = some occ) inds.val →
                         (∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
                           (engineWorld ck1.en).authorized m) →
                         (∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
                           CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c ∨
                             c ∈ inds.val.map (·.d.name)) →
                         (∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (arenaCell ck3.en.t.scope.nodes) ct.d.ty rc ∧
                           rc.maxBound = 0 ∧ rc.freeBound = 0) →
                         CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnlevels i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice →
                         ∀ (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
                           (B₁ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
                           (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here),
                         B₁.indDecor .here = some dec →
                         dec.onlyProp = b →
                         BindingTableExtends L₀.B B₁ (.step .refl) →
                         (∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
                           (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
                           B₁.indDecor (η.map (.step .refl)) = some dec₁ →
                           ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl)) →
                         IndRowsOblig B₁ dec recursive inds.val hnsorts ctors.val →
                         (∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
                           CtorRowBind B₁ dec
                             (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                             ck3 G3 Δ3 inds.slice (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul
                             (arenaCell inp1.t.scope.nodes) i0.d.params.val hnd0 hnlevels (ctors.val[j]'hj) occ) →
                         RecrRowsOblig B₁ dec ck1.en.t.scope.nodes inp1.t.scope.nodes inp1.t.u.levels recps.val Pv Mv Miv i0.params
                           (Slice.len inds.slice) (Slice.len selfRec.minors) kLike inds.val hnsorts ctors.val decls.val →
                         (∀ n dRaw occ, rows n = some dRaw →
                           B₁.resolve n = some occ → L₀.B.resolve n = some occ) →
                         (∀ n occ, B₁.resolve n = some occ →
                           ∃ d, (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d ∧ d.Safe) →
                         (∀ n d, CFootprint (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut) g₁ K₁ n →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                           ∃ occ, B₁.resolve n = some occ) →
                         (∀ sp ∈ fixedSpellings,
                           match g₁.resolve sp with
                           | none => B₁.support sp = none
                           | some n =>
                             match (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n with
                             | some d =>
                               if d.unsafe_ = false ∧ d.partial_ = false then
                                 ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
                               else B₁.support sp = none
                             | none => B₁.support sp = none) →
                         GenKnownMatch (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut) g₁ →
                         (∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
                           (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d →
                           B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
                           ¬ ((staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d ∧ L₀.B.resolve n = some occ) →
                           ∃ ind np nf, d.kind = .Constructor ind np nf) →
                         (∀ n d, g₁.resolve `Nat = some n →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                           (g₀.resolve `Nat = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                           ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                             litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
                             (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                               litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT))) →
                         (∀ n d, g₁.resolve `Nat.zero = some n →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                           (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                           ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                             litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) →
                         (∀ n d, g₁.resolve `Nat.succ = some n →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                           (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                           ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                             litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) →
                         (∀ n d, g₁.resolve `Bool = some n →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                           (g₀.resolve `Bool = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                           ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                             litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
                             litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
                             litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
                             ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT)) →
                         (∀ cname op x y r occ rc,
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).ClassIs cname .Definition →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).natOp cname = some op →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).authorized cname →
                           NativeResult (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut) op x y r →
                           B₁.resolve cname = some occ → B₁.coord occ = some rc →
                           (∃ rc₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).ClassIs cname .Definition ∧
                             (staticWorld inp.t inp.env synthetic.Context.LIVE kn).natOp cname = some op ∧
                             (staticWorld inp.t inp.env synthetic.Context.LIVE kn).authorized cname ∧
                             NativeResult (staticWorld inp.t inp.env synthetic.Context.LIVE kn) op x y r ∧
                             L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl)) ∨
                           ∃ (h' a' b' T r' : Expr (L₀.ζ.snoc (.inductive ι)) 0 0),
                             denoteCoord (L₀.E.snoc (.inductive I)) B₁ rc List.nil = some h' ∧
                             litN (L₀.E.snoc (.inductive I)) B₁ x = some a' ∧
                             litN (L₀.E.snoc (.inductive I)) B₁ y = some b' ∧
                             (∀ z, r = .nat z → litN (L₀.E.snoc (.inductive I)) B₁ z = some r') ∧
                             (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
                               ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
                                 denoteCoord (L₀.E.snoc (.inductive I)) B₁ brc List.nil = some r') ∧
                             ((L₀.E.snoc (.inductive I))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)) →
                         (∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
                           (c : Fin (ι'.nctors sSort)) (hi : IsEmpty (Fin (ι'.nindices sSort)))
                           {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
                           GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl)) (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs)
                             sSort c hi ls
                             (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
                           GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
                             ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) →
                         NewIndPropProjOblig B₁ →
                         let W₀ := staticWorld inp.t inp.env synthetic.Context.LIVE kn
                         let W₁ := staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut
                         let L_ck1 : LogicalWorld :=
                           LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
                             (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false
                         (∀ g, ck1.gadgets = some g → GadgetsSound L_ck1 g.unary.val g.binary.val) ∧
                         InductiveBlockWF L₀.E I ∧
                         Entry.SetSupported L₀.E (.inductive I) ∧
                         ∃ (hE₁ : EnvWF (L₀.E.snoc (.inductive I))),
                           let L₁ : LogicalWorld := LogicalWorld.mk (L₀.ζ.snoc (.inductive ι))
                             (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
                             (arenaCell inp1.t.scope.nodes) (arenaCell inp1.t.u.levels) ps₁ hnodup₁ u₁ p₁
                           WorldAgreesC W₁ g₁ K₁ L₁ ∧
                           ∃ st : DeclStreamStep ⟨W₀, g₀, K₀, L₀⟩ ⟨W₁, g₁, K₁, L₁⟩,
                             Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre))))) := by
  have hIF : ∀ inp1, declaration.Input.declare_inner inp (.Inductive block) = Result.ok (.Ok (), inp1) →
      inp1.views.current = none ∧ inp1.transaction_failed = inp.transaction_failed := by
    intro inp1 hdi
    unfold declaration.Input.declare_inner at hdi
    obtain ⟨rid, _, hdi⟩ := bind_eq_ok hdi
    cases rid with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
    | Ok same =>
      cases same with
      | true =>
        simp only [↓reduceIte] at hdi
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hdi)
        exact ⟨hNoMod, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdi
        obtain ⟨⟨_, inp0⟩, hadd, hfp⟩ := bind_eq_ok hdi
        obtain ⟨rfl, _, _, _, _, _, _, hvw, _, htf, _, _, _⟩ := finish_package_ok hfp
        have hO := inductive_add_typed_outer_eq hadd
        exact ⟨by rw [hvw, hO.2.2.2.2.1]; exact hNoMod, htf.trans hO.2.2.2.2.2.2.1⟩
  obtain ⟨_, htfOut, _, hCases⟩ := declare_ok_dispatch_with hIF h
  rcases hCases with ⟨hid, _⟩ | ⟨_, inp1, hadd, hfp⟩
  · rw [hFresh] at hid; cases Result.ok_injective hid
  · obtain ⟨_, htEq, hevEq, hjb, hpd, hpb, hst, hvw, htr, _, hctx, hgenEq, _, hstOut⟩ := finish_package_ok hfp
    have hO := inductive_add_typed_outer_eq hadd
    have hCtxEq : inp'.context = inp.context := hctx.trans hO.2.2.2.2.2.2.2.1
    have hKOut1 : nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok knOut := by
      rw [← hevEq]; exact hKOut
    have hELive : EnvOK inp.t inp.env synthetic.Context.LIVE rows := envOK_live_of_nameTablesOK hEI hntI
    have hDeadCtx : ∀ (rowsFinal : U32 → Option env.Decl),
        ArenaExtends inp.env.names inp'.env.names →
        EnvOK inp'.t inp'.env synthetic.Context.LIVE rowsFinal →
        EnvOK inp'.t inp'.env inp'.context rowsFinal := fun rowsFinal hxNm hEL =>
      envOK_change_ctx hEL (fun text n hrt hres => by
        rw [hCtxEq] at hres
        have hres0 : synthetic.resolve inp.env inp.context text = Result.ok (some n) := by
          unfold synthetic.resolve at hres ⊢
          simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hres ⊢
          exact hres
        exact hxNm n.val text (hEI.reservedNamed text n hrt hres0))
    exact ⟨inp1, hadd, hfp, htEq, hevEq,
      hjb.trans hO.1, hpd.trans hO.2.1, hpb.trans hO.2.2.1, hst.trans hO.2.2.2.1,
      hvw.trans hO.2.2.2.2.1, htr.trans hO.2.2.2.2.2.1, htfOut, hCtxEq,
      hgenEq.trans hO.2.2.2.2.2.2.2.2.1,
      hstOut, hDeadCtx, hKOut1,
      inductive_add_typed_metalean_sound nativeAuthorizedFrame hNP hRA hbv authorizedMono hccr hNR
        hokI hlwI hinstI hELive hKI hstI hntI hSafeBlock hadd hKOut1
        hL₀ hL₀nd hL₀src⟩

/-! ### 5. End-to-End M1 Entry-Point Stream Soundness, Classical Model & Consistency -/

private theorem exprDenotes_congr_u32 {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes₀ nodes₁ : Nat → Option expr_ast.Node} {src₀ src₁ : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    (hN : ∀ e : U32, nodes₁ e.val = nodes₀ e.val) (hS : ∀ l : U32, src₁ l.val = src₀ l.val)
    {n m : Nat} {Ξ : Leap.EndStatement.LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {t : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes₀ src₀ ps hnodup Ξ φ e t) :
    ExprDenotes E K B nodes₁ src₁ ps hnodup Ξ φ e t := by
  induction h with
  | bound hlt hc => exact .bound hlt ((hN _).trans hc)
  | free hc hφ => exact .free ((hN _).trans hc) hφ
  | sort hc hu =>
    obtain ⟨r, hr, hreq⟩ := hu
    exact .sort ((hN _).trans hc) ⟨r, rawUnivDenotes_congr_u32 hS hr, hreq⟩
  | const hc hres hco hus hden =>
    exact .const ((hN _).trans hc) hres hco
      (hus.imp fun _ _ h => by obtain ⟨r, hr, hu⟩ := h; exact ⟨r, rawUnivDenotes_congr_u32 hS hr, hu⟩) hden
  | app hc _ _ ih1 ih2 => exact .app ((hN _).trans hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam ((hN _).trans hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi ((hN _).trans hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE ((hN _).trans hc) ih1 ih2 ih3
  | natLit hc hlit => exact .natLit ((hN _).trans hc) hlit
  | strLit hc hlit => exact .strLit ((hN _).trans hc) hlit
  | proj hc hres hco hdec hcu hlt hf _ hty hst hgp ih =>
    exact .proj ((hN _).trans hc) hres hco hdec hcu hlt hf ih hty hst hgp

private theorem exprProjTeleOK_congr_u32 {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    (hN : ∀ e : U32, nodes₁ e.val = nodes₀ e.val) {ℓ n : Nat} {e : U32} {t : Expr ζ ℓ n}
    (h : ExprProjTeleOK E B nodes₀ e t) : ExprProjTeleOK E B nodes₁ e t := by
  induction h with
  | bound hc => exact .bound ((hN _).trans hc)
  | free hc => exact .free ((hN _).trans hc)
  | sort hc => exact .sort ((hN _).trans hc)
  | const hc => exact .const ((hN _).trans hc)
  | natLit hc => exact .natLit ((hN _).trans hc)
  | strLit hc => exact .strLit ((hN _).trans hc)
  | app hc _ _ ih1 ih2 => exact .app ((hN _).trans hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam ((hN _).trans hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi ((hN _).trans hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE ((hN _).trans hc) ih1 ih2 ih3
  | proj hc hres hco hdec hcu hlt hf _ hpt ih =>
    exact .proj ((hN _).trans hc) hres hco hdec hcu hlt hf ih hpt

private theorem piBodyAt_congr_u32 {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    (hN : ∀ e : U32, nodes₁ e.val = nodes₀ e.val) {e b : U32} {k : Nat}
    (h : PiBodyAt nodes₀ e k b) : PiBodyAt nodes₁ e k b := by
  induction h with
  | zero hc => exact .zero ((hN _).trans hc)
  | succ hc _ ih => exact .succ ((hN _).trans hc) ih

private theorem nodesAvoids_congr_u32 {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    (hN : ∀ e : U32, nodes₁ e.val = nodes₀ e.val) {e : U32} {i : Nat}
    (h : NodesAvoids nodes₀ e i) : NodesAvoids nodes₁ e i := by
  induction h with
  | bound hc hne => exact .bound ((hN _).trans hc) hne
  | free hc => exact .free ((hN _).trans hc)
  | sort hc => exact .sort ((hN _).trans hc)
  | const hc => exact .const ((hN _).trans hc)
  | nat hc => exact .nat ((hN _).trans hc)
  | str hc => exact .str ((hN _).trans hc)
  | app hc _ _ ih1 ih2 => exact .app ((hN _).trans hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam ((hN _).trans hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi ((hN _).trans hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE ((hN _).trans hc) ih1 ih2 ih3
  | proj hc _ ih => exact .proj ((hN _).trans hc) ih

theorem worldAgreesC_congr_u32 {W : World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {nodes₁ : Nat → Option expr_ast.Node} {src₁ : Nat → Option level_ast.Univ}
    (hW : WorldAgreesC W g K L)
    (hN : ∀ e : U32, nodes₁ e.val = L.nodes e.val)
    (hS : ∀ l : U32, src₁ l.val = L.srcLevels l.val) :
    WorldAgreesC W g K
      (LogicalWorld.mk L.ζ L.E L.hE L.pre L.B nodes₁ src₁ L.ps L.hnodup L.unsafe_ L.partial_) :=
  { declSound := fun n d occ hd hres => by
      obtain ⟨rc, hnd, ty₀, u, hco, htyD, htyP, htyT, hInst, hDef, hInd, hCtor, hRec, hQuot⟩ :=
        hW.declSound n d occ hd hres
      refine ⟨rc, hnd, ty₀, u, hco, exprDenotes_congr_u32 hN hS htyD, exprProjTeleOK_congr_u32 hN htyP,
        htyT, hInst, ?_, ?_, ?_, ?_, hQuot⟩
      · intro val hints hk hs
        obtain ⟨v₀, hvD, hvP, hvT, hvEq⟩ := hDef val hints hk hs
        exact ⟨v₀, exprDenotes_congr_u32 hN hS hvD, exprProjTeleOK_congr_u32 hN hvP, hvT, hvEq⟩
      · intro np ni ctors rec refl nst all res idx hk
        obtain ⟨ι, η, sSort, dec, h1, h2, h3, h4, h5, h6, h7, h8, h9, u_res, hEq, hru, hld⟩ :=
          hInd np ni ctors rec refl nst all res idx hk
        exact ⟨ι, η, sSort, dec, h1, h2, h3, h4, h5, h6, h7, h8, h9, u_res, hEq,
          rawUnivEval_congr_u32 hS hru, hld⟩
      · intro ind np nf hk
        obtain ⟨ι, η, sSort, c, occInd, h1, h2, h3, h4, h5, hProp⟩ := hCtor ind np nf hk
        refine ⟨ι, η, sSort, c, occInd, h1, h2, h3, h4, h5, fun hlv hcu hi dec hdec => ?_⟩
        obtain ⟨hEq, hW⟩ := hProp hlv hcu hi dec hdec
        exact ⟨hEq, writtenCtorTele_of_nodes (fun h => by
          simp only [Layered.Session.nodesV, Layered.Session.index, hN h]) hW⟩
      · intro np ni nm nmin rules k ind hk
        obtain ⟨ι, η, sSort, dec, occInd, hpsLen, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRules⟩ :=
          hRec np ni nm nmin rules k ind hk
        refine ⟨ι, η, sSort, dec, occInd, hpsLen, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun r hr => ?_⟩
        obtain ⟨c, occC, rhs₀, hr1, hr2, hr3, hrD, hrP, hrT, hrEq⟩ := hRules r hr
        exact ⟨c, occC, rhs₀, hr1, hr2, hr3, exprDenotes_congr_u32 hN hS hrD,
          exprProjTeleOK_congr_u32 hN hrP, hrT, hrEq⟩
    resolveSafe := hW.resolveSafe
    resolvesSafeFoot := hW.resolvesSafeFoot
    spellingsAgree := hW.spellingsAgree
    knownMatch := hW.knownMatch
    nodesAgree := fun e nd h => (hN e).trans (hW.nodesAgree e nd h)
    nodesAgreeInv := fun e nd h => hW.nodesAgreeInv e nd ((hN e).symm.trans h)
    ctorCoordKind := hW.ctorCoordKind
    srcLevelsAgree := fun l u h => (hS l).trans (hW.srcLevelsAgree l u h)
    levelsAgree := fun l u h => rawUnivEval_congr_u32 hS (hW.levelsAgree l u h)
    reservedBuiltins := hW.reservedBuiltins
    nativeSound := hW.nativeSound
    propProjMotiveOK := hW.propProjMotiveOK }

/-- **M1 entry-point step (`M1EntryStep`):**
every constructor takes the Rust entry-point call and explicit side-conditions rather than a
caller-supplied `DeclStreamStep`, `EnvWF`, `InductiveBlockWF`, `WorldAgreesC`, `M1InputCoupled`,
or `ForallEnv`. `M1EntryStep.toDeclStep` compiles each constructor into a `DeclStreamStep` +
`EnvWF` + `M1InputCoupled` + `ForallEnv (StepOK Entry.SetSupported)` by calling §2–§4.

Explicit remaining side-conditions and scope limits:
- Framing premises: `hStoreAuth` / `hAuthEq`, the pool/catch/Arc/`map_err` specifications of the
  flushes, and the frames `NestedPassFrame`, `RecursorNamesAuthFrame`, `BuiltinsValidateFrame`,
  `ComputationRulesFrame`, `AuthorizedNatReserved` of `declareInductive`.
- Binding / target side-conditions: `hResolvesFoot` / `hSpellings` / `hKnown` / `hReservedStep` /
  `hNatStep` for new rows, `hPropProj` / `hHeadTy` / `hCkBridge` for quotients, `FlushBatchAdmit` for a
  batch, and the admission premise `hIndAdmit` of `declareInductive` (with all intermediate Rust states
  deterministically pinned to the actual execution).
- Scope: covers `str_name`, `num_name`, `level`, `node`, identical redeclaration, safe constant
  queueing (`defer_submit` or `< BATCH`), `flush` (empty & non-empty batches), safe quotients, and
  safe non-nested inductives; excludes auto-submit inside `declare`, unsafe/partial decls, and mutual
  definition blocks. -/
inductive M1EntryStep : (parse.Input × M1Target) → (parse.Input × M1Target) → Type 1 where
  | strName {inp inp' : parse.Input} {pre n : U32} {part : Str} {T : M1Target}
      (hRust : parse.Input.str_name inp pre part = Result.ok (n, inp'))
      (hAuthEq : ∀ m, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized m =
        (staticWorld inp.t inp.env inp.context inp.context.known).authorized m)
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m) :
      M1EntryStep (inp, T) (inp', T)
  | numName {inp inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint} {T : M1Target}
      (hRust : parse.Input.num_name inp pre part = Result.ok (n, inp'))
      (hAuthEq : ∀ m, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized m =
        (staticWorld inp.t inp.env inp.context inp.context.known).authorized m)
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m) :
      M1EntryStep (inp, T) (inp', T)
  | level {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32} {T : M1Target}
      (hRust : parse.Input.level inp lv = Result.ok (idx, inp')) :
      M1EntryStep (inp, T) (inp', T)
  | node {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32} {raw : RawTerm} {T : M1Target}
      (hraw : RawOfNode (arenaCell inp.t.scope.nodes) nd raw)
      (hRust : parse.Input.node inp nd = Result.ok (idx, inp')) :
      M1EntryStep (inp, T) (inp', T)
  | declareIdentical {inp inp' : parse.Input} {d : declaration.Declaration} {T : M1Target}
      (hMapErr1 : ∀ r t t',
        core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
          Result.ok (.Ok (), t') → r = .Ok ())
      (hIdent : declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true))
      (hRust : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
      M1EntryStep (inp, T) (inp', T)
  | declareConst {inp inp' : parse.Input} {d : declaration.Declaration} {T : M1Target}
      (hMapErr1 : ∀ r t t',
        core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
          Result.ok (.Ok (), t') → r = .Ok ())
      (hSafeDecl :
        (∃ sig, d = .Axiom sig false) ∨
        (∃ sig val hints, d = .Definition sig val hints .Safe) ∨
        (∃ sig val, d = .Theorem sig val) ∨
        (∃ sig val, d = .Opaque sig val false))
      (hNoSubmit : inp.defer_submit = true ∨ inp.jobs.val.length + 1 < parse.BATCH.val)
      (hFresh : declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false))
      (hRust : declaration.Input.declare inp d = Result.ok (.Ok (), inp'))
      (g₁ : GenContextC)
      (hResolvesFoot : ∀ n d0,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ T.K n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
        ∃ occ, T.B.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => T.B.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d0 =>
            if d0.unsafe_ = false ∧ d0.partial_ = false then
              ∃ occ, T.B.resolve n = some occ ∧ T.B.support sp = some occ
            else T.B.support sp = none
          | none => T.B.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d0, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
          T.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d0) ∧
        (∀ n d0, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
          T.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d0) ∧
        (∀ n d0, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
          T.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d0) ∧
        (∀ n d0, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
          T.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d0))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        T.B.resolve cname = some occ → T.B.coord occ = some rc →
        (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
        (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
        NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r)
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m) :
      M1EntryStep (inp, T) (inp', { T with g := g₁ })
  | flushEmpty {inp inp' : parse.Input} {T : M1Target}
      (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
        (f : F) (h : parse.checkers.Handle T0) (res : T0),
        parse.checkers.run inst f = Result.ok (.Ok h) →
        parse.checkers.Handle.wait h = Result.ok (.Ok res) →
        ∃ b, inst.call_once f () = Result.ok (res, b))
      (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
        (s : S) (o o' : O) (f : F) (r : R),
        parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
        inst.call_once f (s, o) = Result.ok (r, o'))
      (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
        (back : Option (storage.Base α) → storage.Base α),
        alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
        (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
      (hMapErrOk : ∀ r t t',
        core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
          Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
      (hEmpty : inp.jobs.val = [])
      (hRust : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
      M1EntryStep (inp, T) (inp', T)
  | flushBatch {inp inp' : parse.Input} {T₀ T₁ : M1Target}
      (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
        (f : F) (h : parse.checkers.Handle T0) (res : T0),
        parse.checkers.run inst f = Result.ok (.Ok h) →
        parse.checkers.Handle.wait h = Result.ok (.Ok res) →
        ∃ b, inst.call_once f () = Result.ok (res, b))
      (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
        (s : S) (o o' : O) (f : F) (r : R),
        parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
        inst.call_once f (s, o) = Result.ok (r, o'))
      (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
        (back : Option (storage.Base α) → storage.Base α),
        alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
        (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
      (hMapErrOk : ∀ r t t',
        core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
          Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
      (gOf : synthetic.Context → GenContextC)
      (hJobsWorld : ∀ job ∈ inp.jobs.val,
        (∀ n, (staticWorld inp.t inp.env job.context job.context.known).authorized n →
          (∀ z, (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero = some z →
            (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
              (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero z) ∧
          (∀ s, (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ = some s →
            (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
              (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ s)) ∧
        GenKnownMatch (staticWorld inp.t inp.env job.context job.context.known) (gOf job.context))
      (hRust : parse.Input.flush inp = Result.ok (.Ok (), inp'))
      (admit : FlushBatchAdmit inp' gOf inp.jobs.val T₀ T₁) :
      M1EntryStep (inp, T₀) (inp', T₁)
  | declareQuotType {inp inp' : parse.Input} {sig : declaration.Signature}
      {T₀ : M1Target}
      (hroot : inp.root = false)
      (hFresh : declaration.identical.Input.identical_redeclaration inp (.Quotient sig .«Type») = Result.ok (.Ok false))
      (hRust : declaration.Input.declare inp (.Quotient sig .«Type») = Result.ok (.Ok (), inp'))
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (ηeq : Head T₀.ζ (.inductive Eq.sig))
      (hEqBlock : (T₀.E.get ηeq).block = Eq.block)
      (hndNew : sig.params.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr T₀.ζ sig.params.val.length 0)
      (htyD : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        sig.params.val hndNew .nil (fun _ => none) sig.ty ty₀)
      (htyP : ExprProjTeleOK T₀.E T₀.B (arenaCell inp.t.scope.nodes) sig.ty ty₀)
      (gCk : GenContextC)
      (hCkBridge : ∀ (ck6 : check.Checker) (e3 : env.Environment),
        ck6.en.env = e3 → ck6.en.context = synthetic.Context.LIVE →
        KnownOK e3 synthetic.Context.LIVE ck6.en.known →
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known →
        StoreOK ck6.en.t.u.levels ck6.en.t.scope →
        LevelArenaWF ck6.en.t.u.levels →
        NodeOverlayOK ck6.en → MetaOverlayOK ck6.en →
        ck6.en.locals.val ≠ [] →
        (∃ quot mk eq eA eB,
          (quot = sig.name ∧ eA = inp.env) ∧
          env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
          env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3)) →
        (∀ n, (engineWorld ck6.en).decl n = (staticWorld inp.t inp.env inp.context inp.context.known).decl n) →
        DeclsKept inp.env e3 → NamesGrow inp.env e3 → NamesKeep inp.env e3 →
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes →
        ArenaExtends inp.t.u.levels ck6.en.t.u.levels →
        let W := engineWorld ck6.en
        GenKnownMatch W gCk ∧
        (∀ n, W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) ∧
        (∀ n d, CFootprint W gCk (CTermNames W.node sig.ty) n → W.decl n = some d → d.Safe →
          ∃ occ, T₀.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gCk.resolve sp with
          | none => T₀.B.support sp = none
          | some n =>
            match W.decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T₀.B.resolve n = some occ ∧ T₀.B.support sp = some occ
              else T₀.B.support sp = none
            | none => T₀.B.support sp = none) ∧
        ((∀ n d, gCk.resolve `Nat = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Bool = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
          NativeResult W op x y r → T₀.B.resolve cname = some occ → T₀.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (T₀.E.snoc (.quot ηeq)) T₀.pre.step)
      (hext : BindingTableExtends T₀.B B₁ (.step .refl))
      (hdecInj : ∀ {ι : IndSig} (η : Head T₀.ζ (.inductive ι))
        (dec₁ : IndBlockDecor (T₀.E.snoc (.quot ηeq)) (η.map (.step .refl))),
        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
        ∃ dec₀ : IndBlockDecor T₀.E η, T₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
      (hcoNew : B₁.coord occNew = some (.quotTy .here))
      (hBResNew : B₁.resolve sig.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        ((staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d ∧ T₀.B.resolve n = some occ) ∨
        (n = sig.name ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ ofL : Expr (T₀.ζ.snoc .quot) 0 0,
          litC (T₀.E.snoc (.quot ηeq)) B₁ `String.ofList List.nil = some ofL →
          ∃ ofL₀ : Expr T₀.ζ 0 0, litC T₀.E T₀.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map (.step .refl)))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs cname .Definition ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r ∧
          T₀.B.resolve cname = some occ ∧ T₀.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl))
      (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = sig.params.val.length),
        ∃ H : HeadSpec (T₀.ζ.snoc .quot) ℓ,
          quotHeadSpec (T₀.E.snoc (.quot ηeq)) .here .type ls = some H ∧
          ((T₀.E.snoc (.quot ηeq))[.nil] ⊢ H.type ≡
            (ty₀.map (.step .refl)){fun i : Param sig.params.val.length => ls[i.val]'(by have := i.isLt; omega)} typ))
      (hPropProj : ∀ hE₁ : EnvWF (T₀.E.snoc (.quot ηeq)),
        PropProjMotiveOK (LogicalWorld.mk _ (T₀.E.snoc (.quot ηeq)) hE₁ T₀.pre.step B₁
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁)) :
      M1EntryStep (inp, T₀)
        (inp', ⟨g₁, K₁, _, T₀.E.snoc (.quot ηeq), T₀.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩)
  | declareQuotMember {inp inp' : parse.Input} {sig : declaration.Signature}
      {kind : declaration.QuotientKind} {T₀ : M1Target}
      (hroot : inp.root = false)
      (hFresh : declaration.identical.Input.identical_redeclaration inp (.Quotient sig kind) = Result.ok (.Ok false))
      (hRust : declaration.Input.declare inp (.Quotient sig kind) = Result.ok (.Ok (), inp'))
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (η : Head T₀.ζ .quot) (rcNew : RoleCoord (ζ := T₀.ζ))
      (hqRole : ∀ s, (declaration.QuotientKind.as_str kind = Result.ok (toStr s) →
        (s = "type" → rcNew = .quotTy η) ∧ (s = "ctor" → rcNew = .quotMk η) ∧
        (s = "lift" → rcNew = .quotLift η) ∧ (s = "ind" → rcNew = .quotInd η)))
      (hrcKind : ∃ qk : KQuotKind,
        (rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
        (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind))
      (hndNew : sig.params.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr T₀.ζ sig.params.val.length 0)
      (htyD : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        sig.params.val hndNew .nil (fun _ => none) sig.ty ty₀)
      (htyP : ExprProjTeleOK T₀.E T₀.B (arenaCell inp.t.scope.nodes) sig.ty ty₀)
      (gCk : GenContextC)
      (hCkBridge : ∀ (ck6 : check.Checker) (e3 : env.Environment),
        ck6.en.env = e3 → ck6.en.context = synthetic.Context.LIVE →
        KnownOK e3 synthetic.Context.LIVE ck6.en.known →
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known →
        StoreOK ck6.en.t.u.levels ck6.en.t.scope →
        LevelArenaWF ck6.en.t.u.levels →
        NodeOverlayOK ck6.en → MetaOverlayOK ck6.en →
        ck6.en.locals.val ≠ [] →
        (∃ quot mk eq eA eB,
          ((kind = .«Type» ∧ quot = sig.name ∧ eA = inp.env) ∨
            (kind ≠ .«Type» ∧ env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA))) ∧
          env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
          env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3)) →
        (∀ n, (engineWorld ck6.en).decl n = (staticWorld inp.t inp.env inp.context inp.context.known).decl n) →
        DeclsKept inp.env e3 → NamesGrow inp.env e3 → NamesKeep inp.env e3 →
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes →
        ArenaExtends inp.t.u.levels ck6.en.t.u.levels →
        let W := engineWorld ck6.en
        GenKnownMatch W gCk ∧
        (∀ n, W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) ∧
        (∀ n d, CFootprint W gCk (CTermNames W.node sig.ty) n → W.decl n = some d → d.Safe →
          ∃ occ, T₀.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gCk.resolve sp with
          | none => T₀.B.support sp = none
          | some n =>
            match W.decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T₀.B.resolve n = some occ ∧ T₀.B.support sp = some occ
              else T₀.B.support sp = none
            | none => T₀.B.support sp = none) ∧
        ((∀ n d, gCk.resolve `Nat = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Bool = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
          NativeResult W op x y r → T₀.B.resolve cname = some occ → T₀.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable T₀.E T₀.pre)
      (hext : BindingTableExtends T₀.B B₁ .refl)
      (hdecInj : ∀ {ι : IndSig} (ηi : Head T₀.ζ (.inductive ι))
        (dec₁ : IndBlockDecor T₀.E (ηi.map .refl)),
        B₁.indDecor (ηi.map .refl) = some dec₁ →
        ∃ dec₀ : IndBlockDecor T₀.E ηi, T₀.B.indDecor ηi = some dec₀ ∧ dec₁ = dec₀.map .refl)
      (hcoNew : B₁.coord occNew = some rcNew)
      (hBResNew : B₁.resolve sig.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        ((staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d ∧ T₀.B.resolve n = some occ) ∨
        (n = sig.name ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ ofL : Expr T₀.ζ 0 0,
          litC T₀.E B₁ `String.ofList List.nil = some ofL →
          ∃ ofL₀ : Expr T₀.ζ 0 0, litC T₀.E T₀.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map .refl))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs cname .Definition ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r ∧
          T₀.B.resolve cname = some occ ∧ T₀.B.coord occ = some rc₀ ∧ rc = rc₀.map .refl)
      (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = sig.params.val.length) (qk : KQuotKind),
        ((rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
         (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind)) →
        ∃ H : HeadSpec T₀.ζ ℓ,
          quotHeadSpec T₀.E η qk ls = some H ∧
          (T₀.E[.nil] ⊢ H.type ≡
            ty₀{fun i : Param sig.params.val.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
      M1EntryStep (inp, T₀)
        (inp', ⟨g₁, K₁, T₀.ζ, T₀.E, T₀.pre, B₁, ps₁, hnodup₁, u₁, p₁⟩)
  | declareInductive {inp inp' : parse.Input} {block : declaration.InductiveBlock}
      {T₀ : M1Target} {knLive0 knLive1 : nbe.Known}
      (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame)
      (hbv : BuiltinsValidateFrame)
      (hccr : ComputationRulesFrame) (hNR : AuthorizedNatReserved)
      (hKI : nbe.Known.new inp.env synthetic.Context.LIVE = Result.ok knLive0)
      (hKOut : nbe.Known.new inp'.env synthetic.Context.LIVE = Result.ok knLive1)
      (hSafeBlock : (∀ tyb ∈ block.types.val, tyb.unsafe_ = false) ∧
        (∀ tyb ∈ block.types.val, ∀ cb ∈ tyb.constructors.val, cb.unsafe_ = false))
      (hFresh : declaration.identical.Input.identical_redeclaration inp (.Inductive block) = Result.ok (.Ok false))
      (hRust : declaration.Input.declare inp (.Inductive block) = Result.ok (.Ok (), inp'))
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (gLive0 gLive1 g₁ : GenContextC) (KLive0 KLive1 K₁ : U32 → Prop)
      (ι : IndSig) (I : Inductive T₀.ζ ι)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (T₀.E.snoc (.inductive I)) T₀.pre.step)
      (hext : BindingTableExtends T₀.B B₁ (.step .refl))
      -- Bridge `inp.context` → `LIVE` on `inp` (reflexive retargeting)
      (hLiveBridge0 :
        (∀ n d, CFootprint (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) gLive0 KLive0 n →
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
          ∃ occ, T₀.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gLive0.resolve sp with
          | none => T₀.B.support sp = none
          | some n =>
            match (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T₀.B.resolve n = some occ ∧ T₀.B.support sp = some occ
              else T₀.B.support sp = none
            | none => T₀.B.support sp = none) ∧
        GenKnownMatch (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) gLive0 ∧
        ((∀ n d, gLive0.resolve `Nat = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gLive0.resolve `Nat.zero = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gLive0.resolve `Nat.succ = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gLive0.resolve `Bool = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).ClassIs cname .Definition →
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).natOp cname = some op →
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).authorized cname →
          NativeResult (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) op x y r →
          T₀.B.resolve cname = some occ → T₀.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      -- Bridge `LIVE` → `inp'.context` on `inp'` (reflexive retargeting)
      (hLiveBridge1 :
        (∀ n d, CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          ∃ occ, B₁.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match g₁.resolve sp with
          | none => B₁.support sp = none
          | some n =>
            match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
              else B₁.support sp = none
            | none => B₁.support sp = none) ∧
        GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ ∧
        ((∀ n d, g₁.resolve `Nat = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d) ∧
         (∀ n d, g₁.resolve `Nat.zero = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d) ∧
         (∀ n d, g₁.resolve `Nat.succ = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d) ∧
         (∀ n d, g₁.resolve `Bool = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
          NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
          B₁.resolve cname = some occ → B₁.coord occ = some rc →
          (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).natOp cname = some op ∧
          (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).authorized cname ∧
          NativeResult (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1) op x y r))
      -- The block's binding and coverage obligations over every run of `inductive.add_typed`, fed into
      -- `inductive_declare_entry_sound`; `EnvWF`, `Entry.SetSupported` and `WorldAgreesC` of the new entry and,
      -- unless a family name fills a `Known` slot, its constructors' typing are derived.
      (hIndAdmit : ∀ (hE₀ : EnvWF T₀.E) (rows : U32 → Option env.Decl),
        EnvOK inp.t inp.env inp.context rows →
        let L₀ := T₀.toLogicalWorld inp hE₀
        ∀ (inp1 : parse.Input) (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
          (header : inductive.BlockHeader) (input1 recorded input3 : parse.Input)
          (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested) (i0 : inductive.Ind),
          inductive.add_typed inp block = Result.ok (.Ok (), inp1) →
          inductive.check_block input1 inds ctors header .Generated = Result.ok (.Ok (), inp1) →
          inp'.t = inp1.t → inp'.env = inp1.env →
          (∀ ind ∈ inds.val, ∃ tyb ∈ block.types.val, IndFromBlock inp block.params tyb ind) →
          (∀ c ∈ ctors.val, ∃ tyb ∈ block.types.val, ∃ cb ∈ tyb.constructors.val,
            CtorFromBlock inp block.params tyb.signature.name cb c) →
          header.names.val = inds.val.map (·.d.name) →
          input1 = { inp with t := input1.t } →
          ArenaExtends inp.t.scope.nodes input1.t.scope.nodes →
          ArenaExtends inp.t.u.levels input1.t.u.levels →
          parse.Input.record_package_verdicts input1 = Result.ok recorded → recorded.env = input1.env →
          arenaCell recorded.t.scope.nodes = arenaCell input1.t.scope.nodes →
          arenaCell recorded.t.u.levels = arenaCell input1.t.u.levels →
          (inds.val[0]? = some i0 ∧ (blockNames inds.val ctors.val ([])).Nodup ∧
            (∀ n ∈ blockNames inds.val ctors.val ([]), env.Environment.taken input1.env n = Result.ok false) ∧
            (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧
              rn ∉ header.names.val ∧ ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
            EnvOK recorded.t input3.env synthetic.Context.LIVE rows ∧
            nbe.Known.new input3.env synthetic.Context.LIVE = Result.ok knLive0) →
          input3.t = recorded.t → input3.checks = recorded.checks →
          (∃ input1' : parse.Input, input1'.t = recorded.t ∧ input1'.env = input1.env ∧ input1'.checks = recorded.checks ∧
            inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) →
          (∃ (nst : inductive.Nested) (inp1' inp2_0 : parse.Input),
            inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
              Result.ok (.Ok nst, inp1') ∧
            inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2_0)) →
          nst1.mapping.val = [] ∧
          ∀ (inp2 out4 : parse.Input) (decls : alloc.vec.Vec env.Decl)
            (recursive reflexive : Bool) (res : U32) (ils : alloc.vec.Vec U32),
            inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
              (alloc.vec.Vec.deref recnames) .Generated =
              Result.ok (.Ok (decls, recursive, reflexive, 0#usize, res, ils), out4) →
            (∃ (nst : inductive.Nested) (inp1' : parse.Input),
              inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
                Result.ok (.Ok nst, inp1') ∧
              inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2)) →
            inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
              (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4) →
            (inp2.env = input3.env ∧ ArenaExtends inp.t.scope.nodes inp2.t.scope.nodes ∧
              ArenaExtends inp.t.u.levels inp2.t.u.levels) →
            StoreOK inp2.t.u.levels inp2.t.scope → LevelArenaWF inp2.t.u.levels → InstOK inp2.t →
            CachedContextOK inp2 → inp2.context_reset = false →
            inp2.context_source = (inp2.env.synthetic_installs, inp2.views.current, inp2.views.generation) →
            ∀ (ck1 : check.Checker) (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (params : alloc.vec.Vec U32)
              (pqs : List (U32 × RawTerm)) (names levels : alloc.vec.Vec U32) (ds : List env.Decl)
              (ck3 : check.Checker) (G3 : Ghost) (Δ3 : Ctx)
              (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
              (ck5 : check.Checker) (G5 : Ghost) (Δ5 : Ctx) (b : Bool) (t7 : term.Terms)
              (ctx1 ctx2 ctx3 : synthetic.Context) (cap1 cap2 cap3 tak1 tak2 tak3 : parse.Input)
              (sel1 sel2 sel3 : nbe.Store),
              Inv (engineWorld ck1.en) G1 Δ1 ck1.en →
              WorldExtends (staticWorld inp2.t inp2.env inp2.context inp2.context.known) (engineWorld ck1.en) →
              EnvOK ck1.en.t ck1.en.env ck1.en.context rows →
              (ck1.en.env = inp2.env ∧ ck3.en.env.name_map = inp2.env.name_map) →
              LvlEval (arenaCell ck1.en.t.u.levels) res ul →
              List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) →
              OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs →
              params.val.length = i0.params.val →
              List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds →
              ils.val.length = inds.val.length →
              (Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = ctx2 ∧ ck3.en.known = ctx2.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) →
              (ctx2 = ctx1 → WorldExtends (engineWorld ck1.en) (engineWorld ck3.en)) →
              Inv (engineWorld ck5.en) G5 Δ5 ck5.en →
              (ctx3 = ctx2 → WorldExtends (engineWorld ck3.en) (engineWorld ck5.en)) →
              t7.scope = ck5.en.t.scope → t7.instance_params = ck5.en.t.instance_params →
              ArenaExtends ck5.en.t.u.levels t7.u.levels →
              names.val = inds.val.map (·.d.name) →
              (∃ (t0 : term.Terms) (ck0 : check.Checker) (input1' : parse.Input) (ck2 : check.Checker)
                  (input2' : parse.Input) (ck4 : check.Checker),
                term.Terms.param_levels inp2.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t0) ∧
                parse.views.Input.context { inp2 with t := t0 } = Result.ok (ctx1, cap1) ∧
                parse.Input.package_store cap1 ctx1 = Result.ok (sel1, tak1) ∧
                check.Checker.with_safety tak1.t tak1.env ctx1 sel1 i0.d.params i0.d.unsafe_ = Result.ok ck0 ∧
                inductive.check_formers_and_domains ck0 inds.slice ctors.slice i0.params (alloc.vec.Vec.new U32) =
                  Result.ok (.Ok (res, ils), ck1, params) ∧
                inductive.has_recursive_ctor ck1.en.t tak1.env ctors.slice
                  (alloc.vec.Vec.deref names) = Result.ok recursive ∧
                inductive.declare_checked_inductives { tak1 with t := ck1.en.t, checks := ck1.en.s } inds.slice
                  ctors.slice (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) =
                  Result.ok (.Ok (), input1') ∧
                parse.views.Input.context input1' = Result.ok (ctx2, cap2) ∧
                parse.Input.package_store cap2 ctx2 = Result.ok (sel2, tak2) ∧
                check.Checker.continuing tak2.t tak2.env ctx2 sel2 i0.d.params
                  i0.d.unsafe_ ck1.en.locals ck1.en.local_binders = Result.ok ck2 ∧
                inductive.check_ctors ck2 ctors.slice inds.slice (alloc.vec.Vec.deref params)
                  (alloc.vec.Vec.deref levels) res (alloc.vec.Vec.deref names) .Positive =
                  Result.ok (.Ok (reflexive, shapes), ck3) ∧
                inductive.declare_constructors { tak2 with t := ck3.en.t, checks := ck3.en.s } ctors.slice
                  i0.params = Result.ok (.Ok (), input2') ∧
                parse.views.Input.context input2' = Result.ok (ctx3, cap3) ∧
                parse.Input.package_store cap3 ctx3 = Result.ok (sel3, tak3) ∧
                check.Checker.continuing tak3.t tak3.env ctx3 sel3 i0.d.params
                  i0.d.unsafe_ ck3.en.locals ck3.en.local_binders = Result.ok ck4 ∧
                inductive.eliminates_only_into_prop ck4 inds.slice ctors.slice (alloc.vec.Vec.deref params) res =
                  Result.ok (.Ok b, ck5)) →
              ∀ (ck7 : check.Checker) (G7 : Ghost) (Δ7 : Ctx) (ck8 : check.Checker) (recps : alloc.vec.Vec U32)
                (kLike : Bool) (elim : U32) (selfRec : inductive.Recursors)
                (Pv Mv Miv : List (U32 × RawTerm))
                (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
                (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)))
                (dsMeta : List env.Decl) (ctx4 : synthetic.Context) (cap4 tak4 : parse.Input) (sel4 : nbe.Store),
                Inv (engineWorld ck7.en) G7 Δ7 ck7.en →
                WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) →
                ck7.en.t = t7 →
                (∃ e7, ck7.en.env = e7 ∧
                  parse.views.Input.context { tak3 with t := t7, env := e7, checks := ck5.en.s } = Result.ok (ctx4, cap4) ∧
                  parse.Input.package_store cap4 ctx4 = Result.ok (sel4, tak4) ∧
                  check.Checker.with_safety tak4.t tak4.env ctx4 sel4 recps i0.d.unsafe_ = Result.ok ck7 ∧
                  (b = true → e7 = ck5.en.env ∧ t7 = ck5.en.t) ∧
                  (b = false → ∃ n, inductive.fresh_universe ck5.en.env (alloc.vec.Vec.deref i0.d.params) =
                    Result.ok (n, e7) ∧ term.Terms.level ck5.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7))) →
                inductive.recursor_declarations ck7 inds.slice ctors.slice
                  (alloc.vec.Vec.deref shapes) recnames.slice
                  (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) kLike elim = Result.ok (.Ok decls, ck8) →
                selfRec.names = recnames.slice →
                selfRec.universes = recps.slice →
                selfRec.k = kLike →
                RecDeclCerts rows ds ck5 ck7 ck8 selfRec out4.t.scope.nodes out4.t.u.levels Δ7 inds.val ctors.val i0
                  (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is →
                List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope.nodes Pv Mv Miv
                  (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
                  (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) kLike)
                  decls.val (inds.val.zipIdx 0) →
                (kLike = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
                  ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) →
                (b = true → elim = 0#u32 ∧ recps = i0.d.params) →
                (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
                  recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) →
                (List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta ∧
                  EnvOK inp1.t inp1.env synthetic.Context.LIVE
                    (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                      (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                        (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                            Function.update r c.d.name (some (ctorRow i0.params c)))
                          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                            rows)))) ∧
                  nbe.Known.new inp1.env synthetic.Context.LIVE = nbe.Known.new inp.env synthetic.Context.LIVE) →
                let rows4 := decls.val.foldl
                  (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                  (ctors.val.foldl
                    (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                      Function.update r c.d.name (some (ctorRow i0.params c)))
                    (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
                let rowsFinal := dsMeta.foldl
                  (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows4
                -- Settled coverage of every newly added safe row in `rowsFinal`
                (∀ n d, rowsFinal n = some d → rows n = none → d.unsafe_ = false → d.«partial» = false →
                  ∃ occ, B₁.resolve n = some occ) ∧
                -- Monotonicity of `rows ⊆ rowsFinal`
                (∀ n d, rows n = some d → rowsFinal n = some d) ∧
                -- Feed `inductive_declare_entry_sound`'s inner syntactic/binding obligations:
                ∃ (g_ck1 : GenContextC) (hnd0 : i0.d.params.val.Nodup)
                  (h0 : ι.nnested = 0) (hnsorts : ι.nsorts = inds.val.length)
                  (hnparams : ι.nparams = i0.params.val) (hnlevels : ι.nlevels = i0.d.params.val.length)
                  (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val)
                  (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here),
                  GenKnownMatch (engineWorld ck1.en) g_ck1 ∧
                  -- Bridge `L₀` (at LIVE) → `engineWorld ck1.en`
                  (∀ n d, CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) n →
                    (engineWorld ck1.en).decl n = some d → d.Safe → ∃ occ, L₀.B.resolve n = some occ) ∧
                  (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c →
                    CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c) ∧
                  (∀ sp ∈ fixedSpellings,
                    match g_ck1.resolve sp with
                    | none => L₀.B.support sp = none
                    | some n =>
                      match (engineWorld ck1.en).decl n with
                      | some d =>
                        if d.unsafe_ = false ∧ d.partial_ = false then
                          ∃ occ, L₀.B.resolve n = some occ ∧ L₀.B.support sp = some occ
                        else L₀.B.support sp = none
                      | none => L₀.B.support sp = none) ∧
                  ((∀ n d, g_ck1.resolve `Nat = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                      gLive0.resolve `Nat = some n ∧ (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d) ∧
                   (∀ n d, g_ck1.resolve `Nat.zero = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                      gLive0.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d) ∧
                   (∀ n d, g_ck1.resolve `Nat.succ = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                      gLive0.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d) ∧
                   (∀ n d, g_ck1.resolve `Bool = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                      gLive0.resolve `Bool = some n ∧ (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d)) ∧
                  (∀ cname op x y r occ rc,
                    (engineWorld ck1.en).ClassIs cname .Definition → (engineWorld ck1.en).natOp cname = some op →
                    (engineWorld ck1.en).authorized cname → NativeResult (engineWorld ck1.en) op x y r →
                    L₀.B.resolve cname = some occ → L₀.B.coord occ = some rc →
                    (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).natOp cname = some op ∧
                    (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).authorized cname ∧
                    NativeResult (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) op x y r) ∧
                  Fin.sum ι.nctors = ctors.val.length ∧
                  (inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0) ∧
                  (∀ (h0' : 0 < ι.nsorts) (c : inductive.Ctor),
                    inds.val.length = 1 → ctors.val = [c] →
                    ι.nctors ⟨0, h0'⟩ = 1 ∧
                      ∀ hc0 : 0 < ι.nctors ⟨0, h0'⟩, ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = c.fields.val) ∧
                  (∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
                    RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc →
                    FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs →
                    (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
                    (∀ s c (f : Fin (ι.ctors s c).nfields),
                      ((I.ctors s c).ordinary f).level = .zero ∨
                        ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
                    (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero)) ∧
                  (∀ (Δ_params₀ : Metalean.Ctx L₀.ζ i0.d.params.val.length 0 i0.params.val)
                      (lv₀ : Level i0.d.params.val.length),
                      TeleWF L₀.E (fun _ => True) .nil Δ_params₀ →
                      LvlDenotes i0.d.params.val ul lv₀ →
                      (∀ (s : Fin inds.val.length),
                        ∃ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                            (i0.params.val + (inds.val[s.val]'s.isLt).indices.val))
                          (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                          TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx ∧
                          ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                            i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                          ExprProjTeleOK L₀.E L₀.B (arenaCell ck1.en.t.scope.nodes) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                          (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ)) →
                      (∀ ν, (hnlevels ▸ I.level).eval ν = lv₀.eval ν) ∧
                      CtxEquiv L₀.E Δ_params₀ (hnlevels ▸ hnparams ▸ I.params) ∧
                      (∀ (s : Fin ι.nsorts),
                        let s' : Fin inds.val.length := ⟨s.val, hnsorts ▸ s.isLt⟩
                        ∀ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                            (i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val))
                          (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                          TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx →
                          ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                            i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s'.val]'s'.isLt).d.ty ty' →
                          (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ) →
                          CtxEquiv L₀.E (Δ_params₀ ++ Δ_idx)
                            (hnlevels ▸ (by rw [hnparams, hnindices s] :
                              ι.nparams + ι.nindices s = i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val) ▸
                              (I.params ++ I.indices s)) ∧
                          TeleWF L₀.E (fun _ => True) I.params (I.indices s))) ∧
                  BlockNamesFresh (engineWorld ck1.en) (fun c => ∃ occ, L₀.B.resolve c = some occ) inds.val ∧
                  (∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
                    (engineWorld ck1.en).authorized m) ∧
                  (∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
                    CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c ∨
                      c ∈ inds.val.map (·.d.name)) ∧
                  (∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (arenaCell ck3.en.t.scope.nodes) ct.d.ty rc ∧
                    rc.maxBound = 0 ∧ rc.freeBound = 0) ∧
                  CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnlevels i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice ∧
                  B₁.indDecor .here = some dec ∧
                  dec.onlyProp = b ∧
                  (∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
                    (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
                    B₁.indDecor (η.map (.step .refl)) = some dec₁ →
                    ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl)) ∧
                  IndRowsOblig B₁ dec recursive inds.val hnsorts ctors.val ∧
                  (∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
                    CtorRowBind B₁ dec
                      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                      ck3 G3 Δ3 inds.slice (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul
                      (arenaCell inp1.t.scope.nodes) i0.d.params.val hnd0 hnlevels (ctors.val[j]'hj) occ) ∧
                  RecrRowsOblig B₁ dec ck1.en.t.scope.nodes inp1.t.scope.nodes inp1.t.u.levels recps.val Pv Mv Miv i0.params
                    (Slice.len inds.slice) (Slice.len selfRec.minors) kLike inds.val hnsorts ctors.val decls.val ∧
                  (∀ n dRaw occ, rows n = some dRaw → B₁.resolve n = some occ → L₀.B.resolve n = some occ) ∧
                  (∀ n occ, B₁.resolve n = some occ →
                    ∃ d, (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d ∧ d.Safe) ∧
                  (∀ n d, CFootprint (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1) gLive1 KLive1 n →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d → d.Safe →
                    ∃ occ, B₁.resolve n = some occ) ∧
                  (∀ sp ∈ fixedSpellings,
                    match gLive1.resolve sp with
                    | none => B₁.support sp = none
                    | some n =>
                      match (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n with
                      | some d =>
                        if d.unsafe_ = false ∧ d.partial_ = false then
                          ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
                        else B₁.support sp = none
                      | none => B₁.support sp = none) ∧
                  GenKnownMatch (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1) gLive1 ∧
                  (∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
                    (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d →
                    B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
                    ¬ ((staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d ∧ L₀.B.resolve n = some occ) →
                    ∃ ind np nf, d.kind = .Constructor ind np nf) ∧
                  (∀ n d, gLive1.resolve `Nat = some n →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d → d.Safe →
                    (gLive0.resolve `Nat = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d₀ ∧ d₀.Safe) ∨
                    ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                      litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
                      (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                        litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT))) ∧
                  (∀ n d, gLive1.resolve `Nat.zero = some n →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d → d.Safe →
                    (gLive0.resolve `Nat.zero = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d₀ ∧ d₀.Safe) ∨
                    ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                      litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) ∧
                  (∀ n d, gLive1.resolve `Nat.succ = some n →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d → d.Safe →
                    (gLive0.resolve `Nat.succ = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d₀ ∧ d₀.Safe) ∨
                    ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                      litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) ∧
                  (∀ n d, gLive1.resolve `Bool = some n →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d → d.Safe →
                    (gLive0.resolve `Bool = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d₀ ∧ d₀.Safe) ∨
                    ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                      litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
                      litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
                      litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
                      ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT)) ∧
                  (∀ cname op x y r occ rc,
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).ClassIs cname .Definition →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).natOp cname = some op →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).authorized cname →
                    NativeResult (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1) op x y r →
                    B₁.resolve cname = some occ → B₁.coord occ = some rc →
                    (∃ rc₀, (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).ClassIs cname .Definition ∧
                      (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).natOp cname = some op ∧
                      (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).authorized cname ∧
                      NativeResult (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) op x y r ∧
                      L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl)) ∨
                    ∃ (h' a' b' T r' : Expr (L₀.ζ.snoc (.inductive ι)) 0 0),
                      denoteCoord (L₀.E.snoc (.inductive I)) B₁ rc List.nil = some h' ∧
                      litN (L₀.E.snoc (.inductive I)) B₁ x = some a' ∧
                      litN (L₀.E.snoc (.inductive I)) B₁ y = some b' ∧
                      (∀ z, r = .nat z → litN (L₀.E.snoc (.inductive I)) B₁ z = some r') ∧
                      (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
                        ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
                          denoteCoord (L₀.E.snoc (.inductive I)) B₁ brc List.nil = some r') ∧
                      ((L₀.E.snoc (.inductive I))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)) ∧
                  (∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
                    (c : Fin (ι'.nctors sSort)) (hi : IsEmpty (Fin (ι'.nindices sSort)))
                    {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
                    GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl))
                      (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs)
                      sSort c hi ls
                      (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
                    GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
                      ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) ∧
                  NewIndPropProjOblig B₁) :
      M1EntryStep (inp, T₀)
        (inp', ⟨g₁, K₁, _, T₀.E.snoc (.inductive I), T₀.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩)

/-- A quotient package keeps the input's context-reset flag. -/
theorem quotient_package_reset {inp inp1 inp' : parse.Input} {decl : env.Decl} {kindStr : Str}
    (hqd : quotient.declare inp decl kindStr = Result.ok (.Ok (), inp1))
    (hfp : parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp')) :
    inp'.context_reset = inp.context_reset :=
  (finish_package_ok hfp).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (quotient_declare_outer_tables hqd).1.2.2.2

/-- The quotient type `Quot` declared from `inp` by `quotient::declare` and `finish_package`: under the
premises of the typed `declareQuotType`, the logical world gains `.quot` and the coupling moves to the new
target. Shared by the typed `declare` and the NDJSON `quot` record. -/
theorem quot_type_step {inp inp1 inp' : parse.Input} {decl : env.Decl} {s : String} {kindStr : Str}
    {T₀ : M1Target} (hE₀ : EnvWF T₀.E) (hC₀ : M1InputCoupled inp T₀)
    (hWA₀ : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T₀.g T₀.K
      (T₀.toLogicalWorld inp hE₀))
    (hroot : inp.root = false) (hdk : decl.kind = .Quot s) (hsEq : s = "type")
    (hStrEq : StdModel.strOfString s = Result.ok kindStr)
    (hqd : quotient.declare inp decl kindStr = Result.ok (.Ok (), inp1))
    (hfp : parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp'))
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (ηeq : Head T₀.ζ (.inductive Eq.sig))
      (hEqBlock : (T₀.E.get ηeq).block = Eq.block)
      (hndNew : decl.params.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr T₀.ζ decl.params.val.length 0)
      (htyD : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        decl.params.val hndNew .nil (fun _ => none) decl.ty ty₀)
      (htyP : ExprProjTeleOK T₀.E T₀.B (arenaCell inp.t.scope.nodes) decl.ty ty₀)
      (gCk : GenContextC)
      (hCkBridge : ∀ (ck6 : check.Checker) (e3 : env.Environment),
        ck6.en.env = e3 → ck6.en.context = synthetic.Context.LIVE →
        KnownOK e3 synthetic.Context.LIVE ck6.en.known →
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known →
        StoreOK ck6.en.t.u.levels ck6.en.t.scope →
        LevelArenaWF ck6.en.t.u.levels →
        NodeOverlayOK ck6.en → MetaOverlayOK ck6.en →
        ck6.en.locals.val ≠ [] →
        (∃ quot mk eq eA eB,
          ((kindStr = toStr "type" ∧ quot = decl.name ∧ eA = inp.env) ∨
            (kindStr ≠ toStr "type" ∧ env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA))) ∧
          env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
          env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3)) →
        (∀ n, (engineWorld ck6.en).decl n = (staticWorld inp.t inp.env inp.context inp.context.known).decl n) →
        DeclsKept inp.env e3 → NamesGrow inp.env e3 → NamesKeep inp.env e3 →
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes →
        ArenaExtends inp.t.u.levels ck6.en.t.u.levels →
        let W := engineWorld ck6.en
        GenKnownMatch W gCk ∧
        (∀ n, W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) ∧
        (∀ n d, CFootprint W gCk (CTermNames W.node decl.ty) n → W.decl n = some d → d.Safe →
          ∃ occ, T₀.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gCk.resolve sp with
          | none => T₀.B.support sp = none
          | some n =>
            match W.decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T₀.B.resolve n = some occ ∧ T₀.B.support sp = some occ
              else T₀.B.support sp = none
            | none => T₀.B.support sp = none) ∧
        ((∀ n d, gCk.resolve `Nat = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Bool = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
          NativeResult W op x y r → T₀.B.resolve cname = some occ → T₀.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (T₀.E.snoc (.quot ηeq)) T₀.pre.step)
      (hext : BindingTableExtends T₀.B B₁ (.step .refl))
      (hdecInj : ∀ {ι : IndSig} (η : Head T₀.ζ (.inductive ι))
        (dec₁ : IndBlockDecor (T₀.E.snoc (.quot ηeq)) (η.map (.step .refl))),
        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
        ∃ dec₀ : IndBlockDecor T₀.E η, T₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
      (hcoNew : B₁.coord occNew = some (.quotTy .here))
      (hBResNew : B₁.resolve decl.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        ((staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d ∧ T₀.B.resolve n = some occ) ∨
        (n = decl.name ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ ofL : Expr (T₀.ζ.snoc .quot) 0 0,
          litC (T₀.E.snoc (.quot ηeq)) B₁ `String.ofList List.nil = some ofL →
          ∃ ofL₀ : Expr T₀.ζ 0 0, litC T₀.E T₀.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map (.step .refl)))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs cname .Definition ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r ∧
          T₀.B.resolve cname = some occ ∧ T₀.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl))
      (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = decl.params.val.length),
        ∃ H : HeadSpec (T₀.ζ.snoc .quot) ℓ,
          quotHeadSpec (T₀.E.snoc (.quot ηeq)) .here .type ls = some H ∧
          ((T₀.E.snoc (.quot ηeq))[.nil] ⊢ H.type ≡
            (ty₀.map (.step .refl)){fun i : Param decl.params.val.length => ls[i.val]'(by have := i.isLt; omega)} typ))
      (hPropProj : ∀ hE₁ : EnvWF (T₀.E.snoc (.quot ηeq)),
        PropProjMotiveOK (LogicalWorld.mk _ (T₀.E.snoc (.quot ηeq)) hE₁ T₀.pre.step B₁
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁)) :
    ∃ hE₁ : EnvWF (T₀.E.snoc (.quot ηeq)),
      (ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels) ∧
      Nonempty (Σ' (st : DeclStreamStep (T₀.toCheckedWorld inp hE₀)
          (M1Target.toCheckedWorld ⟨g₁, K₁, _, T₀.E.snoc (.quot ηeq), T₀.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₁)),
        M1InputCoupled inp' ⟨g₁, K₁, _, T₀.E.snoc (.quot ηeq), T₀.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩ ∧
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  have hE₁ : EnvWF (T₀.E.snoc (.quot ηeq)) := .snoc hE₀ (.quot hEqBlock)
  let T₁ : M1Target := ⟨g₁, K₁, _, T₀.E.snoc (.quot ηeq), T₀.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩
  have hAll :
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
        g₁ K₁ (T₁.toLogicalWorld inp' hE₁) ∧
      M1InputCoupled inp' T₁ ∧
      ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels := by
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
      htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
    obtain ⟨quot, mk, eq, u, v, eA, eB, e3, ck6,
      hQ, hMk, hEq, _, _, _, _, _, _, _, _, huns, hpart, hnone,
      hnt', _, _, hN3, _, hKeys3, hDK3, hNG3, hNK3, hCkE3, hKn3, hKnNew3, hCkEnv, hCkCtx,
      hCkSt, hCkLv, hCkNo, hCkMe, hCkLoc, hExN, hExL,
      _, _, hjb', _, hpb', hst', hvw', _, htf', hctx', hgen', _, hMap, hVk, hchkInv', hPost⟩ :=
      quotient_package_entry_sound hok hlw hinst hnt hE hlive hroot htf hdk hStrEq hqd hfp
    have hDeclEqCk : ∀ n, (engineWorld ck6.en).decl n =
        (staticWorld inp.t inp.env inp.context inp.context.known).decl n := fun n => by
      have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
      rw [hEW, staticWorld_decl_eq_rows hCkE3, staticWorld_decl_eq_rows hE]
    obtain ⟨hGkmW, hAuthW, hFootW, hSpellW, hResW, hNatW⟩ :=
      hCkBridge ck6 e3 hCkEnv hCkCtx hKn3 hKnNew3 hCkSt hCkLv hCkNo hCkMe hCkLoc
        ⟨quot, mk, eq, eA, eB, hQ, hMk, hEq⟩ hDeclEqCk hDK3 hNG3 hNK3 hExN hExL
    obtain ⟨⟨_, hE'ctx, hok', hlw', hinst', hxN', hxL', _⟩, hMeta⟩ :=
      hPost gCk hGkmW hAuthW
    have hWACk : WorldAgreesC (engineWorld ck6.en) gCk (CTermNames (engineWorld ck6.en).node decl.ty)
        (LogicalWorld.mk T₀.ζ T₀.E hE₀ T₀.pre T₀.B
          (arenaCell ck6.en.t.scope.nodes) (arenaCell ck6.en.t.u.levels)
          decl.params.val hndNew false false) :=
      worldAgreesC_retarget hWA₀
        (arenaCell ck6.en.t.scope.nodes) (arenaCell ck6.en.t.u.levels)
        decl.params.val hndNew false false
        (fun k nd hk => hExN k nd hk) (fun k v hk => hExL k v hk)
        (fun n _ _ hd _ => by rw [← hDeclEqCk n]; exact hd)
        (fun n occ hres => by rw [hDeclEqCk n]; exact hWA₀.resolveSafe n occ hres)
        hFootW hSpellW hGkmW
        (fun e nd h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW] at h; exact h)
        (fun e nd h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW]; exact h)
        (fun l v h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW] at h; exact h)
        (fun l v h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW] at h; exact staticWorld_levels_eval l v h)
        hResW hNatW
    obtain ⟨lv, ty', _, _, _, hTyUniq⟩ := hMeta _ hWACk rfl rfl
    have htyDCk : ExprDenotes T₀.E .all T₀.B (arenaCell ck6.en.t.scope.nodes) (arenaCell ck6.en.t.u.levels)
        decl.params.val hndNew .nil (fun _ => none) decl.ty ty₀ := by
      have h1 := exprDenotes_map_env (bindingTableExtends_self T₀.B)
        (fun k nd hk => hExN k nd hk) (fun k v hk => hExL k v hk) htyD
      have hmap : Expr.map Sigs.Prefix.refl ty₀ = ty₀ :=
        (Expr.functor decl.params.val.length 0).map_id_apply T₀.ζ ty₀
      change ExprDenotes _ _ _ _ _ _ _ .nil _ _ (Expr.map Sigs.Prefix.refl ty₀) at h1
      rw [hmap] at h1
      exact h1
    have hTy₀ : T₀.E[.nil] ⊢ ty₀ : .sort lv := (hTyUniq ty₀ htyDCk).right
    have hWA1 : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
        g₁ K₁ (T₁.toLogicalWorld inp' hE₁) := by
      dsimp only [M1Target.toLogicalWorld] at hWA₀ ⊢
      exact quot_decl_step_type_sound (nNew := decl.name) (dNew := declInfo decl)
        (hndNew := hndNew) (occNew := occNew) (ηeq := ηeq) (ty₀ := ty₀)
        hWA₀ hEqBlock (by unfold declInfo; rw [hdk, hsEq])
        (by exact htyD) (by exact htyP) (by exact hTy₀)
        (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁
        B₁ hext (fun k nd hk => hxN' k nd hk) (fun k v hk => hxL' k v hk)
        hdecInj hcoNew
        (fun n d occ hd hres => by
          rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl⟩
          · exact .inl hOld
          · have hdEq : d = declInfo decl := by
              rw [staticWorld_decl_eq_rows hE'ctx] at hd
              simp [Function.update] at hd; exact hd.symm
            exact .inr ⟨rfl, hdEq, rfl⟩)
        hResolveSafe hResolvesFoot hSpellings hKnown
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
        ⟨hReservedStep.1, hReservedStep.2.1, hReservedStep.2.2.1, hReservedStep.2.2.2.1⟩ hNatStep
        (fun ls hlen => hHeadTy ls hlen)
        (hPropProj hE₁)
    have hxNm : ArenaExtends inp.env.names inp'.env.names := by
      rw [hN3]; exact (hNK3 hE.namesWF).2
    have hSubRows : ∀ n d', rows n = some d' → Function.update rows decl.name (some decl) n = some d' := by
      intro n d' hr
      have hne : n ≠ decl.name := fun heq => by rw [heq, hnone] at hr; cases hr
      simp [Function.update, hne, hr]
    have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
      intro slot text hsm
      rw [hctx'] at hsm ⊢
      have h0 := hknOK slot text hsm
      unfold synthetic.resolve at h0 ⊢
      simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
    have hxK : ArenaExtends inp.env.name_keys inp'.env.name_keys := by
      obtain ⟨hnw, hkw, hle, -⟩ := hnt
      have stepK : ∀ {a b : env.Environment} {q : Str} {n : U32}, env.Environment.name a q = Result.ok (n, b) →
          InMemoryArenaWF a.names → InMemoryArenaWF a.name_keys → arenaLen a.name_keys = arenaLen a.names →
          InMemoryArenaWF b.names ∧ InMemoryArenaWF b.name_keys ∧ arenaLen b.name_keys = arenaLen b.names ∧
            ArenaExtends a.name_keys b.name_keys := fun h => (name_frame h).keys
      have hA : InMemoryArenaWF eA.names ∧ InMemoryArenaWF eA.name_keys ∧
          arenaLen eA.name_keys = arenaLen eA.names ∧ ArenaExtends inp.env.name_keys eA.name_keys := by
        rcases hQ with ⟨_, _, he⟩ | ⟨_, hq⟩
        · subst he; exact ⟨hnw, hkw, hle.symm, ArenaExtends.refl _⟩
        · exact stepK hq hnw hkw hle.symm
      obtain ⟨hnwA, hkwA, hleA, hxA⟩ := hA
      obtain ⟨hnwB, hkwB, hleB, hxB⟩ := stepK hMk hnwA hkwA hleA
      obtain ⟨-, -, -, hx3⟩ := stepK hEq hnwB hkwB hleB
      rw [hKeys3]
      exact fun i x h => hx3 i x (hxB i x (hxA i x h))
    have hHold' : HolderOK inp'.t inp'.env inp'.checks.verdict_known inp'.checks.native := by
      rw [hMap, hVk]
      exact HolderOK.grow hChkInv.2 hxN' hxL' (IndexExtends.of_extends hxK) (IndexExtends.of_extends hxNm)
        (rowsKept_of_rows hE.table hE'ctx.table hSubRows)
    have hStores' := storePool_extend_rows hE hE'ctx hxN' hxL' hxNm hxK hSubRows
      hst' (by rw [hgen']) (Or.inl ⟨hctx', fun h => (quotient_package_reset hqd hfp).symm.trans h⟩)
      (fun j hj => Or.inl (by rw [hjb'] at hj; exact hj)) (by rw [hpb']; exact hNoPb)
      (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
    have hC₁ : M1InputCoupled inp' T₁ := by
      refine ⟨Function.update rows decl.name (some decl), hok', hlw', hinst', hnt', hE'ctx,
        by rw [hctx']; exact hlive, by rw [hctx', hgen']; exact hgenLe, hknOK',
        by rw [hvw']; exact hvwCur, by rw [hvw']; exact hvwLoc, htf', by rw [hpb']; exact hNoPb,
        hStores', ⟨hchkInv', hHold'⟩, ?_, by rw [hjb']; exact hJobsGenUniq, ?_⟩
      · intro job hj
        rw [hjb'] at hj
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
        have hknJ' : KnownOK inp'.env job.context job.context.known := by
          intro slot text hsm
          have h0 := h7 slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
        have hEJ' : EnvOK inp'.t inp'.env job.context (Function.update rows decl.name (some decl)) :=
          envOK_change_ctx hE'ctx (fun text n hrt hres => by
            have hres0 : synthetic.resolve inp.env job.context text = Result.ok (some n) := by
              unfold synthetic.resolve at hres ⊢
              simp only [h4, Bool.false_eq_true, ↓reduceIte] at hres ⊢; exact hres
            exact hxNm n.val text (h8.reservedNamed text n hrt hres0))
        exact ⟨h1, h2, hSubRows _ _ h3, h4, by rw [hgen']; exact h5, by rw [hctx']; exact h6, hknJ', hEJ'⟩
      · intro n d' hr hu hp
        by_cases hne : n = decl.name
        · subst hne; exact Or.inl ⟨occNew, hBResNew⟩
        · simp only [Function.update, hne] at hr
          rcases hCov n d' hr hu hp with ⟨occ, hocc⟩ | ⟨j, hj, hjn⟩
          · exact Or.inl ⟨occ, hext.resolve_mono n occ hocc⟩
          · exact Or.inr ⟨j, by rw [hjb']; exact hj, hjn⟩
    exact ⟨hWA1, hC₁, hxN', hxL'⟩
  exact ⟨hE₁, ⟨hAll.2.2.1, hAll.2.2.2⟩, ⟨⟨⟨.step .refl, rfl, fun _ => hAll.1⟩, hAll.2.1, .step .refl trivial⟩⟩⟩


/-- A member of the quotient package (`Quot.mk`, `Quot.lift`, `Quot.ind`) declared from `inp` by
`quotient::declare` and `finish_package`: under the premises of the typed `declareQuotMember`, the coupling
moves to the new target over the same logical environment. Shared by the typed `declare` and the NDJSON
`quot` record. -/
theorem quot_member_step {inp inp1 inp' : parse.Input} {dName : U32} {dParams : alloc.vec.Vec U32} {dTy : U32}
    {dKind : env.Kind} {dUns dPart : Bool} {dId : Option (alloc.sync.Arc env.Identity)} {s : String} {kindStr : Str}
    {T₀ : M1Target} (hE₀ : EnvWF T₀.E) (hC₀ : M1InputCoupled inp T₀)
    (hWA₀ : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T₀.g T₀.K
      (T₀.toLogicalWorld inp hE₀))
    (hroot : inp.root = false) (hdk : dKind = .Quot s) (hksToS : kindStr = toStr s)
    (hStrEq : StdModel.strOfString s = Result.ok kindStr)
    (hqd : quotient.declare inp ⟨dName, dParams, dTy, dKind, dUns, dPart, dId⟩ kindStr = Result.ok (.Ok (), inp1))
    (hfp : parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp'))
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (η : Head T₀.ζ .quot) (rcNew : RoleCoord (ζ := T₀.ζ))
      (hqRole : ∀ s, (kindStr = toStr s →
        (s = "type" → rcNew = .quotTy η) ∧ (s = "ctor" → rcNew = .quotMk η) ∧
        (s = "lift" → rcNew = .quotLift η) ∧ (s = "ind" → rcNew = .quotInd η)))
      (hrcKind : ∃ qk : KQuotKind,
        (rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
        (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind))
      (hndNew : dParams.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr T₀.ζ dParams.val.length 0)
      (htyD : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        dParams.val hndNew .nil (fun _ => none) dTy ty₀)
      (htyP : ExprProjTeleOK T₀.E T₀.B (arenaCell inp.t.scope.nodes) dTy ty₀)
      (gCk : GenContextC)
      (hCkBridge : ∀ (ck6 : check.Checker) (e3 : env.Environment),
        ck6.en.env = e3 → ck6.en.context = synthetic.Context.LIVE →
        KnownOK e3 synthetic.Context.LIVE ck6.en.known →
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known →
        StoreOK ck6.en.t.u.levels ck6.en.t.scope →
        LevelArenaWF ck6.en.t.u.levels →
        NodeOverlayOK ck6.en → MetaOverlayOK ck6.en →
        ck6.en.locals.val ≠ [] →
        (∃ quot mk eq eA eB,
          ((kindStr = toStr "type" ∧ quot = dName ∧ eA = inp.env) ∨
            (kindStr ≠ toStr "type" ∧ env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA))) ∧
          env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
          env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3)) →
        (∀ n, (engineWorld ck6.en).decl n = (staticWorld inp.t inp.env inp.context inp.context.known).decl n) →
        DeclsKept inp.env e3 → NamesGrow inp.env e3 → NamesKeep inp.env e3 →
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes →
        ArenaExtends inp.t.u.levels ck6.en.t.u.levels →
        let W := engineWorld ck6.en
        GenKnownMatch W gCk ∧
        (∀ n, W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) ∧
        (∀ n d, CFootprint W gCk (CTermNames W.node dTy) n → W.decl n = some d → d.Safe →
          ∃ occ, T₀.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gCk.resolve sp with
          | none => T₀.B.support sp = none
          | some n =>
            match W.decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T₀.B.resolve n = some occ ∧ T₀.B.support sp = some occ
              else T₀.B.support sp = none
            | none => T₀.B.support sp = none) ∧
        ((∀ n d, gCk.resolve `Nat = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Bool = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
          NativeResult W op x y r → T₀.B.resolve cname = some occ → T₀.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable T₀.E T₀.pre)
      (hext : BindingTableExtends T₀.B B₁ .refl)
      (hdecInj : ∀ {ι : IndSig} (ηi : Head T₀.ζ (.inductive ι))
        (dec₁ : IndBlockDecor T₀.E (ηi.map .refl)),
        B₁.indDecor (ηi.map .refl) = some dec₁ →
        ∃ dec₀ : IndBlockDecor T₀.E ηi, T₀.B.indDecor ηi = some dec₀ ∧ dec₁ = dec₀.map .refl)
      (hcoNew : B₁.coord occNew = some rcNew)
      (hBResNew : B₁.resolve dName = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        ((staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d ∧ T₀.B.resolve n = some occ) ∨
        (n = dName ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ ofL : Expr T₀.ζ 0 0,
          litC T₀.E B₁ `String.ofList List.nil = some ofL →
          ∃ ofL₀ : Expr T₀.ζ 0 0, litC T₀.E T₀.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map .refl))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs cname .Definition ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r ∧
          T₀.B.resolve cname = some occ ∧ T₀.B.coord occ = some rc₀ ∧ rc = rc₀.map .refl)
      (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dParams.val.length) (qk : KQuotKind),
        ((rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
         (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind)) →
        ∃ H : HeadSpec T₀.ζ ℓ,
          quotHeadSpec T₀.E η qk ls = some H ∧
          (T₀.E[.nil] ⊢ H.type ≡
            ty₀{fun i : Param dParams.val.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
    (ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels) ∧
    Nonempty (Σ' (st : DeclStreamStep (T₀.toCheckedWorld inp hE₀)
        (M1Target.toCheckedWorld ⟨g₁, K₁, T₀.ζ, T₀.E, T₀.pre, B₁, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₀)),
      M1InputCoupled inp' ⟨g₁, K₁, T₀.ζ, T₀.E, T₀.pre, B₁, ps₁, hnodup₁, u₁, p₁⟩ ∧
      Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  let decl : env.Decl := ⟨dName, dParams, dTy, dKind, dUns, dPart, dId⟩
  let T₁ : M1Target := ⟨g₁, K₁, T₀.ζ, T₀.E, T₀.pre, B₁, ps₁, hnodup₁, u₁, p₁⟩
  have hAll :
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
        g₁ K₁ (T₁.toLogicalWorld inp' hE₀) ∧
      M1InputCoupled inp' T₁ ∧
      ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels := by
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
      htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
    obtain ⟨quot, mk, eq, u, v, eA, eB, e3, ck6,
      hQ, hMk, hEq, _, _, _, _, _, _, _, _, huns, hpart, hnone,
      hnt', _, _, hN3, _, hKeys3, hDK3, hNG3, hNK3, hCkE3, hKn3, hKnNew3, hCkEnv, hCkCtx,
      hCkSt, hCkLv, hCkNo, hCkMe, hCkLoc, hExN, hExL,
      _, _, hjb', _, hpb', hst', hvw', _, htf', hctx', hgen', _, hMap, hVk, hchkInv', hPost⟩ :=
      quotient_package_entry_sound hok hlw hinst hnt hE hlive hroot htf hdk hStrEq hqd hfp
    have hDeclEqCk : ∀ n, (engineWorld ck6.en).decl n =
        (staticWorld inp.t inp.env inp.context inp.context.known).decl n := fun n => by
      have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
      rw [hEW, staticWorld_decl_eq_rows hCkE3, staticWorld_decl_eq_rows hE]
    obtain ⟨hGkmW, hAuthW, hFootW, hSpellW, hResW, hNatW⟩ :=
      hCkBridge ck6 e3 hCkEnv hCkCtx hKn3 hKnNew3 hCkSt hCkLv hCkNo hCkMe hCkLoc
        ⟨quot, mk, eq, eA, eB, hQ, hMk, hEq⟩ hDeclEqCk hDK3 hNG3 hNK3 hExN hExL
    obtain ⟨⟨_, hE'ctx, hok', hlw', hinst', hxN', hxL', _⟩, hMeta⟩ :=
      hPost gCk hGkmW hAuthW
    have hWACk : WorldAgreesC (engineWorld ck6.en) gCk (CTermNames (engineWorld ck6.en).node dTy)
        (LogicalWorld.mk T₀.ζ T₀.E hE₀ T₀.pre T₀.B
          (arenaCell ck6.en.t.scope.nodes) (arenaCell ck6.en.t.u.levels)
          dParams.val hndNew false false) :=
      worldAgreesC_retarget hWA₀
        (arenaCell ck6.en.t.scope.nodes) (arenaCell ck6.en.t.u.levels)
        dParams.val hndNew false false
        (fun k nd hk => hExN k nd hk) (fun k v hk => hExL k v hk)
        (fun n _ _ hd _ => by rw [← hDeclEqCk n]; exact hd)
        (fun n occ hres => by rw [hDeclEqCk n]; exact hWA₀.resolveSafe n occ hres)
        hFootW hSpellW hGkmW
        (fun e nd h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW] at h; exact h)
        (fun e nd h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW]; exact h)
        (fun l v h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW] at h; exact h)
        (fun l v h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW] at h; exact staticWorld_levels_eval l v h)
        hResW hNatW
    obtain ⟨lv, ty', _, _, _, hTyUniq⟩ := hMeta _ hWACk rfl rfl
    have htyDCk : ExprDenotes T₀.E .all T₀.B (arenaCell ck6.en.t.scope.nodes) (arenaCell ck6.en.t.u.levels)
        dParams.val hndNew .nil (fun _ => none) dTy ty₀ := by
      have h1 := exprDenotes_map_env (bindingTableExtends_self T₀.B)
        (fun k nd hk => hExN k nd hk) (fun k v hk => hExL k v hk) htyD
      have hmap : Expr.map Sigs.Prefix.refl ty₀ = ty₀ :=
        (Expr.functor dParams.val.length 0).map_id_apply T₀.ζ ty₀
      change ExprDenotes _ _ _ _ _ _ _ .nil _ _ (Expr.map Sigs.Prefix.refl ty₀) at h1
      rw [hmap] at h1
      exact h1
    have hTy₀ : T₀.E[.nil] ⊢ ty₀ : .sort lv := (hTyUniq ty₀ htyDCk).right
    have hWA1 : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
        g₁ K₁ (T₁.toLogicalWorld inp' hE₀) := by
      exact quot_decl_step_member_sound (L₀ := T₀.toLogicalWorld inp hE₀) (nNew := dName) (dNew := declInfo decl)
        (hndNew := hndNew) (occNew := occNew) (q := s) (η := η) (rcNew := rcNew)
        (ty₀ := ty₀) hWA₀ (by unfold declInfo; dsimp only [decl]; rw [hdk])
        (hqRole s hksToS) hrcKind htyD htyP hTy₀
        (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁
        B₁ hext (fun k nd hk => hxN' k nd hk) (fun k v hk => hxL' k v hk)
        hdecInj hcoNew
        (fun n d occ hd hres => by
          rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl⟩
          · exact .inl hOld
          · have hdEq : d = declInfo decl := by
              rw [staticWorld_decl_eq_rows hE'ctx] at hd
              simp [Function.update] at hd; exact hd.symm
            exact .inr ⟨rfl, hdEq, rfl⟩)
        hResolveSafe hResolvesFoot hSpellings hKnown
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
        ⟨hReservedStep.1, hReservedStep.2.1, hReservedStep.2.2.1, hReservedStep.2.2.2.1⟩ hNatStep
        (fun ls hlen qk hqk => hHeadTy ls hlen qk hqk)
    have hxNm : ArenaExtends inp.env.names inp'.env.names := by
      rw [hN3]; exact (hNK3 hE.namesWF).2
    have hSubRows : ∀ n d', rows n = some d' → Function.update rows dName (some decl) n = some d' := by
      intro n d' hr
      have hne : n ≠ dName := fun heq => by rw [heq, hnone] at hr; cases hr
      simp [Function.update, hne, hr]
    have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
      intro slot text hsm
      rw [hctx'] at hsm ⊢
      have h0 := hknOK slot text hsm
      unfold synthetic.resolve at h0 ⊢
      simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
    have hxK : ArenaExtends inp.env.name_keys inp'.env.name_keys := by
      obtain ⟨hnw, hkw, hle, -⟩ := hnt
      have stepK : ∀ {a b : env.Environment} {q : Str} {n : U32}, env.Environment.name a q = Result.ok (n, b) →
          InMemoryArenaWF a.names → InMemoryArenaWF a.name_keys → arenaLen a.name_keys = arenaLen a.names →
          InMemoryArenaWF b.names ∧ InMemoryArenaWF b.name_keys ∧ arenaLen b.name_keys = arenaLen b.names ∧
            ArenaExtends a.name_keys b.name_keys := fun h => (name_frame h).keys
      have hA : InMemoryArenaWF eA.names ∧ InMemoryArenaWF eA.name_keys ∧
          arenaLen eA.name_keys = arenaLen eA.names ∧ ArenaExtends inp.env.name_keys eA.name_keys := by
        rcases hQ with ⟨_, _, he⟩ | ⟨_, hq⟩
        · subst he; exact ⟨hnw, hkw, hle.symm, ArenaExtends.refl _⟩
        · exact stepK hq hnw hkw hle.symm
      obtain ⟨hnwA, hkwA, hleA, hxA⟩ := hA
      obtain ⟨hnwB, hkwB, hleB, hxB⟩ := stepK hMk hnwA hkwA hleA
      obtain ⟨-, -, -, hx3⟩ := stepK hEq hnwB hkwB hleB
      rw [hKeys3]
      exact fun i x h => hx3 i x (hxB i x (hxA i x h))
    have hHold' : HolderOK inp'.t inp'.env inp'.checks.verdict_known inp'.checks.native := by
      rw [hMap, hVk]
      exact HolderOK.grow hChkInv.2 hxN' hxL' (IndexExtends.of_extends hxK) (IndexExtends.of_extends hxNm)
        (rowsKept_of_rows hE.table hE'ctx.table hSubRows)
    have hStores' := storePool_extend_rows hE hE'ctx hxN' hxL' hxNm hxK hSubRows
      hst' (by rw [hgen']) (Or.inl ⟨hctx', fun h => (quotient_package_reset hqd hfp).symm.trans h⟩)
      (fun j hj => Or.inl (by rw [hjb'] at hj; exact hj)) (by rw [hpb']; exact hNoPb)
      (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
    have hC₁ : M1InputCoupled inp' T₁ := by
      refine ⟨Function.update rows dName (some decl), hok', hlw', hinst', hnt', hE'ctx,
        by rw [hctx']; exact hlive, by rw [hctx', hgen']; exact hgenLe, hknOK',
        by rw [hvw']; exact hvwCur, by rw [hvw']; exact hvwLoc, htf', by rw [hpb']; exact hNoPb,
        hStores', ⟨hchkInv', hHold'⟩, ?_, by rw [hjb']; exact hJobsGenUniq, ?_⟩
      · intro job hj
        rw [hjb'] at hj
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
        have hknJ' : KnownOK inp'.env job.context job.context.known := by
          intro slot text hsm
          have h0 := h7 slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
        have hEJ' : EnvOK inp'.t inp'.env job.context (Function.update rows dName (some decl)) :=
          envOK_change_ctx hE'ctx (fun text n hrt hres => by
            have hres0 : synthetic.resolve inp.env job.context text = Result.ok (some n) := by
              unfold synthetic.resolve at hres ⊢
              simp only [h4, Bool.false_eq_true, ↓reduceIte] at hres ⊢; exact hres
            exact hxNm n.val text (h8.reservedNamed text n hrt hres0))
        exact ⟨h1, h2, hSubRows _ _ h3, h4, by rw [hgen']; exact h5, by rw [hctx']; exact h6, hknJ', hEJ'⟩
      · intro n d' hr hu hp
        by_cases hne : n = dName
        · subst hne; exact Or.inl ⟨occNew, hBResNew⟩
        · simp only [Function.update, decl, hne] at hr
          rcases hCov n d' hr hu hp with ⟨occ, hocc⟩ | ⟨j, hj, hjn⟩
          · exact Or.inl ⟨occ, hext.resolve_mono n occ hocc⟩
          · exact Or.inr ⟨j, by rw [hjb']; exact hj, hjn⟩
    exact ⟨hWA1, hC₁, hxN', hxL'⟩
  exact ⟨⟨hAll.2.2.1, hAll.2.2.2⟩, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2.1, .refl⟩⟩⟩

/-- `flush` with no queued job (`parse.rs:2079-2083`) keeps the coupling with the flush name tables, the
interning table and the name keys, and leaves the logical world where it was. -/
theorem flush_empty_stepF {inp inp' : parse.Input} {T : M1Target}
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    (hEmpty : inp.jobs.val = [])
    (hRust : parse.Input.flush inp = Result.ok (.Ok (), inp'))
    (hE₀ : EnvWF T.E) (hC₀ : M1InputCoupledF inp T)
    (hWA₀ : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.g T.K
      (T.toLogicalWorld inp hE₀)) :
    (inp'.env.name_intern = inp.env.name_intern ∧
      ∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) ∧
    Nonempty (Σ' (st : DeclStreamStep (T.toCheckedWorld inp hE₀) (T.toCheckedWorld inp' hE₀)),
      M1InputCoupledF inp' T ∧ Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  have hAll :
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
        T.g T.K (T.toLogicalWorld inp' hE₀) ∧
      M1InputCoupledF inp' T ∧
      (inp'.env.name_intern = inp.env.name_intern ∧
        ∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) := by
    have hC := hC₀
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hNoPb, _⟩ := hC
    obtain rfl := flush_empty_eq hMapErrOk hEmpty hNoPb hRust
    exact ⟨hWA₀, hC₀, rfl, fun _ => rfl⟩
  exact ⟨hAll.2.2, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2.1, .refl⟩⟩⟩


#print axioms flush_empty_stepF

/-- `flush` of a batch (`parse.rs:2079-2083`) keeps the coupling with the flush name tables, the interning table
and the name keys, and moves the logical world by the batch's admission. -/
theorem flush_batch_stepF {inp inp' : parse.Input} {T₀ T₁ : M1Target}
    (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
      (f : F) (h : parse.checkers.Handle T0) (res : T0),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    (gOf : synthetic.Context → GenContextC)
    (hJobsWorld : ∀ job ∈ inp.jobs.val,
      (∀ n, (staticWorld inp.t inp.env job.context job.context.known).authorized n →
        (∀ z, (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero = some z →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero z) ∧
        (∀ s, (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ = some s →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ s)) ∧
      GenKnownMatch (staticWorld inp.t inp.env job.context job.context.known) (gOf job.context))
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (closed : DeclsClosed inp.t inp.env)
    (jobs : ∀ j ∈ inp.jobs.val, KnownResolutions inp.env j.context j.context.known ∧
      TermClosed inp.t j.decl.ty ∧ ∀ v ∈ j.value.toList, TermClosed inp.t v)
    (hRust : parse.Input.flush inp = Result.ok (.Ok (), inp'))
    (admit : FlushBatchAdmit inp' gOf inp.jobs.val T₀ T₁)
    (hE₀ : EnvWF T₀.E) (hC₀ : M1InputCoupledF inp T₀)
    (hWA₀ : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T₀.g T₀.K
      (T₀.toLogicalWorld inp hE₀)) :
    (inp'.env.name_intern = inp.env.name_intern ∧
      ∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) ∧
    ∃ (hE₁ : EnvWF T₁.E),
      Nonempty (Σ' (st : DeclStreamStep (T₀.toCheckedWorld inp hE₀) (T₁.toCheckedWorld inp' hE₁)),
        M1InputCoupledF inp' T₁ ∧ Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  have hFlushPrep := flush_batch_prep (T₁ := T₁) hPool hCatch hArcGetMut hMapErrOk gOf hJobsWorld base closed jobs
    hRust hE₀ hC₀
  have hWA0' : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
      T₀.g T₀.K (T₀.toLogicalWorld inp' hE₀) := by
    rw [hFlushPrep.1, hFlushPrep.2.1]; exact hWA₀
  let ⟨hE₁, stBatch, hSuppBatch, hResMono, hCovBatch⟩ :=
    admit.run hE₀ hWA0' hFlushPrep.2.2.1 hFlushPrep.2.2.2.1
  let hStPre : DeclStreamStep (T₀.toCheckedWorld inp hE₀) (T₀.toCheckedWorld inp' hE₀) :=
    { stepPre := .refl
      preEq := Category.comp_id _
      preserves := fun hW => by dsimp only [M1Target.toCheckedWorld] at hW ⊢; rw [hFlushPrep.1, hFlushPrep.2.1]; exact hW }
  let hSt : DeclStreamStep (T₀.toCheckedWorld inp hE₀) (T₁.toCheckedWorld inp' hE₁) :=
    declStreamStep_comp hStPre stBatch
  exact ⟨hFlushPrep.2.2.2.2.2, hE₁, ⟨⟨hSt, hFlushPrep.2.2.2.2.1 hResMono hCovBatch, forallEnv_comp_local .refl hSuppBatch⟩⟩⟩


#print axioms flush_batch_stepF

/-- **Compilation of every `M1EntryStep` into `EnvWF` + `DeclStreamStep` + `M1InputCoupled`
+ `ForallEnv (StepOK Entry.SetSupported)`:** calls §2 (`input_str_name_sound`, `input_num_name_sound`,
`input_level_sound`, `input_node_sound`, `worldAgreesC_of_builder_step`), §3 (`flush_batch_prep`,
`FlushBatchAdmit.run`), and §4 (`declare_ok_dispatch`, `input_install_safe_ok`,
`quotient_declare_entry_sound`, `inductive_declare_entry_sound`) directly, deriving `EnvWF`,
`DeclStreamStep`, `WorldAgreesC`, and `M1InputCoupled` from the entry-point calls and the explicit
side-conditions recorded on `M1EntryStep`. -/
theorem M1EntryStep.toDeclStep {p₀ p₁ : parse.Input × M1Target}
    (step : M1EntryStep p₀ p₁) (hE₀ : EnvWF p₀.2.E)
    (hC₀ : M1InputCoupled p₀.1 p₀.2)
    (hWA₀ : WorldAgreesC (staticWorld p₀.1.t p₀.1.env p₀.1.context p₀.1.context.known)
      p₀.2.g p₀.2.K (p₀.2.toLogicalWorld p₀.1 hE₀)) :
    ∃ (hE₁ : EnvWF p₁.2.E),
      Nonempty (Σ' (st : DeclStreamStep (p₀.2.toCheckedWorld p₀.1 hE₀) (p₁.2.toCheckedWorld p₁.1 hE₁)),
        M1InputCoupled p₁.1 p₁.2 ∧
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  cases step with
  | @strName inp inp' pre n part T hRust hAuthEq hStoreAuth =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hAll :
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
          T.g T.K (T.toLogicalWorld inp' hE₀) ∧
        M1InputCoupled inp' T := by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
        htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
      obtain ⟨hinp', hDK, hNG, hNK, hNC, hxNm, hnt', hE', _, hxK⟩ := input_str_name_sound hnt hE hRust
      have htEq : inp'.t = inp.t := by rw [hinp']
      have hctxEq : inp'.context = inp.context := by rw [hinp']
      have hDeclEq : ∀ m, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl m =
          (staticWorld inp.t inp.env inp.context inp.context.known).decl m := fun m => by
        rw [staticWorld_decl_eq_rows (by rw [hctxEq]; exact hE'), staticWorld_decl_eq_rows hE]
      have hNatOpEq : ∀ m op,
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl m ≠ none →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp m = some op →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp m = some op := by
        intro m op hdne hnop
        rw [hDeclEq m, staticWorld_decl_eq_rows hE] at hdne
        cases hr : rows m with
        | none => rw [hr] at hdne; exact (hdne rfl).elim
        | some d =>
          have hmLt : m.val < arenaLen inp.env.names := hE.rowsNamed m d hr
          obtain ⟨s0, hs0⟩ := arenaCell_of_lt hE.namesWF hmLt
          have hIdxEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp'.env.names (UScalar.cast .Usize m) =
              verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp.env.names (UScalar.cast .Usize m) := by
            unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
            have hg0 : verified_arena.Arena.try_get inp.env.names (UScalar.cast .Usize m) =
                Result.ok (arenaCell inp.env.names (UScalar.cast .Usize m).val) := by
              rw [arena_try_get_eq_append _ hE.namesWF, arenaCell_eq_append hE.namesWF]
            have hg1 : verified_arena.Arena.try_get inp'.env.names (UScalar.cast .Usize m) =
                Result.ok (arenaCell inp'.env.names (UScalar.cast .Usize m).val) := by
              rw [arena_try_get_eq_append _ hE'.namesWF, arenaCell_eq_append hE'.namesWF]
            unfold verified_arena.Arena.try_get at hg0 hg1
            simp only [lift, alloc.sync.Arc.deref, bind_ok] at hg0 hg1 ⊢
            rw [hg0, hg1]
            have hc0 : arenaCell inp.env.names (UScalar.cast .Usize m).val = some s0 := by simpa using hs0
            rw [hc0, hxNm _ _ hc0]
          dsimp only [staticWorld] at hnop ⊢
          split at hnop
          · rename_i h1
            have hEqOp : h1.choose = op := Option.some.inj hnop
            obtain ⟨s1, hs1, hnat1⟩ := h1.choose_spec
            obtain ⟨a, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
            obtain ⟨i, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
            obtain ⟨a1, ha1, hs1⟩ := bind_eq_ok hs1
            rw [hIdxEq] at ha1
            have hs1' : (do
              let a ← env.Environment.impl.names inp.env
              let i ← lift (UScalar.cast .Usize m)
              let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
              Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s1 := by
              rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs1
            split
            · rename_i h0
              obtain ⟨s0', hs0', hnat0⟩ := h0.choose_spec
              rw [hs1'] at hs0'
              cases Result.ok_injective hs0'
              rw [hnat1] at hnat0
              rw [← Option.some.inj (Result.ok_injective hnat0), hEqOp]
            · rename_i h0
              exact (h0 ⟨h1.choose, s1, hs1', hnat1⟩).elim
          · cases hnop
      have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.g := by
        rw [hctxEq]; cases hWA₀.knownMatch; constructor <;> assumption
      have hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [htEq]; exact ArenaExtends.refl _
      have hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [htEq]; exact ArenaExtends.refl _
      have hWBuild := worldAgreesC_of_builder_step (t₁ := inp'.t) (ev₁ := inp'.env) (ctx := inp.context)
        (kn := inp.context.known) hE hWA₀ rfl rfl
        (by simpa [hctxEq] using hDeclEq) (by simpa [hctxEq] using hAuthEq)
        (by simpa [hctxEq] using hNatOpEq) hxN hxL (by simpa [hctxEq] using hkm₁)
      have hC₁ : M1InputCoupled inp' T := by
        have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
          intro slot text hsm
          rw [hctxEq] at hsm ⊢
          have h0 := hknOK slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
        have hE'ctx : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctxEq]; exact hE'
        have hStores' := storePool_extend_rows hE hE'ctx hxN hxL hxNm hxK (fun _ _ h => h)
          (by rw [hinp']) (by rw [hinp']) (Or.inl ⟨hctxEq, fun h => by rw [hinp'] at h; exact h⟩)
          (fun j hj => Or.inl (by rw [hinp'] at hj; exact hj)) (by rw [hinp']; exact hNoPb)
          (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
        have hHold' : HolderOK inp'.t inp'.env inp'.checks.verdict_known inp'.checks.native := by
          rw [hinp']
          exact HolderOK.grow hChkInv.2 (ArenaExtends.refl _) (ArenaExtends.refl _) (IndexExtends.of_extends hxK)
            (IndexExtends.of_extends hxNm) (fun m d hd => ⟨d, by rw [hDK.1]; exact hd, RowKept.refl d⟩)
        refine ⟨rows, by rw [htEq]; exact hok, by rw [htEq]; exact hlw, by rw [htEq]; exact hinst,
          hnt', hE'ctx, by rw [hctxEq]; exact hlive,
          by rw [hinp']; exact hgenLe, hknOK', by rw [hinp']; exact hvwCur,
          by rw [hinp']; exact hvwLoc, by rw [hinp']; exact htf, by rw [hinp']; exact hNoPb,
          hStores', ⟨by rw [hinp']; exact hChkInv.1, hHold'⟩, ?_, by rw [hinp']; exact hJobsGenUniq,
          by rw [hinp']; exact hCov⟩
        intro job hj
        rw [hinp'] at hj
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
        have hknJ' : KnownOK inp'.env job.context job.context.known := by
          intro slot text hsm
          have h0 := h7 slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
        exact ⟨h1, h2, h3, h4, by rw [hinp']; exact h5, by rw [hctxEq]; exact h6, hknJ',
          (by rw [htEq]; exact h8.intern hDK hNG hNK hNC)⟩
      exact ⟨by simpa [M1Target.toLogicalWorld, hctxEq] using hWBuild.1, hC₁⟩
    exact ⟨hE₀, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2, .refl⟩⟩⟩
  | @numName inp inp' pre n part T hRust hAuthEq hStoreAuth =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hAll :
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
          T.g T.K (T.toLogicalWorld inp' hE₀) ∧
        M1InputCoupled inp' T := by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
        htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
      obtain ⟨hinp', hDK, hNG, hNK, hNC, hxNm, hnt', hE', _, hxK⟩ := input_num_name_sound hnt hE hRust
      have htEq : inp'.t = inp.t := by rw [hinp']
      have hctxEq : inp'.context = inp.context := by rw [hinp']
      have hDeclEq : ∀ m, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl m =
          (staticWorld inp.t inp.env inp.context inp.context.known).decl m := fun m => by
        rw [staticWorld_decl_eq_rows (by rw [hctxEq]; exact hE'), staticWorld_decl_eq_rows hE]
      have hNatOpEq : ∀ m op,
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl m ≠ none →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp m = some op →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp m = some op := by
        intro m op hdne hnop
        rw [hDeclEq m, staticWorld_decl_eq_rows hE] at hdne
        cases hr : rows m with
        | none => rw [hr] at hdne; exact (hdne rfl).elim
        | some d =>
          have hmLt : m.val < arenaLen inp.env.names := hE.rowsNamed m d hr
          obtain ⟨s0, hs0⟩ := arenaCell_of_lt hE.namesWF hmLt
          have hIdxEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp'.env.names (UScalar.cast .Usize m) =
              verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp.env.names (UScalar.cast .Usize m) := by
            unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
            have hg0 : verified_arena.Arena.try_get inp.env.names (UScalar.cast .Usize m) =
                Result.ok (arenaCell inp.env.names (UScalar.cast .Usize m).val) := by
              rw [arena_try_get_eq_append _ hE.namesWF, arenaCell_eq_append hE.namesWF]
            have hg1 : verified_arena.Arena.try_get inp'.env.names (UScalar.cast .Usize m) =
                Result.ok (arenaCell inp'.env.names (UScalar.cast .Usize m).val) := by
              rw [arena_try_get_eq_append _ hE'.namesWF, arenaCell_eq_append hE'.namesWF]
            unfold verified_arena.Arena.try_get at hg0 hg1
            simp only [lift, alloc.sync.Arc.deref, bind_ok] at hg0 hg1 ⊢
            rw [hg0, hg1]
            have hc0 : arenaCell inp.env.names (UScalar.cast .Usize m).val = some s0 := by simpa using hs0
            rw [hc0, hxNm _ _ hc0]
          dsimp only [staticWorld] at hnop ⊢
          split at hnop
          · rename_i h1
            have hEqOp : h1.choose = op := Option.some.inj hnop
            obtain ⟨s1, hs1, hnat1⟩ := h1.choose_spec
            obtain ⟨a, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
            obtain ⟨i, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
            obtain ⟨a1, ha1, hs1⟩ := bind_eq_ok hs1
            rw [hIdxEq] at ha1
            have hs1' : (do
              let a ← env.Environment.impl.names inp.env
              let i ← lift (UScalar.cast .Usize m)
              let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
              Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s1 := by
              rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs1
            split
            · rename_i h0
              obtain ⟨s0', hs0', hnat0⟩ := h0.choose_spec
              rw [hs1'] at hs0'
              cases Result.ok_injective hs0'
              rw [hnat1] at hnat0
              rw [← Option.some.inj (Result.ok_injective hnat0), hEqOp]
            · rename_i h0
              exact (h0 ⟨h1.choose, s1, hs1', hnat1⟩).elim
          · cases hnop
      have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.g := by
        rw [hctxEq]; cases hWA₀.knownMatch; constructor <;> assumption
      have hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [htEq]; exact ArenaExtends.refl _
      have hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [htEq]; exact ArenaExtends.refl _
      have hWBuild := worldAgreesC_of_builder_step (t₁ := inp'.t) (ev₁ := inp'.env) (ctx := inp.context)
        (kn := inp.context.known) hE hWA₀ rfl rfl
        (by simpa [hctxEq] using hDeclEq) (by simpa [hctxEq] using hAuthEq)
        (by simpa [hctxEq] using hNatOpEq) hxN hxL (by simpa [hctxEq] using hkm₁)
      have hC₁ : M1InputCoupled inp' T := by
        have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
          intro slot text hsm
          rw [hctxEq] at hsm ⊢
          have h0 := hknOK slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
        have hE'ctx : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctxEq]; exact hE'
        have hStores' := storePool_extend_rows hE hE'ctx hxN hxL hxNm hxK (fun _ _ h => h)
          (by rw [hinp']) (by rw [hinp']) (Or.inl ⟨hctxEq, fun h => by rw [hinp'] at h; exact h⟩)
          (fun j hj => Or.inl (by rw [hinp'] at hj; exact hj)) (by rw [hinp']; exact hNoPb)
          (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
        have hHold' : HolderOK inp'.t inp'.env inp'.checks.verdict_known inp'.checks.native := by
          rw [hinp']
          exact HolderOK.grow hChkInv.2 (ArenaExtends.refl _) (ArenaExtends.refl _) (IndexExtends.of_extends hxK)
            (IndexExtends.of_extends hxNm) (fun m d hd => ⟨d, by rw [hDK.1]; exact hd, RowKept.refl d⟩)
        refine ⟨rows, by rw [htEq]; exact hok, by rw [htEq]; exact hlw, by rw [htEq]; exact hinst,
          hnt', hE'ctx, by rw [hctxEq]; exact hlive,
          by rw [hinp']; exact hgenLe, hknOK', by rw [hinp']; exact hvwCur,
          by rw [hinp']; exact hvwLoc, by rw [hinp']; exact htf, by rw [hinp']; exact hNoPb,
          hStores', ⟨by rw [hinp']; exact hChkInv.1, hHold'⟩, ?_, by rw [hinp']; exact hJobsGenUniq,
          by rw [hinp']; exact hCov⟩
        intro job hj
        rw [hinp'] at hj
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
        have hknJ' : KnownOK inp'.env job.context job.context.known := by
          intro slot text hsm
          have h0 := h7 slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
        exact ⟨h1, h2, h3, h4, by rw [hinp']; exact h5, by rw [hctxEq]; exact h6, hknJ',
          (by rw [htEq]; exact h8.intern hDK hNG hNK hNC)⟩
      exact ⟨by simpa [M1Target.toLogicalWorld, hctxEq] using hWBuild.1, hC₁⟩
    exact ⟨hE₀, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2, .refl⟩⟩⟩
  | @level inp inp' lv idx T hRust =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hAll :
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
          T.g T.K (T.toLogicalWorld inp' hE₀) ∧
        M1InputCoupled inp' T := by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
        htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
      obtain ⟨hinp', ht', hok', hlw', hinst', hxL, _, hE'⟩ := input_level_sound hok hlw hinst hE hRust
      have hevEq : inp'.env = inp.env := by rw [hinp']
      have hctxEq : inp'.context = inp.context := by rw [hinp']
      have hscEq : inp'.t.scope = inp.t.scope := by rw [ht']
      have hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [hscEq]; exact ArenaExtends.refl _
      have hDeclEq : ∀ m, (staticWorld inp'.t inp'.env inp.context inp.context.known).decl m =
          (staticWorld inp.t inp.env inp.context inp.context.known).decl m := fun _ => by rw [hevEq]; rfl
      have hNatOpEq : ∀ m op,
          (staticWorld inp'.t inp'.env inp.context inp.context.known).decl m ≠ none →
          (staticWorld inp'.t inp'.env inp.context inp.context.known).natOp m = some op →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp m = some op := fun _ _ _ hn => by
        rw [hevEq] at hn; exact hn
      have hAuthEq : ∀ m, (staticWorld inp'.t inp'.env inp.context inp.context.known).authorized m =
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized m := fun m => by
        simp only [staticWorld, hevEq, nativeAuthorizedFrame inp.t inp'.t inp.env inp.context rows m hok hlw hE hxN hxL]
      have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env inp.context inp.context.known) T.g := by
        cases hWA₀.knownMatch; constructor <;> assumption
      have hWBuild := worldAgreesC_of_builder_step hE hWA₀ rfl rfl hDeclEq hAuthEq hNatOpEq hxN hxL hkm₁
      have hE'ctx : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctxEq]; exact hE'
      have hStores' : ∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows s :=
        storePool_extend_rows hE hE'ctx hxN hxL (by rw [hevEq]; exact ArenaExtends.refl _)
          (by rw [hevEq]; exact ArenaExtends.refl _) (fun _ _ h => h) (by rw [hinp']) (by rw [hinp'])
          (Or.inl ⟨hctxEq, fun h => by rw [hinp'] at h; exact h⟩) (fun j hj => Or.inl (by rw [hinp'] at hj; exact hj))
          (by rw [hinp']; exact hNoPb)
          (fun _ _ _ ctx _ _ hcE m hm => by
            rw [hevEq, nativeAuthorizedFrame inp.t inp'.t inp.env ctx rows m hok hlw hcE hxN hxL]; exact hm)
          hStores
      have hC₁ : M1InputCoupled inp' T := by
        have hHold' : HolderOK inp'.t inp'.env inp'.checks.verdict_known inp'.checks.native := by
          rw [hinp']
          exact HolderOK.grow hChkInv.2 hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _)
        refine ⟨rows, hok', hlw', hinst', by rw [hevEq]; exact hnt,
          hE'ctx, by rw [hctxEq]; exact hlive, by rw [hinp']; exact hgenLe,
          by rw [hevEq, hctxEq]; exact hknOK, by rw [hinp']; exact hvwCur,
          by rw [hinp']; exact hvwLoc, by rw [hinp']; exact htf, by rw [hinp']; exact hNoPb,
          hStores', ⟨by rw [hinp']; exact hChkInv.1, hHold'⟩, ?_, by rw [hinp']; exact hJobsGenUniq,
          by rw [hinp']; exact hCov⟩
        intro job hj
        rw [hinp'] at hj
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
        exact ⟨h1, h2, h3, h4, by rw [hinp']; exact h5, by rw [hctxEq]; exact h6,
          by rw [hevEq]; exact h7,
          by rw [hevEq]; exact h8.grow hxN hlw.mem hlw'.mem hxL⟩
      exact ⟨by simpa [M1Target.toLogicalWorld, hctxEq] using hWBuild.1, hC₁⟩
    exact ⟨hE₀, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2, .refl⟩⟩⟩
  | @node inp inp' nd idx raw T hraw hRust =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hAll :
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
          T.g T.K (T.toLogicalWorld inp' hE₀) ∧
        M1InputCoupled inp' T := by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
        htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
      obtain ⟨hinp', ht', hok', hlw', hinst', hxN, _, _, hE'⟩ := input_node_sound hok hlw hinst hE hraw hRust
      have hevEq : inp'.env = inp.env := by rw [hinp']
      have hctxEq : inp'.context = inp.context := by rw [hinp']
      have huEq : inp'.t.u = inp.t.u := by rw [ht']
      have hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [huEq]; exact ArenaExtends.refl _
      have hDeclEq : ∀ m, (staticWorld inp'.t inp'.env inp.context inp.context.known).decl m =
          (staticWorld inp.t inp.env inp.context inp.context.known).decl m := fun _ => by rw [hevEq]; rfl
      have hNatOpEq : ∀ m op,
          (staticWorld inp'.t inp'.env inp.context inp.context.known).decl m ≠ none →
          (staticWorld inp'.t inp'.env inp.context inp.context.known).natOp m = some op →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp m = some op := fun _ _ _ hn => by
        rw [hevEq] at hn; exact hn
      have hAuthEq : ∀ m, (staticWorld inp'.t inp'.env inp.context inp.context.known).authorized m =
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized m := fun m => by
        simp only [staticWorld, hevEq, nativeAuthorizedFrame inp.t inp'.t inp.env inp.context rows m hok hlw hE hxN hxL]
      have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env inp.context inp.context.known) T.g := by
        cases hWA₀.knownMatch; constructor <;> assumption
      have hWBuild := worldAgreesC_of_builder_step hE hWA₀ rfl rfl hDeclEq hAuthEq hNatOpEq hxN hxL hkm₁
      have hE'ctx : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctxEq]; exact hE'
      have hStores' : ∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows s :=
        storePool_extend_rows hE hE'ctx hxN hxL (by rw [hevEq]; exact ArenaExtends.refl _)
          (by rw [hevEq]; exact ArenaExtends.refl _) (fun _ _ h => h) (by rw [hinp']) (by rw [hinp'])
          (Or.inl ⟨hctxEq, fun h => by rw [hinp'] at h; exact h⟩) (fun j hj => Or.inl (by rw [hinp'] at hj; exact hj))
          (by rw [hinp']; exact hNoPb)
          (fun _ _ _ ctx _ _ hcE m hm => by
            rw [hevEq, nativeAuthorizedFrame inp.t inp'.t inp.env ctx rows m hok hlw hcE hxN hxL]; exact hm)
          hStores
      have hC₁ : M1InputCoupled inp' T := by
        have hHold' : HolderOK inp'.t inp'.env inp'.checks.verdict_known inp'.checks.native := by
          rw [hinp']
          exact HolderOK.grow hChkInv.2 hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _)
        refine ⟨rows, hok', hlw', hinst', by rw [hevEq]; exact hnt,
          hE'ctx, by rw [hctxEq]; exact hlive, by rw [hinp']; exact hgenLe,
          by rw [hevEq, hctxEq]; exact hknOK, by rw [hinp']; exact hvwCur,
          by rw [hinp']; exact hvwLoc, by rw [hinp']; exact htf, by rw [hinp']; exact hNoPb,
          hStores', ⟨by rw [hinp']; exact hChkInv.1, hHold'⟩, ?_, by rw [hinp']; exact hJobsGenUniq,
          by rw [hinp']; exact hCov⟩
        intro job hj
        rw [hinp'] at hj
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
        exact ⟨h1, h2, h3, h4, by rw [hinp']; exact h5, by rw [hctxEq]; exact h6,
          by rw [hevEq]; exact h7,
          by rw [hevEq]; exact h8.grow hxN hlw.mem hlw'.mem hxL⟩
      exact ⟨by simpa [M1Target.toLogicalWorld, hctxEq] using hWBuild.1, hC₁⟩
    exact ⟨hE₀, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2, .refl⟩⟩⟩
  | @declareIdentical inp inp' d T hMapErr1 hIdent hRust =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hEq : inp' = inp := by
      obtain ⟨_, _, _, _, _, _, _, _, _, hvwCur, _⟩ := hC₀
      obtain ⟨_, _, _, _, hCases⟩ := declare_ok_dispatch hMapErr1 hvwCur hRust
      rcases hCases with ⟨_, rfl⟩ | ⟨hbad, _⟩
      · rfl
      · rw [hIdent] at hbad; cases Result.ok_injective hbad
    subst hEq
    exact ⟨hE₀, ⟨⟨⟨.refl, Category.comp_id _, id⟩, hC₀, .refl⟩⟩⟩
  | @declareConst inp inp' d T hMapErr1 hSafeDecl hNoSubmit hFresh hRust
      g₁ hResolvesFoot hSpellings hKnown hReservedStep hNatStep hStoreAuth =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hAll :
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
          g₁ T.K (M1Target.toLogicalWorld { T with g := g₁ } inp' hE₀) ∧
        M1InputCoupled inp' { T with g := g₁ } := by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
        htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
      obtain ⟨_, htfOut, _, _, hCases⟩ := declare_ok_dispatch hMapErr1 hvwCur hRust
      rcases hCases with ⟨hid, _⟩ | ⟨_, hArm⟩
      · rw [hFresh] at hid; cases Result.ok_injective hid
      · -- Extract the safe `parse.Input.install` call from the 4 safe const arms of `DeclareArm`:
        have hInstCall : ∃ (d0 : env.Decl) (valOpt : Option U32) (thm fp : Bool),
            d0.unsafe_ = false ∧ d0.«partial» = false ∧
            (d0.kind = .Axiom ∨ (∃ v hints, d0.kind = .Definition v hints ∧ valOpt = some v) ∨ d0.kind = .Opaque) ∧
            d0.name.val < arenaLen inp.env.names ∧
            parse.Input.install inp d0 valOpt thm fp = Result.ok (.Ok (), inp') := by
          rcases hSafeDecl with ⟨sig, rfl⟩ | ⟨sig, val, hints, rfl⟩ | ⟨sig, val, rfl⟩ | ⟨sig, val, rfl⟩
          · obtain ⟨d0, hsig, hinstC⟩ := hArm
            obtain ⟨_, _, _, hk, hu, hp, _, ⟨_, hnm⟩, _, _⟩ := signature_into_decl_ok hsig
            exact ⟨d0, none, false, false, hu, hp, .inl hk, arenaCell_some_lt hE.namesWF hnm, hinstC⟩
          · obtain ⟨_, d0, hsig, hinstC⟩ := hArm
            obtain ⟨_, _, _, hk, hu, hp, _, ⟨_, hnm⟩, _, _⟩ := signature_into_decl_ok hsig
            exact ⟨d0, some val, false, false, hu, hp, .inr (.inl ⟨val, hints, hk, rfl⟩),
              arenaCell_some_lt hE.namesWF hnm, hinstC⟩
          · obtain ⟨_, d0, hsig, hinstC⟩ := hArm
            obtain ⟨_, _, _, hk, hu, hp, _, ⟨_, hnm⟩, _, _⟩ := signature_into_decl_ok hsig
            exact ⟨d0, some val, true, true, hu, hp, .inr (.inr hk),
              arenaCell_some_lt hE.namesWF hnm, hinstC⟩
          · obtain ⟨_, d0, hsig, hinstC⟩ := hArm
            obtain ⟨_, _, _, hk, hu, hp, _, ⟨_, hnm⟩, _, _⟩ := signature_into_decl_ok hsig
            exact ⟨d0, some val, false, false, hu, hp, .inr (.inr hk),
              arenaCell_some_lt hE.namesWF hnm, hinstC⟩
        obtain ⟨d0, valOpt, thm, fp, huns0, hpart0, hkind0, hnamed0, hinstC⟩ := hInstCall
        obtain ⟨hNone0, _, _, d1, inpMid, lim, hd1Name, _, _, _, hd1Uns, hd1Part,
          htM, hchkM, hpdM, hpbM, hstM, hvwM, htrM, htfM, hdefM,
          henN, henNM, henNK, henNI, hntM, hliveM, hgenStepM, hknOKM, _, hEM, hjbM, hResetM, hNoAutoOrSub⟩ :=
          input_install_safe_ok hok hnt hE hlive hknOK hvwLoc ⟨huns0, hpart0⟩ hkind0 hnamed0 hinstC
        have hinp'Eq : inp' = { inpMid with count := inp'.count } := by
          rcases hNoAutoOrSub with heq | ⟨hdefFalse, hgeBatch, _⟩
          · exact heq
          · exfalso
            rcases hNoSubmit with hdefT | hlt
            · rw [hdefM] at hdefFalse; rw [hdefT] at hdefFalse; cases hdefFalse
            · rw [hjbM] at hgeBatch; simp at hgeBatch; omega
        have ht' : inp'.t = inp.t := by rw [hinp'Eq]; exact htM
        have henv' : inp'.env = inpMid.env := by rw [hinp'Eq]
        have hctx' : inp'.context = inpMid.context := by rw [hinp'Eq]
        have hgen' : inp'.generations = inpMid.generations := by rw [hinp'Eq]
        have hjb' : inp'.jobs.val = inp.jobs.val ++
            [{ decl := d1, value := valOpt, «theorem» := thm, limits := lim, context := inp'.context }] := by
          rw [hctx', hinp'Eq]; exact hjbM
        have hE' : EnvOK inp'.t inp'.env inp'.context (Function.update rows d0.name (some d1)) := by
          rw [hinp'Eq]; exact hEM
        have hSubRows : ∀ n d', rows n = some d' → Function.update rows d0.name (some d1) n = some d' := by
          intro n d' hr
          have hne : n ≠ d0.name := fun heq => by rw [heq, hNone0] at hr; cases hr
          simp [Function.update, hne, hr]
        have hDeclOld : ∀ n d' occ,
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d' →
            T.B.resolve n = some occ →
            (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d' := by
          intro n d' occ hd' hres
          obtain ⟨dOld, hdOld, _⟩ := hWA₀.resolveSafe n occ hres
          have hne : n ≠ d0.name := by
            intro heq; rw [heq, staticWorld_decl_eq_rows hE, hNone0] at hdOld; cases hdOld
          rw [staticWorld_decl_eq_rows hE'] at hd'
          rw [staticWorld_decl_eq_rows hE]
          simpa [Function.update, hne] using hd'
        have hResolveSafe' : ∀ n occ, T.B.resolve n = some occ →
            ∃ d', (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d' ∧ d'.Safe := by
          intro n occ hres
          obtain ⟨dOld, hdOld, hsafeOld⟩ := hWA₀.resolveSafe n occ hres
          rw [staticWorld_decl_eq_rows hE] at hdOld
          cases hr : rows n with
          | none => simp [hr] at hdOld
          | some dr =>
            simp only [hr, Option.map_some, Option.some.injEq] at hdOld
            subst hdOld
            refine ⟨declInfo dr, ?_, hsafeOld⟩
            rw [staticWorld_decl_eq_rows hE', hSubRows n dr hr]; rfl
        have hWA1 : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
            g₁ T.K (M1Target.toLogicalWorld { T with g := g₁ } inp' hE₀) :=
          worldAgreesC_retarget hWA₀ (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
            T.ps T.hnodup T.unsafe_ T.partial_
            (fun _ _ h => by rw [ht']; exact h) (fun _ _ h => by rw [ht']; exact h)
            hDeclOld hResolveSafe' hResolvesFoot hSpellings hKnown
            (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
            hReservedStep hNatStep
        have hGenLe' : inp.generations.val ≤ inp'.generations.val ∧
            inp'.context.generation.val ≤ inp'.generations.val ∧
            (inp'.context = inp.context ∨ inp.generations.val < inp'.context.generation.val) := by
          rw [hctx', hgen']
          rcases hgenStepM with ⟨hce, hge⟩ | ⟨hlt, hcg, _, _, _⟩
          · exact ⟨by rw [hge], by rw [hce, hge]; exact hgenLe, Or.inl hce⟩
          · exact ⟨Nat.le_of_lt hlt, by rw [hcg], Or.inr (by rw [hcg]; exact hlt)⟩
        have hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [ht']; exact ArenaExtends.refl _
        have hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [ht']; exact ArenaExtends.refl _
        have hxNm : ArenaExtends inp.env.names inp'.env.names := by
          rw [henv', henN]; exact ArenaExtends.refl _
        have hResetOld : inp'.context = inp.context → inp.context_reset = false := fun hce => by
          cases hr : inp.context_reset with
          | false => rfl
          | true =>
            exfalso
            have hlt := hResetM hr
            rw [← hctx', hce] at hlt
            omega
        have hStores' := storePool_extend_rows hE hE' hxN hxL hxNm
          (by rw [henv', henNK]; exact ArenaExtends.refl _) hSubRows
          (by rw [hinp'Eq]; exact hstM) hGenLe'.1
          (hGenLe'.2.2.imp (fun hce => ⟨hce, fun _ => hResetOld hce⟩) id)
          (fun j hj => by
            rw [hjb'] at hj
            rcases List.mem_append.mp hj with h0 | h1
            · exact Or.inl h0
            · simp only [List.mem_singleton] at h1; exact Or.inr ⟨by rw [h1], hResetOld⟩)
          (by rw [hinp'Eq, hpbM]; exact hNoPb)
          (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
        have hHold' : HolderOK inpMid.t inpMid.env inp.checks.verdict_known inp.checks.native :=
          HolderOK.grow hChkInv.2 (by rw [htM]; exact ArenaExtends.refl _) (by rw [htM]; exact ArenaExtends.refl _)
            (by rw [henNK]; exact IndexExtends.refl _) (by rw [henN]; exact IndexExtends.refl _)
            (rowsKept_of_rows hE.table hEM.table hSubRows)
        have hC₁ : M1InputCoupled inp' { T with g := g₁ } := by
          refine ⟨Function.update rows d0.name (some d1),
            by rw [ht']; exact hok, by rw [ht']; exact hlw, by rw [ht']; exact hinst,
            by rw [henv']; exact hntM, hE',
            by rw [hctx']; exact hliveM, hGenLe'.2.1, by rw [henv', hctx']; exact hknOKM,
            by rw [hinp'Eq, hvwM]; exact hvwCur, by rw [hinp'Eq, hvwM]; exact hvwLoc,
            htfOut, by rw [hinp'Eq, hpbM]; exact hNoPb, hStores',
            ⟨by rw [hinp'Eq, hchkM]; exact hChkInv.1, by rw [hinp'Eq, hchkM]; exact hHold'⟩, ?_, ?_, ?_⟩
          · intro job hj
            rw [hjb'] at hj
            rcases List.mem_append.mp hj with hj0 | hj1
            · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj0
              have hknJ' : KnownOK inp'.env job.context job.context.known := by
                intro slot text hsm
                have h0 := h7 slot text hsm
                unfold synthetic.resolve at h0 ⊢
                simp only [h4, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
              have hEJ' : EnvOK inp'.t inp'.env job.context (Function.update rows d0.name (some d1)) :=
                envOK_change_ctx hE' (fun text n hrt hres => by
                  have hres0 : synthetic.resolve inp.env job.context text = Result.ok (some n) := by
                    unfold synthetic.resolve at hres ⊢
                    simp only [h4, Bool.false_eq_true, ↓reduceIte] at hres ⊢; exact hres
                  exact hxNm n.val text (h8.reservedNamed text n hrt hres0))
              have hCtxJ' : job.context.generation = inp'.context.generation → job.context = inp'.context := by
                intro heq
                rcases hGenLe'.2.2 with hce | hlt
                · rw [hce] at heq ⊢; exact h6 heq
                · have hval : job.context.generation.val = inp'.context.generation.val := congrArg UScalar.val heq
                  omega
              exact ⟨h1, h2, hSubRows _ _ h3, h4, Nat.le_trans h5 hGenLe'.1, hCtxJ', hknJ', hEJ'⟩
            · simp only [List.mem_singleton] at hj1
              subst hj1
              exact ⟨hd1Uns, hd1Part, by simp [Function.update, hd1Name],
                by rw [hctx']; exact hliveM, hGenLe'.2.1, fun _ => rfl,
                by rw [henv', hctx']; exact hknOKM, hE'⟩
          · intro j1 hj1 j2 hj2 hgenEq
            rw [hjb'] at hj1 hj2
            rcases List.mem_append.mp hj1 with h1a | h1b <;> rcases List.mem_append.mp hj2 with h2a | h2b
            · exact hJobsGenUniq j1 h1a j2 h2a hgenEq
            · simp only [List.mem_singleton] at h2b; subst h2b
              obtain ⟨_, _, _, _, h5, h6, _, _⟩ := hJobsInv j1 h1a
              rcases hGenLe'.2.2 with hce | hlt
              · rw [hce] at hgenEq ⊢; exact h6 hgenEq
              · dsimp only at hgenEq
                have hval : j1.context.generation.val = inp'.context.generation.val := congrArg UScalar.val hgenEq
                omega
            · simp only [List.mem_singleton] at h1b; subst h1b
              obtain ⟨_, _, _, _, h5, h6, _, _⟩ := hJobsInv j2 h2a
              rcases hGenLe'.2.2 with hce | hlt
              · rw [hce] at hgenEq ⊢; exact (h6 hgenEq.symm).symm
              · dsimp only at hgenEq
                have hval : inp'.context.generation.val = j2.context.generation.val := congrArg UScalar.val hgenEq
                omega
            · simp only [List.mem_singleton] at h1b h2b; rw [h1b, h2b]
          · intro n d' hr hu hp
            by_cases hne : n = d0.name
            · subst hne
              exact Or.inr ⟨{ decl := d1, value := valOpt, «theorem» := thm, limits := lim, context := inp'.context },
                by rw [hjb']; simp, hd1Name⟩
            · simp only [Function.update, hne] at hr
              rcases hCov n d' hr hu hp with hRes | ⟨j, hj, hjn⟩
              · exact Or.inl hRes
              · exact Or.inr ⟨j, by rw [hjb']; exact List.mem_append_left _ hj, hjn⟩
        exact ⟨hWA1, hC₁⟩
    exact ⟨hE₀, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2, .refl⟩⟩⟩
  | @flushEmpty inp inp' T hPool hCatch hArcGetMut hMapErrOk hEmpty hRust =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hnt : NameTablesOK inp.env := by obtain ⟨_, _, _, _, h, _⟩ := hC₀; exact h
    obtain ⟨⟨hi, hk⟩, ⟨⟨st, hCF, hst⟩⟩⟩ :=
      flush_empty_stepF hMapErrOk hEmpty hRust hE₀ hC₀.toF hWA₀
    exact ⟨hE₀, ⟨⟨st, hCF.toFull hnt hi hk, hst⟩⟩⟩
  | @flushBatch inp inp' T₀ T₁ hPool hCatch hArcGetMut hMapErrOk gOf hJobsWorld hRust admit =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hnt : NameTablesOK inp.env := by obtain ⟨_, _, _, _, h, _⟩ := hC₀; exact h
    obtain ⟨⟨hi, hk⟩, hE₁, ⟨⟨st, hCF, hst⟩⟩⟩ :=
      flush_batch_stepF hPool hCatch hArcGetMut hMapErrOk gOf hJobsWorld hF₀.baseHolder hF₀.declsClosed hF₀.jobs
        hRust admit hE₀ hC₀.toF hWA₀
    exact ⟨hE₁, ⟨⟨st, hCF.toFull hnt hi hk, hst⟩⟩⟩
  | @declareQuotType inp inp' sig T₀ hroot hFresh hRust hStoreAuth ηeq hEqBlock
      hndNew occNew ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj
      hcoNew hBResNew hDeclNew hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep
      hNatStep hHeadTy hPropProj =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hC₀' := hC₀
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, -, -, hvwCur, -⟩ := hC₀'
    obtain ⟨kindStr, s, decl, inp1, -, -, -, -, -, -, -, -, -, hks, hStrEq, hsig, hdk, -, hqd, hfp, -⟩ :=
      quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
    obtain ⟨hdName, hdParams, hdTy, _, _, _, _, _, _, _⟩ := signature_into_decl_ok hsig
    rcases decl with ⟨dName, dParams, dTy, dKind, dUns, dPart, dId⟩
    dsimp only at hdName hdParams hdTy hdk
    subst hdName hdParams hdTy
    have hksEq : kindStr = toStr "type" := by
      unfold declaration.QuotientKind.as_str at hks; exact (Result.ok_injective hks).symm
    have hsEq : s = "type" :=
      (strOfString_eq_toStr hStrEq (b := "type") (by
        have : ("type").toByteArray.size = 4 := by decide
        rw [this]; scalar_tac)).mp hksEq
    obtain ⟨hE₁, -, hst⟩ := quot_type_step hE₀ hC₀ hWA₀ hroot hdk hsEq hStrEq hqd hfp hStoreAuth ηeq hEqBlock
      hndNew occNew ty₀ htyD htyP gCk
      (fun ck6 e3 a1 a2 a3 a4 a5 a6 a7 a8 a9 hx => hCkBridge ck6 e3 a1 a2 a3 a4 a5 a6 a7 a8 a9 (by
        obtain ⟨quot, mk, eq, eA, eB, hQ, hMk, hEq⟩ := hx
        refine ⟨quot, mk, eq, eA, eB, ?_, hMk, hEq⟩
        rcases hQ with ⟨_, hq, he⟩ | ⟨hne, _⟩
        · exact ⟨hq, he⟩
        · exact absurd hksEq hne))
      g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew
      hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep hNatStep hHeadTy hPropProj
    exact ⟨hE₁, hst⟩
  | @declareQuotMember inp inp' sig kind T₀ hroot hFresh hRust hStoreAuth η rcNew hqRole hrcKind
      hndNew occNew ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj
      hcoNew hBResNew hDeclNew hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep
      hNatStep hHeadTy =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hC₀' := hC₀
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, -, -, hvwCur, -⟩ := hC₀'
    obtain ⟨kindStr, s, decl, inp1, -, -, -, -, -, -, -, -, -, hks, hStrEq, hsig, hdk, -, hqd, hfp, -⟩ :=
      quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
    obtain ⟨hdName, hdParams, hdTy, _, _, _, _, _, _, _⟩ := signature_into_decl_ok hsig
    rcases decl with ⟨dName, dParams, dTy, dKind, dUns, dPart, dId⟩
    dsimp only at hdName hdParams hdTy hdk
    subst hdName hdParams hdTy
    have hksToS : kindStr = toStr s := by
      cases kind with
      | «Type» =>
        unfold declaration.QuotientKind.as_str at hks
        have hk : kindStr = toStr "type" := (Result.ok_injective hks).symm
        have hs : s = "type" := (strOfString_eq_toStr hStrEq (b := "type") (by
          have : ("type").toByteArray.size = 4 := by decide
          rw [this]; scalar_tac)).mp hk
        rw [hs, hk]
      | Constructor =>
        unfold declaration.QuotientKind.as_str at hks
        have hk : kindStr = toStr "ctor" := (Result.ok_injective hks).symm
        have hs : s = "ctor" := (strOfString_eq_toStr hStrEq (b := "ctor") (by
          have : ("ctor").toByteArray.size = 4 := by decide
          rw [this]; scalar_tac)).mp hk
        rw [hs, hk]
      | Lift =>
        unfold declaration.QuotientKind.as_str at hks
        have hk : kindStr = toStr "lift" := (Result.ok_injective hks).symm
        have hs : s = "lift" := (strOfString_eq_toStr hStrEq (b := "lift") (by
          have : ("lift").toByteArray.size = 4 := by decide
          rw [this]; scalar_tac)).mp hk
        rw [hs, hk]
      | Induction =>
        unfold declaration.QuotientKind.as_str at hks
        have hk : kindStr = toStr "ind" := (Result.ok_injective hks).symm
        have hs : s = "ind" := (strOfString_eq_toStr hStrEq (b := "ind") (by
          have : ("ind").toByteArray.size = 3 := by decide
          rw [this]; scalar_tac)).mp hk
        rw [hs, hk]
    have hstr : ∀ b : String, b.toByteArray.size ≤ 4 → (kindStr = toStr b ↔ s = b) := fun b hb =>
      strOfString_eq_toStr hStrEq (by scalar_tac)
    have hstrOf : kind = .«Type» → kindStr = toStr "type" := by
      intro h; subst h
      unfold declaration.QuotientKind.as_str at hks; exact (Result.ok_injective hks).symm
    have hkindOf : kindStr = toStr "type" → kind = .«Type» := by
      intro hk
      have hsT := (hstr "type" (by decide)).mp hk
      cases kind with
      | «Type» => rfl
      | Constructor =>
        unfold declaration.QuotientKind.as_str at hks
        exact absurd (hsT.symm.trans ((hstr "ctor" (by decide)).mp (Result.ok_injective hks).symm)) (by decide)
      | Lift =>
        unfold declaration.QuotientKind.as_str at hks
        exact absurd (hsT.symm.trans ((hstr "lift" (by decide)).mp (Result.ok_injective hks).symm)) (by decide)
      | Induction =>
        unfold declaration.QuotientKind.as_str at hks
        exact absurd (hsT.symm.trans ((hstr "ind" (by decide)).mp (Result.ok_injective hks).symm)) (by decide)
    exact ⟨hE₀, (quot_member_step hE₀ hC₀ hWA₀ hroot hdk hksToS hStrEq hqd hfp hStoreAuth η rcNew
      (fun s' h => hqRole s' (h ▸ hks)) hrcKind hndNew occNew ty₀ htyD htyP gCk
      (fun ck6 e3 a1 a2 a3 a4 a5 a6 a7 a8 a9 hx => hCkBridge ck6 e3 a1 a2 a3 a4 a5 a6 a7 a8 a9 (by
        obtain ⟨quot, mk, eq, eA, eB, hQ, hMk, hEq⟩ := hx
        refine ⟨quot, mk, eq, eA, eB, ?_, hMk, hEq⟩
        rcases hQ with ⟨hk, hq, he⟩ | ⟨hk, hq⟩
        · exact .inl ⟨hkindOf hk, hq, he⟩
        · exact .inr ⟨fun h => hk (hstrOf h), hq⟩))
      g₁ K₁ ps₁ hnodup₁ u₁ p₁
      B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep
      hNatStep hHeadTy).2⟩
  | @declareInductive inp inp' block T₀ knLive0 knLive1
      hNP hRA hbv hccr hNR hKI hKOut hSafeBlock hFresh hRust
      hStoreAuth gLive0 gLive1 g₁ KLive0 KLive1 K₁ ι I ps₁ hnodup₁ u₁ p₁ B₁ hext
      hLiveBridge0 hLiveBridge1 hIndAdmit =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    let T₁ : M1Target := ⟨g₁, K₁, _, T₀.E.snoc (.inductive I), T₀.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩
    have hAll :
        EnvWF T₁.E ∧
        (∀ hE₁ : EnvWF T₁.E,
          WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
            g₁ K₁ (T₁.toLogicalWorld inp' hE₁)) ∧
        M1InputCoupled inp' T₁ ∧
        Metalean.StepOK Entry.SetSupported T₀.E (.inductive I) := by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
        htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
      have hWALive0 : WorldAgreesC (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0)
          gLive0 KLive0 (T₀.toLogicalWorld inp hE₀) :=
        worldAgreesC_retarget hWA₀ (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
          T₀.ps T₀.hnodup T₀.unsafe_ T₀.partial_ (fun _ _ h => h) (fun _ _ h => h)
          (fun n _ _ hd _ => hd) (fun n occ hres => hWA₀.resolveSafe n occ hres)
          hLiveBridge0.1 hLiveBridge0.2.1 hLiveBridge0.2.2.1
          (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
          hLiveBridge0.2.2.2.1 hLiveBridge0.2.2.2.2
      obtain ⟨inp1, hadd, hfp, htEq, hevEq, hjb', _, hpb', hst', hvw', _, htf', hctx', hgen',
        hchkInv', hDeadCtx, _, inds, ctors, header, input1, input3, recnames, nst1, i0,
        hcb, hIndsB, hCtorsB, hHdrNames, _, hInp1Eq, hxN01, hxL01, hi0At, _, _, hNodupB, hTakenB, _, _, _, hRecTakenB,
        ht3Eq, hchk3Eq, _, hE3, hK3, hrrn, hNstProv, hGenInner⟩ :=
        inductive_declare_entry_sound hNP hRA hbv hccr hNR
          hok hlw hinst hnt hE hlive hKI
          (fun en _ henv _ _ => ⟨Ghost.init, by rw [← henv]; exact hChkInv _ _⟩)
          hSafeBlock hvwCur hFresh hRust hKOut hWALive0 rfl rfl
      have hAdmit1 := hIndAdmit hE₀ rows hE inp1 inds ctors header input1 input3 recnames nst1 i0
        hadd hcb htEq hevEq hIndsB hCtorsB hHdrNames hInp1Eq hxN01 hxL01
        ⟨hi0At, hNodupB, hTakenB, hRecTakenB, hE3, hK3⟩ ht3Eq hchk3Eq hrrn hNstProv
      obtain ⟨inp2, out4, decls, recursive, reflexive, nested, res, ils, hnest0, hgn, hNstProv2, hgi,
        hEnv2Eq, hxN2, hxL2, _, hok2, hlw2, hinst2, _, _, _, _, _, hMeta2⟩ := hGenInner hAdmit1.1
      have hAdmit2 := hAdmit1.2 inp2 out4 decls recursive reflexive res ils (hnest0 ▸ hgn) hNstProv2 hgi ⟨hEnv2Eq, hxN2, hxL2⟩ hok2 hlw2 hinst2
      obtain ⟨ck1, G1, Δ1, ul, params, pqs, names, levels, ds, ck3, G3, Δ3, shapes, ck5, G5, Δ5, b, t7,
        hInv1, hWExt1, hECk1, hEnvCk1, _, _, _, hLvl1, hLvls1, _, _, _, _, hRun1, hPlen1, _, hDs1, hIlsLen1,
        hInv3, hWExt3, _, _, _, _, _, _, _, hInv5, hWExt5, _, _, _, _, _, _, _, ht7Sc, ht7Ip, ht7Lv,
        hNamesMap, hGenProv, hMeta7⟩ := hMeta2
      have hAdmit3 := hAdmit2 ck1 G1 Δ1 ul params pqs names levels ds ck3 G3 Δ3 shapes ck5 G5 Δ5 b t7
        hInv1 hWExt1 hECk1 hEnvCk1 hLvl1 hLvls1 hRun1 hPlen1 hDs1 hIlsLen1 hInv3 hWExt3 hInv5 hWExt5 ht7Sc ht7Ip ht7Lv
        hNamesMap hGenProv
      obtain ⟨ck7, G7, Δ7, ck8, recps, kLike, elim, selfRec, Pv, Mv, Miv, Rs, Is,
        hInv7, hWExt7, hCk7T, hCk7Prov, hRecDecl, hSrNames, hSrUniv, hSrK, hCerts7, hDeclOut, hkEq, hbt, hbf,
        dsMeta, _, hMetaRow,
        hok1, hlw1, hinst1, hnt1, hxN1, hxL1, hxNm1, _, _, ⟨_, hKnFinal⟩, _, hELive1, _, _, hFinal⟩ :=
        hMeta7
      have hAdmit4 := hAdmit3 ck7 G7 Δ7 ck8 recps kLike elim selfRec Pv Mv Miv Rs Is dsMeta
        hInv7 hWExt7 hCk7T hCk7Prov hRecDecl hSrNames hSrUniv hSrK hCerts7 hDeclOut hkEq hbt hbf ⟨hMetaRow, hELive1, hKnFinal⟩
      obtain ⟨hCovNew, hSubRows, g_ck1, hnd0, h0, hnsorts, hnparams, hnlevels, hnindices, dec,
        hGkmCk1, hFootCk1, hBlockFootCk1, hSpellCk1, hResCk1, hNatCk1,
        hSum, h00, h01, h02, h03, h04, hKnP, h04a, h04b, h04c, h04d, h05, h10, h11, h12, h13, h14, h15,
        h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩ := hAdmit4
      have hWACk1 : WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, T₀.B.resolve c = some occ)
          (LogicalWorld.mk T₀.ζ T₀.E hE₀ T₀.pre T₀.B
            (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false) := by
        have hDeclEqCk1 : ∀ n, (engineWorld ck1.en).decl n =
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n := fun n => by
          have hEW := engineWorld_eq_staticWorld (en := ck1.en) rfl rfl rfl rfl
          rw [hEW, staticWorld_decl_eq_rows hECk1, staticWorld_decl_eq_rows (envOK_live_of_nameTablesOK hE hnt)]
        let nodes₁' : Nat → Option expr_ast.Node := fun k =>
          if k < 2 ^ 32 then arenaCell ck1.en.t.scope.nodes k else arenaCell inp.t.scope.nodes k
        let src₁' : Nat → Option level_ast.Univ := fun k =>
          if k < 2 ^ 32 then arenaCell ck1.en.t.u.levels k else arenaCell inp.t.u.levels k
        have hN' : ∀ e : U32, arenaCell ck1.en.t.scope.nodes e.val = nodes₁' e.val := fun e => by
          have hlt : e.val < 2 ^ 32 := e.hBounds
          simp only [nodes₁', hlt, ↓reduceIte]
        have hS' : ∀ l : U32, arenaCell ck1.en.t.u.levels l.val = src₁' l.val := fun l => by
          have hlt : l.val < 2 ^ 32 := l.hBounds
          simp only [src₁', hlt, ↓reduceIte]
        have hW' := worldAgreesC_retarget hWALive0 nodes₁' src₁' i0.d.params.val hnd0 false false
          (fun k nd hk => by
            dsimp only [nodes₁']
            split
            · rename_i hlt
              have h2 := hWExt1.node ⟨k, hlt⟩ nd (hxN2 k nd hk)
              rw [engineWorld_eq_staticWorld (en := ck1.en) rfl rfl rfl rfl] at h2; exact h2
            · exact hk)
          (fun k v hk => by
            dsimp only [src₁']
            split
            · rename_i hlt
              have h2 := hWExt1.srcLevel ⟨k, hlt⟩ v (hxL2 k v hk)
              rw [engineWorld_eq_staticWorld (en := ck1.en) rfl rfl rfl rfl] at h2; exact h2
            · exact hk)
          (fun n _ _ hd _ => by rw [← hDeclEqCk1 n]; exact hd)
          (fun n occ hres => by rw [hDeclEqCk1 n]; exact hWALive0.resolveSafe n occ hres)
          hFootCk1 hSpellCk1 hGkmCk1
          (fun e nd h => by rw [← hN' e]; rw [engineWorld_eq_staticWorld rfl rfl rfl rfl] at h; exact h)
          (fun e nd h => by rw [← hN' e] at h; rw [engineWorld_eq_staticWorld rfl rfl rfl rfl]; exact h)
          (fun l v h => by rw [← hS' l]; rw [engineWorld_eq_staticWorld rfl rfl rfl rfl] at h; exact h)
          (fun l v h => by
            rw [engineWorld_eq_staticWorld rfl rfl rfl rfl] at h
            exact rawUnivEval_congr_u32 (fun x => (hS' x).symm) (staticWorld_levels_eval l v h))
          hResCk1 hNatCk1
        exact worldAgreesC_congr_u32 hW' hN' hS'
      obtain ⟨_, _, hSetSupp, hE₁, hWALive1⟩ :=
        hFinal (g₁ := gLive1) (g_ck1 := g_ck1) (K₁ := KLive1) hnd0
          hGkmCk1 hWACk1 hBlockFootCk1
          I h0 hnsorts hnparams hnlevels hnindices hSum h00 h01 h02 h03 h04 hKnP h04a h04b h04c h04d h05
          ps₁ hnodup₁ u₁ p₁ B₁ dec h10 h11 hext h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
      have hWALive1' : WorldAgreesC (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1)
          gLive1 KLive1 (T₁.toLogicalWorld inp' hE₁) := by
        dsimp only [T₁, M1Target.toLogicalWorld]
        rw [htEq, hevEq]
        exact hWALive1.1
      have hWA1 : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
          g₁ K₁ (T₁.toLogicalWorld inp' hE₁) :=
        worldAgreesC_retarget hWALive1' (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
          ps₁ hnodup₁ u₁ p₁ (fun _ _ h => h) (fun _ _ h => h)
          (fun _ _ _ hd _ => hd) (fun n occ hres => hWALive1'.resolveSafe n occ hres)
          hLiveBridge1.1 hLiveBridge1.2.1 hLiveBridge1.2.2.1
          (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
          hLiveBridge1.2.2.2.1 hLiveBridge1.2.2.2.2
      have hxN' : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [htEq]; exact hxN1
      have hxL' : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [htEq]; exact hxL1
      have hxNm' : ArenaExtends inp.env.names inp'.env.names := by rw [hevEq]; exact hxNm1
      have hE'ctx := hDeadCtx _ hxNm' (by rw [htEq, hevEq]; exact hELive1)
      have hStores' := storePool_extend_rows hE'ctx hxN' hxL' hxNm' hSubRows
        hst' (by rw [hgen']) (Or.inl hctx') (fun j hj => Or.inl (by rw [hjb'] at hj; exact hj))
        (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
      have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
        intro slot text hsm
        rw [hctx'] at hsm ⊢
        have h0 := hknOK slot text hsm
        unfold synthetic.resolve at h0 ⊢
        simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
      have hC₁ : M1InputCoupled inp' T₁ := by
        refine ⟨_, by rw [htEq]; exact hok1, by rw [htEq]; exact hlw1, by rw [htEq]; exact hinst1,
          by rw [hevEq]; exact hnt1, hE'ctx, by rw [hctx']; exact hlive,
          by rw [hctx', hgen']; exact hgenLe, hknOK', by rw [hvw']; exact hvwCur,
          by rw [hvw']; exact hvwLoc, htf', by rw [hpb']; exact hNoPb,
          hStores', hchkInv', ?_, by rw [hjb']; exact hJobsGenUniq, ?_⟩
        · intro job hj
          rw [hjb'] at hj
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
          have hknJ' : KnownOK inp'.env job.context job.context.known := by
            intro slot text hsm
            have h0 := h7 slot text hsm
            unfold synthetic.resolve at h0 ⊢
            simp only [h4, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
          have hEJ' := envOK_change_ctx (ctx' := job.context) hE'ctx (fun text n hrt hres => by
            have hres0 : synthetic.resolve inp.env job.context text = Result.ok (some n) := by
              unfold synthetic.resolve at hres ⊢
              simp only [h4, Bool.false_eq_true, ↓reduceIte] at hres ⊢; exact hres
            exact hxNm' n.val text (h8.reservedNamed text n hrt hres0))
          exact ⟨h1, h2, hSubRows _ _ h3, h4, by rw [hgen']; exact h5, by rw [hctx']; exact h6, hknJ', hEJ'⟩
        · intro n d' hr hu hp
          cases h0r : rows n with
          | none => exact Or.inl (hCovNew n d' hr h0r hu hp)
          | some dOld =>
            have hdEq : d' = dOld := Option.some.inj (hr.symm.trans (hSubRows n dOld h0r))
            subst hdEq
            rcases hCov n d' h0r hu hp with ⟨occ, hocc⟩ | ⟨j, hj, hjn⟩
            · exact Or.inl ⟨occ, hext.resolve_mono n occ hocc⟩
            · exact Or.inr ⟨j, by rw [hjb']; exact hj, hjn⟩
      exact ⟨hE₁, fun _ => hWA1, hC₁, hSetSupp⟩
    exact ⟨hAll.1, ⟨⟨⟨.step .refl, rfl, fun _ => hAll.2.1 hAll.1⟩, hAll.2.2.1, .step .refl hAll.2.2.2⟩⟩⟩

/-- Multi-step M1 entry-point execution trace starting from `parse.Input.new`. -/
inductive M1EntryTrace : (parse.Input × M1Target) → (parse.Input × M1Target) → Type 1 where
  | nil (p : parse.Input × M1Target) : M1EntryTrace p p
  | snoc {p₀ p₁ p₂ : parse.Input × M1Target} :
      M1EntryTrace p₀ p₁ → M1EntryStep p₁ p₂ → M1EntryTrace p₀ p₂

/-- Genuinely compiles any `M1EntryTrace` from an initial coupled state into a derived `EnvWF`,
a coherent `DeclStream`, final `M1InputCoupled`, and `AllStepOK (StepOK Entry.SetSupported)`. -/
theorem M1EntryTrace.toDeclStream : {p₀ p₁ : parse.Input × M1Target} →
    M1EntryTrace p₀ p₁ → (hE₀ : EnvWF p₀.2.E) →
    M1InputCoupled p₀.1 p₀.2 →
    WorldAgreesC (staticWorld p₀.1.t p₀.1.env p₀.1.context p₀.1.context.known)
      p₀.2.g p₀.2.K (p₀.2.toLogicalWorld p₀.1 hE₀) →
    ∃ (hE₁ : EnvWF p₁.2.E),
      Nonempty (Σ' (tr : DeclStream (p₀.2.toCheckedWorld p₀.1 hE₀) (p₁.2.toCheckedWorld p₁.1 hE₁)),
        M1InputCoupled p₁.1 p₁.2 ∧
        DeclStream.AllStepOK (Metalean.StepOK Entry.SetSupported) tr)
  | _, _, .nil p, hE₀, hC₀, _ => ⟨hE₀, ⟨⟨.nil _, hC₀, .nil _⟩⟩⟩
  | _, _, .snoc tr step, hE₀, hC₀, hWA₀ => by
    obtain ⟨hEm, ⟨⟨tr', hCm, htr⟩⟩⟩ := tr.toDeclStream hE₀ hC₀ hWA₀
    have hWAm := (declStream_worldAgreesC tr' hWA₀).2
    obtain ⟨hE₁, ⟨⟨st, hC₁, hst⟩⟩⟩ := step.toDeclStep hEm hCm hWAm
    exact ⟨hE₁, ⟨⟨.snoc tr' st, hC₁, .snoc htr hst⟩⟩⟩

/-- A new input's check store records no native verdicts. -/
private theorem input_new_native_empty
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} (hnew : parse.Input.new threads = Result.ok inp) :
    inp.checks.native.contents.entries = [] := by
  unfold parse.Input.new at hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨s, hs, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  exact (Layered.Nbe.store_default_spec hs).2.2.1

theorem input_new_coupled_init
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ : parse.Input} {K₀ : U32 → Prop}
    (hnew : parse.Input.new threads = Result.ok inp₀) :
    M1InputCoupled inp₀ (M1Target.init K₀) ∧
    WorldAgreesC (staticWorld inp₀.t inp₀.env inp₀.context inp₀.context.known)
      (M1Target.init K₀).g (M1Target.init K₀).K
      ((M1Target.init K₀).toLogicalWorld inp₀ Metalean.Checker.Value.punitEnv_wf) := by
  have hlive0 : inp₀.context.live = false := by
    have hkn : nbe.Known.new inp₀.env inp₀.context = Result.ok inp₀.context.known := by
      unfold parse.Input.new at hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨ev, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
      simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      cases Result.ok_injective hnew
      have hcl := (knownOK_of_context_new (ev := ev) hc).1
      unfold nbe.Known.new synthetic.known
      simp only [hcl, Bool.false_eq_true, ↓reduceIte]
    exact (input_new_entry_sound (K := K₀) hnew hkn).2.2.2.2.2.2.2.2.1
  have hkn0 : nbe.Known.new inp₀.env inp₀.context = Result.ok inp₀.context.known := by
    unfold nbe.Known.new synthetic.known
    simp only [hlive0, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hjb, _, hpb, hst, htf, _, hvwC, hvwL, hlive, hgen0, hcgen0, hok, hlw, hinst,
    hECtx, _, hknOK, hnt, hchk, hWA, hnd0, hlv0, _⟩ := input_new_entry_sound (K := K₀) hnew hkn0
  have hC₀ : M1InputCoupled inp₀ (M1Target.init K₀) := by
    refine ⟨fun _ => none, hok, hlw, hinst, hnt, hECtx, hlive,
      (by rw [hgen0, hcgen0]), hknOK, hvwC, hvwL, htf, hpb,
      (fun s hs => by rw [hst] at hs; cases hs),
      ⟨fun W' ev' _ => hchk W' ev', fun _ _ m hm => by rw [input_new_native_empty hnew] at hm; cases hm⟩,
      (fun j hj => by rw [hjb] at hj; cases hj),
      (fun j1 hj1 => by rw [hjb] at hj1; cases hj1),
      (fun _ _ hr => by cases hr)⟩
  have hL₀Eq : (M1Target.init K₀).toLogicalWorld inp₀ Metalean.Checker.Value.punitEnv_wf =
      initLogicalWorld inputNewSrcLevels := by
    unfold M1Target.toLogicalWorld M1Target.init initLogicalWorld
    congr 1
    · exact hnd0.symm
    · exact hlv0.symm
  exact ⟨hC₀, by rw [hL₀Eq]; exact hWA⟩

/-- **§5 Headline Theorem 1 (`m1_entry_stream_sound`):**
Every M1 entry-point trace starting from `parse.Input.new threads = Result.ok inp₀` genuinely
derives `EnvWF T₁.E`, `M1InputCoupled inp₁ T₁` (with settled coverage), `WorldAgreesC`, and
`ForallEnv (StepOK Entry.SetSupported) T₁.pre` at the final state. -/
theorem m1_entry_stream_sound
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {K₀ : U32 → Prop} {T₁ : M1Target}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : M1EntryTrace (inp₀, M1Target.init K₀) (inp₁, T₁)) :
    ∃ hE₁ : EnvWF T₁.E,
      M1InputCoupled inp₁ T₁ ∧
      WorldAgreesC (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp₁ hE₁) ∧
      Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) T₁.pre := by
  obtain ⟨hC₀, hWA₀⟩ := input_new_coupled_init (K₀ := K₀) hnew
  obtain ⟨hE₁, ⟨⟨ds, hC₁, hAll⟩⟩⟩ := tr.toDeclStream Metalean.Checker.Value.punitEnv_wf hC₀ hWA₀
  exact ⟨hE₁, hC₁, (declStream_worldAgreesC ds hWA₀).2, ds.forallEnv_of_allStepOK .refl hAll⟩

/-- **§5 Headline Theorem 2 (`m1_entry_stream_classical_model_exists`):**
Every M1 entry-point trace starting from `parse.Input.new` derives `EnvWF T₁.E`, couples `inp₁`
to `T₁`, and constructs a ZFC `Env.Model.{0}` of the final Metalean environment `T₁.E` extending
`punitModel`. -/
theorem m1_entry_stream_classical_model_exists
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {K₀ : U32 → Prop} {T₁ : M1Target}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : M1EntryTrace (inp₀, M1Target.init K₀) (inp₁, T₁)) :
    ∃ hE₁ : EnvWF T₁.E,
      M1InputCoupled inp₁ T₁ ∧
      WorldAgreesC (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp₁ hE₁) ∧
      Nonempty (Σ m : Env.Model.{0} T₁.E,
        Metalean.ModeledPrefix (@Entry.SetSupported) (@Extend.setSupported) punitModel T₁.pre m) := by
  obtain ⟨hC₀, hWA₀⟩ := input_new_coupled_init (K₀ := K₀) hnew
  obtain ⟨hE₁, ⟨⟨ds, hC₁, hAll⟩⟩⟩ := tr.toDeclStream Metalean.Checker.Value.punitEnv_wf hC₀ hWA₀
  obtain ⟨hW₁, hMod⟩ := declStream_classical_model_exists ds hWA₀ .refl hAll
  exact ⟨hE₁, hC₁, hW₁, hMod⟩

/-- **§5 Headline Theorem 3 (`m1_entry_stream_consistent`):**
Every M1 entry-point trace starting from `parse.Input.new` derives `EnvWF T₁.E`, couples `inp₁`
to `T₁`, and proves logical consistency of the final environment
(`T₁.E.Con ∧ ¬ ∃ e, T₁.E[.nil] ⊢ e : Expr.falseTy`). -/
theorem m1_entry_stream_consistent
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {K₀ : U32 → Prop} {T₁ : M1Target}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : M1EntryTrace (inp₀, M1Target.init K₀) (inp₁, T₁)) :
    ∃ hE₁ : EnvWF T₁.E,
      M1InputCoupled inp₁ T₁ ∧
      WorldAgreesC (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp₁ hE₁) ∧
      T₁.E.Con ∧ ¬ ∃ e : Expr T₁.ζ 0 0, T₁.E[.nil] ⊢ e : Expr.falseTy := by
  obtain ⟨hC₀, hWA₀⟩ := input_new_coupled_init (K₀ := K₀) hnew
  obtain ⟨hE₁, ⟨⟨ds, hC₁, hAll⟩⟩⟩ := tr.toDeclStream Metalean.Checker.Value.punitEnv_wf hC₀ hWA₀
  obtain ⟨hW₁, hCon, hNoFalse⟩ := declStream_consistent ds hWA₀ .refl hAll
  exact ⟨hE₁, hC₁, hW₁, hCon, hNoFalse⟩

/-! ### 6. Concrete Compile-Time End-to-End Chaining Test (`new → str_name → level → node → declare → flush`) -/

private theorem input_new_nameGet_empty
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input}
    (hnew : parse.Input.new threads = Result.ok inp) :
    ∀ q n, nameGet inp.env q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32 := by
  unfold parse.Input.new at hnew
  obtain ⟨t, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨ev, hev, hnew⟩ := bind_eq_ok hnew
  iterate 16 obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  exact (env_new_invariants (t := t) hev).2.2

private theorem myDef_knownTexts_safe :
    ∀ K ∈ knownTexts, K.length ≤ 1000 ∧ K ≠ "" ∧ K ≠ "myDef" ∧ K ≠ "«myDef»" ∧
      ¬ ('.' :: "myDef".toList) <:+ K.toList ∧ ¬ ('.' :: "«myDef»".toList) <:+ K.toList := by
  decide

private theorem myDefDisplay_ne {ev : env.Environment} {pre : U32} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str pre (toStr "myDef")) = Result.ok (some d)) {K : String} (hK : K ∈ knownTexts) :
    d ≠ toStr K := by
  obtain ⟨hKl, _, h1, h2, h3, h4⟩ := myDef_knownTexts_safe K hK
  intro hdK
  have hKf := lit_fits K hKl
  obtain ⟨S, hS, hd⟩ := keyDisplay_lit (p := "myDef") (by
    have := lit_size "myDef"
    have : ("myDef" : String).length = 5 := by decide
    rw [u32_max_val]; omega) h
  have hS' : S = "myDef" ∨ S = "«myDef»" := by
    rcases hS with rfl | rfl
    · exact .inl rfl
    · exact .inr (by decide)
  rcases hd with hd | ⟨P, hd⟩
  · have := (strOfString_eq_toStr hd hKf).mp hdK
    rcases hS' with rfl | rfl
    · exact h1 this.symm
    · exact h2 this.symm
  · have hP := (strOfString_eq_toStr hd hKf).mp hdK
    have hsuf : ('.' :: S.toList) <:+ K.toList :=
      ⟨P.toList, by rw [← hP]; simp [String.toList_append, String.toList_push]⟩
    rcases hS' with rfl | rfl
    · exact h3 hsuf
    · exact h4 hsuf

private theorem genKnownMatch_empty_of_resolve_none
    {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    (hknOK : KnownOK ev ctx ctx.known)
    (hEag : synthetic.resolve ev ctx nbe.EAGER_REDUCE_NAME = Result.ok ctx.known.eager_reduce)
    (hAnd : synthetic.resolve ev ctx (toStr "And") = Result.ok ctx.known.and)
    (hNone : ∀ K ∈ knownTexts, ∀ n, synthetic.resolve ev ctx (toStr K) ≠ Result.ok (some n)) :
    GenKnownMatch (staticWorld t ev ctx ctx.known) emptyGen := by
  have hSlot : ∀ (o : Option U32) (K : String), K ∈ knownTexts →
      synthetic.resolve ev ctx (toStr K) = Result.ok o → o = none := by
    intro o K hK hr
    cases o with
    | none => rfl
    | some n => exact (hNone K hK n hr).elim
  have hSlotMem : ∀ (o : Option U32) (K : String), (o, toStr K) ∈ knownSlots ctx.known → K ∈ knownTexts → o = none :=
    fun o K hm hK => hSlot o K hK (hknOK o (toStr K) hm)
  exact
    { nat := hSlotMem ctx.known.nat "Nat" (by simp [knownSlots]) (by simp [knownTexts])
      nat_zero := hSlotMem ctx.known.nat_zero "Nat.zero" (by simp [knownSlots]) (by simp [knownTexts])
      nat_succ := hSlotMem ctx.known.nat_succ "Nat.succ" (by simp [knownSlots]) (by simp [knownTexts])
      string := hSlotMem ctx.known.string "String" (by simp [knownSlots]) (by simp [knownTexts])
      string_of_list := hSlotMem ctx.known.string_of_list "String.ofList" (by simp [knownSlots]) (by simp [knownTexts])
      char_ := hSlotMem ctx.known.char_ "Char" (by simp [knownSlots]) (by simp [knownTexts])
      char_of_nat := hSlotMem ctx.known.char_of_nat "Char.ofNat" (by simp [knownSlots]) (by simp [knownTexts])
      list := hSlotMem ctx.known.list "List" (by simp [knownSlots]) (by simp [knownTexts])
      list_nil := hSlotMem ctx.known.list_nil "List.nil" (by simp [knownSlots]) (by simp [knownTexts])
      list_cons := hSlotMem ctx.known.list_cons "List.cons" (by simp [knownSlots]) (by simp [knownTexts])
      bool_true := hSlotMem ctx.known.bool_true "Bool.true" (by simp [knownSlots]) (by simp [knownTexts])
      bool_false := hSlotMem ctx.known.bool_false "Bool.false" (by simp [knownSlots]) (by simp [knownTexts])
      eager_reduce := hSlot ctx.known.eager_reduce "eagerReduce" (by simp [knownTexts])
        (by simpa [nbe.EAGER_REDUCE_NAME] using hEag)
      and_ := hSlot ctx.known.and "And" (by simp [knownTexts]) hAnd }

/-- **Concrete compile-time end-to-end chaining theorem (`B2` witness, H1 + H4 fixed):**
chains `parse.Input.new → parse.Input.str_name → parse.Input.level .Zero → parse.Input.level (.Succ u0)
→ parse.Input.node (.Sort u0) → parse.Input.node (.Sort u1) → declaration.Input.declare (def myDef : Sort 1 := Sort 0)
→ parse.Input.flush` through `M1EntryTrace` and `m1_entry_stream_consistent`, deriving `EnvWF`,
`M1InputCoupled`, `WorldAgreesC`, logical consistency (`E.Con ∧ ¬ ∃ e, E[.nil] ⊢ e : Expr.falseTy`),
AND settled coverage (`∃ occ, T₇.B.resolve nm = some occ`) of the declared definition.
Derives `hKnown6` directly from the actual `Input.new` + `str_name` + `declare` execution
(including the `context_reset` generation bump `0 → 1`) with no `hCtxKeep` premise. -/
theorem m1_chain_new_level_node_declare_flush
    (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
      (f : F) (h : parse.checkers.Handle T0) (res : T0),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ inp₂ inp₃ inp₄ inp₅ inp₆ inp₇ : parse.Input}
    {nm u0 u1 valIdx tyIdx : U32} {hints : env.Hints}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (hname : parse.Input.str_name inp₀ 0#u32 (toStr "myDef") = Result.ok (nm, inp₁))
    (hlev0 : parse.Input.level inp₁ .Zero = Result.ok (u0, inp₂))
    (hlev1 : parse.Input.level inp₂ (.Succ u0) = Result.ok (u1, inp₃))
    (hndVal : parse.Input.node inp₃ (.«Sort» u0) = Result.ok (valIdx, inp₄))
    (hndTy : parse.Input.node inp₄ (.«Sort» u1) = Result.ok (tyIdx, inp₅))
    (hFresh : declaration.identical.Input.identical_redeclaration inp₅
      (.Definition { «name» := nm, params := alloc.vec.Vec.new U32, ty := tyIdx } valIdx hints .Safe) =
      Result.ok (.Ok false))
    (hdecl : declaration.Input.declare inp₅
      (.Definition { «name» := nm, params := alloc.vec.Vec.new U32, ty := tyIdx } valIdx hints .Safe) =
      Result.ok (.Ok (), inp₆))
    (hflush : parse.Input.flush inp₆ = Result.ok (.Ok (), inp₇))
    (hAuthStr : ∀ m, (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known).authorized m =
      (staticWorld inp₀.t inp₀.env inp₀.context inp₀.context.known).authorized m)
    (hNoAuth6 : ∀ m, ¬ (staticWorld inp₆.t inp₆.env inp₆.context inp₆.context.known).authorized m) :
    ∃ (T₇ : M1Target) (hE₇ : EnvWF T₇.E),
      M1InputCoupled inp₇ T₇ ∧
      WorldAgreesC (staticWorld inp₇.t inp₇.env inp₇.context inp₇.context.known)
        T₇.g T₇.K (T₇.toLogicalWorld inp₇ hE₇) ∧
      T₇.E.Con ∧
      (¬ ∃ e : Expr T₇.ζ 0 0, T₇.E[.nil] ⊢ e : Expr.falseTy) ∧
      (∃ occ, T₇.B.resolve nm = some occ) := by
  have hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () := fun r t t' h0 => (hMapErrOk r t t' h0).1
  obtain ⟨hC₀, hWA₀⟩ := input_new_coupled_init (K₀ := fun _ => False) hnew
  let T₀ := M1Target.init (fun _ => False)
  -- Step 1: `str_name`
  have hStores0Empty : inp₀.stores.val = [] := by
    have hkn : nbe.Known.new inp₀.env inp₀.context = Result.ok inp₀.context.known := by
      obtain ⟨_, _, _, _, _, _, hlive0, _⟩ := hC₀
      unfold nbe.Known.new synthetic.known; simp only [hlive0, Bool.false_eq_true, ↓reduceIte]
    exact (input_new_entry_sound (K := fun _ => False) hnew hkn).2.2.2.1
  let s1 : M1EntryStep (inp₀, T₀) (inp₁, T₀) :=
    .strName hname hAuthStr (fun s hs => by rw [hStores0Empty] at hs; cases hs)
  -- Step 2: `level .Zero`
  let s2 : M1EntryStep (inp₁, T₀) (inp₂, T₀) := .level hlev0
  -- Step 3: `level (.Succ u0)`
  let s3 : M1EntryStep (inp₂, T₀) (inp₃, T₀) := .level hlev1
  -- Step 4: `node (.Sort u0)`
  let s4 : M1EntryStep (inp₃, T₀) (inp₄, T₀) :=
    .node (nd := .«Sort» u0) (raw := .sort u0) rfl hndVal
  -- Step 5: `node (.Sort u1)`
  let s5 : M1EntryStep (inp₄, T₀) (inp₅, T₀) :=
    .node (nd := .«Sort» u1) (raw := .sort u1) rfl hndTy
  -- Track concrete state across Steps 1–5 so Steps 6–7 discharge all obligations without effort:
  have htr5 : M1EntryTrace (inp₀, T₀) (inp₅, T₀) :=
    .snoc (.snoc (.snoc (.snoc (.snoc (.nil _) s1) s2) s3) s4) s5
  obtain ⟨hE₅, hC₅, hWA₅, _⟩ := m1_entry_stream_sound hnew htr5
  -- Track framing across steps 1–5:
  have ⟨rows0, hok0, hlw0, hinst0, hnt0, hE0, hlive0, _⟩ := hC₀
  have hRows0None : ∀ n, rows0 n = none := by
    have hkn : nbe.Known.new inp₀.env inp₀.context = Result.ok inp₀.context.known := by
      unfold nbe.Known.new synthetic.known; simp only [hlive0, Bool.false_eq_true, ↓reduceIte]
    have hE0None := (input_new_entry_sound (K := fun _ => False) hnew hkn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    intro n
    cases hr : rows0 n with
    | none => rfl
    | some d =>
      have h1 := (env_get_rows hE0.table n d).mpr hr
      have h2 := (env_get_rows hE0None.table n d).mp h1
      cases h2
  obtain ⟨hinp1, _, _, _, _, _, hnt1, hE1, _⟩ := input_str_name_sound hnt0 hE0 hname
  obtain ⟨hinp2, ht2, hok2, hlw2, hinst2, hxL2, hu0Cell2, hE2⟩ :=
    input_level_sound (by rw [hinp1]; exact hok0)
      (by rw [hinp1]; exact hlw0) (by rw [hinp1]; exact hinst0) hE1 hlev0
  obtain ⟨hinp3, ht3, hok3, hlw3, hinst3, hxL3, hu1Cell3, hE3⟩ :=
    input_level_sound hok2 hlw2 hinst2 hE2 hlev1
  obtain ⟨hinp4, ht4, hok4, hlw4, hinst4, hxN4, _, hdenVal4, hE4⟩ :=
    input_node_sound hok3 hlw3 hinst3 hE3 (nd := .«Sort» u0) (raw := .sort u0) rfl hndVal
  obtain ⟨hinp5, ht5, hok5, hlw5, hinst5, hxN5, _, hdenTy5, hE5⟩ :=
    input_node_sound hok4 hlw4 hinst4 hE4 (nd := .«Sort» u1) (raw := .sort u1) rfl hndTy
  have hJobs0Empty : inp₀.jobs.val = [] := by
    have hkn : nbe.Known.new inp₀.env inp₀.context = Result.ok inp₀.context.known := by
      unfold nbe.Known.new synthetic.known; simp only [hlive0, Bool.false_eq_true, ↓reduceIte]
    exact (input_new_entry_sound (K := fun _ => False) hnew hkn).1
  have hJobs5Empty : inp₅.jobs.val = [] := by
    rw [hinp5, hinp4, hinp3, hinp2, hinp1]; exact hJobs0Empty
  have hStores5Empty : inp₅.stores.val = [] := by
    rw [hinp5, hinp4, hinp3, hinp2, hinp1]; exact hStores0Empty
  have hCtx5Eq : inp₅.context = inp₀.context := by
    rw [hinp5, hinp4, hinp3, hinp2, hinp1]
  have hNoKnown1 : ∀ K ∈ knownTexts, ∀ n, nameGet inp₁.env (toStr K) ≠ Result.ok (some n) := by
    have hStrEnv : env.Environment.str_name inp₀.env 0#u32 (toStr "myDef") = Result.ok (nm, inp₁.env) := by
      unfold parse.Input.str_name at hname
      obtain ⟨⟨n', e'⟩, hs, hname⟩ := bind_eq_ok hname
      have hinj := Prod.mk.inj (Result.ok_injective hname)
      rw [← hinj.1, ← hinj.2]; exact hs
    have hTabs := (str_name_tables hnt0 hStrEnv).2.1
    have hNg0 := input_new_nameGet_empty hnew
    intro K hK n hng
    rcases hTabs (toStr K) with heq | ⟨d, hd, hKd, _⟩
    · rw [heq] at hng
      obtain ⟨hEqEmpty, _⟩ := hNg0 (toStr K) n hng
      have hKl := (myDef_knownTexts_safe K hK).1
      have hne := (myDef_knownTexts_safe K hK).2.1
      have hEmp : K = "" :=
        (strOfString_eq_toStr (strOfString_toStr (lit_fits K hKl)) (lit_fits "" (by decide))).mp hEqEmpty
      exact hne hEmp
    · exact myDefDisplay_ne hd hK hKd.symm
  -- Step 6: `declare (.Definition { name := nm, params := [], ty := tyIdx } valIdx hints .Safe)`
  have hNoSub5 : inp₅.defer_submit = true ∨ inp₅.jobs.val.length + 1 < parse.BATCH.val := by
    right; rw [hJobs5Empty]; simp only [List.length_nil, Nat.zero_add]; unfold parse.BATCH; decide
  -- Track the single queued job in `inp₆.jobs.val` AND derive `hKnown6` directly from `hdecl`!
  obtain ⟨_, _, _, _, _, _, hlive5C, _, hknOK5C, hvwCur5C, hvwLoc5C, _⟩ := hC₅
  obtain ⟨_, _, _, _, hCases6⟩ := declare_ok_dispatch hMapErr1 hvwCur5C hdecl
  have hJob6 : ∃ (d1 : env.Decl) (lim : limits.Limits),
      d1.name = nm ∧ d1.params.val = [] ∧ d1.ty = tyIdx ∧ d1.kind = .Definition valIdx hints ∧
      d1.unsafe_ = false ∧ d1.«partial» = false ∧
      inp₆.t = inp₅.t ∧
      GenKnownMatch (staticWorld inp₆.t inp₆.env inp₆.context inp₆.context.known) emptyGen ∧
      EnvOK inp₆.t inp₆.env inp₆.context (Function.update rows0 nm (some d1)) ∧
      inp₆.jobs.val = [{ decl := d1, value := some valIdx, «theorem» := false, limits := lim, context := inp₆.context }] := by
    rcases hCases6 with ⟨hid, _⟩ | ⟨_, _, d0, hsig0, hinst0⟩
    · rw [hFresh] at hid; cases Result.ok_injective hid
    · obtain ⟨hd0n, hd0p, hd0ty, hd0k, hd0u, hd0pt, _, ⟨_, hd0nm⟩, _, _⟩ := signature_into_decl_ok hsig0
      have hE5' : EnvOK inp₅.t inp₅.env inp₅.context rows0 := by rw [hCtx5Eq]; exact hE5
      have hnt5 : NameTablesOK inp₅.env := by rw [hinp5, hinp4, hinp3, hinp2]; exact hnt1
      obtain ⟨_, _, _, d1, inpMid, lim, hd1n, hd1p, hd1ty, hd1k, hd1u, hd1pt,
        htM, _, _, _, _, _, _, _, hdefM, _, henNM, _, _, _, _, hgenStepM, hknOKM, _, hEM, hjbM, -, hNoAuto⟩ :=
        input_install_safe_ok hok5 hnt5 hE5' hlive5C hknOK5C hvwLoc5C
          ⟨hd0u, hd0pt⟩ (.inr (.inl ⟨valIdx, hints, hd0k, rfl⟩))
          (arenaCell_some_lt hE5'.namesWF hd0nm) hinst0
      have hinp6Eq : inp₆ = { inpMid with count := inp₆.count } := by
        rcases hNoAuto with heq | ⟨hdefF, hge, _⟩
        · exact heq
        · exfalso
          rcases hNoSub5 with hdefT | hlt
          · rw [hdefM] at hdefF; rw [hdefT] at hdefF; cases hdefF
          · rw [hjbM] at hge; simp at hge; omega
      have hKnown6' : GenKnownMatch (staticWorld inp₆.t inp₆.env inp₆.context inp₆.context.known) emptyGen := by
        rcases hgenStepM with ⟨hce, _⟩ | ⟨_, _, hResGet, hEag, hAnd⟩
        · have hkm5 := hWA₅.knownMatch
          cases hkm5
          constructor <;> (dsimp only [staticWorld]; rw [hinp6Eq]; dsimp only; rw [hce]; assumption)
        · have hNoKnown6 : ∀ K ∈ knownTexts, ∀ n,
              synthetic.resolve inpMid.env inpMid.context (toStr K) ≠ Result.ok (some n) := by
            intro K hK n hres
            have hng := hResGet (toStr K) n hres
            have hnmEq : inpMid.env.name_map = inp₁.env.name_map := by
              rw [henNM, hinp5, hinp4, hinp3, hinp2]
            unfold nameGet at hng
            rw [hnmEq] at hng
            exact hNoKnown1 K hK n hng
          have hkmM := genKnownMatch_empty_of_resolve_none (t := inpMid.t) hknOKM hEag hAnd hNoKnown6
          rw [hinp6Eq]; exact hkmM
      have hjb6 : inp₆.jobs.val = [{ decl := d1, value := some valIdx, «theorem» := false, limits := lim, context := inp₆.context }] := by
        rw [hinp6Eq]; dsimp only
        rw [hjbM, hJobs5Empty, List.nil_append]
      refine ⟨d1, lim, hd1n.trans hd0n, by rw [hd1p, hd0p]; rfl, hd1ty.trans hd0ty,
        hd1k.trans hd0k, hd1u, hd1pt, by rw [hinp6Eq]; exact htM, hKnown6', ?_, hjb6⟩
      rw [hinp6Eq]; rw [hd0n] at hEM; exact hEM
  obtain ⟨d1, lim, hd1n, hd1p, hd1ty, hd1k, hd1u, hd1pt, ht6Eq, hKnown6, hE6, hjb6⟩ := hJob6
  let sigDef : declaration.Signature := { «name» := nm, params := alloc.vec.Vec.new U32, ty := tyIdx }
  let dDef : declaration.Declaration := .Definition sigDef valIdx hints .Safe
  let s6 : M1EntryStep (inp₅, T₀) (inp₆, T₀) :=
    .declareConst hMapErr1 (.inr (.inl ⟨sigDef, valIdx, hints, rfl⟩)) hNoSub5 hFresh hdecl emptyGen
      (fun n d hfoot hd hs => by
        -- `T₀.K = fun _ => False` and `emptyGen.resolve _ = none`, so `CFootprint` is empty!
        exfalso; clear hs hd d
        induction hfoot with
        | ofKey hk => exact hk
        | ofSpelling hs => obtain ⟨_, _, hres⟩ := hs; cases hres
        | step _ _ ih => exact ih)
      (fun _ _ => rfl)
      hKnown6
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
       (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      (fun _ _ _ _ _ _ _ _ _ _ _ hres => by cases hres)
      (fun s hs => by rw [hStores5Empty] at hs; cases hs)
  -- Step 7: `flush` admitting `d1 : Sort 1 := Sort 0` into `T₇`!
  let job0 : parse.Job := { decl := d1, value := some valIdx, «theorem» := false, limits := lim, context := inp₆.context }
  have htr6 : M1EntryTrace (inp₀, T₀) (inp₆, T₀) := .snoc htr5 s6
  obtain ⟨hE₆, hC₆, hWA₆, _⟩ := m1_entry_stream_sound hnew htr6
  -- Build the concrete `BindingTable` `B₇` for `punitEnv.snoc (.def (.sort (.succ .zero)) (.sort .zero))`:
  let tyExpr : Expr Metalean.Checker.Value.punitSigs d1.params.val.length 0 := .sort (.succ .zero)
  let valExpr : Expr Metalean.Checker.Value.punitSigs d1.params.val.length 0 := .sort .zero
  let occ0 : Occurrence := ⟨0, 0, 0⟩
  let E₇ := Metalean.Checker.Value.punitEnv.snoc (.def tyExpr valExpr)
  let pre₇ : Metalean.Checker.Value.punitEnv.as ⟶ E₇.as := Env.Prefix.refl.step
  let B₇ : BindingTable E₇ pre₇ :=
    { resolve := fun n => if n = nm then some occ0 else none
      coord := fun o => if o = occ0 then some (.const .def d1.params.val.length .here) else none
      indDecor := fun _ => none
      coordInj := fun o₁ o₂ rc h1 h2 => by
        split at h1 <;> split at h2
        · subst_vars; rfl
        · cases h2
        · cases h1
        · cases h1
      seedPriv := fun o rc h1 => by
        split at h1
        · cases Option.some.inj h1
          dsimp only [RoleCoord.entryIndex, Head.map, Head.position]
          exact (by decide : Metalean.Checker.Value.punitSigs.length ≠ 0)
        · cases h1
      support := fun _ => none }
  have hExt7 : BindingTableExtends emptyBinding B₇ (.step .refl) :=
    { pre_sigs := rfl
      resolve_mono := fun _ _ h => by cases h
      coord_mono := fun _ _ h => by cases h
      support_mono := fun _ _ h => by cases h
      indDecor_mono := fun _ _ h => by cases h }
  -- Pull cell facts forward to `inp₇`:
  obtain ⟨rows6, hok6, hlw6, hinst6, hnt6, hE6C, hlive6C, _, _, _, _, _, hNoPb6, hStores6, _, hJobsInv6, hJobsGenUniq6, _⟩ := hC₆
  obtain ⟨_, _, hjb7Empty, _, _, hF76⟩ :=
    flush_owner_frame hPool hArcGetMut hMapErrOk hok6 hlw6 hinst6 hnt6.flush hE6C hflush
  have hCtx76 := hF76.context
  have hcn76 := hF76.nodes
  have hcl76 := hF76.levels
  have hcnE76 := hF76.names
  have hckE76 := hF76.keys
  have hE6' := hF76.envOK
  have hE7rows : EnvOK inp₇.t inp₇.env inp₇.context (Function.update rows0 nm (some d1)) := by
    have hEqRows : rows6 = Function.update rows0 nm (some d1) := by
      funext n
      cases hr : Function.update rows0 nm (some d1) n with
      | some d => exact (env_get_rows hE6C.table n d).mp ((env_get_rows hE6.table n d).mpr hr)
      | none =>
        cases hr2 : rows6 n with
        | none => rfl
        | some d =>
          have := (env_get_rows hE6.table n d).mp ((env_get_rows hE6C.table n d).mpr hr2)
          rw [hr] at this; cases this
    rw [← hEqRows, hCtx76]; exact hE6'
  have hu0Cell7 : arenaCell inp₇.t.u.levels u0.val = some .Zero := by
    rw [hcl76, ht6Eq, ht5, ht4]; exact hxL3 u0.val .Zero hu0Cell2
  have hu1Cell7 : arenaCell inp₇.t.u.levels u1.val = some (.Succ u0) := by
    rw [hcl76, ht6Eq, ht5, ht4]; exact hu1Cell3
  have hvalCell7 : arenaCell inp₇.t.scope.nodes valIdx.val = some (.«Sort» u0) := by
    cases hdenVal4 with
    | sort hnd =>
      rw [hcn76, ht6Eq]; exact hxN5 valIdx.val _ hnd
  have htyCell7 : arenaCell inp₇.t.scope.nodes tyIdx.val = some (.«Sort» u1) := by
    cases hdenTy5 with
    | sort hnd =>
      rw [hcn76, ht6Eq]; exact hnd
  have hW76Eq : staticWorld inp₇.t inp₇.env inp₇.context inp₇.context.known =
      staticWorld inp₆.t inp₆.env inp₆.context inp₆.context.known := by
    rw [hCtx76]
    exact staticWorld_congr_env_cells hlive6C
      hE6 (by rw [← hCtx76]; exact hE7rows) hcn76 hcl76 hcnE76 hckE76
  have hnd1 : d1.params.val.Nodup := by rw [hd1p]; exact .nil
  let admit7 : FlushBatchAdmit inp₇ (fun _ => emptyGen) (List.nil ++ [job0]) T₀
      ⟨emptyGen, fun _ => False, _, E₇, pre₇, B₇, List.nil, .nil, false, false⟩ :=
    .snocDef (job := job0) (.nil T₀) hnd1 occ0 valIdx hints rfl tyExpr valExpr hd1k
      (by rw [hd1ty]; exact .sort htyCell7 ⟨.succ .zero, .succ hu1Cell7 (.zero hu0Cell7), rfl⟩)
      (by rw [hd1ty]; exact .sort htyCell7)
      (.sort hvalCell7 ⟨.zero, .zero hu0Cell7, rfl⟩)
      (.sort hvalCell7)
      emptyGen (fun _ => False) List.nil .nil false false B₇ hExt7
      (fun _ _ h => by cases h)
      (by dsimp only [B₇, job0, T₀]; simp only [↓reduceIte]; rfl)
      (by dsimp only [B₇, job0, T₀]; rw [hd1n]; simp only [↓reduceIte])
      (fun n d occ hd hres => by
        dsimp [B₇] at hres
        split at hres
        · rename_i heq; subst heq
          cases Option.some.inj hres
          rw [staticWorld_decl_eq_rows hE7rows] at hd
          simp only [Function.update, _root_.dite_true] at hd
          exact Or.inr ⟨hd1n.symm, (Option.some.inj hd).symm, rfl⟩
        · cases hres)
      (fun n occ hres => by
        dsimp [B₇] at hres
        split at hres
        · rename_i heq; subst heq
          refine ⟨declInfo d1, ?_, ⟨hd1u, hd1pt⟩⟩
          rw [staticWorld_decl_eq_rows hE7rows]; simp [Function.update]
        · cases hres)
      (fun n d hfoot hd hs => by
        exfalso; clear hs hd d
        have hNoConst : ∀ {e u c}, arenaCell inp₇.t.scope.nodes e.val = some (.Sort u) →
            ¬ CTermNames (staticWorld inp₇.t inp₇.env inp₇.context inp₇.context.known).node e c := by
          intro e u c hcell hct
          cases hct with
          | const h | projOwner h | projRecv h _ | appL h _ | appR h _ | lamDom h _ | lamBody h _
          | piDom h _ | piBody h _ | letTy h _ | letVal h _ | letBody h _ =>
            dsimp only [staticWorld] at h; rw [hcell] at h; cases h
        induction hfoot with
        | ofKey hk =>
          rcases hk with ht | ⟨v, hv, hvt⟩
          · rw [hd1ty] at ht; exact hNoConst htyCell7 ht
          · cases Option.some.inj hv; exact hNoConst hvalCell7 hvt
        | ofSpelling hs => obtain ⟨_, _, hres⟩ := hs; cases hres
        | step _ _ ih => exact ih)
      (fun _ _ => rfl)
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
       (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      (fun _ _ _ _ _ _ _ _ _ _ _ hres => by cases hres)
      (fun n d hfoot hd hs => by
        exfalso; clear hs hd d
        induction hfoot with
        | ofKey hk => exact hk
        | ofSpelling hs => obtain ⟨_, _, hres⟩ := hs; cases hres
        | step _ _ ih => exact ih)
      (fun _ _ => rfl)
      (by rw [hW76Eq]; exact hKnown6)
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
       (fun _ _ h => by cases h),
       (fun _ hofL => by dsimp [litC, B₇] at hofL; cases hofL)⟩
      (fun cname _ _ _ _ _ _ _ _ hauth => by rw [hW76Eq] at hauth; exact (hNoAuth6 cname hauth).elim)
      (fun _ => by
        intro ι η _ _ sSort c _ _ _ fieldIdx _ _
        cases η with
        | there η0 =>
          cases η0 with
          | here => exact fieldIdx.elim0
          | there η1 => cases η1)
  have hAdmit7' : FlushBatchAdmit inp₇ (fun _ => emptyGen) inp₆.jobs.val T₀
      ⟨emptyGen, fun _ => False, _, E₇, pre₇, B₇, [], .nil, false, false⟩ := by
    rw [hjb6]; exact admit7
  let T₇ : M1Target := ⟨emptyGen, fun _ => False, _, E₇, pre₇, B₇, [], .nil, false, false⟩
  let s7 : M1EntryStep (inp₆, T₀) (inp₇, T₇) :=
    .flushBatch hPool hCatch hArcGetMut hMapErrOk (fun _ => emptyGen)
      (fun j hj => by
        rw [hjb6, List.mem_singleton] at hj; subst hj
        exact ⟨fun m hm => (hNoAuth6 m hm).elim, hKnown6⟩)
      hflush hAdmit7'
  let tr7 : M1EntryTrace (inp₀, T₀) (inp₇, T₇) := .snoc htr6 s7
  obtain ⟨hE₇, hC₇, hWA₇, hCon₇, hNoFalse₇⟩ := m1_entry_stream_consistent hnew tr7
  have hCovNm : ∃ occ, T₇.B.resolve nm = some occ :=
    hC₇.settled_coverage hjb7Empty
      ((env_get_rows hE7rows.table nm d1).mpr (by simp [Function.update])) hd1u hd1pt
  exact ⟨T₇, hE₇, hC₇, hWA₇, hCon₇, hNoFalse₇, hCovNm⟩

private theorem env_name_of_nameGet_some {ev ev' : env.Environment} {s : Str} {n0 n : U32}
    (hget : nameGet ev s = Result.ok (some n0))
    (h : env.Environment.name ev s = Result.ok (n, ev')) :
    n = n0 ∧ ev' = ev := by
  unfold env.Environment.name at h
  obtain ⟨m0, hm0, h⟩ := bind_eq_ok h
  simp only [lift] at hm0
  cases Result.ok_injective hm0
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hEqO : o = some n0 := Result.ok_injective (ho.symm.trans hget)
  subst hEqO
  exact Prod.mk.inj (Result.ok_injective h).symm

/-- **Concrete quotient chaining theorem (H3 witness):**
instantiates `M1EntryStep.declareQuotType` and compiles it through `M1EntryStep.toDeclStep` on an
environment containing `Eq` (no definitions, no known builtin names), mechanically discharging
`hCkBridge` (using the H3 `nbe.Known.new` + `env.Environment.name` provenance equations), `hHeadTy`
(via `quotHeadSpec_wf`), and `hPropProj` (vacuously on `punitEnv.snoc Eq.block.snoc .quot`), and
deriving `EnvWF`, `M1InputCoupled`, `WorldAgreesC`, and settled coverage of `Quot`. -/
theorem m1_chain_declare_quot_type
    {inp inp' : parse.Input}
    {B₀ : BindingTable (Metalean.Checker.Value.punitEnv.snoc (.inductive Eq.block)) Env.Prefix.refl.step}
    {sig : declaration.Signature}
    {uName uIdx l0Idx b0Idx b1Idx s0Idx suIdx piInnerIdx piRelIdx piOuterIdx : U32}
    {occNew : Occurrence}
    (hE₀ : EnvWF (Metalean.Checker.Value.punitEnv.snoc (.inductive Eq.block)))
    (hC₀ : M1InputCoupled inp ⟨emptyGen, fun _ => False, _,
      Metalean.Checker.Value.punitEnv.snoc (.inductive Eq.block), Env.Prefix.refl.step, B₀, [], .nil, false, false⟩)
    (hWA₀ : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) emptyGen (fun _ => False)
      (M1Target.toLogicalWorld ⟨emptyGen, fun _ => False, _,
        Metalean.Checker.Value.punitEnv.snoc (.inductive Eq.block), Env.Prefix.refl.step, B₀, [], .nil, false, false⟩
        inp hE₀))
    (hNoKnown : ∀ K ∈ knownTexts, nameGet inp.env (toStr K) = Result.ok none)
    (hInterned : (∃ q, nameGet inp.env (toStr "Quot") = Result.ok (some q)) ∧
      (∃ m, nameGet inp.env (toStr "Quot.mk") = Result.ok (some m)) ∧
      (∃ e, nameGet inp.env (toStr "Eq") = Result.ok (some e)))
    (hNoDef : ∀ n, ¬ (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs n .Definition)
    (hB₀Supp : ∀ sp, B₀.support sp = none)
    (hStoresEmpty : inp.stores.val = [])
    (hOccFresh : ∀ o, B₀.coord o ≠ none → o ≠ occNew)
    (hSigParams : sig.params.val = [uName])
    (hU : arenaCell inp.t.u.levels uIdx.val = some (.Param uName))
    (hL0 : arenaCell inp.t.u.levels l0Idx.val = some .Zero)
    (hSu : arenaCell inp.t.scope.nodes suIdx.val = some (.«Sort» uIdx))
    (hS0 : arenaCell inp.t.scope.nodes s0Idx.val = some (.«Sort» l0Idx))
    (hB0 : arenaCell inp.t.scope.nodes b0Idx.val = some (.Bound 0#u32))
    (hB1 : arenaCell inp.t.scope.nodes b1Idx.val = some (.Bound 1#u32))
    (hPiIn : arenaCell inp.t.scope.nodes piInnerIdx.val = some (.Pi b1Idx s0Idx))
    (hPiRel : arenaCell inp.t.scope.nodes piRelIdx.val = some (.Pi b0Idx piInnerIdx))
    (hPiOut : arenaCell inp.t.scope.nodes piOuterIdx.val = some (.Pi piRelIdx suIdx))
    (hSigTy : arenaCell inp.t.scope.nodes sig.ty.val = some (.Pi suIdx piOuterIdx))
    (hroot : inp.root = false)
    (hFresh : declaration.identical.Input.identical_redeclaration inp (.Quotient sig .«Type») = Result.ok (.Ok false))
    (hRust : declaration.Input.declare inp (.Quotient sig .«Type») = Result.ok (.Ok (), inp')) :
    ∃ (T₁ : M1Target) (hE₁ : EnvWF T₁.E),
      M1InputCoupled inp' T₁ ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp' hE₁) ∧
      (∃ occ, T₁.B.resolve sig.name = some occ) ∧
      Nonempty (Σ' st : DeclStreamStep
        (M1Target.toCheckedWorld ⟨emptyGen, fun _ => False, _,
          Metalean.Checker.Value.punitEnv.snoc (.inductive Eq.block), Env.Prefix.refl.step, B₀, [], .nil, false, false⟩ inp hE₀)
        (T₁.toCheckedWorld inp' hE₁),
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  let E₀ := Metalean.Checker.Value.punitEnv.snoc (.inductive Eq.block)
  let T₀ : M1Target := ⟨emptyGen, fun _ => False, _, E₀, Env.Prefix.refl.step, B₀, [], .nil, false, false⟩
  let E₁ := E₀.snoc (.quot (Head.here : Head (Metalean.Checker.Value.punitSigs.snoc (.inductive Eq.sig)) (.inductive Eq.sig)))
  have hndNew : sig.params.val.Nodup := by rw [hSigParams]; exact List.nodup_singleton uName
  have hParamLen : sig.params.val.length = 1 := by rw [hSigParams]; rfl
  let uP : Level sig.params.val.length := .param ⟨0, by omega⟩
  let ty₀ : Expr T₀.ζ sig.params.val.length 0 :=
    .forallE (.sort uP) (.forallE (Quot.relType (.var ⟨0, by omega⟩)) (.sort uP))
  have hU_den : Leap.EndStatement.UnivDenotes (arenaCell inp.t.u.levels) sig.params.val hndNew uIdx uP :=
    ⟨.param ⟨0, by omega⟩, .param hU (by simp [hSigParams]), rfl⟩
  have hL0_den : Leap.EndStatement.UnivDenotes (arenaCell inp.t.u.levels) sig.params.val hndNew l0Idx .zero :=
    ⟨.zero, .zero hL0, rfl⟩
  have htyD : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
      sig.params.val hndNew .nil (fun _ => none) sig.ty ty₀ := by
    have hD_su : ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalTele T₀.ζ sig.params.val.length n m} {φ : U32 → Option (Var n)},
        ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
          sig.params.val hndNew Ξ φ suIdx (.sort uP) :=
      .sort hSu hU_den
    have hD_s0 : ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalTele T₀.ζ sig.params.val.length n m} {φ : U32 → Option (Var n)},
        ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
          sig.params.val hndNew Ξ φ s0Idx (.sort .zero) :=
      .sort hS0 hL0_den
    have hD_b0 : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        sig.params.val hndNew (Leap.EndStatement.LocalTele.nil.snocVar (.sort uP))
        (Leap.EndStatement.liftFree (fun _ => none)) b0Idx (.var ⟨0, by omega⟩) :=
      .bound (by decide) hB0
    have hD_b1 : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        sig.params.val hndNew ((Leap.EndStatement.LocalTele.nil.snocVar (.sort uP)).snocVar (.var ⟨0, by omega⟩))
        (Leap.EndStatement.liftFree (Leap.EndStatement.liftFree (fun _ => none))) b1Idx (.var ⟨0, by omega⟩) :=
      .bound (by decide) hB1
    exact .pi hSigTy hD_su (.pi hPiOut (.pi hPiRel hD_b0 (.pi hPiIn hD_b1 hD_s0)) hD_su)
  have htyP : ExprProjTeleOK T₀.E T₀.B (arenaCell inp.t.scope.nodes) sig.ty ty₀ :=
    .pi hSigTy (.sort hSu) (.pi hPiOut (.pi hPiRel (.bound hB0) (.pi hPiIn (.bound hB1) (.sort hS0))) (.sort hSu))
  -- Build `B₁` extending `B₀` with `sig.name ↦ occNew ↦ .quotTy .here`:
  let B₁ : BindingTable E₁ T₀.pre.step :=
    { resolve := fun n => if n = sig.name then some occNew else B₀.resolve n
      coord := fun o => if o = occNew then some (.quotTy .here)
        else (B₀.coord o).map (RoleCoord.map (.step .refl))
      indDecor := fun {ι} η =>
        match η with
        | .there η₀ => (B₀.indDecor η₀).map (fun d =>
            { ctorPerm := d.ctorPerm
              srcFields := fun s c => (d.srcFields s c).map (.step .refl)
              onlyProp := d.onlyProp })
      coordInj := fun o₁ o₂ rc h1 h2 => by
        by_cases ho1 : o₁ = occNew <;> by_cases ho2 : o₂ = occNew
        · rw [ho1, ho2]
        · simp only [ho1, ho2, ↓reduceIte] at h1 h2
          cases Option.some.inj h1
          cases hc2 : B₀.coord o₂ with
          | none => rw [hc2] at h2; cases h2
          | some rc2 =>
            rw [hc2] at h2; simp only [Option.map_some, Option.some.injEq] at h2
            cases rc2 <;> simp [RoleCoord.map, Head.map] at h2
        · simp only [ho1, ho2, ↓reduceIte] at h1 h2
          cases Option.some.inj h2
          cases hc1 : B₀.coord o₁ with
          | none => rw [hc1] at h1; cases h1
          | some rc1 =>
            rw [hc1] at h1; simp only [Option.map_some, Option.some.injEq] at h1
            cases rc1 <;> simp [RoleCoord.map, Head.map] at h1
        · simp only [ho1, ho2, ↓reduceIte] at h1 h2
          cases hc1 : B₀.coord o₁ with
          | none => rw [hc1] at h1; cases h1
          | some rc1 =>
            cases hc2 : B₀.coord o₂ with
            | none => rw [hc2] at h2; cases h2
            | some rc2 =>
              rw [hc1] at h1; rw [hc2] at h2
              simp only [Option.map_some, Option.some.injEq] at h1 h2
              have hrcEq : rc1 = rc2 := roleCoord_map_step_inj (h1.trans h2.symm)
              subst hrcEq
              exact B₀.coordInj o₁ o₂ rc1 hc1 hc2
      seedPriv := fun o rc h1 => by
        by_cases ho : o = occNew
        · simp only [ho, ↓reduceIte] at h1; cases Option.some.inj h1
          dsimp only [T₀, RoleCoord.entryIndex, Head.map, Head.position]
          decide
        · simp only [ho, ↓reduceIte] at h1
          cases hc : B₀.coord o with
          | none => rw [hc] at h1; cases h1
          | some rc0 =>
            rw [hc] at h1; simp only [Option.map_some, Option.some.injEq] at h1
            subst h1
            have h0 := B₀.seedPriv o rc0 hc
            cases rc0 <;> simp only [RoleCoord.entryIndex, RoleCoord.map, Head.map, Head.position] at h0 ⊢ <;> exact h0
      support := fun _ => none }
  have ⟨rows, hok, hlw, hinst, hnt, hE, hlive, _, _, hvwCur, _, _, _, _, _, _, _, _⟩ := hC₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hQuns, hQpart, hQnone, _, _, hE'ctx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
  have hSigNone : rows sig.name = none := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsig', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnone', _⟩ :=
      quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
    obtain ⟨hdName, _, _, _, _, _, _, _, _, _⟩ := signature_into_decl_ok hsig'
    rw [← hdName]; exact hnone'
  have hB₀SigNone : B₀.resolve sig.name = none := by
    cases hr : B₀.resolve sig.name with
    | none => rfl
    | some occ =>
      obtain ⟨d, hd, _⟩ := hWA₀.resolveSafe sig.name occ hr
      rw [staticWorld_decl_eq_rows hE, hSigNone] at hd; cases hd
  have hExt : BindingTableExtends B₀ B₁ (.step .refl) :=
    { pre_sigs := rfl
      resolve_mono := fun n occ hres => by
        have hne : n ≠ sig.name := fun heq => by rw [heq, hB₀SigNone] at hres; cases hres
        dsimp only [B₁]; simp only [hne, ↓reduceIte]; exact hres
      coord_mono := fun o rc hc => by
        have hne : o ≠ occNew := hOccFresh o (by rw [hc]; simp)
        dsimp only [B₁]; simp only [hne, ↓reduceIte, hc]; rfl
      support_mono := fun sp occ hs => by
        rw [hB₀Supp sp] at hs; cases hs
      indDecor_mono := fun η dec hd => by
        change (B₀.indDecor η).map _ = _
        rw [hd]; rfl }
  -- Helper: `CTermNames` on `sig.ty` is empty under any arena extending `inp.t.scope.nodes`!
  have hTyNoConst : ∀ (nd : Nat → Option expr_ast.Node),
      (∀ k v, arenaCell inp.t.scope.nodes k = some v → nd k = some v) →
      ∀ c, ¬ CTermNames (fun e => nd e.val) sig.ty c := by
    intro nd hExtNd c hct
    have h1 := hExtNd _ _ hSigTy
    have h2 := hExtNd _ _ hSu
    have h3 := hExtNd _ _ hPiOut
    have h4 := hExtNd _ _ hPiRel
    have h5 := hExtNd _ _ hB0
    have h6 := hExtNd _ _ hPiIn
    have h7 := hExtNd _ _ hB1
    have h8 := hExtNd _ _ hS0
    have hNoLeaf : ∀ {e} (hcell : nd e.val = some (.«Sort» uIdx) ∨ nd e.val = some (.«Sort» l0Idx) ∨
        nd e.val = some (.Bound 0#u32) ∨ nd e.val = some (.Bound 1#u32)),
        ¬ CTermNames (fun x => nd x.val) e c := by
      intro e hcell hc
      cases hc with
      | const h | projOwner h | projRecv h _ | appL h _ | appR h _ | lamDom h _ | lamBody h _
      | piDom h _ | piBody h _ | letTy h _ | letVal h _ | letBody h _ =>
        rcases hcell with hc0 | hc0 | hc0 | hc0 <;> (rw [hc0] at h; cases h)
    cases hct with
    | const h | projOwner h | projRecv h _ | appL h _ | appR h _ | lamDom h _ | lamBody h _
    | letTy h _ | letVal h _ | letBody h _ => rw [h1] at h; cases h
    | piDom h hct' => rw [h1] at h; cases h; exact hNoLeaf (.inl h2) hct'
    | piBody h hct' =>
      rw [h1] at h; cases h
      cases hct' with
      | const h | projOwner h | projRecv h _ | appL h _ | appR h _ | lamDom h _ | lamBody h _
      | letTy h _ | letVal h _ | letBody h _ => rw [h3] at h; cases h
      | piBody h hct'' => rw [h3] at h; cases h; exact hNoLeaf (.inl h2) hct''
      | piDom h hct'' =>
        rw [h3] at h; cases h
        cases hct'' with
        | const h | projOwner h | projRecv h _ | appL h _ | appR h _ | lamDom h _ | lamBody h _
        | letTy h _ | letVal h _ | letBody h _ => rw [h4] at h; cases h
        | piDom h hct3 => rw [h4] at h; cases h; exact hNoLeaf (.inr (.inr (.inl h5))) hct3
        | piBody h hct3 =>
          rw [h4] at h; cases h
          cases hct3 with
          | const h | projOwner h | projRecv h _ | appL h _ | appR h _ | lamDom h _ | lamBody h _
          | letTy h _ | letVal h _ | letBody h _ => rw [h6] at h; cases h
          | piDom h hct4 => rw [h6] at h; cases h; exact hNoLeaf (.inr (.inr (.inr h7))) hct4
          | piBody h hct4 => rw [h6] at h; cases h; exact hNoLeaf (.inr (.inl h8)) hct4
  -- Helper: `nbe.Known.new inp.env LIVE = ok kn` with `hNoKnown` forces all 14 fields of `kn` to `none`!
  have hKnownNoneOfEnv : ∀ (kn : nbe.Known),
      nbe.Known.new inp.env synthetic.Context.LIVE = Result.ok kn →
      kn.nat = none ∧ kn.nat_zero = none ∧ kn.nat_succ = none ∧ kn.string = none ∧
      kn.string_of_list = none ∧ kn.char_ = none ∧ kn.char_of_nat = none ∧ kn.list = none ∧
      kn.list_nil = none ∧ kn.list_cons = none ∧ kn.bool_true = none ∧ kn.bool_false = none ∧
      kn.eager_reduce = none ∧ kn.and = none := by
    intro kn hkn
    have hcall : ∀ K ∈ knownTexts,
        synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call inp.env (toStr K) = Result.ok none := by
      intro K hK
      have h0 := hNoKnown K hK
      unfold nameGet at h0
      unfold synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call env.Environment.impl.name_map
      simp only [bind_ok]
      rw [h0]
      simp only [core.option.OptionShared0T.copied, bind_ok]
    unfold nbe.Known.new synthetic.known nbe.Known.resolved at hkn
    simp only [synthetic.Context.LIVE, ↓reduceIte, nbe.EAGER_REDUCE_NAME,
      hcall "Nat" (by simp [knownTexts]), hcall "Nat.zero" (by simp [knownTexts]),
      hcall "Nat.succ" (by simp [knownTexts]), hcall "String" (by simp [knownTexts]),
      hcall "String.ofList" (by simp [knownTexts]), hcall "Char" (by simp [knownTexts]),
      hcall "Char.ofNat" (by simp [knownTexts]), hcall "List" (by simp [knownTexts]),
      hcall "List.nil" (by simp [knownTexts]), hcall "List.cons" (by simp [knownTexts]),
      hcall "Bool.true" (by simp [knownTexts]), hcall "Bool.false" (by simp [knownTexts]),
      hcall "eagerReduce" (by simp [knownTexts]), hcall "And" (by simp [knownTexts]),
      bind_ok] at hkn
    cases Result.ok_injective hkn
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Construct `M1EntryStep.declareQuotType`!
  let stepQ : M1EntryStep (inp, T₀)
      (inp', ⟨emptyGen, fun _ => False, _, E₁, T₀.pre.step, B₁, [], .nil, false, false⟩) :=
    .declareQuotType hroot hFresh hRust
      (fun s hs => by rw [hStoresEmpty] at hs; cases hs)
      Head.here (by simp [T₀, E₀, Env.get, Entry.map, Entry.block]) hndNew occNew ty₀ htyD htyP emptyGen
      (fun ck6 e3 hCkEnv hCkCtx _ hKnNew3 _ _ _ _ _ hNames3 hDeclEqCk _ _ _ hExN _ => by
        obtain ⟨quot, mk, eq, eA, eB, ⟨-, heA⟩, hMk, hEq⟩ := hNames3
        obtain ⟨-, ⟨m0, hm0⟩, ⟨e0, he0⟩⟩ := hInterned
        subst heA
        have heB : eB = inp.env := (env_name_of_nameGet_some hm0 hMk).2
        subst heB
        have he3 : e3 = inp.env := (env_name_of_nameGet_some he0 hEq).2
        subst he3
        obtain ⟨hkn0, hkn1, hkn2, hkn3, hkn4, hkn5, hkn6, hkn7, hkn8, hkn9, hkn10, hkn11, hkn12, hkn13⟩ :=
          hKnownNoneOfEnv ck6.en.known hKnNew3
        have hGkmCk : GenKnownMatch (engineWorld ck6.en) emptyGen :=
          { nat := hkn0, nat_zero := hkn1, nat_succ := hkn2, string := hkn3, string_of_list := hkn4,
            char_ := hkn5, char_of_nat := hkn6, list := hkn7, list_nil := hkn8, list_cons := hkn9,
            bool_true := hkn10, bool_false := hkn11, eager_reduce := hkn12, and_ := hkn13 }
        refine ⟨hGkmCk,
          (fun _ _ =>
            ⟨(fun z hz => by change ck6.en.known.nat_zero = some z at hz; rw [hkn1] at hz; cases hz),
             (fun s hs => by change ck6.en.known.nat_succ = some s at hs; rw [hkn2] at hs; cases hs)⟩),
          (fun n d hfoot hd hs => by
            exfalso; clear hs hd d
            induction hfoot with
            | ofKey hk => exact hTyNoConst (arenaCell ck6.en.t.scope.nodes) hExN _ hk
            | ofSpelling hs => obtain ⟨_, _, hres⟩ := hs; cases hres
            | step _ _ ih => exact ih),
          (fun sp _ => by dsimp only [emptyGen]; exact hB₀Supp sp),
          ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩,
          (fun cname _ _ _ _ _ _ hCls => by
            exfalso
            unfold World.ClassIs World.cls at hCls
            rw [hDeclEqCk] at hCls
            exact hNoDef cname hCls)⟩)
      emptyGen (fun _ => False) (List.nil : List U32) .nil false false B₁ hExt
      (fun η dec₁ hd => by
        change (B₀.indDecor η).map _ = some dec₁ at hd
        cases h0 : B₀.indDecor η with
        | none => rw [h0] at hd; cases hd
        | some dec₀ =>
          rw [h0] at hd
          refine ⟨dec₀, rfl, ?_⟩
          cases Option.some.inj hd
          rfl)
      (by dsimp only [B₁]; simp only [↓reduceIte])
      (by dsimp only [B₁]; simp only [↓reduceIte])
      (fun n d occ hd hres => by
        dsimp only [B₁] at hres
        by_cases hn : n = sig.name
        · subst hn; simp only [↓reduceIte] at hres; exact Or.inr ⟨rfl, (Option.some.inj hres).symm⟩
        · simp only [hn, ↓reduceIte] at hres
          obtain ⟨dOld, hdOld, _⟩ := hWA₀.resolveSafe n occ hres
          obtain ⟨_, _, decl, _, _, _, _, _, _, _, _, _, _, _, _, hsig', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, hE'1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
            quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
          obtain ⟨hdName', _, _, _, _, _, _, _, _, _⟩ := signature_into_decl_ok hsig'
          have hDeclOld : (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n =
              (staticWorld inp.t inp.env inp.context inp.context.known).decl n := by
            change (staticWorld inp.t inp'.env inp'.context inp'.context.known).decl n = _
            rw [staticWorld_decl_eq_rows hE'1, staticWorld_decl_eq_rows hE, hdName', Function.update_of_ne hn]
          rw [hDeclOld] at hd
          exact Or.inl ⟨hd, hres⟩)
      (fun n occ hres => by
        dsimp only [B₁] at hres
        obtain ⟨_, _, decl, _, _, _, _, _, _, _, _, _, _, _, _, hsig', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdu, hdp, _,
          _, _, hE'1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
          quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
        obtain ⟨hdName', _, _, _, _, _, _, _, _, _⟩ := signature_into_decl_ok hsig'
        by_cases hn : n = sig.name
        · subst hn
          refine ⟨declInfo decl, ?_, ⟨hdu, hdp⟩⟩
          change (staticWorld inp.t inp'.env inp'.context inp'.context.known).decl sig.name = _
          rw [staticWorld_decl_eq_rows hE'1, hdName']; simp [Function.update]
        · simp only [hn, ↓reduceIte] at hres
          obtain ⟨dOld, hdOld, hsafeOld⟩ := hWA₀.resolveSafe n occ hres
          refine ⟨dOld, ?_, hsafeOld⟩
          change (staticWorld inp.t inp'.env inp'.context inp'.context.known).decl n = _
          rw [staticWorld_decl_eq_rows hE'1, hdName', Function.update_of_ne hn, ← staticWorld_decl_eq_rows hE]
          exact hdOld)
      (fun n d hfoot hd hs => by
        exfalso; clear hs hd d
        induction hfoot with
        | ofKey hk => exact hk
        | ofSpelling hs => obtain ⟨_, _, hres⟩ := hs; cases hres
        | step _ _ ih => exact ih)
      (fun sp _ => by
        change B₁.support sp = none
        dsimp only [B₁])
      (by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hctx', _, _, _⟩ :=
          quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
        have hkm0 := hWA₀.knownMatch
        cases hkm0
        constructor <;> (dsimp only [staticWorld]; rw [hctx']; assumption))
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
       (fun _ hofL => by dsimp only [litC, B₁] at hofL; cases hofL)⟩
      (fun cname _ _ _ _ _ _ hCls => by
        exfalso
        obtain ⟨_, _, decl, _, _, _, _, _, _, _, _, _, _, _, _, hsig', hdk', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, hE'1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
          quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
        obtain ⟨hdName', _, _, _, _, _, _, _, _, _⟩ := signature_into_decl_ok hsig'
        unfold World.ClassIs World.cls at hCls
        change classOf ((staticWorld inp.t inp'.env inp'.context inp'.context.known).decl cname) =
            nbe.Class.Definition ∧ nbe.Class.Definition ≠ nbe.Class.Opaque at hCls
        rw [staticWorld_decl_eq_rows hE'1, hdName'] at hCls
        by_cases hn : cname = sig.name
        · subst hn
          simp only [Function.update_self, Option.map_some, classOf, declInfo, hdk'] at hCls
          have h1 := hCls.1
          split_ifs at h1
        · rw [Function.update_of_ne hn, ← staticWorld_decl_eq_rows hE] at hCls
          exact hNoDef cname hCls)
      (fun {ℓ} ls hlen => by
        cases ls with
        | nil => simp [hParamLen] at hlen
        | cons l rest =>
          cases rest with
          | cons _ _ => simp [hParamLen] at hlen
          | nil =>
            refine ⟨_, rfl, ?_⟩
            have hEqT : (HeadSpec.type {
                arity := 2,
                tele := #t[.sort l, Quot.relType (.var ⟨0, by omega⟩)],
                body := .quot (Head.here : Head (T₀.ζ.snoc .quot) .quot) l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
                ret := .sort l }) =
                (ty₀.map (.step .refl)){fun i : Param sig.params.val.length =>
                  ([l] : List (Level ℓ))[i.val]'(by have := i.isLt; omega)} := by
              simp [HeadSpec.type, ty₀, uP, Quot.relType, Expr.map, Ctx.pi]
            have hEqL : (HeadSpec.type {
                arity := 2,
                tele := #t[.sort l, Quot.relType (.var ⟨0, by omega⟩)],
                body := .quot (Head.here : Head (T₀.ζ.snoc .quot) .quot) l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
                ret := .sort l }) =
                .forallE (.sort l) (.forallE (Quot.relType (.var ⟨0, by omega⟩)) (.sort l)) := by
              simp [HeadSpec.type, Ctx.pi]
            have h0 : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ ok :=
              (Tele.Forall.nil : E₁[.nil] ⊢ ok).snoc ⟨_, .sortDF⟩
            have hvar0 : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ .var ⟨0, by omega⟩ : .sort l := by
              simpa [Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using h0.var ⟨0, by omega⟩
            have hrel : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢
                Quot.relType (.var ⟨0, by omega⟩) : .sort (.imax l (.imax l .one)) :=
              Quot.relType_congr hvar0
            have hT : E₁[.nil] ⊢
                .forallE (.sort l) (.forallE (Quot.relType (.var ⟨0, by omega⟩)) (.sort l)) :
                .sort (.imax (.succ l) (.imax (.imax l (.imax l .one)) (.succ l))) :=
              .forallEDF .sortDF (.forallEDF hrel .sortDF .sortDF) (.forallEDF hrel .sortDF .sortDF)
            rw [← hEqT, hEqL]
            exact Relation.TransGen.single ⟨_, hT⟩)
      (fun _ => by
        intro ι η _ _ sSort c hi _ _ fieldIdx _ _
        cases η with
        | there η0 =>
          cases η0 with
          | here =>
            have hs0 : sSort = ⟨0, by decide⟩ := Subsingleton.elim _ _
            subst hs0
            exact (hi.false ⟨0, by decide⟩).elim
          | there η1 =>
            cases η1 with
            | here => exact fieldIdx.elim0
            | there η2 => cases η2)
  obtain ⟨hE₁, ⟨⟨st, hC₁, hSupp⟩⟩⟩ := stepQ.toDeclStep hE₀ hC₀ hWA₀
  exact ⟨⟨emptyGen, fun _ => False, _, E₁, T₀.pre.step, B₁, [], .nil, false, false⟩,
    hE₁, hC₁, st.preserves hWA₀, ⟨occNew, by dsimp [B₁]; simp⟩, ⟨⟨st, hSupp⟩⟩⟩

#print axioms levelArenaWF_of_cells_eq
#print axioms arenasOK_of_cells_eq
#print axioms envOK_live_of_nameTablesOK
#print axioms cache_release_empty
#print axioms cache_has_of_empty
#print axioms input_new_entry_sound
#print axioms input_str_name_sound
#print axioms input_num_name_sound
#print axioms input_level_sound
#print axioms input_node_sound
#print axioms worldAgreesC_of_builder_step
#print axioms arena_freeze_ok
#print axioms arena_fork_leased_ok
#print axioms arena_retire_ok
#print axioms terms_retire_ok
#print axioms arena_truncate_private_at_base
#print axioms arena_drain_from_private_at_base
#print axioms terms_freeze_ok
#print axioms terms_fork_leased_ok
#print axioms terms_rewind_private_at_base
#print axioms snapshot_for_checking_framing
#print axioms retire_snapshot_framing
#print axioms finish_framing
#print axioms dispatch_loop_workers_ok
#print axioms submit_jobs_ok
#print axioms builtins_validate_nonreserved_eq
#print axioms submit_ok
#print axioms env_get_ok_of_decls_cache
#print axioms get_dependency_ok_of_views_decls_cache
#print axioms submit_dep_frame
#print axioms flush_ok
#print axioms signature_into_decl_ok
#print axioms views_context_ok
#print axioms input_install_views_frame
#print axioms input_install_safe_ok
#print axioms inductive_add_typed_outer_eq
#print axioms finish_package_ok
#print axioms declare_inner_views_frame
#print axioms declare_ok_dispatch
#print axioms quotient_declare_entry_sound
#print axioms inductive_declare_entry_sound
#print axioms M1InputCoupled.settled_coverage
#print axioms M1EntryStep.toDeclStep
#print axioms M1EntryTrace.toDeclStream
#print axioms m1_entry_stream_sound
#print axioms m1_entry_stream_classical_model_exists
#print axioms m1_entry_stream_consistent
#print axioms m1_chain_new_level_node_declare_flush
#print axioms m1_chain_declare_quot_type

end Layered.Check
