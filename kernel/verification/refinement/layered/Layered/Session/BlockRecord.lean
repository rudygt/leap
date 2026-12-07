import Layered.Session.BlockCheck
import Layered.Check.RecordedStore

/-!
# Recording the package's verdicts

`Input::record_package_verdicts` (`parse.rs`) captures the context, takes the checking store for it and records the visible operations' verdicts with the native verifier. The verifier returns terms with the input's cells, metadata values and packing (`VerifierFrame`), so the recorded input keeps the frame, and its capture starts a cache track.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- A capture from an input with a physical core and a clean cached context starts a cache track at its output. -/
theorem CacheTracked.of_capture {inp out : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {k : Nat} (hc : InputCore inp rows k) (cache : CachedContextOK inp)
    (h : parse.views.Input.context inp = Result.ok (ctx, out)) : CacheTracked out := by
  obtain ⟨hreset, hsrc, cache'⟩ := input_context_cached cache h
  obtain ⟨shape, -⟩ := input_context_progress h
  have he : out.env = inp.env := by rw [shape]
  have hv : out.views = inp.views := by rw [shape]
  exact ⟨out, CacheTrack.start (rows := rows) cache' hreset hsrc
    (SpellingRouteTotal.idle (by rw [hv]; exact hc.views.current) (by rw [hv]; exact hc.views.localMap.1))
    (by rw [he]; exact hc.unpacked.2.2.2.2.2.2.1)
    (by rw [he]; exact hc.rows) (by rw [he]; exact hc.keys.tables)⟩

/-- `Input::record_package_verdicts` keeps the frame on an input whose live environment, closed declarations and
verdict holders the verifier frame reads, and starts a cache track at its capture. -/
theorem record_step (hArc : ArcGetMutLaw) (vf : VerifierFrame) {U : U32 → Prop} {s o : parse.Input}
    {R : U32 → Option env.Decl} (live : EnvOK s.t s.env synthetic.Context.LIVE R) (cache : CachedContextOK s)
    (closed : DeclsClosed s.t s.env) (checks : HolderOK s.t s.env s.checks.verdict_known s.checks.native)
    (base : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2)
    (h : parse.Input.record_package_verdicts s = Result.ok o) :
    StepFrame CachedContextOK CacheTracked U o s := fun rows k hc => by
  obtain ⟨ctx, u, store, taken, ops, capture, -, -, -, shape, cont⟩ :=
    record_package_verdicts_frame (rows := R) vf hc.store hc.levels hc.inst cache.1 closed checks base h
  obtain ⟨hs', hl', hi', -, hn, hlev, -, -, hm, pk⟩ :=
    cont (input_context_envOK live cache hc.unpacked.2.2.2.2.2.2.1
      (SpellingRouteTotal.idle hc.views.current hc.views.localMap.1) capture)
  have p := context_step (U := U) capture (fun c => CacheTracked.of_capture hc c capture) rows k hc
  obtain ⟨shape0, -⟩ := input_context_progress capture
  have he : o.env = s.env := by rw [shape, shape0]
  have hv : o.views = s.views := by rw [shape, shape0]
  have hr : o.root = s.root := by rw [shape, shape0]
  have hf : o.fingerprints = s.fingerprints := by rw [shape, shape0]
  have hb : o.base_verdicts = s.base_verdicts := by rw [shape, shape0]
  have hd : o.dependencies = s.dependencies := by rw [shape, shape0]
  have hu : o.dependency_undo = s.dependency_undo := by rw [shape, shape0]
  have hcl : InputCellsLe s o :=
    ⟨fun _ _ x => by rw [hn]; exact x, fun _ _ x => by rw [hlev]; exact x, fun _ _ x => by rw [he]; exact x,
      fun _ d x => ⟨d, by rw [he]; exact x⟩⟩
  have hvi := hc.views.congr hv hr
  have hun : InputUnpacked o := by
    obtain ⟨-, -, -, hmap, h5, h6, h7, h8, h9⟩ := hc.unpacked
    obtain ⟨pn, pm, pl, pmap⟩ := pk
    unfold InputUnpacked
    rw [he]
    exact ⟨by rw [pn]; exact hc.unpacked.1, by rw [pm]; exact hc.unpacked.2.1, by rw [pl]; exact hc.unpacked.2.2.1,
      by rw [pmap hArc]; exact hmap, h5, h6, h7, h8, h9⟩
  have core : InputCore o rows k :=
    ⟨by rw [he]; exact hc.rows, by rw [he]; exact hc.partialShape, by rw [he]; exact hc.keys, hs', hl', hi', hun, hvi,
      hc.fingerprintsTo hcl hf hvi hs' hl' (by rw [he]; exact hc.keys.tables.2.1)⟩
  have outer : InputOuterEq o u := by
    rw [shape]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hvN := arenaVals_eq_of_cells hc.store.terms.nodesWF hs'.terms.nodesWF (congrFun hn)
  have hvL := arenaVals_eq_of_cells hc.levels.mem hl'.mem (congrFun hlev)
  refine ⟨⟨rows, core⟩, outer.trans p.outer, hb, ?_, fun c => ?_, ⟨by rw [hvN], by rw [hm], by rw [hvL]⟩,
    by rw [he]; exact NamesPrefix.refl _, fun _ _ x _ => by rw [he]; exact x, fun _ x => by rw [he]; exact x,
    fun _ s' x => by unfold DepUndoOK at x ⊢; rw [hd, hu]; exact x⟩
  · have hcx : o.context = u.context := by rw [shape]
    have hg : o.generations = u.generations := by rw [shape]
    unfold ContextProgress
    rw [hcx, hg]
    exact p.progress
  · exact (p.cached c).congr (by rw [shape]) (by rw [shape]) (by rw [shape]) (by rw [shape]) (by rw [shape])
      (by rw [shape])

end Layered.Session
