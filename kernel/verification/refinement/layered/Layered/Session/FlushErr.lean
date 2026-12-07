import Layered.Session.Flush
import Layered.Check.FinishQueue
import Layered.Session.ReachFlush

/-! What a returned flush keeps on either verdict: the core, and the maps, cache and name cells of the environment. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Layered.Check
open Leap.Refinement.Terms

namespace Layered.Session

/-- A returned submission, on either verdict, keeps the maps, the cache and the name cells of the environment. -/
theorem InputCore.submitEnv (hArc : ArcGetMutLaw)
    (hOk : ∀ (x : Unit) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (.Ok x) t = Result.ok (.Ok x, t))
    (hErr : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    {a out : parse.Input} {sb : Usize} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.submit a sb = Result.ok (r, out)) : EnvKept out.env a.env := by
  unfold parse.Input.submit at h
  obtain ⟨⟨r0, self1⟩, hfin, h⟩ := bind_eq_ok h
  have k1 := (finish_fields hfin).2
  have c1 := hc.finish hArc hOk hErr hfin
  cases r0 with
  | Err _ =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact k1
  | Ok _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact k1
    · simp only [core.mem.replace] at h
      obtain ⟨⟨r1, self2⟩, hsj, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hj : EnvKept self2.env self1.env :=
        submit_jobs_env (a := { self1 with transaction_failed := true }) c1.keys.tables.1 c1.keys.tables.2.1
          hArc.base hsj
      exact hj.trans k1

/-- A returned flush, on either verdict, keeps the core and the maps, the cache and the name cells of the
environment. -/
theorem InputCore.flushEnv (hArc : ArcGetMutLaw)
    (hOk : ∀ (x : Unit) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (.Ok x) t = Result.ok (.Ok x, t))
    (hErr : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    {a out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.flush a = Result.ok (r, out)) : EnvKept out.env a.env := by
  have kept := input_flush_preserves (P := fun input => InputCore input rows k ∧ EnvKept input.env a.env)
    (fun ⟨ready, kept⟩ call => ⟨ready.finish hArc hOk hErr call, (finish_fields call).2.trans kept⟩)
    (fun ⟨ready, kept⟩ call => ⟨ready.submit hArc hOk hErr call, (ready.submitEnv hArc hOk hErr call).trans kept⟩)
    (fun ⟨ready, kept⟩ _ => ⟨ready.congr rfl rfl rfl rfl rfl, kept⟩) ⟨hc, EnvKept.refl _⟩ h
  exact kept.2

/-- `b` keeps every cell of `a`'s node, meta and level arenas. -/
def TermsGrow (a b : term.Terms) : Prop :=
  ArenaExtends a.scope.nodes b.scope.nodes ∧ ArenaExtends a.scope.«meta» b.scope.«meta» ∧
    ArenaExtends a.u.levels b.u.levels

theorem TermsGrow.trans {a b c : term.Terms} (h : TermsGrow a b) (j : TermsGrow b c) : TermsGrow a c :=
  ⟨fun i x hx => j.1 i x (h.1 i x hx), fun i x hx => j.2.1 i x (h.2.1 i x hx), fun i x hx => j.2.2 i x (h.2.2 i x hx)⟩

theorem SettleFrame.grow {a b : parse.Input} (h : SettleFrame a b) : TermsGrow a.t b.t :=
  ⟨arenaExtends_of_cells h.nodes, arenaExtends_of_cells h.metaCells, arenaExtends_of_cells h.levelCells⟩

/-- A returned settlement, on either verdict, keeps every term cell: an error's diagnostic is imported on top. -/
theorem InputCore.finishGrow (hArc : ArcGetMutLaw)
    (hOk : ∀ (x : Unit) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (.Ok x) t = Result.ok (.Ok x, t))
    (hErr : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    {a out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.finish a = Result.ok (r, out)) : TermsGrow a.t out.t := by
  obtain ⟨mid, verdict, hf, -, hme, -⟩ := finish_pre hArc hc.store hc.levels hc.inst hc.keys.tables.flush h
  cases verdict with
  | Ok x =>
    rw [hOk] at hme
    rw [(Prod.mk.inj (Result.ok_injective hme)).2.symm]
    exact hf.grow
  | Err e =>
    rw [hErr] at hme
    obtain ⟨⟨e', t'⟩, himp, hme⟩ := bind_eq_ok hme
    rw [(Prod.mk.inj (Result.ok_injective hme)).2.symm]
    obtain ⟨-, n, l, -, m⟩ := import_diag_terms_ok hArc ⟨hf.store, hf.levels, hf.inst⟩ himp
    exact hf.grow.trans ⟨n, m, l⟩

/-- A returned submission, on either verdict, keeps every term cell. -/
theorem InputCore.submitGrow (hArc : ArcGetMutLaw)
    (hOk : ∀ (x : Unit) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (.Ok x) t = Result.ok (.Ok x, t))
    (hErr : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    {a out : parse.Input} {sb : Usize} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.submit a sb = Result.ok (r, out)) : TermsGrow a.t out.t := by
  unfold parse.Input.submit at h
  obtain ⟨⟨r0, self1⟩, hfin, h⟩ := bind_eq_ok h
  have g1 := hc.finishGrow hArc hOk hErr hfin
  have c1 := hc.finish hArc hOk hErr hfin
  cases r0 with
  | Err _ =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact g1
  | Ok _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact g1
    · simp only [core.mem.replace] at h
      obtain ⟨⟨r1, self2⟩, hsj, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have frame := (submit_jobs_frame (a := { self1 with transaction_failed := true }) hArc c1.store c1.levels c1.inst
        c1.keys.tables.flush hsj).1
      exact g1.trans frame.grow

/-- A returned flush, on either verdict, keeps every term cell. -/
theorem InputCore.flushGrow (hArc : ArcGetMutLaw)
    (hOk : ∀ (x : Unit) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (.Ok x) t = Result.ok (.Ok x, t))
    (hErr : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    {a out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.flush a = Result.ok (r, out)) : TermsGrow a.t out.t := by
  have grown := input_flush_preserves (P := fun input => InputCore input rows k ∧ TermsGrow a.t input.t)
    (fun ⟨ready, grown⟩ call => ⟨ready.finish hArc hOk hErr call, grown.trans (ready.finishGrow hArc hOk hErr call)⟩)
    (fun ⟨ready, grown⟩ call => ⟨ready.submit hArc hOk hErr call, grown.trans (ready.submitGrow hArc hOk hErr call)⟩)
    (fun ⟨ready, grown⟩ _ => ⟨ready.congr rfl rfl rfl rfl rfl, grown⟩)
    ⟨hc, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩ h
  exact grown.2

/-- A flush that returns an error leaves its input poisoned with its journal entry's cut and queue: no batch is in
flight, or the input was poisoned before and is returned unchanged. -/
theorem InputReach.flushErr (arc : ArcGetMutLaw) {fullInd : Bool} {p : RustPrefix} {ij : InputJournal}
    {inp out : parse.Input} {d : ReachData} {e : error_ast.Error error.Diagnostic} (h : InputReach fullInd p ij inp d)
    (run : inp.flush = Result.ok (.Err e, out)) :
    InputReach fullInd p { ij with failed := out.transaction_failed, arenas := captureArenas out } out
      ⟨d.rows, d.frames, [], [], [], none⟩ := by
  have hOk := fun (x : Unit) t => Leap.Host.mapErrDiag_ok x t
  have hErr := fun e t => Leap.Host.mapErrDiag_err (T := Unit) e t
  have core' : InputCore out d.rows d.frames.length := InputCore.flush arc hOk hErr h.core run
  have kept := InputCore.flushEnv arc hOk hErr h.core run
  have grown := InputCore.flushGrow arc hOk hErr h.core run
  have poisoned := flush_err_poisoned run
  have queue := flush_queue run
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := flush_fields run
  have valsNm := arenaVals_of_cells h.core.keys.tables.1 core'.keys.tables.1 kept.2.2.2.2.1
  have valsK := arenaVals_of_cells h.core.keys.tables.2.1 core'.keys.tables.2.1 kept.2.2.2.2.2
  have pre : TermsPrefix inp.t _ :=
    ⟨arenaVals_prefix_of_extends h.core.store.terms.nodesWF core'.store.terms.nodesWF grown.1,
      arenaVals_prefix_of_extends h.core.store.terms.metasWF core'.store.terms.metasWF grown.2.1,
      arenaVals_prefix_of_extends h.core.levels.mem core'.levels.mem grown.2.2⟩
  exact
    { core := core'
      finish := by
        rcases queue with same | q
        · rw [same]
          exact h.finish
        · exact .inl q
      frames := h.frames
      frame := h.frame
      transaction := h.transaction
      parents := h.parents
      journaled := envJournaled_of_vals h.journaled kept.1 kept.2.1 kept.2.2.1 valsNm valsK
      chain := chain_grow h.chain pre
      depUndo := fun s hs => h.depUndo s hs
      ready := fun hok => by rw [poisoned] at hok; cases hok
      failed := fun _ => ⟨rfl, rfl, rfl, rfl⟩ }

end Layered.Session
