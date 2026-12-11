import Layered.Check.NdjsonTables
import Layered.Check.EnvOKSteps
import Layered.Check.EnvOps
import Layered.Check.InternName
import Layered.Check.Instantiate
import Layered.Terms.Import

/-!
# NDJSON Builder Records (`parse.rs:910-1018`)

The name, universe and expression records of an export intern a name, a level or a node and record its
handle under the record's index. The index maps hold only live handles (`IngestTablesOK`): name
handles with a key, level handles with a cell, and expression handles decoding to terms without free
variables. Each builder keeps the term-store and environment invariants the typed builders keep, and
`IngestTablesOK`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- A name handle of the environment. -/
def NameOK (ev : env.Environment) (n : U32) : Prop := ∃ k, arenaCell ev.name_keys n.val = some k

/-- The NDJSON index maps hold live handles: names with a key, levels with a cell, and expressions
decoding to terms without free variables. -/
def IngestTablesOK (inp : parse.Input) : Prop :=
  IndexMapOK (NameOK inp.env) inp.names ∧
  IndexMapOK (fun l => ∃ u, arenaCell inp.t.u.levels l.val = some u) inp.levels ∧
  IndexMapOK (fun e => ∃ raw, RawTermDenotes (termCell inp.t.scope) e raw ∧ raw.freeBound = 0) inp.exprs

theorem NameOK.mono {ev ev' : env.Environment} (hx : ArenaExtends ev.name_keys ev'.name_keys) {n : U32}
    (h : NameOK ev n) : NameOK ev' n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hx _ _ hk⟩

/-- A handle an index-map lookup returns satisfies the map's invariant. -/
theorem lookup_ok {P : U32 → Prop} {m : parse.IndexMap} {i : ingest.Index} {v : U32}
    {F : Type} {inst : core.ops.function.FnOnce F Unit (error_ast.Error error.Diagnostic)} {c : F}
    (hm : IndexMapOK P m)
    (h : (do
      let o ← parse.IndexMap.get m i
      let o1 ← core.option.OptionShared0T.copied core.marker.CopyU32 o
      core.option.Option.ok_or_else inst o1 c : Result (core.result.Result U32 (error_ast.Error error.Diagnostic))) =
        Result.ok (.Ok v)) : P v := by
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    simp only [core.option.OptionShared0T.copied] at ho1
    cases Result.ok_injective ho1
    simp only [core.option.Option.ok_or_else] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | some w =>
    simp only [core.option.OptionShared0T.copied] at ho1
    cases Result.ok_injective ho1
    simp only [core.option.Option.ok_or_else] at h
    cases Result.ok_injective h
    exact indexMap_get_ok hm ho

/-- `name_record` (`parse.rs:928-942`) interns a string or numeric name under a known prefix and records
it, as `str_name` and `num_name` do; a string part may set the views' copy-component flag. -/
theorem name_record_sound {inp inp' : parse.Input} {id pre : ingest.Index} {part : ingest.NamePart}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (hT : IndexMapOK (NameOK inp.env) inp.names)
    (h : parse.Input.name_record inp id pre part = Result.ok (.Ok (), inp')) :
    (∃ (b : Bool) (e : env.Environment) (nm : parse.IndexMap),
      inp' = { inp with env := e, names := nm, views := { inp.views with read_copy_component := b } }) ∧
    DeclsKept inp.env inp'.env ∧ NamesGrow inp.env inp'.env ∧ NamesKeep inp.env inp'.env ∧
    NewCells inp.env inp'.env ∧ NameTablesOK inp'.env ∧ EnvOK inp'.t inp'.env ctx rows ∧
    ArenaExtends inp.env.name_keys inp'.env.name_keys ∧ IndexMapOK (NameOK inp'.env) inp'.names := by
  sorry

#print axioms name_record_sound


private theorem level_leaf {inp : parse.Input} {u : level_ast.Univ} {l : U32} {t' : term.Terms}
    {id : ingest.Index} {im : parse.IndexMap} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hE : EnvOK inp.t inp.env ctx rows) (hT : IngestTablesOK inp)
    (hl : term.Terms.level inp.t u = Result.ok (l, t')) (him : parse.IndexMap.insert inp.levels id l = Result.ok im) :
    let inp' : parse.Input := { inp with t := t', levels := im }
    inp'.t = { inp.t with u := inp'.t.u } ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧
      LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
      EnvOK inp'.t inp'.env ctx rows ∧ IngestTablesOK inp' := by
  sorry

/-- `level_record` (`parse.rs:943-969`) interns a successor, parameter, maximum or impredicative maximum
of known levels and records it, as `level` does. -/
theorem level_record_sound {inp inp' : parse.Input} {id : ingest.Index} {lv : ingest.LevelRecord}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hE : EnvOK inp.t inp.env ctx rows) (hT : IngestTablesOK inp)
    (h : parse.Input.level_record inp id lv = Result.ok (.Ok (), inp')) :
    (∃ (t' : term.Terms) (im : parse.IndexMap), inp' = { inp with t := t', levels := im }) ∧
    inp'.t = { inp.t with u := inp'.t.u } ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧
      LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
      EnvOK inp'.t inp'.env ctx rows ∧ IngestTablesOK inp' := by
  unfold parse.Input.level_record at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · have fin : ∀ {u : level_ast.Univ} {l : U32} {t' : term.Terms} {im : parse.IndexMap},
        term.Terms.level inp.t u = Result.ok (l, t') → parse.IndexMap.insert inp.levels id l = Result.ok im →
        inp' = { inp with t := t', levels := im } →
        (∃ (t' : term.Terms) (im : parse.IndexMap), inp' = { inp with t := t', levels := im }) ∧
        inp'.t = { inp.t with u := inp'.t.u } ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧
          LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          EnvOK inp'.t inp'.env ctx rows ∧ IngestTablesOK inp' := by
      intro u l t' im hl him e
      subst e
      exact ⟨⟨_, _, rfl⟩, level_leaf hok hlw hinst hE hT hl him⟩
    cases lv with
    | Succ a =>
      obtain ⟨r, -, h⟩ := bind_eq_ok h
      cases r with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val =>
        obtain ⟨⟨l, t'⟩, hs, h⟩ := bind_eq_ok h
        obtain ⟨im, him, h⟩ := bind_eq_ok h
        refine fin (u := .Succ val) ?_ him (Prod.mk.inj (Result.ok_injective h)).2.symm
        unfold term.Terms.succ term.Universes.succ at hs
        exact hs
    | Param a =>
      obtain ⟨r, -, h⟩ := bind_eq_ok h
      cases r with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val =>
        obtain ⟨⟨l, t'⟩, hs, h⟩ := bind_eq_ok h
        obtain ⟨im, him, h⟩ := bind_eq_ok h
        exact fin hs him (Prod.mk.inj (Result.ok_injective h)).2.symm
    | Max a c =>
      obtain ⟨r, -, h⟩ := bind_eq_ok h
      cases r with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val =>
        obtain ⟨r1, -, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok val1 =>
          obtain ⟨⟨l, t'⟩, hs, h⟩ := bind_eq_ok h
          obtain ⟨im, him, h⟩ := bind_eq_ok h
          exact fin hs him (Prod.mk.inj (Result.ok_injective h)).2.symm
    | IMax a c =>
      obtain ⟨r, -, h⟩ := bind_eq_ok h
      cases r with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val =>
        obtain ⟨r1, -, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok val1 =>
          obtain ⟨⟨l, t'⟩, hs, h⟩ := bind_eq_ok h
          obtain ⟨im, him, h⟩ := bind_eq_ok h
          exact fin hs him (Prod.mk.inj (Result.ok_injective h)).2.symm

#print axioms level_record_sound


private theorem expr_index_ok {inp : parse.Input} {i : ingest.Index} {v : U32} (hT : IngestTablesOK inp)
    (h : parse.Input.expr_index inp i = Result.ok (.Ok v)) :
    ∃ raw, RawTermDenotes (termCell inp.t.scope) v raw ∧ raw.freeBound = 0 := by
  sorry

private theorem expr_leaf {inp : parse.Input} {n : expr_ast.Node} {r : RawTerm} {e : U32} {t' : term.Terms}
    {id : ingest.Index} {im : parse.IndexMap} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hE : EnvOK inp.t inp.env ctx rows) (hT : IngestTablesOK inp)
    (hr : RawOfNode (termCell inp.t.scope) n r) (hf : r.freeBound = 0)
    {hints : Bool} (hn : term.Terms.import_node_with_hints inp.t n hints = Result.ok (e, t')) (him : parse.IndexMap.insert inp.exprs id e = Result.ok im) :
    let inp' : parse.Input := { inp with t := t', exprs := im }
    inp'.t = { inp.t with scope := inp'.t.scope } ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧
      TermArenasExtend inp.t.scope inp'.t.scope ∧ InstOK inp'.t ∧ EnvOK inp'.t inp'.env ctx rows ∧ IngestTablesOK inp' := by
  sorry

private theorem expr_record_loop_input (i : parse.Input) :
    ∀ (iter : core.slice.iter.Iter ingest.Index) (levels : alloc.vec.Vec U32) out,
      parse.Input.expr_record_loop iter i levels = Result.ok out →
        (∀ p, out = .inl p → p.1 = i) ∧ ∀ q, out = .inr q → ∃ e, q.1 = .Err e := by
  partial_induct parse.Input.expr_record_loop
  intro loop ih iter levels out h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨fun p hp => (by cases hp; rfl), fun q hq => (by cases hq)⟩
  | some l =>
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases r with
    | Ok val =>
      obtain ⟨lv1, -, h⟩ := bind_eq_ok h
      exact ih _ _ _ h
    | Err e =>
      cases Result.ok_injective h
      exact ⟨fun p hp => (by cases hp), fun q hq => (by cases hq; exact ⟨e, rfl⟩)⟩

/-- `expr_record` (`parse.rs:970-1018`) imports a node over known children, names and levels and records
it; a metadata record records its known child. -/
theorem expr_record_sound {inp inp' : parse.Input} {id : ingest.Index} {ex : ingest.ExprRecord}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hE : EnvOK inp.t inp.env ctx rows) (hT : IngestTablesOK inp)
    (h : parse.Input.expr_record inp id ex = Result.ok (.Ok (), inp')) :
    (∃ (t' : term.Terms) (im : parse.IndexMap), inp' = { inp with t := t', exprs := im }) ∧
    inp'.t = { inp.t with scope := inp'.t.scope } ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧
      TermArenasExtend inp.t.scope inp'.t.scope ∧ InstOK inp'.t ∧ EnvOK inp'.t inp'.env ctx rows ∧ IngestTablesOK inp' := by
  sorry

#print axioms expr_record_sound

end Layered.Check
