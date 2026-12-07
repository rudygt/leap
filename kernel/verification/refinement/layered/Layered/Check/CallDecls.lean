import Layered.Check.QuotientDecls
import Layered.Check.CallFacts
import Layered.Check.FlushOwner
import Layered.Check.FlushBinds
import Layered.Check.FinishQueue

/-!
# Closed Declarations across the Calls that Install Nothing

The builders and `flush` add no row. A builder grows the term store or interns a name, so every root keeps what
it reads and every spelling stays; `flush` keeps the cells, the declarations and the name tables, and its
submission only empties the owner table. So the declarations, the marks and their literal support stay closed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem ClosedB.mono_declared {P Q : U32 → Prop} {nodes : Nat → Option expr_ast.Node}
    {deps : node_memo.NodeMemo Bool} {todo : List U32} (h : ClosedB P nodes deps todo) (hpq : ∀ n, P n → Q n) :
    ClosedB Q nodes deps todo :=
  ⟨fun u x hm hx => (h.closed u x hm hx).imp id fun ⟨h1, h2⟩ => ⟨fun n hn => hpq n (h1 n hn), h2⟩, h.present, h.tail⟩

/-- A step that grows the store and keeps the environment, the views and the dependency tables keeps the three
facts. -/
theorem store_grow_facts {a b : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK a.t.u.levels a.t.scope) (henv : EnvOK a.t a.env ctx rows)
    (hdc : DeclsClosed a.t a.env) (hdep : DepClosed a) (hlit : LiteralAdmission a)
    (hb : b = { a with t := b.t }) (hx : ArenaExtends a.t.scope.nodes b.t.scope.nodes) :
    DeclsClosed b.t b.env ∧ DepClosed b ∧ LiteralAdmission b := by
  have he : b.env = a.env := by rw [hb]
  refine ⟨he ▸ hdc.grow henv hx, ?_, ?_⟩
  · refine hdep.grow hok hx (fun n hn => ?_) (by rw [hb]) (by rw [hb]) (by rw [hb])
    exact (declared_congr (inp := a) (inp' := b) (by rw [hb]) he).mpr hn
  · refine LiteralAdmission.grow_cells hok hdep hlit hx (fun u hu => ?_) (by rw [hb]) (fun nm _ sp => he ▸ sp)
    unfold DepMarked at hu ⊢
    rw [hb] at hu
    exact hu

theorem level_declsClosed {inp out : parse.Input} {lv : level_ast.Univ} {idx : U32} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (henv : EnvOK inp.t inp.env ctx rows)
    (hdc : DeclsClosed inp.t inp.env) (hdep : DepClosed inp) (hlit : LiteralAdmission inp)
    (h : parse.Input.level inp lv = Result.ok (idx, out)) :
    DeclsClosed out.t out.env ∧ DepClosed out ∧ LiteralAdmission out :=
  store_grow_facts hok henv hdc hdep hlit (level_frame h) (level_baseFrame hok hlw hinst h).2.1

theorem node_declsClosed {inp out : parse.Input} {nd : expr_ast.Node} {idx : U32} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hok : StoreOK inp.t.u.levels inp.t.scope) (henv : EnvOK inp.t inp.env ctx rows)
    (hdc : DeclsClosed inp.t inp.env) (hdep : DepClosed inp) (hlit : LiteralAdmission inp)
    (h : parse.Input.node inp nd = Result.ok (idx, out)) :
    DeclsClosed out.t out.env ∧ DepClosed out ∧ LiteralAdmission out :=
  store_grow_facts hok henv hdc hdep hlit (node_frame h) (node_baseFrame hok h).2.1

theorem NameStep.of_intern {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    (h : env.Environment.intern_name ev key = Result.ok (n, ev')) : NameStep ev ev' := by
  obtain ⟨hnt', -, -, xk⟩ := intern_name_tables hnt h
  exact ⟨intern_name_kept h, intern_name_grow h, hnt', (intern_name_keep h hnt.1).2, xk⟩

/-- Interning a name into the environment keeps the three facts. -/
theorem intern_facts {a : parse.Input} {ev' : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hnt : NameTablesOK a.env) (hok : StoreOK a.t.u.levels a.t.scope)
    (henv : EnvOK a.t a.env ctx rows) (hdc : DeclsClosed a.t a.env) (hdep : DepClosed a)
    (hlit : LiteralAdmission a) (hs : NameStep a.env ev') :
    DeclsClosed a.t ev' ∧ DepClosed ({ a with env := ev' } : parse.Input) ∧
      LiteralAdmission ({ a with env := ev' } : parse.Input) := by
  have hrows' : EnvRows ev' rows := henv.table.kept hs.1
  refine ⟨DeclsClosed.intern hdc hnt hs.2.2.1 hs.1.1 hs.2.2.2.1 hs.2.2.2.2 hs.2.1, ?_, ?_⟩
  · refine hdep.grow hok (ArenaExtends.refl _) (fun n hn => ?_) rfl rfl rfl
    exact declared_of_rows (a := a) (b := { a with env := ev' }) hrows' rfl hn (declared_rows henv.table hn)
  · exact LiteralAdmission.grow_cells hok hdep hlit (ArenaExtends.refl _) (fun _ hu => hu) rfl
      (fun nm hnm sp => hs.spelled hnt hnm sp)

theorem str_name_declsClosed {inp out : parse.Input} {pre n : U32} {part : Str} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope)
    (henv : EnvOK inp.t inp.env ctx rows) (hdc : DeclsClosed inp.t inp.env) (hdep : DepClosed inp)
    (hlit : LiteralAdmission inp) (h : parse.Input.str_name inp pre part = Result.ok (n, out)) :
    DeclsClosed out.t out.env ∧ DepClosed out ∧ LiteralAdmission out := by
  obtain ⟨key, ev', hi, rfl⟩ := str_name_intern h
  exact intern_facts (a := inp) hnt hok henv hdc hdep hlit (NameStep.of_intern hnt hi)

theorem num_name_declsClosed {inp out : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl} (hnt : NameTablesOK inp.env)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (henv : EnvOK inp.t inp.env ctx rows)
    (hdc : DeclsClosed inp.t inp.env) (hdep : DepClosed inp) (hlit : LiteralAdmission inp)
    (h : parse.Input.num_name inp pre part = Result.ok (n, out)) :
    DeclsClosed out.t out.env ∧ DepClosed out ∧ LiteralAdmission out := by
  obtain ⟨key, ev', hi, rfl⟩ := num_name_intern h
  exact intern_facts (a := inp) hnt hok henv hdc hdep hlit (NameStep.of_intern hnt hi)

/-- `flush` (`parse.rs:1960-1964`) keeps the three facts: the cells, the declarations and the name tables stay
(`flush_owner_frame`), the dependency mode, the plain table and the string-package flag stay
(`flush_literal_fields`), and the submission keeps the owner table or empties it (`submit_dep_frame`), which
`finish` then keeps. -/
theorem flush_declsClosed
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArc : ArcBaseGetMutLaw) {inp out : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (henv : EnvOK inp.t inp.env ctx rows)
    (hdc : DeclsClosed inp.t inp.env) (hdep : DepClosed inp) (hlit : LiteralAdmission inp)
    (h : parse.Input.flush inp = Result.ok (.Ok (), out)) :
    DeclsClosed out.t out.env ∧ DepClosed out ∧ LiteralAdmission out := by
  have mapErr := fun r t t' (hh : core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t')) => settle_map_err_ok hh
  obtain ⟨-, -, -, -, -, f⟩ := flush_owner_frame hPool hArc mapErr hok hlw hinst hnt.flush henv h
  obtain ⟨hrec, hdeps, hflag⟩ := flush_literal_fields mapErr h
  obtain ⟨-, sb, -, mid, hsub, hfin⟩ := flush_success_binds h
  obtain ⟨-, -, hrecM, -, hownM, -⟩ := submit_dep_frame mapErr hArc hok hlw hinst hnt.flush hsub
  have hdgF0 := congrArg parse.Input.dep_graph (finish_success_fields mapErr hfin)
  have hdgF : out.dep_graph = mid.dep_graph := hdgF0
  have hown : out.dep_graph.owner = inp.dep_graph.owner ∨ out.dep_graph.owner.val = [] := by
    rw [hdgF]; exact hownM
  have hfn : arenaCell out.t.scope.nodes = arenaCell inp.t.scope.nodes := funext f.nodes
  have hkn : arenaCell out.env.name_keys = arenaCell inp.env.name_keys := funext f.keys
  have hx : ArenaExtends inp.t.scope.nodes out.t.scope.nodes := arenaExtends_of_cells f.nodes
  have spell {nm} : Spelled inp.env nm → Spelled out.env nm := by
    simpa only [Spelled, nameGet, f.decls, f.nameMap, hkn] using (id : Spelled inp.env nm → Spelled inp.env nm)
  have hmark : ∀ u, DepMarked out u → DepMarked inp u := by
    intro u hu
    unfold DepMarked at hu ⊢
    rw [hrec] at hu
    cases hr : inp.recording_deps with
    | true =>
      simp only [hr, ↓reduceIte] at hu ⊢
      rcases hown with hown | hown
      · rwa [hown] at hu
      · obtain ⟨o, ho, -⟩ := hu
        rw [hown] at ho
        cases ho
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at hu ⊢
      rwa [hdeps] at hu
  have hdecl : ∀ n, Declared inp n → Declared out n := fun n hn =>
    declared_of_rows f.envOK.table f.views hn (declared_rows henv.table hn)
  refine ⟨?_, ?_, LiteralAdmission.grow_cells hok hdep hlit hx hmark hflag (fun _ _ sp => spell sp)⟩
  · obtain ⟨shape, consts, blockMeta, nat, str⟩ := hdc.of_cells hfn
    exact ⟨by simpa only [PartialShape, f.decls] using shape,
      by simpa only [f.decls] using consts, by simpa only [f.decls] using blockMeta,
      fun m d hit root mem i k below read nm hm => spell (nat m d (f.decls ▸ hit) root mem i k below read nm hm),
      fun m d hit root mem i k below read nm hm => spell (str m d (f.decls ▸ hit) root mem i k below read nm hm)⟩
  · rcases hown with hown | hown
    · exact DepClosed.grow hdep hok hx hdecl hrec hown hdeps
    · unfold DepClosed at hdep ⊢
      rw [hrec]
      cases hr : inp.recording_deps with
      | true =>
        simp only [hr, ↓reduceIte] at hdep ⊢
        refine ⟨⟨fun u x hm _ => ?_, fun u hm => ?_⟩, by rw [hdeps]; exact hdep.2⟩
        · obtain ⟨o, ho, -⟩ := hm
          rw [hown] at ho
          cases ho
        · obtain ⟨o, ho, -⟩ := hm
          rw [hown] at ho
          cases ho
      | false =>
        simp only [hr, Bool.false_eq_true, ↓reduceIte] at hdep ⊢
        rw [hdeps, hfn]
        exact hdep.mono_declared hdecl

/-- A successful submission keeps the input's declarations closed, its dependency memo closed and its literals
admitted: it keeps the term and key cells, the declaration map and the name map, the recording mode, the memo and the
string-package flag, and keeps or empties the dependency owners. -/
theorem submit_declsClosed
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArc : ArcBaseGetMutLaw) {inp out : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (henv : EnvOK inp.t inp.env ctx rows)
    (hdc : DeclsClosed inp.t inp.env) (hdep : DepClosed inp) (hlit : LiteralAdmission inp)
    {sb : Usize} (h : parse.Input.submit inp sb = Result.ok (.Ok (), out)) :
    DeclsClosed out.t out.env ∧ DepClosed out ∧ LiteralAdmission out := by
  have mapErr := fun r t t' (hh : core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t')) => settle_map_err_ok hh
  have f := submit_owner_frame hPool hArc mapErr hok hlw hinst hnt.flush henv h
  obtain ⟨_, _, _, _, _, _, _, _, heq⟩ := submit_fields h
  have hrec : out.recording_deps = inp.recording_deps := by rw [heq]
  have hdeps : out.dependencies = inp.dependencies := by rw [heq]
  have hflag : out.string_package = inp.string_package := by rw [heq]
  obtain ⟨-, -, -, -, hown, -⟩ := submit_dep_frame mapErr hArc hok hlw hinst hnt.flush h
  have hfn : arenaCell out.t.scope.nodes = arenaCell inp.t.scope.nodes := funext f.nodes
  have hkn : arenaCell out.env.name_keys = arenaCell inp.env.name_keys := funext f.keys
  have hx : ArenaExtends inp.t.scope.nodes out.t.scope.nodes := arenaExtends_of_cells f.nodes
  have spell {nm} : Spelled inp.env nm → Spelled out.env nm := by
    simpa only [Spelled, nameGet, f.decls, f.nameMap, hkn] using (id : Spelled inp.env nm → Spelled inp.env nm)
  have hmark : ∀ u, DepMarked out u → DepMarked inp u := by
    intro u hu
    unfold DepMarked at hu ⊢
    rw [hrec] at hu
    cases hr : inp.recording_deps with
    | true =>
      simp only [hr, ↓reduceIte] at hu ⊢
      rcases hown with hown | hown
      · rwa [hown] at hu
      · obtain ⟨o, ho, -⟩ := hu
        rw [hown] at ho
        cases ho
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at hu ⊢
      rwa [hdeps] at hu
  have hdecl : ∀ n, Declared inp n → Declared out n := fun n hn =>
    declared_of_rows f.envOK.table f.views hn (declared_rows henv.table hn)
  refine ⟨?_, ?_, LiteralAdmission.grow_cells hok hdep hlit hx hmark hflag (fun _ _ sp => spell sp)⟩
  · obtain ⟨shape, consts, blockMeta, nat, str⟩ := hdc.of_cells hfn
    exact ⟨by simpa only [PartialShape, f.decls] using shape,
      by simpa only [f.decls] using consts, by simpa only [f.decls] using blockMeta,
      fun m d hit root mem i k below read nm hm => spell (nat m d (f.decls ▸ hit) root mem i k below read nm hm),
      fun m d hit root mem i k below read nm hm => spell (str m d (f.decls ▸ hit) root mem i k below read nm hm)⟩
  · rcases hown with hown | hown
    · exact DepClosed.grow hdep hok hx hdecl hrec hown hdeps
    · unfold DepClosed at hdep ⊢
      rw [hrec]
      cases hr : inp.recording_deps with
      | true =>
        simp only [hr, ↓reduceIte] at hdep ⊢
        refine ⟨⟨fun u x hm _ => ?_, fun u hm => ?_⟩, by rw [hdeps]; exact hdep.2⟩
        · obtain ⟨o, ho, -⟩ := hm
          rw [hown] at ho
          cases ho
        · obtain ⟨o, ho, -⟩ := hm
          rw [hown] at ho
          cases ho
      | false =>
        simp only [hr, Bool.false_eq_true, ↓reduceIte] at hdep ⊢
        rw [hdeps, hfn]
        exact hdep.mono_declared hdecl

end Layered.Check
