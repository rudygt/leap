import Layered.Check.QuotientDecls
import Layered.Check.CallFacts
import Layered.Check.FlushFrames
import Layered.Check.PooledNameRows
import Layered.Check.FlushBinds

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
    (hb : b = { a with t := b.t }) (hx : TermArenasExtend a.t.scope b.t.scope) :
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

theorem NameStep.of_str_name {ev ev' : env.Environment} {pre n : U32} {part : Str} (hnt : NameTablesOK ev)
    (hc : ev.compact_name_intern = none) (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) : NameStep ev ev' := by
  exact NameStep.of_str hnt hc h

theorem NameStep.of_num_name {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hnt : NameTablesOK ev) (hc : ev.compact_name_intern = none) (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) : NameStep ev ev' := by
  have same : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev
    cases hc
    rfl
  unfold env.Environment.num_name at h
  obtain ⟨buf, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, e, buf'⟩, interned, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.num_name_in at interned
  rw [hc] at interned
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair, same] at interned
  obtain ⟨_, names, decls⟩ := intern_name_facts hnt interned
  obtain ⟨tables, _, _, keys⟩ := intern_name_tables hnt interned
  exact ⟨decls, intern_name_grow interned, tables, names, keys⟩

end Layered.Check
