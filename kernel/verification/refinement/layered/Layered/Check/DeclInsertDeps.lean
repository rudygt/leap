import Layered.Check.EnvInsert
import Layered.Check.ValidateAllDeps

/-! Dependency visibility under insertion of a declaration. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel
namespace Layered.Check

/-- `Environment::insert_arc` of a fresh `Arc` is `Environment::insert` of its declaration. -/
theorem insert_arc_new {ev ev' : env.Environment} {x : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : env.Environment.insert_arc ev (alloc.sync.Arc.new x) = Result.ok (r, ev')) :
    env.Environment.insert ev x = Result.ok (r, ev') := by
  unfold env.Environment.insert
  simp only [lift, bind_ok]
  exact h

/-- Inserting a row keeps every declared constant declared. -/
theorem declared_insert {a b : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (hr : EnvRows a.env rows) (hv : b.views = a.views)
    (hi : env.Environment.insert a.env d = Result.ok (.Ok (), b.env)) :
    ∀ n, Declared a n → Declared b n := by
  obtain ⟨-, hr', -⟩ := env_insert_rows hr hi
  intro n hn
  obtain ⟨d', hd'⟩ := declared_rows hr hn
  refine declared_of_rows hr' hv hn ?_
  by_cases he : n = d.name
  · exact ⟨d, by rw [he, Function.update_self]⟩
  · exact ⟨d', by rw [Function.update_of_ne he]; exact hd'⟩

end Layered.Check
