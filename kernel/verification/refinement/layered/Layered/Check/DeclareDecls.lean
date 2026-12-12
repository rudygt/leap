import Layered.Check.CallDecls
import Layered.Check.IntoDecl

/-!
# Closed Declarations across `declare`

`Input::declare` dispatches a constant to `install`, a quotient primitive to `quotient::declare` and a package
finish, and returns an identical redeclaration unchanged; at an idle input it registers nothing. Each arm keeps the
three facts, with the constant's kind holding the walked value as `Signature::into_decl` builds it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `finish_package` writes only the checking store and the count, so it keeps the three facts. -/
theorem finish_package_facts {inp out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish_package inp r = Result.ok (.Ok (), out))
    (hdc : DeclsClosed inp.t inp.env) (hdep : DepClosed inp) (hlit : LiteralAdmission inp) :
    DeclsClosed out.t out.env ∧ DepClosed out ∧ LiteralAdmission out := by
  have hs : out.t = inp.t ∧ out.env = inp.env ∧ DepTablesEq out inp ∧ out.string_package = inp.string_package := by
    unfold parse.Input.finish_package at h
    unwind h
    all_goals first
      | (cases Result.ok_injective h; done)
      | (cases Result.ok_injective h; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
  obtain ⟨ht, he, htab, hf⟩ := hs
  exact ⟨by rw [ht, he]; exact hdc, hdep.tables htab, LiteralAdmission.tables htab hf hlit⟩

/-- `Input::declare` (`declaration.rs:223-245`) of a constant or a quotient primitive at an idle session input keeps the
three facts: a constant is installed with the kind `into_decl` builds from its value (`install_declsClosed`), a
quotient primitive is declared (`quotient_declsClosed`) and its package finished, and an identical redeclaration
changes nothing. A session input is not an import root: only `Input::new_root` and `load_bootstrap_mapped_root` make
one (`parse.rs:354-359`), whose quotient primitives are read through display names. At an idle input `declare`
registers nothing; a declaration inside a current module view registers its names, on the module line. -/
theorem declare_declsClosed (hArc : ArcBaseGetMutLaw) {inp out : parse.Input} {d : declaration.Declaration}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (henv : EnvOK inp.t inp.env ctx rows)
    (hdc : DeclsClosed inp.t inp.env) (hdep : DepClosed inp) (hlit : LiteralAdmission inp)
    (hroot : inp.root = false) (hidle : inp.views.current = none)
    (hnotInd : ∀ blk, d ≠ .Inductive blk) (hnotMut : ∀ defs safety, d ≠ .MutualDefinitions defs safety)
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), out)) :
    DeclsClosed out.t out.env ∧ DepClosed out ∧ LiteralAdmission out := by
  obtain ⟨checked, -, inner, registration⟩ := declare_success_calls h
  have hv := (declare_inner_views_frame (fun r t t' hh => (settle_map_err_ok hh).1) inner).1
  have hout : out = checked := by
    rcases registration with rfl | ⟨_, _, -, hin, -⟩
    · rfl
    · unfold parse.views.Input.in_module at hin
      rw [hv, hidle] at hin
      simp [core.option.Option.is_some] at hin
  subst hout
  rcases declare_inner_arms inner with ⟨-, rfl⟩ | ⟨-, arm⟩
  · exact ⟨hdc, hdep, hlit⟩
  · cases d with
    | Axiom sig uns =>
      obtain ⟨decl, hdecl, hi⟩ := arm
      exact install_declsClosed hArc hnt hok hlw hinst henv hdc hdep hlit
        (.inl (signature_into_decl_ok hdecl).2.2.2.1) hi
    | Definition sig val hints safety =>
      obtain ⟨-, decl, hdecl, hi⟩ := arm
      exact install_declsClosed hArc hnt hok hlw hinst henv hdc hdep hlit
        (.inr (.inl ⟨val, hints, (signature_into_decl_ok hdecl).2.2.2.1, rfl⟩)) hi
    | Theorem sig val =>
      obtain ⟨-, decl, hdecl, hi⟩ := arm
      exact install_declsClosed hArc hnt hok hlw hinst henv hdc hdep hlit
        (.inr (.inr (signature_into_decl_ok hdecl).2.2.2.1)) hi
    | Opaque sig val uns =>
      obtain ⟨-, decl, hdecl, hi⟩ := arm
      exact install_declsClosed hArc hnt hok hlw hinst henv hdc hdep hlit
        (.inr (.inr (signature_into_decl_ok hdecl).2.2.2.1)) hi
    | Inductive block => exact absurd rfl (hnotInd block)
    | Quotient sig kind =>
      obtain ⟨kindStr, s, decl, inp1, -, hinto, hdecl, hq, hf⟩ := arm
      have hStr : StdModel.strOfString s = Result.ok kindStr := by
        unfold core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str
          alloc.string.String.Insts.CoreConvertFromShared0Str.from at hinto
        exact strOfString_stringOfStr hinto
      obtain ⟨a, b, c⟩ := quotient_declsClosed hnt hok hlw hinst henv hdc hdep hlit hroot
        (signature_into_decl_ok hdecl).2.2.2.1 ⟨kindStr, hStr⟩ hq
      exact finish_package_facts hf a b c
    | MutualDefinitions defs safety => exact absurd rfl (hnotMut defs safety)

/-- `Input::declare` of a constant or a quotient primitive at an idle session input keeps the name map's flat table:
`install` and `finish_package` leave the map, and `quotient::declare` interns into its local table. -/
theorem declare_nameMapFlat {inp out : parse.Input} {d : declaration.Declaration} (hnt : NameTablesOK inp.env)
    (hroot : inp.root = false) (hidle : inp.views.current = none)
    (hnotInd : ∀ blk, d ≠ .Inductive blk) (hnotMut : ∀ defs safety, d ≠ .MutualDefinitions defs safety)
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), out)) :
    out.env.name_map.flat = inp.env.name_map.flat := by
  obtain ⟨checked, -, inner, registration⟩ := declare_success_calls h
  have hv := (declare_inner_views_frame (fun r t t' hh => (settle_map_err_ok hh).1) inner).1
  have hout : out = checked := by
    rcases registration with rfl | ⟨_, _, -, hin, -⟩
    · rfl
    · unfold parse.views.Input.in_module at hin
      rw [hv, hidle] at hin
      simp [core.option.Option.is_some] at hin
  subst hout
  rcases declare_inner_arms inner with ⟨-, rfl⟩ | ⟨-, arm⟩
  · rfl
  · cases d with
    | Axiom sig uns =>
      obtain ⟨decl, -, hi⟩ := arm
      rw [install_nameMap hi]
    | Definition sig val hints safety =>
      obtain ⟨-, decl, -, hi⟩ := arm
      rw [install_nameMap hi]
    | Theorem sig val =>
      obtain ⟨-, decl, -, hi⟩ := arm
      rw [install_nameMap hi]
    | Opaque sig val uns =>
      obtain ⟨-, decl, -, hi⟩ := arm
      rw [install_nameMap hi]
    | Inductive block => exact absurd rfl (hnotInd block)
    | Quotient sig kind =>
      obtain ⟨kindStr, s, decl, inp1, -, -, -, hq, hf⟩ := arm
      rw [(finish_package_ok hf).2.2.1]
      exact quotient_nameMapFlat hnt hroot hq
    | MutualDefinitions defs safety => exact absurd rfl (hnotMut defs safety)

end Layered.Check
