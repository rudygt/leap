import Layered.Check.HolderTransport
import Layered.Check.InputBuilders

/-! # Verifier receipts at allocation and after interning a name -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem input_new_holders {threads inp} (run : parse.Input.new threads = Result.ok inp) :
    HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native ∧
    ∀ s ∈ inp.stores.val, HolderOK inp.t inp.env s.verdict_known s.native := by
  unfold parse.Input.new at run
  iterate 6 obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨s, hs, run⟩ := bind_eq_ok run
  iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
  simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at run
  iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  constructor
  · intro _ _ n h
    change (n, true) ∈ s.native.contents.entries at h
    rw [(store_default_spec hs).2.2.1] at h
    cases h
  · intro s hs
    cases hs

private theorem HolderOK.intern {ev ev' : env.Environment} {t : term.Terms}
    {key : nbe.Known} {vs : NativeVerdicts} (h : HolderOK t ev key vs)
    (decls : DeclsKept ev ev') (keys : ArenaExtends ev.name_keys ev'.name_keys)
    (names : ArenaExtends ev.names ev'.names) : HolderOK t ev' key vs :=
  h.grow (.refl _) (.refl _) (.of_extends keys) (.of_extends names)
    (fun _ d hd => ⟨d, by rw [decls.1]; exact hd, RowKept.refl d⟩)

theorem input_str_name_holder {inp out : parse.Input} {pre n : U32} {part : Str}
    (tables : NameTablesOK inp.env) (run : parse.Input.str_name inp pre part = Result.ok (n, out))
    {key : nbe.Known} {vs : NativeVerdicts} (holder : HolderOK inp.t inp.env key vs) :
    HolderOK out.t out.env key vs := by
  unfold parse.Input.str_name at run
  obtain ⟨⟨_, ev'⟩, hs, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  obtain ⟨decls, _, names, _⟩ := str_name_interns hs
  exact holder.intern decls (str_name_tables tables hs).2.2.2 (names tables.1).2

theorem input_num_name_holder {inp out : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
    (tables : NameTablesOK inp.env) (run : parse.Input.num_name inp pre part = Result.ok (n, out))
    {key : nbe.Known} {vs : NativeVerdicts} (holder : HolderOK inp.t inp.env key vs) :
    HolderOK out.t out.env key vs := by
  unfold parse.Input.num_name env.Environment.num_name at run
  obtain ⟨⟨_, ev'⟩, hs, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact holder.intern (intern_name_kept hs) (intern_name_tables tables hs).2.2.2
    (intern_name_keep hs tables.1).2

end Layered.Check
