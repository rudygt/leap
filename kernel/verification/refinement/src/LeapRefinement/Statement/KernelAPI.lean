module

public import Kernel
public import LeapRefinement.Decode

/-!
# The kernel's public interface

The handles a caller holds, the public calls of one kernel session (`Call`) with what each returns
(`CallReturn`), and the record of a run: the returned calls in return order (`Event`, `Transcript`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Leap.EndStatement

/-! ### Handles and kernel types -/

/-- Fresh logical identifier assigned to each normally returned `Input::new` creation (§1.1). -/
abbrev InputId := Nat

/-- Fresh logical identifier `(eventIdx, slot)` assigned to each owned checkpoint token (§1.1). -/
abbrev TokenId := Nat × Nat

/-- Extracted `core::num::NonZeroUsize` type. -/
abbrev NonZeroUsize :=
  _root_.core.num.nonzero.NonZero Usize _root_.core.num.niche_types.NonZeroUsizeInner

/-- Extracted `num_bigint::BigUint` type (modelled in `Kernel.TypesExternal` as `{ val : Nat }`). -/
abbrev BigUint := _root_.num_bigint.biguint.BigUint

/-- Extracted kernel error type `Error<Diagnostic>`. -/
abbrev KernelError := Kernel.error_ast.Error Kernel.error.Diagnostic

/-! ### The public calls (`Call`) and what each returns (`CallReturn`) -/

/-- Read-only inspections of one input (§1.1 M4): a row, a name key or text, a level or node
cell, an arena count, or a view answer. -/
inductive InspectOp where
  | getDecl (n : U32)
  | nameKey (n : U32)
  | nameText (n : U32)
  | nameCount
  | getLevel (l : U32)
  | getNode (e : U32)
  | termCounts
  | visibleConstant (n : U32)
  | declared (n : U32)
  | repeated (n : U32)
  | viewGeneration

/-- The ABI return of an inspection. -/
abbrev InspectOp.Ret : InspectOp → Type
  | .getDecl _ => core.result.Result Kernel.env.Decl KernelError
  | .nameKey _ => Kernel.env.NameKey
  | .nameText _ => Str
  | .nameCount => Usize
  | .getLevel _ => Kernel.level_ast.Univ
  | .getNode _ => Kernel.expr_ast.Node
  | .termCounts => Usize × Usize
  | .visibleConstant _ => U32
  | .declared _ => Bool
  | .repeated _ => Bool
  | .viewGeneration => U64

/-- Naming calls of the current view (§1.1 M4): the name to declare a display name under, which
may mint a copy, and the display name of a name. -/
inductive ViewCallOp where
  | declarationName (n : U32)
  | displayName (n : U32)

/-- The public calls of one kernel session. -/
inductive Call where
  -- Tier 1 (M1): creation, builders, declaration submission, flush
  | newInput (threads : NonZeroUsize)
  | strName (iid : InputId) («prefix» : U32) (s : String)
  | numName (iid : InputId) («prefix» : U32) (k : BigUint)
  | level (iid : InputId) (u : Kernel.level_ast.Univ)
  | node (iid : InputId) (e : Kernel.expr_ast.Node)
  | declare (iid : InputId) (d : Kernel.declaration.Declaration)
  | flush (iid : InputId)
  -- Tier 2 (M2): transactional checkpoints
  | checkpoint (iid : InputId)
  | commitCp (iid : InputId) (tid : TokenId)
  | rollbackCp (iid : InputId) (tid : TokenId)
  -- Tier 3 (M3): local queries
  | whnfUnder (iid : InputId) (params : List U32) (e : U32) (n : Usize)
  | inferUnder (iid : InputId) (params : List U32) (e : U32) (n : Usize)
  | defEqUnder (iid : InputId) (params : List U32) (a b : U32) (n : Usize)
  -- Tier 4 (M4): inspections, view naming, checking memory
  | inspect (iid : InputId) (op : InspectOp)
  | viewOp (iid : InputId) (op : ViewCallOp)
  | releaseMem (iid : InputId)
  | takeRelease (iid : InputId)

/-- Dependent ABI return type of every normally returning call (§1.1). -/
abbrev CallReturn : Call → Type
  | .newInput _          => InputId
  | .strName _ _ _       => U32
  | .numName _ _ _       => U32
  | .level _ _           => U32
  | .node _ _            => U32
  | .declare _ _         => core.result.Result Unit KernelError
  | .flush _             => core.result.Result Unit KernelError
  | .checkpoint _        => core.result.Result TokenId KernelError
  | .commitCp _ _        => core.result.Result Unit KernelError
  | .rollbackCp _ _      => core.result.Result Unit KernelError
  | .whnfUnder _ _ _ _   => core.result.Result U32 KernelError
  | .inferUnder _ _ _ _  => core.result.Result U32 KernelError
  | .defEqUnder _ _ _ _ _ => core.result.Result Bool KernelError
  | .inspect _ op => op.Ret
  | .viewOp _ _ => U32
  | .releaseMem _ => core.result.Result Unit KernelError
  | .takeRelease _ => Bool

end Leap.EndStatement

namespace Leap.Statement

open Leap.EndStatement

/-! ### Transcripts -/

/-- One returned public call in a transcript. -/
structure Event where
  call : Call
  ret : CallReturn call

abbrev Transcript := List Event

/-- The input targeted by a call (`none` for `newInput`, whose created `InputId` is its return). -/
def Call.targetInput : Call → Option InputId
  | .newInput _ => none
  | .strName iid _ _ | .numName iid _ _ | .level iid _ | .node iid _
  | .declare iid _ | .flush iid
  | .checkpoint iid | .commitCp iid _ | .rollbackCp iid _
  | .whnfUnder iid _ _ _ | .inferUnder iid _ _ _ | .defEqUnder iid _ _ _ _
  | .inspect iid _ | .viewOp iid _
  | .releaseMem iid | .takeRelease iid => some iid

def Event.input (ev : Event) : InputId :=
  match ev.call, ev.ret with
  | .newInput _, iid => iid
  | c, _ => (Call.targetInput c).getD 0

end Leap.Statement
