/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

/-! # Declaration flags of the export format: safety, reducibility hints and quotient kinds -/

@[expose] public section

namespace Metalean.Export

inductive Safety where
  | safe
  | «unsafe»
  | «partial»
deriving DecidableEq, Repr

inductive Hints where
  | «opaque»
  | abbrev
  | regular (height : Nat)
deriving DecidableEq, Repr

inductive QuotKind where
  | type
  | ctor
  | lift
  | ind
deriving DecidableEq, Repr

end Metalean.Export
