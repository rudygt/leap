module

public import SessionTheory.Inductive.Syntax

@[expose] public section

/-!
# The generated recursor package

`GenerateViews` is the term construction of the recursor package on opened binder lists: motives,
minor premises with their induction hypotheses, recursor types and computation rules. `GenInputWF`
relates the binder lists to the former metadata and to the recursive shape of each selected field.
-/

namespace Leap.SessionTheory

set_option autoImplicit false

variable {H : Type}

/-- One generated recursor row. -/
structure GeneratedMember (H : Type) where
  name : H
  universes : List H
  type : BlockRaw H
  owner : H
  nparams : Nat
  nindices : Nat
  nmotives : Nat
  nminors : Nat
  k : Bool
  rules : List (H × Nat × BlockRaw H)

/-- The generated recursors, in member order. -/
abbrev GeneratedPackage (H : Type) := List (GeneratedMember H)

/-- An induction hypothesis of a constructor field. -/
structure GenIH (H : Type) (k nf : Nat) where
  field : Fin nf
  target : Fin k
  args : List (OpenBinder H)
  indices : List (BlockRaw H)
  ihId : H

/-- A constructor with its fields, return indices, induction hypotheses and minor premise local. -/
structure GenCtor (H : Type) (k : Nat) where
  name : H
  fields : List (OpenBinder H)
  resultIndices : List (BlockRaw H)
  ihs : List (GenIH H k fields.length)
  minorId : H

/-- A member with its family, recursor name, index binders, major and motive locals, and constructors. -/
structure GenSort (H : Type) (k : Nat) where
  family : H
  recName : H
  indices : List (OpenBinder H)
  majorId : H
  motiveId : H
  ctors : List (GenCtor H k)

/-- The locals of opened binders. -/
def vars (bs : List (OpenBinder H)) : List (BlockRaw H) := bs.map (fun b => .free b.1)

/-- The recursor package built from the opened binders. -/
def GenerateViews [DecidableEq H] {k : Nat} (P : List (OpenBinder H)) (sorts : Fin k → GenSort H k)
    (blockLevels recLevels recNames : List H) (elim : H) (kFlag : Bool) : GeneratedPackage H :=
  let ids := List.ofFn (fun j : Fin k => j)
  let major := fun j =>
    ((sorts j).majorId, apps (.const (sorts j).family blockLevels) (vars P ++ vars (sorts j).indices))
  let M := ids.map fun j =>
    ((sorts j).motiveId, bindRaw false ((sorts j).indices ++ [major j]) (.sort elim))
  let fx := fun (c : GenCtor H k) (h : GenIH H k c.fields.length) =>
    apps (.free (c.fields[h.field]).1) (vars h.args)
  let minor := fun j (c : GenCtor H k) =>
    let cv := apps (.const c.name blockLevels) (vars P ++ vars c.fields)
    let target := apps (.free (sorts j).motiveId) (c.resultIndices ++ [cv])
    let hs := c.ihs.map fun h =>
      (h.ihId, bindRaw false h.args (apps (.free (sorts h.target).motiveId) (h.indices ++ [fx c h])))
    (c.minorId, bindRaw false (c.fields ++ hs) target)
  let m := ids.flatMap fun j => (sorts j).ctors.map (minor j)
  let pre := P ++ M ++ m
  let rule := fun (c : GenCtor H k) =>
    let hs := c.ihs.map fun h =>
      bindRaw true h.args (apps (.const (sorts h.target).recName recLevels)
        (vars pre ++ h.indices ++ [fx c h]))
    (c.name, c.fields.length, bindRaw true (pre ++ c.fields) (apps (.free c.minorId) (vars c.fields ++ hs)))
  ids.map fun j =>
    let s := sorts j
    { name := s.recName, universes := recNames, owner := s.family, nparams := P.length,
      nindices := s.indices.length, nmotives := k, nminors := m.length, k := kFlag,
      type := bindRaw false (pre ++ s.indices ++ [major j])
        (apps (.free s.motiveId) (vars s.indices ++ [.free s.majorId])),
      rules := s.ctors.map rule }

/-- A tree whose free locals are among `xs` and whose bound indices are below `d`. -/
def Scoped (xs : List H) (d : Nat) : BlockRaw H → Prop
  | .bound i => i < d
  | .free x => x ∈ xs
  | .app f a => Scoped xs d f ∧ Scoped xs d a
  | .pi a b | .lam a b => Scoped xs d a ∧ Scoped xs (d + 1) b
  | .letE t v b => Scoped xs d t ∧ Scoped xs d v ∧ Scoped xs (d + 1) b
  | .proj _ _ b => Scoped xs d b
  | .sort _ | .const _ _ | .natLit _ | .strLit _ => True

/-- Each binder's domain is scoped by `xs` and the earlier binders. -/
def BinderScope (xs : List H) : List (OpenBinder H) → Prop
  | List.nil => True
  | (x, t) :: bs => Scoped xs 0 t ∧ BinderScope (x :: xs) bs

/-- Every local the generator binds. -/
def genBinderIds {k : Nat} (P : List (OpenBinder H)) (s : Fin k → GenSort H k) : List H :=
  P.map Prod.fst ++ (List.finRange k).flatMap fun j =>
    (s j).indices.map Prod.fst ++ [(s j).majorId, (s j).motiveId] ++
    (s j).ctors.flatMap fun c => c.fields.map Prod.fst ++
      (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c.minorId]

/-- The generator's binder lists match the former arities and the recursive shape of each field. -/
def GenInputWF {k : Nat} (P : List (OpenBinder H)) (s : Fin k → GenSort H k)
    (arity : Fin k → Nat)
    (shape : (j : Fin k) → (c : Fin (s j).ctors.length) →
      Fin ((s j).ctors[c].fields.length) → Option Nat) : Prop :=
  let ps := P.map Prod.fst
  (genBinderIds P s).Nodup ∧ BinderScope List.nil P ∧ ∀ j,
    (s j).indices.length = arity j ∧ BinderScope ps (s j).indices ∧
    ∀ ci : Fin (s j).ctors.length,
      let c := (s j).ctors[ci]
      let fs := c.fields.map Prod.fst
      BinderScope ps c.fields ∧ c.resultIndices.length = arity j ∧
      (∀ e ∈ c.resultIndices, Scoped (ps ++ fs) 0 e) ∧
      c.ihs.map GenIH.field = (List.finRange c.fields.length).filter
        (fun f => (shape j ci f).isSome) ∧
      ∀ h ∈ c.ihs,
        let pfx := ps ++ fs.take h.field.val
        shape j ci h.field = some h.args.length ∧ BinderScope pfx h.args ∧
        h.indices.length = arity h.target ∧
        ∀ e ∈ h.indices, Scoped (pfx ++ h.args.map Prod.fst) 0 e

/-! ### Restoration of the private package -/

/-- The arguments of a spine are smaller than the tree. -/
theorem spine_args_lt : ∀ (e : BlockRaw H), ∀ x ∈ (spine e).2, sizeOf x < sizeOf e
  | .app f a, x, hx => by
    simp only [spine] at hx
    rcases List.mem_append.mp hx with h | h
    · have := spine_args_lt f x h
      simp only [BlockRaw.app.sizeOf_spec]; omega
    · simp only [List.mem_singleton] at h
      subst h; simp only [BlockRaw.app.sizeOf_spec]; omega
  | .bound _, _, hx | .free _, _, hx | .sort _, _, hx | .const _ _, _, hx | .lam _ _, _, hx
  | .pi _ _, _, hx | .letE _ _ _, _, hx | .proj _ _ _, _, hx | .natLit _, _, hx | .strLit _, _, hx => by
    simp [spine] at hx

variable [DecidableEq H]

/-- Substitute `vs` successively into the leading λ binders of `t`. -/
def instLams : BlockRaw H → List (BlockRaw H) → Option (BlockRaw H)
  | t, List.nil => some t
  | .lam _ body, v :: vs => instLams (substOne body v 0) vs
  | _, _ :: _ => none

/-- Restore private heads to their public forms on a maximal constant spine: a private recursor to
its public name at the spine's levels, a private former or constructor to its template over the
parameters `P` at the restored arguments, followed by the restored surplus arguments. Any other node
is rebuilt from its restored children. -/
def restoreExpr (P : List (OpenBinder H)) (template : H → Option (BlockRaw H)) (recName : H → Option H) :
    BlockRaw H → Option (BlockRaw H)
  | e =>
    let rebuild : Option (BlockRaw H) :=
      match _he : e with
      | .app f a =>
        (restoreExpr P template recName f).bind fun f' => (restoreExpr P template recName a).map (.app f')
      | .lam A b =>
        (restoreExpr P template recName A).bind fun A' => (restoreExpr P template recName b).map (.lam A')
      | .pi A b =>
        (restoreExpr P template recName A).bind fun A' => (restoreExpr P template recName b).map (.pi A')
      | .letE A v b =>
        (restoreExpr P template recName A).bind fun A' => (restoreExpr P template recName v).bind fun v' =>
          (restoreExpr P template recName b).map (.letE A' v')
      | .proj n i x => (restoreExpr P template recName x).map (.proj n i)
      | x => some x
    match hs : spine e with
    | (.const n us, args) =>
      let rargs := args.attach.mapM fun a =>
        have := spine_args_lt e a.1 (hs ▸ a.2)
        restoreExpr P template recName a.1
      match recName n, template n with
      | some n', _ => rargs.map (apps (.const n' us))
      | none, some t =>
        if P.length ≤ args.length then
          rargs.bind fun rs => (instLams (bindRaw true P t) (rs.take P.length)).map (apps · (rs.drop P.length))
        else none
      | none, none => rebuild
    | _ => rebuild
termination_by e => sizeOf e
decreasing_by all_goals (first | assumption | (subst _he; simp_wf; done) | (subst _he; simp_wf; omega))

/-- Open successive Π or λ bodies at the given locals. -/
def openBinders : BlockRaw H → List (BlockRaw H) → Option (BlockRaw H)
  | t, List.nil => some t
  | .pi _ body, v :: vs => openBinders (substOne body v 0) vs
  | .lam _ body, v :: vs => openBinders (substOne body v 0) vs
  | _, _ :: _ => none

/-- Restore a type or right-hand side below its parameter binders, closing them again with the
initial binder kind. -/
def restoreBinders (P : List (OpenBinder H)) (template : H → Option (BlockRaw H)) (recName : H → Option H)
    (e : BlockRaw H) : Option (BlockRaw H) :=
  let lambda := match e with
    | .lam _ _ => true
    | _ => false
  (openBinders e (vars P)).bind fun body =>
    (restoreExpr P template recName body).map (bindRaw lambda P)

/-- Restoration of the generated package: types and right-hand sides below the parameters, private
recursor names, owners and rule labels to their public ones. The identity on an empty registry. -/
def RestoreViews (registryEmpty : Bool) (P : List (OpenBinder H)) (template : H → Option (BlockRaw H))
    (recName ownerName ctorLabel : H → Option H) (G : GeneratedPackage H) : Option (GeneratedPackage H) :=
  if registryEmpty then some G else
  G.mapM fun m =>
    (restoreBinders P template recName m.type).bind fun ty =>
      (m.rules.mapM fun r =>
        (restoreBinders P template recName r.2.2).map fun rhs => ((ctorLabel r.1).getD r.1, r.2.1, rhs)).map
        fun rules =>
          { m with name := (recName m.name).getD m.name, owner := (ownerName m.owner).getD m.owner,
                   type := ty, rules := rules }

/-- The installed rows after the formers and public constructors are the package, in order. -/
def InstalledPackage (index : H → Nat) (q : RecordView H) (p totalCtors : Nat) (G : GeneratedPackage H) :
    Prop :=
  q.rows.length = p + totalCtors + G.length ∧
  ∀ j : Fin G.length, ∃ d, q.rows[p + totalCtors + j.val]? = some ((G[j]).name, d) ∧
    d.params = (G[j]).universes ∧ d.unsafeFlag = false ∧ d.partialFlag = false ∧
    TreeAt index q.after d.ty (G[j]).type ∧
    ∃ rules, d.kind = .recursor (G[j]).nparams (G[j]).nindices (G[j]).nmotives (G[j]).nminors rules
        (G[j]).k (G[j]).owner ∧
      List.Forall₂ (fun (r : RuleView H) (g : H × Nat × BlockRaw H) =>
        r.ctor = g.1 ∧ r.nfields = g.2.1 ∧ TreeAt index q.after r.rhs g.2.2) rules (G[j]).rules

end Leap.SessionTheory
