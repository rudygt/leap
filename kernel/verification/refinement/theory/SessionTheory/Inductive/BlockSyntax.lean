module

public import SessionTheory.Inductive.Generate
public import SessionTheory.Inductive.Presentation

@[expose] public section

/-!
# The syntax of a checked inductive block

`BlockSyntax` collects the syntactic data a successful, safe block check supplies: the shared universe
vectors and elimination choice, the prior container catalogue and the enriched FIFO run of nested
discovery with its private names, the expanded member dimensions, the located former types and
constructor roots with their opened fields and walks, the generator input and output, and the
restored package with its installed rows.
-/

namespace Leap.SessionTheory

open Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- A located tree: a handle and its open tree in the cells. -/
def Located (C : Cells H) := Σ e : H, {t : BlockRaw H // TreeAt index C e t}

/-- The level handles read as the parameters named by `names`. -/
def LevelsRead (C : Cells H) (levels names : List H) : Prop :=
  List.Forall₂ (fun l u => C.level (index l) = some (.param u)) levels names

/-- The number of members of an expanded block. -/
abbrev memberCount {H : Type} (types : List (SubmittedFormer H)) (registry : List (AuxEntryAt SessionHead Placement)) : Nat :=
  types.length + registry.length

/-- The syntax of the universes, nested discovery and member dimensions of a block. -/
structure BlockSyntaxCore (h : Cut H) (q : RecordView H) (np : Nat) (types : List (SubmittedFormer H)) where
  /-- The common ordered universe parameters of every signature. -/
  universes : List H
  universes_eq : ∀ t ∈ types, t.sig.params = universes
  universes_nodup : universes.Nodup
  /-- The block levels read as those parameters in the return cells. -/
  blockLevels : List H
  blockLevels_read : LevelsRead index q.after blockLevels universes
  /-- The recursor universes: the block's, with the fresh elimination parameter prefixed exactly for
  unrestricted elimination, and their levels. -/
  onlyProp : Bool
  recUniverses : List H
  recLevels : List H
  elim : H
  /-- The decoded universe names, distinct. -/
  universeNames : List Lean.Name
  universeNames_dec : List.Forall₂ (NameDenotes index q.before.key) universes universeNames
  universeNames_nodup : universeNames.Nodup
  recUniverses_eq : if onlyProp then recUniverses = universes else
    ∃ u nm, recUniverses = u :: universes ∧ NameDenotes index q.after.key u nm ∧ nm ∉ universeNames
  recLevels_read : LevelsRead index q.after recLevels recUniverses
  elim_read : if onlyProp then q.after.level (index elim) = some .zero
    else ∃ u, recUniverses.head? = some u ∧ q.after.level (index elim) = some (.param u)
  kFlag : Bool
  /-- The decoded primary names, block universe trees and submitted constructor bodies below the
  parameters. -/
  primaryNames : List Lean.Name
  primaryNames_dec : List.Forall₂ (NameDenotes index q.before.key) (types.map (·.sig.name)) primaryNames
  lsB : List RawUniv
  lsB_dec : lsB = universeNames.map .param
  seeds : List (List (DExpr SessionHead))
  seeds_dec : List.Forall₂ (fun (t : SubmittedFormer H) (item : List (DExpr SessionHead)) =>
    List.Forall₂ (fun (c : SubmittedCtor H) body => ∃ d,
      DExprDenotes index (sessionHead index q.before) q.before c.sig.ty d ∧ d.peelPis np = some body)
      t.constructors item) types seeds
  /-- The prior containers, the registry and the expanded constructor bodies of the block's discovery
  run, and the actual fresh spelling of each private family. -/
  containers : SessionHead → Option (ContainerAt SessionHead Placement)
  registry : List (AuxEntryAt SessionHead Placement)
  outss : List (List (DExpr SessionHead))
  queueRun : ReplaceQueueAt containers (primaryNames.map .name) SessionHead.priv sessionLitSupport np lsB List.nil
    seeds outss registry
  members : outss.length = memberCount types registry
  priv : Nat → Lean.Name
  priv_inj : ∀ a b, a < registry.length → b < registry.length → priv a = priv b → a = b
  priv_fresh : ∀ a, a < registry.length → priv a ∉ primaryNames ∧ atName (h.named index) (priv a) = none

namespace BlockSyntaxCore

variable {index} {h : Cut H} {q : RecordView H} {np : Nat} {types : List (SubmittedFormer H)}
  (S : BlockSyntaxCore index h q np types)

/-- The block's discovery run. -/
def run : DiscoveryAt SessionHead Placement := ⟨S.primaryNames.map .name, S.containers, S.seeds, S.registry, S.outss⟩

/-- The constructor count of an expanded member. -/
def nctors (j : Fin (memberCount types S.registry)) : Nat :=
  (S.outss[j.val]'(by rw [S.members]; exact j.isLt)).length

end BlockSyntaxCore


/-! ### Opened constructors and their field walks -/

/-- An occurrence test on open trees: a constant or projection owner whose name is active, or a
literal whose supporting names include an active one. -/
def blockMentions (decode : H → Option Lean.Name) (active natSupport strSupport : List Lean.Name) :
    BlockRaw H → Bool
  | .const n _ => match decode n with
    | some nm => active.contains nm
    | none => false
  | .proj o _ x => (match decode o with
    | some nm => active.contains nm
    | none => false) || blockMentions decode active natSupport strSupport x
  | .natLit _ => natSupport.any active.contains
  | .strLit _ => strSupport.any active.contains
  | .app f a => blockMentions decode active natSupport strSupport f ||
      blockMentions decode active natSupport strSupport a
  | .lam A b | .pi A b => blockMentions decode active natSupport strSupport A ||
      blockMentions decode active natSupport strSupport b
  | .letE A v b => blockMentions decode active natSupport strSupport A ||
      blockMentions decode active natSupport strSupport v || blockMentions decode active natSupport strSupport b
  | _ => false

/-- The free local `x` occurs in the tree. -/
def freeIn [DecidableEq H] (x : H) : BlockRaw H → Bool
  | .free y => decide (y = x)
  | .app f a => freeIn x f || freeIn x a
  | .lam A b | .pi A b => freeIn x A || freeIn x b
  | .letE A v b => freeIn x A || freeIn x v || freeIn x b
  | .proj _ _ b => freeIn x b
  | _ => false

/-- The exit a walk reaches: an ordinary tail, or the active member at the shared levels applied to the
parameter locals and its full index arity. -/
def ExitAt [DecidableEq H] (decode : H → Option Lean.Name) (memberName : Nat → Lean.Name) (levels : List H)
    (P : List (OpenBinder H)) (arity : Nat → Nat) (Clean : BlockRaw H → Prop) {p : Nat}
    {r : List (AuxEntryAt SessionHead Placement)} : FieldExit H p r → BlockRaw H → Prop
  | .ordinary, z => Clean z
  | .recursive t indices, z =>
    let tn := match t with
      | .inl s => s.val
      | .inr a => p + a.val
    ∃ n, decode n = some (memberName tn) ∧ spine z = (.const n levels, vars P ++ indices) ∧
      indices.length = arity tn ∧ ∀ i ∈ indices, Clean i


/-- The predecessor row a name handle resolves to at the submission cells. -/
noncomputable def priorRow (h : Cut H) (C : Cells H) (n : H) : Option (RowView H) :=
  ((h.rows index).find? fun r => decodeName index C n = some r.name).map (·.row)

/-- The canonical gadget slots: `unary` recognizes the resolved `outParam` and `semiOutParam` slots and
`binary` the `optParam` and `autoParam` slots, each retained only when its row is a safe total definition
with one universe parameter `p` whose value is `λ (Sort p), #0` (unary) or `λ (Sort p), λ A, #1`
(binary). -/
def GadgetSlots (h : Cut H) (C : Cells H) (unary binary : H → Bool) : Prop :=
  (∀ n, unary n = true ↔ (decodeName index C n = some `outParam ∨ decodeName index C n = some `semiOutParam) ∧
    ∃ d v hints p l, priorRow index h C n = some d ∧ d.Safe ∧ d.params = [p] ∧ d.kind = .definition v hints ∧
      C.level (index l) = some (.param p) ∧ TreeAt index C v (.lam (.sort l) (.bound 0))) ∧
  (∀ n, binary n = true ↔ (decodeName index C n = some `optParam ∨ decodeName index C n = some `autoParam) ∧
    ∃ d v hints p l A, priorRow index h C n = some d ∧ d.Safe ∧ d.params = [p] ∧ d.kind = .definition v hints ∧
      C.level (index l) = some (.param p) ∧ TreeAt index C v (.lam (.sort l) (.lam A (.bound 1))))

/-- An expanded constructor opened at the parameter locals: its literal field binders with their
written domains and unannotations, and its terminal member spine at the shared levels and the
parameter variables. -/
def OpenedCtor [DecidableEq H] (root : BlockRaw H) (P params : List (OpenBinder H)) (unary binary : H → Bool)
    (fields : List (OpenBinder H)) (unannotated : List (BlockRaw H)) (ret : BlockRaw H) : Prop :=
  params.map Prod.fst = P.map Prod.fst ∧
  root = bindRaw false params (bindRaw false fields ret) ∧ unannotated.length = fields.length ∧
    ∀ (g : Fin fields.length) (hu : g.val < unannotated.length),
      Unannotates unary binary (fields[g]).2 unannotated[g.val]

/-- A field's walk from its written domain to its exit, with the active-family and earlier-recursive
independence tests, the exit's validity, and fresh argument locals scoped by the surrounding context. -/
def FieldWalkAt [DecidableEq H] (h : Cut H) (C : Cells H) (unary binary : H → Bool) (active : List Lean.Name)
    (memberName : Nat → Lean.Name) (levels : List H) (P : List (OpenBinder H)) (arity : Nat → Nat)
    (earlier : List H) (recIds : List H) {p : Nat} {r : List (AuxEntryAt SessionHead Placement)}
    (dom : BlockRaw H) (args : List (OpenBinder H)) (z : BlockRaw H) (exit : FieldExit H p r) : Prop :=
  let Avoid := fun x => blockMentions (decodeName index C) active natLiteralNames stringLiteralNames x = false
  let Indep := fun x => ∀ y ∈ recIds, freeIn y x = false
  ∃ e e', FieldWalk index C (priorRow index h C) Avoid Indep unary binary e dom args e' z ∧
    ExitAt (decodeName index C) memberName levels P arity (fun x => Avoid x ∧ Indep x) exit z ∧
    (P.map Prod.fst ++ earlier ++ args.map Prod.fst).Nodup ∧
    BinderScope (P.map Prod.fst ++ earlier) args


/-- A type's telescope opened by head exposures and Π binders at the given locals, ending at a
non-exposable tree. -/
inductive TeleOpens [DecidableEq H] (C : Cells H) (rows : H → Option (RowView H)) :
    BlockRaw H → List (OpenBinder H) → BlockRaw H → Prop where
  | done {x} : TeleOpens C rows x List.nil x
  | expose {x y bs z} : ExposeStep index C rows x y → TeleOpens C rows y bs z → TeleOpens C rows x bs z
  | peel {A B i bs z} : TeleOpens C rows (substOne B (.free i) 0) bs z →
      TeleOpens C rows (.pi A B) ((i, A) :: bs) z

/-- The recursive shape of a field: its terminal spine closed over the parameters, the preceding
fields and the argument binders. -/
def recShape [DecidableEq H] (P earlier args : List (OpenBinder H)) (head : BlockRaw H)
    (indices : List (BlockRaw H)) : BlockRaw H :=
  bindRaw false (P ++ earlier ++ args) (apps head (vars P ++ indices))

/-- A generated constructor is the expanded root opened at the generator parameters, with unannotated
field domains, its return indices, and one induction hypothesis per recursive field in written order
whose target, argument domains and indices reopen that field's recursive shape at the generator's
parameters and preceding fields. -/
def GenCtorOf [DecidableEq H] (unary binary : H → Bool) (genP : List (OpenBinder H)) (root : BlockRaw H)
    (memberHead : Nat → Option (BlockRaw H)) {p : Nat} {r : List (AuxEntryAt SessionHead Placement)} {k : Nat}
    (exits : List (FieldExit H p r)) (shapes : List (Option (BlockRaw H))) (j : Nat) (gc : GenCtor H k) : Prop :=
  (∃ own written ret, own.map Prod.fst = genP.map Prod.fst ∧ root = bindRaw false own (bindRaw false written ret) ∧
    List.Forall₂ (fun w f => w.1 = f.1 ∧ Unannotates unary binary w.2 f.2) written gc.fields ∧
    ∃ hd, memberHead j = some hd ∧ spine ret = (hd, vars genP ++ gc.resultIndices)) ∧
  exits.length = gc.fields.length ∧ shapes.length = gc.fields.length ∧
  gc.ihs.map (fun ih => ih.field.val) = (List.range gc.fields.length).filter (fun g =>
    match exits[g]? with
    | some (.recursive _ _) => true
    | _ => false) ∧
  ∀ ih ∈ gc.ihs, ∃ t indices shape, exits[ih.field.val]? = some (.recursive t indices) ∧
    ih.target.val = (match t with
      | .inl s => s.val
      | .inr a => p + a.val) ∧
    shapes[ih.field.val]? = some (some shape) ∧
    ∃ hd, memberHead ih.target.val = some hd ∧
      openPis shape (vars genP ++ vars (gc.fields.take ih.field.val)) =
        some (bindRaw false ih.args (apps hd (vars genP ++ ih.indices)))


/-- A generated sort: the family named by its member, its index binders opened from the former type
after the generator parameters, and its generated constructors. -/
def GenSortOf [DecidableEq H] (C : Cells H) (rows : H → Option (RowView H)) (genP : List (OpenBinder H))
    (formerTree : BlockRaw H) (famName : Lean.Name) {k : Nat} (s : GenSort H k) : Prop :=
  decodeName index C s.family = some famName ∧
    ∃ l, TeleOpens index C rows formerTree (genP ++ s.indices) (.sort l)

/-- An open tree decodes, at the locals `xs` read as the innermost-last bound variables above
`depth` binders, to a decoded tree, reading declaration heads by `hd`. -/
inductive OpenDecodes [DecidableEq H] (C : Cells H) (hd : H → SessionHead → Prop) (xs : List H) :
    Nat → BlockRaw H → DExpr SessionHead → Prop where
  | bound {d i} : OpenDecodes C hd xs d (.bound i) (.bound i)
  | free {d x i} : xs.idxOf? x = some i → OpenDecodes C hd xs d (.free x) (.bound (d + (xs.length - 1 - i)))
  | sort {d l u} : RawUnivTreeDenotes index C l u → OpenDecodes C hd xs d (.sort l) (.sort u)
  | const {d n us x rus} : hd n x → List.Forall₂ (RawUnivTreeDenotes index C) us rus →
      OpenDecodes C hd xs d (.const n us) (.const x rus)
  | app {d f a rf ra} : OpenDecodes C hd xs d f rf → OpenDecodes C hd xs d a ra →
      OpenDecodes C hd xs d (.app f a) (.app rf ra)
  | lam {d A b rA rb} : OpenDecodes C hd xs d A rA → OpenDecodes C hd xs (d + 1) b rb →
      OpenDecodes C hd xs d (.lam A b) (.lam rA rb)
  | pi {d A b rA rb} : OpenDecodes C hd xs d A rA → OpenDecodes C hd xs (d + 1) b rb →
      OpenDecodes C hd xs d (.pi A b) (.pi rA rb)
  | letE {d A v b rA rv rb} : OpenDecodes C hd xs d A rA → OpenDecodes C hd xs d v rv →
      OpenDecodes C hd xs (d + 1) b rb → OpenDecodes C hd xs d (.letE A v b) (.letE rA rv rb)
  | proj {d o i x y rx} : hd o y → OpenDecodes C hd xs d x rx →
      OpenDecodes C hd xs d (.proj o i x) (.proj y i rx)
  | natLit {d n} : OpenDecodes C hd xs d (.natLit n) (.natLit n)
  | strLit {d t} : OpenDecodes C hd xs d (.strLit t) (.strLit t)

/-- The head of a name slot of the block's arena: the private family of an allocation ordinal below
`nAux` when its name is that ordinal's fresh spelling, and otherwise its structural name. -/
def sessionPrivHead (C : Cells H) (priv : Nat → Lean.Name) (nAux : Nat) (n : H) (x : SessionHead) : Prop :=
  ∃ nm, NameDenotes index C.key n nm ∧
    ((∃ a, a < nAux ∧ priv a = nm ∧ x = .priv a) ∨ ((∀ a, a < nAux → priv a ≠ nm) ∧ x = .name nm))

/-- The public name at a placement among the named rows. -/
def nameAt (named : List NamedPlacement) (o : Placement) : Option Lean.Name :=
  (named.find? fun r => decide (r.occurrence = o)).map (·.name)

/-- The restoration maps of the registry. Private family `a` (slot `privFam a`, named `priv a`) has as
template the saved public container application: the container at the key's occurrence, at the key's
levels and abstracted parameters over the parameter locals, and as owner that container. A private
constructor, named by the old constructor with the container's prefix replaced by `priv a`, has as
template the old constructor at the same levels and parameters, and as label the old constructor.
Private recursor `privRec a` maps to the public recursor `pubRec a`. Nothing else is mapped. -/
def RestoreMapsOK [DecidableEq H] (C : Cells H) (h : Cut H) (P : List (OpenBinder H))
    (registry : List (AuxEntryAt SessionHead Placement)) (priv : Nat → Lean.Name)
    (privFam privRec pubRec : Fin registry.length → H)
    (template : H → Option (BlockRaw H)) (recName ownerName ctorLabel : H → Option H) : Prop :=
  let ps := P.map Prod.fst
  let named := h.named index
  let hd := sessionPrivHead index C priv registry.length
  (∀ a, decodeName index C (privFam a) = some (priv a.val) ∧
    ∃ t cname ch, template (privFam a) = some t ∧
      nameAt named (registry[a]).key.containerOcc = some cname ∧
      OpenDecodes index C hd ps 0 t
        ((registry[a]).key.abstractedParams.foldl .app (.const (.name cname) (registry[a]).key.rawLevels)) ∧
      ownerName (privFam a) = some ch ∧ decodeName index C ch = some cname) ∧
  (∀ a, recName (privRec a) = some (pubRec a)) ∧
  (∀ a : Fin registry.length, ∃ pr cname ctors, pr ∈ h.rows index ∧
    pr.occ = (registry[a]).key.containerOcc ∧ nameAt named (registry[a]).key.containerOcc = some cname ∧
    (∃ np' ni rec refl nst all res il, pr.row.kind = .former np' ni ctors rec refl nst all res il) ∧
    ∀ k : Fin ctors.length, ∃ cn n t ch, NameDenotes index pr.cells.key (ctors[k]) cn ∧
      cname.isPrefixOf cn ∧ decodeName index C n = some (cn.replacePrefix cname (priv a.val)) ∧
      template n = some t ∧
      OpenDecodes index C hd ps 0 t
        ((registry[a]).key.abstractedParams.foldl .app (.const (.name cn) (registry[a]).key.rawLevels)) ∧
      ctorLabel n = some ch ∧ decodeName index C ch = some cn) ∧
  (∀ n t, template n = some t → (∃ a, n = privFam a) ∨
    ∃ a : Fin registry.length, ∃ cname cn ch, nameAt named (registry[a]).key.containerOcc = some cname ∧
      cname.isPrefixOf cn ∧ decodeName index C n = some (cn.replacePrefix cname (priv a.val)) ∧
      ctorLabel n = some ch ∧ decodeName index C ch = some cn ∧
      OpenDecodes index C hd ps 0 t
        ((registry[a]).key.abstractedParams.foldl .app (.const (.name cn) (registry[a]).key.rawLevels))) ∧
  (∀ n n', recName n = some n' → ∃ a, n = privRec a ∧ n' = pubRec a) ∧
  (∀ n n', ownerName n = some n' → ∃ a, n = privFam a) ∧
  (∀ n n', ctorLabel n = some n' → (template n).isSome ∧ ∀ a, n ≠ privFam a)


/-- The installed prefix rows: the formers, then the constructors in family-major order, each with its
submitted name, universe list and type, the installed kind and false unsafe and partial bits. -/
def PrefixRows (q : RecordView H) (np : Nat) (types : List (SubmittedFormer H)) (recursive reflexive : Bool)
    (nested : Nat) (resultLevel : H) (indexLevels : List H) : Prop :=
  let ctors := types.flatMap fun t => t.constructors.map fun c => (t, c)
  (∀ s : Fin types.length, ∃ d il, q.rows[s.val]? = some ((types[s]).sig.name, d) ∧
    d.toSignatureView = (types[s]).sig ∧ d.unsafeFlag = false ∧ d.partialFlag = false ∧
    indexLevels[s.val]? = some il ∧
    d.kind = .former np (types[s]).indices ((types[s]).constructors.map (·.sig.name)) recursive reflexive
      nested (types.map (·.sig.name)) resultLevel il) ∧
  ∀ i : Fin ctors.length, ∃ d, q.rows[types.length + i.val]? = some ((ctors[i]).2.sig.name, d) ∧
    d.toSignatureView = (ctors[i]).2.sig ∧ d.unsafeFlag = false ∧ d.partialFlag = false ∧
    d.kind = .ctor (ctors[i]).1.sig.name np (ctors[i]).2.fields

/-- The constructor count of member `j` in the expanded bodies. -/
def ctorsOf (outss : List (List (DExpr SessionHead))) (j : Nat) : Nat := ((outss[j]?).getD List.nil).length


/-- The slots of the fields before `g` whose walks end in a recursive exit. -/
def recIdsBefore {p : Nat} {r : List (AuxEntryAt SessionHead Placement)} (fields : List (OpenBinder H))
    (exits : Fin fields.length → FieldExit H p r) (g : Nat) : List H :=
  (List.finRange fields.length).filterMap fun f =>
    if f.val < g then match exits f with
      | .recursive _ _ => some (fields[f]).1
      | .ordinary => none
    else none

/-- The member number of an exit target. -/
def FieldExit.targetNum {p : Nat} {r : List (AuxEntryAt SessionHead Placement)} : FieldExit H p r → Option Nat
  | .ordinary => none
  | .recursive (.inl s) _ => some s.val
  | .recursive (.inr a) _ => some (p + a.val)

/-- The family slot of expanded member `t`: the submitted former name of a primary member, the
private family slot of an auxiliary one. -/
def memberSlot {r : Nat} (types : List (SubmittedFormer H)) (privFam : Fin r → H) (t : Nat) : Option H :=
  if ht : t < types.length then some (types[t]).sig.name
  else if ha : t - types.length < r then some (privFam ⟨t - types.length, ha⟩) else none

/-- The syntax of a checked inductive block. -/
structure BlockSyntax [DecidableEq H] (h : Cut H) (q : RecordView H) (np : Nat) (types : List (SubmittedFormer H))
    extends BlockSyntaxCore index h q np types where
  /-- The private family and recursor slots and the public auxiliary recursor slots. -/
  privFam : Fin registry.length → H
  privRec : Fin registry.length → H
  pubRec : Fin registry.length → H
  /-- The index arity of each expanded member. -/
  arity : Nat → Nat
  arity_primary : ∀ s : Fin types.length, arity s.val = (types[s]).indices
  /-- Located former types and constructor roots. -/
  former : Fin (memberCount types registry) → Located index q.after
  former_primary : ∀ s : Fin types.length, (former (Fin.castAdd registry.length s)).1 = (types[s]).sig.ty
  pubRoot : (s : Fin types.length) → Fin (types[s]).constructors.length → Located index q.before
  pubRoot_eq : ∀ s c, (pubRoot s c).1 = ((types[s]).constructors[c]).sig.ty
  expandedRoot : (j : Fin (memberCount types registry)) → Fin (ctorsOf outss j.val) → Located index q.after
  /-- An expanded root is the submitted root on an empty registry, and otherwise the FIFO body of its
  work item reclosed at the parameters. -/
  expandedRoot_link : ∀ j c,
    (registry = List.nil → ((types[j.val]?).bind (·.constructors[c.val]?)).map (·.sig.ty) =
      some (expandedRoot j c).1) ∧
    (registry ≠ List.nil → ∃ r body,
      OpenDecodes index q.after (sessionPrivHead index q.after priv registry.length) List.nil 0
        (expandedRoot j c).2.1 r ∧
      r.peelPis np = some body ∧ (outss[j.val]?).bind (·[c.val]?) = some body)
  /-- The shared parameter locals and the canonical gadget slots. -/
  P : List (OpenBinder H)
  P_length : P.length = np
  /-- Each public constructor opened at the shared parameter locals with its own parameter domains. -/
  pubParams : (s : Fin types.length) → Fin (types[s]).constructors.length → List (OpenBinder H)
  pubParams_ids : ∀ s c, (pubParams s c).map Prod.fst = P.map Prod.fst
  pubFields : (s : Fin types.length) → Fin (types[s]).constructors.length → List (OpenBinder H)
  pubRet : (s : Fin types.length) → Fin (types[s]).constructors.length → BlockRaw H
  pubOpened : ∀ s c, (pubRoot s c).2.1 = bindRaw false (pubParams s c) (bindRaw false (pubFields s c) (pubRet s c))
  pubFields_fresh : ∀ s c, (P.map Prod.fst ++ (pubFields s c).map Prod.fst).Nodup
  unary : H → Bool
  binary : H → Bool
  gadgets : GadgetSlots index h q.before unary binary
  /-- Each expanded constructor opened at the parameters: fields, unannotations and terminal spine. -/
  fields : (j : Fin (memberCount types registry)) → Fin (ctorsOf outss j.val) → List (OpenBinder H)
  unannotated : (j : Fin (memberCount types registry)) → Fin (ctorsOf outss j.val) → List (BlockRaw H)
  ret : (j : Fin (memberCount types registry)) → Fin (ctorsOf outss j.val) → BlockRaw H
  ctorParams : (j : Fin (memberCount types registry)) → Fin (ctorsOf outss j.val) → List (OpenBinder H)
  opened : ∀ j c, OpenedCtor (expandedRoot j c).2.1 P (ctorParams j c) unary binary (fields j c) (unannotated j c)
    (ret j c)
  /-- The walk of every field, with its argument binders and exit. -/
  exits : (j : Fin (memberCount types registry)) → (c : Fin (ctorsOf outss j.val)) →
    Fin (fields j c).length → FieldExit H types.length registry
  args : (j : Fin (memberCount types registry)) → (c : Fin (ctorsOf outss j.val)) →
    Fin (fields j c).length → List (OpenBinder H)
  tails : (j : Fin (memberCount types registry)) → (c : Fin (ctorsOf outss j.val)) →
    Fin (fields j c).length → BlockRaw H
  walks : ∀ j c g,
    let active := primaryNames ++ List.ofFn (fun a : Fin registry.length => priv a.val)
    FieldWalkAt index h q.after unary binary active (fun t => active[t]?.getD .anonymous) blockLevels P arity
      (((fields j c).take g.val).map Prod.fst) (recIdsBefore (fields j c) (exits j c) g.val)
      ((fields j c)[g]).2 (args j c g) (tails j c g) (exits j c g)
  /-- Each terminal spine is the member's family at the shared levels applied to the parameters and
  its full index arity, every index avoiding the active members and all recursive fields. -/
  ret_spine : ∀ j c,
    let active := primaryNames ++ List.ofFn (fun a : Fin registry.length => priv a.val)
    ∃ n idx, memberSlot types privFam j.val = some n ∧
      spine (ret j c) = (.const n blockLevels, vars P ++ idx) ∧ idx.length = arity j.val ∧
      ∀ i ∈ idx, blockMentions (decodeName index q.after) active natLiteralNames stringLiteralNames i = false ∧
        ∀ y ∈ recIdsBefore (fields j c) (exits j c) (fields j c).length, freeIn y i = false
  /-- The installed metadata of the primary formers. -/
  recursive : Bool
  reflexive : Bool
  resultLevel : H
  indexLevels : List H
  prefixRows : PrefixRows q np types recursive reflexive registry.length resultLevel indexLevels
  notRecursive : recursive = false → registry = List.nil ∧ ∀ j c g, exits j c g = .ordinary
  /-- The k-like test: one expanded member at result level zero with one constructor without fields. -/
  kFlag_eq : kFlag = true ↔ memberCount types registry = 1 ∧
    (∃ v, LvlEvalV index q.after resultLevel v ∧ ∀ φ, v φ = 0) ∧
    ∃ (j : Fin (memberCount types registry)) (c : Fin (ctorsOf outss j.val)),
      ctorsOf outss j.val = 1 ∧ fields j c = List.nil
  /-- The generator input, its output restored, and the installed package. -/
  genP : List (OpenBinder H)
  genSorts : Fin (memberCount types registry) → GenSort H (memberCount types registry)
  genSortsOK : ∀ j,
    let active := primaryNames ++ List.ofFn (fun a : Fin registry.length => priv a.val)
    let slot := memberSlot types privFam
    GenSortOf index q.after (priorRow index h q.before) genP (former j).2.1 (active[j.val]?.getD .anonymous)
        (genSorts j) ∧
      (genSorts j).ctors.length = ctorsOf outss j.val ∧
      ∀ (c : Fin (ctorsOf outss j.val)) (gc : GenCtor H (memberCount types registry)),
        (genSorts j).ctors[c.val]? = some gc →
        GenCtorOf unary binary genP (expandedRoot j c).2.1 (fun t => (slot t).map (.const · blockLevels))
          (List.ofFn (exits j c))
          (List.ofFn fun g => match exits j c g with
            | .recursive t indices => ((FieldExit.recursive t indices).targetNum.bind slot).map fun n =>
                recShape P ((fields j c).take g.val) (args j c g) (.const n blockLevels) indices
            | .ordinary => none)
          j.val gc
  genWF : GenInputWF genP genSorts (fun j => arity j.val) fun j c g =>
    if hc : c.val < ctorsOf outss j.val then
      if hg : g.val < (fields j ⟨c.val, hc⟩).length then
        match exits j ⟨c.val, hc⟩ ⟨g.val, hg⟩ with
        | .recursive _ _ => some (args j ⟨c.val, hc⟩ ⟨g.val, hg⟩).length
        | .ordinary => none
      else none
    else none
  template : H → Option (BlockRaw H)
  recName : H → Option H
  ownerName : H → Option H
  ctorLabel : H → Option H
  restoreMaps : RestoreMapsOK index q.after h P registry priv privFam privRec pubRec template recName
    ownerName ctorLabel
  privRec_gen : ∀ a : Fin registry.length,
    privRec a = (genSorts ⟨types.length + a.val, by simp [memberCount]⟩).recName
  pubRec_row : ∀ a : Fin registry.length,
    (q.rows[types.length + ctorCount types + types.length + a.val]?).map Prod.fst = some (pubRec a)
  restored : GeneratedPackage H
  restoredEq : RestoreViews registry.isEmpty genP template recName ownerName ctorLabel
    (GenerateViews genP genSorts blockLevels recLevels recUniverses elim kFlag) = some restored
  installed : InstalledPackage index q types.length (ctorCount types) restored


/-- The fields before `g` whose local occurs in the domain of `g`. -/
def directSupport [DecidableEq H] (fields : List (OpenBinder H)) (g : Nat) : List Nat :=
  (List.range g).filter fun j => match fields[j]?, fields[g]? with
    | some (x, _), some (_, dom) => freeIn x dom
    | _, _ => false

theorem mem_directSupport [DecidableEq H] {fields : List (OpenBinder H)} {g j : Nat} (h : j ∈ directSupport fields g) :
    j < g := by
  unfold directSupport at h
  exact List.mem_range.mp (List.mem_of_mem_filter h)

/-- The strict transitive support of field `g`, in increasing order. -/
def supportOf [DecidableEq H] (fields : List (OpenBinder H)) : Nat → List Nat
  | g => ((directSupport fields g).attach.flatMap fun ⟨j, hj⟩ =>
      have := mem_directSupport hj
      j :: supportOf fields j).dedup.mergeSort (· ≤ ·)
termination_by g => g


/-- A primary member has as many expanded constructors as submitted ones. -/
theorem BlockSyntaxCore.ctorsOf_primary {h : Cut H} {q : RecordView H} {np : Nat}
    {types : List (SubmittedFormer H)} (S : BlockSyntaxCore index h q np types) (s : Fin types.length) :
    ctorsOf S.outss s.val = (types[s]).constructors.length := by
  have hlen := S.seeds_dec.length_eq
  obtain ⟨outs, ho, hl⟩ := S.queueRun.lengths s.val (by omega)
  unfold ctorsOf
  rw [ho, Option.getD_some, hl]
  exact ((List.forall₂_iff_get.mp S.seeds_dec).2 s.val s.isLt (by omega)).length_eq.symm

end Leap.SessionTheory
