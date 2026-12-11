module

public import ModuleTheory.Coupling
public import ModuleTheory.Discovery
public import ModuleTheory.PresentationTransport
public import SessionTheory.Inductive.StepC

/-! # The common block correspondence at fixed module captures -/

@[expose] public section

namespace Leap.ModuleTheory

open Leap.EndStatement Leap.SessionTheory

/-- Look up a block read at the occurrence and stage recorded in the history. -/
noncomputable def blockCapture (C : CaptureData Nat) (cut : ModuleCut Nat)
    (block : Placement) (site : ModuleBlockSite) : Capture Nat :=
  let loc := (C.blockSites block).read site
  capAt id C cut loc.1 loc.2

def ResolvedHead.ofSlot : Placement ⊕ Nat → ResolvedHead
  | .inl o => .occurrence o
  | .inr a => .privateFamily a

/-- The allocated private family, when a read's actual slot has that role. -/
def privateFamilyAt (sites : ModuleBlockSites Nat) (site : ModuleBlockSite) (slot : Nat) : Option Nat :=
  match sites.roleSlot site slot with
  | some (.inr ordinal) => some ordinal
  | _ => none

/-- Private allocation slots have block-local labels. Public operands use the
route at their read site. -/
noncomputable def blockHeadAt (C : CaptureData Nat) (cut : ModuleCut Nat)
    (block : Placement) (site : ModuleBlockSite) (slot : Nat) : Option ResolvedHead :=
  match privateFamilyAt (C.blockSites block) site slot with
  | some ordinal => some (.privateFamily ordinal)
  | none => (resolveAt (blockCapture C cut block site) slot).map ResolvedHead.occurrence

theorem blockHeadAt_placed {C : CaptureData Nat} {s t : ModuleCut Nat} {src dst : Placement}
    {readSrc readDst : ModuleBlockSite} {sourceSlot targetSlot : Nat} {φ : Placement → Placement}
    {head : ResolvedHead}
    (privateRole : privateFamilyAt (C.blockSites dst) readDst targetSlot =
      privateFamilyAt (C.blockSites src) readSrc sourceSlot)
    (resolve : ∀ o, resolveAt (blockCapture C s src readSrc) sourceSlot = some o →
      resolveAt (blockCapture C t dst readDst) targetSlot = some (φ o))
    (read : blockHeadAt C s src readSrc sourceSlot = some head) :
    blockHeadAt C t dst readDst targetSlot = some (head.map φ) := by
  unfold blockHeadAt at read ⊢
  rw [privateRole]
  split at read
  · cases Option.some.inj read
    rfl
  · obtain ⟨occ, atSource, rfl⟩ := Option.map_eq_some_iff.mp read
    rw [resolve occ atSource]
    rfl

/-- The occurrence guard looks at the raw name-map slot when it tests a
literal. Even a hidden or provisionally allocated slot can have a role. -/
def blockLiteralHeads (C : CaptureData Nat) (block : Placement)
    (site : ModuleBlockSite) (natural : Bool) : List ResolvedHead :=
  let sites := C.blockSites block
  let spellings := if natural then natLiteralNames else stringLiteralNames
  spellings.filterMap fun spelling =>
    ((sites.rawSpelling site spelling).bind (sites.roleSlot site)).map ResolvedHead.ofSlot

/-- A placed guard sees the mapped role of the very slot returned by the
raw name-map lookup at each fixed spelling, including absent results. -/
theorem blockLiteralHeads_placed (C : CaptureData Nat) {src dst : Placement}
    {readSrc readDst : ModuleBlockSite} {natural : Bool} (φ : Placement → Placement)
    (observations : ∀ k ∈ (if natural then natLiteralNames else stringLiteralNames),
      let a := C.blockSites src
      let b := C.blockSites dst
      ((b.rawSpelling readDst k).bind (b.roleSlot readDst)).map ResolvedHead.ofSlot =
        ((a.rawSpelling readSrc k).bind (a.roleSlot readSrc)).map
          (ResolvedHead.map φ ∘ ResolvedHead.ofSlot)) :
    blockLiteralHeads C dst readDst natural =
      (blockLiteralHeads C src readSrc natural).map (ResolvedHead.map φ) := by
  unfold blockLiteralHeads
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro k hk
  simpa only [Option.map_map] using observations k hk

noncomputable def rowsByOccurrence (cut : ModuleCut Nat) (o : Placement) :
    Option (PlacedRow Nat) :=
  (cut.rows id).find? fun r => r.occ == o

def installedHead (capture : Capture Nat) (n : Nat) (hd : ResolvedHead) : Prop :=
  (resolveAt capture n).map ResolvedHead.occurrence = some hd

noncomputable def bodyOf (C : CaptureData Nat) (cut : ModuleCut Nat) (hd : ResolvedHead) :
    Option (List Lean.Name × DExpr ResolvedHead) := do
  let .occurrence o := hd | none
  let r ← rowsByOccurrence cut o
  guard r.row.Safe
  let .definition value _ := r.row.kind | none
  let params ← r.row.params.mapM (decodeName id r.cells)
  let capture := capAt id C cut r.occ (.installed .value)
  let trees ← decodeTrees id (installedHead capture) r.cells (List.cons value List.nil)
  let .cons body .nil := trees | none
  some (params, body)

def GadgetShape (binary : Bool) (value : List Lean.Name × DExpr ResolvedHead) : Prop :=
  ∃ pn, value.1 = List.cons pn List.nil ∧
    if binary then ∃ A, value.2 = .lam (.sort (.param pn)) (.lam A (.bound 1))
    else value.2 = .lam (.sort (.param pn)) (.bound 0)

/-- Deterministic field-loop tests on the shared discovery witness. The
definition and gadget bodies are decoded at the predecessor rows' own sites. -/
noncomputable def moduleHeadTests (C : CaptureData Nat) (cut : ModuleCut Nat) (block : Placement)
    (w : DiscoveryAt ResolvedHead Placement) : HeadTests ResolvedHead :=
  open Classical in
  let member : ResolvedHead → Option Nat := fun hd => match hd with
    | .occurrence _ => w.primary.idxOf? hd
    | .privateFamily i => if i < w.registry.length then some (w.primary.length + i) else none
  let gadget (binary : Bool) (names : List Lean.Name) (hd : ResolvedHead) :=
    names.any fun spelling =>
      decide (∃ o body, hd = .occurrence o ∧
        supportAt (blockCapture C cut block .presentation) spelling = some o ∧
        bodyOf C cut hd = some body ∧ GadgetShape binary body)
  let active (natural : Bool) :=
    (blockLiteralHeads C block .presentation natural).any fun head => (member head).isSome
  { memberOf := member
    defs := bodyOf C cut
    unary := gadget false (List.cons `outParam (List.cons `semiOutParam List.nil))
    binary := gadget true (List.cons `optParam (List.cons `autoParam List.nil))
    natSupportActive := active true
    strSupportActive := active false }

/-- The presentation runs on the expanded bodies of the same catalogue, seed
queue and registry used by submission. Universe parameter names stay structural. -/
def ModulePresentation (C : CaptureData Nat) (cut : ModuleCut Nat) (block : Placement)
    (before : Cells Nat) (params : Nat) (types : List (SubmittedFormer Nat))
    (w : DiscoveryAt ResolvedHead Placement) (arity : Nat → Nat) (nf : Nat → Nat → Nat)
    (pres : SourcePresentation ResolvedHead) : Prop :=
  ∃ universeNames,
    (∀ former ∈ types, List.Forall₂ (NameDenotes id before.key) former.sig.params universeNames) ∧
    SourceFieldPresentations (moduleHeadTests C cut block w) params
      (universeNames.map .param) arity nf w.outss pres

private theorem placedParamReads {before after : Cells Nat} {xs ys : List Nat} {ps : List Lean.Name}
    (placed : List.Forall₂ (fun x y => ∀ u, NameDenotes id before.key x u → NameDenotes id after.key y u) xs ys)
    (read : List.Forall₂ (NameDenotes id before.key) xs ps) :
    List.Forall₂ (NameDenotes id after.key) ys ps := by
  induction placed generalizing ps with
  | nil => cases read; exact .nil
  | cons move _ ih =>
    cases read with
    | cons fromSource tail => exact .cons (move _ fromSource) (ih tail)

/-- A block's presentation follows its shared discovery run. The two
presentations read their definitions and literal guards at their own sites,
and retain the same ordered structural universe parameters. -/
theorem modulePresentation_placed {C : CaptureData Nat} {s t : ModuleCut Nat} {src dst : Placement}
    {before after : Cells Nat} {np : Nat} {typesS typesT : List (SubmittedFormer Nat)}
    {ws wt : DiscoveryAt ResolvedHead Placement} {arity : Nat → Nat} {nf : Nat → Nat → Nat}
    {pres : SourcePresentation ResolvedHead} {φ : Placement → Placement} {domain : Set ResolvedHead}
    (params : ∀ f ∈ typesT, ∃ g ∈ typesS,
      List.Forall₂ (fun x y => ∀ u, NameDenotes id before.key x u → NameDenotes id after.key y u)
        g.sig.params f.sig.params)
    (expanded : wt.outss = ws.outss.map (List.map (DExpr.mapHead (ResolvedHead.map φ))))
    (tests : HeadTestsMatch (moduleHeadTests C s src ws) (moduleHeadTests C t dst wt)
      (ResolvedHead.map φ) domain)
    (defs : ∀ h ∈ domain, ∀ {ps body}, (moduleHeadTests C s src ws).defs h = some (ps, body) →
      HeadsWithin domain body)
    (scope : ∀ xs ∈ ws.outss, ∀ tree ∈ xs, HeadsWithin domain tree)
    (source : ModulePresentation C s src before np typesS ws arity nf pres) :
    ModulePresentation C t dst after np typesT wt arity nf (pres.mapHead (ResolvedHead.map φ)) := by
  obtain ⟨names, read, fields⟩ := source
  refine ⟨names, ?_, ?_⟩
  · intro former member
    obtain ⟨g, hg, pair⟩ := params former member
    exact placedParamReads pair (read g hg)
  · rw [expanded]
    exact sourceFieldPresentations_mapHead tests defs scope fields

def ModuleBlockSite.ofRecSite : RecSite → ModuleBlockSite
  | .owner m => .recursorOwner m
  | .sig m => .recursorSignature m
  | .ctor m c => .ruleCtor m c
  | .rhsStage m c => .ruleStage m c
  | .rhsAll m c => .ruleCompleted m c

/-- The certified step's arguments are determined by the recorded captures.
The role vector can use file placements for a virtual submission. -/
noncomputable def moduleBlockReads (C : CaptureData Nat) (beforeCut afterCut : ModuleCut Nat)
    (occ : Nat → Placement) (before : Cells Nat) (params : Nat) (types : List (SubmittedFormer Nat))
    (Ws Wt : TWorld) : BlockReads Nat Ws Wt ResolvedHead :=
  let block := occ 0
  let old := blockCapture C beforeCut block
  let completed := blockCapture C afterCut block
  let family (site : ModuleBlockSite) (n s : Nat) :=
    s < types.length ∧ resolveAt (old site) n = some (occ s)
  let spelling (site : ModuleBlockSite) (n : Lean.Name) (s : Nat) :=
    s < types.length ∧ supportAt (old site) n = some (occ s)
  let recursor (target : Nat) := occ (types.length + ctorCount types + target)
  { occ := occ
    formerB := fun s => TWorld.pubAt Ws (old (.formerSignature s))
    ctorB := fun s c => TWorld.pubAt Ws (old (.ctorSignature s c))
    ctorFam := fun s c => family (.ctorFamily s c)
    ctorSpell := fun s c => spelling (.ctorFamily s c)
    discB := TWorld.pubAt Ws (old .discovery)
    discFam := family .discoveryFamily
    discSpell := spelling .discoveryFamily
    hdAt := fun hd o => hd = .occurrence o
    famHead := fun n hd => blockHeadAt C beforeCut block .primaryNames n = some hd
    seedHead := fun s c n hd => blockHeadAt C beforeCut block (.ctorFamily s c) n = some hd
    privAt := .privateFamily
    litSupport := fun natural hd => hd ∈ blockLiteralHeads C block .discoveryGuard natural
    rowAt := rowsByOccurrence beforeCut
    rowKey := fun r j n o =>
      ∃ (params indices : Nat) (ctors : List Nat) (recFlag reflFlag : Bool)
        (nested : Nat) (all : List Nat) (result idx : Nat),
        r.row.kind = .former params indices ctors recFlag reflFlag nested all result idx ∧
        ctors[j]? = some n ∧
        resolveAt (capAt id C beforeCut r.occ (.installed (.formerCtor j))) n = some o
    rowHead := fun r => installedHead (capAt id C beforeCut r.occ (.installed .signature))
    outAt := fun site => TWorld.pubAt Wt (completed (ModuleBlockSite.ofRecSite site))
    head := fun m c n hd => blockHeadAt C afterCut block (.ruleStage m c) n = some hd
    recHead := fun m c n target =>
      resolveAt (completed (.ruleStage m c)) n = some (recursor target)
    presented := ModulePresentation C beforeCut block before params types }

/-- A submitted block takes the certified step at its actual record placements. -/
noncomputable def StepBlockAt (fullInd : Bool) (C : CaptureData Nat) (h : ModuleCut Nat)
    (q : RecordView Nat) (params : Nat) (types : List (SubmittedFormer Nat)) (W₀ W₁ : TWorld) : Prop :=
  StepBlockC id fullInd
    (moduleBlockReads C h (h.push (.submitted q)) (fun i => ⟨q.epoch, q.eventIdx, i⟩)
      q.before params types W₀ W₁) q.before q.after q.rows params types

end Leap.ModuleTheory
