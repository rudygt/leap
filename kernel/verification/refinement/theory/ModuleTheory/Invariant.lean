module

public import ModuleTheory.BlockReads
public import ModuleTheory.QuotientStep
public import ModuleTheory.Coherence

/-!
# The module invariant

`StepRecordAt` is the session's step dispatch at module captures, for a record whose rows sit at an
occurrence vector `occ` and whose operands are read at submitted or installed sites. `StepM` is it
at a submission. `StepR` is it on the retained form of any item (`RetainedAt`): a submission, a
placed submission, or the record its installed rows denote, without the body of a theorem or of an
opaque whose retained identity is not its body. `ReplayStepT` is the pure content of replaying a
block: the receiver's step is its home's step transported along a world morphism. `RealizesM`
collects the steps of a cut: fresh cuts are the private seed, initial bases satisfy `Base`, and each
pushed item takes `StepM` (a submission), `StepR` (a placed submission or a leaf block) or
`ReplayStepT` (an input's replay block). `Inv` is the module theory's invariant (§2.5).
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

/-- Where a record's operands are read: at its submission or at its installed rows. -/
inductive RecordSites where
  | submitted
  | installed

def RecordSites.sig : RecordSites → ReadSite Nat
  | .submitted => .submittedSignature 0
  | .installed => .installed .signature

def RecordSites.value : RecordSites → ReadSite Nat
  | .submitted => .submittedValue 0
  | .installed => .installed .value

/-- The step of a record whose rows sit at `occ`, after cut `h` and completed at cut `t`. With
`keep` false the value of a theorem or opaque is not read. -/
noncomputable def StepRecordAt (fullInd : Bool) (C : CaptureData Nat) (h t : ModuleCut Nat)
    (q : RecordView Nat) (occ : Nat → Placement) (sites : RecordSites) (keep : Bool)
    (W₀ W₁ : TWorld) : Prop :=
  match q.submittedSafe, q.submitted with
  | _, .mutualDefs _ .safe => False
  | false, _ => StepFlagged W₀ W₁
  | true, .axiomRow sig false =>
    StepConstAt C h (occ 0) sites.sig sites.value sig none false .axiom W₀ W₁
  | true, .definition d .safe =>
    StepConstAt C h (occ 0) sites.sig sites.value d.sig (some d.value) false .def W₀ W₁
  | true, .theoremRow sig v =>
    StepConstAt C h (occ 0) sites.sig sites.value sig (if keep then some v else none) true .opaque
      W₀ W₁
  | true, .opaqueRow sig v false =>
    StepConstAt C h (occ 0) sites.sig sites.value sig (if keep then some v else none) false .opaque
      W₀ W₁
  | true, .quotient sig .type => StepQuotTypeAt C h (occ 0) sites.sig sig W₀ W₁
  | true, .quotient sig k =>
    StepQuotMemberAt C h (occ 0) sites.sig sig (Leap.SessionTheory.quotKind k) W₀ W₁
  | true, .block params types =>
    StepBlockC id fullInd (moduleBlockReads C h t occ q.before params types W₀ W₁)
      q.before q.after q.rows params types
  | true, _ => False

/-- The step of a submitted record at its own placements. -/
noncomputable def StepM (fullInd : Bool) (C : CaptureData Nat) (h : ModuleCut Nat)
    (q : RecordView Nat) (W₀ W₁ : TWorld) : Prop :=
  StepRecordAt fullInd C h (h.push (.submitted q)) q (fun i => ⟨q.epoch, q.eventIdx, i⟩) .submitted
    true W₀ W₁

theorem stepM_block {fullInd : Bool} {C : CaptureData Nat} {h : ModuleCut Nat} {q : RecordView Nat}
    {params : Nat} {types : List (SubmittedFormer Nat)} {W₀ W₁ : TWorld}
    (safe : q.submittedSafe = true) (block : q.submitted = .block params types) :
    StepM fullInd C h q W₀ W₁ ↔ StepBlockAt fullInd C h q params types W₀ W₁ := by
  unfold StepM StepRecordAt StepBlockAt
  rw [safe, block]

/-- A retained identity that records a theorem. -/
def TheoremIdentity : IdentityView Nat → Prop
  | .theoremHash _ => True
  | .body _ theoremTag => theoremTag = true
  | _ => False

/-- Whether the retained form of a submission keeps its body: never a theorem's, and an opaque's
exactly when its installed identity is that body. -/
def keepsBody (q : RecordView Nat) : Bool :=
  match q.submitted, q.rows with
  | .theoremRow .., _ => false
  | .opaqueRow _ v _, [(_, r)] =>
    match r.identity with
    | some (.body v' false) => decide (v' = v)
    | _ => false
  | .opaqueRow .., _ => false
  | _, _ => true

/-- Former `s` of a block and its constructors are the rows at their public ordinals: formers
first, then the constructors of each former in order. -/
def BlockRowsRetained (params : Nat) (types : List (SubmittedFormer Nat))
    (rows : List (Nat × RowView Nat)) : Prop :=
  ∀ s (t : SubmittedFormer Nat), types[s]? = some t →
    (∃ k r, rows[s]? = some (k, r) ∧ r.toSignatureView = t.sig ∧ r.unsafeFlag = t.unsafeFlag ∧
      ∃ ctors recursive reflexive nested all resultLevel indexLevel,
        r.kind = .former params t.indices ctors recursive reflexive nested all resultLevel
          indexLevel ∧ ctors.length = t.constructors.length) ∧
    ∀ c (k : SubmittedCtor Nat), t.constructors[c]? = some k →
      ∃ key r parent, rows[types.length + ctorCount (types.take s) + c]? = some (key, r) ∧
        r.toSignatureView = k.sig ∧ r.unsafeFlag = k.unsafeFlag ∧
        r.kind = .ctor parent params k.fields

/-- The submitted view of a record is the declaration its installed rows denote, with the body of
a theorem or opaque kept exactly when `keep`. -/
def RetainedDecl (q : RecordView Nat) (keep : Bool) : Prop :=
  match q.submittedSafe, q.submitted, q.rows with
  | false, _, _ => ∀ p ∈ q.rows, ¬ p.2.Safe
  | true, .axiomRow sig unsafeFlag, [(_, r)] =>
    r.toSignatureView = sig ∧ r.kind = .axiomRow ∧ unsafeFlag = false
  | true, .definition d .safe, [(_, r)] =>
    r.toSignatureView = d.sig ∧ r.kind = .definition d.value d.hints
  | true, .theoremRow sig _, [(_, r)] =>
    r.toSignatureView = sig ∧ r.kind = .opaqueRow ∧ keep = false ∧
      ∃ i, r.identity = some i ∧ TheoremIdentity i
  | true, .opaqueRow sig v unsafeFlag, [(_, r)] =>
    r.toSignatureView = sig ∧ r.kind = .opaqueRow ∧ unsafeFlag = false ∧
      (∀ i, r.identity = some i → ¬ TheoremIdentity i) ∧ (keep = true ↔ r.identity = some (.body v false))
  | true, .quotient sig kind, [(_, r)] =>
    r.toSignatureView = sig ∧ r.kind = .quotient (quotTag kind)
  | true, .block params types, rows => BlockRowsRetained params types rows
  | _, _, _ => False

/-- The rows of a replay block, in the directory's member order, are the retained record's rows in
role-ordinal order under the permutation `member`: role ordinal `i` is directory member
`member i`, at that member's receiver placement. -/
def MembersRetained (b : ReplayBlock Nat) (q : RecordView Nat) (occ : Nat → Placement)
    (member : Nat → Nat) : Prop :=
  q.rows.length = b.rows.length ∧
  (∀ i < q.rows.length, ∃ r, b.rows[member i]? = some r ∧ q.rows[i]? = some (r.key, r.installed) ∧
    occ i = r.atReceiver) ∧
  (∀ i < q.rows.length, ∀ j < q.rows.length, member i = member j → i = j) ∧
  (∀ k < b.rows.length, ∃ i < q.rows.length, member i = k)

/-- The retained record of an item: a submission or placed submission is its own, read at its
submitted sites; a replay block's is the record its installed rows denote, at their receiver
placements and installed sites, in the block's one arena. -/
def RetainedAt : ModuleItem Nat → RecordView Nat → (Nat → Placement) → RecordSites → Bool → Prop
  | .submitted q₀, q, occ, sites, keep =>
    q = q₀ ∧ occ = (fun i => ⟨q₀.epoch, q₀.eventIdx, i⟩) ∧ sites = .submitted ∧ keep = keepsBody q₀
  | .placedSubmitted q₀ place, q, occ, sites, keep =>
    q = q₀ ∧ occ = place ∧ sites = .submitted ∧ keep = keepsBody q₀
  | .replay b, q, occ, sites, keep =>
    sites = .installed ∧ (∃ member, MembersRetained b q occ member) ∧
    (∀ r ∈ b.rows, r.cells = q.after) ∧ CellsLe q.before q.after ∧
    (q.submittedSafe = true ↔ ∀ r ∈ b.rows, r.installed.Safe) ∧ RetainedDecl q keep

/-- The certified step of any item on its retained record. -/
noncomputable def StepR (fullInd : Bool) (C : CaptureData Nat) (h : ModuleCut Nat)
    (x : ModuleItem Nat) (W₀ W₁ : TWorld) : Prop :=
  ∃ q occ sites keep, RetainedAt x q occ sites keep ∧
    StepRecordAt fullInd C h (h.push x) q occ sites keep W₀ W₁

/-- The receiver keeps its seed and extends by its home's step transported along a world
morphism from the home's predecessor. -/
def ReplayStepT (D : TDiagramM) (O : Origins Nat) (t₀ : ModuleCut Nat) (b : ModuleItem Nat) : Prop :=
  ∃ (hh₀ : D.inDom t₀) (hh₁ : D.inDom (t₀.push b))
    (h₀ : D.inDom (O.home₀ (O.orgRec b))) (h₁ : D.inDom (O.home₁ (O.orgRec b)))
    (φ : Placement → Placement) (m : WMor (D.world _ h₀) (D.world _ hh₀) φ)
    (exts : (D.world _ h₀).E.as ⟶ (D.world _ h₁).E.as)
    (addeds : List (Placement × RoleCoord (ζ := (D.world _ h₁).ζ))),
    BindingsExtendT (D.world _ h₀) (D.world _ h₁) exts addeds ∧
    Ext m exts addeds (D.world _ hh₁)

/-- What an initial file or thaw base of a diagram satisfies. -/
abbrev BasePred : Type := (D : TDiagramM) → (h : ModuleCut Nat) → D.inDom h → Prop

/-- The step of one pushed item. -/
noncomputable def ItemStep (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat) (D : TDiagramM)
    (h : ModuleCut Nat) (x : ModuleItem Nat) (W₀ W₁ : TWorld) : Prop :=
  match x with
  | .submitted q => StepM fullInd C h q W₀ W₁
  | .placedSubmitted _ _ => StepR fullInd C h x W₀ W₁
  | .replay b => if C.qualifiedReplay b then StepR fullInd C h x W₀ W₁ else ReplayStepT D O h x

/-- Every cut of the diagram is realized: a fresh cut by the private seed, an initial base by
`Base`, a pushed item by its step. -/
noncomputable def RealizesM (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat)
    (Base : BasePred) (D : TDiagramM) :
    (h : ModuleCut Nat) → D.inDom h → Prop
  | .fresh e, hh => D.world (.fresh e) hh = freshT
  | .fileBase e a rs, hh => Base D (.fileBase e a rs) hh
  | .thawBase e t f i rs, hh => Base D (.thawBase e t f i rs) hh
  | .push h x, hh =>
    RealizesM fullInd C O Base D h (D.closed hh) ∧
      ItemStep fullInd C O D h x (D.world h (D.closed hh)) (D.world _ hh)

noncomputable def CutOKM (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat)
    (Base : BasePred) (D : TDiagramM)
    (h : ModuleCut Nat) (hh : D.inDom h) : Prop :=
  RealizesM fullInd C O Base D h hh ∧ EnvWF (D.world h hh).E ∧ CatOKM h (D.world h hh) ∧
    LedgerM C D h hh

/-- The module theory's invariant. -/
structure Inv (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat) (Base : BasePred) (D : TDiagramM) :
    Prop where
  «ok» : ∀ h hh, CutOKM fullInd C O Base D h hh ∧ CutSemM id C h (D.world h hh)
  orgInj : ∀ h, D.inDom h → OrgInj id O h
  former : ∀ h hh {ι} (_η : Head (D.world h hh).ζ (.inductive ι)), 0 < ι.nsorts
  reflect : ∀ h x (hh : D.inDom (h.push x))
    (ext : (D.world h (D.closed hh)).E.as ⟶ (D.world _ hh).E.as) {ι}
    (η : Head (D.world h (D.closed hh)).ζ (.inductive ι)) d₁,
    (D.world _ hh).indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, (D.world h (D.closed hh)).indDecor η = some d₀ ∧ d₁ = d₀.map ext
  /-- Every item of every cut takes its origin's step. -/
  home : ∀ u x hu, HomeAt D O u x hu

/-- The invariant gives coherence, given the identification of items by their origins. -/
theorem Inv.coherent {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat}
    {Base : BasePred} {D : TDiagramM}
    (inv : Inv fullInd C O Base D)
    (sameOrigin : ∀ (a : ModuleCut Nat) (x : ModuleItem Nat), D.inDom (a.push x) → ∀ κ,
      D.inDom (O.home₁ κ) →
      ∀ r ∈ x.rows id, ∀ r' ∈ (O.homeItem κ).rows id, O.org r.occ = O.org r'.occ → O.orgRec x = κ) :
    Coherent D O where
  cat h hh := (inv.ok h hh).1.2.2.1
  orgInj := inv.orgInj
  former := inv.former
  reflect := inv.reflect
  home := inv.home
  sameOrigin := sameOrigin

/-- A fresh cut of an invariant diagram is the private seed. -/
theorem Inv.fresh {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat}
    {Base : BasePred} {D : TDiagramM}
    (inv : Inv fullInd C O Base D) (e : Nat) (hh : D.inDom (.fresh e)) :
    D.world (.fresh e) hh = freshT :=
  (inv.ok _ hh).1.1

end Leap.ModuleTheory
