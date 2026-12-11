module

public import SessionTheory.Block
public import SessionTheory.Query
public import SessionTheory.Inductive.Presentation

/-!
# The session interface

`session-interface.md` §§1.4, 2 and 3: the coupling `CutSem`, the catalogue equation `CatOK`,
the evidence each settlement arm receives, the step relation `StepT`, diagrams, the realization
and ledger of a diagram, and what an arm proves.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

variable {H : Type} (index : H → Nat)

/-! ### The coupling -/

/-- The reserved facts the checker's soundness uses, stated on a table of `W`. -/
structure Reserved (W : TWorld) (B : BindingTable H W.E W.pre) : Prop where
  nat : ∀ occ, B.support `Nat = some occ →
    ∃ natT : Expr W.ζ 0 0, litC W.E B `Nat List.nil = some natT ∧
      ∀ k : Nat, ∃ t : Expr W.ζ 0 0, litN W.E B k = some t ∧ (W.E[.nil] ⊢ t : natT)
  zero : ∀ occ, B.support `Nat.zero = some occ → ∃ t : Expr W.ζ 0 0, litC W.E B `Nat.zero List.nil = some t
  succ : ∀ occ, B.support `Nat.succ = some occ → ∃ t : Expr W.ζ 0 0, litC W.E B `Nat.succ List.nil = some t
  bool : ∀ occ, B.support `Bool = some occ →
    ∃ boolT bt bf : Expr W.ζ 0 0, litC W.E B `Bool List.nil = some boolT ∧
      litC W.E B `Bool.true List.nil = some bt ∧ litC W.E B `Bool.false List.nil = some bf ∧
      (W.E[.nil] ⊢ bt : boolT) ∧ (W.E[.nil] ⊢ bf : boolT)
  eq : ∀ occ rc, B.support `Eq = some occ → B.coord occ = some rc →
    ∃ ηEq : Head W.ζ (.inductive Eq.sig), rc = .ind ηEq ⟨0, by decide⟩ ∧ (W.E.get ηEq).block = Eq.block

structure CutSem (h : Cut H) (W : TWorld) : Prop where
  /-- Every safe row reads, in the cells it was installed in, as the entry its placement is bound to. -/
  rows : ∀ (hE : EnvWF W.E) (r : PlacedRow H), r ∈ h.rows index → r.safeRecord = true →
    RowReads index (W.logical index hE h r.cells List.nil .nil) r.row r.occ
  ctorKind : ∀ (r : PlacedRow H) {ι} (η : Head W.ζ (.inductive ι)) s c, r ∈ h.rows index →
    W.coord r.occ = some (.ctor η s c) → ∃ parent np nf, r.row.kind = .ctor parent np nf
  /-- A quotient role is bound only at the row of the primitive's name. -/
  quotName : ∀ (r : PlacedRow H) (η : Head W.ζ .quot), r ∈ h.rows index →
    (W.coord r.occ = some (.quotTy η) → r.name = `Quot) ∧
    (W.coord r.occ = some (.quotMk η) → r.name = `Quot.mk) ∧
    (W.coord r.occ = some (.quotLift η) → r.name = `Quot.lift) ∧
    (W.coord r.occ = some (.quotInd η) → r.name = `Quot.ind)
  quotOne : ∀ η₁ η₂ : Head W.ζ .quot, η₁ = η₂
  /-- The quotient entry was formed over the head the name `Eq` is bound to. -/
  quotEq : ∀ (ηQ : Head W.ζ .quot) (c : Cells H) occ (ηEq : Head W.ζ (.inductive Eq.sig)),
    (W.chk index h c).support `Eq = some occ → W.coord occ = some (.ind ηEq ⟨0, by decide⟩) →
    (W.E.get ηQ).eqHead = ηEq
  reserved : ∀ c : Cells H, Reserved W (W.chk index h c)
  propProj : PropProjMotiveOKStable W.E W.pre W.indDecor

/-- Every public role of a head is bound to an occurrence; the private seed block has no
decoration. -/
def RolesBound (W : TWorld) : (sig : Sig) → Head W.ζ sig → Prop
  | .const kind nl, η => ∃ o, W.coord o = some (.const kind nl η)
  | .inductive ι, η =>
    if η.position = ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W.pre.sigs).position then
      W.indDecor η = none
    else
      (∃ d, W.indDecor η = some d) ∧ (∀ s : Fin ι.nsorts, ∃ o, W.coord o = some (.ind η s)) ∧
      (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)), ∃ o, W.coord o = some (.ctor η s c)) ∧
      (∀ s : ι.SortIdx, ∃ o, W.coord o = some (.recr η s))
  | .quot, η => ∃ o, W.coord o = some (.quotTy η)

/-- What is left of the signed `CatalogueEq` once tables are computed: the exact domain of
`coord` and a bound occurrence for every public role. -/
structure CatOK (h : Cut H) (W : TWorld) : Prop where
  dom : ∀ o, (∃ rc, W.coord o = some rc) ↔ o ∈ h.safeOccs index
  roles : ∀ (sig : Sig) (η : Head W.ζ sig), RolesBound W sig η

/-! ### Evidence supplied to each arm -/

/-- Evidence for a safe axiom, definition, theorem or opaque record: the submitted type, and the
submitted body when there is one, read coherently before the call. -/
def ConstEvidence (h : Cut H) (q : RecordView H) (sig : SignatureView H) (val : Option H) (isThm : Bool) : Prop :=
  ∀ W : TWorld, EnvWF W.E → CatOK index h W → CutSem index h W →
    ∃ (hnd : sig.params.Nodup) (A : Expr W.ζ sig.params.length 0) (u : Level sig.params.length),
      TypedRead index W.E .all (W.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
        (fun _ => none) sig.ty A (.sort u) ∧
      ProjTeleOK index W.E (W.chk index h q.before) q.before.node sig.ty A ∧
      (isThm = true → u = .zero) ∧
      ∀ v, val = some v → ∃ v' : Expr W.ζ sig.params.length 0,
        TypedRead index W.E .all (W.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
          (fun _ => none) v v' A ∧
        ProjTeleOK index W.E (W.chk index h q.before) q.before.node v v'

/-- The names a constant record may not take: the reserved inductive, constructor and quotient
names. -/
def ConstNameOK (q : RecordView H) (sig : SignatureView H) : Prop :=
  ∀ nm, NameDenotes index q.before.key sig.name nm →
    nm ∉ [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false, `Eq, `Quot, `Quot.mk,
      `Quot.lift, `Quot.ind]

/-- The fragment of cell trees the canonical quotient signatures use. -/
inductive RawT (H : Type) where
  | bound (i : Nat)
  | sort (l : H)
  | const (n : H) (us : List H)
  | app (f a : RawT H)
  | pi (a b : RawT H)

/-- The cell tree at slot `e` of `c` is `r`. -/
inductive RawAt (c : Cells H) : H → RawT H → Prop where
  | bound {e i} : c.node (index e) = some (.bound i) → RawAt c e (.bound i)
  | sort {e l} : c.node (index e) = some (.sort l) → RawAt c e (.sort l)
  | const {e n us} : c.node (index e) = some (.const n us) → RawAt c e (.const n us)
  | app {e f a rf ra} : c.node (index e) = some (.app f a) → RawAt c f rf → RawAt c a ra →
      RawAt c e (.app rf ra)
  | pi {e a b ra rb} : c.node (index e) = some (.pi a b) → RawAt c a ra → RawAt c b rb →
      RawAt c e (.pi ra rb)

/-- `α → α → Prop` below `α`; `z` is the zero level's slot. -/
def quotRelRaw (z : H) : RawT H := .pi (.bound 0) (.pi (.bound 1) (.sort z))

def quotSigRaw (kind : KQuotKind) (quot mk eq u v z : H) : RawT H :=
  let Q (a r : RawT H) : RawT H := .app (.app (.const quot ([u])) a) r
  match kind with
  | .type => .pi (.sort u) (.pi (quotRelRaw z) (.sort u))
  | .mk => .pi (.sort u) (.pi (quotRelRaw z) (.pi (.bound 1) (Q (.bound 2) (.bound 1))))
  | .lift =>
    .pi (.sort u) (.pi (quotRelRaw z) (.pi (.sort v) (.pi (.pi (.bound 2) (.bound 1))
      (.pi (.pi (.bound 3) (.pi (.bound 4) (.pi (.app (.app (.bound 4) (.bound 1)) (.bound 0))
        (.app (.app (.app (.const eq ([v])) (.bound 4)) (.app (.bound 3) (.bound 2)))
          (.app (.bound 3) (.bound 1))))))
        (.pi (Q (.bound 4) (.bound 3)) (.bound 3))))))
  | .ind =>
    .pi (.sort u) (.pi (quotRelRaw z) (.pi (.pi (Q (.bound 1) (.bound 0)) (.sort z))
      (.pi (.pi (.bound 2) (.app (.bound 1)
          (.app (.app (.app (.const mk ([u])) (.bound 3)) (.bound 2)) (.bound 0))))
        (.pi (Q (.bound 3) (.bound 2)) (.app (.bound 2) (.bound 0))))))

/-- Evidence for a quotient record: its submitted type is, cell for cell, the canonical signature
of its kind, over the record's own universe parameters and the names of the primitives it
mentions; and the primitives it builds on are safe rows of the predecessor cut. -/
def QuotEvidence (h : Cut H) (q : RecordView H) (sig : SignatureView H) (kq : KQuotKind) : Prop :=
  (∃ quot mk eq u v z : H,
    RawAt index q.before sig.ty (quotSigRaw kq quot mk eq u v z) ∧
    q.before.level (index z) = some .zero ∧
    (match kq with
     | .lift => ∃ pu pv, sig.params = [pu, pv] ∧ pu ≠ pv ∧
         q.before.level (index u) = some (.param pu) ∧ q.before.level (index v) = some (.param pv)
     | _ => ∃ pu, sig.params = [pu] ∧ q.before.level (index u) = some (.param pu)) ∧
    (kq ≠ .type → NameDenotes index q.before.key quot `Quot) ∧
    (kq = .ind → NameDenotes index q.before.key mk `Quot.mk) ∧
    (kq = .lift → NameDenotes index q.before.key eq `Eq)) ∧
  (∃ r ∈ h.rows index, r.name = `Eq ∧ r.safeRecord = true) ∧
  (kq ≠ .type → ∃ r ∈ h.rows index, r.name = `Quot ∧ r.safeRecord = true ∧ r.row.kind = .quotient "type") ∧
  ((kq = .lift ∨ kq = .ind) →
    ∃ r ∈ h.rows index, r.name = `Quot.mk ∧ r.safeRecord = true ∧ r.row.kind = .quotient "ctor")

/-- Evidence for a successful query at settled cut `h`: the signed postcondition in every
coupled world. -/
def QueryEvidence (h : Cut H) (obs : QueryView H) : Prop :=
  ∀ W : TWorld, EnvWF W.E → CatOK index h W → CutSem index h W → QueryPostT index h W obs

/-! ### The step relation -/

def BindingsExtendT (W₀ W₁ : TWorld) (ext : W₀.E.as ⟶ W₁.E.as)
    (added : List (Placement × RoleCoord (ζ := W₁.ζ))) : Prop :=
  W₁.ζseed = W₀.ζseed ∧ HEq W₁.seedEnv W₀.seedEnv ∧
  HEq (Env.Prefix.trans W₀.aboveSeed ext) W₁.aboveSeed ∧
  (∀ o rc₀, W₀.coord o = some rc₀ → W₁.coord o = some (rc₀.map ext.sigs)) ∧
  (∀ o rc₁, W₁.coord o = some rc₁ →
    (∃ rc₀, W₀.coord o = some rc₀ ∧ rc₁ = rc₀.map ext.sigs) ∨ (o, rc₁) ∈ added) ∧
  (∀ p ∈ added, W₀.coord p.1 = none ∧ W₁.coord p.1 = some p.2) ∧
  (∀ {ι} (η : Head W₀.ζ (.inductive ι)) (d : IndBlockDecor W₀.E η),
    W₀.indDecor η = some d → W₁.indDecor (η.map ext.sigs) = some (d.map ext))

/-- The step of a safe constant record that binds one head of kind `kind`. -/
def StepConst (h : Cut H) (q : RecordView H) (sig : SignatureView H) (val : Option H) (isThm : Bool)
    (kind : ConstKind) (W₀ W₁ : TWorld) : Prop :=
  ∃ (hnd : sig.params.Nodup) (A : Expr W₀.ζ sig.params.length 0) (u : Level sig.params.length)
    (entry : Entry W₀.ζ (.const kind sig.params.length)),
    TypedRead index W₀.E .all (W₀.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
      (fun _ => none) sig.ty A (.sort u) ∧
    (W₀.E[.nil] ⊢ A : .sort u) ∧ (isThm = true → u = .zero) ∧
    (match val with
     | none => kind = .axiom ∧ HEq entry (Entry.axiom A)
     | some v => ∃ v' : Expr W₀.ζ sig.params.length 0,
         TypedRead index W₀.E .all (W₀.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
           (fun _ => none) v v' A ∧ (W₀.E[.nil] ⊢ v' : A) ∧
         ((kind = .def ∧ HEq entry (Entry.def A v')) ∨ (kind = .opaque ∧ HEq entry (Entry.opaque A)))) ∧
    ∃ hζ : W₁.ζ = W₀.ζ.snoc (.const kind sig.params.length), HEq W₁.E (W₀.E.snoc entry) ∧
      ∃ ext : W₀.E.as ⟶ W₁.E.as,
        BindingsExtendT W₀ W₁ ext
          ([(⟨q.epoch, q.eventIdx, 0⟩, .const kind sig.params.length (hζ ▸ Head.here))])

def StepFlagged (W₀ W₁ : TWorld) : Prop :=
  ∃ (_ : W₁.ζ = W₀.ζ) (_ : HEq W₁.E W₀.E) (ext : W₀.E.as ⟶ W₁.E.as),
    HEq (Env.Prefix.refl (E := W₀.E)) ext ∧ BindingsExtendT W₀ W₁ ext ([])

def StepQuotType (h : Cut H) (q : RecordView H) (sig : SignatureView H) (W₀ W₁ : TWorld) : Prop :=
  ∃ (hnd : sig.params.Nodup) (ηEq : Head W₀.ζ (.inductive Eq.sig)) (occEq : Placement)
    (A₀ : Expr W₀.ζ sig.params.length 0) (u : Level sig.params.length)
    (Hspec : HeadSpec (W₀.ζ.snoc .quot) sig.params.length),
    (W₀.pub index h q.before).support `Eq = some occEq ∧
    W₀.coord occEq = some (.ind ηEq ⟨0, by decide⟩) ∧ (W₀.E.get ηEq).block = Eq.block ∧
    TypedRead index W₀.E .all (W₀.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
      (fun _ => none) sig.ty A₀ (.sort u) ∧
    quotHeadSpec (W₀.E.snoc (.quot ηEq)) .here .type
      ((List.finRange sig.params.length).map Level.param) = some Hspec ∧
    ∃ hζ : W₁.ζ = W₀.ζ.snoc .quot, HEq W₁.E (W₀.E.snoc (.quot ηEq)) ∧
      ((W₀.E.snoc (.quot ηEq))[.nil] ⊢ A₀.map (Env.Prefix.step (E₁ := W₀.E) (entry := .quot ηEq) .refl).sigs ≡ Hspec.type typ) ∧
      ((W₀.E.snoc (.quot ηEq))[.nil] ⊢ A₀.map (Env.Prefix.step (E₁ := W₀.E) (entry := .quot ηEq) .refl).sigs : .sort u) ∧
      ∃ ext : W₀.E.as ⟶ W₁.E.as,
        BindingsExtendT W₀ W₁ ext ([(⟨q.epoch, q.eventIdx, 0⟩, .quotTy (hζ ▸ Head.here))])

def quotRole (kq : KQuotKind) {ζ : Sigs} (η : Head ζ .quot) : RoleCoord (ζ := ζ) :=
  match kq with | .type => .quotTy η | .mk => .quotMk η | .lift => .quotLift η | .ind => .quotInd η

def StepQuotMember (h : Cut H) (q : RecordView H) (sig : SignatureView H) (kq : KQuotKind)
    (W₀ W₁ : TWorld) : Prop :=
  ∃ (hnd : sig.params.Nodup) (ηQ : Head W₀.ζ .quot) (occTy : Placement)
    (A : Expr W₀.ζ sig.params.length 0) (u : Level sig.params.length)
    (Hspec : HeadSpec W₀.ζ sig.params.length),
    (W₀.pub index h q.before).support `Quot = some occTy ∧ W₀.coord occTy = some (.quotTy ηQ) ∧
    (kq ≠ .mk → ∃ occMk, (W₀.pub index h q.before).support `Quot.mk = some occMk ∧
      W₀.coord occMk = some (.quotMk ηQ)) ∧
    quotHeadSpec W₀.E ηQ kq ((List.finRange sig.params.length).map Level.param) = some Hspec ∧
    TypedRead index W₀.E .all (W₀.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
      (fun _ => none) sig.ty A (.sort u) ∧
    (W₀.E[.nil] ⊢ A ≡ Hspec.type typ) ∧ W₁.ζ = W₀.ζ ∧ HEq W₁.E W₀.E ∧
    ∃ ext : W₀.E.as ⟶ W₁.E.as,
      BindingsExtendT W₀ W₁ ext ([(⟨q.epoch, q.eventIdx, 0⟩, (quotRole kq ηQ).map ext.sigs)])

/-- The step of a safe inductive block record. -/
noncomputable def StepBlock (fullInd : Bool) (h : Cut H) (q : RecordView H)
    (params : Nat) (types : List (SubmittedFormer H)) (W₀ W₁ : TWorld) : Prop :=
  let occ (i : Nat) : Placement := ⟨q.epoch, q.eventIdx, i⟩
  let count (ts : List (SubmittedFormer H)) := ts.foldl (fun k t => k + t.constructors.length) 0
  let m := types.length
  let total := count types
  ∃ (ι : IndSig) (I : Inductive W₀.ζ ι) (hζ : W₁.ζ = W₀.ζ.snoc (.inductive ι))
    (_ : HEq W₁.E (W₀.E.snoc (.inductive I)))
    (decor : IndBlockDecor (W₀.E.snoc (.inductive I)) .here) (ext : W₀.E.as ⟶ W₁.E.as),
    InductiveBlockWF W₀.E I ∧ HEq (Env.Prefix.step (E₁ := W₀.E) (entry := .inductive I) .refl) ext ∧
    let η : Head W₁.ζ (.inductive ι) := hζ ▸ Head.here
    let formers := (List.finRange ι.nsorts).map fun s => (occ s.val, RoleCoord.ind η s)
    let ctors := (List.finRange ι.nsorts).flatMap fun s =>
      (List.finRange (ι.nctors s)).map fun c =>
        (occ (m + count (types.take s.val) + c.val), RoleCoord.ctor η s c)
    let primary := (List.finRange ι.nsorts).map fun s =>
      (occ (m + total + s.val), RoleCoord.recr η (.inl s))
    let aux := (List.finRange ι.nnested).map fun a =>
      (occ (m + total + m + a.val), RoleCoord.recr η (.inr a))
    BindingsExtendT W₀ W₁ ext (formers ++ ctors ++ primary ++ aux) ∧
    ∃ B : BindingTable H (W₀.E.snoc (.inductive I)) (Env.Prefix.trans W₀.pre (Env.Prefix.step .refl)),
      HEq (W₁.pub index (h.snoc q) q.after) B ∧ B.indDecor .here = some decor ∧
      (if fullInd then
        ∃ (w : DiscoveryAt SessionHead Placement) (pres : SourcePresentation SessionHead),
          SessionPresentation index h q.before params types w (memberArity ι) (memberFields ι) pres ∧
          SubmittedIndCorresp index h W₀.E (W₀.pub index h q.before) I decor q.epoch q.eventIdx
            params types q.before w ∧
          GeneratedRecCorresp index W₀.E I B decor params types q.before q.rows q.after
            (sessionHead index q.after) pres
       else PositionalIndCorresp index W₀.E I B decor params types q.before q.rows q.after)

/-! ### Diagrams -/

/-- The signed `Diagram` over pure cuts and worlds. -/
structure TDiagram (H : Type) where
  inDom : Cut H → Prop
  closed : ∀ h, inDom h → match h with | .fresh _ => True | .snoc h' _ => inDom h'
  world : (h : Cut H) → inDom h → TWorld

/-- `D'` keeps every world of `D`. -/
def TDiagram.Le (D D' : TDiagram H) : Prop :=
  ∀ h (hh : D.inDom h), ∃ hh' : D'.inDom h, D'.world h hh' = D.world h hh

theorem TDiagram.Le.refl (D : TDiagram H) : D.Le D := fun _ hh => ⟨hh, rfl⟩

theorem TDiagram.Le.trans {D₁ D₂ D₃ : TDiagram H} (h₁ : D₁.Le D₂) (h₂ : D₂.Le D₃) : D₁.Le D₃ := by
  intro h hh
  obtain ⟨hh₂, hw₂⟩ := h₁ h hh
  obtain ⟨hh₃, hw₃⟩ := h₂ h hh₂
  exact ⟨hh₃, hw₃.trans hw₂⟩

/-- The predecessor of a cut is in a diagram's domain. -/
def TDiagram.Closes (D : TDiagram H) : Cut H → Prop
  | .fresh _ => True
  | .snoc h _ => D.inDom h

open Classical in
/-- Add a world at `h`, keeping every existing world. -/
noncomputable def TDiagram.extend (D : TDiagram H) (h : Cut H) (W : TWorld) (hcl : D.Closes h) :
    TDiagram H where
  inDom h' := D.inDom h' ∨ h' = h
  closed h' hh' := by
    rcases hh' with hd | rfl
    · have := D.closed h' hd
      cases h' with
      | fresh => trivial
      | snoc h'' _ => exact .inl this
    · cases h' with
      | fresh => trivial
      | snoc h'' _ => exact .inl hcl
  world h' hh' := if hd : D.inDom h' then D.world h' hd else W

theorem TDiagram.extend_le (D : TDiagram H) (h : Cut H) (W : TWorld) (hcl : D.Closes h) :
    D.Le (D.extend h W hcl) :=
  fun _ hh => ⟨.inl hh, by simp [TDiagram.extend, hh]⟩

theorem TDiagram.extend_self (D : TDiagram H) (h : Cut H) (W : TWorld) (hcl : D.Closes h) :
    (D.extend h W hcl).inDom h := .inr rfl

def quotKind : Metalean.Export.QuotKind → KQuotKind
  | .type => .type
  | .ctor => .mk
  | .lift => .lift
  | .ind => .ind

/-- The step of one record, by kind, as the signed definition dispatches. -/
noncomputable def StepT (fullInd : Bool) (h : Cut H) (q : RecordView H) (W₀ W₁ : TWorld) : Prop :=
  match q.submittedSafe, q.submitted with
  | _, .mutualDefs _ .safe => False
  | false, _ => StepFlagged W₀ W₁
  | true, .axiomRow sig false => StepConst index h q sig none false .axiom W₀ W₁
  | true, .definition d .safe => StepConst index h q d.sig (some d.value) false .def W₀ W₁
  | true, .theoremRow sig v => StepConst index h q sig (some v) true .opaque W₀ W₁
  | true, .opaqueRow sig v false => StepConst index h q sig (some v) false .opaque W₀ W₁
  | true, .quotient sig .type => StepQuotType index h q sig W₀ W₁
  | true, .quotient sig k => StepQuotMember index h q sig (quotKind k) W₀ W₁
  | true, .block params types => StepBlock index fullInd h q params types W₀ W₁
  | true, _ => False

noncomputable def RealizesT (fullInd : Bool) (D : TDiagram H) : (h : Cut H) → D.inDom h → Prop
  | .fresh _, hh =>
    let W := D.world _ hh
    W.ζseed = punitSigs ∧ W.ζ = punitSigs ∧ HEq W.seedEnv punitEnv ∧ HEq W.E punitEnv ∧
      (∀ o, W.coord o = none) ∧ ∀ {ι} (η : Head W.ζ (.inductive ι)), W.indDecor η = none
  | .snoc h q, hh =>
    have hh' : D.inDom h := D.closed (.snoc h q) hh
    RealizesT fullInd D h hh' ∧ StepT index fullInd h q (D.world h hh') (D.world (.snoc h q) hh)

/-- The signed `AxiomLedger` over theory worlds. -/
noncomputable def LedgerT (D : TDiagram H) (h : Cut H) (hh : D.inDom h) : Prop :=
  let W := D.world h hh
  (∀ a ∈ h.safeAxioms index, ∃ (hhI : D.inDom a.intro)
      (preI : (D.world a.intro hhI).E.as ⟶ W.E.as) (η : Head W.ζ (.const .axiom a.row.params.length))
      (hnd : a.row.params.Nodup) (A₀ : Expr (D.world a.intro hhI).ζ a.row.params.length 0),
      W.coord a.occ = some (.const .axiom a.row.params.length η) ∧
      ExprDenotes index (D.world a.intro hhI).E .all ((D.world a.intro hhI).pub index a.intro a.cells)
        a.cells.node a.cells.level a.row.params hnd .nil (fun _ => none) a.row.ty A₀ ∧
      (W.E.get η).constType = A₀.map preI.sigs) ∧
  (∀ (nl : Nat) (η : Head W.ζ (.const .axiom nl)),
    ∃ a ∈ h.safeAxioms index, a.row.params.length = nl ∧ W.coord a.occ = some (.const .axiom nl η))

noncomputable def CutOKT (fullInd : Bool) (D : TDiagram H) (h : Cut H) (hh : D.inDom h) : Prop :=
  RealizesT index fullInd D h hh ∧ EnvWF (D.world h hh).E ∧ CatOK index h (D.world h hh) ∧
    LedgerT index D h hh

/-- What every arm proves: the next cut is realized, catalogued, ledgered and coupled. -/
noncomputable def ArmGoal (fullInd : Bool) (D : TDiagram H) (h : Cut H) (q : RecordView H)
    (hh : D.inDom h) : Prop :=
  ∃ W₁ : TWorld,
    CutOKT index fullInd (D.extend (h.snoc q) W₁ hh) (h.snoc q) (D.extend_self _ _ _) ∧
    CutSem index (h.snoc q) W₁

/-- What the inductive milestone delivers for a safe block record `q` after cut `h`: the arm
itself, for every coupled diagram that does not yet hold the new cut. -/
noncomputable def BlockArm (fullInd : Bool) (h : Cut H) (q : RecordView H) : Prop :=
  ∀ (D : TDiagram H) (hh : D.inDom h),
    (∀ h' hh', CutOKT index fullInd D h' hh') → (∀ h' hh', CutSem index h' (D.world h' hh')) →
    ¬ D.inDom (h.snoc q) → ArmGoal index fullInd D h q hh

end Leap.SessionTheory
