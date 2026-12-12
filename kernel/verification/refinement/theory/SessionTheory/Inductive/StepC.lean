module

public import SessionTheory.Interface
public import SessionTheory.Inductive.SubmittedAt
public import SessionTheory.Inductive.GeneratedAt

@[expose] public section

/-!
# The certified block step

The step of a safe inductive block with its readings given per read site: the role placements, the
predecessor tables of the former and constructor signatures and of discovery with their family tests,
the head readings and resolution of discovery and its catalogue rows, the tables of each field of the
installed recursor rows and rules, and the head and recursor readings of each rule. Its stage readings
are certified, and one discovery run gives both the submitted correspondence and the source
presentation that every generated rule is bound to. At the session's readings it gives
the signed step.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- The readings of a block step at its read sites. -/
structure BlockReads (H : Type) (W₀ W₁ : TWorld) (Hd : Type) where
  /-- The placement of each role ordinal. -/
  occ : Nat → Placement
  /-- The predecessor table of each former signature. -/
  formerB : Nat → BindingTable H W₀.E W₀.pre
  /-- The predecessor table of each constructor signature, by former and constructor. -/
  ctorB : Nat → Nat → BindingTable H W₀.E W₀.pre
  /-- The family test and family spelling of each constructor signature's site. -/
  ctorFam : Nat → Nat → H → Nat → Prop
  ctorSpell : Nat → Nat → Lean.Name → Nat → Prop
  /-- The predecessor table, family test and family spelling of discovery. -/
  discB : BindingTable H W₀.E W₀.pre
  discFam : H → Nat → Prop
  discSpell : Lean.Name → Nat → Prop
  /-- The placement a head resolves to; the head reading of the primary family names and of each
  submitted constructor signature; the private family of each allocation ordinal; and the predecessor
  rows by placement, with the resolution of their keys and their head readings at their own captures. -/
  hdAt : Hd → Placement → Prop
  famHead : H → Hd → Prop
  seedHead : Nat → Nat → H → Hd → Prop
  privAt : Nat → Hd
  /-- The discovery guard's observation of the supporting heads of a natural-number (`true`) or string
  (`false`) literal. -/
  litSupport : Bool → Hd → Prop
  rowAt : Placement → Option (PlacedRow H)
  rowKey : PlacedRow H → Nat → H → Placement → Prop
  rowHead : PlacedRow H → H → Hd → Prop
  /-- The table of each field of the installed recursor rows and their rules. -/
  outAt : RecSite → BindingTable H W₁.E W₁.pre
  /-- The head reading and the recursor reading of rule `c` of member `m`. -/
  head : Nat → Nat → H → Hd → Prop
  recHead : Nat → Nat → H → Nat → Prop
  /-- The block's source presentations of a discovery run, given index arities and field counts. -/
  presented : DiscoveryAt Hd Placement → (Nat → Nat) → (Nat → Nat → Nat) → SourcePresentation Hd → Prop

/-- The installed block roles in the record's public ordinal order. -/
def blockRoles {ζ : Sigs} {ι : IndSig} (η : Head ζ (.inductive ι)) (occ : Nat → Placement)
    (types : List (SubmittedFormer H)) : List (Placement × RoleCoord (ζ := ζ)) :=
  let m := types.length
  let total := ctorCount types
  let formers := (List.finRange ι.nsorts).map fun s => (occ s.val, RoleCoord.ind η s)
  let ctors := (List.finRange ι.nsorts).flatMap fun s =>
    (List.finRange (ι.nctors s)).map fun c =>
      (occ (m + ctorCount (types.take s.val) + c.val), RoleCoord.ctor η s c)
  let primary := (List.finRange ι.nsorts).map fun s =>
    (occ (m + total + s.val), RoleCoord.recr η (.inl s))
  let aux := (List.finRange ι.nnested).map fun a =>
    (occ (m + total + m + a.val), RoleCoord.recr η (.inr a))
  formers ++ ctors ++ primary ++ aux

theorem blockRoles_entryIndex {ζ : Sigs} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {occ : Nat → Placement} {types : List (SubmittedFormer H)}
    {p : Placement × RoleCoord (ζ := ζ)} (member : p ∈ blockRoles η occ types) :
    p.2.entryIndex = η.position := by
  simp only [blockRoles, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at member
  rcases member with ((⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;>
    rfl

/-- The certified step of a safe inductive block record at the readings `R`. -/
noncomputable def StepBlockC (fullInd : Bool) {W₀ W₁ : TWorld} {Hd : Type} (R : BlockReads H W₀ W₁ Hd)
    (before after : Cells H) (installed : List (H × RowView H)) (params : Nat)
    (types : List (SubmittedFormer H)) : Prop :=
  ∃ (ι : IndSig) (I : Inductive W₀.ζ ι) (hζ : W₁.ζ = W₀.ζ.snoc (.inductive ι))
    (_ : HEq W₁.E (W₀.E.snoc (.inductive I)))
    (decor : IndBlockDecor (W₀.E.snoc (.inductive I)) .here) (ext : W₀.E.as ⟶ W₁.E.as),
    InductiveBlockWF W₀.E I ∧ HEq (Env.Prefix.step (E₁ := W₀.E) (entry := .inductive I) .refl) ext ∧
    let η : Head W₁.ζ (.inductive ι) := hζ ▸ Head.here
    BindingsExtendT W₀ W₁ ext (blockRoles η R.occ types) ∧
    ∃ Bsite : RecSite →
        BindingTable H (W₀.E.snoc (.inductive I)) (Env.Prefix.trans W₀.pre (Env.Prefix.step .refl)),
      (∀ k, HEq (R.outAt k) (Bsite k) ∧ (Bsite k).indDecor .here = some decor) ∧
      (if fullInd then
        ∃ (w : DiscoveryAt Hd Placement) (pres : SourcePresentation Hd), R.presented w (memberArity ι) (memberFields ι) pres ∧
          SubmittedIndCorrespAt index W₀.E W₀.pre I decor R.occ params types before R.formerB R.ctorB
            R.ctorFam R.ctorSpell R.discB R.discFam R.discSpell w R.hdAt R.famHead R.seedHead R.privAt
            R.litSupport R.rowAt R.rowKey R.rowHead ∧
          GeneratedRecCorrespAt index W₀.E W₀.pre I Bsite decor params types before installed after
            R.head R.recHead pres
       else PositionalIndCorrespAt index W₀.E I Bsite decor params types before installed after)

/-- The session's readings of a block record: one predecessor table at the record's submission cells,
the completed table after it, structural heads, the `_aux_k` private families, and the cut's rows. -/
noncomputable def sessionReads (h : Cut H) (q : RecordView H) (params : Nat) (types : List (SubmittedFormer H))
    (W₀ W₁ : TWorld) : BlockReads H W₀ W₁ SessionHead where
  occ i := ⟨q.epoch, q.eventIdx, i⟩
  formerB _ := W₀.pub index h q.before
  ctorB _ _ := W₀.pub index h q.before
  ctorFam _ _ := sessionFam index q.before types
  ctorSpell _ _ := sessionSpell index q.before types
  discB := W₀.pub index h q.before
  discFam := sessionFam index q.before types
  discSpell := sessionSpell index q.before types
  hdAt := sessionHdAt index h
  famHead := sessionHead index q.before
  seedHead _ _ := sessionHead index q.before
  privAt := SessionHead.priv
  litSupport := sessionLitSupport
  rowAt := rowsAt index h
  rowKey := sessionRowKey index h
  rowHead r := sessionHead index r.cells
  outAt _ := W₁.pub index (h.snoc q) q.after
  head _ _ := sessionHead index q.after
  recHead := sessionRecHead index q.after q.rows types
  presented w arity nf pres := SessionPresentation index h q.before params types w arity nf pres

/-- The certified step at the session's readings gives the signed step. -/
theorem StepBlockC.session {fullInd : Bool} {h : Cut H} {q : RecordView H} {params : Nat}
    {types : List (SubmittedFormer H)} {W₀ W₁ : TWorld}
    (hs : StepBlockC index fullInd (sessionReads index h q params types W₀ W₁) q.before q.after q.rows params
      types) :
    StepBlock index fullInd h q params types W₀ W₁ := by
  obtain ⟨ι, I, hζ, hE, decor, ext, hwf, hext, hbind, Bsite, hB, harm⟩ := hs
  have hconst : Bsite = fun _ => Bsite (.owner 0) := by
    funext k
    exact eq_of_heq ((hB k).1.symm.trans (hB (.owner 0)).1)
  rw [hconst] at harm
  refine ⟨ι, I, hζ, hE, decor, ext, hwf, hext, hbind, Bsite (.owner 0), (hB (.owner 0)).1, (hB (.owner 0)).2, ?_⟩
  cases fullInd with
  | true =>
    obtain ⟨w, pres, hp, hsub, hgen⟩ := harm
    exact ⟨w, pres, hp, hsub.session index, hgen.session index⟩
  | false => exact harm.session index

end Leap.SessionTheory
