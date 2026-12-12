module

public import ModuleTheory.Replay

/-!
# Placed chains (PD)

A receiver that appends blocks standing for the blocks of a source chain, one block per step, with
one placement map `φ` and world morphisms `mor j` from each source prefix into the corresponding
receiver cut: each receiver step is the source step transported along `mor j` with successor
morphism `mor (j+1)` (E2 at the home step the two blocks share), the receiver's heads permit the
same recursors as the source's, and the receiver's roles at placed rows are the transported roles.
`PlacedChain` collects these facts for the interface's `PlacedDelta`.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

variable {D : TDiagramM} {O : Origins Nat}

/-- An item's home at a named origin. -/
theorem Coherent.homeAt (hc : Coherent D O) {u : ModuleCut Nat} {x : ModuleItem Nat}
    (hu : D.inDom (u.push x)) (κ : O.OrgRec) (hκ : O.orgRec x = κ) :
    ∃ (h₀ : D.inDom (O.home₀ κ)) (h₁ : D.inDom (O.home₁ κ)) (φ : Placement → Placement)
      (m : WMor (D.world _ h₀) (D.world u (D.closed hu)) φ)
      (exts : (D.world _ h₀).E.as ⟶ (D.world _ h₁).E.as)
      (addeds : List (Placement × RoleCoord (ζ := (D.world _ h₁).ζ))),
      OriginEmbedding id O (O.home₁ κ) (u.push x) φ ∧
      BindingsExtendT (D.world _ h₀) (D.world _ h₁) exts addeds ∧ Ext m exts addeds (D.world _ hu) := by
  subst hκ
  exact hc.home u x hu

theorem extAt_congr {Ws₀ Ws₁ Wt₀ Wt₁ : TWorld} {φ : Placement → Placement} {m : WMor Ws₀ Wt₀ φ}
    {exts exts' : Ws₀.E.as ⟶ Ws₁.E.as} {l l' : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    {extt : Wt₀.E.as ⟶ Wt₁.E.as} {m₁ : WMor Ws₁ Wt₁ φ}
    (same : ∀ p, p ∈ l ↔ p ∈ l') (h : ExtAt m exts l Wt₁ extt m₁) : ExtAt m exts' l' Wt₁ extt m₁ := by
  rw [envPrefix_eq exts' exts]
  obtain ⟨square, binds, heads, decor⟩ := h
  refine ⟨square, bindingsExtend_congr ?_ binds, heads, decor⟩
  intro p
  simp only [List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, (same q).mp hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, (same q).mpr hq, rfl⟩

/-- PD, one step: a receiver block standing for a source block (the same origin) is the source step
transported along the morphisms of the two prefixes. -/
theorem chain_step (hc : Coherent D O) {s t : ModuleCut Nat} {x y : ModuleItem Nat}
    (hs : D.inDom (s.push x)) (ht : D.inDom (t.push y)) (same : O.orgRec y = O.orgRec x)
    {ψ : Placement → Placement} (oe : OriginEmbedding id O (s.push x) (t.push y) ψ)
    (n₀ : WMor (D.world s (D.closed hs)) (D.world t (D.closed ht)) ψ)
    (n₁ : WMor (D.world _ hs) (D.world _ ht) ψ) :
    ∃ (es : (D.world s (D.closed hs)).E.as ⟶ (D.world _ hs).E.as)
      (added : List (Placement × RoleCoord (ζ := (D.world _ hs).ζ)))
      (et : (D.world t (D.closed ht)).E.as ⟶ (D.world _ ht).E.as),
      BindingsExtendT (D.world s (D.closed hs)) (D.world _ hs) es added ∧
      ExtAt n₀ es added (D.world _ ht) et n₁ := by
  obtain ⟨h₀, h₁, φs, ms, exs, ads, oeS, bS, es, ms₁, extS⟩ := hc.homeAt hs _ rfl
  obtain ⟨_, _, φt, mt, ext', ads', oeT, bT, et, mt₁, extT⟩ := hc.homeAt ht _ same
  have sameAds := bindings_members bT bS
  have extT' : ExtAt mt exs ads (D.world _ ht) et mt₁ := extAt_congr sameAds extT
  have agree : ∀ o rc, (D.world _ h₁).coord o = some rc → ψ (φs o) = φt o := by
    intro o rc hco
    have ho := (hc.cat _ h₁).occ hco
    obtain ⟨hs', es'⟩ := oeS o ho
    obtain ⟨ht', et'⟩ := oe _ hs'
    obtain ⟨ht'', et''⟩ := oeT o ho
    exact hc.orgInj _ ht ht' ht'' ((et'.trans es').trans et''.symm)
  refine ⟨es, _, et, extS.2.1, ?_⟩
  exact ext_composite bS extS extT' n₀ n₁ agree (hc.cat _ (D.closed hs)).roles
    (fun η _ => hc.former _ _ η) (hc.cat _ h₁).roles (fun η _ => hc.former _ h₁ η)

/-- A morphism permits exactly the recursors of its source heads. -/
theorem recAllowed_mor {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ) {ι : IndSig}
    (η : Head Ws.ζ (.inductive ι)) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ) :
    (Wt.E.get (m.ρ.apply η)).block.RecAllowed ls v ↔ (Ws.E.get η).block.RecAllowed ls v := by
  rw [EnvMap.get_block m.env η, inductive_recAllowed_mapHead]

/-- The receiver's roles at placed rows are the transported roles. -/
theorem roles_mor {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ) {o : Placement}
    (absent : Ws.coord o = none → Wt.coord (φ o) = none) :
    Wt.coord (φ o) = (Ws.coord o).map (roleCoordMapHead m.ρ) := by
  cases h : Ws.coord o with
  | none => exact absent h
  | some rc => exact m.coord o rc h

/-- PD: the facts of a placed chain. Source cuts `src j` and receiver cuts `tgt j`, each the
predecessor's push of a block of the same origin, with one placement map and a morphism per prefix:
every step is the source step transported along consecutive morphisms. -/
structure PlacedChainW (k : Nat) (Ws Wt : Fin (k + 1) → TWorld) (φ : Placement → Placement)
    (mor : ∀ j, WMor (Ws j) (Wt j) φ) where
  srcExt : ∀ j : Fin k, (Ws j.castSucc).E.as ⟶ (Ws j.succ).E.as
  srcAdded : ∀ j : Fin k, List (Placement × RoleCoord (ζ := (Ws j.succ).ζ))
  srcStep : ∀ j : Fin k, BindingsExtendT (Ws j.castSucc) (Ws j.succ) (srcExt j) (srcAdded j)
  recvExt : ∀ j : Fin k, (Wt j.castSucc).E.as ⟶ (Wt j.succ).E.as
  step : ∀ j : Fin k, ExtAt (mor j.castSucc) (srcExt j) (srcAdded j) (Wt j.succ) (recvExt j) (mor j.succ)

/-- A placed chain of cuts of a diagram: the chain of their worlds. -/
abbrev PlacedChain (D : TDiagramM) (k : Nat) (src tgt : Fin (k + 1) → ModuleCut Nat)
    (srcIn : ∀ j, D.inDom (src j)) (tgtIn : ∀ j, D.inDom (tgt j)) (φ : Placement → Placement)
    (mor : ∀ j, WMor (D.world _ (srcIn j)) (D.world _ (tgtIn j)) φ) : Type :=
  PlacedChainW k (fun j => D.world _ (srcIn j)) (fun j => D.world _ (tgtIn j)) φ mor

/-- PD: the receiver chain of a source chain is a placed chain. -/
theorem placedChain (hc : Coherent D O) {k : Nat} {src tgt : Fin (k + 1) → ModuleCut Nat}
    {srcIn : ∀ j, D.inDom (src j)} {tgtIn : ∀ j, D.inDom (tgt j)} {φ : Placement → Placement}
    (mor : ∀ j, WMor (D.world _ (srcIn j)) (D.world _ (tgtIn j)) φ)
    (srcItem tgtItem : Fin k → ModuleItem Nat)
    (srcPush : ∀ j : Fin k, src j.succ = (src j.castSucc).push (srcItem j))
    (tgtPush : ∀ j : Fin k, tgt j.succ = (tgt j.castSucc).push (tgtItem j))
    (same : ∀ j, O.orgRec (tgtItem j) = O.orgRec (srcItem j))
    (embed : ∀ j, OriginEmbedding id O (src j) (tgt j) φ) :
    Nonempty (PlacedChain D k src tgt srcIn tgtIn φ mor) := by
  have each : ∀ j : Fin k, ∃ (es : (D.world _ (srcIn j.castSucc)).E.as ⟶ (D.world _ (srcIn j.succ)).E.as)
      (added : List (Placement × RoleCoord (ζ := (D.world _ (srcIn j.succ)).ζ)))
      (et : (D.world _ (tgtIn j.castSucc)).E.as ⟶ (D.world _ (tgtIn j.succ)).E.as),
      BindingsExtendT (D.world _ (srcIn j.castSucc)) (D.world _ (srcIn j.succ)) es added ∧
      ExtAt (mor j.castSucc) es added (D.world _ (tgtIn j.succ)) et (mor j.succ) := by
    intro j
    have key : ∀ (s' t' : ModuleCut Nat) (hs' : D.inDom s') (ht' : D.inDom t'),
        s' = (src j.castSucc).push (srcItem j) → t' = (tgt j.castSucc).push (tgtItem j) →
        ∀ (n₁ : WMor (D.world _ hs') (D.world _ ht') φ),
        ∃ (es : (D.world _ (srcIn j.castSucc)).E.as ⟶ (D.world _ hs').E.as)
          (added : List (Placement × RoleCoord (ζ := (D.world _ hs').ζ)))
          (et : (D.world _ (tgtIn j.castSucc)).E.as ⟶ (D.world _ ht').E.as),
          BindingsExtendT (D.world _ (srcIn j.castSucc)) (D.world _ hs') es added ∧
          ExtAt (mor j.castSucc) es added (D.world _ ht') et n₁ := by
      intro s' t' hs' ht' es' et' n₁
      subst es' et'
      have oe : OriginEmbedding id O ((src j.castSucc).push (srcItem j)) ((tgt j.castSucc).push (tgtItem j)) φ := by
        have := embed j.succ
        rw [srcPush j, tgtPush j] at this
        exact this
      exact chain_step hc hs' ht' (same j) oe (mor j.castSucc) n₁
    exact key _ _ (srcIn j.succ) (tgtIn j.succ) (srcPush j) (tgtPush j) (mor j.succ)
  exact ⟨⟨fun j => (each j).choose, fun j => (each j).choose_spec.choose,
    fun j => (each j).choose_spec.choose_spec.choose_spec.1,
    fun j => (each j).choose_spec.choose_spec.choose,
    fun j => (each j).choose_spec.choose_spec.choose_spec.2⟩⟩

/-- Each source prefix's signatures embed into the last one. -/
theorem PlacedChainW.srcArrow {k : Nat} {Ws Wt : Fin (k + 1) → TWorld} {φ : Placement → Placement}
    {mor : ∀ j, WMor (Ws j) (Wt j) φ} (pc : PlacedChainW k Ws Wt φ mor) :
    ∀ (n : Nat) (j : Fin (k + 1)), j.val + n = k →
      Nonempty ((Ws j).ζ ⟶ (Ws (Fin.last k)).ζ) ∧ Nonempty ((Wt j).ζ ⟶ (Wt (Fin.last k)).ζ) := by
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain rfl : j = Fin.last k := Fin.ext (by simpa using hj)
    exact ⟨⟨Sigs.Prefix.refl⟩, ⟨Sigs.Prefix.refl⟩⟩
  | succ n ih =>
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j' : Fin k, j = j'.castSucc := ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := ih j'.succ (by simp at hj ⊢; omega)
    exact ⟨⟨Sigs.Prefix.trans (pc.srcExt j').sigs a⟩, ⟨Sigs.Prefix.trans (pc.recvExt j').sigs b⟩⟩

/-- PD, the two routes into the receiver's last world commute: a source prefix's head taken to the
last source world and then by the last morphism is the head taken by the prefix's own morphism and
then to the last receiver world. -/
theorem PlacedChainW.routes {k : Nat} {Ws Wt : Fin (k + 1) → TWorld} {φ : Placement → Placement}
    {mor : ∀ j, WMor (Ws j) (Wt j) φ} (pc : PlacedChainW k Ws Wt φ mor) :
    ∀ (n : Nat) (j : Fin (k + 1)), j.val + n = k →
      ∀ (a : (Ws j).ζ ⟶ (Ws (Fin.last k)).ζ) (b : (Wt j).ζ ⟶ (Wt (Fin.last k)).ζ) {sig : Sig}
        (η : Head (Ws j).ζ sig),
        (mor (Fin.last k)).ρ.apply (η.map a) = ((mor j).ρ.apply η).map b := by
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain rfl : j = Fin.last k := Fin.ext (by simpa using hj)
    intro a b sig η
    rw [sigsPrefix_eq a Sigs.Prefix.refl, sigsPrefix_eq b Sigs.Prefix.refl]
    rfl
  | succ n ih =>
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j' : Fin k, j = j'.castSucc := ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
    intro a b sig η
    have hnext : j'.succ.val + n = k := by simp at hj ⊢; omega
    obtain ⟨⟨a'⟩, ⟨b'⟩⟩ := pc.srcArrow n j'.succ hnext
    rw [sigsPrefix_eq a (Sigs.Prefix.trans (pc.srcExt j').sigs a'),
      sigsPrefix_eq b (Sigs.Prefix.trans (pc.recvExt j').sigs b'), ← head_map_trans, ← head_map_trans,
      ih j'.succ hnext a' b' (η.map (pc.srcExt j').sigs), (pc.step j').1 η]

end Leap.ModuleTheory
