module

public import ModuleTheory.RuleWitnesses
public import SessionTheory.DiscoverRun

/-! # Naturality of source-field tests under declaration-label placement -/

@[expose] public section

namespace Leap.ModuleTheory

open Leap.SessionTheory

variable {Hd He : Type}

/-- The declarations referenced by a decoded expression, apart from implicit
literal support. -/
def _root_.Leap.SessionTheory.DExpr.heads : DExpr Hd → List Hd
  | .const h _ => [h]
  | .proj h _ e => h :: e.heads
  | .app f a | .lam f a | .pi f a => f.heads ++ a.heads
  | .letE t v e => t.heads ++ v.heads ++ e.heads
  | _ => []

/-- Every declaration mentioned by the expression belongs to the domain. -/
abbrev HeadsWithin (domain : Set Hd) (e : DExpr Hd) : Prop := ∀ h ∈ e.heads, h ∈ domain

private theorem heads_lift (e : DExpr Hd) (n k : Nat) : (e.lift n k).heads = e.heads := by
  induction e generalizing k <;> simp [DExpr.lift, DExpr.heads, *]

private theorem heads_instLevels (e : DExpr Hd) (ps : List Lean.Name) (us : List Leap.EndStatement.RawUniv) :
    (e.instLevels ps us).heads = e.heads := by
  induction e <;> simp [DExpr.instLevels, DExpr.heads, *]

private theorem within_instAt {domain : Set Hd} {v e : DExpr Hd} (d : Nat)
    (wv : HeadsWithin domain v) (we : HeadsWithin domain e) : HeadsWithin domain (DExpr.instAt v d e) := by
  induction e generalizing d with
  | bound i =>
    simp only [DExpr.instAt]
    split
    · simp [HeadsWithin, DExpr.heads]
    · split
      · intro h mem
        rw [heads_lift] at mem
        exact wv h mem
      · simp [HeadsWithin, DExpr.heads]
  | app f a ihf iha | lam f a ihf iha | pi f a ihf iha =>
    have left := fun h hh => we h (List.mem_append_left a.heads hh)
    have right := fun h hh => we h (List.mem_append_right f.heads hh)
    simp only [HeadsWithin, DExpr.instAt, DExpr.heads, List.mem_append] at *
    exact fun h hh => hh.elim (ihf _ left h) (iha _ right h)
  | letE t v' b iht ihv ihb =>
    have left := fun h hh => we h (List.mem_append_left b.heads (List.mem_append_left v'.heads hh))
    have middle := fun h hh => we h (List.mem_append_left b.heads (List.mem_append_right t.heads hh))
    have right := fun h hh => we h (List.mem_append_right (t.heads ++ v'.heads) hh)
    simp only [HeadsWithin, DExpr.instAt, DExpr.heads, List.mem_append] at *
    exact fun h hh => hh.elim (fun htv => htv.elim (iht _ left h) (ihv _ middle h)) (ihb _ right h)
  | proj owner field term ih =>
    simp only [HeadsWithin, DExpr.instAt, DExpr.heads, List.mem_cons] at we ⊢
    exact fun h hh => hh.elim (fun same => we h (.inl same)) (ih d (fun n mem => we n (.inr mem)) h)
  | _ => exact we

private theorem within_spine {domain : Set Hd} {e : DExpr Hd} (he : HeadsWithin domain e) :
    HeadsWithin domain e.spine.1 ∧ ∀ arg ∈ e.spine.2, HeadsWithin domain arg := by
  induction e with
  | app f a ihf _ =>
    obtain ⟨hfn, hTail⟩ := ihf (fun h hh => he h (List.mem_append_left a.heads hh))
    change HeadsWithin domain f.spine.1 ∧ ∀ arg ∈ f.spine.2 ++ [a], HeadsWithin domain arg
    refine ⟨hfn, ?_⟩
    intro arg ha
    rcases List.mem_append.mp ha with tail | last
    · exact hTail arg tail
    · obtain rfl := List.mem_singleton.mp last
      exact fun h hh => he h (List.mem_append_right f.heads hh)
  | _ => exact ⟨he, by simp [DExpr.spine]⟩

private theorem within_foldl {domain : Set Hd} {e : DExpr Hd} {xs : List (DExpr Hd)}
    (head : HeadsWithin domain e) (args : ∀ arg ∈ xs, HeadsWithin domain arg) : HeadsWithin domain (xs.foldl DExpr.app e) := by
  induction xs generalizing e with
  | nil => exact head
  | cons a xs ih =>
    apply ih (e := .app e a) _ (fun arg h => args arg (List.mem_cons_of_mem _ h))
    intro h hh
    exact (List.mem_append.mp hh).elim (head h) (args a (List.mem_cons_self ..) h)

/-- The membership, definition and gadget queries correspond on a specified
set of resolved labels. The literal tests use the captured support. -/
structure HeadTestsMatch (T : HeadTests Hd) (U : HeadTests He) (f : Hd → He) (domain : Set Hd) : Prop where
  member : ∀ h ∈ domain, U.memberOf (f h) = T.memberOf h
  definition : ∀ h ∈ domain, U.defs (f h) = (T.defs h).map (fun (ps, body) => (ps, body.mapHead f))
  unary : ∀ h ∈ domain, U.unary (f h) = T.unary h
  binary : ∀ h ∈ domain, U.binary (f h) = T.binary h
  natSupport : U.natSupportActive = T.natSupportActive
  strSupport : U.strSupportActive = T.strSupportActive

theorem HeadTestsMatch.mentions {T : HeadTests Hd} {U : HeadTests He} {f : Hd → He} {domain : Set Hd}
    (tests : HeadTestsMatch T U f domain) {e : DExpr Hd} (within : ∀ h ∈ e.heads, h ∈ domain) :
    U.mentions (e.mapHead f) = T.mentions e := by
  induction e with
  | bound | sort => rfl
  | natLit => exact tests.natSupport
  | strLit => exact tests.strSupport
  | const h _ => exact congrArg Option.isSome (tests.member h (within h (by simp [DExpr.heads])))
  | proj h _ e ih =>
    have owner := tests.member h (within h (by simp [DExpr.heads]))
    have receiver := ih (fun n hn => within n (by simp [DExpr.heads, hn]))
    simp [DExpr.mapHead, HeadTests.mentions, owner, receiver]
  | app a b iha ihb | lam a b iha ihb | pi a b iha ihb =>
    have left := iha (fun h hh => within h (List.mem_append_left _ hh))
    have right := ihb (fun h hh => within h (List.mem_append_right _ hh))
    simp [DExpr.mapHead, HeadTests.mentions, left, right]
  | letE t v b iht ihv ihb =>
    have ty := iht (fun h hh => within h (List.mem_append_left _ (List.mem_append_left _ hh)))
    have val := ihv (fun h hh => within h (List.mem_append_left _ (List.mem_append_right _ hh)))
    have body := ihb (fun h hh => within h (List.mem_append_right _ hh))
    simp [DExpr.mapHead, HeadTests.mentions, ty, val, body]

theorem HeadTestsMatch.clean_iff {T : HeadTests Hd} {U : HeadTests He} {f : Hd → He} {domain : Set Hd}
    (tests : HeadTestsMatch T U f domain) {isRec : Nat → Bool} {k : Nat} {e : DExpr Hd}
    (within : ∀ h ∈ e.heads, h ∈ domain) :
    srcClean U isRec k (e.mapHead f) ↔ srcClean T isRec k e := by
  simp only [srcClean, tests.mentions within, DExpr.refs_mapHead]

/-- The head exposure commutes with relocation and checks the corresponding
definition precisely when it takes the δ branch. -/
theorem expose_mapHead {T : HeadTests Hd} {U : HeadTests He} {f : Hd → He} {e result : DExpr Hd}
    (defs : ∀ h us args ps body, e.spine = (.const h us, args) → T.defs h = some (ps, body) →
      U.defs (f h) = some (ps, body.mapHead f))
    (source : T.Expose e result) : U.Expose (e.mapHead f) (result.mapHead f) := by
  rcases source with ⟨A, b, v, tail, sp, rfl⟩ | ⟨A, v, b, tail, sp, rfl⟩ |
      ⟨h, us, tail, ps, body, sp, defAt, hArity, rfl⟩
  · refine .inl ⟨A.mapHead f, b.mapHead f, v.mapHead f, tail.map (DExpr.mapHead f), ?_, ?_⟩
    · rw [DExpr.spine_mapHead, sp]
      rfl
    · rw [DExpr.mapHead_foldl_app, DExpr.mapHead_instAt]
  · refine .inr (.inl ⟨A.mapHead f, v.mapHead f, b.mapHead f, tail.map (DExpr.mapHead f), ?_, ?_⟩)
    · rw [DExpr.spine_mapHead, sp]
      rfl
    · rw [DExpr.mapHead_foldl_app, DExpr.mapHead_instAt]
  · refine .inr (.inr ⟨f h, us, tail.map (DExpr.mapHead f), ps, body.mapHead f,
      ?_, defs h us tail ps body sp defAt, hArity, ?_⟩)
    · rw [DExpr.spine_mapHead, sp]
      rfl
    · rw [DExpr.mapHead_foldl_app, DExpr.mapHead_instLevels]

private theorem expose_within {T : HeadTests Hd} {domain : Set Hd} {e result : DExpr Hd}
    (defClosed : ∀ h ∈ domain, ∀ {ps body}, T.defs h = some (ps, body) → HeadsWithin domain body)
    (within : HeadsWithin domain e) (source : T.Expose e result) : HeadsWithin domain result := by
  obtain ⟨head, args⟩ := within_spine within
  rcases source with ⟨A, b, v, tail, sp, rfl⟩ | ⟨A, v, b, tail, sp, rfl⟩ |
      ⟨h, us, tail, ps, body, sp, defined, _, rfl⟩
  · rw [sp] at head args
    exact within_foldl (within_instAt 0 (args v (List.mem_cons_self ..))
      (fun h hh => head h (List.mem_append_right A.heads hh))) (fun arg ha => args arg (List.mem_cons_of_mem _ ha))
  · rw [sp] at head args
    exact within_foldl (within_instAt 0
      (fun h hh => head h (List.mem_append_left b.heads (List.mem_append_right A.heads hh)))
      (fun h hh => head h (List.mem_append_right (A.heads ++ v.heads) hh))) args
  · rw [sp] at head args
    refine within_foldl ?_ args
    intro n hn
    rw [heads_instLevels] at hn
    exact defClosed h (head h (by simp [DExpr.heads])) defined n hn

private theorem gadgetArg_mapHead {T : HeadTests Hd} {U : HeadTests He} {f : Hd → He} {domain : Set Hd}
    (tests : HeadTestsMatch T U f domain) {e : DExpr Hd} (within : HeadsWithin domain e) :
    U.gadgetArg (e.mapHead f) = (T.gadgetArg e).map (DExpr.mapHead f) := by
  cases e with
  | app fn a =>
    cases fn with
    | const h _ =>
      have check := tests.unary h (within h (by simp [DExpr.heads]))
      simp only [DExpr.mapHead, HeadTests.gadgetArg, check]
      split <;> rfl
    | app fn arg =>
      cases fn with
      | const h _ =>
        have check := tests.binary h (within h (by simp [DExpr.heads]))
        simp only [DExpr.mapHead, HeadTests.gadgetArg, check]
        split <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

private theorem gadgetArg_within {T : HeadTests Hd} {domain : Set Hd} {e result : DExpr Hd}
    (within : HeadsWithin domain e) (arg : T.gadgetArg e = some result) : HeadsWithin domain result := by
  cases e with
  | app fn a =>
    cases fn with
    | const h _ =>
      simp only [HeadTests.gadgetArg] at arg
      split at arg
      · obtain rfl := Option.some.inj arg
        exact fun n hn => within n (List.mem_append_right _ hn)
      · cases arg
    | app fn x =>
      cases fn with
      | const h _ =>
        simp only [HeadTests.gadgetArg] at arg
        split at arg
        · obtain rfl := Option.some.inj arg
          exact fun n hn => within n (List.mem_append_left _ (List.mem_append_right _ hn))
        · cases arg
      | _ => cases arg
    | _ => cases arg
  | _ => cases arg

private theorem unannotates_mapHead {T : HeadTests Hd} {U : HeadTests He} {f : Hd → He} {domain : Set Hd}
    (tests : HeadTestsMatch T U f domain) {e result : DExpr Hd}
    (within : HeadsWithin domain e) (source : T.Unannotates e result) :
    U.Unannotates (e.mapHead f) (result.mapHead f) := by
  induction source with
  | done tail => exact .done (by rw [gadgetArg_mapHead tests within, tail]; rfl)
  | strip selected _ ih =>
    exact .strip (by rw [gadgetArg_mapHead tests within, selected]; rfl)
      (ih (gadgetArg_within within selected))

/-- The selected exit keeps its member index and relocates its index arguments. -/
def _root_.Leap.SessionTheory.SrcExit.mapHead (f : Hd → He) : SrcExit Hd → SrcExit He
  | .ordinary => .ordinary
  | .recursive t args => .recursive t (args.map (DExpr.mapHead f))

/-- A source-field pass takes the same branches with the corresponding labels
and the same context and universe parameters. -/
theorem srcFieldLoop_mapHead {T : HeadTests Hd} {U : HeadTests He} {f : Hd → He} {domain : Set Hd}
    (tests : HeadTestsMatch T U f domain)
    (defClosed : ∀ h ∈ domain, ∀ {ps body}, T.defs h = some (ps, body) → HeadsWithin domain body)
    {np g k : Nat} {isRec : Nat → Bool} {levels : List Leap.EndStatement.RawUniv} {arity : Nat → Nat}
    {e : DExpr Hd} {as : List (DExpr Hd)} {exit : SrcExit Hd}
    (within : HeadsWithin domain e) (source : SrcFieldLoop T np g isRec levels arity k e as exit) :
    SrcFieldLoop U np g isRec levels arity k (e.mapHead f) (as.map (DExpr.mapHead f)) (exit.mapHead f) := by
  induction source with
  | ordinary clean => exact .ordinary ((tests.clean_iff within).mpr clean)
  | expose dirty exposed _ ih =>
    refine .expose (fun clean => dirty ((tests.clean_iff within).mp clean)) ?_
      (ih (expose_within defClosed within exposed))
    apply expose_mapHead _ exposed
    intro h us tail ps body sp defined
    have head := (within_spine within).1
    rw [sp] at head
    rw [tests.definition h (head h (by simp [DExpr.heads])), defined]
    rfl
  | @peel k A B A' rest exit dirty clean stripped _ ih =>
    have domainWithin : HeadsWithin domain A := fun h hh => within h (List.mem_append_left B.heads hh)
    have bodyWithin : HeadsWithin domain B := fun h hh => within h (List.mem_append_right A.heads hh)
    exact .peel (fun h => dirty ((tests.clean_iff within).mp h)) ((tests.clean_iff domainWithin).mpr clean)
      (unannotates_mapHead tests domainWithin stripped) (ih bodyWithin)
  | @recursive k e hd us args t dirty spine member univ params len cleanArgs =>
    have head := (within_spine within).1
    have argsWithin := (within_spine within).2
    rw [spine] at head argsWithin
    dsimp only [DExpr.mapHead, SrcExit.mapHead, List.map_nil]
    rw [List.map_drop]
    refine .recursive (hd := f hd) (fun clean => dirty ((tests.clean_iff within).mp clean)) ?_ ?_ univ ?_ ?_ ?_
    · rw [DExpr.spine_mapHead, spine]
      rfl
    · rw [tests.member hd (head hd (by simp [DExpr.heads])), member]
    · rw [← List.map_take, params, List.map_ofFn]
      rfl
    · rw [← List.map_drop, List.length_map, len]
    · intro v hv
      rw [← List.map_drop] at hv
      obtain ⟨arg, ha, rfl⟩ := List.mem_map.mp hv
      exact (tests.clean_iff (argsWithin arg (List.mem_of_mem_drop ha))).mpr (cleanArgs arg ha)

private theorem within_piDomains {domain : Set Hd} {e : DExpr Hd} {n : Nat} {xs : List (DExpr Hd)}
    (within : HeadsWithin domain e) (read : e.piDomains n = some xs) :
    ∀ x ∈ xs, HeadsWithin domain x := by
  induction n generalizing e xs with
  | zero =>
    obtain rfl := Option.some.inj read
    simp
  | succ n ih =>
    cases e with
    | pi A B =>
      obtain ⟨ds, peeled, rfl⟩ := Option.map_eq_some_iff.mp read
      intro x hx
      rcases List.mem_cons.mp hx with rfl | tail
      · exact fun h hh => within h (List.mem_append_left B.heads hh)
      · exact ih (fun h hh => within h (List.mem_append_right A.heads hh)) peeled x tail
    | _ => cases read

private theorem finRange_cast {n m : Nat} (same : n = m) :
    List.finRange m = (List.finRange n).map (fun i => i.cast same) := by
  subst m
  simp

private def recursiveSlot (x : Option (SrcExit Hd)) : Bool :=
  match x with | some (.recursive _ _) => true | _ => false

private theorem recursiveSlot_map (f : Hd → He) (x : Option (SrcExit Hd)) :
    recursiveSlot (x.map (SrcExit.mapHead f)) = recursiveSlot x := by
  cases x with
  | none => rfl
  | some x => cases x <;> rfl

private def closeDomains (nf g nM nm : Nat) (xs : List (DExpr Hd)) : List (DExpr Hd) :=
  (List.finRange xs.length).map fun i => closeToRule nf g nM nm i.val xs[i]

private theorem closeToRule_mapHead (f : Hd → He) (nf g nM nm i : Nat) (e : DExpr Hd) :
    (closeToRule nf g nM nm i e).mapHead f = closeToRule nf g nM nm i (e.mapHead f) := by
  simp only [closeToRule, DExpr.mapHead_lift]

private theorem closeDomains_mapHead (f : Hd → He) (nf g nM nm : Nat) (xs : List (DExpr Hd)) :
    (closeDomains nf g nM nm xs).map (DExpr.mapHead f) = closeDomains nf g nM nm (xs.map (DExpr.mapHead f)) := by
  unfold closeDomains
  rw [finRange_cast (List.length_map _).symm, List.map_map, List.map_map]
  simp only [Function.comp_def, Fin.getElem_fin, Fin.val_cast, List.getElem_map, closeToRule_mapHead]

/-- The presented lists are carried by the label placement once the expanded
source bodies and their captured test tables have been placed. -/
theorem sourceFieldPresentations_mapHead {T : HeadTests Hd} {U : HeadTests He} {f : Hd → He} {domain : Set Hd}
    (tests : HeadTestsMatch T U f domain)
    (defClosed : ∀ h ∈ domain, ∀ {ps body}, T.defs h = some (ps, body) → HeadsWithin domain body)
    {np : Nat} {levels : List Leap.EndStatement.RawUniv} {arity : Nat → Nat} {nf : Nat → Nat → Nat}
    {bodies : List (List (DExpr Hd))} {pres : SourcePresentation Hd}
    (inDomain : ∀ xs ∈ bodies, ∀ e ∈ xs, HeadsWithin domain e)
    (source : SourceFieldPresentations T np levels arity nf bodies pres) :
    SourceFieldPresentations U np levels arity nf (bodies.map (List.map (DExpr.mapHead f))) (pres.mapHead f) := by
  unfold SourceFieldPresentations at source ⊢
  dsimp only at source ⊢
  intro j c
  let j₀ : Fin bodies.length := j.cast (List.length_map _)
  have selectedMember : (bodies.map (List.map (DExpr.mapHead f)))[j] = bodies[j₀].map (DExpr.mapHead f) :=
    List.getElem_map _
  let c₀ : Fin (bodies[j₀]).length := ⟨c.val, by simpa [selectedMember] using c.isLt⟩
  have selectedBody : ((bodies.map (List.map (DExpr.mapHead f)))[j])[c] = (bodies[j₀][c₀]).mapHead f := by
    simp only [Fin.getElem_fin, List.getElem_map, j₀, c₀, Fin.val_cast]
  obtain ⟨doms, exits, argss, peeled, exitLen, argsLen, fields, count, presented⟩ := source j₀ c₀
  let mapExpr := DExpr.mapHead f
  refine ⟨doms.map mapExpr, exits.map (SrcExit.mapHead f), argss.map (List.map mapExpr), ?_,
    by simpa using exitLen, by simpa using argsLen, ?_, ?_⟩
  · rw [selectedBody, DExpr.piDomains_mapHead]
    rw [show nf j.val c.val = nf j₀.val c₀.val from rfl, peeled]
    rfl
  · intro g hx ha
    let g₀ : Fin doms.length := g.cast (List.length_map _)
    have hx₀ : g₀.val < exits.length := by simpa only [g₀, Fin.val_cast, List.length_map] using hx
    have ha₀ : g₀.val < argss.length := by simpa only [g₀, Fin.val_cast, List.length_map] using ha
    have bodyWithin : HeadsWithin domain (bodies[j₀])[c₀] :=
      inDomain bodies[j₀] (List.getElem_mem j₀.isLt) bodies[j₀][c₀] (List.getElem_mem c₀.isLt)
    have domainWithin := within_piDomains bodyWithin peeled doms[g₀] (List.getElem_mem g₀.isLt)
    have mapped := srcFieldLoop_mapHead tests defClosed domainWithin (fields g₀ hx₀ ha₀)
    let sourceRec (i : Nat) := decide (i < g.val) && recursiveSlot exits[g.val - 1 - i]?
    let targetRec (i : Nat) := decide (i < g.val) &&
      recursiveSlot ((exits.map (SrcExit.mapHead f))[g.val - 1 - i]?)
    have recEq : targetRec = sourceRec := by
      funext i
      simp only [sourceRec, targetRec, List.getElem?_map, recursiveSlot_map]
    change SrcFieldLoop U np g.val targetRec levels arity 0 (doms.map mapExpr)[g]
      (argss.map (List.map mapExpr))[g.val] (exits.map (SrcExit.mapHead f))[g.val]
    rw [recEq]
    change SrcFieldLoop U np g.val sourceRec levels arity 0 (doms[g₀].mapHead f)
      (argss[g₀.val].map mapExpr) (exits[g₀.val].mapHead f) at mapped
    simpa only [Fin.getElem_fin, List.getElem_map, mapExpr, g₀, Fin.val_cast] using mapped
  · let old := (List.finRange doms.length).filter (fun g => recursiveSlot exits[g.val]?)
    let new := (List.finRange (doms.map mapExpr).length).filter
      (fun g => recursiveSlot ((exits.map (SrcExit.mapHead f))[g.val]?))
    let castField (g : Fin doms.length) : Fin (doms.map mapExpr).length := g.cast (List.length_map _).symm
    have selected : new = old.map castField := by
      dsimp only [new, old]
      rw [finRange_cast (List.length_map _).symm, List.filter_map]
      simp only [castField, Function.comp_def, Fin.val_cast, List.getElem?_map, recursiveSlot_map]
    change pres.nIhs j₀.val c₀.val = new.length ∧ (∀ q : Fin new.length, _)
    refine ⟨?_, ?_⟩
    · change pres.nIhs j₀.val c₀.val = old.length at count
      simpa only [selected, List.length_map] using count
    intro q
    let q₀ : Fin old.length := ⟨q.val, by simpa [selected] using q.isLt⟩
    have fieldAt : new[q].val = old[q₀].val := by
      simp only [selected, Fin.getElem_fin, List.getElem_map, castField, Fin.val_cast, q₀]
    obtain ⟨is, exitAt, domEq, idxEq⟩ := presented q₀
    let member := pres.targets j₀.val c₀.val q₀.val
    have argAt : ((argss.map (List.map mapExpr))[new[q].val]?).getD [] =
        ((argss[old[q₀].val]?).getD []).map mapExpr := by
      rw [fieldAt, List.getElem?_map]
      cases argss[old[q₀].val]? <;> rfl
    have lengths : ((bodies.map (List.map mapExpr)).map List.length).sum = (bodies.map List.length).sum := by
      simp [List.map_map, Function.comp_def]
    let argsS := (argss[old[q₀].val]?).getD []
    let argsT := ((argss.map (List.map mapExpr))[new[q].val]?).getD []
    have argsSame : argsT = argsS.map mapExpr := argAt
    change exits[old[q₀].val]? = some (.recursive member is) at exitAt
    change pres.domains j₀.val c₀.val q₀.val =
      closeDomains (nf j₀.val c₀.val) old[q₀].val bodies.length (bodies.map List.length).sum argsS at domEq
    change pres.indices j₀.val c₀.val q₀.val =
      is.map (closeToRule (nf j₀.val c₀.val) old[q₀].val bodies.length
        (bodies.map List.length).sum argsS.length) at idxEq
    refine ⟨is.map mapExpr, ?_, ?_, ?_⟩
    · change (exits.map (SrcExit.mapHead f))[new[q].val]? = some (.recursive member (is.map mapExpr))
      rw [fieldAt, List.getElem?_map, exitAt]
      rfl
    · change (pres.domains j₀.val c₀.val q₀.val).map mapExpr =
        closeDomains (nf j.val c.val) new[q].val (bodies.map (List.map mapExpr)).length
          ((bodies.map (List.map mapExpr)).map List.length).sum argsT
      simp only [domEq, fieldAt, List.length_map, lengths, argsSame]
      exact closeDomains_mapHead f _ _ _ _ _
    · change (pres.indices j₀.val c₀.val q₀.val).map mapExpr = (is.map mapExpr).map
        (closeToRule (nf j.val c.val) new[q].val (bodies.map (List.map mapExpr)).length
          ((bodies.map (List.map mapExpr)).map List.length).sum argsT.length)
      rw [lengths]
      simp only [idxEq, fieldAt, List.length_map, argsSame, List.map_map,
        Function.comp_def, mapExpr, closeToRule_mapHead]
      rfl

end Leap.ModuleTheory
