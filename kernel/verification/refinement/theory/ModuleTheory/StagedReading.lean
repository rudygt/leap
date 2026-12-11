module

public import ModuleTheory.References
public import ModuleTheory.RowTransport
public import SessionTheory.Inductive.Coherence

@[expose] public section

/-! # Transport of a certified staged reading -/

set_option autoImplicit false

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement
open Leap.SessionTheory

namespace Leap.ModuleTheory

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {pre₁ : punitEnv.as ⟶ E₁.as} {pre₂ : punitEnv.as ⟶ E₂.as}

/-- The placed tree retains the certified projection readings. Coherence at
the target stage supplies the universal conversion for that same tree. -/
theorem certifiedTypedRead_placed {r : HeadRen ζ₁ ζ₂} {ιB : IndSig}
    {I : Inductive ζ₁ ιB} {J : Inductive ζ₂ ιB}
    (hBase : EnvMap E₁ E₂ r)
    (baseSeed : r.apply ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₁.sigs) =
      (Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₂.sigs)
    (wfTarget : EnvWF E₂) (wellFormedBlock : InductiveBlockWF E₂ J)
    {K₁ : HeadRuleSet (ζ₁.snoc (.inductive ιB))} {K₂ : HeadRuleSet (ζ₂.snoc (.inductive ιB))}
    (hE : EnvMap (E₁.snoc (.inductive I)) (E₂.snoc (.inductive J)) (r.liftSelf (.inductive ιB)))
    (stageTarget : K₂ = stageFRules ∨ K₂ = stageCRules ∨ K₂ = stageR0Rules)
    (hK : MapsToHeadRen K₁ (r.liftSelf (.inductive ιB)) K₂)
    {next₁ : punitEnv.as ⟶ (E₁.snoc (.inductive I)).as}
    {next₂ : punitEnv.as ⟶ (E₂.snoc (.inductive J)).as}
    {a b : Cells Nat} {ρ : Reloc} {root : Nat}
    {B₁ : BindingTable Nat (E₁.snoc (.inductive I)) next₁}
    {B₂ : BindingTable Nat (E₂.snoc (.inductive J)) next₂}
    (placed : TreePlaced a b ρ root)
    (bindings : TreeBindingsPlaced a ρ root B₁ B₂ (r.liftSelf (.inductive ιB)))
    {ps : List Nat} {hn : ps.Nodup} (hm : (ps.map ρ.name).Nodup)
    {n m : Nat} {Ξ : LocalTele (ζ₁.snoc (.inductive ιB)) ps.length n m}
    {free : Nat → Option (Var n)}
    {t : Expr (ζ₁.snoc (.inductive ιB)) ps.length n}
    {T : Expr (ζ₁.snoc (.inductive ιB)) ps.length m}
    (ctx : CtxWFR (E₁.snoc (.inductive I)) K₁ Ξ.toCtx)
    (read : Leap.SessionTheory.TypedReadC id E₁ pre₁ I K₁ B₁ a.node a.level ps hn Ξ free root t T) :
    let hlen : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
    let extended := r.liftSelf (.inductive ιB)
    let Ξ' := arityTele hlen (localTeleMapHead extended Ξ)
    let t' := arityExpr hlen (t.mapHead extended)
    Leap.SessionTheory.TypedReadC id E₂ pre₂ J K₂ B₂ b.node b.level
      (ps.map ρ.name) hm Ξ' free (ρ.node root) t' (arityExpr hlen (T.mapHead extended)) := by
  dsimp only
  obtain ⟨reading, typing, context⟩ :=
    certifiedReadTyping_placed hBase baseSeed hE hK placed bindings hm ctx read
  exact Leap.SessionTheory.typedReadC_of_exprDenotesC id wfTarget wellFormedBlock stageTarget context reading typing

/-- The family-stage binding selected for a constructor operand follows
placement, including a failed family test that uses the predecessor route. -/
theorem certifiedFamilyRead_placed {Ws Wt : TWorld} {φ : Placement → Placement}
    (m : WMor Ws Wt φ) (wf : EnvWF Wt.E) {ι : IndSig} {I : Inductive Ws.ζ ι}
    (blockWF : InductiveBlockWF Ws.E I)
    {ρ : Reloc} {source target : Capture Nat} {root : Nat}
    (tree : TreePlaced source.cells target.cells ρ root)
    (refs : TreeRefsPlaced φ ρ source target root)
    {occS occT : Nat → Placement} (occ : ∀ s : Fin ι.nsorts, occT s.val = φ (occS s.val))
    {decor : IndBlockDecor (Ws.E.snoc (.inductive I)) .here}
    {B₁ : BindingTable Nat (Ws.E.snoc (.inductive I)) (Env.Prefix.trans Ws.pre (.step .refl))}
    {B₂ : BindingTable Nat (Wt.E.snoc (.inductive (inductiveMapHead m.ρ I)))
      (Env.Prefix.trans Wt.pre (.step .refl))}
    {famS famT : Nat → Fin ι.nsorts → Prop} {spellS spellT : Lean.Name → Fin ι.nsorts → Prop}
    (familyS : FamilyStageTableAt (TWorld.pubAt Ws source) I decor occS famS spellS B₁)
    (familyT : FamilyStageTableAt (TWorld.pubAt Wt target) (inductiveMapHead m.ρ I)
      (indBlockDecorMapHead (m.ρ.liftSelf (.inductive ι)) decor) occT famT spellT B₂)
    (fam : ∀ n, TreeDeclOperand source.cells root n → ∀ s, famT (ρ.decl n) s ↔ famS n s)
    (spell : ∀ k, TreeSpelling source.cells root k → ∀ s, spellT k s ↔ spellS k s)
    {ps : List Nat} {hs : ps.Nodup} (ht : (ps.map ρ.name).Nodup)
    {t T : Expr (Ws.ζ.snoc (.inductive ι)) ps.length 0}
    (read : TypedReadC id Ws.E Ws.pre I stageFRules B₁ source.cells.node source.cells.level
      ps hs .nil (fun _ => none) root t T) :
    let hlen : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
    let extended := m.ρ.liftSelf (.inductive ι)
    TypedReadC id Wt.E Wt.pre (inductiveMapHead m.ρ I) stageFRules B₂ target.cells.node target.cells.level
      (ps.map ρ.name) ht .nil (fun _ => none) (ρ.node root)
      (arityExpr hlen (t.mapHead extended)) (arityExpr hlen (T.mapHead extended)) := by
  dsimp only
  have mapped : EnvMap (Ws.E.snoc (.inductive I)) (Wt.E.snoc (.inductive (inductiveMapHead m.ρ I)))
      (m.ρ.liftSelf (.inductive ι)) :=
    EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive (inductiveMapHead m.ρ I)) m.env rfl
  have bindings := RefsPlacedAt.family m refs occ rfl familyS familyT fam spell
  have placed := certifiedTypedRead_placed m.env m.seed wf (inductiveBlockWF_mapHead m.env blockWF)
    mapped (.inl rfl) (MapsToHeadRen.noRec_liftSelf m.ρ) (Ξ := .nil) tree bindings ht (by constructor) read
  have arityNil {u v : Nat} (h : u = v) :
      arityTele h (.nil : LocalTele (Wt.ζ.snoc (.inductive ι)) u 0 0) = .nil := by
    cases h
    rfl
  simpa only [localTeleMapHead, arityNil] using placed

/-- The expected constructor type uses the same permutation and
transported written-field telescope as the target decoration. -/
theorem submittedCtorType_placed {r : HeadRen ζ₁ ζ₂} {ι : IndSig} {I : Inductive ζ₁ ι}
    (env : EnvMap E₁ E₂ r) {decor : IndBlockDecor (E₁.snoc (.inductive I)) .here}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {type : Expr (ζ₁.snoc (.inductive ι)) ι.nlevels 0}
    (read : TypeEqR (E₁.snoc (.inductive I)) stageFRules .nil type
      (ctorHeadSpec (E₁.snoc (.inductive I)) .here s c Level.param
        (decor.ctorPerm (.inl s) c) (decor.srcFields (.inl s) c)).type) :
    let J := inductiveMapHead r I
    let extended := r.liftSelf (.inductive ι)
    let target : IndBlockDecor (E₂.snoc (.inductive J)) .here := indBlockDecorMapHead extended decor
    TypeEqR (E₂.snoc (.inductive J)) stageFRules .nil (type.mapHead extended)
      (ctorHeadSpec (E₂.snoc (.inductive J)) .here s c Level.param
        (target.ctorPerm (.inl s) c) (target.srcFields (.inl s) c)).type := by
  dsimp only
  have mapped : EnvMap (E₁.snoc (.inductive I)) (E₂.snoc (.inductive (inductiveMapHead r I)))
      (r.liftSelf (.inductive ι)) :=
    EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive (inductiveMapHead r I)) env rfl
  have moved := typeEqR_mapHead mapped (MapsToHeadRen.noRec_liftSelf r) read
  rw [ctorHeadSpec_type_mapHead mapped] at moved
  exact moved

/-- The recursor signature transports at the constructor stage and at the
completed block, with the same relocated reading in both judgments. -/
theorem generatedSignature_placed {r : HeadRen ζ₁ ζ₂} {ι : IndSig} {I : Inductive ζ₁ ι}
    (env : EnvMap E₁ E₂ r)
    (seed : r.apply ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₁.sigs) =
      (Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₂.sigs)
    (wf : EnvWF E₂) (blockWF : InductiveBlockWF E₁ I)
    {next₁ : punitEnv.as ⟶ (E₁.snoc (.inductive I)).as}
    {next₂ : punitEnv.as ⟶ (E₂.snoc (.inductive (inductiveMapHead r I))).as}
    {B₁ : BindingTable Nat (E₁.snoc (.inductive I)) next₁}
    {B₂ : BindingTable Nat (E₂.snoc (.inductive (inductiveMapHead r I))) next₂}
    {decor : IndBlockDecor (E₁.snoc (.inductive I)) .here} {idx : ι.SortIdx}
    {a b : Cells Nat} {ρ : Reloc} {root : Nat} {ps : List Nat} {nd : ps.Nodup}
    (placed : TreePlaced a b ρ root)
    (bindings : TreeBindingsPlaced a ρ root B₁ B₂ (r.liftSelf (.inductive ι)))
    (nd' : (ps.map ρ.name).Nodup)
    {R : Expr (ζ₁.snoc (.inductive ι)) ps.length 0} {u : Level ps.length}
    {ls : Fin ι.nlevels → Level ps.length} {l : Level ps.length}
    (read : TypedReadC id E₁ pre₁ I stageCRules B₁ a.node a.level ps nd .nil (fun _ => none)
      root R (.sort u))
    (stageEq : TypeEqR (E₁.snoc (.inductive I)) stageCRules .nil R
      (recrHeadSpecWithPerm (E₁.snoc (.inductive I)) .here idx ls l decor).type)
    (fullEq : TypeEqR (E₁.snoc (.inductive I)) .all .nil R
      (recrHeadSpecWithPerm (E₁.snoc (.inductive I)) .here idx ls l decor).type) :
    let len : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
    let extended := r.liftSelf (.inductive ι)
    let target := E₂.snoc (.inductive (inductiveMapHead r I))
    let expected := (recrHeadSpecWithPerm target .here idx
      (fun j => arityLevel len (ls j)) (arityLevel len l) (indBlockDecorMapHead extended decor)).type
    let term := arityExpr len (R.mapHead extended)
    TypedReadC id E₂ pre₂ (inductiveMapHead r I) stageCRules B₂ b.node b.level
      (ps.map ρ.name) nd' .nil (fun _ => none) (ρ.node root) term (.sort (arityLevel len u)) ∧
    TypeEqR target stageCRules .nil term expected ∧ TypeEqR target .all .nil term expected := by
  dsimp only
  let extended := r.liftSelf (.inductive ι)
  have mapped : EnvMap (E₁.snoc (.inductive I)) (E₂.snoc (.inductive (inductiveMapHead r I))) extended :=
    EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive (inductiveMapHead r I)) env rfl
  have move := certifiedTypedRead_placed env seed wf (inductiveBlockWF_mapHead env blockWF)
    mapped (.inr (.inl rfl)) (stageCRules_liftSelf r) placed bindings nd' (by constructor) read
  have len : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
  have sortCast (l : Level ps.length) :
      arityExpr len (.sort l : Expr (ζ₂.snoc (.inductive ι)) ps.length 0) = .sort (arityLevel len l) := by
    unfold arityExpr arityLevel
    generalize (ps.map ρ.name).length = n at len
    cases len
    rfl
  have carry {v : Nat} (h : ps.length = v) {K : HeadRuleSet (ζ₂.snoc (.inductive ι))}
      (typed : TypeEqR (E₂.snoc (.inductive (inductiveMapHead r I))) K .nil (R.mapHead extended)
        (recrHeadSpecWithPerm (E₂.snoc (.inductive (inductiveMapHead r I))) .here idx ls l
          (indBlockDecorMapHead extended decor)).type) :
      TypeEqR (E₂.snoc (.inductive (inductiveMapHead r I))) K .nil (arityExpr h (R.mapHead extended))
        (recrHeadSpecWithPerm (E₂.snoc (.inductive (inductiveMapHead r I))) .here idx
          (fun j => arityLevel h (ls j)) (arityLevel h l) (indBlockDecorMapHead extended decor)).type := by
    cases h
    exact typed
  refine ⟨?_, ?_, ?_⟩
  · simpa only [localTeleMapHead, arityTele_nil, Expr.mapHead, sortCast] using move
  · have h := typeEqR_mapHead mapped (stageCRules_liftSelf r) stageEq
    rw [recrHeadSpecWithPerm_type_mapHead mapped] at h
    exact carry len h
  · have h := typeEqR_mapHead mapped (MapsToHeadRen.all_right .all extended) fullEq
    rw [recrHeadSpecWithPerm_type_mapHead mapped] at h
    exact carry len h

/-- The placed rule keeps its staged and completed readings and computes
against the mapped redex in the mapped written context. -/
theorem generatedRuleTyping_placed {r : HeadRen ζ₁ ζ₂} {ι : IndSig} {I : Inductive ζ₁ ι}
    (env : EnvMap E₁ E₂ r)
    (seed : r.apply ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₁.sigs) =
      (Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₂.sigs)
    (wf : EnvWF E₂) (blockWF : InductiveBlockWF E₁ I)
    {next₁ : punitEnv.as ⟶ (E₁.snoc (.inductive I)).as}
    {next₂ : punitEnv.as ⟶ (E₂.snoc (.inductive (inductiveMapHead r I))).as}
    {stage₁ full₁ : BindingTable Nat (E₁.snoc (.inductive I)) next₁}
    {stage₂ full₂ : BindingTable Nat (E₂.snoc (.inductive (inductiveMapHead r I))) next₂}
    {decor : IndBlockDecor (E₁.snoc (.inductive I)) .here} {idx : ι.SortIdx} {c : Fin (ι.allNctors idx)}
    {a b : Cells Nat} {ρ : Reloc} {root : Nat} {ps : List Nat} {nd : ps.Nodup}
    (placed : TreePlaced a b ρ root)
    (stageBindings : TreeBindingsPlaced a ρ root stage₁ stage₂ (r.liftSelf (.inductive ι)))
    (fullBindings : TreeBindingsPlaced a ρ root full₁ full₂ (r.liftSelf (.inductive ι)))
    (nd' : (ps.map ρ.name).Nodup)
    {rhs : Expr (ζ₁.snoc (.inductive ι)) ps.length 0}
    {ls : Fin ι.nlevels → Level ps.length} {l : Level ps.length}
    (staged : TypedReadC id E₁ pre₁ I stageR0Rules stage₁ a.node a.level ps nd .nil (fun _ => none)
      root rhs (publicRuleRedexPiType (E₁.snoc (.inductive I)) .here ls l decor idx c))
    (completed : TypedRead id (E₁.snoc (.inductive I)) .all full₁ a.node a.level ps nd .nil (fun _ => none)
      root rhs (publicRuleRedexPiType (E₁.snoc (.inductive I)) .here ls l decor idx c))
    (computes : (E₁.snoc (.inductive I))[publicRuleRedexCtx (E₁.snoc (.inductive I)) .here ls l decor idx c] ⊢
      rhs.wkClosed.apps (fun v => .var v) ≡ publicRuleSaturatedRedex (E₁.snoc (.inductive I)) .here ls l decor idx c :
      publicRuleRedexRet (E₁.snoc (.inductive I)) .here ls decor idx c) :
    let len : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
    let extended := r.liftSelf (.inductive ι)
    let target := E₂.snoc (.inductive (inductiveMapHead r I))
    let d : IndBlockDecor target .here := indBlockDecorMapHead extended decor
    let ls' := fun j => arityLevel len (ls j)
    let l' := arityLevel len l
    let expected := publicRuleRedexPiType target .here ls' l' d idx c
    let term := arityExpr len (rhs.mapHead extended)
    TypedReadC id E₂ pre₂ (inductiveMapHead r I) stageR0Rules stage₂ b.node b.level
      (ps.map ρ.name) nd' .nil (fun _ => none) (ρ.node root) term expected ∧
    TypedRead id target .all full₂ b.node b.level
      (ps.map ρ.name) nd' .nil (fun _ => none) (ρ.node root) term expected ∧
    target[publicRuleRedexCtx target .here ls' l' d idx c] ⊢
      term.wkClosed.apps (fun v => .var v) ≡ publicRuleSaturatedRedex target .here ls' l' d idx c :
      publicRuleRedexRet target .here ls' d idx c := by
  dsimp only
  let extended := r.liftSelf (.inductive ι)
  let target := E₂.snoc (.inductive (inductiveMapHead r I))
  let d : IndBlockDecor target .here := indBlockDecorMapHead extended decor
  have mapped : EnvMap (E₁.snoc (.inductive I)) target extended :=
    EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive (inductiveMapHead r I)) env rfl
  have targetWF := inductiveBlockWF_mapHead env blockWF
  have targetEnvWF : EnvWF target := .snoc wf (.inductive targetWF)
  have len : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
  have expectedMap :
      (publicRuleRedexPiType (E₁.snoc (.inductive I)) .here ls l decor idx c).mapHead
        (r.liftSelf (.inductive ι)) = publicRuleRedexPiType target .here ls l d idx c := by
    exact publicRuleRedexPiType_mapHead mapped .here ls l decor idx c
  have expectedCast {v : Nat} (h : ps.length = v) :
      arityExpr h (publicRuleRedexPiType target .here ls l d idx c) =
        publicRuleRedexPiType target .here (fun j => arityLevel h (ls j)) (arityLevel h l) d idx c := by
    cases h
    rfl
  have first := certifiedTypedRead_placed env seed wf targetWF mapped (.inr (.inr rfl))
    (stageR0Rules_liftSelf r) placed stageBindings nd' (by constructor) staged
  have second := typedRead_placed mapped targetEnvWF (Ξ := .nil) placed fullBindings nd' (by constructor) completed
  have reduces := defeq_mapHead mapped computes
  rw [publicRuleRedexCtx_mapHead mapped, publicRuleRedexRet_mapHead mapped,
    publicRuleSaturatedRedex_mapHead mapped, expr_apps_mapHead, expr_wkClosed_mapHead] at reduces
  refine ⟨?_, ?_, ?_⟩
  · simpa only [localTeleMapHead, arityTele_nil, expectedMap, expectedCast] using first
  · have expectedMap' :
        (publicRuleRedexPiType (E₁.snoc (.inductive I)) .here ls l decor idx c).mapHead extended =
          publicRuleRedexPiType target .here ls l d idx c := expectedMap
    simpa only [localTeleMapHead, arityTele_nil, expectedMap', expectedCast] using second
  · exact ruleRedexSat_arity len (fun _ => rfl) rfl reduces

end Leap.ModuleTheory
