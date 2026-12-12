module

public import ModuleTheory.HeadTransport
import Mathlib.Tactic.FinCases

/-! # Inductive kernel syntax under renaming of environment positions -/

@[expose] public section

namespace Metalean.Checker.Value

def KHead.renumber (f : Nat → Nat) : KHead → KHead
  | .ind p s ls => .ind (f p) s ls
  | .ctor p s c ls => .ctor (f p) s c ls
  | .recr p s ls l => .recr (f p) s ls l
  | .quot p k ls => .quot (f p) k ls

def KStrPos.renumber (f : Nat → Nat) (p : KStrPos) : KStrPos :=
  ⟨f p.natPos, f p.listPos, f p.charPos, f p.charOfNatPos, f p.stringOfListPos⟩

def KExpr.renumber (f : Nat → Nat) : KExpr → KExpr
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .const p ls => .const (f p) ls
  | .head h => .head (h.renumber f)
  | .ind p s ls ps is =>
    .ind (f p) s ls (ps.attach.map fun ⟨e, _⟩ => e.renumber f)
      (is.attach.map fun ⟨e, _⟩ => e.renumber f)
  | .ctor p s c ls ps fds rs =>
    .ctor (f p) s c ls (ps.attach.map fun ⟨e, _⟩ => e.renumber f)
      (fds.attach.map fun ⟨e, _⟩ => e.renumber f) (rs.attach.map fun ⟨e, _⟩ => e.renumber f)
  | .recr p s ls l ps ms mins is maj =>
    .recr (f p) s ls l (ps.attach.map fun ⟨e, _⟩ => e.renumber f)
      (ms.attach.map fun ⟨e, _⟩ => e.renumber f) (mins.attach.map fun ⟨e, _⟩ => e.renumber f)
      (is.attach.map fun ⟨e, _⟩ => e.renumber f) (maj.renumber f)
  | .quot p l α r => .quot (f p) l (α.renumber f) (r.renumber f)
  | .quotMk p l α r a => .quotMk (f p) l (α.renumber f) (r.renumber f) (a.renumber f)
  | .quotLift p l₁ l₂ α r β g h a =>
    .quotLift (f p) l₁ l₂ (α.renumber f) (r.renumber f) (β.renumber f) (g.renumber f)
      (h.renumber f) (a.renumber f)
  | .quotInd p l α r β g a =>
    .quotInd (f p) l (α.renumber f) (r.renumber f) (β.renumber f) (g.renumber f) (a.renumber f)
  | .natLit p n => .natLit (f p) n
  | .strLit p s => .strLit (p.renumber f) s
  | .proj u p s i e => .proj (f u) (f p) s i (e.renumber f)
  | .app g a => .app (g.renumber f) (a.renumber f)
  | .lam t b => .lam (t.renumber f) (b.renumber f)
  | .forallE t b => .forallE (t.renumber f) (b.renumber f)
  | .letE t v b => .letE (t.renumber f) (v.renumber f) (b.renumber f)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Array.sizeOf_lt_of_mem ‹_›; omega)

def KField.renumber (f : Nat → Nat) (k : KField) : KField :=
  { k with type := k.type.renumber f }

def KRecField.renumber (f : Nat → Nat) (k : KRecField) : KRecField :=
  { k with tele := k.tele.map (·.renumber f), indices := k.indices.map (·.renumber f) }

def KCtor.renumber (f : Nat → Nat) (k : KCtor) : KCtor :=
  ⟨k.ordinary.map (·.renumber f), k.recursive.map (·.renumber f), k.targetIndices.map (·.renumber f)⟩

def KAuxCtor.renumber (f : Nat → Nat) (k : KAuxCtor) : KAuxCtor :=
  { k with ihTele := k.ihTele.map (·.map (·.renumber f)),
           ihIndices := k.ihIndices.map (·.map (·.renumber f)) }

def KAuxSort.renumber (f : Nat → Nat) (k : KAuxSort) : KAuxSort :=
  { k with containerPos := f k.containerPos, params := k.params.map (·.renumber f),
           ctors := k.ctors.map (·.renumber f) }

def KInductive.renumber (f : Nat → Nat) (k : KInductive) : KInductive :=
  { k with params := k.params.map (·.renumber f), indices := k.indices.map (·.map (·.renumber f)),
           ctors := k.ctors.map (·.map (·.renumber f)), auxSorts := k.auxSorts.map (·.renumber f) }

end Metalean.Checker.Value

namespace Metalean

def HeadRen.pos {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂) (p : Nat) : Nat :=
  ((ζ₁.lookup p).map fun x => (r.apply x.2).position).getD p

theorem HeadRen.lookup_pos {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂) {p : Nat}
    {sig : Sig} {η : Head ζ₁ sig} (h : ζ₁.lookup p = some ⟨sig, η⟩) :
    ζ₂.lookup (r.pos p) = some ⟨sig, r.apply η⟩ := by
  simpa only [HeadRen.pos, h, Option.map_some, Option.getD_some] using
    Sigs.lookup_position (r.apply η)

end Metalean

namespace Layered.Check

open CategoryTheory Metalean Metalean.Checker.Value

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {r : HeadRen ζ₁ ζ₂} {ℓ k : Nat}

private def mapSpec (r : HeadRen ζ₁ ζ₂) (H : HeadSpec ζ₁ ℓ) : HeadSpec ζ₂ ℓ :=
  ⟨H.arity, H.tele.mapHead r, H.body.mapHead r, H.ret.mapHead r⟩

private theorem mapSpec_term (H : HeadSpec ζ₁ ℓ) :
    (mapSpec r H).term = H.term.mapHead r :=
  (ctx_lam_mapHead r H.body H.tele).symm

private theorem quotSpec_map (hE : EnvMap E₁ E₂ r) (η : Head ζ₁ .quot) (kind : KQuotKind)
    (ls : List (Level ℓ)) {H : HeadSpec ζ₁ ℓ}
    (hH : quotHeadSpec E₁ η kind ls = some H) :
    quotHeadSpec E₂ (r.apply η) kind ls = some (mapSpec r H) := by
  cases kind <;> rcases ls with _ | ⟨u, _ | ⟨v, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [quotHeadSpec, Option.some.injEq, reduceCtorEq] at hH ⊢
  all_goals
    subst H
    simp [mapSpec, Ctx.mapHead, Tele.map, Quot.relType, Quot.compatType, Quot.eqApp, Quot.motiveType,
      Quot.minorType, Quot.minorQuotMk, Expr.appList, Expr.mapHead, Expr.prop, hE.get_eqHead η]
  all_goals
    constructor <;> (funext i; fin_cases i <;> rfl)

private theorem kHead_denotes_renumber (hE : EnvMap E₁ E₂ r) {h : KHead} {H : HeadSpec ζ₁ ℓ}
    (hd : KHead.Denotes E₁ ℓ h H) :
    KHead.Denotes E₂ ℓ (h.renumber r.pos) (mapSpec r H) := by
  cases hd with
  | @ind _ _ ι η _ rls hs hlu hls hdls =>
    have spec : mapSpec r (indHeadSpec E₁ η ⟨_, hs⟩ fun j => ⟦rls j⟧) =
        indHeadSpec E₂ (r.apply η) ⟨_, hs⟩ (fun j => ⟦rls j⟧) := by
      simp only [mapSpec, indHeadSpec, Inductive.argTele, Ctx.mapHead_append,
        Ctx.mapHead_instL, hE.get_block, inductiveMapHead, Expr.mapHead]
    rw [spec]
    exact .ind hs (r.lookup_pos hlu) hls hdls
  | @ctor _ _ _ ι η _ rls hs hc hlu hls hdls =>
    have spec : mapSpec r (canonCtorHeadSpec E₁ η ⟨_, hs⟩ ⟨_, hc⟩ fun j => ⟦rls j⟧) =
        canonCtorHeadSpec E₂ (r.apply η) ⟨_, hs⟩ ⟨_, hc⟩ (fun j => ⟦rls j⟧) := by
      simp only [mapSpec, canonCtorHeadSpec, ctorHeadSpec, Ctx.mapHead_append,
        Ctx.mapHead_instL, ctx_castEnd_mapHead, ctor_fieldTele_mapHead, ctor_targetIndex_mapHead,
        hE.get_block, inductiveMapHead, Expr.mapHead]
    rw [spec]
    exact .ctor hs hc (r.lookup_pos hlu) hls hdls
  | @recr _ _ ι η s _ _ rls rl hlu hs hls hdls hdl =>
    have tele : (E₁.allRecrTele η s (fun j => ⟦rls j⟧) ⟦rl⟧).mapHead r =
        E₂.allRecrTele (r.apply η) s (fun j => ⟦rls j⟧) ⟦rl⟧ := by
      simp only [Env.allRecrTele, Env.primaryCaseBinders, Env.auxCaseBinders, Ctx.mapHead_snoc,
        Ctx.mapHead_append, Ctx.mapHead_instL, ctx_ofTypes_mapHead, primaryMotiveBinders_mapHead hE,
        auxMotiveBinders_mapHead hE, env_allCaseFnType_mapHead hE,
        env_allIndexTele_mapHead hE, hE.get_block, inductiveMapHead, inductive_sortType_mapHead,
        Expr.mapHead_wkN, Expr.mapHead]
      refine congrArg (fun x => Tele.snoc x _) (congrArg (fun x => x ++ _) ?_)
      refine congrArg₂ (· ++ ·) (congrArg (fun x => _ ++ x) ?_) ?_
      · congr 1; funext tag; congr 1; funext t; cases t <;> rfl
      · congr 1; funext tag; congr 1; funext t; cases t <;> rfl
    have spec : mapSpec r (recrHeadSpec E₁ η s (fun j => ⟦rls j⟧) ⟦rl⟧) =
        recrHeadSpec E₂ (r.apply η) s (fun j => ⟦rls j⟧) ⟦rl⟧ := by
      simp only [mapSpec, recrHeadSpec, tele, Expr.mapHead, IndSig.recrBody,
        inductive_motiveResult_mapHead]
    rw [spec]
    exact .recr (r.lookup_pos hlu) hs hls hdls hdl
  | @quot _ η kind _ rls _ hlu hls hdls hH =>
    exact .quot (r.lookup_pos hlu) hls hdls (quotSpec_map hE η kind _ hH)

private theorem natLit_mapHead (η : Head ζ₁ (.inductive Nat.sig)) (n : Nat) :
    (Expr.natLit η n : Expr ζ₁ ℓ k).mapHead r = Expr.natLit (r.apply η) n := by
  induction n <;> simp_all [Expr.mapHead, Expr.natLit, Fin.fun_vecEmpty, Fin.const_fin_one]

private theorem charList_mapHead (ηNat : Head ζ₁ (.inductive Nat.sig))
    (ηList : Head ζ₁ (.inductive List.sig)) (ηChar : Head ζ₁ (.inductive Char.sig))
    (ηOfNat : Head ζ₁ (.const .def 0)) (cs : List Char) :
    (Expr.charList ηNat ηList ηChar ηOfNat cs : Expr ζ₁ ℓ k).mapHead r =
      Expr.charList (r.apply ηNat) (r.apply ηList) (r.apply ηChar) (r.apply ηOfNat) cs := by
  induction cs <;> simp_all [Expr.mapHead, Expr.charList, natLit_mapHead, Fin.fun_vecEmpty,
    Fin.const_fin_one]

theorem kExpr_denotes_renumber (hE : EnvMap E₁ E₂ r) {e : KExpr} {t : Expr ζ₁ ℓ k}
    (h : KExpr.Denotes E₁ ℓ k e t) :
    KExpr.Denotes E₂ ℓ k (e.renumber r.pos) (t.mapHead r) := by
  induction h with
  | bvar hlt => simpa only [KExpr.renumber, Expr.mapHead] using KExpr.Denotes.bvar hlt
  | sort hl => simpa only [KExpr.renumber, Expr.mapHead] using KExpr.Denotes.sort hl
  | const hlu hsz hls =>
    simpa only [KExpr.renumber, Expr.mapHead] using KExpr.Denotes.const (r.lookup_pos hlu) hsz hls
  | head hd =>
    simpa only [KExpr.renumber, expr_wkClosed_mapHead, mapSpec_term] using
      KExpr.Denotes.head (kHead_denotes_renumber hE hd)
  | ind hs hlu hls hdls hps _ his _ ihps ihis =>
    unfold KExpr.renumber
    exact .ind hs (r.lookup_pos hlu) hls hdls (by simpa using hps)
      (fun p => by simp only [Array.getElem_map, Array.getElem_attach]; exact ihps p)
      (by simpa using his)
      (fun i => by simp only [Array.getElem_map, Array.getElem_attach]; exact ihis i)
  | ctor hs hc hlu hls hdls hps _ hfds _ hrec _ ihps ihfds ihrec =>
    unfold KExpr.renumber
    exact .ctor hs hc (r.lookup_pos hlu) hls hdls
      (by simpa using hps) (fun p => by simp only [Array.getElem_map, Array.getElem_attach]; exact ihps p)
      (by simpa using hfds) (fun f => by simp only [Array.getElem_map, Array.getElem_attach]; exact ihfds f)
      (by simpa using hrec) (fun f => by simp only [Array.getElem_map, Array.getElem_attach]; exact ihrec f)
  | recr hlu hs hls hdls hdl hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    unfold KExpr.renumber
    exact .recr (r.lookup_pos hlu) hs hls hdls hdl
      (by simpa using hps) (fun p => by simp only [Array.getElem_map, Array.getElem_attach]; exact ihps p)
      (by simpa using hms) (fun t => by simp only [Array.getElem_map, Array.getElem_attach]; exact ihms t)
      (by simpa using hmins)
      (fun t c => by simp only [Array.getElem_map, Array.getElem_attach]; exact ihmins t c)
      (by simpa using his) (fun i => by simp only [Array.getElem_map, Array.getElem_attach]; exact ihis i)
      ihmaj
  | quot hlu hl _ _ ihα ihr => unfold KExpr.renumber; exact .quot (r.lookup_pos hlu) hl ihα ihr
  | quotMk hlu hl _ _ _ ihα ihr iha =>
    unfold KExpr.renumber
    exact .quotMk (r.lookup_pos hlu) hl ihα ihr iha
  | quotLift hlu hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    unfold KExpr.renumber
    exact .quotLift (r.lookup_pos hlu) hl₁ hl₂ ihα ihr ihβ ihf ihh iha
  | quotInd hlu hl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    unfold KExpr.renumber
    exact .quotInd (r.lookup_pos hlu) hl ihα ihr ihβ ihf iha
  | natLit hlu =>
    rw [KExpr.renumber, natLit_mapHead]
    exact .natLit (r.lookup_pos hlu)
  | strLit hN hL hC hON hOL =>
    simpa only [KExpr.renumber, Expr.strLit, Expr.stringOfList, Expr.mapHead, charList_mapHead,
      Fin.fun_vecEmpty] using KExpr.Denotes.strLit (r.lookup_pos hN) (r.lookup_pos hL)
      (r.lookup_pos hC) (r.lookup_pos hON) (r.lookup_pos hOL)
  | proj hs hi hluU hlu hfi hOK _ ihe =>
    rw [KExpr.renumber, canonicalProjTerm_mapHead hE]
    exact .proj hs hi (r.lookup_pos hluU) (r.lookup_pos hlu) hfi (genericProjOK_mapHead hE hOK) ihe
  | app _ _ ihf iha => unfold KExpr.renumber; exact .app ihf iha
  | lam _ _ iht ihb => unfold KExpr.renumber; exact .lam iht ihb
  | forallE _ _ iht ihb => unfold KExpr.renumber; exact .forallE iht ihb
  | letE _ _ _ iht ihv ihb => unfold KExpr.renumber; exact .letE iht ihv ihb

private theorem kTele_denotes_renumber (hE : EnvMap E₁ E₂ r) {a b : Nat}
    {kt : Array KExpr} {Δ : Ctx ζ₁ ℓ a b} (h : KTele.Denotes E₁ ℓ a b kt Δ) :
    KTele.Denotes E₂ ℓ a b (kt.map (·.renumber r.pos)) (Δ.mapHead r) where
  size := by simpa only [Array.size_map] using h.size
  entries j hj := by
    simp only [Array.getElem_map, ctx_entry_mapHead]
    exact kExpr_denotes_renumber hE (h.entries j hj)

private theorem kField_denotes_renumber (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} {nfields : Nat} {kf : KField} {fd : Field ζ₁ ι nfields}
    (h : KField.Denotes E₁ kf fd) :
    KField.Denotes E₂ (kf.renumber r.pos) (fieldMapHead r fd) where
  type := kExpr_denotes_renumber hE h.type
  level := h.level

private theorem kRecField_denotes_renumber (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} {η : Head ζ₁ (.inductive ι)} {nfields arity : Nat} {target : ι.SortIdx}
    {krf : KRecField} {rf : RecField ζ₁ ι nfields arity target}
    (h : KRecField.Denotes E₁ η krf rf) :
    KRecField.Denotes E₂ (r.apply η) (krf.renumber r.pos) (recFieldMapHead r rf) where
  targetEq := h.targetEq
  tele := kTele_denotes_renumber hE h.tele
  indicesSize := by simpa only [KRecField.renumber, Array.size_map] using h.indicesSize
  indices i := by
    simp only [KRecField.renumber, Array.getElem_map, recFieldMapHead, ← expr_mapHead_instSelf]
    exact kExpr_denotes_renumber hE (h.indices i)

private theorem kCtor_denotes_renumber (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} {η : Head ζ₁ (.inductive ι)} {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts ι.nnested} {kc : KCtor} {ctor : Ctor ζ₁ ι s csig}
    (h : KCtor.Denotes E₁ η kc ctor) :
    KCtor.Denotes E₂ (r.apply η) (kc.renumber r.pos) (ctorMapHead r ctor) where
  ordinarySize := by simpa only [KCtor.renumber, Array.size_map] using h.ordinarySize
  ordinary f := by
    simp only [KCtor.renumber, Array.getElem_map, ctorMapHead]
    exact kField_denotes_renumber hE (h.ordinary f)
  recursiveSize := by simpa only [KCtor.renumber, Array.size_map] using h.recursiveSize
  recursive f := by
    simp only [KCtor.renumber, Array.getElem_map, ctorMapHead]
    exact kRecField_denotes_renumber hE (h.recursive f)
  targetSize := by simpa only [KCtor.renumber, Array.size_map] using h.targetSize
  targetIndices i := by
    simp only [KCtor.renumber, Array.getElem_map, ctorMapHead]
    exact kExpr_denotes_renumber hE (h.targetIndices i)

private theorem kAuxCtor_denotes_renumber (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} {η : Head ζ₁ (.inductive ι)} {a : Fin ι.nnested}
    {asig : AuxCtorSig ι.nsorts ι.nnested} {kac : KAuxCtor} {ac : AuxCtor ζ₁ ι a asig}
    (h : KAuxCtor.Denotes E₁ η kac ac) :
    KAuxCtor.Denotes E₂ (r.apply η) (kac.renumber r.pos) (auxCtorMapHead r ac) where
  ctorNfieldsEq := h.ctorNfieldsEq
  ctorNrecFieldsEq := h.ctorNrecFieldsEq
  ihFieldPosSize := h.ihFieldPosSize
  ihFieldPos := h.ihFieldPos
  ihTargetSize := h.ihTargetSize
  ihTarget := h.ihTarget
  ihTeleSize := by simpa only [KAuxCtor.renumber, Array.size_map] using h.ihTeleSize
  ihTele f := by
    simp only [KAuxCtor.renumber, Array.getElem_map, auxCtorMapHead, ← ctx_mapHead_instSelf]
    exact kTele_denotes_renumber hE (h.ihTele f)
  ihIndicesSize := by simpa only [KAuxCtor.renumber, Array.size_map] using h.ihIndicesSize
  ihIndicesRow f := by
    simpa only [KAuxCtor.renumber, Array.getElem_map, Array.size_map] using h.ihIndicesRow f
  ihIndices f i := by
    simp only [KAuxCtor.renumber, Array.getElem_map, auxCtorMapHead, ← expr_mapHead_instSelf]
    exact kExpr_denotes_renumber hE (h.ihIndices f i)

private theorem kAuxSort_denotes_renumber (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} {η : Head ζ₁ (.inductive ι)} {a : Fin ι.nnested}
    {kaux : KAuxSort} {aux : AuxSort ζ₁ ι a} (h : KAuxSort.Denotes E₁ η kaux aux) :
    KAuxSort.Denotes E₂ (r.apply η) (kaux.renumber r.pos) (auxSortMapHead r aux) where
  containerLookup := r.lookup_pos h.containerLookup
  sortEq := h.sortEq
  nindicesEq := h.nindicesEq
  levelsSize := h.levelsSize
  levels := h.levels
  paramsSize := by simpa only [KAuxSort.renumber, auxSortMapHead, Array.size_map] using h.paramsSize
  params q := by
    simp only [KAuxSort.renumber, Array.getElem_map, auxSortMapHead, ← expr_mapHead_instSelf]
    exact kExpr_denotes_renumber hE (h.params q)
  ctorsSize := by simpa only [KAuxSort.renumber, Array.size_map] using h.ctorsSize
  ctors c := by
    simp only [KAuxSort.renumber, Array.getElem_map, auxSortMapHead]
    exact kAuxCtor_denotes_renumber hE (h.ctors c)

theorem kInductive_renumbered (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} {η : Head ζ₁ (.inductive ι)} {kI : KInductive} {I : Inductive ζ₁ ι}
    (h : KInductive.Denotes E₁ η kI I) :
    KInductive.Denotes E₂ (r.apply η) (kI.renumber r.pos) (inductiveMapHead r I) where
  nlevelsEq := h.nlevelsEq
  params := kTele_denotes_renumber hE h.params
  indicesSize := by simpa only [KInductive.renumber, Array.size_map] using h.indicesSize
  indices s := by
    simp only [KInductive.renumber, Array.getElem_map, inductiveMapHead]
    exact kTele_denotes_renumber hE (h.indices s)
  level := h.level
  ctorsSize := by simpa only [KInductive.renumber, Array.size_map] using h.ctorsSize
  ctorsRow s := by
    simpa only [KInductive.renumber, Array.getElem_map, Array.size_map] using h.ctorsRow s
  ctors s c := by
    simp only [KInductive.renumber, Array.getElem_map, inductiveMapHead]
    exact kCtor_denotes_renumber hE (h.ctors s c)
  auxSize := by simpa only [KInductive.renumber, Array.size_map] using h.auxSize
  auxSorts a := by
    simp only [KInductive.renumber, Array.getElem_map, inductiveMapHead]
    exact kAuxSort_denotes_renumber hE (h.auxSorts a)

end Layered.Check
