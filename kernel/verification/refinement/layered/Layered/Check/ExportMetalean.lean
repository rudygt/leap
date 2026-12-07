import Layered.Check.DeclareFrames
import Layered.Check.M1Coupling
import Layered.Check.ExportWorld
import Layered.Check.InductiveEndToEnd

/-!
# Logical Soundness of a Block with Supplied Recursors

A block with supplied recursors is admitted logically as the block with generated recursors: the declaration
step of the generated block carries over to the world the block leaves, read with the omitted recursors
dropped from the binding table (`ExportWorld.lean`). The rows the block keeps avoid the omitted names: a kind
names only inductive types and constructors, which the binding table never resolves to an omitted recursor;
an old row reads over the binding table before the block, which resolves no fresh name; and the block's own
rows are validated after the omitted recursors are removed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean Metalean.Checker.Value CategoryTheory
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A name the binding table resolves to a coordinate other than a recursor's is none of the names `D` that
all have recursor rows. -/
theorem not_omitted_of_coord {W : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop} {L : LogicalWorld}
    (hL : WorldAgreesC W g K L) {D : U32 → Prop}
    (hrec : ∀ c, D c → ∃ d, W.decl c = some d ∧
      ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind)
    {m : U32} {occ : Occurrence} {rc : RoleCoord (ζ := L.ζ)} (hres : L.B.resolve m = some occ)
    (hco : L.B.coord occ = some rc) (hnr : ∀ {ι : IndSig} (η : Head L.ζ (.inductive ι)) (s : ι.SortIdx), rc ≠ .recr η s) :
    ¬ D m := by
  intro hm
  obtain ⟨d, hd, np, ni, nm, nmin, rules, k, ind, hk⟩ := hrec m hm
  have hrr : RowReadsAsC L d occ := hL.declSound m d occ hd hres
  obtain ⟨rc', _, _, _, hco', _, _, _, _, _, _, _, hrecC, _⟩ := hrr
  obtain ⟨ι, η, s, -, -, -, hrc, -⟩ := hrecC np ni nm nmin rules k ind hk
  rw [hco] at hco'
  cases hco'
  exact hnr η s hrc

/-- The rows a block with supplied recursors keeps, other than supplied and omitted recursors, avoid the
omitted names `D` in their terms and kinds, given the readings of the world of the generated block and of
the world before the block. -/
theorem export_kept {W₀ W : Layered.Nbe.World} {g₀ g : GenContextC} {K₀ K : U32 → Prop} {L₀ L : LogicalWorld}
    {T₀ T : term.Terms} {ev₀ : env.Environment} {rows RG : U32 → Option env.Decl} {recs : List inductive.Rec}
    {omitted : List U32}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀) (hL : WorldAgreesC W g K L)
    (hE₀ : EnvOK T₀ ev₀ synthetic.Context.LIVE rows)
    (hW₀ : ∀ n, W₀.decl n = (rows n).map declInfo) (hW : ∀ n, W.decl n = (RG n).map declInfo)
    (hL₀n : L₀.nodes = arenaCell T₀.scope.nodes) (hLn : L.nodes = arenaCell T.scope.nodes)
    (hx : ArenaExtends T₀.scope.nodes T.scope.nodes)
    (hOld : ∀ n dRaw occ, rows n = some dRaw → L.B.resolve n = some occ → L₀.B.resolve n = some occ)
    (hfresh : ∀ c ∈ omitted, rows c = none)
    (hrec : ∀ c ∈ omitted, ∃ d, RG c = some d ∧
      ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind)
    (hnew : ∀ n d, RG n = some d → rows n ≠ some d → (∀ a ∈ recs, a.d.name ≠ n) → n ∉ omitted →
      (∃ raw, RawTermDenotes L.nodes d.ty raw) ∧
      (∀ raw, RawTermDenotes L.nodes d.ty raw → ∀ c, ConstIn c raw → c ∉ omitted) ∧
      (∀ val hints, d.kind ≠ .Definition val hints) ∧
      (∀ np ni nm nmin rules k ind, d.kind ≠ .Recursor np ni nm nmin rules k ind)) :
    ∀ n d occ, (∀ a ∈ recs, a.d.name ≠ n) → n ∉ omitted → RG n = some d →
      L.B.resolve n = some occ →
      (∃ raw, RawTermDenotes L.nodes d.ty raw ∧ ∀ c, ConstIn c raw → c ∉ omitted) ∧
      (∀ val hints, d.kind = .Definition val hints →
        ∃ raw, RawTermDenotes L.nodes val raw ∧ ∀ c, ConstIn c raw → c ∉ omitted) ∧
      (∀ np ni ctors rec refl nst all res idx, d.kind = .Inductive np ni ctors rec refl nst all res idx →
        ∀ c ∈ ctors.val, c ∉ omitted) ∧
      (∀ ind np nf, d.kind = .Constructor ind np nf → ind ∉ omitted) ∧
      (∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
        ind ∉ omitted ∧ ∀ r ∈ rules.val, r.ctor ∉ omitted ∧
          ∃ raw, RawTermDenotes L.nodes r.rhs raw ∧ ∀ c, ConstIn c raw → c ∉ omitted) := by
  intro n d occ hnr hno hd hres
  have hrecW : ∀ c, c ∈ omitted → ∃ d, W.decl c = some d ∧
      ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind := fun c hc => by
    obtain ⟨d, hd, hk⟩ := hrec c hc
    exact ⟨declInfo d, by rw [hW, hd]; rfl, hk⟩
  have hWd : W.decl n = some (declInfo d) := by rw [hW, hd]; rfl
  obtain ⟨rc, _, _, _, _, _, _, _, _, _, hind, hctor, hrecC, _⟩ := hL.declSound n _ occ hWd hres
  -- a term of an old row avoids the omitted names: it reads over the binding table before the block
  have avoidOld : ∀ {e : U32} {ps : List U32} {hnd' : ps.Nodup} {e₀ : Expr L₀.ζ ps.length 0},
      ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels ps hnd' .nil (fun _ => none) e e₀ → TermClosed T₀ e →
      ∃ raw, RawTermDenotes L.nodes e raw ∧ ∀ c, ConstIn c raw → c ∉ omitted := by
    rintro e ps hnd' e₀ hde ⟨raw, hr, -⟩
    refine ⟨raw, by rw [hLn]; exact hr.mono hx, fun c hc hco => ?_⟩
    obtain ⟨occc, hoc⟩ := exprDenotes_constIn_resolve hde raw (by rw [hL₀n]; exact hr) c hc
    obtain ⟨dc, hdc, -⟩ := hL₀.resolveSafe c occc hoc
    rw [hW₀, hfresh c hco] at hdc
    cases hdc
  have notOm : ∀ {m : U32} {occ' : Occurrence} {rc' : RoleCoord (ζ := L.ζ)}, L.B.resolve m = some occ' →
      L.B.coord occ' = some rc' →
      (∀ {ι : IndSig} (η : Head L.ζ (.inductive ι)) (s : ι.SortIdx), rc' ≠ .recr η s) → m ∉ omitted :=
    fun hr hc hn => not_omitted_of_coord hL (D := (· ∈ omitted)) hrecW hr hc hn
  by_cases hold : rows n = some d
  · -- an old row
    have hres₀ := hOld n d occ hold hres
    have hW₀d : W₀.decl n = some (declInfo d) := by rw [hW₀, hold]; rfl
    obtain ⟨d', hd', hsafe⟩ := hL₀.resolveSafe n occ hres₀
    rw [hW₀d] at hd'
    cases hd'
    obtain ⟨rc₀, hnd₀, ty₀, u₀, _, hden₀, _, _, _, hdef₀, _, _, hrec₀, _⟩ := hL₀.declSound n _ occ hW₀d hres₀
    refine ⟨avoidOld hden₀ (hE₀.tyClosed n d hold), fun val hints hk => ?_, ?_, ?_, ?_⟩
    · obtain ⟨v₀, hdv, -⟩ := hdef₀ val hints hk hsafe
      exact avoidOld hdv (hE₀.valueClosed n d val hints hold hk)
    · intro np ni ctors rec refl nst all res idx hk c hc
      obtain ⟨ι, η, s, dec, -, -, -, -, -, ⟨hct, hcs⟩, -⟩ := hind np ni ctors rec refl nst all res idx hk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨occC, hrC, hcC⟩ := hcs j hj
      exact notOm hrC hcC (fun _ _ h => by cases h)
    · intro ind np nf hk
      obtain ⟨ι, η, s, c, occInd, -, hrI, hcI, -⟩ := hctor ind np nf hk
      exact notOm hrI hcI (fun _ _ h => by cases h)
    · intro np ni nm nmin rules k ind hk
      obtain ⟨ι, η, sSort, dec, occInd, hps, -, -, hrI, hcI, -, -, -, -, -, hrules⟩ :=
        hrecC np ni nm nmin rules k ind hk
      obtain ⟨ι₀, η₀, sSort₀, dec₀, occInd₀, hps₀, -, -, -, -, -, -, -, -, -, hrules₀⟩ :=
        hrec₀ np ni nm nmin rules k ind hk
      refine ⟨?_, fun r hr => ⟨?_, ?_⟩⟩
      · rcases sSort with s | a
        · exact notOm hrI hcI (fun _ _ h => by cases h)
        · exact notOm hrI hcI (fun _ _ h => by cases h)
      · obtain ⟨c, occC, -, -, hrC, hcC, -⟩ := hrules r hr
        rcases sSort with s | a
        · exact notOm hrC hcC (fun _ _ h => by cases h)
        · exact notOm hrC hcC.1 (fun _ _ h => by cases h)
      · obtain ⟨c, occC, rhs₀, -, -, -, hdr, -⟩ := hrules₀ r hr
        exact avoidOld hdr (hE₀.rhsClosed n d np ni nm nmin rules k ind r hold hk hr)
  · -- a row of the block
    obtain ⟨⟨raw, hr⟩, hav, hndef, hnrec⟩ := hnew n d hd hold hnr hno
    refine ⟨⟨raw, hr, hav raw hr⟩, fun val hints hk => absurd hk (hndef val hints), ?_, ?_,
      fun np ni nm nmin rules k ind hk => absurd hk (hnrec np ni nm nmin rules k ind)⟩
    · intro np ni ctors rec refl nst all res idx hk c hc
      obtain ⟨ι, η, s, dec, -, -, -, -, -, ⟨hct, hcs⟩, -⟩ := hind np ni ctors rec refl nst all res idx hk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨occC, hrC, hcC⟩ := hcs j hj
      exact notOm hrC hcC (fun _ _ h => by cases h)
    · intro ind np nf hk
      obtain ⟨ι, η, s, c, occInd, -, hrI, hcI, -⟩ := hctor ind np nf hk
      exact notOm hrI hcI (fun _ _ h => by cases h)

#print axioms export_kept

/-- A native result names only constants the world declares safely: the reserved `Bool` constructors. -/
theorem nativeResult_name_declared {W : Layered.Nbe.World} {op : native.Op} {x y : Nat} {bname : U32}
    {cls : nbe.Class} (h : NativeResult W op x y (.neutral (.const bname List.nil cls) List.nil)) :
    ∃ d, W.decl bname = some d := by
  cases op <;> simp only [NativeResult] at h <;> try (cases h)
  all_goals
    split at h <;>
    · obtain ⟨b, ⟨-, d, hd, -⟩, c, -, hv⟩ := h
      cases hv
      exact ⟨d, hd⟩

/-- The world a block with supplied recursors leaves agrees with the logical world of the block with
generated recursors once the omitted recursors are dropped, given that the world of the generated block
agrees with it and the rows the block keeps avoid the omitted names. -/
theorem export_world_agrees_of_gen {W₀ Wo : Layered.Nbe.World} {g₀ g : GenContextC} {K₀ K : U32 → Prop}
    {L₀ L : LogicalWorld} {T₀ T4 T : term.Terms} {ev₀ : env.Environment}
    {rows R4 : U32 → Option env.Decl} {dsSup dsMeta decls : List env.Decl} {recs : List inductive.Rec}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hL : WorldAgreesC { Wo with decl := fun n => (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
      Function.update r d.name (some d)) R4 n).map declInfo } g K L)
    (hE₀ : EnvOK T₀ ev₀ synthetic.Context.LIVE rows) (hW₀ : ∀ n, W₀.decl n = (rows n).map declInfo)
    (hWo : ∀ n, Wo.decl n = (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
      (fun n => if n ∈ omittedNames decls recs then none else
        dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n) n).map declInfo)
    (hWn : ∀ e, Wo.node e = arenaCell T.scope.nodes e.val)
    (hL₀n : L₀.nodes = arenaCell T₀.scope.nodes) (hLn : L.nodes = arenaCell T.scope.nodes)
    (hLs : L.srcLevels = arenaCell T.u.levels)
    (hx : ArenaExtends T₀.scope.nodes T.scope.nodes) (hN4 : ArenaExtends T4.scope.nodes T.scope.nodes)
    (hOld : ∀ n dRaw occ, rows n = some dRaw → L.B.resolve n = some occ → L₀.B.resolve n = some occ)
    (hfresh : ∀ g ∈ decls, rows g.name = none)
    (hDeclRec : ∀ g ∈ decls, ∃ np ni nm nmin rules k ind, g.kind = .Recursor np ni nm nmin rules k ind)
    (hSup : List.Forall₂ (SuppliedRow decls) recs dsSup) (hsupNodup : (recs.map (·.d.name)).Nodup)
    (hmeta : ∀ dm ∈ dsMeta, dm.name ∉ omittedNames decls recs ∧ ∀ a ∈ recs, dm.name ≠ a.d.name)
    (hR4 : ∀ g ∈ decls, R4 g.name = some g)
    (hcert : ∀ a ∈ recs, SuppliedRecCert (arenaCell T4.scope.nodes) T decls a)
    (hrecs : ∀ a ∈ recs, a.d.«partial» = false ∧ a.d.params.val.Nodup)
    (hdeclF : ∀ g ∈ decls, g.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
      g.kind = .Recursor np ni nm nmin rules k ind →
        ind ∉ omittedNames decls recs ∧ ∀ r ∈ rules.val, r.ctor ∉ omittedNames decls recs)
    (hsupAvoid : ∀ a ∈ recs, (∀ raw, RawTermDenotes (arenaCell T4.scope.nodes) a.d.ty raw → ∀ c, ConstIn c raw →
        c ∉ omittedNames decls recs) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ raw,
        RawTermDenotes (arenaCell T4.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw → c ∉ omittedNames decls recs)
    (hsupDec : ∀ a ∈ recs, (∃ raw, RawTermDenotes (arenaCell T4.scope.nodes) a.d.ty raw) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∃ raw,
        RawTermDenotes (arenaCell T4.scope.nodes) r.rhs raw)
    (hnew : ∀ n d, dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        R4 n = some d → rows n ≠ some d → (∀ a ∈ recs, a.d.name ≠ n) → n ∉ omittedNames decls recs →
      (∃ raw, RawTermDenotes L.nodes d.ty raw) ∧
      (∀ raw, RawTermDenotes L.nodes d.ty raw → ∀ c, ConstIn c raw → c ∉ omittedNames decls recs) ∧
      (∀ val hints, d.kind ≠ .Definition val hints) ∧
      (∀ np ni nm nmin rules k ind, d.kind ≠ .Recursor np ni nm nmin rules k ind))
    (hspell : ∀ sp ∈ builtinSpellings, ¬ DroppedSpelling g (· ∈ omittedNames decls recs) sp) :
    WorldAgreesC Wo g K (L.drop (· ∈ omittedNames decls recs) (DroppedSpelling g (· ∈ omittedNames decls recs))) := by
  have hom : ∀ c ∈ omittedNames decls recs, ∃ gd ∈ decls, gd.name = c := fun c hc => by
    obtain ⟨hc1, -⟩ := List.mem_filter.mp hc
    obtain ⟨gd, hgd, rfl⟩ := List.mem_map.mp hc1
    exact ⟨gd, hgd, rfl⟩
  have hgen : ∀ c ∈ omittedNames decls recs,
      dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 c =
        R4 c := fun c hc =>
    foldl_update_eq_of_forall_ne (·.name) id dsMeta R4 c (fun dm hdm he => (hmeta dm hdm).1 (he ▸ hc))
  refine export_world_agrees hL rfl rfl rfl rfl rfl rfl (fun _ => rfl) hWo (fun e => by rw [← hWn]) hLn hLs hN4
    hSup hsupNodup hmeta hR4 hcert hrecs hdeclF hsupAvoid hsupDec ?_ hspell ?_
  · exact export_kept (recs := recs) hL₀ hL hE₀ hW₀ (fun _ => rfl) hL₀n hLn hx hOld
      (fun c hc => by obtain ⟨gd, hgd, rfl⟩ := hom c hc; exact hfresh gd hgd)
      (fun c hc => by
        obtain ⟨gd, hgd, rfl⟩ := hom c hc
        exact ⟨gd, by rw [hgen _ hc]; exact hR4 gd hgd, hDeclRec gd hgd⟩)
      hnew
  · intro op x y bname cls hres hbo
    obtain ⟨d, hd⟩ := nativeResult_name_declared hres
    rw [hWo] at hd
    have hfe := foldl_update_eq_of_forall_ne (fun d : env.Decl => d.name) id dsMeta
      (fun n => if n ∈ omittedNames decls recs then none else
        dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n)
      bname (fun dm hdm he => (hmeta dm hdm).1 (he ▸ hbo))
    simp only [id] at hfe
    rw [hfe] at hd
    simp [hbo] at hd

/-- The declaration step of a block with generated recursors carries over to the world the block with
supplied recursors leaves, read with the omitted recursors dropped, when the agreement of the generated
world gives that of the supplied one. -/
def exportStep {S₀ : CheckedWorld} {W Wo : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {D : U32 → Prop} {S : Lean.Name → Prop} (st : DeclStreamStep S₀ ⟨W, g, K, L⟩)
    (hwa : WorldAgreesC S₀.W S₀.g S₀.K S₀.L → WorldAgreesC W g K L → WorldAgreesC Wo g K (L.drop D S)) :
    DeclStreamStep S₀ ⟨Wo, g, K, L.drop D S⟩ :=
  ⟨st.stepPre, st.preEq, fun h => hwa h (st.preserves h)⟩

#print axioms export_world_agrees_of_gen

/-- The rows the block keeps that are neither old nor recursors are its types and constructors: their types
decode and avoid the omitted names, as `validate_all` checked them after the omitted recursors were
removed, and they are no definitions or recursors. -/
theorem export_new_rows {T₀ T : term.Terms} {outEnv : env.Environment} {rows : U32 → Option env.Decl}
    {inds : List inductive.Ind} {ctors : List inductive.Ctor} {recs : List inductive.Rec}
    {ds dsMeta dsSup decls : List env.Decl} {np : Usize} {recursive reflexive : Bool} {nested : Usize}
    {names : Slice U32} {res : U32} {ils : List U32}
    (hds : List.Forall₂ (IndRow np recursive names res) (inds.zip ils) ds)
    (hMeta : List.Forall₂ (MetaRow recursive reflexive nested res) (inds.zip ils) dsMeta)
    (hSup : List.Forall₂ (SuppliedRow decls) recs dsSup) (hsupNodup : (recs.map (·.d.name)).Nodup)
    (hmeta : ∀ dm ∈ dsMeta, dm.name ∉ omittedNames decls recs ∧ ∀ a ∈ recs, dm.name ≠ a.d.name)
    (hR4 : ∀ g ∈ decls, (decls.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
      (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) g.name =
          some g)
    (hrowsE : EnvRows outEnv (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
      (fun n => if n ∈ omittedNames decls recs then none else
        dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (decls.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                Function.update r c.d.name (some (ctorRow np c)))
              (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) n)))
    (hav : ∀ n ∈ blockNames inds ctors recs, ∀ d, env.Environment.get outEnv n = Result.ok (.Ok d) →
      ∀ raw, RawTermDenotes (arenaCell T.scope.nodes) d.ty raw → ∀ c, ConstIn c raw → c ∉ omittedNames decls recs)
    (hcI : ∀ i ∈ inds, TermClosed T₀ i.d.ty) (hcC : ∀ c ∈ ctors, TermClosed T₀ c.d.ty)
    (hx : ArenaExtends T₀.scope.nodes T.scope.nodes) :
    ∀ n d, dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (decls.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
              Function.update r c.d.name (some (ctorRow np c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) n =
          some d →
      rows n ≠ some d → (∀ a ∈ recs, a.d.name ≠ n) → n ∉ omittedNames decls recs →
      (∃ raw, RawTermDenotes (arenaCell T.scope.nodes) d.ty raw) ∧
      (∀ raw, RawTermDenotes (arenaCell T.scope.nodes) d.ty raw → ∀ c, ConstIn c raw → c ∉ omittedNames decls recs) ∧
      (∀ val hints, d.kind ≠ .Definition val hints) ∧
      (∀ np ni nm nmin rules k ind, d.kind ≠ .Recursor np ni nm nmin rules k ind) := by
  intro n d hd hold hnr hno
  have hRE := export_rows_cases (omitted := omittedNames decls recs) hSup hsupNodup hmeta hR4 n
  have hget : env.Environment.get outEnv n = Result.ok (.Ok d) := by
    refine (env_get_rows hrowsE n d).mpr ?_
    rcases hRE with ⟨hom, -⟩ | ⟨-, ⟨a, ha, -, -, -, -, -, rfl, -⟩ | ⟨-, heq⟩⟩
    · exact absurd hom hno
    · exact absurd rfl (hnr a ha)
    · rw [heq]; exact hd
  have fin : ∀ (ty : U32) (k : env.Kind), d.ty = ty → d.kind = k → n ∈ blockNames inds ctors recs →
      TermClosed T₀ ty → (∀ val hints, k ≠ .Definition val hints) →
      (∀ np ni nm nmin rules kk ind, k ≠ .Recursor np ni nm nmin rules kk ind) →
      (∃ raw, RawTermDenotes (arenaCell T.scope.nodes) d.ty raw) ∧
      (∀ raw, RawTermDenotes (arenaCell T.scope.nodes) d.ty raw → ∀ c, ConstIn c raw → c ∉ omittedNames decls recs) ∧
      (∀ val hints, d.kind ≠ .Definition val hints) ∧
      (∀ np ni nm nmin rules k ind, d.kind ≠ .Recursor np ni nm nmin rules k ind) := by
    rintro ty k rfl rfl hbn ⟨raw, hr, -⟩ hk1 hk2
    exact ⟨⟨raw, hr.mono hx⟩, hav n hbn d hget, hk1, hk2⟩
  have hbI : ∀ i ∈ inds, i.d.name ∈ blockNames inds ctors recs := fun i hi =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hi))
  rcases foldl_update_mem_or (fun d : env.Decl => d.name) id dsMeta _ n d hd with ⟨dm, hdm, hdn, rfl⟩ | ⟨hR4n, -⟩
  · obtain ⟨⟨i, il⟩, hik, ident, rfl⟩ := forall₂_left_exists hMeta.flip _ hdm
    have hi : i ∈ inds := (List.of_mem_zip hik).1
    subst hdn
    exact fin _ _ rfl rfl (hbI i hi) (hcI i hi) (fun _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
  rcases foldl_update_mem_or (fun d : env.Decl => d.name) id decls _ n d hR4n with ⟨g, hg, hgn, rfl⟩ | ⟨hC, -⟩
  · refine absurd (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hg, hgn⟩, ?_⟩) hno
    exact List.all_eq_true.mpr fun a ha => bne_iff_ne.mpr (hnr a ha)
  rcases foldl_update_mem_or (fun c : inductive.Ctor => c.d.name) (ctorRow np) ctors _ n d hC with
    ⟨c, hc, hcn, rfl⟩ | ⟨hD, -⟩
  · subst hcn
    exact fin _ _ rfl rfl (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc))) (hcC c hc)
      (fun _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
  rcases foldl_update_mem_or (fun d : env.Decl => d.name) id ds rows n d hD with ⟨dd, hdd, hddn, rfl⟩ | ⟨hrow, -⟩
  · obtain ⟨⟨i, il⟩, hik, nv, ident, -, rfl⟩ := forall₂_left_exists hds.flip _ hdd
    have hi : i ∈ inds := (List.of_mem_zip hik).1
    subst hddn
    exact fin _ _ rfl rfl (hbI i hi) (hcI i hi) (fun _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
  · exact absurd hrow hold

#print axioms export_new_rows

/-- **End-to-end soundness of an NDJSON inductive record with supplied recursors** (`inductive::add` with
`BlockRecords::Export`): on a safe non-nested block, besides every certificate and physical invariant of
`inductive_add_export_generate_inner`, given the Metalean block data of the block with generated recursors
over the world of its generated rows (as `inductive_add_typed_metalean_sound` takes it), and that every
builtin spelling resolves to an old row or to one of the block's types and constructors, the world the block
leaves agrees with the logical world that adds the block, with the omitted recursors dropped from its binding
table, and the declaration stream steps to it. -/
theorem inductive_add_export_metalean_sound
    (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame) (hbv : BuiltinsValidateFrame)
    (hauth : AuthorizedMono) (hccr : ComputationRulesFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {v : json.Value}
    {kn knOut : nbe.Known}
    (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (unpacked : input.env.name_map.flat = none) (idle : input.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash input.views.local = Result.ok 0#usize)
    (checks : HolderOK input.t input.env input.checks.verdict_known input.checks.native)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (guard : ∀ W' ev', NativeOK W' ⟨input.checks, ev'⟩ → StoreInv W' Ghost.init input.checks ev')
    (hntI : NameTablesOK input.env) (hT : IngestTablesOK input) (hV : VisibleOK input) (hdcI : DepClosed input)
    (h : inductive.add input v = Result.ok (.Ok (), out))
    (hKOut : nbe.Known.new out.env synthetic.Context.LIVE = Result.ok knOut)
    {g₀ : GenContextC} {K₀ : U32 → Prop} {L₀ : LogicalWorld}
    (hL₀ : WorldAgreesC (staticWorld input.t input.env synthetic.Context.LIVE kn) g₀ K₀ L₀)
    (hL₀nd : L₀.nodes = arenaCell input.t.scope.nodes)
    (hL₀src : L₀.srcLevels = arenaCell input.t.u.levels) :
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (recs : alloc.vec.Vec inductive.Rec) (input1 recorded input3 : parse.Input)
      (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested) (inp2 out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (i0 : inductive.Ind),
      -- the block, its header and the check-block front:
      (inductive.check_block input1 inds ctors header (.Export recs) = Result.ok (.Ok (), out) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = false → DeclFacts input1.t input1.env i.d) ∧
      (∀ c ∈ ctors.val, (c.d.unsafe_ = false → DeclFacts input1.t input1.env c.d) ∧ c.fields.val ≤ 2 ^ 32) ∧
      (∀ r ∈ recs.val, r.d.unsafe_ = false → DeclFacts input1.t input1.env r.d) ∧
      (∀ r ∈ recs.val, r.d.«partial» = false ∧ r.d.params.val.Nodup) ∧
      header.names.val = inds.val.map (·.d.name) ∧
      header.np.val < 2 ^ 32 ∧
      input1 = { input with t := input1.t } ∧ input1.t.scope = input.t.scope ∧
      ArenaExtends input.t.scope.nodes input1.t.scope.nodes ∧
      ArenaExtends input.t.u.levels input1.t.u.levels ∧
      parse.Input.record_package_verdicts input1 = Result.ok recorded ∧ recorded.env = input1.env ∧
      arenaCell recorded.t.scope.nodes = arenaCell input1.t.scope.nodes ∧
      arenaCell recorded.t.u.levels = arenaCell input1.t.u.levels ∧
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input1.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input1.t c.d.ty) ∧
      (∀ rc ∈ recs.val, TermClosed input1.t rc.d.ty ∧
        ∀ np ni nm nmin rules k ind, rc.d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, TermClosed input1.t rule.rhs) ∧
      (blockNames inds.val ctors.val recs.val).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val recs.val, env.Environment.taken input1.env n = Result.ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (arenaCell input1.t.scope.nodes) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input1.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false)
            (inductive.literal_has_occ input1.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.checks = recorded.checks ∧ ArenaExtends input1.env.names input3.env.names ∧
      EnvOK recorded.t input3.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input3.env synthetic.Context.LIVE = Result.ok kn ∧
      CachedContextOK input3 ∧ input3.context_reset = false ∧
      input3.context_source = (input3.env.synthetic_installs, input3.views.current, input3.views.generation) ∧
      input3.env.name_map.flat = none ∧ input3.views.current = none ∧
      storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash input3.views.local = Result.ok 0#usize ∧
      HolderOK input3.t input3.env input3.checks.verdict_known input3.checks.native ∧
      HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2 ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧
      StoreOK input3.t.u.levels input3.t.scope ∧ LevelArenaWF input3.t.u.levels ∧ InstOK input3.t ∧
      ArenaExtends input1.t.scope.nodes input3.t.scope.nodes ∧ ArenaExtends input1.t.u.levels input3.t.u.levels ∧
      (∃ input1' : parse.Input, input1'.t = recorded.t ∧ input1'.env = input1.env ∧ input1'.checks = recorded.checks ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) (.Export recs) = Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) ∧
      (∃ (nst : inductive.Nested) (inp1' : parse.Input),
        inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) = Result.ok (.Ok nst, inp1') ∧
        inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2))) ∧
      ((∀ i ∈ inds.val, i.d.unsafe_ = false) → (∀ c ∈ ctors.val, c.d.unsafe_ = false) →
        (∀ r ∈ recs.val, r.d.unsafe_ = false) → nst1.mapping.val = [] → nested = 0#usize ∧
        inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4) ∧
          inp2 = { input3 with t := inp2.t, checks := inp2.checks } ∧
          ArenaExtends input3.t.scope.nodes inp2.t.scope.nodes ∧ ArenaExtends input3.t.u.levels inp2.t.u.levels ∧
          StoreOK inp2.t.u.levels inp2.t.scope ∧ LevelArenaWF inp2.t.u.levels ∧ InstOK inp2.t ∧
          HolderOK inp2.t input3.env inp2.checks.verdict_known inp2.checks.native ∧
          ∃ G', StoreInv (staticWorld inp2.t input3.env input3.context input3.context.known) G' inp2.checks
            input3.env ∧

  ∃ (t : term.Terms) (levels params names recps : alloc.vec.Vec U32)
      (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))) (elim : U32) (b k : Bool)
      (ck0 ck1 ck2 ck3 ck4 ck5 ck7 ck8 : check.Checker) (before2 before3 : parse.Input) (t7 : term.Terms)
      (e7 : env.Environment) (p1 : PackageCapture { inp2 with t }) (p2 : PackageCapture before2)
      (p3 : PackageCapture before3) (p4 : PackageCapture { p3.taken with t := t7, env := e7, checks := ck5.en.s })
      (depCtx : synthetic.Context) (depInput declared checked : parse.Input) (without : alloc.vec.Vec env.Decl)
      (known : nbe.Known),
      -- the run of `generate_inner` at its captured stages:
      (names.val = inds.val.map (·.d.name) ∧
      term.Terms.param_levels inp2.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t) ∧
      check.Checker.with_safety p1.taken.t p1.taken.env p1.ctx p1.selected i0.d.params i0.d.unsafe_ = Result.ok ck0 ∧
      inductive.check_formers_and_domains ck0 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) i0.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (res, ils), ck1, params) ∧
      inductive.has_recursive_ctor ck1.en.t p1.taken.env (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref names) = Result.ok recursive ∧
      inductive.declare_checked_inductives { p1.taken with t := ck1.en.t, checks := ck1.en.s } (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) = Result.ok (.Ok (), before2) ∧
      check.Checker.continuing p2.taken.t p2.taken.env p2.ctx p2.selected i0.d.params i0.d.unsafe_
        ck1.en.locals ck1.en.local_binders = Result.ok ck2 ∧
      inductive.check_ctors ck2 (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) res
        (alloc.vec.Vec.deref names) .Positive = Result.ok (.Ok (reflexive, shapes), ck3) ∧
      inductive.declare_constructors { p2.taken with t := ck3.en.t, checks := ck3.en.s } (alloc.vec.Vec.deref ctors) i0.params =
        Result.ok (.Ok (), before3) ∧
      check.Checker.continuing p3.taken.t p3.taken.env p3.ctx p3.selected i0.d.params i0.d.unsafe_
        ck3.en.locals ck3.en.local_binders = Result.ok ck4 ∧
      inductive.eliminates_only_into_prop ck4 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref params) res = Result.ok (.Ok b, ck5) ∧
      (if Slice.len (alloc.vec.Vec.deref inds) = 1#usize then do
            let isZero ← universe.Terms.level_eq ck5.en.t res 0#u32
            if isZero then
              if Slice.len (alloc.vec.Vec.deref ctors) = 1#usize then do
                let ctor ← Slice.index_usize (alloc.vec.Vec.deref ctors) 0#usize
                Result.ok (ck5, decide (ctor.fields = 0#usize))
              else Result.ok (ck5, false)
            else Result.ok (ck5, false)
          else Result.ok (ck5, false)) = Result.ok (ck5, k) ∧
      (if b then Result.ok (ck5.en.t, p3.taken.env, i0.d.params, 0#u32) else do
            let (freshName, nextEnv) ← inductive.fresh_universe p3.taken.env (alloc.vec.Vec.deref i0.d.params)
            let recParams ← alloc.vec.Vec.insert i0.d.params 0#usize freshName
            let (elimLevel, nextTerms) ← term.Terms.level ck5.en.t (.Param freshName)
            Result.ok (nextTerms, nextEnv, recParams, elimLevel)) = Result.ok (t7, e7, recps, elim) ∧
      check.Checker.with_safety p4.taken.t p4.taken.env p4.ctx p4.selected recps i0.d.unsafe_ = Result.ok ck7 ∧
      inductive.recursor_declarations ck7 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref shapes) (alloc.vec.Vec.deref recnames)
        (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) k elim = Result.ok (.Ok decls, ck8) ∧
      parse.views.Input.context { p4.taken with t := ck8.en.t, checks := ck8.en.s } = Result.ok (depCtx, depInput) ∧
      synthetic.Context.impl.known depCtx = Result.ok known ∧
      inductive.dependencies.check depInput known (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref decls) = Result.ok (.Ok ()) ∧
      inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without ∧
      inductive.declare depInput (alloc.vec.Vec.deref without) = Result.ok (.Ok (), declared) ∧
      inductive.check_computation_rules declared (alloc.vec.Vec.deref decls) = Result.ok (.Ok (), checked) ∧
      inductive.install_rules checked (alloc.vec.Vec.deref decls) = Result.ok out4) ∧
  ∃ (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (pqs : List (U32 × RawTerm)) (ds : List env.Decl)
      (G3 : Ghost) (Δ3 : Ctx) (G5 : Ghost) (Δ5 : Ctx) (G7 : Ghost) (Δ7 : Ctx),
      -- the certificates of `generate_inner_ok`:
      (Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧ WorldExtends (staticWorld inp2.t inp2.env inp2.context inp2.context.known) (engineWorld ck1.en) ∧
      EnvOK ck1.en.t ck1.en.env ck1.en.context rows ∧
      (ck1.en.env = inp2.env ∧ ck3.en.env.name_map = inp2.env.name_map) ∧
      Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
      LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
      List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
      List.Forall₂ (fun l p => arenaCell ck1.en.t.u.levels l.val = some (.Param p)) levels.val i0.d.params.val ∧
      (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params i0.params.val
        ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
      (∀ S, NamesFresh (engineWorld ck1.en) S →
        (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c → S c = false) →
        ∀ (s : Fin inds.val.length),
        ∃ xs, xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
          FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params (fun c => S c = false)
            (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul ∧
          (∀ k (hk : k < xs.length) xi, arenaCell ck1.en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) →
            ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
          ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
            (decide (s.val = 0)) i0.params.val k (xs[k]'hk)) ∧
      (∀ (s : Fin inds.val.length),
        ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i) ∧
      GadgetsInv ck1.en.t rows ck1.gadgets ∧
      OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs ∧ params.val.length = i0.params.val ∧
      (recursive = false → ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (arenaCell ck1.en.t.scope.nodes) c.d.ty raw →
        ∀ a ∈ piDoms raw, ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ inp2.env (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true)
          (inductive.literal_has_occ inp2.env (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true) a) ∧
      (∀ i ∈ inds.val.take ils.val.length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
      ils.val.length = inds.val.length ∧
      (Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = p2.ctx ∧ ck3.en.known = p2.ctx.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) ∧
      LevelArenaWF ck3.en.t.u.levels ∧
      (p2.ctx = p1.ctx → WorldExtends (engineWorld ck1.en) (engineWorld ck3.en)) ∧
      ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes ∧
      ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
      Δ3.params = i0.d.params.val ∧ Δ3.unsafe_ = i0.d.unsafe_ ∧ Δ3.partial_ = false ∧
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
        ck0.en.context = p2.ctx ∧
        CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
          (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels)
          ul .Positive sh) ctors.val shapes.val ∧
      Inv (engineWorld ck5.en) G5 Δ5 ck5.en ∧
      LevelArenaWF ck5.en.t.u.levels ∧
      (p3.ctx = p2.ctx → WorldExtends (engineWorld ck3.en) (engineWorld ck5.en)) ∧
      ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes ∧
      ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
      Δ5.params = i0.d.params.val ∧ Δ5.unsafe_ = i0.d.unsafe_ ∧ Δ5.partial_ = false ∧
      (b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
        (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
          RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc ∧
          FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs)) ∧
      t7.scope = ck5.en.t.scope ∧ t7.instance_params = ck5.en.t.instance_params ∧
      ArenaExtends ck5.en.t.u.levels t7.u.levels ∧
      Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧ WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) ∧
      OuterOK (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
        ck7.en) ∧
      (ck7.en.«meta».val = [] ∧ ck7.en.t = t7 ∧
      ck7.en.env = e7 ∧ ck7.en.context = p4.ctx ∧
      (b = true → e7 = ck5.en.env ∧ t7 = ck5.en.t) ∧
      (b = false → ∃ n, inductive.fresh_universe ck5.en.env (alloc.vec.Vec.deref i0.d.params) = Result.ok (n, e7) ∧
        term.Terms.level ck5.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7)) ∧
      Δ7.params = recps.val ∧ (∀ i ∈ inds.val, i.d.ty.val < arenaLen ck7.en.t.scope.nodes) ∧
      (∀ i ∈ inds.val, RawScoped ck7.en.t.scope.nodes i.d.ty (fun _ => False)) ∧
      (∃ crs, List.Forall₂ (CtorRaw ck7.en.t.scope.nodes) (ctors.val.zip shapes.val) crs) ∧
      ctors.val.length = shapes.val.length ∧
      (k = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
        ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
      (b = true → elim = 0#u32 ∧ recps = i0.d.params) ∧
      (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
        recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
      StoreOK out4.t.u.levels out4.t.scope ∧ LevelArenaWF out4.t.u.levels ∧ InstOK out4.t ∧
      res.val < arenaLen out4.t.u.levels ∧
      ArenaExtends inp2.t.scope.nodes out4.t.scope.nodes ∧ ArenaExtends inp2.t.u.levels out4.t.u.levels ∧
      ArenaExtends ck5.en.t.scope.nodes out4.t.scope.nodes ∧ ArenaExtends ck5.en.t.u.levels out4.t.u.levels ∧
      ArenaExtends ck8.en.t.scope.nodes out4.t.scope.nodes ∧ ArenaExtends ck8.en.t.u.levels out4.t.u.levels ∧
      ArenaExtends ck7.en.t.u.levels ck8.en.t.u.levels ∧
      ArenaExtends inp2.env.names out4.env.names ∧ NameTablesOK out4.env ∧
      nbe.Known.new out4.env synthetic.Context.LIVE = nbe.Known.new inp2.env synthetic.Context.LIVE ∧
      (∀ W', NativeOK W' ⟨out4.checks, out4.env⟩ → StoreInv W' Ghost.init out4.checks out4.env) ∧
      (∀ d ∈ decls.val, RowOK out4.t out4.env d) ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) n = some d0) ∧
      EnvOK out4.t out4.env synthetic.Context.LIVE (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) ∧
      (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) ∧
      (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) ∧
      VerdictsFrom out4.checks inp2.checks inp2.base_verdicts ∧
      IndexExtends inp2.env.name_keys out4.env.name_keys ∧
      out4 = { depInput with
        t := out4.t
        env := out4.env
        checks := out4.checks
        context := out4.context
        context_source := out4.context_source
        context_reset := out4.context_reset
        generations := out4.generations }) ∧
      (∃ (selfRec : inductive.Recursors) (Pv Mv Miv : List (U32 × RawTerm))
          (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
          (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))),
        selfRec.names = recnames.slice ∧ selfRec.universes = recps.slice ∧ selfRec.k = k ∧
        RecDeclCerts rows ds ck5 ck7 ck8 selfRec out4.t.scope.nodes out4.t.u.levels Δ7 inds.val ctors.val i0
          (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is ∧
        List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope.nodes Pv Mv Miv
          (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
          (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) k)
          decls.val (inds.val.zipIdx 0) ∧
                (∃ (dsSup dsMeta : List env.Decl),
                      List.Forall₂ (SuppliedRow decls.val) recs.val dsSup ∧
                      List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta ∧
                      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
                      NameTablesOK out.env ∧
                      ArenaExtends out4.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends out4.t.u.levels out.t.u.levels ∧
                      out.env.names = out4.env.names ∧ out.checks = out4.checks ∧
                      (∀ W', NativeOK W' ⟨out.checks, out.env⟩ → StoreInv W' Ghost.init out.checks out.env) ∧
                      HolderOK out.t out.env out.checks.verdict_known out.checks.native ∧
                      EnvOK out.t out.env synthetic.Context.LIVE
                        (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                          (fun n => if n ∈ omittedNames decls.val recs.val then none else
                            dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                              (decls.val.foldl
                                (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                                (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                                    Function.update r c.d.name (some (ctorRow i0.params c)))
                                  (ds.foldl
                                    (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                                    rows))) n)) ∧
                      (∀ actual ∈ recs.val, SuppliedRecCert (arenaCell out4.t.scope.nodes) out.t decls.val actual) ∧
                      (∀ actual ∈ recs.val, ∀ np ni nm nmin rules k ind,
                        actual.d.kind = .Recursor np ni nm nmin rules k ind →
                        ∀ r ∈ rules.val, ∀ raw, RawTermDenotes (arenaCell out4.t.scope.nodes) r.rhs raw →
                          ∀ c, ConstIn c raw → c ∉ omittedNames decls.val recs.val) ∧
                  (∀ n ∈ blockNames inds.val ctors.val recs.val, ∀ d,
                    env.Environment.get out.env n = Result.ok (.Ok d) →
                    (∀ raw, RawTermDenotes (arenaCell out.t.scope.nodes) d.ty raw → ∀ c, ConstIn c raw →
                      c ∉ omittedNames decls.val recs.val) ∧
                    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
                      ∀ raw, RawTermDenotes (arenaCell out.t.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw →
                        c ∉ omittedNames decls.val recs.val) ∧
                  DepClosed out ∧
                  (MarksBelow input (arenaLen input.t.scope.nodes) → MarksBelow out (arenaLen input.t.scope.nodes)) ∧
                  ArenaExtends input.t.scope.nodes out4.t.scope.nodes ∧ ArenaExtends input.t.u.levels out4.t.u.levels ∧
                  ArenaExtends ck5.en.t.scope.nodes out4.t.scope.nodes ∧ ArenaExtends ck5.en.t.u.levels out4.t.u.levels ∧
                  (∀ d ∈ decls.val, rows d.name = none) ∧
                  (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) ∧
                  (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) ∧
                  (∀ d ∈ decls.val, d.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
                    d.kind = .Recursor np ni nm nmin rules k ind → ind ∈ inds.val.map (·.d.name) ∧
                      ∀ r ∈ rules.val, r.ctor ∈ ctors.val.map (·.d.name)) ∧
                  (∀ n d, env.Environment.get out.env n = Result.ok (.Ok d) →
                    TermClosed input.t d.ty ∧ (∀ val hints, d.kind = .Definition val hints → TermClosed input.t val) ∧
                    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
                      TermClosed input.t r.rhs) ∧
                  ArenaExtends input.env.names out.env.names ∧
                  (∀ n ∈ blockNames inds.val ctors.val recs.val, ∃ d,
                    (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                      (fun n => if n ∈ omittedNames decls.val recs.val then none else
                        dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                          (decls.val.foldl
                            (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                            (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                                Function.update r c.d.name (some (ctorRow i0.params c)))
                              (ds.foldl
                                (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                                rows))) n)) n = some d ∧
                    (∀ text, arenaCell out.env.names n.val = some text → text ∈ reservedTexts →
                      d.unsafe_ = false ∧ d.«partial» = false) ∧
                    ∃ (t t' : term.Terms) (ctx : synthetic.Context),
                      builtins.validate t out.env ctx d = Result.ok (.Ok (), t')) ∧
                  nbe.Known.new out.env synthetic.Context.LIVE = Result.ok knOut ∧
                    ∀ {g₁ g_ck1 : GenContextC} {K₁ : U32 → Prop}
                      (hnd0 : i0.d.params.val.Nodup),
                      GenKnownMatch (engineWorld ck1.en) g_ck1 →
                      WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ)
                        (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
                          (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false) →
                      (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c →
                        CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c) →
                      ∀ {ι : IndSig} (I : Inductive L₀.ζ ι)
                        (h0 : ι.nnested = 0)
                        (hnsorts : ι.nsorts = inds.val.length)
                        (hnparams : ι.nparams = i0.params.val)
                        (hnlevels : ι.nlevels = i0.d.params.val.length)
                        (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val),
                      Fin.sum ι.nctors = ctors.val.length →
                      (inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0) →
                      (∀ (h0' : 0 < ι.nsorts) (c : inductive.Ctor),
                        inds.val.length = 1 → ctors.val = [c] →
                        ι.nctors ⟨0, h0'⟩ = 1 ∧
                          ∀ hc0 : 0 < ι.nctors ⟨0, h0'⟩, ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = c.fields.val) →
                      (∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
                        RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc →
                        FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs →
                        (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
                        (∀ s c (f : Fin (ι.ctors s c).nfields),
                          ((I.ctors s c).ordinary f).level = .zero ∨
                            ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
                        (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero)) →
                      (∀ (Δ_params₀ : Metalean.Ctx L₀.ζ i0.d.params.val.length 0 i0.params.val)
                          (lv₀ : Level i0.d.params.val.length),
                          TeleWF L₀.E (fun _ => True) .nil Δ_params₀ →
                          LvlDenotes i0.d.params.val ul lv₀ →
                          (∀ (s : Fin inds.val.length),
                            ∃ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                                (i0.params.val + (inds.val[s.val]'s.isLt).indices.val))
                              (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                              TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx ∧
                              ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                                i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                              ExprProjTeleOK L₀.E L₀.B (arenaCell ck1.en.t.scope.nodes) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                              (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ)) →
                          (∀ ν, (hnlevels ▸ I.level).eval ν = lv₀.eval ν) ∧
                          CtxEquiv L₀.E Δ_params₀ (hnlevels ▸ hnparams ▸ I.params) ∧
                          (∀ (s : Fin ι.nsorts),
                            let s' : Fin inds.val.length := ⟨s.val, hnsorts ▸ s.isLt⟩
                            ∀ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                                (i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val))
                              (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                              TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx →
                              ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                                i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s'.val]'s'.isLt).d.ty ty' →
                              (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ) →
                              CtxEquiv L₀.E (Δ_params₀ ++ Δ_idx)
                                (hnlevels ▸ (by rw [hnparams, hnindices s] :
                                  ι.nparams + ι.nindices s = i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val) ▸
                                  (I.params ++ I.indices s)) ∧
                              TeleWF L₀.E (fun _ => True) I.params (I.indices s))) →
                      BlockNamesFresh (engineWorld ck1.en) (fun c => ∃ occ, L₀.B.resolve c = some occ) inds.val →
                      (∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
                        (engineWorld ck1.en).authorized m) →
                      (∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
                        CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c ∨
                          c ∈ inds.val.map (·.d.name)) →
                      (∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (arenaCell ck3.en.t.scope.nodes) ct.d.ty rc ∧
                        rc.maxBound = 0 ∧ rc.freeBound = 0) →
                      CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnlevels i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice →
                      ∀ (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
                        (B₁ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
                        (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here),
                      B₁.indDecor .here = some dec →
                      dec.onlyProp = b →
                      BindingTableExtends L₀.B B₁ (.step .refl) →
                      (∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
                        (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
                        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
                        ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl)) →
                      IndRowsOblig B₁ dec recursive inds.val hnsorts ctors.val →
                      (∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
                        CtorRowBind B₁ dec
                          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                          ck3 G3 Δ3 inds.slice (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul
                          (arenaCell out.t.scope.nodes) i0.d.params.val hnd0 hnlevels (ctors.val[j]'hj) occ) →
                      RecrRowsOblig B₁ dec ck1.en.t.scope.nodes out.t.scope.nodes out.t.u.levels recps.val Pv Mv Miv i0.params
                        (Slice.len inds.slice) (Slice.len selfRec.minors) k inds.val hnsorts ctors.val decls.val →
                      (∀ n dRaw occ, rows n = some dRaw →
                        B₁.resolve n = some occ → L₀.B.resolve n = some occ) →
                      (∀ sp ∈ builtinSpellings, ¬ DroppedSpelling g₁ (· ∈ omittedNames decls.val recs.val) sp) →
                      (∀ n occ, B₁.resolve n = some occ →
                        ∃ d, (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d ∧ d.Safe) →
                      (∀ n d, CFootprint (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)) g₁ K₁ n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        ∃ occ, B₁.resolve n = some occ) →
                      (∀ sp ∈ fixedSpellings,
                        match g₁.resolve sp with
                        | none => B₁.support sp = none
                        | some n =>
                          match (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n with
                          | some d =>
                            if d.unsafe_ = false ∧ d.partial_ = false then
                              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
                            else B₁.support sp = none
                          | none => B₁.support sp = none) →
                      GenKnownMatch (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)) g₁ →
                      (∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
                        (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d →
                        B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
                        ¬ ((staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d ∧ L₀.B.resolve n = some occ) →
                        ∃ ind np nf, d.kind = .Constructor ind np nf) →
                      (∀ n d, g₁.resolve `Nat = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Nat = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
                          (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                            litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT))) →
                      (∀ n d, g₁.resolve `Nat.zero = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) →
                      (∀ n d, g₁.resolve `Nat.succ = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) →
                      (∀ n d, g₁.resolve `Bool = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Bool = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
                          litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
                          litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
                          ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT)) →
                      (∀ cname op x y r occ rc,
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).ClassIs cname .Definition →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).natOp cname = some op →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).authorized cname →
                        NativeResult (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)) op x y r →
                        B₁.resolve cname = some occ → B₁.coord occ = some rc →
                        (∃ rc₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).ClassIs cname .Definition ∧
                          (staticWorld input.t input.env synthetic.Context.LIVE kn).natOp cname = some op ∧
                          (staticWorld input.t input.env synthetic.Context.LIVE kn).authorized cname ∧
                          NativeResult (staticWorld input.t input.env synthetic.Context.LIVE kn) op x y r ∧
                          L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl)) ∨
                        ∃ (h' a' b' T r' : Expr (L₀.ζ.snoc (.inductive ι)) 0 0),
                          denoteCoord (L₀.E.snoc (.inductive I)) B₁ rc List.nil = some h' ∧
                          litN (L₀.E.snoc (.inductive I)) B₁ x = some a' ∧
                          litN (L₀.E.snoc (.inductive I)) B₁ y = some b' ∧
                          (∀ z, r = .nat z → litN (L₀.E.snoc (.inductive I)) B₁ z = some r') ∧
                          (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
                            ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
                              denoteCoord (L₀.E.snoc (.inductive I)) B₁ brc List.nil = some r') ∧
                          ((L₀.E.snoc (.inductive I))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)) →
                      (∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
                        (c : Fin (ι'.nctors sSort)) (hi : IsEmpty (Fin (ι'.nindices sSort)))
                        {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
                        GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl)) (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs)
                          sSort c hi ls
                          (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
                        GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
                          ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) →
                      NewIndPropProjOblig B₁ →
                      let W₀ := staticWorld input.t input.env synthetic.Context.LIVE kn
                      let W₁ := staticWorld out.t out.env synthetic.Context.LIVE knOut
                      let L_ck1 : LogicalWorld :=
                        LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
                          (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false
                      (∀ g, ck1.gadgets = some g → GadgetsSound L_ck1 g.unary.val g.binary.val) ∧
                      InductiveBlockWF L₀.E I ∧
                      Entry.SetSupported L₀.E (.inductive I) ∧
                      ∃ (hE₁ : EnvWF (L₀.E.snoc (.inductive I))),
                        let L₁ : LogicalWorld := LogicalWorld.mk (L₀.ζ.snoc (.inductive ι))
                          (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
                          (arenaCell out.t.scope.nodes) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁
                        WorldAgreesC W₁ g₁ K₁
                          (L₁.drop (· ∈ omittedNames decls.val recs.val) (DroppedSpelling g₁ (· ∈ omittedNames decls.val recs.val))) ∧
                        ∃ st : DeclStreamStep ⟨W₀, g₀, K₀, L₀⟩ ⟨W₁, g₁, K₁,
                            L₁.drop (· ∈ omittedNames decls.val recs.val) (DroppedSpelling g₁ (· ∈ omittedNames decls.val recs.val))⟩,
                          Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre))) := by
  obtain ⟨inds, ctors, header, recs, input1, recorded, input3, recnames, nst1, inp2, out4, decls, recursive, reflexive,
    nested, res, ils, i0, hcb, hfsI, hcfsI, hrfsI, hrnd, hnames, hnp, hinp1, hsc1, hxN1, hxL1, hrec, hre, hrn, hrl, hi0,
    hcI, hcC, hcR, hnd, htk, hmeta, hcp, hlenR, hcrn, ht3, hc3, hnx3, hE3, hK3, cached3, hrst3, hsrc3, hflat3, hcur3,
    hloc3, hhold3, hbase3, hnt3, hrecR, hd3, hok3, hlw3, hinst3, hxN3, hxL3, hrrn, hgn, hnest, hflat, -, input5, input6,
    used, hused, hvr, hvm, hval⟩ :=
    inductive_add_export_generate_inner hNP hRA vf hokI hlwI hinstI hEI hKI cached hclosed unpacked idle localLen
      checks base guard hntI hT hV h
  refine ⟨inds, ctors, header, recs, input1, recorded, input3, recnames, nst1, inp2, out4, decls, recursive, reflexive,
    nested, res, ils, i0, ⟨hcb, hfsI, hcfsI, hrfsI, hrnd, hnames, hnp, hinp1, hsc1, hxN1, hxL1, hrec, hre, hrn, hrl, hi0, hcI,
    hcC, hcR, hnd, htk, hmeta, hcp, hlenR, hcrn, ht3, hc3, hnx3, hE3, hK3, cached3, hrst3, hsrc3, hflat3, hcur3, hloc3,
    hhold3, hbase3, hnt3, hrecR, hok3, hlw3, hinst3, hxN3, hxL3, hrrn, hgn, hnest⟩, fun hsI hsC hsR hmap => ?_⟩
  obtain ⟨hnest0, hgen, hinp2, hxN2, hxL2, hok2, hlw2, hinst2, hhold2, G2', hst2⟩ := hflat hmap
  have hev1 : input1.env = input.env := by rw [hinp1]
  have he2 : inp2.env = input3.env := by rw [hinp2]
  have hb2 : inp2.base_verdicts = input3.base_verdicts := by rw [hinp2]
  have hwf1 : InMemoryArenaWF input1.env.names := by rw [hev1]; exact hntI.1
  have hxR1 : ArenaExtends input1.t.scope.nodes recorded.t.scope.nodes := fun k x hx => by rw [hrn]; exact hx
  have hfs : ∀ i ∈ inds.val, DeclFacts recorded.t input3.env i.d := fun i hi =>
    (hfsI i hi (hsI i hi)).grow hxR1 hwf1 hnt3.1 hnx3
  have hcfs : ∀ c ∈ ctors.val, (DeclFacts recorded.t input3.env c.d ∧ c.fields.val ≤ 2 ^ 32) ∧
      c.d.unsafe_ = false := fun c hc =>
    ⟨⟨((hcfsI c hc).1 (hsC c hc)).grow hxR1 hwf1 hnt3.1 hnx3, (hcfsI c hc).2⟩, hsC c hc⟩
  obtain ⟨t, levels, params, names, recps, shapes, elim, b, k, ck0, ck1, ck2, ck3, ck4, ck5, ck7, ck8, before2,
    before3, t7, e7, p1, p2, p3, p4, depCtx, depInput, declared, checked, without, known,
    hnmv, hpl, hws, hfd, hrecc, hdci, hc2, hcc, hdc, hc4, heo, hk, hbr, hws7, hrd, hdep, hknown, hdeps, hwr, hdcl, hcr,
    hir, G1, Δ1, ul, pqs, ds, G3, Δ3, G5, Δ5, G7, Δ7, hinv1, hX1, hE1ck, hevm, hΔ1p, hΔ1u, hΔ1pa, hres1, hlv1,
    hlvC1, hall1, hClean1, hNoFree1, hgI1, hrun1, hplen1, hrecF, hCtorsFilt, hds1, hils1, hck3, hlw3', hX13, hxN13,
    hxL13, hΔ3p, hΔ3u, hΔ3pa, hcerts3, hinv5, hlw5, hX35, hxN35, hxL35, hΔ5p, hΔ5u, hΔ5pa, hb5, ht7sc, ht7ip, hxL57,
    hinv7, hX57, ho7, hm7, ht7, hev7, hctx7, hbt7, hbf7, hp7, htys7, hcls7, hcrs7, hlen7, hkEq, hbt, hbf,
    hokO, hlwO, hinstO, hresO, hxNO, hxLO, hxN5O, hxL5O, hxN8O, hxL8O, hxL78, hnmO, hntO, hknO, hstO, hRowO, hkeepO,
    hEO, hDeclRec, hDeclNames, hfromO, hkeysO, hOutEq, hRecsEx, hdF, hlitP, hKS, hnt3k, hX13k, hxNi1, hTP1, hvf1, -⟩ :=
    inductive_generate_inner_of_front (input := input) hauth hccr
      (fun _ decls _ _ _ _ _ _ _ => ∀ d ∈ decls.val, d.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
        d.kind = .Recursor np ni nm nmin rules k ind → ind ∈ inds.val.map (·.d.name) ∧
          ∀ r ∈ rules.val, r.ctor ∈ ctors.val.map (·.d.name))
      hnames hi0 hlenR ht3 (by rw [← hev1]; exact hnx3) hE3 cached3 hrst3 hsrc3 hflat3 (SpellingRouteTotal.idle hcur3 hloc3) hbase3 hnt3 hrecR
      hlw3 (hxN1.trans hxN3) (hxL1.trans hxL3) hgen hinp2 hxN2 hxL2 hok2 hlw2 hinst2 hhold2 ⟨G2', hst2⟩ hfs hcfs (fun c hc i hi => (hsC c hc).trans (hsI i hi).symm)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdF _ _ => hdF)
  refine ⟨hnest0, hgen, hinp2, hxN2, hxL2, hok2, hlw2, hinst2, hhold2, G2', hst2, t, levels, params, names, recps,
    shapes, elim, b, k, ck0, ck1, ck2, ck3, ck4, ck5, ck7, ck8, before2, before3, t7, e7, p1, p2, p3, p4, depCtx,
    depInput, declared, checked, without, known,
    ⟨hnmv, hpl, hws, hfd, hrecc, hdci, hc2, hcc, hdc, hc4, heo, hk, hbr, hws7, hrd, hdep, hknown, hdeps, hwr, hdcl, hcr,
      hir⟩,
    G1, Δ1, ul, pqs, ds, G3, Δ3, G5, Δ5, G7, Δ7,
    ⟨hinv1, hX1, hE1ck, hevm, hΔ1p, hΔ1u, hΔ1pa, hres1, hlv1, hlvC1, hall1, hClean1, hNoFree1, hgI1, hrun1, hplen1,
      hrecF, hCtorsFilt, hds1, hils1, hck3, hlw3', hX13, hxN13, hxL13, hΔ3p, hΔ3u, hΔ3pa, hcerts3, hinv5, hlw5, hX35,
      hxN35, hxL35, hΔ5p, hΔ5u, hΔ5pa, hb5, ht7sc, ht7ip, hxL57, hinv7, hX57, ho7⟩,
    ⟨hm7, ht7, hev7, hctx7, hbt7, hbf7, hp7, htys7, hcls7, hcrs7, hlen7, hkEq, hbt, hbf, hokO, hlwO, hinstO, hresO,
      hxNO, hxLO, hxN5O, hxL5O, hxN8O, hxL8O, hxL78, hnmO, hntO, hknO, hstO, hRowO, hkeepO, hEO, hDeclRec, hDeclNames,
      hfromO, hkeysO, hOutEq⟩, ?_⟩
  obtain ⟨selfRec, Pv, Mv, Miv, Rs, Is, hsn, hsu, hsk, hRecs, hDeclOut⟩ := hRecsEx
  refine ⟨selfRec, Pv, Mv, Miv, Rs, Is, hsn, hsu, hsk, hRecs, hDeclOut, ?_⟩
  -- the supplied recursors, the metadata rows and the validation
  subst hnest0
  have hxN4 : ArenaExtends input.t.scope.nodes out4.t.scope.nodes := ((hxN1.trans hxN3).trans hxN2).trans hxNO
  have hxL4 : ArenaExtends input.t.u.levels out4.t.u.levels := ((hxL1.trans hxL3).trans hxL2).trans hxLO
  have hxN14 : ArenaExtends input1.t.scope.nodes out4.t.scope.nodes := (hxN3.trans hxN2).trans hxNO
  have hnm4 : ArenaExtends input.env.names out4.env.names := by
    have h := hnmO; rw [he2] at h; rw [← hev1]; exact hnx3.trans h
  have hindF4 : ∀ x ∈ inds.val, DeclFacts out4.t out4.env x.d := fun x hx =>
    (hfs x hx).grow (by rw [← ht3]; exact hxN2.trans hxNO) hnt3.1 hntO.1 (by have h := hnmO; rw [he2] at h; exact h)
  have hgf : GenFrame out4 input3 := by
    have h := generate_inner_outer_eq hgen
    rw [hinp2] at h
    exact h
  have hd4 : DepFields out4 input := hgf.2.trans (hd3.trans (by rw [hinp1]; exact DepFields.refl _))
  have hDN : ∀ d ∈ decls.val, d.name ∈ recnames.val := fun d hd => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    exact List.mem_of_getElem? (hDeclNames j hj)
  have hfresh : ∀ d ∈ decls.val, rows d.name = none := fun d hd =>
    taken_false_rows hE3.table (hcrn _ (hDN d hd)).1
  have hdi : ∀ d ∈ decls.val, ∀ i ∈ inds.val, d.name ≠ i.d.name := fun d hd i hi he =>
    (hcrn _ (hDN d hd)).2.1 (by rw [hnames, he]; exact List.mem_map_of_mem hi)
  have hTC : ∀ e, TermClosed input1.t e → TermClosed input.t e := fun e ⟨raw, hr, hf⟩ =>
    ⟨raw, by rw [← hsc1]; exact hr, hf⟩
  obtain ⟨dsSup, dsMeta, hSup, hMeta, hokF, hlwF, hinstF, hntF, hxNF, hxLF, hnF, hkF, hckF, hstF, hEF, hcert, hrulesAv,
    hav, hdcF, hmkF, hclF, hvalF⟩ :=
    export_tail_ok hbv hntI
      (fun rc hrc => ⟨hTC _ (hcR rc hrc).1,
        fun np ni nm nmin rules k ind hk r hr => hTC _ ((hcR rc hrc).2 np ni nm nmin rules k ind hk r hr)⟩)
      (fun r hr => by
        have hf := hrfsI r hr (hsR r hr)
        rw [hev1] at hf
        exact ⟨hTC _ hf.1, hf.2⟩)
      hokO hlwO hinstO hresO hxN4 hnm4 hntO hstO hds1 hDeclRec hRowO hindF4 hEO hdcI hokI hEI.table hd4 hfresh hdi
      hvr hvm hval (fun i hi => hTC _ (hcI i hi)) (fun c hc => hTC _ (hcC c hc)) hEI
  have hrowsFresh : ∀ m ∈ blockNames inds.val ctors.val recs.val, rows m = none := fun m hm =>
    taken_false_rows (by rw [hev1]; exact hEI.table) (htk m hm)
  have hkeepF : ∀ n d, rows n = some d →
      (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (fun n => if n ∈ omittedNames decls.val recs.val then none else
          dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
              (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                  Function.update r c.d.name (some (ctorRow i0.params c)))
                (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                  rows))) n)) n = some d := by
    intro n d hd
    have hfm : ∀ x ∈ dsMeta, x.name ≠ n := by
      intro x hx hxn
      obtain ⟨ik, hik, hmr⟩ := forall₂_mem_right' hMeta hx
      obtain ⟨_, rfl⟩ := hmr
      have := hrowsFresh ik.1.d.name (by
        simp only [blockNames, List.mem_append, List.mem_map]
        exact .inl (.inl ⟨ik.1, (List.of_mem_zip hik).1, rfl⟩))
      rw [show ik.1.d.name = n from hxn, hd] at this
      cases this
    have hfs' : ∀ x ∈ dsSup, x.name ≠ n := by
      intro x hx hxn
      obtain ⟨a, ha, g, -, -, rfl⟩ := forall₂_left_exists hSup.flip _ hx
      have := hrowsFresh a.d.name (by
        simp only [blockNames, List.mem_append, List.mem_map]
        exact .inr ⟨a, ha, rfl⟩)
      rw [show a.d.name = n from hxn, hd] at this
      cases this
    have hnom : n ∉ omittedNames decls.val recs.val := fun hm => by
      obtain ⟨x, hx, hxn⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
      rw [← hxn, hfresh x hx] at hd
      cases hd
    rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsMeta _ n hfm]
    simp only [hnom, ↓reduceIte]
    rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsSup _ n hfs']
    exact hkeepO n d hd
  have hholdF : HolderOK out.t out.env out.checks.verdict_known out.checks.native :=
    HolderOK.of_provenance (ev := inp2.env) (s := inp2.checks) (base := inp2.base_verdicts)
      (by rw [he2]; exact hhold2)
      (by
        rw [he2, hb2]
        exact HolderOK.grow hbase3 hxN2 hxL2 (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _))
      (by rw [hckF]; exact hfromO) (hxNO.trans hxNF) (hxLO.trans hxLF) (by rw [hkF]; exact hkeysO)
      (IndexExtends.of_extends (by rw [hnF]; exact hnmO))
      (rowsKept_of_rows (by rw [he2]; exact hE3.table) hEF.table hkeepF)
  refine ⟨dsSup, dsMeta, hSup, hMeta, hokF, hlwF, hinstF, hntF, hxNF, hxLF, hnF, hckF, hstF, hholdF, hEF, hcert,
    hrulesAv, fun n hn => hav n ((hused n).mpr hn), hdcF, hmkF, hxN4, hxL4, hxN5O, hxL5O, hfresh, hDeclRec, hDeclNames,
    hdF, hclF, by rw [hnF]; exact hnm4, fun n hn => hvalF n ((hused n).mpr hn), hKOut, ?_⟩
  intro g₁ g_ck1 K₁ hnd0 hkm1 hL_ck1 hBlockFoot ι I h0 hnsorts hnparams hnlevels hnindices hTotalCtors hEmptyCtors
    hKLikeMatch hSingleSub hFormerMatch hFootFresh hAuthBack hCtorFoot hCtorClosed hCtorMatch ps₁ hnodup₁ u₁ p₁ B₁
    dec hdecSome hDecOnlyProp hext hdecInj hIndRows hCtorRowBind hRecrRows hOldResolve hBuiltin hResolveSafe
    hResolvesFoot hSpellings hKnown hCtorNew hNatNew hNatZeroNew hNatSuccNew hBoolNew hNativeSplit hReflect hPropNew
  -- the block's uniformity
  have hi0m : i0 ∈ inds.val := List.mem_of_getElem? hi0
  have hi0Unif := hmeta i0 hi0m
  have hi0Safe : i0.d.unsafe_ = false := hsI i0 hi0m
  have hIndUnif0 : ∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = i0.params ∧
      i.d.params.val = i0.d.params.val ∧ i.all.val = inds.val.map (·.d.name) := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := hmeta i hi
    exact ⟨h1, h2.trans hi0Unif.2.1.symm, h3.trans hi0Unif.2.2.1.symm, h4.trans hnames⟩
  have hCtorUnif0 : ∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = i0.d.params.val ∧
      c.params = i0.params := fun c hc => by
    obtain ⟨h1, h2, h3, -⟩ := hcp c hc
    exact ⟨h1, h2.trans hi0Unif.2.2.1.symm, h3.trans hi0Unif.2.1.symm⟩
  -- the second stage's literal transport
  obtain ⟨hk1s, hcls, hslot3⟩ := hKS
  have hE3t : EnvOK input3.t input3.env synthetic.Context.LIVE rows := by rw [ht3]; exact hE3
  have hE2 : EnvOK inp2.t inp2.env synthetic.Context.LIVE rows := by
    rw [he2]; exact hE3t.grow hxN2 hlw3.mem hlw2.mem hxL2
  have hdsIn : ∀ d ∈ ds, ∃ ik ∈ inds.val.zip ils.val, d.name = ik.1.d.name ∧ declRoots d = [ik.1.d.ty] :=
    fun d hd => by
      obtain ⟨ik, hik, nv, ident, -, rfl⟩ := forall₂_mem_right' hds1 hd
      exact ⟨ik, hik, rfl, rfl⟩
  have hdsNames : ∀ m ∈ ds.map (·.name), m ∈ inds.val.map (·.d.name) := fun m hm => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    obtain ⟨ik, hik, hn, -⟩ := hdsIn d hd
    rw [hn]; exact List.mem_map_of_mem (List.of_mem_zip hik).1
  have hfreshI : ∀ m ∈ inds.val.map (·.d.name), rows m = none := fun m hm =>
    hrowsFresh m (by simp only [blockNames, List.mem_append]; exact .inl (.inl hm))
  have hgetU : ∀ K ∈ knownTexts, nameGet input1.env (toStr K) = nameGet inp2.env (toStr K) := by
    obtain ⟨input1', -, hie, -, hrrn'⟩ := hrrn
    intro K hK
    rw [he2, ← hie]
    exact (reserved_recursor_names_texts (by rw [hie, hev1]; exact hntI) hrrn' K hK).symm
  have hcellO : ∀ {z : U32} {x : Str}, arenaCell inp2.env.names z.val = some x → arenaCell out.env.names z.val = some x :=
    fun h => by rw [hnF]; exact hnmO _ _ h
  have hfamV := block_families_validated hMeta hils1 hntF.1 (fun n hn => by
    obtain ⟨d, hd, -, hv⟩ := hvalF n ((hused n).mpr (by simp only [blockNames, List.mem_append]; exact .inl (.inl hn)))
    exact ⟨d, hd, hv⟩)
  have hres : ∀ n ∈ ds.map (·.name), ∀ text, arenaCell inp2.env.names n.val = some text →
      text ∉ reservedCtorTexts := fun n hn text htx => hfamV.1 n (hdsNames n hn) text (hcellO htx)
  have hctorFresh : ∀ w ∈ ctors.val.map (·.d.name), rows w = none := fun w hw =>
    hrowsFresh w (by simp only [blockNames, List.mem_append]; exact .inl (.inr hw))
  have hNat : (∃ n ∈ ds.map (·.name), arenaCell inp2.env.names n.val = some (toStr "Nat")) →
      pqs = [] ∧ ∀ z : U32, (arenaCell inp2.env.names z.val = some (toStr "Nat.zero") ∨
        arenaCell inp2.env.names z.val = some (toStr "Nat.succ")) → rows z = none := by
    rintro ⟨n, hn, htx⟩
    obtain ⟨ind, hind, hp0, z0, s0, hcs, hz0, hs0⟩ := hfamV.2 n (hdsNames n hn) (hcellO htx)
    have hnp0 : i0.params = 0#usize := (hIndUnif0 ind hind).2.1.symm.trans hp0
    have hctorsInd : ∀ w ∈ ind.ctors.val, rows w = none := fun w hw => by
      have hfilt := hCtorsFilt ind (by rw [List.take_of_length_le (by rw [hils1])]; exact hind)
      rw [hfilt] at hw
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      exact hctorFresh _ (List.mem_map_of_mem (List.mem_filter.mp hc).1)
    refine ⟨List.eq_nil_of_length_eq_zero (by rw [← hrun1.1.length_eq, hplen1, hnp0]; rfl), fun z hz => ?_⟩
    rcases hz with hz | hz
    · have := fixed_display_unique hntF (sp := `Nat.zero) (by decide) bv_natZero (hcellO hz) hz0
      subst this
      exact hctorsInd _ (by rw [hcs]; simp)
    · have := fixed_display_unique hntF (sp := `Nat.succ) (by decide) bv_natSucc (hcellO hz) hs0
      subst this
      exact hctorsInd _ (by rw [hcs]; simp)
  have hslot1 (i : Nat) (m : U32) (found : (knownOptions ck1.en.known)[i]? = some (some m)) :
      (rows m).isSome := by
    obtain ⟨text, named⟩ := knownTexts_lookup found
    exact (slot_of_spelling hE2.table hk1s i text m named found).2
  have hnew m (member : m ∈ ds.map (·.name)) : rows m = none := hfreshI m (hdsNames m member)
  have rawLookup (K : String) (known : K ∈ knownTexts) :
      nameGet input.env (toStr K) = nameGet ck3.en.env (toStr K) := by
    calc
      _ = nameGet inp2.env (toStr K) := by rw [← hev1]; exact hgetU K known
      _ = _ := by unfold nameGet; rw [hevm.2]
  have hST := stage2_transport (inp := inp2) (rows := rows) (ck1 := ck1) (ck3 := ck3) (ds := ds) (inds := inds.val)
    (ctors := ctors.val) (pqs := pqs) (names := header.names) (levels := header.levels.val) (np := header.np.val)
    (T1 := G1.locals) (Δ1 := Δ1) (t0 := input.t) (ev0 := input.env) (tU := input1.t) (evU := input1.env)
    hE2 hEI hclosed ((hxN1.trans hxN3).trans hxN2)
    hslot1 hcls hslot3 hck3.2.1.env hnt3k hevm.2 (by rw [hck3.2.2.2.2.1, hevm.1]) hxNi1 hxN13
    (fun d hd => let ⟨ik, hik, _, hr⟩ := hdsIn d hd; ⟨ik.1, (List.of_mem_zip hik).1, hr⟩)
    (fun ind hind => let ⟨τ, _, _, _, _, _, _, h, _⟩ := hall1 ind hind; ⟨τ, h⟩)
    (fun ind hind => let ⟨raw, hr, hf⟩ := hcI ind hind; ⟨raw, hr.mono (hxN3.trans hxN2), hf⟩)
    hlitP hnew hres hNat
    (((hxN3.trans hxN2).trans hxNi1).trans hxN13) hgetU (by rw [hev1]; exact unpacked)
    (fun c hc => (hcp c hc).2.2.2) hcC (fun n hn => by rw [hnames]; exact hdsNames n hn)
    (gate_unspelled hcls (fun i text m named found => (hslot3 i text m named found).1) hnew
      hEI.table hntI rawLookup)
  obtain ⟨-, hA31, hA13, hLW3, hrcLit, hLitRawO, hpqLit0⟩ := hST
  have hNK : ∀ m ∈ inds.val.map (·.d.name), ¬ KnownSlot (engineWorld ck1.en) m := fun m hm =>
    not_knownSlot (families_not_known hslot1 hfreshI m hm)
  have hTr : KnownAgrees ck3.en.known ck1.en.known (stageGate ck1.en.known ck3.en.known) ∧
      KnownAgrees ck1.en.known ck3.en.known (stageGate ck1.en.known ck3.en.known) ∧
      LitWorld (engineWorld ck3.en) (stageGate ck1.en.known ck3.en.known) (fun _ => False) ∧
      (∀ ct ∈ ctors.val, ∀ rc, RawTermDenotes (arenaCell ck3.en.t.scope.nodes) ct.d.ty rc →
        ¬ RawHasLit (stageGate ck1.en.known ck3.en.known) rc) ∧
      ∀ k (hk : k < pqs.length), ¬ RawHasLit (stageGate ck1.en.known ck3.en.known) (pqs[k]'hk).2 ∧
        (∀ i, RawFree (pqs[k]'hk).2 i → ∃ j, ∃ hj : j < k, (pqs[j]'(by omega)).1.val = i) ∧
        ∃ ty, ck1.en.locals.val[(pqs[k]'hk).1.val]? = some (ty, none) := by
    refine ⟨hA31, hA13, hLW3, hrcLit, fun k hk => ⟨hpqLit0 _ (List.getElem_mem hk), fun i hi => ?_, ?_⟩⟩
    · exact (TeleScoped.frees hTP1 k hk i hi).resolve_left id
    · obtain ⟨v, hv⟩ := forall₂_mem_right hrun1.1 (List.getElem_mem hk)
      obtain ⟨tyq, valq, -, hlq, -⟩ := hv
      exact ⟨tyq, by rw [hlq, hvf1 _ (List.getElem_mem hk) tyq valq hlq]⟩
  have hxNOut : ArenaExtends input.t.scope.nodes out.t.scope.nodes := hxN4.trans hxNF
  have hxLOut : ArenaExtends input.t.u.levels out.t.u.levels := hxL4.trans hxLF
  have hxN3Out : ArenaExtends ck3.en.t.scope.nodes out.t.scope.nodes := hxN35.trans (hxN5O.trans hxNF)
  have hxL3Out : ArenaExtends ck3.en.t.u.levels out.t.u.levels := hxL35.trans (hxL5O.trans hxLF)
  -- the generated block: the logical step of the block with generated recursors
  obtain ⟨hGS, hWF, hSS, hE₁, hL₁, st, hst⟩ :=
    inductive_generate_inner_to_metalean_rows (gL := stageGate ck1.en.known ck3.en.known) hEI hi0 hIndUnif0
      hCtorUnif0 hΔ1p (hΔ1u.trans hi0Safe) hinv1 hres1 hClean1 hNoFree1 hgI1 hds1 hils1 hCtorsFilt
      (hcerts3.imp fun _ _ h => by
        obtain ⟨ck0, he, -, hc⟩ := h
        rw [show alloc.vec.Vec.deref inds = inds.slice from Slice.ext _ _ (Slice.from_val inds.val inds.property)] at hc
        exact ⟨ck0, he, hc⟩)
      ⟨hck3.1, hck3.2.1, hck3.2.2.2.2.1, hck3.2.2.2.2.2⟩ hX13k hΔ3p (hΔ3u.trans hi0Safe) hrun1 hE1ck hlv1
      (hnd.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))) hlw3' hlw5
      hxN13 hxL13 hxL35 (hxN13.trans hxN3Out) (hxL13.trans hxL3Out) hxN3Out hxL3Out hb5 hsu hRecs.minLen hDeclOut
      (hRecs.mono hxNF hxLF) hkEq hbt hbf hMeta hxNOut hxLOut
      (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta))
      (fun _ => rfl) (fun _ => rfl)
      (fun l u hl => by
        classical
        simp only [withRows, staticWorld] at hl
        split at hl
        · rename_i hex; cases Option.some.inj hl
          exact rawUnivEval_of_lvlEval hex.choose_spec
        · cases hl)
      (fun n d hd => by
        simp only [withRows, blockRows] at hd
        obtain ⟨dRaw, h1, h2⟩ := Option.map_eq_some_iff.mp hd
        exact ⟨dRaw, h1, h2.symm⟩)
      hL₀ hL₀nd hL₀src hnd0 (worldSubClosed_engine hE1ck) hkm1 hL_ck1 hBlockFoot
      (fun n row hr => by rw [engineWorld_decl_rows hE1ck.table, hr]; rfl)
      I h0 hnsorts hnparams hnlevels hnindices hTotalCtors hEmptyCtors hKLikeMatch hSingleSub hFormerMatch hFootFresh
      hAuthBack hCtorFoot hCtorClosed hNK (fun ct hct rc hrc nm hnm => hLitRawO ct hct rc hrc nm (by rw [hnm, hnames]))
      hTr hCtorMatch ps₁ hnodup₁ u₁ p₁ B₁ dec hdecSome hDecOnlyProp hext hdecInj hIndRows hCtorRowBind hRecrRows
      hOldResolve hResolveSafe hResolvesFoot hSpellings hKnown hCtorNew hNatNew hNatZeroNew hNatSuccNew hBoolNew
      hNativeSplit hReflect hPropNew
  -- the omitted recursors are fresh recursor names
  have hrnNodup : recnames.val.Nodup := by
    obtain ⟨input1', -, hie, -, hr⟩ := hrrn
    have hnd' : (alloc.vec.Vec.deref header.names).val.Nodup := by
      rw [vec_deref_val, hnames]
      exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).1
    exact reserved_recursor_names_nodup (by rw [hie, hev1]; exact hntI) hnd' hr
  have hom : ∀ c ∈ omittedNames decls.val recs.val, c ∈ recnames.val := fun c hc => by
    obtain ⟨hc1, -⟩ := List.mem_filter.mp hc
    obtain ⟨gd, hgd, rfl⟩ := List.mem_map.mp hc1
    exact hDN gd hgd
  have hIndNot : ∀ i ∈ inds.val, i.d.name ∉ omittedNames decls.val recs.val := fun i hi ho =>
    (hcrn _ (hom _ ho)).2.1 (by rw [hnames]; exact List.mem_map_of_mem hi)
  have hCtorNot : ∀ c ∈ ctors.val, c.d.name ∉ omittedNames decls.val recs.val := fun c hc ho =>
    (hcrn _ (hom _ ho)).2.2 c hc rfl
  have hRecNot : ∀ a ∈ recs.val, a.d.name ∉ omittedNames decls.val recs.val := fun a ha ho => by
    have h2 := (List.mem_filter.mp ho).2
    rw [List.all_eq_true] at h2
    simp at h2
    exact h2 a ha rfl
  obtain ⟨hnd12, hndR, hdisj⟩ := List.nodup_append.mp hnd
  have hsupNodup : (recs.val.map (·.d.name)).Nodup := hndR
  have hmetaN : ∀ dm ∈ dsMeta, dm.name ∉ omittedNames decls.val recs.val ∧ ∀ a ∈ recs.val, dm.name ≠ a.d.name := by
    intro dm hdm
    obtain ⟨⟨i, il⟩, hik, ident, rfl⟩ := forall₂_left_exists hMeta.flip _ hdm
    have hi : i ∈ inds.val := (List.of_mem_zip hik).1
    refine ⟨hIndNot i hi, fun a ha he => ?_⟩
    exact hdisj _ (List.mem_append_left _ (List.mem_map_of_mem hi)) _ (List.mem_map_of_mem ha) he
  have hdeclNodup : (decls.val.map (·.name)).Nodup := by
    have heq : decls.val.map (·.name) = recnames.val.take decls.val.length := by
      apply List.ext_getElem?
      intro j
      rcases Nat.lt_or_ge j decls.val.length with hj | hj
      · rw [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_take_of_lt hj, hDeclNames j hj]
        rfl
      · rw [List.getElem?_eq_none (by simpa using hj), List.getElem?_eq_none (by simp; omega)]
    rw [heq]
    exact hrnNodup.sublist (List.take_sublist _ _)
  have hR4 : ∀ g ∈ decls.val, (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
      Function.update r d.name (some d))
      (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
          Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)))
      g.name = some g := fun g hg => foldl_update_nodup_get decls.val hdeclNodup g hg
  have hdeclF : ∀ g ∈ decls.val, g.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
      g.kind = .Recursor np ni nm nmin rules k ind →
        ind ∉ omittedNames decls.val recs.val ∧ ∀ r ∈ rules.val, r.ctor ∉ omittedNames decls.val recs.val := by
    intro g hg
    obtain ⟨hp, hk⟩ := hdF g hg
    refine ⟨hp, fun np ni nm nmin rules k ind hgk => ?_⟩
    obtain ⟨hind, hrs⟩ := hk np ni nm nmin rules k ind hgk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hind
    refine ⟨hIndNot i hi, fun r hr => ?_⟩
    obtain ⟨c, hc, he⟩ := List.mem_map.mp (hrs r hr)
    rw [← he]
    exact hCtorNot c hc
  have hsupAvoid : ∀ a ∈ recs.val, (∀ raw, RawTermDenotes (arenaCell out4.t.scope.nodes) a.d.ty raw → ∀ c,
        ConstIn c raw → c ∉ omittedNames decls.val recs.val) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ raw,
        RawTermDenotes (arenaCell out4.t.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw →
          c ∉ omittedNames decls.val recs.val := by
    intro a ha
    refine ⟨fun raw hr c hc => ?_, hrulesAv a ha⟩
    rcases export_rows_cases (omitted := omittedNames decls.val recs.val) hSup hsupNodup hmetaN hR4 a.d.name with
      ⟨hom', -⟩ | ⟨-, ⟨a', ha', g, hg, d, hsr, hgn, hna, -, hRE⟩ | ⟨hne, -⟩⟩
    · exact absurd hom' (hRecNot a ha)
    · have haa : a' = a := List.inj_on_of_nodup_map hsupNodup ha' ha hna.symm
      subst haa
      obtain ⟨g', -, -, rfl⟩ := hsr
      have hget : env.Environment.get out.env a'.d.name = Result.ok (.Ok _) :=
        (env_get_rows hEF.table a'.d.name _).mpr hRE
      exact (hav a'.d.name ((hused _).mpr (List.mem_append_right _ (List.mem_map_of_mem ha'))) _ hget).1 raw
        (hr.mono hxNF) c hc
    · exact absurd rfl (hne a ha)
  have hsupDec : ∀ a ∈ recs.val, (∃ raw, RawTermDenotes (arenaCell out4.t.scope.nodes) a.d.ty raw) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∃ raw,
        RawTermDenotes (arenaCell out4.t.scope.nodes) r.rhs raw := by
    intro a ha
    obtain ⟨⟨raw, hr, -⟩, hrules⟩ := hcR a ha
    refine ⟨⟨raw, hr.mono hxN14⟩, fun np ni nm nmin rules k ind hk r hr' => ?_⟩
    obtain ⟨raw', hr'', -⟩ := hrules np ni nm nmin rules k ind hk r hr'
    exact ⟨raw', hr''.mono hxN14⟩
  have hnew := export_new_rows (T₀ := input.t) (T := out.t) hds1 hMeta hSup hsupNodup hmetaN hR4 hEF.table
    (fun n hn d hd => (hav n ((hused n).mpr hn) d hd).1) (fun i hi => hTC _ (hcI i hi)) (fun c hc => hTC _ (hcC c hc)) hxNOut
  refine ⟨hGS, hWF, hSS, hE₁, ?_, exportStep st ?_, hst⟩
  · exact export_world_agrees_of_gen hL₀ hL₁ hEI (staticWorld_decl_eq_rows hEI) (staticWorld_decl_eq_rows hEF)
      (fun _ => rfl) hL₀nd rfl rfl hxNOut hxNF hOldResolve hfresh hDeclRec hSup hsupNodup hmetaN hR4 hcert hrnd
      hdeclF hsupAvoid hsupDec hnew hBuiltin
  · exact fun h₀ hL => export_world_agrees_of_gen h₀ hL hEI (staticWorld_decl_eq_rows hEI)
      (staticWorld_decl_eq_rows hEF) (fun _ => rfl) hL₀nd rfl rfl hxNOut hxNF hOldResolve hfresh hDeclRec hSup
      hsupNodup hmetaN hR4 hcert hrnd hdeclF hsupAvoid hsupDec hnew hBuiltin

#print axioms inductive_add_export_metalean_sound

end Layered.Check
