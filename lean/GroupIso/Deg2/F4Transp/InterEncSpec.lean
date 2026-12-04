import GroupIso.Deg2.F4Transp.InterEncGrp
import GroupIso.W4DMisc.InterMain
import GroupIso.Deg2.Enc.InterCore

/-!
# `transport:intersection` for images of originally encoded groups: reading back the answer

`transport:intersection`. For a valid instance and comparison representations with the
listed matrices:

* `trans_iffE`: `Ψ(h₁, h₂)` maps `x = I` to `y = u⁻¹ v` exactly when `u φ₁(h₁) = v φ₂(h₂)`
  (`transport:intersection`);
* `colsP_specE`, `colsP_firstE`, `wCols_firstE`: the matrices `φ₁(h₁)` and `u φ₁(h₁)` are read
  from the action on the vectors of `W ⊕ W`;
* `splitL_rep`: the original pair is read from the action on `Ω₁ ⊔ Ω₂`;
* `coreConv_spec`: the answer of `thm:deg2` gives the witness `h⁰`, generators of the full
  preimage `S` (the complete source stabilizer in the original product group, `transport:intersection`), the matrix `w = u φ₁(h₁⁰)` and generators of `G₁ ∩ G₂` (`CoreSpec`).
-/

namespace GroupIso.F4Transp

open GroupIso.Deg2 GroupIso.W4DMisc GroupIso.Deg2.R4b GroupIso.Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg Matrix

/-! ### Reading matrices from permutations of the vectors and of `Ω` -/

/-- **The columns read from a permutation of the vectors and of `Ω`** (`W4DMisc.colsP_spec` for a
nonempty `Ω`). -/
theorem colsP_specE (D : IntersectInst) [Fact D.field.p.Prime]
    (hb : D.field.p ^ (iA D + iA D) ≤ D.budget) {m : ℕ} {perm : List ℕ}
    {X : GL (Fin (iA D + iA D)) (ZMod D.field.p)} {τ : Equiv.Perm (Fin m)}
    (h : PermRep ((allVecs D.field.p (iA D + iA D) D.budget).length + m) perm
      (pairHomK hb m (X, τ))) {j : ℕ} (hj : j < iA D) :
    decVec (decFp D.field.p) (iA D + iA D) ((colsP D perm).getD j []) =
      X.val *ᵥ Pi.single ⟨j, by omega⟩ 1 := by
  set L := allVecs D.field.p (iA D + iA D) D.budget with hL
  have hunit : unitV (iA D + iA D) j ∈ L := by
    rw [hL, mem_allVecs_iffK hb]
    refine ⟨by simp [unitV], fun e he => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    have hp := (Fact.out : D.field.p.Prime).one_lt
    by_cases hij : i = j
    · exact ⟨1, hp, by simp [hij]⟩
    · exact ⟨0, by omega, by simp [hij]⟩
  set t := @List.idxOf _ instBEqOfDecidableEq (unitV (iA D + iA D) j) L with ht
  have htl : t < L.length := @List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ hunit
  have hLt : L[t]'htl = unitV (iA D + iA D) j :=
    @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _ htl
  have hvt : vecEquivK hb ⟨t, htl⟩ = Pi.single ⟨j, by omega⟩ 1 := by
    rw [vecEquivK_apply]
    simp only [Fin.getElem_fin]
    rw [hLt, decVec_unitV _ _ (by omega)]
  set t' := (vecEquivK hb).symm (X.val *ᵥ Pi.single ⟨j, by omega⟩ 1) with ht'
  have hperm : perm.getD t 0 = (t' : ℕ) := by
    have h2 := h.2 ⟨t, Nat.lt_of_lt_of_le htl (Nat.le_add_right _ _)⟩
    rw [h2, pairHomK_apply]
    have hs : finSumFinEquiv.symm (⟨t, Nat.lt_of_lt_of_le htl (Nat.le_add_right _ _)⟩ :
        Fin (L.length + m)) = Sum.inl ⟨t, htl⟩ := by
      rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_left]; rfl
    rw [hs, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Equiv.permCongr_apply,
      Equiv.symm_symm, glPermK_apply, hvt]
    rfl
  unfold colsP
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  rw [← ht, hperm, List.getD_eq_getElem _ _ t'.2]
  have := vecEquivK_apply hb t'
  rw [ht', Equiv.apply_symm_apply] at this
  rw [this]
  rfl

variable {I : IntersectEncInst} (hv : I.Valid) [Fact I.field.p.Prime]
  {φ₁ : I.H1 →* GL (Fin I.n) I.field.K} {φ₂ : I.H2 →* GL (Fin I.n) I.field.K}

/-- The first block of the matrix of `Ψ(h₁, h₂)`, on the expanded unit vectors: `φ₁(h₁)`. -/
theorem colsP_firstE {perm : List ℕ} {x : I.H1 × I.H2}
    (h : PermRep (nV I + (I.m1 + I.m2)) perm (bigPsi hv φ₁ φ₂ x)) (j : Fin I.n) :
    decVec (decFp I.field.p) (I.n * I.field.deg)
        ((colsP (dispI I) perm).getD (j * I.field.deg) []) =
      FqLA.flat hv.field I.n ((φ₁ x.1 : Matrix (Fin I.n) (Fin I.n) I.field.K) *ᵥ
        Pi.single j 1) := by
  have hj : j * I.field.deg < iA (dispI I) := by
    have := (finProdFinEquiv (j, (⟨0, hv.field.deg_pos⟩ : Fin I.field.deg))).2
    rw [finProd_zero_eq (dispI I) hv.field j] at this
    exact this
  have hc := colsP_specE (dispI I) (iBudget (dispI_valid hv))
    (X := matHom hv φ₁ φ₂ x) (τ := origHom x) h hj
  funext i
  have h1 : decVec (decFp I.field.p) (I.n * I.field.deg)
      ((colsP (dispI I) perm).getD (j * I.field.deg) []) i =
      decVec (decFp I.field.p) (iA (dispI I) + iA (dispI I))
        ((colsP (dispI I) perm).getD (j * I.field.deg) []) (Fin.castAdd (iA (dispI I)) i) := rfl
  rw [h1, hc, matHom_val, blockSum_mulVec_castAdd]
  have h2 : (fun l : Fin (iA (dispI I)) => (Pi.single
      (⟨j * I.field.deg, by omega⟩ : Fin (iA (dispI I) + iA (dispI I)))
      (1 : ZMod I.field.p) : Fin (iA (dispI I) + iA (dispI I)) → ZMod I.field.p)
        (Fin.castAdd (iA (dispI I)) l)) =
      Pi.single (finProdFinEquiv (j, (⟨0, hv.field.deg_pos⟩ : Fin I.field.deg))) 1 := by
    funext l
    simp only [Pi.single_apply]
    congr 1
    apply propext
    rw [Fin.ext_iff, Fin.ext_iff, finProd_zero_eq (dispI I) hv.field j]
    rfl
  rw [h2, eHom_mulVec, flat_symm_single]

/-- The columns of `u φ₁(h₁)`. -/
theorem wCols_firstE {perm : List ℕ} {x : I.H1 × I.H2}
    (h : PermRep (nV I + (I.m1 + I.m2)) perm (bigPsi hv φ₁ φ₂ x)) (j : Fin I.n) :
    decVec (decFp I.field.p) (I.n * I.field.deg)
        ((wCols (dispI I) perm).getD (j * I.field.deg) []) =
      FqLA.flat hv.field I.n (((uGL (dispI_valid hv)) * φ₁ x.1 : GL (Fin I.n) I.field.K).val *ᵥ
        Pi.single j 1) := by
  have hj : j * I.field.deg < (colsP (dispI I) perm).length := by
    have := (finProdFinEquiv (j, (⟨0, hv.field.deg_pos⟩ : Fin I.field.deg))).2
    rw [finProd_zero_eq (dispI I) hv.field j] at this
    simpa [colsP] using this
  have hc := colsP_firstE hv h j
  unfold wCols
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  rw [← List.getD_eq_getElem _ _ hj]
  show decVec (decFp I.field.p) (iA (dispI I)) (matVecP I.field.p (iA (dispI I))
    (eMat (dispI I) I.u) _) = _
  rw [decVec_matVecP, eMat_dec (dispI_valid hv)]
  have hc' : decVec (decFp I.field.p) (iA (dispI I))
      ((colsP (dispI I) perm).getD (j * I.field.deg) []) =
      FqLA.flat hv.field I.n ((φ₁ x.1 : Matrix (Fin I.n) (Fin I.n) I.field.K) *ᵥ
        Pi.single j 1) := hc
  rw [hc', eHom_mulVec, LinearEquiv.symm_apply_apply, Units.val_mul, ← Matrix.mulVec_mulVec,
    ← toGL_val (unitU (dispI_valid hv))]

/-- **The original pair** of `Ψ(h₁, h₂)` is read from its action on `Ω₁ ⊔ Ω₂`. -/
theorem splitL_rep {l : List ℕ} {x : I.H1 × I.H2}
    (h : PermRep (nV I + (I.m1 + I.m2)) l (bigPsi hv φ₁ φ₂ x)) :
    I.PairRep (splitL I l) (x.1.1, x.2.1) :=
  permRep_split (x := (x.1.1, x.2.1))
    (projL_rep (iBudget (dispI_valid hv)) (x := (matHom hv φ₁ φ₂ x, origHom x)) h)

variable (h₁ : I.CompOK I.m1 I.gens1 I.comp1 φ₁) (h₂ : I.CompOK I.m2 I.gens2 I.comp2 φ₂)

local notation "Ψ" => bigPsi hv φ₁ φ₂

theorem decXE : decVec (decFp (qInstE I).field.p) (qInstE I).D (qInstE I).x =
    vecZ (1 : Matrix (Fin (iA (dispI I))) (Fin (iA (dispI I))) (ZMod I.field.p)) :=
  decX (I := dispI I)

theorem decYE : decVec (decFp (qInstE I).field.p) (qInstE I).D (qInstE I).y =
    vecZ ((eHom hv.field I.n (uGL (dispI_valid hv)).val)⁻¹ *
      eHom hv.field I.n (vGL (dispI_valid hv)).val) :=
  decY (dispI_valid hv)

include h₁ h₂ in
theorem mem_qHE (x : I.H1 × I.H2) : Ψ x ∈ (qInstE I).H := by
  rw [qHE_eq hv h₁ h₂]; exact ⟨x, rfl⟩

include h₁ h₂ in
/-- **The equation of the instance** (`transport:intersection`): `Ψ(h₁, h₂)` maps `x = I` to
`y = u⁻¹ v` exactly when `u φ₁(h₁) = v φ₂(h₂)`. -/
theorem trans_iffE (x : I.H1 × I.H2) :
    Ψ x ∈ (qInstE I).Trans (decFp (qInstE I).field.p) (rhoE hv h₁ h₂) (fun _ => 0) ↔
      uGL (dispI_valid hv) * φ₁ x.1 = vGL (dispI_valid hv) * φ₂ x.2 := by
  rw [← key_eq (dispI_valid hv) (φ₁ x.1, φ₂ x.2)]
  constructor
  · rintro ⟨h, hh, hT⟩
    rw [qPE_bot, Submodule.mem_bot, add_zero, sub_eq_zero] at hT
    have hL := shapeMat_vecZ (p := (qInstE I).field.p) (d := (qInstE I).d)
      (fun i => rhoE hv h₁ h₂ i h)
      (1 : Matrix (Fin (iA (dispI I))) (Fin (iA (dispI I))) (ZMod I.field.p))
    have hE : (qInstE I).L (rhoE hv h₁ h₂) h *ᵥ
        decVec (decFp (qInstE I).field.p) (qInstE I).D (qInstE I).x =
        vecZ ((eHom hv.field I.n (φ₁ x.1).val) * 1 * (eHom hv.field I.n (φ₂ x.2).val)⁻¹) := by
      rw [decXE]
      refine hL.trans ?_
      rw [rhoE_zero hv h₁ h₂ hh, rhoE_one hv h₁ h₂ hh]
      rfl
    exact vecZ_injective (hE.symm.trans (hT.trans (decYE hv)))
  · intro heq
    refine ⟨⟨Ψ x, mem_qHE hv h₁ h₂ x⟩, rfl, ?_⟩
    rw [qPE_bot, Submodule.mem_bot, add_zero, sub_eq_zero]
    have hL := shapeMat_vecZ (p := (qInstE I).field.p) (d := (qInstE I).d)
      (fun i => rhoE hv h₁ h₂ i ⟨Ψ x, mem_qHE hv h₁ h₂ x⟩)
      (1 : Matrix (Fin (iA (dispI I))) (Fin (iA (dispI I))) (ZMod I.field.p))
    rw [decXE, decYE hv]
    refine hL.trans ?_
    rw [rhoE_zero hv h₁ h₂ rfl, rhoE_one hv h₁ h₂ rfl]
    exact congrArg vecZ heq

/-! ### The answer of the core computation -/

/-- The specification of the core computation, for comparison representations `φ₁, φ₂` and
matrices `u, v`. -/
def CoreSpec (I : IntersectEncInst) (φ₁ : I.H1 →* GL (Fin I.n) I.field.K)
    (φ₂ : I.H2 →* GL (Fin I.n) I.field.K) (u v : GL (Fin I.n) I.field.K) : CoreOut → Prop
  | none => ∀ (a : I.H1) (b : I.H2), u * φ₁ a ≠ v * φ₂ b
  | some (h0, sg, w, gs) => ∃ (a : I.H1) (b : I.H2), I.PairRep h0 (a.1, b.1) ∧
      u * φ₁ a = v * φ₂ b ∧
      (∃ sg' : List (Equiv.Perm (Fin I.m1) × Equiv.Perm (Fin I.m2)),
        List.Forall₂ I.PairRep sg sg' ∧ Subgroup.closure {x | x ∈ sg'} = I.preim φ₁ φ₂) ∧
      decMat I.field.dec I.n I.n w = ((u * φ₁ a : GL (Fin I.n) I.field.K) : Matrix _ _ _) ∧
      (∃ gs' : List (GL (Fin I.n) I.field.K),
        List.Forall₂ (fun (A : FMat) (g : GL (Fin I.n) I.field.K) =>
          decMat I.field.dec I.n I.n A = (g : Matrix _ _ _)) gs gs' ∧
        Subgroup.closure {g | g ∈ gs'} = φ₁.range ⊓ φ₂.range)

/-- The preimage under `Ψ` of a permutation in its range. -/
noncomputable def preE (φ₁ : I.H1 →* GL (Fin I.n) I.field.K)
    (φ₂ : I.H2 →* GL (Fin I.n) I.field.K) (σ : Equiv.Perm (Fin (nV I + (I.m1 + I.m2)))) :
    I.H1 × I.H2 :=
  open _root_.Classical in
  if h : σ ∈ (bigPsi hv φ₁ φ₂).range then
    (MonoidHom.ofInjective (bigPsi_injective hv φ₁ φ₂)).symm ⟨σ, h⟩ else 1

theorem psi_preE {σ} (h : σ ∈ (Ψ).range) : Ψ (preE hv φ₁ φ₂ σ) = σ := by
  unfold preE
  simp only [h, ↓reduceDIte]
  exact congrArg Subtype.val ((MonoidHom.ofInjective (bigPsi_injective hv φ₁ φ₂)).apply_symm_apply
    ⟨σ, h⟩)

theorem closure_image {G H : Type*} [Group G] [Group H] (f : G →* H) (l : List G) :
    Subgroup.closure {y | y ∈ l.map f} = (Subgroup.closure {y | y ∈ l}).map f := by
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  simp

include h₁ h₂ in
/-- **Reading back the answer** (`transport:intersection`). -/
theorem coreConv_spec (out : TransOut)
    (hout : TransOutSpec (qInstE I).H
      ((qInstE I).Trans (decFp (qInstE I).field.p) (rhoE hv h₁ h₂) (fun _ => 0)) out) :
    CoreSpec I φ₁ φ₂ (uGL (dispI_valid hv)) (vGL (dispI_valid hv)) (coreConv I out) := by
  rcases out with _ | ⟨w, gs⟩
  · intro a b heq
    exact hout _ (mem_qHE hv h₁ h₂ (a, b)) ((trans_iffE hv h₁ h₂ (a, b)).2 heq)
  · obtain ⟨w', hw, hwH, hwT, gs', hgs, hgsH, hcl⟩ := hout
    obtain ⟨x0, rfl⟩ : ∃ x0, Ψ x0 = w' := by
      rw [qHE_eq hv h₁ h₂] at hwH; exact hwH
    have hux := (trans_iffE hv h₁ h₂ x0).1 hwT
    set E := MonoidHom.eqLocus (φ₁.comp (MonoidHom.fst I.H1 I.H2))
      (φ₂.comp (MonoidHom.snd I.H1 I.H2)) with hE
    have hstab : ∀ y : I.H1 × I.H2, Ψ x0 * Ψ y ∈ (qInstE I).Trans (decFp (qInstE I).field.p)
        (rhoE hv h₁ h₂) (fun _ => 0) ↔ y ∈ E := by
      intro y
      rw [← map_mul, trans_iffE hv h₁ h₂, mem_eqLocus_iff]
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, MonoidHom.coe_comp, MonoidHom.coe_fst,
        MonoidHom.coe_snd, Function.comp_apply]
      rw [← mul_assoc, ← mul_assoc, hux]
      exact mul_left_cancel_iff
    have hset : ∀ σ, σ ∈ Subgroup.closure {g | g ∈ gs'} ↔ σ ∈ E.map Ψ := by
      intro σ
      rw [hcl]
      constructor
      · rintro ⟨hσH, hσT⟩
        rw [qHE_eq hv h₁ h₂] at hσH
        obtain ⟨y, rfl⟩ := hσH
        exact ⟨y, (hstab y).1 hσT, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨mem_qHE hv h₁ h₂ y, (hstab y).2 hy⟩
    have hrange : ∀ σ ∈ gs', σ ∈ (Ψ).range := fun σ hσ => by
      have := hgsH σ hσ; rw [qHE_eq hv h₁ h₂] at this; exact this
    set ys := gs'.map (preE hv φ₁ φ₂) with hys
    have hysΨ : ys.map Ψ = gs' := by
      rw [hys, List.map_map]
      conv_rhs => rw [← List.map_id gs']
      exact List.map_congr_left fun σ hσ => psi_preE hv (hrange σ hσ)
    have hclys : Subgroup.closure {y | y ∈ ys} = E := by
      apply Subgroup.map_injective (bigPsi_injective hv φ₁ φ₂)
      rw [← closure_image, hysΨ]
      ext σ
      exact hset σ
    have hrep : ∀ l σ, σ ∈ gs' → PermRep (nV I + (I.m1 + I.m2)) l σ →
        PermRep (nV I + (I.m1 + I.m2)) l (Ψ (preE hv φ₁ φ₂ σ)) := fun l σ hσ h => by
      rwa [psi_preE hv (hrange σ hσ)]
    refine ⟨x0.1, x0.2, splitL_rep hv hw, hux, ⟨ys.map fun y => (y.1.1, y.2.1), ?_, ?_⟩, ?_,
      ⟨ys.map fun y => φ₁ y.1, ?_, ?_⟩⟩
    · rw [hys, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact forall₂_imp_mem hgs fun l σ hσ h => splitL_rep hv (hrep l σ hσ h)
    · have e : (ys.map fun y => (y.1.1, y.2.1)) = ys.map (I.H1.subtype.prodMap I.H2.subtype) :=
        rfl
      rw [e, closure_image, hclys]
      rfl
    · exact readQ_mat (dispI_valid hv) (wCols_firstE hv hw)
    · rw [hys, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact forall₂_imp_mem hgs fun l σ hσ h =>
        readQ_mat (dispI_valid hv) (colsP_firstE hv (hrep l σ hσ h))
    · have e : (ys.map fun y => φ₁ y.1) = ys.map (φ₁.comp (MonoidHom.fst I.H1 I.H2)) := rfl
      rw [e, closure_image, hclys]
      exact (transport_intersection_lifts φ₁ φ₂ 1 1).2.2.1

end GroupIso.F4Transp
