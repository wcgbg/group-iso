import GroupIso.Classical.Alg.Cogen.W5.UnivFacts

/-!
# The odd-characteristic cogenerator: `M` inside the universal model

Helpers for `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`: "The semisimple types are already
summands of the input matrix spaces"), namespace `GroupIso.Classical.W5Cogen`. The input module `M`
is the first part of the tensor module `I` (`embM`, the inclusion of the first `dim M` coordinates):
it lies in the numerator, commutes with the generator matrices, and meets the denominator in `0`
(`univEmb_M`).
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.MatrixGroup.Alg GroupIso.W4Cogen GroupIso.MatrixGroup

/-! ### The tensor module of a concatenated shape -/

section Append

variable {P : ℕ} {d : ℕ → ℕ} (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod P))
  (Z' : TensorShape)

theorem vget_shapeMat_append : ∀ (Z : TensorShape) (v : Fin (shapeDim d (Z ++ Z')) → ZMod P)
    (k : ℕ), k < shapeDim d Z → vget (shapeMat p d M (Z ++ Z') *ᵥ v) k =
      vget (shapeMat p d M Z *ᵥ fun r : Fin (shapeDim d Z) => vget v r) k
  | [], _, k, hk => absurd hk (by simp [shapeDim])
  | c :: Z, v, k, hk => by
    have hk' : k < compDim d c + shapeDim d Z := hk
    revert v
    change ∀ v : Fin (compDim d c + shapeDim d (Z ++ Z')) → ZMod P,
      vget (blockSum (compMat p d M c) (shapeMat p d M (Z ++ Z')) *ᵥ v) k =
        vget (blockSum (compMat p d M c) (shapeMat p d M Z) *ᵥ
          fun r : Fin (compDim d c + shapeDim d Z) => vget v r) k
    intro v
    by_cases hc : k < compDim d c
    · rw [vget_of_lt _ (by omega : k < compDim d c + shapeDim d (Z ++ Z')), vget_of_lt _ hk']
      have e1 : (⟨k, by omega⟩ : Fin (compDim d c + shapeDim d (Z ++ Z'))) =
          Fin.castAdd _ ⟨k, hc⟩ := rfl
      have e2 : (⟨k, hk'⟩ : Fin (compDim d c + shapeDim d Z)) = Fin.castAdd _ ⟨k, hc⟩ := rfl
      rw [e1, e2, blockSum_mulVec_castAdd, blockSum_mulVec_castAdd]
      congr 1
      funext r
      rw [vget_of_lt _ (by have := r.2; simp; omega)]
      rfl
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hc)
      have hk2 : k' < shapeDim d Z := by omega
      have h1 : vget (blockSum (compMat p d M c) (shapeMat p d M (Z ++ Z')) *ᵥ v) (compDim d c + k')
          = vget (shapeMat p d M (Z ++ Z') *ᵥ fun r => v (Fin.natAdd (compDim d c) r)) k' := by
        by_cases hlt : k' < shapeDim d (Z ++ Z')
        · rw [vget_of_lt _ (by omega), vget_of_lt _ hlt]
          have e : (⟨compDim d c + k', by omega⟩ : Fin (compDim d c + shapeDim d (Z ++ Z'))) =
              Fin.natAdd _ ⟨k', hlt⟩ := rfl
          rw [e, blockSum_mulVec_natAdd]
        · rw [vget_of_le _ (by omega), vget_of_le _ (Nat.le_of_not_lt hlt)]
      have h2 : vget (blockSum (compMat p d M c) (shapeMat p d M Z) *ᵥ
          fun r : Fin (compDim d c + shapeDim d Z) => vget v r) (compDim d c + k') =
          vget (shapeMat p d M Z *ᵥ fun r : Fin (shapeDim d Z) => vget v (compDim d c + r)) k' := by
        rw [vget_of_lt _ (by omega), vget_of_lt _ hk2]
        have e : (⟨compDim d c + k', by omega⟩ : Fin (compDim d c + shapeDim d Z)) =
            Fin.natAdd _ ⟨k', hk2⟩ := rfl
        rw [e, blockSum_mulVec_natAdd]
        rfl
      rw [h1, h2, vget_shapeMat_append Z _ k' hk2]
      congr 2
      funext r
      exact vget_natAdd v r

theorem vget_shapeMat_append_ge : ∀ (Z : TensorShape) (v : Fin (shapeDim d (Z ++ Z')) → ZMod P),
    (∀ k, shapeDim d Z ≤ k → vget v k = 0) → ∀ k, shapeDim d Z ≤ k →
      vget (shapeMat p d M (Z ++ Z') *ᵥ v) k = 0
  | [], v, hv, k, _ => by
    have : v = 0 := funext fun r => by
      have := hv r (Nat.zero_le _)
      rwa [vget_of_lt _ r.2] at this
    rw [this, Matrix.mulVec_zero, vget_zero]
  | c :: Z, v, hv, k, hk => by
    revert v
    change ∀ v : Fin (compDim d c + shapeDim d (Z ++ Z')) → ZMod P,
      (∀ k, compDim d c + shapeDim d Z ≤ k → vget v k = 0) →
        vget (blockSum (compMat p d M c) (shapeMat p d M (Z ++ Z')) *ᵥ v) k = 0
    intro v hv
    have hk' : compDim d c + shapeDim d Z ≤ k := hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right _ _) hk')
    by_cases hlt : k' < shapeDim d (Z ++ Z')
    · rw [vget_of_lt _ (by omega)]
      have e : (⟨compDim d c + k', by omega⟩ : Fin (compDim d c + shapeDim d (Z ++ Z'))) =
          Fin.natAdd _ ⟨k', hlt⟩ := rfl
      rw [e, blockSum_mulVec_natAdd, ← vget_of_lt (shapeMat p d M (Z ++ Z') *ᵥ
        fun r => v (Fin.natAdd (compDim d c) r)) hlt]
      refine vget_shapeMat_append_ge Z _ (fun k'' hk'' => ?_) k' (by omega)
      rw [vget_natAdd]
      exact hv _ (by omega)
    · exact vget_of_le _ (by omega)

end Append

/-! ### `M` as the first coordinates of `I` -/

section M

variable (I : ReprRedInst) [Fact I.p.Prime] (hI : I.Valid)

/-- The inclusion of `M` as the first coordinates of `I`. -/
def embM : (Fin I.D → ZMod I.p) →+ (Fin (shapeDim I.d (extZ I)) → ZMod I.p) where
  toFun v k := vget v k
  map_zero' := funext fun k => vget_zero k
  map_add' v w := funext fun k => vget_add v w k

theorem embM_apply (v : Fin I.D → ZMod I.p) (k : Fin (shapeDim I.d (extZ I))) :
    embM I v k = vget v k := rfl

omit [Fact I.p.Prime] in
theorem D_le : I.D ≤ shapeDim I.d (extZ I) := by
  simp [extZ, shapeDim, ReprRedInst.D]

theorem vget_embM (v : Fin I.D → ZMod I.p) (k : ℕ) : vget (embM I v) k = vget v k := by
  by_cases hk : k < shapeDim I.d (extZ I)
  · rw [vget_of_lt _ hk, embM_apply]
  · rw [vget_of_le _ (Nat.le_of_not_lt hk), vget_of_le _ (le_trans (D_le I) (Nat.le_of_not_lt hk))]

include hI in
theorem embM_mem (v : Fin I.D → ZMod I.p) : embM I v ∈ univNI I := by
  rw [eq_sum_placeV (extZ I) (embM I v)]
  refine AddSubgroup.sum_mem _ fun j _ => univ_hNI2 I hI j j.2 _ ?_
  by_cases hj : (j : ℕ) < I.shape.length
  · simp [univN, hj]
  · have h0 : blkV (extZ I) j j.2 (embM I v) = 0 := by
      funext r
      have h1 : I.D ≤ compOff I.d (extZ I) j := by
        have e : compOff I.d (extZ I) I.shape.length = I.D := by
          simp [compOff, extZ, ReprRedInst.D, shapeDim]
        rw [← e]; exact compOff_mono _ (by omega)
      simp only [blkV, Pi.zero_apply]
      rw [vget_of_lt _ (compOff_add_lt _ _ j.2 _ r.2), embM_apply]
      exact vget_of_le _ (by simp only; omega)
    rw [h0]; exact zero_mem _

include hI in
theorem embM_equiv {j : ℕ} (hj : j < I.gens.length) (v : Fin I.D → ZMod I.p) :
    embM I (I.genMat j *ᵥ v) = decMat (decFp I.p) (shapeDim I.d (extZ I)) (shapeDim I.d (extZ I))
      ((Alg.genMatsL I.p (shapeDim I.d (extZ I)) I.dims I.gens
        (extShape I.dims.length (shapeT I.shape))).getD j []) *ᵥ embM I v := by
  rw [show I.dims.length = I.t from rfl, extShape_eq, genMatsL_ext I hI hj]
  funext k
  rw [embM_apply, ← vget_of_lt (shapeMat I.p I.d (fun i => decMat (decFp I.p) (I.d i) (I.d i)
    ((I.gens.getD j []).getD i [])) (extZ I) *ᵥ embM I v) k.2]
  by_cases hk : (k : ℕ) < I.D
  · have e := vget_shapeMat_append I.p (fun i => decMat (decFp I.p) (I.d i) (I.d i)
      ((I.gens.getD j []).getD i [])) (chainZ I.t) I.shape (embM I v) k hk
    refine Eq.trans ?_ e.symm
    congr 2
    funext r
    exact ((vget_embM I v r).trans (vget_of_lt v r.2)).symm
  · have e := vget_shapeMat_append_ge I.p (fun i => decMat (decFp I.p) (I.d i) (I.d i)
      ((I.gens.getD j []).getD i [])) (chainZ I.t) I.shape (embM I v) (fun k' hk' => ?_) k
      (Nat.le_of_not_lt hk)
    · refine Eq.trans ?_ e.symm
      exact vget_of_le _ (Nat.le_of_not_lt hk)
    · exact (vget_embM I v k').trans (vget_of_le v hk')

include hI in
theorem embM_inj (v : Fin I.D → ZMod I.p) (h : embM I v ∈ univPI I) : v = 0 := by
  have hP : ∀ j, Fact ((univM I).S j).field.p.Prime := univ_instP I hI
  have hQ : ∀ j, Fact (Irreducible ((univM I).S j).field.toPoly) := univ_instIrr I hI
  have h4 := (univPI_le_good I hI h).2.2.2
  funext r
  have := h4 ⟨r, by have := r.2; simp [extZ, shapeDim, ReprRedInst.D] at this ⊢; omega⟩ r.2
  rwa [embM_apply, vget_of_lt _ r.2] at this

end M

end GroupIso.Classical.W5Cogen
