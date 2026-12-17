import GroupIso.MTC.Alg.W7.FlagSpanP
import GroupIso.MTC.Alg.W7.Spec

/-!
# The radical powers and the obstruction flag of one layer: the subspace `KerS`

For lists `Ji`, `Ji1` spanning `J^i` and `J^{i+1}`, `kerSL` spans
`KerS = {z ∈ J^i : z + z^* ∈ J^{i+1}}` (`spanP_kerSL`): the solutions `(c, d)` of
`Σ_k c_k (y_k + y_k^*) + Σ_l d_l w_l = 0` are mapped onto `KerS` by `(c, d) ↦ Σ_k c_k y_k`
(in characteristic two).
-/

namespace GroupIso.W7MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W5MTC GroupIso.FqLA
  Matrix GroupIso.W7MTC.LCtx

variable {x : NormInst}

/-- **`kerSL` spans `KerS`.** -/
theorem spanP_kerSL (hx : x.Valid) {i : ℕ} {Ji Ji1 : List FPair}
    (hJi : spanP x Ji = x.JJ ^ i) (hJi1 : spanP x Ji1 = x.JJ ^ (i + 1)) :
    spanP x (kerSL x.field x.n Ji Ji1) = KerS x i := by
  have hF := hx.1
  have := charP_two_of hx
  have h2 : ∀ a : E x.n x.field.K, a + a = 0 := fun a => (lay hx 1 le_rfl).add_self a
  set σ := estar x.n x.field.K
  set L : List FVec := Ji.map fun b => pairToVec x.n (addP x.field x.n b (starPairL x.n b))
  set L' : List FVec := Ji1.map (pairToVec x.n)
  have hL : L.length = Ji.length := by simp [L]
  have hL' : L'.length = Ji1.length := by simp [L']
  have hlb : ∀ k : Fin L.length, lbOf x.field (NN x.n) L k =
      ofE (decPair x.field.dec x.n (Ji[(k : ℕ)]'(hL ▸ k.2)) +
        σ (decPair x.field.dec x.n (Ji[(k : ℕ)]'(hL ▸ k.2)))) := by
    intro k
    simp only [lbOf, L, Fin.getElem_fin, List.getElem_map, decVec_pairToVec, decPair_addP hF,
      decPair_starPairL]
    rfl
  have hlb' : ∀ k : Fin L'.length, lbOf x.field (NN x.n) L' k =
      ofE (decPair x.field.dec x.n (Ji1[(k : ℕ)]'(hL' ▸ k.2))) := by
    intro k
    simp only [lbOf, L', Fin.getElem_fin, List.getElem_map, decVec_pairToVec]
  -- the projection `(c, d) ↦ Σ_k c_k y_k`
  have hlen : (L ++ L').length = Ji.length + Ji1.length := by simp [hL, hL']
  let idx1 : Fin Ji.length → Fin (L ++ L').length := fun k => ⟨k, by rw [hlen]; omega⟩
  let idx2 : Fin Ji1.length → Fin (L ++ L').length := fun l => ⟨Ji.length + l, by rw [hlen]; omega⟩
  let y : Fin Ji.length → E x.n x.field.K := fun k => decPair x.field.dec x.n Ji[(k : ℕ)]
  let w : Fin Ji1.length → E x.n x.field.K := fun l => decPair x.field.dec x.n Ji1[(l : ℕ)]
  let P : (Fin (L ++ L').length → x.field.K) →ₗ[x.field.K] E x.n x.field.K :=
    { toFun := fun v => ∑ k, v (idx1 k) • y k
      map_add' := fun v v' => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  let W : (Fin (L ++ L').length → x.field.K) → E x.n x.field.K := fun v =>
    ∑ l, v (idx2 l) • w l
  have hW : ∀ v, W v ∈ x.JJ ^ (i + 1) := fun v => by
    rw [← hJi1]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (mem_spanP_of_mem
      (List.getElem_mem _))
  have hP : ∀ v, P v ∈ x.JJ ^ i := fun v => by
    rw [← hJi]
    show ∑ k, v (idx1 k) • y k ∈ _
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (mem_spanP_of_mem
      (List.getElem_mem _))
  have hPσ : ∀ v, P v + σ (P v) = ∑ k, v (idx1 k) • (y k + σ (y k)) := by
    intro v
    show ∑ k, v (idx1 k) • y k + σ.toLin (∑ k, v (idx1 k) • y k) = _
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smul, smul_add]
  -- the matrix of the equations
  have hM : ∀ v, decMat x.field.dec (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L')) *ᵥ v
      = ofE (P v + σ (P v) + W v) := by
    intro v
    rw [colsToMat_append_mulVec, comb]
    simp only [hlb, hlb']
    rw [hPσ, ofE_add, ofE_sum, ofE_sum]
    congr 1
    · refine (Fintype.sum_equiv (finCongr hL) _ _ fun k => ?_)
      simp only [finCongr_apply, ofE_smul]
      rfl
    · refine (Fintype.sum_equiv (finCongr hL') _ _ fun k => ?_)
      simp only [finCongr_apply, ofE_smul]
      congr 2
      exact Fin.ext (by simp [idx2, hL])
  have hcorr : corrMat x.field x.n (Ji, Ji1, [], []) = colsToMat (NN x.n) (L ++ L') := rfl
  have hcols : corrCols x.field x.n (Ji, Ji1, [], []) = L ++ L' := rfl
  have hker := kernel_span hF (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L'))
  have hwf := kernel_wellFormed hF (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L'))
  -- the generators
  have hgen : ∀ c ∈ kernel x.field (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L')),
      decPair x.field.dec x.n (vecToPair x.n (mulVecR x.field (NN x.n) Ji.length
        (colsToMat (NN x.n) (Ji.map (pairToVec x.n))) (c.take Ji.length))) =
        P (decVec x.field.dec _ c) := by
    intro c _
    rw [decPair_vecToPair, decVec_mulVecR hF, decMat_colsToMat_mulVec' _ (by simp)]
    apply ofE_injective
    rw [ofE_toE]
    show _ = ofE (∑ k : Fin Ji.length, _)
    rw [ofE_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ofE_smul, List.getD_eq_getElem _ _ (by simp), List.getElem_map, decVec_pairToVec]
    congr 1
    simp only [decVec]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt k.2, ← List.getD_eq_getElem?_getD]
  have hgenK : ∀ c ∈ kernel x.field (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L')),
      P (decVec x.field.dec _ c) ∈ KerS x i := by
    intro c hc
    have hv : decVec x.field.dec _ c ∈ LinearMap.ker
        (decMat x.field.dec (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L'))).mulVecLin :=
      hker ▸ Submodule.subset_span ⟨c, hc, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hM] at hv
    have hv' : P (decVec x.field.dec _ c) + σ (P (decVec x.field.dec _ c)) =
        W (decVec x.field.dec _ c) := by
      have h0 := ofE_injective (hv.trans (map_zero (ιE x)).symm)
      have := congrArg (· + W (decVec x.field.dec _ c)) h0
      simp only [zero_add, add_assoc, h2, add_zero] at this
      exact this
    refine ⟨hP _, ?_⟩
    simp only [SetLike.mem_coe]
    rw [Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply]
    exact hv' ▸ hW _
  apply le_antisymm
  · rw [spanP_le_iff]
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    have hc' : c ∈ kernel x.field (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L')) := hc
    rw [hgen c hc']
    exact hgenK c hc'
  · intro z hz
    obtain ⟨hzI, hzI'⟩ := hz
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply]
      at hzI'
    rw [← hJi, spanP] at hzI
    rw [← hJi1, spanP] at hzI'
    obtain ⟨c0, hc0⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hzI
    obtain ⟨d0, hd0⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hzI'
    let v : Fin (L ++ L').length → x.field.K := fun m =>
      if h : (m : ℕ) < Ji.length then c0 ⟨m, h⟩ else
        d0 ⟨m - Ji.length, by have := m.2; have h' := hlen; omega⟩
    have hPv : P v = z := by
      rw [← hc0]
      show ∑ k, v (idx1 k) • y k = _
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [v, idx1, k.isLt, dite_true]
      rfl
    have hWv : W v = z + σ z := by
      rw [← hd0]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [v, idx2, show ¬ (Ji.length + (l : ℕ) < Ji.length) by omega, dite_false,
        Nat.add_sub_cancel_left]
      rfl
    have hv : v ∈ spanVecs x.field.dec _ (kernel x.field (NN x.n) (L ++ L').length
        (colsToMat (NN x.n) (L ++ L'))) := by
      rw [hker, LinearMap.mem_ker, Matrix.mulVecLin_apply, hM, hPv, hWv, h2]
      exact map_zero (ιE x)
    have hz' : z ∈ (spanVecs x.field.dec _ (kernel x.field (NN x.n) (L ++ L').length
        (colsToMat (NN x.n) (L ++ L')))).map P := ⟨v, hv, hPv⟩
    rw [spanVecs, Submodule.map_span] at hz'
    refine (Submodule.span_le.2 ?_) hz'
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    rw [← hgen c hc]
    exact mem_spanP_of_mem (List.mem_map_of_mem hc)

end GroupIso.W7MTC
