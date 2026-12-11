import GroupIso.Deg2.W7ClTwo.QInv
import GroupIso.Deg2.W5Cl.OddMTC.Transfer

/-!
# Quadratic forms of matrices in characteristic two

The quadratic tuples of `cor:form-tuples-char2` (`MTC.FormInst`) are polynomials
`decQF M = Σ_{i,j} M_ij X_i X_j` (`cor:form-tuples-char2`), transformed by `g ↦ g ∘ Lᵀ` (`polyComp`).
For the form step of the characteristic-two classical solver (`family:projected-equation-construction`) we need:

* `qPoly M`: the polynomial `Σ_{i,j} M_ij X_i X_j`, with `decQF dec n Mt = qPoly (decMat …)`;
  `qPolyL`: it is linear in `M`; `polyComp_qPoly`: `qPoly M ∘ Lᵀ = qPoly (L M Lᵀ)`;
  `eval_qPoly`: its values are `W7ClTwo.qf M`;
* `qPoly_add_transpose`: in characteristic `2`, `qPoly (N + Nᵀ) = 0`; `qPoly_eq_zero_of_alt`: a
  matrix with zero diagonal and `N_ij + N_ji = 0` has zero quadratic polynomial;
  `alt_of_qf_eq_zero`: conversely, zero values force these equations;
* `specOver_of_ringEquiv_q`: the transfer of coset answers along a ring isomorphism of the
  decodings (as `W7ClOdd.specOver_of_ringEquiv`), now with quadratic tuples.
-/

namespace GroupIso.W9Forms

open Matrix MvPolynomial GroupIso.MTC

noncomputable section

section QPoly

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The quadratic polynomial `Σ_{i,j} M_ij X_i X_j` of a square matrix. -/
def qPoly (M : Matrix (Fin n) (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ i, ∑ j, C (M i j) * X i * X j

theorem decQF_eq (dec : FElt → K) (Mt : FMat) : decQF dec n Mt = qPoly (decMat dec n n Mt) := rfl

theorem qPoly_add (M N : Matrix (Fin n) (Fin n) K) : qPoly (M + N) = qPoly M + qPoly N := by
  simp only [qPoly, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem qPoly_smul (c : K) (M : Matrix (Fin n) (Fin n) K) : qPoly (c • M) = C c * qPoly M := by
  simp only [qPoly, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem qPoly_neg (M : Matrix (Fin n) (Fin n) K) : qPoly (-M) = -qPoly M := by
  simp [qPoly, Finset.sum_neg_distrib, neg_mul]

theorem qPoly_sub (M N : Matrix (Fin n) (Fin n) K) : qPoly (M - N) = qPoly M - qPoly N := by
  rw [sub_eq_add_neg, qPoly_add, qPoly_neg, ← sub_eq_add_neg]

theorem qPoly_transpose (M : Matrix (Fin n) (Fin n) K) : qPoly Mᵀ = qPoly M := by
  simp only [qPoly, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `eval v (qPoly M) = vᵀ M v`. -/
theorem eval_qPoly (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    eval v (qPoly M) = W7ClTwo.qf M v := by
  simp only [qPoly, map_sum, map_mul, eval_C, eval_X, W7ClTwo.qf, dotProduct, mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The transformation of quadratic polynomials**: `qPoly M ∘ A = qPoly (Aᵀ M A)`. -/
theorem polyComp_qPoly (M A : Matrix (Fin n) (Fin n) K) :
    polyComp (qPoly M) A = qPoly (Aᵀ * M * A) := by
  have hL : polyComp (qPoly M) A = ∑ i, ∑ j, ∑ k, ∑ l,
      C (M i j) * C (A i l) * C (A j k) * X l * X k := by
    simp only [polyComp, qPoly, map_sum, map_mul, bind₁_C_right, bind₁_X_right, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hR : qPoly (Aᵀ * M * A) = ∑ k, ∑ l, ∑ j, ∑ i,
      C (M i j) * C (A i k) * C (A j l) * X k * X l := by
    simp only [qPoly, Matrix.mul_apply, transpose_apply, Finset.sum_mul, map_sum, map_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hL, hR]
  calc ∑ i, ∑ j, ∑ k, ∑ l, C (M i j) * C (A i l) * C (A j k) * X l * X k
      = ∑ i, ∑ j, ∑ k, ∑ l, C (M i j) * C (A i k) * C (A j l) * X k * X l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, ∑ l, C (M i j) * C (A i k) * C (A j l) * X k * X l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, C (M i j) * C (A i k) * C (A j l) * X k * X l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, C (M i j) * C (A i k) * C (A j l) * X k * X l := Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, C (M i j) * C (A i k) * C (A j l) * X k * X l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ j, ∑ i, C (M i j) * C (A i k) * C (A j l) * X k * X l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm

/-- `qPoly M ∘ Lᵀ = qPoly (L M Lᵀ)`, the form of `FormInst.SolSet`. -/
theorem polyComp_qPoly_transpose (M L : Matrix (Fin n) (Fin n) K) :
    polyComp (qPoly M) Lᵀ = qPoly (L * M * Lᵀ) := by
  rw [polyComp_qPoly, transpose_transpose]

/-- In characteristic `2`, `qPoly (N + Nᵀ) = 0`. -/
theorem qPoly_add_transpose [CharP K 2] (N : Matrix (Fin n) (Fin n) K) : qPoly (N + Nᵀ) = 0 := by
  rw [qPoly_add, qPoly_transpose, ← two_mul]
  have : (2 : MvPolynomial (Fin n) K) = 0 := by
    rw [show (2 : MvPolynomial (Fin n) K) = C 2 from (map_ofNat C 2).symm, CharTwo.two_eq_zero,
      map_zero]
  rw [this, zero_mul]

/-- The strictly upper triangular part of a matrix. -/
def upperPart (N : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i < j then N i j else 0

/-- In characteristic `2`, a matrix with zero diagonal and `N_ij + N_ji = 0` is `U + Uᵀ` for its
strictly upper triangular part `U`. -/
theorem eq_upper_add_transpose [CharP K 2] {N : Matrix (Fin n) (Fin n) K}
    (hd : ∀ i, N i i = 0) (hs : ∀ i j, N i j + N j i = 0) :
    N = upperPart N + (upperPart N)ᵀ := by
  ext i j
  simp only [upperPart, Matrix.add_apply, transpose_apply, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.2 h.le]
  · simp [hd]
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, zero_add]
    have := hs i j
    rw [← CharTwo.sub_eq_add, sub_eq_zero] at this
    exact this

theorem qPoly_eq_zero_of_alt [CharP K 2] {N : Matrix (Fin n) (Fin n) K}
    (hd : ∀ i, N i i = 0) (hs : ∀ i j, N i j + N j i = 0) : qPoly N = 0 := by
  rw [eq_upper_add_transpose hd hs]
  exact qPoly_add_transpose _

/-- Zero values force zero diagonal and `N_ij + N_ji = 0`. -/
theorem alt_of_qf_eq_zero {N : Matrix (Fin n) (Fin n) K} (h : ∀ v, W7ClTwo.qf N v = 0) :
    (∀ i, N i i = 0) ∧ ∀ i j, N i j + N j i = 0 := by
  have hd : ∀ i, N i i = 0 := by
    intro i
    have := h (Pi.single i 1)
    simpa [W7ClTwo.qf, mulVec_single, dotProduct_single] using this
  refine ⟨hd, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij; rw [hd, add_zero]
  have := h (Pi.single i 1 + Pi.single j 1)
  simp only [W7ClTwo.qf, mulVec_add, mulVec_single, add_dotProduct, dotProduct_add] at this
  simpa [hd, Pi.add_apply, Pi.single_apply, hij, Ne.symm hij, add_comm] using this

end QPoly

/-! ### Transfer of coset answers along a ring isomorphism, with quadratic tuples -/

section Transfer

variable {K K' : Type*} [CommRing K] [CommRing K'] {e : K ≃+* K'}
  {dec : FElt → K} {dec' : FElt → K'} {z : FormInst}

theorem qPoly_map {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    qPoly (M.map e) = MvPolynomial.map (e : K →+* K') (qPoly M) := by
  simp [qPoly, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

theorem map_injective_q {n : ℕ} :
    Function.Injective (MvPolynomial.map (σ := Fin n) (e : K →+* K')) :=
  MvPolynomial.map_injective _ e.injective

theorem mem_solSet_iff_q (hdec : ∀ a, dec' a = e (dec a)) (L : GL (Fin z.n) K) :
    W7ClOdd.glEquiv e z.n L ∈ z.SolSet dec' ↔ L ∈ z.SolSet dec := by
  simp only [FormInst.SolSet, Set.mem_ofPred_eq]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · simp only [decTuple, W7ClOdd.decMat_comp hdec, W7ClOdd.glEquiv_val]
    rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
    exact ⟨fun h => W7ClOdd.map_injective_e (e := e) h, fun h => by rw [h]⟩
  · simp only [decQFTuple, decQF_eq, W7ClOdd.decMat_comp hdec, W7ClOdd.glEquiv_val,
      polyComp_qPoly_transpose]
    rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, qPoly_map, qPoly_map]
    exact ⟨fun h => map_injective_q (e := e) h, fun h => by rw [h]⟩

theorem mem_autSet_iff_q (hdec : ∀ a, dec' a = e (dec a)) (U : GL (Fin z.n) K) :
    W7ClOdd.glEquiv e z.n U ∈ z.AutSet dec' ↔ U ∈ z.AutSet dec := by
  simp only [FormInst.AutSet, Set.mem_ofPred_eq]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · simp only [decTuple, W7ClOdd.decMat_comp hdec, W7ClOdd.glEquiv_val]
    rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
    exact ⟨fun h => W7ClOdd.map_injective_e (e := e) h, fun h => by rw [h]⟩
  · simp only [decQFTuple, decQF_eq, W7ClOdd.decMat_comp hdec, W7ClOdd.glEquiv_val,
      polyComp_qPoly_transpose]
    rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, qPoly_map, qPoly_map]
    exact ⟨fun h => map_injective_q (e := e) h, fun h => by rw [h]⟩

/-- **Transfer of coset answers, with quadratic tuples.** For decodings `dec' = e ∘ dec` along a
ring isomorphism `e`, a correct answer for `dec'` is a correct answer for `dec`. -/
theorem specOver_of_ringEquiv_q (hdec : ∀ a, dec' a = e (dec a)) {out : MatCosetOut}
    (h : z.SpecOver dec' out) : z.SpecOver dec out := by
  rcases out with _ | ⟨w, gs⟩
  · intro L hL
    exact h _ ((mem_solSet_iff_q hdec L).2 hL)
  · obtain ⟨L₀', hw, hL₀', gs', hgs, hgen⟩ := h
    set φ := W7ClOdd.glEquiv e z.n
    refine ⟨φ.symm L₀', ?_, ?_, gs'.map φ.symm, ?_, fun U => ?_⟩
    · apply W7ClOdd.map_injective_e (e := e)
      show (decMat dec z.n z.n w).map e = ((φ.symm L₀' : GL (Fin z.n) K) : Matrix _ _ K).map e
      rw [← W7ClOdd.decMat_comp hdec, hw, ← W7ClOdd.glEquiv_val, MulEquiv.apply_symm_apply]
    · rw [← mem_solSet_iff_q hdec, MulEquiv.apply_symm_apply]; exact hL₀'
    · rw [List.forall₂_map_right_iff]
      refine hgs.imp fun l U' hl => ?_
      apply W7ClOdd.map_injective_e (e := e)
      show (decMat dec z.n z.n l).map e = ((φ.symm U' : GL (Fin z.n) K) : Matrix _ _ K).map e
      rw [← W7ClOdd.decMat_comp hdec, hl, ← W7ClOdd.glEquiv_val, MulEquiv.apply_symm_apply]
    · rw [← mem_autSet_iff_q hdec, ← hgen]
      have hset : {U | U ∈ gs'.map φ.symm} = φ.symm.toMonoidHom '' {U | U ∈ gs'} := by
        ext U; simp
      rw [hset, ← MonoidHom.map_closure, Subgroup.mem_map]
      constructor
      · rintro ⟨V, hV, rfl⟩
        change φ (φ.symm V) ∈ _
        rw [MulEquiv.apply_symm_apply]; exact hV
      · intro hU
        exact ⟨φ U, hU, by simp⟩

end Transfer

end

end GroupIso.W9Forms
