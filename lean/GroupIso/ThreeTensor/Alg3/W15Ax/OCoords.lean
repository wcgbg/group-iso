import GroupIso.ThreeTensor.Alg3.W15Ax.OWitness
import GroupIso.Classical.OddWhole.OrthWitt
import GroupIso.ThreeTensor.Alg3.W13Ax.UCube

/-!
# Orthogonal slots in standard coordinates

For `Ω(Q)` over a finite field `K` of odd characteristic `p` and a twist exponent `b`:

* a basis of `K^n` in which the polar form of `Q` is the standard form `Go d` of `OLet.lean`, with
  `32` hyperbolic pairs and a diagonal anisotropic part (`exists_stdCoordsO`, from the hyperbolic
  family of `GroupIso.Classical.P6Orth.orth_exists_std` and an orthogonal basis of the
  complement);
* in the twisted basis, the twists `g^{[b]}`, `g ∈ O(Q)`, are isometries of the standard form, and
  every isometry of the standard form is such a twist (`exists_oG_untwist`); so the commutators of
  standard isometries are the images of elements of `Ω(Q) = [O(Q), O(Q)]`;
* a twisted natural or dual slot `V^{[r]}`, `(V^{[r]})^*` with `r ≡ b` modulo `[K : F_p]` has the
  matrices `A g^{[b]} A'` with fixed `A A' = 1` (`slot_om`): the dual is identified with the
  natural module through the twisted polar form ("a self-dual natural module reduces a mixed
  product to the pure case", `cubic:highest-weight-setup`).

This normalizes the orthogonal cubes of one twist class to the pure cube of the standard
orthogonal group (`cubic:highest-weight-setup`, `cubic:finite-restriction`). All proved.
-/

namespace GroupIso.W15Ax

open GroupIso.Classical Matrix

/-! ## Diagonalizing a symmetric form -/

section Diag

variable {K : Type*} [Field K] {k : ℕ}

theorem exists_diag (h2 : (2 : K) ≠ 0) {H : Matrix (Fin k) (Fin k) K} (hHt : Hᵀ = H)
    (hHu : IsUnit H.det) :
    ∃ (d : Fin k → K) (w : Fin k → Fin k → K), (∀ z, d z ≠ 0) ∧
      ∀ z z', w z ⬝ᵥ H *ᵥ w z' = if z = z' then d z else 0 := by
  classical
  let _ := invertibleOfNonzero h2
  set B := Matrix.toBilin' H with hB
  have hBapp : ∀ x y, B x y = x ⬝ᵥ H *ᵥ y := fun x y => by
    rw [hB, Matrix.toBilin'_apply']
  have hsymm : LinearMap.IsSymm B := ⟨fun x y => by
    simp only [RingHom.id_apply, hBapp]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHt, dotProduct_comm]⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  have hfr : Module.finrank K (Fin k → K) = k := Module.finrank_fin_fun K
  set e : Fin k ≃ Fin (Module.finrank K (Fin k → K)) := finCongr hfr.symm
  refine ⟨fun z => B (v (e z)) (v (e z)), fun z => v (e z), fun z hz => ?_, fun z z' => ?_⟩
  · -- a null basis vector would be in the radical
    have hrad : ∀ y, B (v (e z)) y = 0 := by
      intro y
      have hy : y ∈ Submodule.span K (Set.range v) := by rw [v.span_eq]; trivial
      induction hy using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨j, rfl⟩ := hu
        by_cases hj : e z = j
        · rw [← hj]; exact hz
        · exact hv hj
      | zero => exact map_zero _
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul c a _ ha => rw [map_smul, ha, smul_zero]
    have h0 : v (e z) ᵥ* H = 0 := by
      funext j
      have := hrad (Pi.single j 1)
      rw [hBapp, Matrix.dotProduct_mulVec] at this
      simpa [dotProduct_single] using this
    have hz0 : v (e z) = 0 := by
      have := congrArg (fun u => u ᵥ* H⁻¹) h0
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hHu, Matrix.vecMul_one,
        Matrix.zero_vecMul] at this
      exact this
    exact v.ne_zero _ hz0
  · rw [← hBapp]
    by_cases h : z = z'
    · subst h; simp
    · have : e z ≠ e z' := fun h' => h (e.injective h')
      simp [h, hv this]

end Diag

/-! ## A standard basis of the polar form -/

section Coords

variable {K : Type} [Field K] {n : ℕ}

open P6Orth in
theorem stdB_val {k : ℕ} (σ : (Σ A : Blk, Fin (bd 32 k A)) ≃ Fin n) (H : Matrix (Fin k) (Fin k) K) :
    (∀ a b, stdB σ H (σ ⟨.E, a⟩) (σ ⟨.E, b⟩) = 0) ∧
    (∀ a b, stdB σ H (σ ⟨.E, a⟩) (σ ⟨.F, b⟩) = if a = b then 1 else 0) ∧
    (∀ a b, stdB σ H (σ ⟨.E, a⟩) (σ ⟨.Z, b⟩) = 0) ∧
    (∀ a b, stdB σ H (σ ⟨.F, a⟩) (σ ⟨.E, b⟩) = if a = b then 1 else 0) ∧
    (∀ a b, stdB σ H (σ ⟨.F, a⟩) (σ ⟨.F, b⟩) = 0) ∧
    (∀ a b, stdB σ H (σ ⟨.F, a⟩) (σ ⟨.Z, b⟩) = 0) ∧
    (∀ a b, stdB σ H (σ ⟨.Z, a⟩) (σ ⟨.E, b⟩) = 0) ∧
    (∀ a b, stdB σ H (σ ⟨.Z, a⟩) (σ ⟨.F, b⟩) = 0) ∧
    (∀ a b, stdB σ H (σ ⟨.Z, a⟩) (σ ⟨.Z, b⟩) = H a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a b <;>
    show blk σ _ _ (stdB σ H) a b = _ <;> simp only [stdB, mk9, blk_asm] <;>
    simp [Matrix.one_apply]

/-- The form `β(x, y) = xᵀ B y`. -/
def bil (B : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) : K := x ⬝ᵥ B *ᵥ y

theorem bil_sum_left (B : Matrix (Fin n) (Fin n) K) {ι : Type*} (s : Finset ι) (c : ι → K)
    (u : ι → Fin n → K) (y : Fin n → K) :
    bil B (∑ j ∈ s, c j • u j) y = ∑ j ∈ s, c j * bil B (u j) y := by
  simp only [bil, sum_dotProduct, smul_dotProduct, smul_eq_mul]

theorem bil_sum_right (B : Matrix (Fin n) (Fin n) K) {ι : Type*} (s : Finset ι) (c : ι → K)
    (u : ι → Fin n → K) (x : Fin n → K) :
    bil B x (∑ j ∈ s, c j • u j) = ∑ j ∈ s, c j * bil B x (u j) := by
  simp only [bil, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul,
    smul_eq_mul]

/-- **A standard family for the polar form**: `32` hyperbolic pairs and an orthogonal basis of
the complement. -/
theorem exists_orth_family [Fintype K] (h2 : (2 : K) ≠ 0) (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) :
    ∃ (k : ℕ) (d : Fin k → K) (v : OL 32 k → Fin n → K), (∀ z, d z ≠ 0) ∧ 64 + k = n ∧
      ∀ x y, bil (polarMat Q) (v x) (v y) = Go d x y := by
  classical
  obtain ⟨k, σ, H, g₀, hHt, hHu, hgram⟩ := P6Orth.orth_exists_std h2 Q hV hS
  rw [P6Orth.polarMat_compGL] at hgram
  obtain ⟨d, w, hd, hw⟩ := exists_diag h2 hHt hHu
  obtain ⟨sEE, sEF, sEZ, sFE, sFF, sFZ, sZE, sZF, sZZ⟩ := stdB_val σ H
  set B := polarMat Q
  set col : Fin n → Fin n → K := fun j r => (g₀ : Matrix (Fin n) (Fin n) K) r j
  have hcol : ∀ i j, bil B (col i) (col j) = P6Orth.stdB σ H i j := by
    intro i j
    rw [← hgram, P6Orth.transpose_mul_mul_apply]; rfl
  set v : OL 32 k → Fin n → K := fun x => match x with
    | .inl (i, false) => col (σ ⟨.E, i⟩)
    | .inl (i, true) => col (σ ⟨.F, i⟩)
    | .inr z => ∑ j, w z j • col (σ ⟨.Z, j⟩)
  have hcard : 64 + k = n := by
    have := Fintype.card_congr σ
    simp only [Fintype.card_sigma, Fintype.card_fin] at this
    rw [show (∑ A : P6Orth.Blk, P6Orth.bd 32 k A) = 32 + 32 + k from
      P6Orth.Blk.sum_eq (fun A => P6Orth.bd 32 k A)] at this
    omega
  refine ⟨k, d, v, hd, hcard, fun x y => ?_⟩
  -- the Gram matrix on the anisotropic part
  have hZ : ∀ z z', bil B (v (.inr z)) (v (.inr z')) = if z = z' then d z else 0 := by
    intro z z'
    simp only [v, bil_sum_left, bil_sum_right, hcol, sZZ]
    rw [← hw z z']
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    ring
  have hHZ : ∀ (i : Fin n) (hi : ∀ j, P6Orth.stdB σ H i (σ ⟨.Z, j⟩) = 0) (z : Fin k),
      bil B (col i) (v (.inr z)) = 0 := by
    intro i hi z
    simp only [v, bil_sum_right, hcol, hi, mul_zero, Finset.sum_const_zero]
  have hZH : ∀ (i : Fin n) (hi : ∀ j, P6Orth.stdB σ H (σ ⟨.Z, j⟩) i = 0) (z : Fin k),
      bil B (v (.inr z)) (col i) = 0 := by
    intro i hi z
    simp only [v, bil_sum_left, hcol, hi, mul_zero, Finset.sum_const_zero]
  rcases x with ⟨i, s⟩ | z <;> rcases y with ⟨j, t⟩ | z'
  · cases s <;> cases t <;> simp only [v, hcol, sEE, sEF, sFE, sFF, Go_apply, ptO_inl, W14Ax.pt,
      gs_inl] <;> simp [Prod.ext_iff, eq_comm]
  · cases s
    · simp only [Go_apply, ptO_inl]; rw [hHZ _ (fun j => sEZ i j)]; simp
    · simp only [Go_apply, ptO_inl]; rw [hHZ _ (fun j => sFZ i j)]; simp
  · cases t
    · simp only [Go_apply, ptO_inr]; rw [hZH _ (fun j' => sZE j' j)]; simp
    · simp only [Go_apply, ptO_inr]; rw [hZH _ (fun j' => sZF j' j)]; simp
  · rw [hZ, Go_apply]
    simp [eq_comm]

/-- **Standard coordinates** for the polar form of `Q`: an invertible change of basis `R₀` with
`R₀ᵀ B R₀ = Go d`. -/
theorem exists_stdCoordsO [Fintype K] (h2 : (2 : K) ≠ 0) (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) :
    ∃ (k : ℕ) (d : Fin k → K) (R₀ : Matrix (Fin n) (OL 32 k) K) (R₀' : Matrix (OL 32 k) (Fin n) K),
      (∀ z, d z ≠ 0) ∧ R₀ * R₀' = 1 ∧ R₀' * R₀ = 1 ∧ R₀ᵀ * polarMat Q * R₀ = Go d := by
  classical
  obtain ⟨k, d, v, hd, hcard, hv⟩ := exists_orth_family h2 Q hV hS
  set R₀ : Matrix (Fin n) (OL 32 k) K := Matrix.of fun i x => v x i
  have hG : R₀ᵀ * polarMat Q * R₀ = Go d := by
    ext x y
    rw [← hv x y]
    simp only [bil, R₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  set L : Matrix (OL 32 k) (Fin n) K := Hm d * R₀ᵀ * polarMat Q
  have hLR : L * R₀ = 1 := by
    simp only [L, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R₀ᵀ, hG, Hm_mul_Go d hd]
  -- a left inverse of a square matrix is a right inverse
  have hc : Fintype.card (OL 32 k) = Fintype.card (Fin n) := by
    simp [Fintype.card_sum, Fintype.card_prod, ← hcard]
  set e := Fintype.equivOfCardEq hc
  have hRL : R₀ * L = 1 := by
    have h1 : L.submatrix e.symm id * R₀.submatrix id e.symm = 1 := by
      rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hLR,
        Matrix.submatrix_one_equiv]
    have h2' := mul_eq_one_comm.1 h1
    rw [Matrix.submatrix_mul_equiv] at h2'
    simpa using h2'
  exact ⟨k, d, R₀, L, hd, hRL, hLR, hG⟩

end Coords

/-! ## Twists -/

section Twist

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- The Frobenius twist of a rectangular matrix. -/
noncomputable def twR {α β : Type*} (b : ℕ) (M : Matrix α β K) : Matrix α β K :=
  M.map (iterateFrobenius K p b)

omit [Fintype K] in
theorem twR_mul {α β γ : Type*} [Fintype β] (b : ℕ) (M : Matrix α β K) (N : Matrix β γ K) :
    twR (p := p) b (M * N) = twR (p := p) b M * twR (p := p) b N :=
  Matrix.map_mul

omit [Fintype K] in
theorem twR_transpose {α β : Type*} (b : ℕ) (M : Matrix α β K) :
    twR (p := p) b Mᵀ = (twR (p := p) b M)ᵀ := by
  ext i j; simp [twR]

omit [Fintype K] in
theorem twR_one {α : Type*} [DecidableEq α] (b : ℕ) :
    twR (p := p) b (1 : Matrix α α K) = 1 := by
  ext i j; by_cases h : i = j <;> simp [twR, Matrix.one_apply, h]

omit [Fintype K] in
theorem twR_eq_twM (b : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    twR (p := p) b M = W13Ax.twM (p := p) b M := rfl

omit [Fintype K] in
theorem twR_Go {k m : ℕ} (b : ℕ) (d : Fin k → K) :
    twR (p := p) b (Go d : Matrix (OL m k) (OL m k) K) =
      Go (fun z => iterateFrobenius K p b (d z)) := by
  ext x y
  simp only [twR, Matrix.map_apply, Go_apply]
  split_ifs
  · cases x <;> simp
  · simp

theorem twM_inv_twM' (b : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    W13Ax.twM (p := p) b (W13Ax.twM (p := p) (Nat.log p (Fintype.card K) * b - b) M) = M := by
  ext i j; simp [W13Ax.twM, W11Ax.frob_inverse]

theorem twM_twM_inv' (b : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    W13Ax.twM (p := p) (Nat.log p (Fintype.card K) * b - b) (W13Ax.twM (p := p) b M) = M := by
  have he := W11Ax.one_le_log (p := p) (K := K)
  ext i j
  simp only [W13Ax.twM, Matrix.map_apply, iterateFrobenius_def, ← pow_mul, ← pow_add]
  rw [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left b he), W11Ax.frob_period]

/-- **Untwisting**: every isometry of the twisted polar form is the twist of an element of
`O(Q)` (`2 ≠ 0`). -/
theorem exists_oG_untwist (h2 : (2 : K) ≠ 0) {Q : QuadraticForm K (Fin n → K)}
    (hV : (ClForm.orthogonal Q).Valid) (b : ℕ) {k : Matrix (Fin n) (Fin n) K}
    (hk : kᵀ * W13Ax.twM (p := p) b (polarMat Q) * k = W13Ax.twM (p := p) b (polarMat Q)) :
    ∃ g : GL (Fin n) K, g ∈ oG Q ∧ W13Ax.twM (p := p) b (g : Matrix (Fin n) (Fin n) K) = k := by
  set c := Nat.log p (Fintype.card K) * b - b
  have hBu : IsUnit (W13Ax.twM (p := p) b (polarMat Q)).det := by
    rw [W13Ax.twM_det]; exact (isUnit_polarMat_det Q hV).map _
  have hdk : k.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hk
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at this
    exact hBu.ne_zero this.symm
  have hdet : (W13Ax.twM (p := p) c k).det ≠ 0 := by
    rw [W13Ax.twM_det]; exact (map_ne_zero _).2 hdk
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (W13Ax.twM (p := p) c k) hdet, ?_,
    twM_inv_twM' b k⟩
  refine P6Orth.mem_oG_of_gram h2 Q _ ?_
  change (W13Ax.twM (p := p) c k)ᵀ * polarMat Q * W13Ax.twM (p := p) c k = polarMat Q
  have := congrArg (W13Ax.twM (p := p) c) hk
  rwa [W13Ax.twM_mul, W13Ax.twM_mul, ← twR_eq_twM, ← twR_eq_twM, ← twR_eq_twM, twR_transpose,
    twR_eq_twM, twR_eq_twM, twR_eq_twM, twM_twM_inv'] at this

/-- **Orthogonal slots**: a twisted natural or dual slot with exponent `r ≡ b` is, up to a fixed
change of coordinates, the twist `g ↦ g^{[b]}` on `O(Q)`. -/
theorem slot_om {Q : QuadraticForm K (Fin n → K)} (hV : (ClForm.orthogonal Q).Valid) (b r : ℕ)
    (d : Bool) (hr : r ≡ b [MOD Nat.log p (Fintype.card K)]) :
    ∃ A A' : Matrix (Fin n) (Fin n) K, A * A' = 1 ∧ A' * A = 1 ∧ ∀ g : GL (Fin n) K, g ∈ oG Q →
      ((twistDualHom p n r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        A * W13Ax.twM (p := p) b g * A' := by
  rw [W11Ax.twistDualHom_eq_of_modEq hr]
  cases d with
  | false =>
    refine ⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1, fun g _ => ?_⟩
    simp only [Matrix.one_mul, Matrix.mul_one]
    rfl
  | true =>
    set Bb := W13Ax.twM (p := p) b (polarMat Q)
    have hBu : IsUnit Bb.det := by
      rw [W13Ax.twM_det]; exact (isUnit_polarMat_det Q hV).map _
    refine ⟨Bb, Bb⁻¹, Matrix.mul_nonsing_inv _ hBu, Matrix.nonsing_inv_mul _ hBu, fun g hg => ?_⟩
    have hk : (W13Ax.twM (p := p) b (g : Matrix (Fin n) (Fin n) K))ᵀ * Bb *
        W13Ax.twM (p := p) b g = Bb := by
      simp only [Bb, ← twR_eq_twM]
      rw [← twR_transpose, ← twR_mul, ← twR_mul, polarMat_isometry Q g hg]
    change ((((twistHom p n b g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ = _
    rw [Matrix.coe_units_inv, W13Ax.twistHom_coe, Matrix.transpose_nonsing_inv]
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hk, Matrix.mul_nonsing_inv _ hBu]

end Twist

end GroupIso.W15Ax
