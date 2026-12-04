import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Schur

/-!
# The compressed contraction: the projection along an `𝔽`-line

Linear algebra for the compressed contraction `D_{v,w}(F)(y) = F(v, P_{v,w} y)` of
`tensor:g7-unbalanced-pairing`: `P_{v,w}(y) = y - w Q(v,y)/Q(v,w)` is the
projection onto `ker Q(v, -)` along the `𝔽`-line `𝔽 w`. Over `F_p`, with the invariant pairings
`𝔅 = (V_j ⊗ V_l)^D` (`W16Jz.pairSp`) and a nonzero `N₀ ∈ 𝔅`, the `𝔽`-line through `w` is
`{x : N₀ x ∈ 𝔅 w}` (`𝔽 = End_D(V_j)` acts through `𝔅 = 𝔽 N₀`, `W16Jz.mulRight_bijective`), and
`Q(v, -)` is the tuple of the functionals `y ↦ vᵀ N y`, `N ∈ 𝔅`.

* `pair_kill`: if `vᵀ N x = 0` for every `N ∈ 𝔅`, where `N₀ x = N_c w`, `N_c ∈ 𝔅`, and some
  `vᵀ N w ≠ 0`, then `N_c = 0` (`Q(v, λ w) = λ Q(v, w)` vanishes only for `λ = 0`);
* `line_cov`: the `𝔽`-lines are covariant: if `N₀ x = N w` with `N ∈ 𝔅`, then
  `N₀ (S x) = N'' (S w)` for some `N'' ∈ 𝔅`, `S = (B h)⁻¹ᵀ` (`tensor:g7-unbalanced-pairing`: "The formula with
  the denominator makes the projector covariant also when a transported pair has pairing value
  different from `1`");
* `qw_unit`: for a basis `N_k` of `𝔅` and `x_k` with `N₀ x_k = N_k w`, the matrix
  `(vᵀ N_m x_k)_{m k}` is invertible when `Q(v, w) ≠ 0`;
* `proj_cov`: the projection `P = 1 - W (Q W)⁻¹ Q` onto `ker Q` along the columns of `W` is
  covariant for every `S` carrying `ker Q` into `ker Q'` and the columns of `W` into the span of
  the columns of `W'`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open Matrix GroupIso.W16Jz

variable {K : Type*} [Field K] {G : Type*} [Group G] {a b : ℕ} {D : Subgroup G}
  {A : G →* Matrix (Fin a) (Fin a) K} {B : G →* Matrix (Fin b) (Fin b) K}

/-- A nonzero invariant pairing `N₀` writes every invariant pairing as `X N₀`, `X` in the
commutant. -/
theorem exists_comm_mul (hA : IrrOn D A) (hB : IrrOn D B) {N₀ : Matrix (Fin a) (Fin b) K}
    (h0 : N₀ ∈ pairSp D A B) (hne : N₀ ≠ 0) {N : Matrix (Fin a) (Fin b) K}
    (hN : N ∈ pairSp D A B) : ∃ X : commSub D A, (X : Matrix (Fin a) (Fin a) K) * N₀ = N := by
  obtain ⟨X, hX⟩ := (mulRight_bijective hA hB h0 hne).2 ⟨N, hN⟩
  exact ⟨X, congrArg Subtype.val hX⟩

/-- A nonzero element of the commutant has an inverse in the commutant. -/
theorem exists_comm_inv (hA : IrrOn D A) {X : commSub D A} (hX : X ≠ 0) :
    ∃ Y : commSub D A, (Y : Matrix (Fin a) (Fin a) K) * X = 1 := by
  obtain ⟨u, hu⟩ := isUnit_of_mem_comm hA X hX
  refine ⟨↑u⁻¹, ?_⟩
  have := congrArg Subtype.val u.inv_mul
  rw [← hu]
  exact this

/-- **`Q(v, λ w) = 0` forces `λ = 0`** (`tensor:g7-unbalanced-pairing`). -/
theorem pair_kill (hA : IrrOn D A) (hB : IrrOn D B) {N₀ Nc : Matrix (Fin a) (Fin b) K}
    (h0 : N₀ ∈ pairSp D A B) (hne : N₀ ≠ 0) (hc : Nc ∈ pairSp D A B) {v : Fin a → K}
    {w x : Fin b → K} (hx : N₀ *ᵥ x = Nc *ᵥ w)
    (hv : ∀ N ∈ pairSp D A B, v ⬝ᵥ (N *ᵥ x) = 0)
    (hw : ∃ N ∈ pairSp D A B, v ⬝ᵥ (N *ᵥ w) ≠ 0) : Nc = 0 := by
  by_contra hNc
  obtain ⟨Xc, hXc⟩ := exists_comm_mul hA hB h0 hne hc
  have hXc0 : Xc ≠ 0 := by
    rintro rfl
    apply hNc
    rw [← hXc]
    simp
  obtain ⟨Xi, hXi⟩ := exists_comm_inv hA hXc0
  obtain ⟨N', hN', hne'⟩ := hw
  obtain ⟨Y, hY⟩ := exists_comm_mul hA hB h0 hne hN'
  have hmem : ((Y : Matrix (Fin a) (Fin a) K) * (Xi : Matrix (Fin a) (Fin a) K)) * N₀ ∈
      pairSp D A B :=
    mul_mem_pair h0 (Subalgebra.mul_mem _ Y.2 Xi.2)
  apply hne'
  have e : (((Y : Matrix (Fin a) (Fin a) K) * (Xi : Matrix (Fin a) (Fin a) K)) * N₀) *ᵥ x =
      N' *ᵥ w := by
    calc (((Y : Matrix (Fin a) (Fin a) K) * (Xi : Matrix (Fin a) (Fin a) K)) * N₀) *ᵥ x
        = ((Y : Matrix (Fin a) (Fin a) K) * (Xi : Matrix (Fin a) (Fin a) K)) *ᵥ
            (((Xc : Matrix (Fin a) (Fin a) K) * N₀) *ᵥ w) := by rw [← mulVec_mulVec, hx, hXc]
      _ = ((Y : Matrix (Fin a) (Fin a) K) * ((Xi : Matrix (Fin a) (Fin a) K) * (Xc : Matrix (Fin a) (Fin a) K)) * N₀) *ᵥ w := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = N' *ᵥ w := by rw [hXi, Matrix.mul_one, hY]
  rw [← e]
  exact hv _ hmem

/-- **The `𝔽`-lines are covariant** (`tensor:g7-unbalanced-pairing`). -/
theorem line_cov (hA : IrrOn D A) (hB : IrrOn D B) {N₀ N : Matrix (Fin a) (Fin b) K}
    (h0 : N₀ ∈ pairSp D A B) (hne : N₀ ≠ 0) (hN : N ∈ pairSp D A B) (g : G)
    (hinv : ∀ M ∈ pairSp D A B, A g * M * (B g)ᵀ ∈ pairSp D A B) {w x : Fin b → K}
    (hx : N₀ *ᵥ x = N *ᵥ w) :
    ∃ N'' ∈ pairSp D A B, N₀ *ᵥ ((B g⁻¹)ᵀ *ᵥ x) = N'' *ᵥ ((B g⁻¹)ᵀ *ᵥ w) := by
  have hBB : (B g)ᵀ * (B g⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one]
  have hAA : A g⁻¹ * A g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hBB' : (B g⁻¹)ᵀ * (B g)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
  set N₀' := A g * N₀ * (B g)ᵀ with hN₀'
  have hne' : N₀' ≠ 0 := by
    intro h
    apply hne
    have : A g⁻¹ * N₀' * (B g⁻¹)ᵀ = N₀ := by
      rw [hN₀', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAA, Matrix.one_mul, Matrix.mul_assoc,
        hBB, Matrix.mul_one]
    rw [← this, h]
    simp
  obtain ⟨X', hX'⟩ := exists_comm_mul hA hB (hinv _ h0) hne' h0
  refine ⟨(X' : Matrix (Fin a) (Fin a) K) * (A g * N * (B g)ᵀ), mul_mem_pair (hinv _ hN) X'.2, ?_⟩
  calc N₀ *ᵥ ((B g⁻¹)ᵀ *ᵥ x)
      = ((X' : Matrix (Fin a) (Fin a) K) * N₀') *ᵥ ((B g⁻¹)ᵀ *ᵥ x) := by rw [hX']
    _ = (X' : Matrix (Fin a) (Fin a) K) *ᵥ (A g *ᵥ (N₀ *ᵥ (((B g)ᵀ * (B g⁻¹)ᵀ) *ᵥ x))) := by
        simp only [hN₀', mulVec_mulVec, Matrix.mul_assoc]
    _ = (X' : Matrix (Fin a) (Fin a) K) *ᵥ (A g *ᵥ (N *ᵥ (((B g)ᵀ * (B g⁻¹)ᵀ) *ᵥ w))) := by
        rw [hBB, one_mulVec, one_mulVec, hx]
    _ = _ := by simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- **The projection onto `ker Q` along the columns of `W` is covariant.** -/
theorem proj_cov {n m : ℕ} {Q Q' : Matrix (Fin n) (Fin m) K} {W W' : Matrix (Fin m) (Fin n) K}
    {S : Matrix (Fin m) (Fin m) K} (hU : IsUnit (Q * W).det) (hU' : IsUnit (Q' * W').det)
    (hker : ∀ y, Q *ᵥ y = 0 → Q' *ᵥ (S *ᵥ y) = 0)
    (hcol : ∀ c, ∃ c', S *ᵥ (W *ᵥ c) = W' *ᵥ c') :
    (1 - W' * (Q' * W')⁻¹ * Q') * S = S * (1 - W * (Q * W)⁻¹ * Q) := by
  have hQP : Q * (1 - W * (Q * W)⁻¹ * Q) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hU, Matrix.one_mul, sub_self]
  have hPW' : (1 - W' * (Q' * W')⁻¹ * Q') * W' = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hU', Matrix.mul_one, sub_self]
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  simp only [Matrix.toLin'_apply]
  -- `y = P y + W c`
  set c := (Q * W)⁻¹ *ᵥ (Q *ᵥ y) with hc
  have hy : y = (1 - W * (Q * W)⁻¹ * Q) *ᵥ y + W *ᵥ c := by
    rw [hc, mulVec_mulVec, mulVec_mulVec, ← Matrix.add_mulVec, sub_add_cancel, one_mulVec]
  have hPy : Q *ᵥ ((1 - W * (Q * W)⁻¹ * Q) *ᵥ y) = 0 := by
    rw [mulVec_mulVec, hQP, zero_mulVec]
  obtain ⟨c', hc'⟩ := hcol c
  have e1 : (1 - W' * (Q' * W')⁻¹ * Q') *ᵥ (S *ᵥ ((1 - W * (Q * W)⁻¹ * Q) *ᵥ y)) =
      S *ᵥ ((1 - W * (Q * W)⁻¹ * Q) *ᵥ y) := by
    rw [Matrix.sub_mulVec, one_mulVec, ← mulVec_mulVec, hker _ hPy, mulVec_zero, sub_zero]
  have e2 : (1 - W' * (Q' * W')⁻¹ * Q') *ᵥ (S *ᵥ (W *ᵥ c)) = 0 := by
    rw [hc', mulVec_mulVec, hPW', zero_mulVec]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  conv_lhs => rw [hy, mulVec_add, mulVec_add, e1, e2, add_zero]

/-- **The matrix of the pairing values on the `𝔽`-line is invertible** when `Q(v, w) ≠ 0`
(`tensor:g7-unbalanced-pairing`). -/
theorem qw_unit (hA : IrrOn D A) (hB : IrrOn D B) {n : ℕ} (N : Fin n → Matrix (Fin a) (Fin b) K)
    (hN : ∀ k, N k ∈ pairSp D A B) (hli : LinearIndependent K N)
    (hsp : ∀ M ∈ pairSp D A B, ∃ c : Fin n → K, M = ∑ k, c k • N k) (k₀ : Fin n)
    (v : Fin a → K) (w : Fin b → K) (x : Fin n → Fin b → K)
    (hx : ∀ k, N k₀ *ᵥ x k = N k *ᵥ w) (hvw : ∃ k, v ⬝ᵥ (N k *ᵥ w) ≠ 0) :
    IsUnit ((Matrix.of fun m c => (v ᵥ* N m) c) * Matrix.of fun c k => x k c).det := by
  have hne : N k₀ ≠ 0 := hli.ne_zero k₀
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
  rw [Matrix.mulVecLin_apply, ← mulVec_mulVec] at hc
  set z := (Matrix.of fun c k => x k c) *ᵥ c with hz
  have hNz : N k₀ *ᵥ z = (∑ k, c k • N k) *ᵥ w := by
    rw [hz, Matrix.sum_mulVec]
    have : (Matrix.of fun c k => x k c) *ᵥ c = ∑ k, c k • x k := by
      funext t
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [this, mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulVec_smul, hx, Matrix.smul_mulVec]
  have hzero : ∀ m, v ⬝ᵥ (N m *ᵥ z) = 0 := by
    intro m
    have h1 : (v ᵥ* N m) ⬝ᵥ z = 0 := congrFun hc m
    rwa [← dotProduct_mulVec] at h1
  have hall : ∀ M ∈ pairSp D A B, v ⬝ᵥ (M *ᵥ z) = 0 := by
    intro M hM
    obtain ⟨a', rfl⟩ := hsp M hM
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, hzero, smul_zero]
  obtain ⟨k, hk⟩ := hvw
  have h0 := pair_kill hA hB (hN k₀) hne (Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (hN k)) hNz hall ⟨N k, hN k, hk⟩
  exact funext fun t => Fintype.linearIndependent_iff.1 hli c h0 t

end GroupIso.W18Unbal
