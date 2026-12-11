import GroupIso.Classical.W6CubH1.OnsPar

/-!
# Block coordinates of the factors on the nonsplit orthogonal parabolic (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab_nonsplit` (`tensor:omega-cubic-cohomology`: "Use the polar
form to identify dual occurrences. Write `V = A ⊕ Z ⊕ A^*`"), namespace `GroupIso.W6CubH1`:

* `twist_levi_lZ_mulVec`, `twist_rad_mulVec`: the Frobenius twists of the Levi, torus and radical
  elements in block coordinates;
* `dual_eq_conj`: on `O(Q)`, the contragredient is conjugate to the natural action by the polar
  Gram matrix (`g^{-t} = B g B⁻¹`), so every factor `V^{[r]}` or `V^{[r]*}` is identified with
  `V^{[r]}`;
* `facE`: coordinates `V^{[r]} ≅ A × Z × A^*` (upper block `E`, middle block `Z`, lower block
  `E^*` of the standard coordinates), and the actions of the Levi (`facE_levi`) and of the radical
  (`facE_rad`) in them.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical GroupIso.Classical.P6Orth GroupIso.Classical.P6bC2OrthH1 Matrix

variable {K : Type} [Field K] [CharP K 2] {m n : ℕ} (σ : (Σ A : Blk, Fin (bd m 2 A)) ≃ Fin n)

omit [CharP K 2] in
theorem twistHom_val {p : ℕ} [Fact p.Prime] [CharP K p] {N : ℕ} (r : ℕ) (g : GL (Fin N) K) :
    ((twistHom p N r g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) =
      (g : Matrix (Fin N) (Fin N) K).map (iterateFrobenius K p r) := rfl

/-- The twist of `ℓ(A) diag(1, 1, T)` in block coordinates. -/
theorem twist_levi_lZ_mulVec (r : ℕ) (A : GL (Fin m) K) (T : GL (Fin 2) K) (w : Fin n → K) :
    ((twistHom 2 n r (leviGL σ A * lZGL σ T) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w =
      mk3 σ (tw r A *ᵥ vblk σ .E w)
        ((((twistHom 2 m r A)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ vblk σ .F w)
        (tw r T *ᵥ vblk σ .Z w) := by
  have hAi : (((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).map (iterateFrobenius K 2 r) =
      (((twistHom 2 m r A)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
    rw [← map_inv]; rfl
  conv_lhs => rw [eq_mk3 σ w]
  rw [map_mul, Units.val_mul, twistHom_val, twistHom_val, leviGL_coe, leviM, lZGL_coe, mk9_map,
    mk9_map, mk9_mul, mk9_mulVec]
  simp only [Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.transpose_map, hAi, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.zero_mulVec]
  rfl

/-- The twist of `u(Y, C)` in block coordinates. -/
theorem twist_rad_mulVec (r : ℕ) (H : Matrix (Fin 2) (Fin 2) K) (Y : Matrix (Fin 2) (Fin m) K)
    (C : Matrix (Fin m) (Fin m) K) (w : Fin n → K) :
    ((twistHom 2 n r (radGL σ H Y C) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w =
      mk3 σ (vblk σ .E w + C.map (iterateFrobenius K 2 r) *ᵥ vblk σ .F w +
          ((Y.map (iterateFrobenius K 2 r))ᵀ * H.map (iterateFrobenius K 2 r)) *ᵥ vblk σ .Z w)
        (vblk σ .F w) (-(Y.map (iterateFrobenius K 2 r)) *ᵥ vblk σ .F w + vblk σ .Z w) := by
  have h : ((radGL σ H Y C : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
      (iterateFrobenius K 2 r) = radM σ (H.map (iterateFrobenius K 2 r))
        (Y.map (iterateFrobenius K 2 r)) (C.map (iterateFrobenius K 2 r)) := by
    rw [radGL_coe, radM, radM, mk9_map]
    simp only [Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_mul, Matrix.transpose_map]
    congr 1
    ext i j
    simp
  rw [twistHom_val, h, rad_mulVec]

/-! ## The polar identification of dual factors -/

section Polar

variable {N : ℕ}

/-- `g^{-t} = B g B⁻¹` on `O(Q)` for the (twisted) polar Gram matrix `B` (`tensor:omega-cubic-cohomology`: "Use the
polar form to identify dual occurrences"). -/
theorem dual_eq_conj (Q : QuadraticForm K (Fin N → K)) (r : ℕ) (g : GL (Fin N) K)
    (hg : g ∈ oG Q) (hB : IsUnit ((polarMat Q).map (iterateFrobenius K 2 r)).det) :
    ((twistDualHom 2 N r true g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) =
      (polarMat Q).map (iterateFrobenius K 2 r) *
        ((twistHom 2 N r g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *
          ((polarMat Q).map (iterateFrobenius K 2 r))⁻¹ := by
  set Bt := (polarMat Q).map (iterateFrobenius K 2 r) with hBt
  set G := ((twistHom 2 N r g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) with hG
  set Gi := (((twistHom 2 N r g)⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) with hGi
  have hiso : Gᵀ * Bt * G = Bt := by
    have := congrArg (fun M => M.map (iterateFrobenius K 2 r)) (polarMat_isometry Q g hg)
    simp only [Matrix.map_mul, Matrix.transpose_map] at this
    exact this
  have hGGi : G * Gi = 1 := by rw [hG, hGi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hBB : Bt * Bt⁻¹ = 1 := Matrix.mul_nonsing_inv Bt hB
  rw [twistDual_true]
  calc Giᵀ = Giᵀ * (Gᵀ * Bt * G) * Bt⁻¹ := by
        rw [hiso, Matrix.mul_assoc, hBB, Matrix.mul_one]
    _ = (G * Gi)ᵀ * Bt * G * Bt⁻¹ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Bt * G * Bt⁻¹ := by rw [hGGi, Matrix.transpose_one, Matrix.one_mul]

/-- Multiplication by an invertible matrix as a linear equivalence. -/
def mulEquiv' (M Mi : Matrix (Fin N) (Fin N) K) (h₁ : M * Mi = 1) (h₂ : Mi * M = 1) :
    (Fin N → K) ≃ₗ[K] (Fin N → K) where
  toFun v := M *ᵥ v
  invFun v := Mi *ᵥ v
  map_add' v w := Matrix.mulVec_add _ _ _
  map_smul' c v := Matrix.mulVec_smul _ _ _
  left_inv v := by simp only [Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec]
  right_inv v := by simp only [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec]

omit [CharP K 2] in
theorem mulEquiv'_apply (M Mi : Matrix (Fin N) (Fin N) K) (h₁ : M * Mi = 1) (h₂ : Mi * M = 1)
    (v : Fin N → K) : mulEquiv' M Mi h₁ h₂ v = M *ᵥ v := rfl

end Polar

/-! ## Block coordinates -/

/-- `K^n ≅ A × Z × A^*` (upper block `E`, middle block `Z`, lower block `F`). -/
def blocksZ : (Fin n → K) ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)) where
  toFun v := (vblk σ .E v, (vblk σ .Z v, vblk σ .F v))
  invFun x := mk3 σ x.1 x.2.2 x.2.1
  map_add' v w := by simp [vblk_add]
  map_smul' c v := by simp [vblk_smul]
  left_inv v := (eq_mk3 σ v).symm
  right_inv x := by simp

omit [CharP K 2] in
theorem blocksZ_apply (v : Fin n → K) :
    blocksZ σ v = (vblk σ .E v, (vblk σ .Z v, vblk σ .F v)) := rfl

omit [CharP K 2] in
theorem blocksZ_mk3 (x y : Fin m → K) (z : Fin 2 → K) :
    blocksZ σ (mk3 σ x y z) = (x, (z, y)) := by
  show (vblk σ .E (mk3 σ x y z), (vblk σ .Z (mk3 σ x y z), vblk σ .F (mk3 σ x y z))) = _
  simp

omit [CharP K 2] in
theorem isUnit_polar_map {N : ℕ} (Q : QuadraticForm K (Fin N → K))
    (hV : (ClForm.orthogonal Q).Valid) (r : ℕ) [CharP K 2] :
    IsUnit ((polarMat Q).map (iterateFrobenius K 2 r)).det := by
  have := RingHom.map_det (iterateFrobenius K 2 r) (polarMat Q)
  rw [RingHom.mapMatrix_apply] at this
  rw [← this]
  exact (isUnit_polarMat_det Q hV).map _

section Fac

variable [Fintype K] {N : ℕ} (Q : QuadraticForm K (Fin n → K)) (g₀ : GL (Fin n) K)

/-- The change of basis `v ↦ (g₀^{[r]})⁻¹ v`. -/
noncomputable def ecG (r : ℕ) : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  mulEquiv' ((((twistHom 2 n r g₀)⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)
    ((twistHom 2 n r g₀ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])

omit [Fintype K] in
theorem ecG_conj (r : ℕ) (h : GL (Fin n) K) (v : Fin n → K) :
    ecG g₀ r (((twistHom 2 n r (g₀ * h * g₀⁻¹) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) =
      ((twistHom 2 n r h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ ecG g₀ r v := by
  simp only [ecG, mulEquiv'_apply, map_mul, map_inv, Matrix.mulVec_mulVec, ← Units.val_mul]
  congr 2
  group

/-- The identification of a factor with `V^{[r]}`: the polar form for a dual factor. -/
noncomputable def preE (hV : (ClForm.orthogonal Q).Valid) (s : ℕ × Bool) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  if s.2 then
    mulEquiv' (((polarMat Q).map (iterateFrobenius K 2 s.1))⁻¹)
      ((polarMat Q).map (iterateFrobenius K 2 s.1))
      (Matrix.nonsing_inv_mul _ (isUnit_polar_map Q hV s.1))
      (Matrix.mul_nonsing_inv _ (isUnit_polar_map Q hV s.1))
  else LinearEquiv.refl K _

/-- The block coordinates of the factor `V^{[r]}` or `V^{[r]*}`. -/
noncomputable def facE (hV : (ClForm.orthogonal Q).Valid) (s : ℕ × Bool) :
    (Fin n → K) ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)) :=
  (preE Q hV s).trans ((ecG g₀ s.1).trans (blocksZ σ))

omit [Fintype K] in
theorem preE_conj (hV : (ClForm.orthogonal Q).Valid) (s : ℕ × Bool) (G : GL (Fin n) K)
    (hG : G ∈ oG Q) (v : Fin n → K) :
    preE Q hV s (((twistDualHom 2 n s.1 s.2 G : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) =
      ((twistHom 2 n s.1 G : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ preE Q hV s v := by
  obtain ⟨r, d⟩ := s
  cases d
  · rfl
  · have hB := isUnit_polar_map Q hV r
    simp only [preE, ite_true, mulEquiv'_apply]
    rw [dual_eq_conj Q r G hG hB, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]

omit [Fintype K] in
/-- The factor coordinates intertwine `g = g₀ h g₀⁻¹` on the factor with `h^{[r]}` (standard
coordinates). -/
theorem facE_conj (hV : (ClForm.orthogonal Q).Valid) (s : ℕ × Bool) (h : GL (Fin n) K)
    (hh : h ∈ oG (compGL Q g₀)) (v : Fin n → K) :
    facE σ Q g₀ hV s (((twistDualHom 2 n s.1 s.2 (g₀ * h * g₀⁻¹) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ v) =
      blocksZ σ (((twistHom 2 n s.1 h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        ecG g₀ s.1 (preE Q hV s v)) := by
  simp only [facE, LinearEquiv.trans_apply]
  rw [preE_conj Q hV s _ ((mem_oG_compGL_iff Q g₀ h).1 hh), ecG_conj]

end Fac

end GroupIso.W6CubH1
