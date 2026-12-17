import GroupIso.Classical.W6CubH1.SUOddCoords

/-!
# The parabolic of the odd-dimensional unitary group with its full Levi (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`: "Let
`L ≤ P` be the Levi subgroup isomorphic to `GL(m, K)`, embedded as `diag(g, χ(g), g^{-†})`. The
radical `U ⊴ P` is `u(X, Z)`, `Z + Z^† = X X^†`"), namespace `GroupIso.W6CubH1`. In the coordinates
`(E ⊕ E^{\bar *}) ⊕ K t` of `W4AdjR.suO` (Gram matrix `hypO`):

* `levF χ A = diag(A, A^{-†}, χ(A))` for a character `χ` with `χ(A) = σ(det A)/det A` (so
  `χ σ(χ) = 1`), a homomorphism `GL(m, K) → SU(σ, hypO)`;
* `levF_mul_uOG`: `levF A · u(X, Z) = u(χ(A)^{-1} A X, A Z A^†) · levF A`;
* `parO_decomp_full`: every element of the stabilizer `W4AdjR.parO` of `E` is `levF(A) u(X, Z)`.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical GroupIso.W4AdjR Matrix
open GroupIso.Classical.P6Unit (cT cT_apply cT_mul cT_add cT_neg cT_smul cT_cT cT_one cT_zero suI
  mem_suI detK0 det_cT)

variable {K : Type} [Field K] {m : ℕ}

/-- A `1 × 1` matrix. -/
abbrev sc (c : K) : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ => c

/-- The matrix `diag(A, A^{-†}, χ(A))`. -/
noncomputable def levFMat (σ : K ≃+* K) (χ : GL (Fin m) K →* Kˣ) (A : GL (Fin m) K) :
    Matrix (Io m) (Io m) K :=
  B3 (A : Matrix (Fin m) (Fin m) K) 0 0 (cT σ ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
    0 0 0 0 (sc ((χ A : Kˣ) : K))

theorem sc_mul (a b : K) : sc a * sc b = sc (a * b) := by
  ext i j
  simp [Matrix.mul_apply]

theorem levFMat_mul (σ : K ≃+* K) (χ : GL (Fin m) K →* Kˣ) (A B : GL (Fin m) K) :
    levFMat σ χ (A * B) = levFMat σ χ A * levFMat σ χ B := by
  rw [levFMat, levFMat, levFMat, B3_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, map_mul, Units.val_mul,
    sc_mul, _root_.mul_inv_rev, cT_mul]

theorem levFMat_one (σ : K ≃+* K) (χ : GL (Fin m) K →* Kˣ) : levFMat σ χ 1 = 1 := by
  rw [levFMat, B3_one]
  simp only [Units.val_one, inv_one, cT_one, map_one]
  congr 1
  ext i j
  fin_cases i; fin_cases j; rfl

theorem sc_one : sc (1 : K) = 1 := by
  ext i j
  fin_cases i; fin_cases j; rfl

theorem cT_sc (σ : K ≃+* K) (c : K) : cT σ (sc c) = sc (σ c) := by
  ext i j
  simp [cT_apply]

section Hyp

variable (σ : K ≃+* K) (χ : GL (Fin m) K →* Kˣ) (hσσ : ∀ x, σ (σ x) = x)
  (hχ1 : ∀ A, ((χ A : Kˣ) : K) * σ (χ A : K) = 1)
  (hχ2 : ∀ A : GL (Fin m) K, (A : Matrix (Fin m) (Fin m) K).det *
    (σ (A : Matrix (Fin m) (Fin m) K).det)⁻¹ * (χ A : K) = 1)
include hσσ hχ1 hχ2

theorem levFMat_mem (A : GL (Fin m) K) :
    cT σ (levFMat σ χ A) * hypO m * levFMat σ χ A = hypO m ∧ (levFMat σ χ A).det = 1 := by
  have e1 : cT σ (A : Matrix (Fin m) (Fin m) K) *
      cT σ (((A⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← cT_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, cT_one]
  refine ⟨?_, ?_⟩
  · rw [levFMat, hypO, cT_B3, B3_mul, B3_mul, cT_cT hσσ, cT_sc]
    simp only [cT_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, sc_mul, mul_comm, hχ1, sc_one, e1]
  · rw [levFMat, B3, fromRows_zero, fromCols_zero, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
      det_cT]
    have hdet : (((A⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K).det =
        ((A : Matrix (Fin m) (Fin m) K).det)⁻¹ := by
      rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv]
      rw [Ring.inverse_eq_inv']
    rw [hdet, map_inv₀, show (sc ((χ A : Kˣ) : K)).det = ((χ A : Kˣ) : K) by
      simp]
    exact hχ2 A

/-- **The Levi `A ↦ diag(A, A^{-†}, χ(A))`** (`tensor:su-cubic-cohomology`). -/
noncomputable def levF : GL (Fin m) K →* suO m σ where
  toFun A := ⟨⟨levFMat σ χ A, levFMat σ χ A⁻¹,
      by rw [← levFMat_mul, mul_inv_cancel, levFMat_one],
      by rw [← levFMat_mul, inv_mul_cancel, levFMat_one]⟩, levFMat_mem σ χ hσσ hχ1 hχ2 A⟩
  map_one' := Subtype.ext (Units.ext (levFMat_one σ χ))
  map_mul' A B := Subtype.ext (Units.ext (levFMat_mul σ χ A B))

theorem levF_coe (A : GL (Fin m) K) :
    (((levF σ χ hσσ hχ1 hχ2 A : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) =
      levFMat σ χ A := rfl

omit hχ1 hχ2 hσσ in
theorem radOK_smul {X : Matrix (Fin m) (Fin 1) K} {Z : Matrix (Fin m) (Fin m) K} (c : K)
    (hc : c * σ c = 1) (h : RadOK σ X Z) : RadOK σ (c • X) Z := by
  unfold RadOK at *
  rw [h, cT_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]

omit hχ2 hσσ in
theorem chi_inv_norm (A : GL (Fin m) K) :
    (((χ A)⁻¹ : Kˣ) : K) * σ (((χ A)⁻¹ : Kˣ) : K) = 1 := by
  have h1 := hχ1 A
  have hne : ((χ A : Kˣ) : K) ≠ 0 := Units.ne_zero _
  rw [Units.val_inv_eq_inv_val, map_inv₀, ← mul_inv, h1, inv_one]

/-- `levF A · u(X, Z) = u(χ(A)^{-1} A X, A Z A^†) · levF A` (`tensor:su-cubic-cohomology`). -/
theorem levF_mul_uOG [CharP K 2] (A : GL (Fin m) K) {X : Matrix (Fin m) (Fin 1) K}
    {Z : Matrix (Fin m) (Fin m) K} (h : RadOK σ X Z) :
    levF σ χ hσσ hχ1 hχ2 A * uOG hσσ X Z h =
      uOG hσσ ((((χ A)⁻¹ : Kˣ) : K) • ((A : Matrix (Fin m) (Fin m) K) * X))
        ((A : Matrix (Fin m) (Fin m) K) * Z * cT σ (A : Matrix (Fin m) (Fin m) K))
        (radOK_smul σ _ (chi_inv_norm σ χ hχ1 A) (radOK_levi hσσ _ h)) *
      levF σ χ hσσ hχ1 hχ2 A := by
  have e1 : cT σ (A : Matrix (Fin m) (Fin m) K) *
      cT σ (((A⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← cT_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, cT_one]
  have hk : σ ((χ A : Kˣ) : K) = (((χ A)⁻¹ : Kˣ) : K) := by
    have h1 := hχ1 A
    rw [Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_right h1
  apply Subtype.ext
  apply Units.ext
  change levFMat σ χ A * uOMat σ X Z = uOMat σ _ _ * levFMat σ χ A
  rw [levFMat, uOMat, uOMat, B3_mul, B3_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add]
  congr 1
  · rw [Matrix.mul_assoc _ (cT σ _), e1, Matrix.mul_one]
  · ext i j
    fin_cases j
    simp only [Matrix.mul_apply, sc, Matrix.smul_apply, Matrix.of_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hne : ((χ A : Kˣ) : K) ≠ 0 := Units.ne_zero _
    rw [Units.val_inv_eq_inv_val]
    field_simp
    rfl
  · have hk2 : σ ((((χ A)⁻¹ : Kˣ) : K)) = ((χ A : Kˣ) : K) := by
      rw [← hk, hσσ]
    rw [cT_smul, cT_mul, Matrix.smul_mul, Matrix.mul_assoc, e1, Matrix.mul_one, hk2]
    ext i j
    fin_cases i
    simp [Matrix.mul_apply, sc]

/-- **The decomposition of the parabolic** (`tensor:su-cubic-cohomology`): every element of
`W4AdjR.parO` is `levF(A) u(X, Z)`. With blocks `a, b, d, e, h, k` (the others vanish), unitarity
gives `a^† d = 1`, `k σ(k) = 1`, `h = k e^† d` and `b^† d + d^† b = h^† h`, and `det = 1` gives
`k = σ(det a)/det a = χ(a)`; then `A = a`, `X = d^† e`, `Z = d^† b`. -/
theorem parO_decomp_full [CharP K 2] {x : suO m σ} (hx : x ∈ parO m σ) :
    ∃ (A : GL (Fin m) K) (X : Matrix (Fin m) (Fin 1) K) (Z : Matrix (Fin m) (Fin m) K)
      (h : RadOK σ X Z), x = levF σ χ hσσ hχ1 hχ2 A * uOG hσσ X Z h := by
  have hu : cT σ ((x : GL (Io m) K) : Matrix (Io m) (Io m) K) * hypO m *
      ((x : GL (Io m) K) : Matrix (Io m) (Io m) K) = hypO m := x.2.1
  have hdet : ((x : GL (Io m) K) : Matrix (Io m) (Io m) K).det = 1 := x.2.2
  obtain ⟨hc, hf, hg⟩ := (mem_parO_iff x).1 hx
  obtain ⟨a, b, c, d, e, f, g, h, k, hX⟩ := exists_B3 ((x : GL (Io m) K) : Matrix (Io m) (Io m) K)
  rw [hX, blkC_B3] at hc
  rw [hX, blkF_B3] at hf
  rw [hX, blkG_B3] at hg
  subst hc hf hg
  rw [hX, hypO, cT_B3, B3_mul, B3_mul, B3_inj] at hu
  simp only [cT_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    add_zero, zero_add] at hu
  obtain ⟨-, h2, h3, h4, -, -, -, h8, h9⟩ := hu
  set κ := k 0 0 with hκ
  have hk : k = sc κ := by
    ext i j
    fin_cases i; fin_cases j; rfl
  have hκκ : σ κ * κ = 1 := by
    have := congrFun (congrFun h9 0) 0
    rw [hk, cT_sc, sc_mul] at this
    simpa using this
  have had' : a * cT σ d = 1 := mul_eq_one_comm.1 h3
  let A : GL (Fin m) K := ⟨a, cT σ d, had', h3⟩
  -- `k = χ(a)`
  have hdetx : a.det * d.det * κ = 1 := by
    have hdet' : (B3 a b 0 d e 0 0 h k : Matrix (Io m) (Io m) K).det = 1 := hX ▸ hdet
    have hκ0 : κ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hκκ
      exact zero_ne_one hκκ
    have : Invertible k := by
      rw [hk]
      exact ⟨sc κ⁻¹, by rw [sc_mul, inv_mul_cancel₀ hκ0, sc_one],
        by rw [sc_mul, mul_inv_cancel₀ hκ0, sc_one]⟩
    rw [B3, det_fromBlocks₂₂, Matrix.fromRows_mul, fromRows_mul_fromCols, fromBlocks_sub'] at hdet'
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hdet'
    rw [det_fromBlocks_zero₂₁, hk] at hdet'
    have hdk : (sc κ).det = κ := by simp
    rw [hdk] at hdet'
    rw [← hdet']
    ring
  have hσd : σ a.det * d.det = 1 := by rw [← det_cT, ← det_mul, h2, det_one]
  have hχA : ((χ A : Kˣ) : K) = κ := by
    have h1 := hχ2 A
    change a.det * (σ a.det)⁻¹ * (χ A : K) = 1 at h1
    have hd : d.det = (σ a.det)⁻¹ := eq_inv_of_mul_eq_one_right hσd
    rw [hd] at hdetx
    have ha0 : a.det * (σ a.det)⁻¹ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    exact mul_left_cancel₀ ha0 (h1.trans hdetx.symm)
  -- `h = k e^† d`
  have hh : h = k * (cT σ e * d) := by
    have e8 : cT σ k * h = cT σ e * d := by
      rw [← sub_eq_zero, sub_eq_add₂ (K := K), add_comm]
      exact h8
    calc h = (k * cT σ k) * h := by
          rw [hk, cT_sc, sc_mul, mul_comm, hκκ, sc_one, Matrix.one_mul]
      _ = k * (cT σ e * d) := by rw [Matrix.mul_assoc, e8]
  have hrad : RadOK σ (cT σ d * e) (cT σ d * b) := by
    unfold RadOK
    simp only [cT_mul, cT_cT hσσ]
    have e1 : cT σ d * b + cT σ b * d = cT σ h * h := by
      rw [← sub_eq_zero, sub_eq_add₂ (K := K)]
      exact h4
    rw [e1, hh, cT_mul, cT_mul, cT_cT hσσ]
    have hkk : cT σ k * k = 1 := by
      rw [hk, cT_sc, sc_mul, hκκ, sc_one]
    calc cT σ d * e * cT σ k * (k * (cT σ e * d)) =
        cT σ d * e * (cT σ k * k) * (cT σ e * d) := by simp only [Matrix.mul_assoc]
      _ = cT σ d * e * (cT σ e * d) := by rw [hkk, Matrix.mul_one]
  refine ⟨A, _, _, hrad, ?_⟩
  apply Subtype.ext
  apply Units.ext
  change ((x : GL (Io m) K) : Matrix (Io m) (Io m) K) = levFMat σ χ A * uOMat σ (cT σ d * e)
    (cT σ d * b)
  have hAinv : ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = cT σ d := rfl
  rw [hX, levFMat, uOMat, B3_mul, hAinv, cT_cT hσσ, hχA, ← hk]
  change B3 a b 0 d e 0 0 h k = B3 _ _ _ _ _ _ _ _ _
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← Matrix.mul_assoc, had', Matrix.one_mul, ← Matrix.mul_assoc, had', Matrix.one_mul, hh,
    cT_mul, cT_cT hσσ]

end Hyp

end GroupIso.W6CubH1
