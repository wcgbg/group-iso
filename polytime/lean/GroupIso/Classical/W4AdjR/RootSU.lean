import GroupIso.Classical.W4AdjR.Root
import GroupIso.Classical.P6bC2Adj.Factor

/-!
# Root data of special unitary groups in characteristic two (helper for `family:binary-adjoint`)

`family:binary-adjoint`. In a basis `P` with `P^† H P = G = E₀₁ + E₁₀ + Σ_{i ≥ 2} E_{ii}` (a hyperbolic
pair followed by an orthonormal basis; `hyp_frame`, from `unitary_frame` applied to `H` and to
`G`): the unitary transvections `1 + s N`, `N = P E₀₁ P⁻¹`, `σ(s) = s`; the Hermitian
`v = P E₁₀ P⁻¹` with `tr(v N v N) = 1`; and, when `|K₀| > 2`, the torus
`P diag(α, α⁻¹, μ_2, …) P⁻¹` (`α ∈ K₀ \ {0, 1}`, `μ_i` of norm one, `μ_i ≠ 1`, `∏ μ_i = 1`),
which puts every `K₀`-multiple of `X ↦ N X N` into the augmentation ideal (`su_rootData2`).
The paper uses `diag(t, t⁻¹, 1, …)` in an orthonormal basis for a trace computation instead.

All proved.
-/

namespace GroupIso.W4AdjR

open Matrix GroupIso.Classical GroupIso.Classical.P6bOddImg

variable {K : Type} [Field K] {n : ℕ}

theorem diagonal_mul_single' (a : Fin n → K) (i j : Fin n) (c : K) :
    diagonal a * single i j c = single i j (a i * c) := by
  ext k l
  simp only [diagonal_mul, single_apply]
  split_ifs with h
  · rw [h.1]
  · simp

theorem single_mul_diagonal' (b : Fin n → K) (i j : Fin n) (c : K) :
    single i j c * diagonal b = single i j (c * b j) := by
  ext k l
  simp only [mul_diagonal, single_apply]
  split_ifs with h
  · rw [h.2]
  · simp

theorem single_map' (σ : K ≃+* K) (i j : Fin n) (c : K) :
    (single i j c).map σ = single i j (σ c) := by
  ext k l
  simp only [map_apply, single_apply]
  split_ifs <;> simp

/-- The selector `Δ` of the coordinates `i ≥ 2`. -/
def tailSel (n : ℕ) : Fin (n + 2) → K := fun i => if (i : ℕ) < 2 then 0 else 1

@[simp] theorem tailSel_zero : tailSel (K := K) n 0 = 0 := by simp [tailSel]
@[simp] theorem tailSel_one : tailSel (K := K) n 1 = 0 := by simp [tailSel]

/-- The Gram matrix `E₀₁ + E₁₀ + Σ_{i ≥ 2} E_{ii}` of a hyperbolic pair followed by an
orthonormal basis. -/
def hypG (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) K :=
  single 0 1 1 + single 1 0 1 + diagonal (tailSel n)

theorem h01 : (0 : Fin (n + 2)) ≠ 1 := by simp

theorem zero_ne_ss (j : Fin n) : (0 : Fin (n + 2)) ≠ j.succ.succ := (Fin.succ_ne_zero _).symm
theorem one_ne_ss (j : Fin n) : (1 : Fin (n + 2)) ≠ j.succ.succ := (Fin.succ_succ_ne_one j).symm
theorem ss_ne_zero (j : Fin n) : j.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
theorem ss_ne_one (j : Fin n) : j.succ.succ ≠ (1 : Fin (n + 2)) := Fin.succ_succ_ne_one j

theorem hypG_mul_self : hypG (K := K) n * hypG n = 1 := by
  simp only [hypG, add_mul, mul_add, single_mul_single_same, single_mul_single_of_ne _ _ _ _ h01,
    single_mul_single_of_ne _ _ _ _ h01.symm, diagonal_mul_single', single_mul_diagonal',
    diagonal_mul_diagonal, tailSel_zero, tailSel_one, mul_zero, single_zero, add_zero,
    zero_add, mul_one]
  ext i j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
  simp [diagonal_apply, Matrix.one_apply, tailSel, Fin.succ_zero_eq_one, zero_ne_ss, one_ne_ss,
    ss_ne_one]

theorem hypG_herm (σ : K ≃+* K) : ((hypG (K := K) n).map σ)ᵀ = hypG n := by
  ext i j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
  simp [hypG, diagonal_apply, tailSel, Fin.succ_zero_eq_one, ss_ne_one, eq_comm]

theorem isUnit_hypG_det : IsUnit (hypG (K := K) n).det :=
  IsUnit.of_mul_eq_one _ (by rw [← det_mul, hypG_mul_self, det_one])

/-! ## Transport along a change of basis -/

section Transport

variable (σ : K ≃+* K) {H G Pm Pinv : Matrix (Fin n) (Fin n) K}

theorem map_mul_σ (X Y : Matrix (Fin n) (Fin n) K) : (X * Y).map σ = X.map σ * Y.map σ :=
  Matrix.map_mul (f := (σ : K →+* K))

theorem conj_herm_conj (hG : (Pm.map σ)ᵀ * H * Pm = G) (A B : Matrix (Fin n) (Fin n) K) :
    ((Pm * A * Pinv).map σ)ᵀ * H * (Pm * B * Pinv) =
      (Pinv.map σ)ᵀ * ((A.map σ)ᵀ * G * B) * Pinv := by
  rw [map_mul_σ, map_mul_σ, transpose_mul, transpose_mul, ← hG]
  simp only [Matrix.mul_assoc]

theorem H_eq (hPP : Pm * Pinv = 1) (hG : (Pm.map σ)ᵀ * H * Pm = G) :
    H = (Pinv.map σ)ᵀ * G * Pinv := by
  have h := conj_herm_conj σ (Pinv := Pinv) hG 1 1
  rw [Matrix.mul_one, hPP, Matrix.map_one _ (map_zero σ) (map_one σ), transpose_one] at h
  simpa using h

theorem unitary_transport (hPP : Pm * Pinv = 1) (hG : (Pm.map σ)ᵀ * H * Pm = G)
    {A : Matrix (Fin n) (Fin n) K} (hA : (A.map σ)ᵀ * G * A = G) :
    ((Pm * A * Pinv).map σ)ᵀ * H * (Pm * A * Pinv) = H := by
  rw [conj_herm_conj σ hG, hA, ← H_eq σ hPP hG]

theorem herm_transport (hPP : Pm * Pinv = 1) (hG : (Pm.map σ)ᵀ * H * Pm = G)
    {A : Matrix (Fin n) (Fin n) K} (hA : (A.map σ)ᵀ * G = G * A) :
    ((Pm * A * Pinv).map σ)ᵀ * H = H * (Pm * A * Pinv) := by
  have e1 := conj_herm_conj σ (Pinv := Pinv) hG A 1
  have e2 := conj_herm_conj σ (Pinv := Pinv) hG 1 A
  rw [Matrix.mul_one, hPP, Matrix.mul_one, Matrix.mul_one] at e1
  rw [Matrix.mul_one, hPP, Matrix.map_one _ (map_zero σ) (map_one σ), transpose_one,
    Matrix.one_mul, Matrix.one_mul] at e2
  rw [e1, e2, hA]

theorem trace_conj (hPP' : Pinv * Pm = 1) (A : Matrix (Fin n) (Fin n) K) :
    trace (Pm * A * Pinv) = trace A := by
  rw [trace_mul_cycle, hPP', Matrix.one_mul]

end Transport

/-- **A hyperbolic frame**: a basis `P` with `P^† H P = G` (`hypG`). From two orthonormal frames
(`unitary_frame`), of `H` and of `G`. -/
theorem hyp_frame [Fintype K] (σ : K ≃+* K) (H : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    (hV : (ClForm.unitary σ H).Valid) :
    ∃ Pm Pinv : Matrix (Fin (n + 2)) (Fin (n + 2)) K, Pm * Pinv = 1 ∧ Pinv * Pm = 1 ∧
      (Pm.map σ)ᵀ * H * Pm = hypG n := by
  obtain ⟨P0, hP0⟩ := unitary_frame σ H hV
  obtain ⟨P1, hP1⟩ := unitary_frame σ (hypG (K := K) n)
    ⟨hV.1, hV.2.1, hypG_herm σ, isUnit_hypG_det⟩
  set A0 : Matrix (Fin (n + 2)) (Fin (n + 2)) K := (↑P0 : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
  set B0 : Matrix (Fin (n + 2)) (Fin (n + 2)) K := (↑(P0⁻¹ : GL (Fin (n + 2)) K) : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
  set A1 : Matrix (Fin (n + 2)) (Fin (n + 2)) K := (↑P1 : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
  set B1 : Matrix (Fin (n + 2)) (Fin (n + 2)) K := (↑(P1⁻¹ : GL (Fin (n + 2)) K) : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
  have hAB0 : A0 * B0 = 1 := by simp [A0, B0]
  have hBA0 : B0 * A0 = 1 := by simp [A0, B0]
  have hAB1 : A1 * B1 = 1 := by simp [A1, B1]
  have hBA1 : B1 * A1 = 1 := by simp [A1, B1]
  refine ⟨A0 * B1, A1 * B0, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B1, hBA1, Matrix.one_mul, hAB0]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B0, hBA0, Matrix.one_mul, hAB1]
  · -- `G = (B1^σ)ᵀ B1`
    have hG := H_eq σ (Pm := A1) (Pinv := B1) hAB1 hP1
    rw [map_mul_σ, transpose_mul]
    calc (B1.map σ)ᵀ * (A0.map σ)ᵀ * H * (A0 * B1)
        = (B1.map σ)ᵀ * ((A0.map σ)ᵀ * H * A0) * B1 := by simp only [Matrix.mul_assoc]
      _ = hypG n := by rw [hP0, Matrix.mul_one, hG, Matrix.mul_one]

/-! ## Computations in the hyperbolic frame (characteristic two) -/

section Hyp

variable [CharP K 2] (σ : K ≃+* K)

theorem hyp_root {s : K} (hs : σ s = s) :
    ((1 + single (0 : Fin (n + 2)) 1 s).map σ)ᵀ * hypG n * (1 + single 0 1 s) = hypG n := by
  rw [Matrix.map_add _ (map_add σ), Matrix.map_one _ (map_zero σ) (map_one σ), single_map', hs,
    transpose_add,
    transpose_one, transpose_single]
  simp only [hypG, add_mul, mul_add, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ h01, single_mul_single_of_ne _ _ _ _ h01.symm,
    diagonal_mul_single', single_mul_diagonal', tailSel_zero, mul_zero, zero_mul,
    single_zero, add_zero, zero_add, mul_one, one_mul]
  calc _ = single 0 1 1 + single 1 0 1 + diagonal (tailSel n) + (single 1 1 s + single 1 1 s) := by
        abel
    _ = _ := by rw [← single_add, CharTwo.add_self_eq_zero, single_zero, add_zero]

omit [CharP K 2] in
theorem hyp_diag (d : Fin (n + 2) → K) (h0 : σ (d 0) * d 1 = 1) (h1 : σ (d 1) * d 0 = 1)
    (hi : ∀ j : Fin n, σ (d j.succ.succ) * d j.succ.succ = 1) :
    ((diagonal d).map σ)ᵀ * hypG n * diagonal d = hypG n := by
  rw [diagonal_map (map_zero σ), diagonal_transpose]
  simp only [hypG, add_mul, mul_add, diagonal_mul_single', single_mul_diagonal',
    diagonal_mul_diagonal, mul_one, h0, h1]
  congr 1
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simp
  · simp [Fin.succ_zero_eq_one]
  · have h2 : ¬((i : ℕ) + 1 + 1 < 2) := by omega
    simp only [tailSel, Fin.val_succ, h2, ite_false]
    rw [mul_one, hi i]

omit [CharP K 2] in
theorem hyp_v : ((single (1 : Fin (n + 2)) 0 (1 : K)).map σ)ᵀ * hypG n =
    hypG n * single 1 0 1 := by
  rw [single_map', map_one, transpose_single]
  simp only [hypG, add_mul, mul_add, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ h01, single_mul_single_of_ne _ _ _ _ h01.symm,
    diagonal_mul_single', single_mul_diagonal', tailSel_one, mul_zero,
    single_zero, add_zero, zero_add, mul_one]

end Hyp

/-- **Root data of `SU`** in characteristic `2`, `n ≥ 4`: in a hyperbolic frame `P`
(`hyp_frame`), the unitary transvections `1 + s P E₀₁ P⁻¹` (`σ(s) = s`), the Hermitian
`v = P E₁₀ P⁻¹ ∈ M₀` with `tr(v N v N) = 1`, and, when `|K₀| > 2`, every `K₀`-multiple of
`X ↦ N X N` in the augmentation ideal (`sandwich_mem_aug` with the torus
`P diag(α, α⁻¹, μ_2, …) P⁻¹`). -/
theorem su_rootData2 [Fintype K] [CharP K 2] (m : ℕ) (σ : K ≃+* K)
    (H : Matrix (Fin (m + 2 + 2)) (Fin (m + 2 + 2)) K) (hV : (ClForm.unitary σ H).Valid) :
    ∃ Nm : Matrix (Fin (m + 2 + 2)) (Fin (m + 2 + 2)) K, ∃ hN : Nm * Nm = 0,
      (∀ s ∈ defField (.unitary σ H), rootUnit Nm hN s ∈ (ClForm.unitary σ H).derived) ∧
      (∃ v ∈ adjM0 (.unitary σ H), trace (v * (Nm * v * Nm)) ≠ 0) ∧
      ((∃ α ∈ defField (.unitary σ H), α ≠ 0 ∧ α ≠ 1) → ∀ c ∈ defField (.unitary σ H),
        ∃ A ∈ conjAugIdeal (.unitary σ H), ∀ X, A X = c • (Nm * X * Nm)) := by
  obtain ⟨hσ, hσσ, hH, hdet⟩ := id hV
  obtain ⟨Pm, Pinv, hPP, hPP', hG⟩ := hyp_frame σ H hV
  set Nm := Pm * single (0 : Fin (m + 2 + 2)) 1 (1 : K) * Pinv with hNm
  have hN : Nm * Nm = 0 := by
    rw [hNm, conj_mul_conj hPP', single_mul_single_of_ne _ _ _ _ h01.symm, Matrix.mul_zero,
      Matrix.zero_mul]
  have hconj1 : ∀ A : Matrix (Fin (m + 2 + 2)) (Fin (m + 2 + 2)) K,
      1 + Pm * A * Pinv = Pm * (1 + A) * Pinv := fun A => by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hPP]
  have hdetc : ∀ A : Matrix (Fin (m + 2 + 2)) (Fin (m + 2 + 2)) K,
      (Pm * A * Pinv).det = A.det := fun A => by
    rw [det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, hPP', det_one, one_mul]
  have hroot : ∀ s ∈ defField (.unitary σ H), rootUnit Nm hN s ∈ (ClForm.unitary σ H).derived := by
    intro s hs
    have hs' : σ s = s := hs
    have hval : ((rootUnit Nm hN s : GL _ K) : Matrix (Fin (m + 2 + 2)) (Fin (m + 2 + 2)) K) =
        Pm * (1 + single 0 1 s) * Pinv := by
      rw [rootUnit_val, hNm, ← hconj1, ← Matrix.smul_mul, ← Matrix.mul_smul, smul_single,
        smul_eq_mul, mul_one]
    refine ⟨?_, MonoidHom.mem_ker.2 (Units.ext ?_)⟩
    · show ((((rootUnit Nm hN s : GL _ K) : Matrix _ _ K)).map σ)ᵀ * H *
        ((rootUnit Nm hN s : GL _ K) : Matrix _ _ K) = H
      rw [hval]
      exact unitary_transport σ hPP hG (hyp_root σ hs')
    · rw [Matrix.GeneralLinearGroup.val_det_apply, hval, hdetc, Units.val_one, ← transvection,
        det_transvection_of_ne _ _ h01]
  refine ⟨Nm, hN, hroot, ⟨Pm * single 1 0 1 * Pinv, (mem_adjM0 _).2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [adjM, mem_fixedOf]
    change H⁻¹ * ((Pm * single 1 0 1 * Pinv).map σ)ᵀ * H = _
    rw [Matrix.mul_assoc, herm_transport σ hPP hG (hyp_v σ), ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  · rw [trace_conj hPP', trace_single_eq_of_ne _ _ _ h01.symm]
  · rw [hNm, conj_mul_conj hPP', conj_mul_conj hPP', conj_mul_conj hPP', trace_conj hPP',
      single_mul_single_same, single_mul_single_same, single_mul_single_same,
      trace_single_eq_same]
    simp
  · rintro ⟨α, hαK, hα0, hα1⟩ c hc
    have hα : σ α = α := hαK
    set a : Kˣ := Units.mk0 α hα0
    have ha1 : a ≠ 1 := fun h => hα1 (by simpa [a] using congrArg Units.val h)
    -- a norm-one `μ ≠ 1`
    obtain ⟨y, hy⟩ : ∃ y, σ y ≠ y := by
      by_contra h
      push Not at h
      exact hσ (RingEquiv.ext h)
    have hy0 : y ≠ 0 := fun h => hy (by rw [h, map_zero])
    have hσy0 : σ y ≠ 0 := fun h => hy0 (by rw [← hσσ y, h, map_zero])
    set μ : Kˣ := Units.mk0 y hy0 * (Units.mk0 (σ y) hσy0)⁻¹
    have hμ1 : μ ≠ 1 := fun h => hy (by
      have := congrArg Units.val h
      simp only [μ, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_one] at this
      field_simp at this
      exact this.symm)
    have hμ2 : μ * μ ≠ 1 := fun h => hμ1 (units_eq_one_of_sq h)
    have hμn : σ (μ : K) * μ = 1 := by
      simp only [μ, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hσσ]
      field_simp
    have hzn : ∀ x ∈ Subgroup.zpowers μ, σ (x : K) * x = 1 := by
      rintro x ⟨k, rfl⟩
      simp only [Units.val_zpow_eq_zpow_val, map_zpow₀]
      rw [← mul_zpow, hμn, _root_.one_zpow]
    obtain ⟨f, hfz, hf1, hfp⟩ := prodOne_tuple hμ1 hμ2 m
    obtain ⟨hdet', hsq⟩ := torus_tuple ha1 f hf1 hfp
    set d : Fin (m + 2 + 2) → Kˣ := Fin.cons a (Fin.cons a⁻¹ f)
    have htor : conjDiagHom Pm Pinv hPP hPP' d ∈ (ClForm.unitary σ H).derived := by
      refine ⟨?_, MonoidHom.mem_ker.2 (by rw [det_conjDiagHom, hdet'])⟩
      show ((((conjDiagHom Pm Pinv hPP hPP' d : GL _ K) : Matrix _ _ K)).map σ)ᵀ * H *
        ((conjDiagHom Pm Pinv hPP hPP' d : GL _ K) : Matrix _ _ K) = H
      rw [conjDiagHom_val]
      refine unitary_transport σ hPP hG (hyp_diag σ _ ?_ ?_ fun j => ?_)
      · simp [d, a, hα, hα0]
      · simp [d, a, hα, hα0]
      · simpa [d] using hzn _ (hfz j)
    exact sandwich_mem_aug (.unitary σ H) Pm Pinv hPP hPP' d h01 hsq htor Nm hNm hN hroot hc

end GroupIso.W4AdjR
