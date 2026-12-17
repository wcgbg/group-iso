import GroupIso.Classical.P6bC2Sq.InjSpA
import GroupIso.Classical.Alg.Cogen.W15.SqDual

/-!
# The dual of the augmentation part of `End_C(T)` embeds in copies of `T/Kω` and `T/A`

A helper for `W19CogenTy.envCover0_symplectic` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:binary-images`, `family:representation-reduction`),
namespace `GroupIso.W21CogenSp`. Let `T = Mat(2m, K)`, `K` of characteristic two, with a
nondegenerate alternating Gram matrix `J`, `ω = J⁻¹`, `x = 1 + τ`, `y(t) = ℓ(x t) ω`, and
`𝒜 = End_C(T)` the commutant of `x` and `y` (`family:sp-square`). Its prime-field enveloping
algebra is `F_2 I + 𝒜₀` with `𝒜₀ = {b ∈ 𝒜 : b ω = 0}` (`spB0`, the kernel of the scalar
character, `family:sp-square`). This file shows that the `K`-dual of `𝒜₀` (with `(a f)(b) = f(b a)`)
embeds `𝒜`-linearly in copies of `I_H = T/Kω` and `I_W = T/A` (the injective models of
`family:sp-injectives`; the third model `I_0` only contributes through `𝒜₀`,
whose dual is `D(𝒜)` modulo the scalar socle of `I_0`, `family:representation-reduction`):

* `b0_decomp`: every `b ∈ 𝒜₀` is
  `Σ_{i<j} aOp φ_{ij} b(E_{ij}) + Σ_i sOp X_{ii} b(E_{ii}) + sOp (λ ∘ x) b(uᵀ)`, with
  `φ_{ij}(X) = X_{ij} + λ(X) ω_{ij}` (`λ(ω) = 1`), `u` the strictly upper part of `ω`;
  each term factors through a summand `C/(y)` (`aOp φ M` with `φ(ω) = 0`, `ℓ(x M) = 0`) or a trivial
  summand (`sOp ψ S` with `ψ(A) = 0`, `S` symmetric) of `T`;
* `piH M f ∈ T` (a representative of a class of `T/Kω`) with `ψ(piH M f) = f(aOp ψ M)` for every `ψ`
  vanishing on `ω` (`piH_apply_functional`), `𝒜`-linear modulo `Kω` (`piH_equivariant`);
* `piW S f ∈ T` (a representative of a class of `T/A`), `𝒜`-linear modulo `A` (`piW_equivariant`);
* `b0Dual_jointKer`: a functional killed by all `piH` (modulo `Kω`) and all `piW` (modulo `A`) is
  zero.

All proved; no citation.
-/

namespace GroupIso.W21CogenSp

open GroupIso.Classical GroupIso.Classical.P6bC2Sq GroupIso.W15Cogen Matrix

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

local notation "Tm" => Matrix (Fin (2 * m)) (Fin (2 * m)) K

/-- `𝒜₀ = {b ∈ End_C(T) : b ω = 0}`, the kernel of the scalar character of `End_C(T)`
(`family:sp-square`). -/
noncomputable abbrev spB0 (J : Tm) : Submodule K (Module.End K Tm) :=
  spComm J ⊓ LinearMap.ker (LinearMap.applyₗ (R := K) (omegaMat J))

omit [CharP K 2] in
theorem mem_spB0 {J : Tm} {b : Module.End K Tm} :
    b ∈ spB0 J ↔ b ∈ spComm J ∧ b (omegaMat J) = 0 := by
  simp [spB0]

/-! ### Elements of `𝒜₀` -/

omit [CharP K 2] in
theorem omega_ne_zero {J : Tm} (hJ : (ClForm.symplectic J).Valid) (hm : 1 ≤ m) :
    omegaMat J ≠ 0 := by
  intro h0
  have h1 : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ.2.2
  rw [show J⁻¹ = omegaMat J from rfl, h0, Matrix.zero_mul] at h1
  have h2 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨0, by omega⟩
  simp at h2

omit [CharP K 2] in
/-- A functional `λ` with `λ(ω) = 1`. -/
theorem exists_lam {J : Tm} (hJ : (ClForm.symplectic J).Valid) (hm : 1 ≤ m) :
    ∃ lam : Module.Dual K Tm, lam (omegaMat J) = 1 := by
  obtain ⟨f, hf, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule K Tm))
    (v := omegaMat J) (by simpa using omega_ne_zero hJ hm)
  exact ⟨(f (omegaMat J))⁻¹ • f, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf]⟩

/-- `aOp φ M ∈ 𝒜₀` for `φ(ω) = 0` and `ℓ(x M) = 0`. -/
theorem aOp_mem_b0 {J : Tm} (hJ : (ClForm.symplectic J).Valid) {φ : Module.Dual K Tm}
    (hφ : φ (omegaMat J) = 0) {M : Tm} (hM : ellMat J (sqX M) = 0) : aOp φ M ∈ spB0 J := by
  refine mem_spB0.2 ⟨aOp_mem_sp hJ hφ hM, ?_⟩
  rw [aOp_apply, omega_symm hJ, hφ, zero_smul, zero_smul, add_zero]

/-- `sOp ψ S ∈ 𝒜₀` for `ψ(A) = 0` and `S` symmetric. -/
theorem sOp_mem_b0 {J : Tm} (hJ : (ClForm.symplectic J).Valid) {ψ : Module.Dual K Tm}
    (hψ : ∀ X ∈ (altSub : Submodule K Tm), ψ X = 0) {S : Tm} (hS : Sᵀ = S) : sOp ψ S ∈ spB0 J := by
  refine mem_spB0.2 ⟨sOp_mem_sp hJ hψ hS, ?_⟩
  rw [sOp_apply, hψ _ (omega_mem_alt hJ), zero_smul]

omit [CharP K 2] in
/-- `ℓ(x (b Z)) = 0` for `b ∈ 𝒜₀`. -/
theorem ell_b0 {J : Tm} (hJ : (ClForm.symplectic J).Valid) (hm : 1 ≤ m) {b : Module.End K Tm}
    (hb : b ∈ spB0 J) (Z : Tm) : ellMat J (sqX (b Z)) = 0 := by
  obtain ⟨hb1, hb2⟩ := mem_spB0.1 hb
  have hy := ((mem_spComm_iff J b).1 hb1).2 Z
  rw [yOp_apply, yOp_apply, map_smul, hb2, smul_zero] at hy
  by_contra h
  exact omega_ne_zero hJ hm (by
    have := congrArg (fun Y => (ellMat J (sqX (b Z)))⁻¹ • Y) hy
    simpa [smul_smul, inv_mul_cancel₀ h] using this.symm)

omit [CharP K 2] in
/-- `b X` is symmetric when `x X = 0`, for `b ∈ 𝒜`. -/
theorem b_symm {J : Tm} {b : Module.End K Tm} (hb : b ∈ spComm J) {X : Tm} (hX : Xᵀ = X) :
    (b X)ᵀ = b X := by
  rw [← ((mem_spComm_iff J b).1 hb).1 X, hX]

/-! ### The decomposition of `𝒜₀` -/

/-- The functional `φ_{ij}(X) = X_{ij} + λ(X) ω_{ij}` (`φ_{ij}(ω) = 0` when `λ(ω) = 1`). -/
noncomputable def phiE (J : Tm) (lam : Module.Dual K Tm) (i j : Fin (2 * m)) : Module.Dual K Tm :=
  entryF i j + omegaMat J i j • lam

omit [CharP K 2] in
theorem phiE_apply (J : Tm) (lam : Module.Dual K Tm) (i j : Fin (2 * m)) (X : Tm) :
    phiE J lam i j X = X i j + omegaMat J i j * lam X := rfl

theorem phiE_omega (J : Tm) {lam : Module.Dual K Tm} (hlam : lam (omegaMat J) = 1)
    (i j : Fin (2 * m)) : phiE J lam i j (omegaMat J) = 0 := by
  rw [phiE_apply, hlam, mul_one, CharTwo.add_self_eq_zero]

/-- `λ ∘ x` vanishes on `A`. -/
theorem lamX_alt (lam : Module.Dual K Tm) : ∀ X ∈ (altSub : Submodule K Tm), (lam ∘ₗ sqX) X = 0 := by
  rintro X ⟨Y, rfl⟩
  rw [LinearMap.comp_apply, sqX_sqX, map_zero]

/-- `X_{ii}` vanishes on `A`. -/
theorem entry_alt (i : Fin (2 * m)) : ∀ X ∈ (altSub : Submodule K Tm), entryF i i X = 0 := by
  rintro X ⟨Y, rfl⟩
  change Y i i + Yᵀ i i = 0
  rw [transpose_apply, CharTwo.add_self_eq_zero]

theorem uOm_transpose_symm_x {J : Tm} (hJ : (ClForm.symplectic J).Valid) :
    sqX (uOm J)ᵀ = omegaMat J := by
  rw [sqX_transpose, sqX_uOm hJ]

omit [CharP K 2] in
/-- `uᵀ = Σ_{i<j} ω_{ij} E_{ji}`. -/
theorem uOm_transpose_eq (J : Tm) :
    (uOm J)ᵀ = ∑ p ∈ Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) => p.1 < p.2),
      omegaMat J p.1 p.2 • Matrix.single p.2 p.1 (1 : K) := by
  ext a b
  simp only [transpose_apply, uOm, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : b < a
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single (b, a)]
    · simp
    · rintro ⟨i, j⟩ _ hne
      simp only
      split_ifs with h'
      · exact absurd (by rw [h'.1, h'.2]) hne
      · rfl
    · intro h'
      simp [h] at h'
  · simp only [h, ↓reduceIte]
    refine (Finset.sum_eq_zero fun p hp => ?_).symm
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    split_ifs with h'
    · exact absurd (h'.2 ▸ h'.1 ▸ hlt) h
    · rfl

/-- **The decomposition of `𝒜₀`** (`family:general-linear-symplectic-unitary-tensor-squares`, dual form): every `b` commuting with the
transpose with `b ω = 0` is
`Σ_{i<j} aOp φ_{ij} b(E_{ij}) + Σ_i sOp X_{ii} b(E_{ii}) + sOp (λ ∘ x) b(uᵀ)`. -/
theorem b0_decomp {J : Tm} (hJ : (ClForm.symplectic J).Valid) {lam : Module.Dual K Tm}
    (b : Module.End K Tm) (hb : ∀ X, b Xᵀ = (b X)ᵀ) (hbω : b (omegaMat J) = 0) :
    b = ∑ p ∈ Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) => p.1 < p.2),
          aOp (phiE J lam p.1 p.2) (b (Matrix.single p.1 p.2 1)) +
        ∑ i : Fin (2 * m), sOp (entryF i i) (b (Matrix.single i i 1)) +
        sOp (lam ∘ₗ sqX) (b (uOm J)ᵀ) := by
  set B : Fin (2 * m) → Fin (2 * m) → Tm := fun i j => b (Matrix.single i j 1) with hB
  have hBt : ∀ i j, (B i j)ᵀ = B j i := by
    intro i j
    simp only [hB, ← hb, Matrix.transpose_single]
  have hωs : ∀ i j, omegaMat J j i = omegaMat J i j := fun i j => by
    have := congrFun (congrFun (omega_symm hJ) i) j
    simpa [Matrix.transpose_apply] using this
  ext1 X
  set Y : Tm := X + lam X • omegaMat J with hY
  have hbY : b X = b Y := by
    rw [hY, map_add, map_smul, hbω, smul_zero, add_zero]
  have hbX : b Y = ∑ p : Fin (2 * m) × Fin (2 * m), Y p.1 p.2 • B p.1 p.2 := by
    conv_lhs => rw [eq_sum_single Y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul]
  have hsplit := sum_pairs (n := 2 * m) (M := Tm)
  rw [hbY, hbX, hsplit]
  -- the pair terms
  have hoff : ∀ p : Fin (2 * m) × Fin (2 * m),
      Y p.1 p.2 • B p.1 p.2 + Y p.swap.1 p.swap.2 • B p.swap.1 p.swap.2 =
        (phiE J lam p.1 p.2 X • B p.1 p.2 + phiE J lam p.1 p.2 Xᵀ • (B p.1 p.2)ᵀ) +
          (lam (sqX X) * omegaMat J p.1 p.2) • (B p.2 p.1) := by
    intro p
    rw [hBt]
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    have e1 : Y p.1 p.2 = phiE J lam p.1 p.2 X := by
      simp only [hY, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, phiE_apply]
      ring
    have e2 : Y p.2 p.1 = phiE J lam p.1 p.2 Xᵀ + lam (sqX X) * omegaMat J p.1 p.2 := by
      simp only [hY, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, phiE_apply,
        transpose_apply, hωs p.2 p.1]
      change _ = _ + lam (X + Xᵀ) * _
      rw [map_add]
      linear_combination (-(lam Xᵀ * omegaMat J p.2 p.1)) * h2
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [e1, e2, add_smul]
    abel
  have hdiag : ∀ i : Fin (2 * m), Y i i • B i i = X i i • B i i := by
    intro i
    simp [hY, omega_diag hJ i]
  simp only [hoff, hdiag, Finset.sum_add_distrib, LinearMap.add_apply, LinearMap.sum_apply,
    aOp_apply, sOp_apply, entryF_apply, LinearMap.comp_apply]
  -- the correction term
  have hcorr : ∑ p ∈ Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) => p.1 < p.2),
      (lam (sqX X) * omegaMat J p.1 p.2) • B p.2 p.1 = lam (sqX X) • b (uOm J)ᵀ := by
    rw [uOm_transpose_eq, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, smul_smul]
  rw [hcorr]
  simp only [hB]
  abel

/-! ### The maps to `T/Kω` and `T/A` -/

omit [CharP K 2] in
/-- A functional vanishing on `ω` is `Σ_{ij} ψ(E_{ij}) φ_{ij}`. -/
theorem functional_eq_phiE (J : Tm) (lam : Module.Dual K Tm) {ψ : Module.Dual K Tm}
    (hψ : ψ (omegaMat J) = 0) :
    ψ = ∑ p : Fin (2 * m) × Fin (2 * m), ψ (Matrix.single p.1 p.2 1) • phiE J lam p.1 p.2 := by
  ext1 X
  have h1 : ψ X = ψ (X + lam X • omegaMat J) := by rw [map_add, map_smul, hψ, smul_zero, add_zero]
  rw [h1]
  conv_lhs => rw [eq_sum_single (X + lam X • omegaMat J), map_sum]
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, LinearMap.smul_apply, phiE_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  simp [Matrix.add_apply, Matrix.smul_apply, mul_comm]

theorem aOp_phiE_mem {J : Tm} (hJ : (ClForm.symplectic J).Valid) {lam : Module.Dual K Tm} (hlam : lam (omegaMat J) = 1)
    {M : Tm} (hM : ellMat J (sqX M) = 0) (i j : Fin (2 * m)) :
    aOp (phiE J lam i j) M ∈ spB0 J :=
  aOp_mem_b0 hJ (phiE_omega J hlam i j) hM

/-- **The map `D(𝒜₀) → T/Kω` for the matrix `M`** (`ℓ(x M) = 0`), a representative:
`f ↦ (f(aOp φ_{ij} M))_{ij}`. -/
noncomputable def piH {J : Tm} (hJ : (ClForm.symplectic J).Valid) {lam : Module.Dual K Tm} (hlam : lam (omegaMat J) = 1)
    {M : Tm} (hM : ellMat J (sqX M) = 0) (f : Module.Dual K (spB0 J)) : Tm :=
  Matrix.of fun i j => f ⟨aOp (phiE J lam i j) M, aOp_phiE_mem hJ hlam hM i j⟩

/-- `ψ(piH M f) = f(aOp ψ M)` for every `ψ` vanishing on `ω`. -/
theorem piH_apply_functional {J : Tm} (hJ : (ClForm.symplectic J).Valid) {lam : Module.Dual K Tm} (hlam : lam (omegaMat J) = 1)
    {M : Tm} (hM : ellMat J (sqX M) = 0) (f : Module.Dual K (spB0 J))
    {ψ : Module.Dual K Tm} (hψ : ψ (omegaMat J) = 0) :
    ψ (piH hJ hlam hM f) = f ⟨aOp ψ M, aOp_mem_b0 hJ hψ hM⟩ := by
  have e : (⟨aOp ψ M, aOp_mem_b0 hJ hψ hM⟩ : spB0 J) =
      ∑ p : Fin (2 * m) × Fin (2 * m), ψ (Matrix.single p.1 p.2 1) •
        (⟨aOp (phiE J lam p.1 p.2) M, aOp_phiE_mem hJ hlam hM p.1 p.2⟩ : spB0 J) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    conv_lhs => rw [functional_eq_phiE J lam hψ]
    rw [show aOp (∑ p : Fin (2 * m) × Fin (2 * m), ψ (Matrix.single p.1 p.2 1) •
      phiE J lam p.1 p.2) M = aOpL M (∑ p : Fin (2 * m) × Fin (2 * m),
        ψ (Matrix.single p.1 p.2 1) • phiE J lam p.1 p.2) from rfl]
    simp only [map_sum, map_smul]
    rfl
  rw [e, map_sum]
  conv_lhs => rw [eq_sum_single (piH hJ hlam hM f), map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  simp [piH]

omit [CharP K 2] in
/-- A matrix killed by every functional vanishing on `ω` lies in `Kω`. -/
theorem mem_span_omega_of {J : Tm} (Y : Tm)
    (hY : ∀ ψ : Module.Dual K Tm, ψ (omegaMat J) = 0 → ψ Y = 0) : Y ∈ K ∙ omegaMat J := by
  by_contra h
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem h
  exact hf (hY f (hle (Submodule.mem_span_singleton_self _)))

omit [CharP K 2] in
/-- `𝒜₀` is a right ideal of `𝒜`. -/
theorem mul_mem_b0 {J : Tm} {b a : Module.End K Tm} (hb : b ∈ spB0 J) (ha : a ∈ spComm J)
    (haω : a (omegaMat J) ∈ K ∙ omegaMat J) : b * a ∈ spB0 J := by
  obtain ⟨hb1, hb2⟩ := mem_spB0.1 hb
  refine mem_spB0.2 ⟨mul_mem_sp hb1 ha, ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 haω
  show b (a (omegaMat J)) = 0
  rw [← hc, map_smul, hb2, smul_zero]

/-- **`piH` is `𝒜`-linear modulo `Kω`**: if `g(b) = f(b a)` for all `b ∈ 𝒜₀` (`g = a f`), then
`piH M g - a (piH M f) ∈ Kω`. -/
theorem piH_equivariant {J : Tm} (hJ : (ClForm.symplectic J).Valid) {lam : Module.Dual K Tm} (hlam : lam (omegaMat J) = 1)
    {M : Tm} (hM : ellMat J (sqX M) = 0) (f g : Module.Dual K (spB0 J))
    {a : Module.End K Tm} (ha : a ∈ spComm J) (haω : a (omegaMat J) ∈ K ∙ omegaMat J)
    (hg : ∀ (b : Module.End K Tm) (hb : b ∈ spB0 J), g ⟨b, hb⟩ = f ⟨b * a, mul_mem_b0 hb ha haω⟩) :
    piH hJ hlam hM g - a (piH hJ hlam hM f) ∈ K ∙ omegaMat J := by
  refine mem_span_omega_of _ fun ψ hψ => ?_
  have hψa : (ψ ∘ₗ a) (omegaMat J) = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 haω
    rw [LinearMap.comp_apply, ← hc, map_smul, hψ, smul_zero]
  rw [map_sub, piH_apply_functional hJ hlam hM g hψ, hg]
  have := piH_apply_functional hJ hlam hM f hψa
  rw [LinearMap.comp_apply] at this
  rw [this, sub_eq_zero]
  congr 1
  exact Subtype.ext (aOp_mul (mem_sqC.2 ((mem_spComm_iff J a).1 ha).1) _ _)

/-- **The map `D(𝒜₀) → T/A` for the symmetric matrix `S`**, a representative. -/
noncomputable def piW {J : Tm} (hJ : (ClForm.symplectic J).Valid) (S : Tm) (hS : Sᵀ = S) (f : Module.Dual K (spB0 J)) : Tm :=
  Matrix.of fun i j =>
    if i < j then f ⟨sOp (entryF i j + entryF j i) S, sOp_mem_b0 hJ (fun X hX => by
      obtain ⟨Y, rfl⟩ := hX
      change (Y + Yᵀ) i j + (Y + Yᵀ) j i = 0
      simp only [Matrix.add_apply, transpose_apply]
      rw [add_comm (Y j i), CharTwo.add_self_eq_zero]) hS⟩
    else if i = j then f ⟨sOp (entryF i i) S, sOp_mem_b0 hJ (entry_alt i) hS⟩ else 0

/-- `ψ(piW S f) = f(sOp ψ S)` for every `ψ` vanishing on `A`. -/
theorem piW_apply_functional {J : Tm} (hJ : (ClForm.symplectic J).Valid) (S : Tm) (hS : Sᵀ = S) (f : Module.Dual K (spB0 J))
    {ψ : Module.Dual K Tm} (hψ : ∀ X ∈ (altSub : Submodule K Tm), ψ X = 0) :
    ψ (piW hJ S hS f) = f ⟨sOp ψ S, sOp_mem_b0 hJ hψ hS⟩ := by
  have hψs := symm_of_alt hψ
  have e : (⟨sOp ψ S, sOp_mem_b0 hJ hψ hS⟩ : spB0 J) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) => p.1 < p.2),
          ψ (Matrix.single p.1 p.2 1) • (⟨sOp (entryF p.1 p.2 + entryF p.2 p.1) S,
            sOp_mem_b0 hJ (fun X hX => by
              obtain ⟨Y, rfl⟩ := hX
              change (Y + Yᵀ) p.1 p.2 + (Y + Yᵀ) p.2 p.1 = 0
              simp only [Matrix.add_apply, transpose_apply]
              rw [add_comm (Y p.2 p.1), CharTwo.add_self_eq_zero]) hS⟩ : spB0 J) +
        ∑ i : Fin (2 * m), ψ (Matrix.single i i 1) •
          (⟨sOp (entryF i i) S, sOp_mem_b0 hJ (entry_alt i) hS⟩ : spB0 J) := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul]
    rw [show sOp ψ S = sOpL S ψ from rfl]
    conv_lhs => rw [symFunctional_eq ψ hψs]
    rw [map_add, map_sum, map_sum]
    simp only [map_smul]
    rfl
  rw [e, map_add, map_sum, map_sum]
  conv_lhs => rw [eq_sum_single (piW hJ S hS f), map_sum, sum_pairs]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    simp only [map_smul, smul_eq_mul, piW, Matrix.of_apply, Prod.fst_swap, Prod.snd_swap, hlt,
      ite_true, not_lt.2 hlt.le, hlt.ne', ite_false, zero_mul, add_zero]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, smul_eq_mul, piW, Matrix.of_apply, lt_irrefl, ite_false, ite_true]
    ring

/-- **`piW` is `𝒜`-linear modulo `A`**. -/
theorem piW_equivariant {J : Tm} (hJ : (ClForm.symplectic J).Valid) (S : Tm) (hS : Sᵀ = S) (f g : Module.Dual K (spB0 J))
    {a : Module.End K Tm} (ha : a ∈ spComm J) (haω : a (omegaMat J) ∈ K ∙ omegaMat J)
    (hg : ∀ (b : Module.End K Tm) (hb : b ∈ spB0 J), g ⟨b, hb⟩ = f ⟨b * a, mul_mem_b0 hb ha haω⟩) :
    piW hJ S hS g - a (piW hJ S hS f) ∈ (altSub : Submodule K Tm) := by
  refine mem_altSub_of_sym _ fun ψ hψ => ?_
  have hψA : ∀ X ∈ (altSub : Submodule K Tm), ψ X = 0 := by
    rintro X ⟨Y, rfl⟩
    change ψ (Y + Yᵀ) = 0
    rw [map_add, hψ, CharTwo.add_self_eq_zero]
  have hψaA : ∀ X ∈ (altSub : Submodule K Tm), (ψ ∘ₗ a) X = 0 := by
    rintro X ⟨Y, rfl⟩
    have hx := LinearMap.congr_fun (ha sqX (Or.inl rfl)) Y
    change a (sqX Y) = sqX (a Y) at hx
    rw [LinearMap.comp_apply, hx]
    exact hψA _ ⟨_, rfl⟩
  rw [map_sub, piW_apply_functional hJ S hS g hψA, hg]
  have := piW_apply_functional hJ S hS f hψaA
  rw [LinearMap.comp_apply] at this
  rw [this, sub_eq_zero]
  congr 1

/-- **`D(𝒜₀)` embeds in copies of `T/Kω` and `T/A`** (`family:cogenerators`, `family:general-linear-symplectic-unitary-tensor-squares`): a functional
`f` on `𝒜₀` with `piH M f ∈ Kω` for all `M` with `ℓ(x M) = 0` and `piW S f ∈ A` for all symmetric
`S` is zero (`b0_decomp`). -/
theorem b0Dual_jointKer {J : Tm} (hJ : (ClForm.symplectic J).Valid) {lam : Module.Dual K Tm} (hlam : lam (omegaMat J) = 1)
    (hm : 1 ≤ m) (f : Module.Dual K (spB0 J))
    (hH : ∀ (M : Tm) (hM : ellMat J (sqX M) = 0), piH hJ hlam hM f ∈ K ∙ omegaMat J)
    (hW : ∀ (S : Tm) (hS : Sᵀ = S), piW hJ S hS f ∈ (altSub : Submodule K Tm)) : f = 0 := by
  have haOp : ∀ {φ : Module.Dual K Tm} (hφ : φ (omegaMat J) = 0) {M : Tm}
      (hM : ellMat J (sqX M) = 0), f ⟨aOp φ M, aOp_mem_b0 hJ hφ hM⟩ = 0 := by
    intro φ hφ M hM
    rw [← piH_apply_functional hJ hlam hM f hφ]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hH M hM)
    rw [← hc, map_smul, hφ, smul_zero]
  have hsOp : ∀ {ψ : Module.Dual K Tm} (hψ : ∀ X ∈ (altSub : Submodule K Tm), ψ X = 0) {S : Tm}
      (hS : Sᵀ = S), f ⟨sOp ψ S, sOp_mem_b0 hJ hψ hS⟩ = 0 := by
    intro ψ hψ S hS
    rw [← piW_apply_functional hJ S hS f hψ]
    exact hψ _ (hW S hS)
  ext ⟨b, hb⟩
  rw [LinearMap.zero_apply]
  obtain ⟨hb1, hb2⟩ := mem_spB0.1 hb
  have hbt := ((mem_spComm_iff J b).1 hb1).1
  have hdec := b0_decomp hJ (lam := lam) b hbt hb2
  have hsymU : (b (uOm J)ᵀ)ᵀ = b (uOm J)ᵀ := by
    have hx : sqX (b (uOm J)ᵀ) = 0 := by
      have := LinearMap.congr_fun (hb1 sqX (Or.inl rfl)) (uOm J)ᵀ
      change b (sqX (uOm J)ᵀ) = sqX (b (uOm J)ᵀ) at this
      rw [← this, uOm_transpose_symm_x hJ, hb2]
    ext i j
    have h2 := congrFun (congrFun hx i) j
    change b (uOm J)ᵀ i j + (b (uOm J)ᵀ)ᵀ i j = 0 at h2
    have := eq_neg_of_add_eq_zero_right h2
    rw [this, CharTwo.neg_eq]
  have e : (⟨b, hb⟩ : spB0 J) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) => p.1 < p.2),
          (⟨aOp (phiE J lam p.1 p.2) (b (Matrix.single p.1 p.2 1)),
            aOp_mem_b0 hJ (phiE_omega J hlam _ _) (ell_b0 hJ hm hb _)⟩ : spB0 J) +
        ∑ i : Fin (2 * m), (⟨sOp (entryF i i) (b (Matrix.single i i 1)),
          sOp_mem_b0 hJ (entry_alt i) (b_symm hb1 (Matrix.transpose_single i i 1))⟩ : spB0 J) +
        (⟨sOp (lam ∘ₗ sqX) (b (uOm J)ᵀ), sOp_mem_b0 hJ (lamX_alt lam) hsymU⟩ : spB0 J) := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_sum]
    exact hdec
  rw [e, map_add, map_add, map_sum, map_sum]
  rw [Finset.sum_eq_zero fun p _ => haOp (phiE_omega J hlam _ _) (ell_b0 hJ hm hb _),
    Finset.sum_eq_zero fun i _ => hsOp (entry_alt i) (b_symm hb1 (Matrix.transpose_single i i 1)),
    hsOp (lamX_alt lam) hsymU,
    add_zero, add_zero]

end GroupIso.W21CogenSp
