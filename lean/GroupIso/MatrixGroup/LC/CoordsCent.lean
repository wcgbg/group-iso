import GroupIso.MatrixGroup.LC.LinkCore
import Mathlib.Tactic.Module

/-!
# The endomorphism field of a natural module

`matrix:local-structural-input-its-construction` ("the endomorphism field `K` of `X` is its defining matrix field"). An
`F_p`-linear map `φ` of `K^a` commuting with a classical group `T ≤ GL(a, K)` in the stable range
is a scalar of `K` (`W3Coords.classical_fp_centralizer`, from the lemmas here).

The vectors at which `φ` is `K`-homogeneous form a `K`-subspace (`homSub`). If `φ` commutes with
`s R` for every `s ∈ K`, it is `K`-homogeneous on the image of `R` (`mem_homSub_of_root`,
`mem_homSub_of_transv`, `mem_homSub_of_shear`). The classical groups contain such elements, and
their images span `K^a`:

* `SL` (`homSub_sl`): the transvections `x ↦ x + s x_j e_i`, with image `K e_i`;
* `Sp` (`homSub_sp`): the symplectic transvections `x ↦ x + s B(v, x) v`, with image `K v`;
* `Ω` (`homSub_omega`): the Siegel transformations `x ↦ x + s (β(u, x) v - β(v, x) u)` for
  singular `v` (`LCCent.sieg_mem_omega`), whose difference with `1` maps a dual vector to `s v`;
  the singular vectors span `K^a`;
* `SU` (`homSub_su`): for isotropic `z`, the Eichler transformations
  `x ↦ x + t h(v, x) z - σ(t) h(z, x) v` (`v` isotropic and orthogonal to `z`) and a unitary
  transvection `x ↦ x + c h(w, x) w` (`w` isotropic, `h(v, w) = 1`, `h(z, w) = 0`); the product of
  their differences with `1` is `x ↦ c t h(w, x) z`; the isotropic vectors span `K^a`.

Then `φ` is `K`-linear and commutes with `T`, so it is scalar
(`LCLink.classical_centralizer_scalar`, `scalar_of_homSub`).
-/

namespace GroupIso.MatrixGroup.W3Coords

open Matrix Module GroupIso.MatrixGroup.LCCent

variable {p : ℕ} {K : Type} [Field K] [Algebra (ZMod p) K] {a : ℕ}

/-! ### Homogeneity -/

section Hom

variable (φ : (Fin a → K) →ₗ[ZMod p] (Fin a → K))

/-- The vectors at which `φ` is `K`-homogeneous. -/
def homSub : Submodule K (Fin a → K) where
  carrier := {v | ∀ t : K, φ (t • v) = t • φ v}
  add_mem' {v w} hv hw t := by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, map_add, map_add, hv, hw, smul_add]
  zero_mem' t := by simp
  smul_mem' c v hv t := by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_smul, hv, hv, smul_smul]

variable {φ}

/-- `φ` commuting with every `s R` is `K`-homogeneous on the image of `R`. -/
theorem mem_homSub_of_root {R : Matrix (Fin a) (Fin a) K}
    (hR : ∀ (s : K) x, φ ((s • R) *ᵥ x) = (s • R) *ᵥ φ x) {y u : Fin a → K} (hy : R *ᵥ y = u) :
    u ∈ homSub φ := by
  intro t
  have h1 := hR t y
  have h2 := hR 1 y
  rw [one_smul] at h2
  rw [smul_mulVec, hy] at h1
  rw [hy] at h2
  rw [h1, h2, smul_mulVec]

/-- Commuting with `1 + s N` for all `s` gives commuting with all `s N`. -/
theorem root_of_unipotent {N : Matrix (Fin a) (Fin a) K}
    (h : ∀ (s : K) x, φ ((1 + s • N) *ᵥ x) = (1 + s • N) *ᵥ φ x) :
    ∀ (s : K) x, φ ((s • N) *ᵥ x) = (s • N) *ᵥ φ x := by
  intro s x
  have := h s x
  rw [add_mulVec, one_mulVec, map_add, add_mulVec, one_mulVec] at this
  exact add_left_cancel this

/-- A transvection family `1 + v (s ψ)`, `ψ y = 1`, in the centraliser gives `v ∈ homSub φ`. -/
theorem mem_homSub_of_transv {v ψ y : Fin a → K} (hy : ψ ⬝ᵥ y = 1)
    (h : ∀ (s : K) x, φ ((1 + vecMulVec v (s • ψ)) *ᵥ x) = (1 + vecMulVec v (s • ψ)) *ᵥ φ x) :
    v ∈ homSub φ := by
  have hN : ∀ s : K, vecMulVec v (s • ψ) = s • vecMulVec v ψ := fun s => by
    ext i j; simp [vecMulVec_apply, mul_left_comm]
  refine mem_homSub_of_root (R := vecMulVec v ψ) (y := y)
    (root_of_unipotent fun s x => by rw [← hN]; exact h s x) ?_
  rw [vecMulVec_mulVec, hy, op_smul_eq_smul, one_smul]

/-- A shear family `x ↦ x + s L x` in the centraliser, `L y = u`, gives `u ∈ homSub φ`. -/
theorem mem_homSub_of_shear {L : (Fin a → K) → (Fin a → K)}
    (h : ∀ (s : K) x, φ (x + s • L x) = φ x + s • L (φ x)) {y u : Fin a → K} (hy : L y = u) :
    u ∈ homSub φ := by
  have h' : ∀ (s : K) x, φ (s • L x) = s • L (φ x) := fun s x => by
    have := h s x
    rw [map_add] at this
    exact add_left_cancel this
  intro t
  have h1 := h' t y
  have h2 := h' 1 y
  rw [one_smul, one_smul] at h2
  rw [hy] at h1 h2
  rw [h1, h2]

theorem homSub_eq_top {S : Set (Fin a → K)} (hS : Submodule.span K S = ⊤)
    (h : ∀ v ∈ S, v ∈ homSub φ) : homSub φ = ⊤ := by
  rw [eq_top_iff, ← hS, Submodule.span_le]
  exact h

/-- The `K`-linear map of a homogeneous `φ`. -/
def kLin (htop : homSub φ = ⊤) : (Fin a → K) →ₗ[K] (Fin a → K) where
  toFun := φ
  map_add' := map_add φ
  map_smul' c v := by
    have : v ∈ homSub φ := htop ▸ Submodule.mem_top
    exact this c

/-- **A homogeneous `φ` commuting with a stable classical group is scalar.** -/
theorem scalar_of_homSub {T : Subgroup (GL (Fin a) K)} [Fintype K]
    (hT : IsClassicalMatrixGroup 64 32 T) (htop : homSub φ = ⊤)
    (hφ : ∀ g ∈ T, ∀ v,
      φ ((g : Matrix (Fin a) (Fin a) K) *ᵥ v) = (g : Matrix (Fin a) (Fin a) K) *ᵥ φ v) :
    ∃ c : K, ∀ v, φ v = c • v := by
  let C := LinearMap.toMatrix' (kLin htop)
  have hC : ∀ v, C *ᵥ v = φ v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  obtain ⟨c, hc⟩ := LCLink.classical_centralizer_scalar hT (C := C) fun g hg =>
    mat_ext_mulVec fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, hC, hC, hφ g hg]
  refine ⟨c, fun v => ?_⟩
  rw [← hC, hc, smul_mulVec, one_mulVec]

end Hom

/-! ### `SL` and `Sp` -/

section SLSp

variable {φ : (Fin a → K) →ₗ[ZMod p] (Fin a → K)}

theorem homSub_sl (ha : 2 ≤ a) {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1})
    (hφ : ∀ g ∈ T, ∀ v,
      φ ((g : Matrix (Fin a) (Fin a) K) *ᵥ v) = (g : Matrix (Fin a) (Fin a) K) *ᵥ φ v) :
    homSub φ = ⊤ := by
  refine homSub_eq_top (Pi.basisFun K (Fin a)).span_eq ?_
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  obtain ⟨j, hj⟩ : ∃ j : Fin a, j ≠ i := by
    by_cases h0 : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 (by simp [Fin.ext_iff] at h; omega)⟩
  have horth : ∀ s : K, (s • (Pi.single j (1 : K) : Fin a → K)) ⬝ᵥ
      (Pi.single i (1 : K) : Fin a → K) = 0 := fun s => by
    rw [smul_dotProduct, single_dotProduct]
    simp [hj]
  refine mem_homSub_of_transv (ψ := (Pi.single j 1 : Fin a → K))
    (y := (Pi.single j 1 : Fin a → K)) (by simp) fun s x => ?_
  have hmem : transv (Pi.single i 1) (s • Pi.single j 1) (horth s) ∈ T := by
    rw [← SetLike.mem_coe, hT]
    exact det_transv (horth s)
  exact hφ _ hmem x

theorem homSub_sp {B : Matrix (Fin a) (Fin a) K} (hBu : IsUnit B.det) (hskew : Bᵀ = -B)
    (hdiag : ∀ i, B i i = 0) {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) =
      {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K)ᵀ * B * g = B})
    (hφ : ∀ g ∈ T, ∀ v,
      φ ((g : Matrix (Fin a) (Fin a) K) *ᵥ v) = (g : Matrix (Fin a) (Fin a) K) *ᵥ φ v) :
    homSub φ = ⊤ := by
  refine homSub_eq_top (S := Set.univ) Submodule.span_univ fun v _ => ?_
  by_cases hv : v = 0
  · rw [hv]; exact Submodule.zero_mem _
  have hvv : (v ᵥ* B) ⬝ᵥ v = 0 := by rw [← dotProduct_mulVec]; exact dot_self_alt hskew hdiag v
  have hψ : v ᵥ* B ≠ 0 := by
    intro h0
    apply hv
    have := congrArg (fun r => r ᵥ* B⁻¹) h0
    simpa [vecMul_vecMul, mul_nonsing_inv B hBu] using this
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hψ
  refine mem_homSub_of_transv (ψ := v ᵥ* B) (y := ((v ᵥ* B) j)⁻¹ • Pi.single j 1)
    (by rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, inv_mul_cancel₀ hj])
    fun s x => ?_
  have horth : (s • (v ᵥ* B)) ⬝ᵥ v = 0 := by rw [smul_dotProduct, hvv, smul_zero]
  have hmem : transv v (s • (v ᵥ* B)) horth ∈ T := by
    rw [← SetLike.mem_coe, hT]
    show (1 + vecMulVec v (s • (v ᵥ* B)))ᵀ * B * (1 + vecMulVec v (s • (v ᵥ* B))) = B
    refine mat_eq_of_dot fun x y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, transv_mulVec,
      transv_mulVec]
    simp only [smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [dot_skew hskew x v, dot_self_alt hskew hdiag v]
    ring
  exact hφ _ hmem x

end SLSp

/-! ### `Ω` -/

section Omega

variable {φ : (Fin a → K) →ₗ[ZMod p] (Fin a → K)} {Q : Matrix (Fin a) (Fin a) K}

theorem homSub_omega (hQu : IsUnit (Q + Qᵀ).det) {U : Submodule K (Fin a → K)}
    (hU : 4 ≤ finrank K U) (hUs : ∀ x ∈ U, quadForm Q x = 0) {T : Subgroup (GL (Fin a) K)}
    (hT : T = ⁅orthSub Q, orthSub Q⁆)
    (hφ : ∀ g ∈ T, ∀ v,
      φ ((g : Matrix (Fin a) (Fin a) K) *ᵥ v) = (g : Matrix (Fin a) (Fin a) K) *ᵥ φ v) :
    homSub φ = ⊤ := by
  subst hT
  -- singular vectors are homogeneity vectors
  have hsing : ∀ v, quadForm Q v = 0 → v ∈ homSub φ := by
    intro v hv
    by_cases hv0 : v = 0
    · rw [hv0]; exact Submodule.zero_mem _
    have hW := finrank_inf_ker U (v ᵥ* (Q + Qᵀ))
    obtain ⟨u, hu, w, hw, hind⟩ :=
      exists_indep_three (W := U ⊓ LinearMap.ker (dotL (v ᵥ* (Q + Qᵀ)))) (by omega) hv0
    obtain ⟨huU, huk⟩ := Submodule.mem_inf.1 hu
    obtain ⟨hwU, hwk⟩ := Submodule.mem_inf.1 hw
    have hvu : pol Q v u = 0 := by rw [pol_eq_dotL]; exact huk
    have hvw : pol Q v w = 0 := by rw [pol_eq_dotL]; exact hwk
    have huw : pol Q u w = 0 := pol_eq_zero_of_ts hUs huU hwU
    obtain ⟨x₁, hx₁⟩ := dual_vec hQu hind ![1, 0, 0]
    obtain ⟨x₂, hx₂⟩ := dual_vec hQu hind ![0, 1, 0]
    have hwx₁ : pol Q w x₁ = 1 := hx₁ 0
    have hux₁ : pol Q u x₁ = 0 := hx₁ 1
    have hvx₁ : pol Q v x₁ = 0 := hx₁ 2
    have hux₂ : pol Q u x₂ = 1 := hx₂ 1
    have hvx₂ : pol Q v x₂ = 0 := hx₂ 2
    refine mem_homSub_of_shear (L := fun x => pol Q u x • v - pol Q v x • u) (y := x₂)
      (fun s x => ?_) (by simp [hux₂, hvx₂])
    have hsv : quadForm Q (s • v) = 0 := by rw [quad_smul, hv, mul_zero]
    have hmem := sieg_mem_omega hsv (hUs u huU) (hUs w hwU)
      (by rw [pol_smul_left, hvu, mul_zero]) (by rw [pol_smul_left, hvw, mul_zero]) huw
      (by rw [pol_smul_left, hvx₁, mul_zero]) hux₁ hwx₁
    have := hφ _ hmem x
    rw [siegGL_val, sieg_mulVec, sieg_mulVec] at this
    have e : ∀ z, z + pol Q u z • (s • v) - pol Q (s • v) z • u =
        z + s • (pol Q u z • v - pol Q v z • u) := fun z => by
      rw [pol_smul_left, smul_sub, smul_smul, smul_smul, mul_comm (pol Q u z) s, mul_smul,
        mul_smul, ← add_sub_assoc, smul_comm]
    rw [e, e] at this
    exact this
  -- the singular vectors span
  obtain ⟨u₀, hu₀, hu₀0⟩ := exists_ne_zero_of_finrank (W := U) (by omega)
  refine homSub_eq_top (S := {v | quadForm Q v = 0}) ?_ fun v hv => hsing v hv
  rw [eq_top_iff]
  rintro x -
  set S := Submodule.span K {v | quadForm Q v = 0}
  have hUS : ∀ u ∈ U, u ∈ S := fun u hu => Submodule.subset_span (hUs u hu)
  have hz : ∀ z, pol Q z u₀ ≠ 0 → z ∈ S := by
    intro z hz
    set t := -quadForm Q z / pol Q z u₀
    have hsing' : quadForm Q (z + t • u₀) = 0 := by
      rw [quad_add, quad_smul, hUs u₀ hu₀, pol_smul_right]
      simp only [t]
      field_simp
      ring
    have h1 : z + t • u₀ ∈ S := Submodule.subset_span hsing'
    have h2 : t • u₀ ∈ S := hUS _ (U.smul_mem t hu₀)
    simpa using S.sub_mem h1 h2
  obtain ⟨j, hj⟩ := exists_dot_ne_zero hQu hu₀0
  have hy : pol Q (Pi.single j 1) u₀ ≠ 0 := by
    rw [pol, single_dotProduct, one_mul]
    exact hj
  by_cases hx : pol Q x u₀ = 0
  · have h1 : x + Pi.single j 1 ∈ S := hz _ (by rw [pol_add_left, hx, zero_add]; exact hy)
    simpa using S.sub_mem h1 (hz _ hy)
  · exact hz x hx

end Omega

/-! ### `SU` -/

section SU

variable {φ : (Fin a → K) →ₗ[ZMod p] (Fin a → K)}

/-- `cv` preserves linear independence of two vectors. -/
theorem cv_indep₂ {s : K →+* K} (hss : ∀ c, s (s c) = c) {v z : Fin a → K}
    (h : LinearIndependent K ![v, z]) : LinearIndependent K ![cv s v, cv s z] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc i
  have h1 : s (c 0) • v + s (c 1) • z = 0 := by
    have := congrArg (cv s) hc
    rw [Fin.sum_univ_two] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cv_add, cv_smul, cv_cv hss,
      cv_zero] at this
    exact this
  have h2 := h ![s (c 0), s (c 1)] (by
    rw [Fin.sum_univ_two]; simpa using h1)
  have h3 : s (c i) = 0 := by
    fin_cases i
    · simpa using h2 0
    · simpa using h2 1
  have := congrArg s h3
  rwa [hss, map_zero] at this

theorem homSub_su {σ : K ≃+* K} (hσ : σ ≠ RingEquiv.refl K) (hσσ : σ.trans σ = RingEquiv.refl K)
    {B : Matrix (Fin a) (Fin a) K} (hBu : IsUnit B.det) (hB : (B.map σ)ᵀ = B)
    {U : Submodule K (Fin a → K)} (hU : 4 ≤ finrank K U)
    (hUi : ∀ x ∈ U, ∀ y ∈ U, (fun i => (σ : K →+* K) (x i)) ⬝ᵥ B *ᵥ y = 0)
    {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1 ∧
        ((g : Matrix (Fin a) (Fin a) K).map σ)ᵀ * B * g = B})
    (hφ : ∀ g ∈ T, ∀ v,
      φ ((g : Matrix (Fin a) (Fin a) K) *ᵥ v) = (g : Matrix (Fin a) (Fin a) K) *ᵥ φ v) :
    homSub φ = ⊤ := by
  set s : K →+* K := (σ : K →+* K) with hs_def
  have hss : ∀ c, s (s c) = c := fun c => by
    have := congrArg (fun τ : K ≃+* K => τ c) hσσ
    simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at this
    exact this
  have hsne : ∃ c, s c ≠ c := by
    by_contra h
    push Not at h
    exact hσ (RingEquiv.ext h)
  have hB' : (B.map s)ᵀ = B := hB
  have hUi' : ∀ x ∈ U, ∀ y ∈ U, hf s B x y = 0 := hUi
  have hsymm := hf_symm hss hB'
  obtain ⟨c₀, hc₀0, hc₀⟩ := exists_skew hss hsne
  obtain ⟨θ, hθ⟩ := exists_trace_ne_zero hsne
  have hδ : s (θ + s θ) = θ + s θ := by rw [map_add, hss, add_comm]
  have hmemT : ∀ g : GL (Fin a) K, (g : Matrix (Fin a) (Fin a) K).det = 1 →
      ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * B * g = B → g ∈ T := fun g h1 h2 => by
    rw [← SetLike.mem_coe, hT]; exact ⟨h1, h2⟩
  -- isotropic vectors are homogeneity vectors
  have hiso : ∀ z, hf s B z z = 0 → z ∈ homSub φ := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0]; exact Submodule.zero_mem _
    have hW := finrank_inf_ker U (cv s z ᵥ* B)
    obtain ⟨v, hv, w', hw', hind⟩ :=
      exists_indep_three (W := U ⊓ LinearMap.ker (dotL (cv s z ᵥ* B))) (by omega) hz0
    obtain ⟨hvU, hvk⟩ := Submodule.mem_inf.1 hv
    have hzv : hf s B z v = 0 := by rw [hf_eq_dotL]; exact hvk
    have hvz : hf s B v z = 0 := by rw [hsymm, hzv, map_zero]
    have hvv : hf s B v v = 0 := hUi' v hvU v hvU
    -- `v`, `z` are independent
    have hind₂ : LinearIndependent K ![v, z] := by
      have := hind.comp ![1, 2] (by decide)
      convert this using 1
      ext i; fin_cases i <;> rfl
    -- the dual vector `x`, made isotropic: `w = x + c v`
    obtain ⟨x, hx⟩ := dual_vec hBu (cv_indep₂ hss hind₂) ![1, 0]
    have hvx : hf s B v x = 1 := hx 0
    have hzx : hf s B z x = 0 := hx 1
    have hxx : s (hf s B x x) = hf s B x x := by rw [← hsymm]
    set c := θ * (-hf s B x x) / (θ + s θ) with hc
    have hcc : c + s c = -hf s B x x := by
      have hsc : s c = s θ * (-hf s B x x) / (θ + s θ) := by
        rw [hc, map_div₀, map_mul, map_neg, hxx, hδ]
      rw [hsc, hc, ← add_div, ← add_mul, mul_div_cancel_left₀ _ hθ]
    set w := x + c • v with hw
    have hxv : hf s B x v = 1 := by rw [hsymm, hvx, map_one]
    have hww : hf s B w w = 0 := by
      simp only [hw, hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hvv, hxv, hvx]
      linear_combination hcc
    have hvw : hf s B v w = 1 := by
      simp only [hw, hf_add_right, hf_smul_right, hvx, hvv]; ring
    have hzw : hf s B z w = 0 := by
      simp only [hw, hf_add_right, hf_smul_right, hzx, hzv]; ring
    have hwz : hf s B w z = 0 := by rw [hsymm, hzw, map_zero]
    clear_value w
    -- the unitary transvection along `w`
    have hww' : (c₀ • (cv s w ᵥ* B)) ⬝ᵥ w = 0 := by
      rw [smul_dotProduct, ← dotProduct_mulVec]
      change c₀ • hf s B w w = 0
      rw [hww, smul_zero]
    have hP : transv w _ hww' ∈ T := hmemT _ (det_transv hww') (utransv_isometry hss hB' hww hc₀)
    -- the Eichler transformations
    have hE : ∀ t : K, ∃ g ∈ T, ∀ y, (g : Matrix (Fin a) (Fin a) K) *ᵥ y =
        y + (t * hf s B v y) • z + (-(s t * hf s B z y)) • v := by
      intro t
      set α := t • (cv s v ᵥ* B)
      set β := -(s t • (cv s z ᵥ* B))
      have hα : ∀ y, α ⬝ᵥ y = t * hf s B v y := fun y => by
        rw [smul_dotProduct, ← dotProduct_mulVec]; rfl
      have hβ : ∀ y, β ⬝ᵥ y = -(s t * hf s B z y) := fun y => by
        rw [neg_dotProduct, smul_dotProduct, ← dotProduct_mulVec]; rfl
      have hαz : α ⬝ᵥ z = 0 := by rw [hα, hvz, mul_zero]
      have hβv : β ⬝ᵥ v = 0 := by rw [hβ, hzv, mul_zero, neg_zero]
      have hαv : α ⬝ᵥ v = 0 := by rw [hα, hvv, mul_zero]
      let g := transv z α hαz * transv v β hβv
      have hg : ∀ y, (g : Matrix (Fin a) (Fin a) K) *ᵥ y =
          y + (t * hf s B v y) • z + (-(s t * hf s B z y)) • v := fun y => by
        show ((transv z α hαz * transv v β hβv : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ y = _
        rw [Units.val_mul, ← mulVec_mulVec, transv_val, transv_val, transv_mulVec, transv_mulVec,
          dotProduct_add, dotProduct_smul, hαv, smul_eq_mul, mul_zero, add_zero, hα, hβ]
        abel
      refine ⟨g, hmemT g ?_ ?_, hg⟩
      · show ((transv z α hαz * transv v β hβv : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).det = 1
        rw [Units.val_mul, det_mul, transv_val, transv_val, det_transv hαz, det_transv hβv,
          one_mul]
      · refine isometry_of_hf fun y y' => ?_
        rw [hg, hg]
        simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, map_mul, map_neg, hss,
          hvz, hzv, hvv, hz]
        rw [hsymm y z, hsymm y v]
        simp only [hss]
        ring
    -- the shear `x ↦ x + t c₀ h(w, x) z`
    refine mem_homSub_of_shear (L := fun y => (c₀ * hf s B w y) • z) (y := c₀⁻¹ • v)
      (fun t y => ?_) (by
        rw [hf_smul_right, hsymm v w, hvw, map_one, mul_one, mul_inv_cancel₀ hc₀0, one_smul])
    obtain ⟨g, hg, hgy⟩ := hE t
    have hPy : ∀ y, (transv w _ hww' : Matrix (Fin a) (Fin a) K) *ᵥ y =
        y + (c₀ * hf s B w y) • w := fun y => by
      rw [transv_val, transv_mulVec, smul_dotProduct, ← dotProduct_mulVec]; rfl
    -- `(g - 1)(P - 1) y = t c₀ h(w, y) z`
    have hkey : ∀ y, (g : Matrix (Fin a) (Fin a) K) *ᵥ
        ((transv w _ hww' : Matrix (Fin a) (Fin a) K) *ᵥ y) =
        (g : Matrix (Fin a) (Fin a) K) *ᵥ y + (transv w _ hww' : Matrix (Fin a) (Fin a) K) *ᵥ y
          - y + t • ((c₀ * hf s B w y) • z) := fun y => by
      rw [hgy, hgy, hPy, hf_add_right, hf_smul_right, hf_add_right, hf_smul_right, hvw, hzw]
      module
    have hcomm := congrArg φ (hkey y)
    rw [hφ g hg, hφ _ hP, hkey (φ y), map_add, map_sub, map_add, hφ g hg, hφ _ hP] at hcomm
    have h2 := add_left_cancel hcomm
    rw [map_add]
    exact congrArg _ h2.symm
  -- the isotropic vectors span
  obtain ⟨u₀, hu₀, hu₀0⟩ := exists_ne_zero_of_finrank (W := U) (by omega)
  refine homSub_eq_top (S := {v | hf s B v v = 0}) ?_ fun v hv => hiso v hv
  rw [eq_top_iff]
  rintro x -
  set S := Submodule.span K {v | hf s B v v = 0}
  have hUS : ∀ u ∈ U, u ∈ S := fun u hu => Submodule.subset_span (hUi' u hu u hu)
  have hz : ∀ z, hf s B z u₀ ≠ 0 → z ∈ S := by
    intro z hz
    set r := -(hf s B z z * θ / (θ + s θ))
    set t := r / hf s B z u₀
    have hzz : s (hf s B z z) = hf s B z z := by rw [← hsymm]
    have hisoz : hf s B (z + t • u₀) (z + t • u₀) = 0 := by
      simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right,
        hUi' u₀ hu₀ u₀ hu₀, hsymm z u₀, mul_zero, add_zero]
      have ht : t * hf s B z u₀ = r := div_mul_cancel₀ r hz
      have hst : s t * s (hf s B z u₀) = s r := by rw [← map_mul, ht]
      have hsr : s r = -(hf s B z z * s θ / (θ + s θ)) := by
        simp only [r, map_neg, map_div₀, map_mul, hzz, hδ]
      have hr : r = -(hf s B z z * θ / (θ + s θ)) := rfl
      have hkey : hf s B z z * s θ / (θ + s θ) + hf s B z z * θ / (θ + s θ) = hf s B z z := by
        field_simp
        ring
      linear_combination hst + ht + hsr + hr - hkey
    have h1 : z + t • u₀ ∈ S := Submodule.subset_span hisoz
    have h2 : t • u₀ ∈ S := hUS _ (U.smul_mem t hu₀)
    simpa using S.sub_mem h1 h2
  obtain ⟨j, hj⟩ := exists_dot_ne_zero hBu hu₀0
  have hy : hf s B (Pi.single j 1) u₀ ≠ 0 := by
    rw [hf, cv_single, single_dotProduct, one_mul]
    exact hj
  by_cases hx : hf s B x u₀ = 0
  · have h1 : x + Pi.single j 1 ∈ S := hz _ (by rw [hf_add_left, hx, zero_add]; exact hy)
    simpa using S.sub_mem h1 (hz _ hy)
  · exact hz x hx

end SU

end GroupIso.MatrixGroup.W3Coords
