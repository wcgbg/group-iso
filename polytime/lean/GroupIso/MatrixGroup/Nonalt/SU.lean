import GroupIso.MatrixGroup.Nonalt.Family
import Mathlib.FieldTheory.Finite.Basic

/-!
# The special unitary groups modulo their centres are not alternating

`su_nonalt`: for a nondegenerate `σ`-Hermitian matrix `B` of size `a ≥ 64` over a finite field
`K` with `|K| = r²` and `σ(x) = x^r`, `SU_a(K, B)/Z` is not alternating.

* `norm_surj`: every `c ≠ 0` with `c^r = c` is a norm `l^{r + 1} = σ(l) l` (`Kˣ` is cyclic of
  order `r² - 1`).
* `su_isotropic`: every two-dimensional subspace contains an isotropic vector `u ≠ 0`; so a
  maximal totally isotropic subspace has dimension at least `(a - 1)/2` (`exists_witt_hf`).
* The radicals `X_S` of a hyperbolic family are isometries of determinant `1`.
-/

namespace GroupIso.Deg2.R2b

open Matrix Module

variable {K : Type*} [Field K] {a : ℕ}

/-- **Norms are onto** for `F_{r²}/F_r`: if `c ≠ 0` and `c^r = c`, then `c = l^{r + 1}`. -/
theorem norm_surj [Fintype K] {r : ℕ} (hr : 2 ≤ r) (hq : Fintype.card K = r * r) {c : K}
    (hc : c ≠ 0) (hcr : c ^ r = c) : ∃ l : K, l ^ (r + 1) = c := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = r * r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, hq]
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1
    (mem_powers_iff_mem_zpowers.2 (hg (Units.mk0 c hc)))
  have hc1 : (Units.mk0 c hc) ^ (r - 1) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    have h1 : c ^ (r - 1) * c = 1 * c := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hcr, one_mul]
    exact mul_right_cancel₀ hc h1
  have hdvd : r * r - 1 ∣ k * (r - 1) := by
    rw [← hord]
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, hk, hc1]
  have hrr : r * r - 1 = (r - 1) * (r + 1) := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf; omega
  rw [hrr, mul_comm k] at hdvd
  have hk' : r + 1 ∣ k := Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd
  obtain ⟨m, rfl⟩ := hk'
  refine ⟨((g ^ m : Kˣ) : K), ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm m, hk, Units.val_mk0]

/-- **Isotropic vectors of Hermitian forms**: for `σ(x) = x^r`, `|K| = r²` and
`h(y, x) = σ(h(x, y))`, every two-dimensional subspace contains an isotropic vector `u ≠ 0`. -/
theorem su_isotropic [Fintype K] {σ : K →+* K} {G : Matrix (Fin a) (Fin a) K} {r : ℕ}
    (hr : 2 ≤ r) (hq : Fintype.card K = r * r) (hσr : ∀ x, σ x = x ^ r)
    (hsym : ∀ x y, hf σ G y x = 1 * σ (hf σ G x y)) (U : Submodule K (Fin a → K))
    (hU : finrank K U = 2) : ∃ u ∈ U, u ≠ 0 ∧ hf σ G u u = 0 := by
  have hU0 : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU; omega
  obtain ⟨e₁, he₁U, he₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  by_cases hα : hf σ G e₁ e₁ = 0
  · exact ⟨e₁, he₁U, he₁0, hα⟩
  -- a vector of `U` orthogonal to `e₁`
  let φ : U →ₗ[K] K :=
    { toFun := fun v => hf σ G e₁ v
      map_add' := fun v w => hf_add_right _ _ _
      map_smul' := fun c v => hf_smul_right _ _ _ }
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hr1 : finrank K (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    simpa using this
  have hker : LinearMap.ker φ ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hrn; omega
  obtain ⟨f₁, hf₁k, hf₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hef : hf σ G e₁ f₁ = 0 := LinearMap.mem_ker.1 hf₁k
  have hf₁0' : (f₁ : Fin a → K) ≠ 0 := fun h => hf₁0 (Subtype.ext h)
  by_cases hβ : hf σ G f₁ f₁ = 0
  · exact ⟨f₁, f₁.2, hf₁0', hβ⟩
  have hfe : hf σ G f₁ e₁ = 0 := by rw [hsym e₁ f₁, hef, map_zero, mul_zero]
  have hfix : ∀ v, σ (hf σ G v v) = hf σ G v v := fun v => by
    have h := hsym v v
    rw [one_mul] at h
    exact h.symm
  -- `σ(l) l = -α/β`
  set c := -(hf σ G e₁ e₁) / hf σ G f₁ f₁ with hc
  have hc0 : c ≠ 0 := div_ne_zero (neg_ne_zero.2 hα) hβ
  have hcr : c ^ r = c := by
    rw [← hσr, hc, map_div₀, map_neg, hfix, hfix]
  obtain ⟨l, hl⟩ := norm_surj hr hq hc0 hcr
  refine ⟨e₁ + l • (f₁ : Fin a → K), U.add_mem he₁U (U.smul_mem l f₁.2), fun h => ?_, ?_⟩
  · have h' : e₁ = -(l • (f₁ : Fin a → K)) := eq_neg_of_add_eq_zero_left h
    apply hα
    have h2 : hf σ G e₁ e₁ = hf σ G e₁ (-(l • (f₁ : Fin a → K))) := by rw [← h']
    rw [h2, hf_neg_right, hf_smul_right, hef, mul_zero, neg_zero]
  · simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hef, hfe, mul_zero,
      add_zero, zero_add]
    have hl' : σ l * l = c := by rw [hσr, ← pow_succ, hl]
    rw [← mul_assoc, mul_comm l (σ l), hl', hc]
    field_simp
    ring

/-- `h(y, x) = σ(h(x, y))` for a `σ`-Hermitian matrix (`(B^σ)ᵀ = B`, `σ² = 1`). -/
theorem su_hsym {σ : K →+* K} (hσ : ∀ c, σ (σ c) = c) {B : Matrix (Fin a) (Fin a) K}
    (hB : (B.map σ)ᵀ = B) (x y : Fin a → K) : hf σ B y x = 1 * σ (hf σ B x y) := by
  have hcc : cv σ (cv σ x) = x := by ext i; simp [cv, hσ]
  rw [one_mul, hf, hf, RingHom.map_dotProduct]
  rw [show (⇑σ ∘ cv σ x) = cv σ (cv σ x) from rfl, show (⇑σ ∘ (B *ᵥ y)) = cv σ (B *ᵥ y) from rfl,
    cv_mulVec, hcc]
  have hB' : B.map σ = Bᵀ := by
    have := congrArg transpose hB
    rwa [transpose_transpose] at this
  rw [hB', mulVec_transpose, dotProduct_comm x, ← dotProduct_mulVec]

/-- **The special unitary groups in dimension at least `64` are not alternating modulo their
centres.** -/
theorem su_nonalt [Fintype K] {p f : ℕ} [Fact p.Prime] (hK : Fintype.card K = p ^ f)
    (hf1 : 1 ≤ f) (ha : 64 ≤ a) {r : ℕ} (hr : 2 ≤ r) (hq : Fintype.card K = r * r)
    (σ : K ≃+* K) (hσ1 : σ ≠ RingEquiv.refl K) (hσ2 : σ.trans σ = RingEquiv.refl K)
    (hσr : ∀ x, σ x = x ^ r) (B : Matrix (Fin a) (Fin a) K) (hBu : IsUnit B.det)
    (hBh : (B.map σ)ᵀ = B) (T : Subgroup (GL (Fin a) K))
    (hT : (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1 ∧
        ((g : Matrix (Fin a) (Fin a) K).map σ)ᵀ * B * g = B}) :
    GroupIso.Deg2.IsNonalternating (↥T ⧸ Subgroup.center ↥T) := by
  set τ : K →+* K := σ.toRingHom with hτ
  have hτσ : ∀ x, τ x = σ x := fun _ => rfl
  have hσσ : ∀ c, τ (τ c) = c := fun c => congrArg (fun e : K ≃+* K => e c) hσ2
  have hε : (1 : K) * 1 = 1 := mul_one 1
  have hσε : τ 1 = 1 := map_one τ
  have hBh' : (B.map τ)ᵀ = B := hBh
  have hsym := su_hsym hσσ hBh'
  -- `θ + σ(θ) ≠ 0` for some `θ`
  obtain ⟨θ, hθ⟩ : ∃ θ : K, θ + τ θ ≠ 0 := by
    by_cases h2 : (2 : K) = 0
    · obtain ⟨θ, hθ⟩ : ∃ θ, τ θ ≠ θ := by
        by_contra h
        push Not at h
        exact hσ1 (RingEquiv.ext fun x => h x)
      refine ⟨θ, fun h => hθ ?_⟩
      have h' : τ θ = -θ := eq_neg_of_add_eq_zero_right h
      rw [h']
      have : (2 : K) * θ = 0 := by rw [h2, zero_mul]
      linear_combination -this
    · exact ⟨1, by rw [map_one]; norm_num; exact h2⟩
  have hdiag : ∀ v, ∃ c, hf τ B v v = 1 * c + τ c := fun v => by
    have hfix : τ (hf τ B v v) = hf τ B v v := by
      have h := hsym v v
      rw [one_mul] at h
      exact h.symm
    refine ⟨θ * hf τ B v v / (θ + τ θ), ?_⟩
    have hτc : τ (θ * hf τ B v v / (θ + τ θ)) = τ θ * hf τ B v v / (θ + τ θ) := by
      rw [map_div₀, map_mul, map_add, hσσ, hfix, add_comm (τ θ) θ]
    rw [one_mul, hτc, ← add_div, ← add_mul, mul_div_cancel_left₀ _ hθ]
  obtain ⟨W, hW, hWa⟩ := exists_witt_hf hsym 2 fun U hU =>
    su_isotropic hr hq (fun x => by rw [hτσ, hσr]) hsym U hU
  obtain ⟨e, f', he, hfi, hd⟩ := exists_hyp_family hσσ hBu hε hσε hsym hdiag W hW
  have hmem : ∀ {w : ℕ} (e : Fin w → Fin a → K) (he : IsoFam τ B e)
      (S : Matrix (Fin w) (Fin w) K), IsSkew τ 1 S → radX τ B e he S ∈ T := fun e he S hS => by
    rw [← SetLike.mem_coe, hT]
    exact ⟨det_radX he S, radX_isometry_mat hε hsym he hS⟩
  obtain ⟨hw1, hw2⟩ := pairs_bounds ha (w := finrank K W) (by omega)
  exact nonalt_of_family hK hf1 hε hσε hσσ hsym he hfi hd T (fun S hS _ => hmem e he S hS)
    (fun S hS _ => hmem f' hfi S hS) hw1 hw2

end GroupIso.Deg2.R2b
