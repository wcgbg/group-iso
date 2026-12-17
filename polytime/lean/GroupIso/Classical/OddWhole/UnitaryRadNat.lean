import GroupIso.Classical.OddWhole.UnitaryRadBlk
import GroupIso.Classical.OddWhole.UnitaryRadProps

/-!
# `family:odd-whole-hom`, special unitary factors: the radical for natural modules

The center property and the odd property (`RadCenterProp`, `RadOddProp`, `UnitaryRadProps.lean`)
for the modules `V^{[r₁]} ⊗ V^{[r₂]}` and `V^{[r]}` (no dual factor), namespace
`GroupIso.Classical.P6Unit`. The modules with dual factors reduce to these through the form
(`UnitaryRadical.lean`).

* `radCenter_pair_nat`, `radCenter_vec_nat` (`family:odd-whole-hom`): on the center
  `u(0, B)` of the radical, a cocycle vanishing on the Levi takes values fixed by the central
  element `ℓ(-I)` (blocks joining `Z` with `E ⊕ E^∨` vanish, `p` odd); its blocks
  `(E^∨, E^∨)`, `(E^∨, E)`, `(E, E^∨)`, `(Z, Z)` are additive equivariant maps from the
  antihermitian matrices to targets with a dual factor or to trivial targets, hence zero; and its
  block `(E, E)` is `κ B^{[r₁]}`, only when `r₂ ≡ r₁ + f`, the coboundary of `κ` times the
  identity in the block `(E^∨, E)` (the first-half projector).
* `radOdd_pair_nat`, `radOdd_vec_nat` (`family:odd-whole-hom`): a cocycle vanishing on the
  Levi and on the center is, on `u(X, 0)`, the coboundary of a matrix `D` supported on the block
  `(Z, Z)` (respectively a vector `v₀` supported on `Z`): the commuting identities with the center
  force the blocks `(E^∨, E^∨)`, `(E^∨, Z)`, `(Z, E^∨)` to zero; the blocks `(E^∨, E)`, `(E, E^∨)`,
  `(Z, Z)` are additive and even under `ℓ(-I)`, hence zero; natural intertwiner matching gives
  `X^{[r₁]} D` and `P (X^{[r₂]})ᵀ` in the blocks `(E, Z)`, `(Z, E)`; comparing the two
  multiplication orders gives `P = D`, and the additive remainder of the block `(E, E)` is even,
  hence zero.
-/

namespace GroupIso.Classical.P6Unit

open Matrix GroupIso.Classical

variable {K : Type} [Field K] {m k : ℕ}

/-! ## Small facts -/

section Small

theorem slG_le_detK0 (σ : K ≃+* K) : slG K m ≤ detK0 m σ := fun A hA => by
  have h1 : (A : Matrix (Fin m) (Fin m) K).det = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.1 hA)
    simpa using this
  show σ (A : Matrix (Fin m) (Fin m) K).det = (A : Matrix (Fin m) (Fin m) K).det
  rw [h1, map_one]

theorem neg_one_mem_detK0 (σ : K ≃+* K) : (-1 : GL (Fin m) K) ∈ detK0 m σ := by
  show σ ((-1 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det =
    ((-1 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det
  simp [Matrix.det_neg]

theorem eq_zero_of_eq_neg' {M : Type*} [AddCommGroup M] [Module K M] (h2 : (2 : K) ≠ 0) {x : M}
    (h : x = -x) : x = 0 := by
  have : (2 : K) • x = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel x
  exact (smul_eq_zero.1 this).resolve_left h2

theorem cT_neg_one (σ : K ≃+* K) : cT σ (-1 : Matrix (Fin m) (Fin m) K) = -1 := by
  rw [cT_neg, cT_one]

theorem coe_neg_one_GL : ((-1 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = -1 := by
  simp

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem map_frob_neg_one (r : ℕ) :
    (-1 : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r) = -1 := by
  rw [Matrix.map_neg _ (fun a => map_neg _ a), Matrix.map_one _ (map_zero _) (map_one _)]

theorem tdI_eps (r : ℕ) (σ : K ≃+* K) :
    ((tdI p r false (leviHom (k := k) σ (-1 : GL (Fin m) K)) : GL (Idx m k) K) :
        Matrix (Idx m k) (Idx m k) K) = blk3 (-1) 0 0 0 1 0 0 0 (-1) := by
  rw [tdI_levi, inv_neg, inv_one, coe_neg_one_GL, cT_neg_one, map_frob_neg_one]

theorem map_smul_one_frob (r : ℕ) (c : K) :
    (c • (1 : Matrix (Fin m) (Fin m) K)).map (iterateFrobenius K p r) =
      iterateFrobenius K p r c • (1 : Matrix (Fin m) (Fin m) K) := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- `(cT σ (A⁻¹))^{[r]} = ((A^{[r+f]})⁻¹)ᵀ`, `σ = Frob^f`. -/
theorem cT_inv_map {f : ℕ} (σ : K ≃+* K) (hf : ∀ x, σ x = iterateFrobenius K p f x) (r : ℕ)
    (A : GL (Fin m) K) :
    (cT σ ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).map (iterateFrobenius K p r) =
      ((glTwistF (K := K) (F := K) p m (r + f) A)⁻¹)ᵀ := by
  have hinv : (glTwistF (K := K) (F := K) p m (r + f) A)⁻¹ =
      glTwistF (K := K) (F := K) p m (r + f) A⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [hinv, glTwistF_self]
  ext i j
  simp only [Matrix.map_apply, cT_apply, Matrix.transpose_apply, hf]
  rw [iterateFrobenius_comp_apply, add_comm]

/-- `(cT σ (A⁻¹))^{[r]} (A^{[r+f]})ᵀ = 1`. -/
theorem cT_inv_map_mul {f : ℕ} (σ : K ≃+* K) (hf : ∀ x, σ x = iterateFrobenius K p f x) (r : ℕ)
    (A : GL (Fin m) K) :
    (cT σ ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).map (iterateFrobenius K p r) *
      ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p (r + f)))ᵀ = 1 := by
  rw [cT_inv_map σ hf, glTwistF_self, ← Matrix.transpose_mul]
  have : (A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p (r + f)) =
      glTwistF (K := K) (F := K) p m (r + f) A := (glTwistF_self _ _ _).symm
  rw [this, glTwistF_mul_inv, Matrix.transpose_one]

end Small

/-! ## The center -/

section Center

variable [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fintype K] in
theorem two_ne_zero_of_odd (hp : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K p] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h')

/-- **The center property for `V^{[r₁]} ⊗ V^{[r₂]}`** (`family:odd-whole-hom`). -/
theorem radCenter_pair_nat (hp : p ≠ 2) (hm : 6 ≤ m) (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K p f x)
    (HZ : Matrix (Fin k) (Fin k) K) (r₁ r₂ : ℕ) :
    RadCenterProp (m := m) (pairRepI p r₁ false r₂ false) σ HZ := by
  intro c hc hL
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hp
  set ρ := pairRepI (ι := Idx m k) (K := K) p r₁ false r₂ false with hρdef
  have hρ : ∀ g Y, ρ g Y = ((tdI p r₁ false g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) *
      Y * ((tdI p r₂ false g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K)ᵀ :=
    fun _ _ => rfl
  -- the actions, block by block
  have hC : ∀ (B : Matrix (Fin m) (Fin m) K) Y, ρ (centerGL B) Y =
      blk3 1 0 (B.map (iterateFrobenius K p r₁)) 0 1 0 0 0 1 * Y *
        (blk3 1 0 (B.map (iterateFrobenius K p r₂)) 0 1 0 0 0 1)ᵀ := by
    intro B Y
    rw [hρ, tdI_center, tdI_center]
  have hLv : ∀ (A : GL (Fin m) K) Y, ρ (leviHom σ A) Y =
      blk3 ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r₁)) 0 0 0 1 0 0 0
          ((cT σ ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).map
            (iterateFrobenius K p r₁)) * Y *
        (blk3 ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r₂)) 0 0 0 1 0 0 0
          ((cT σ ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).map
            (iterateFrobenius K p r₂)))ᵀ := by
    intro A Y
    rw [hρ, tdI_levi, tdI_levi]
  set γ : Matrix (Fin m) (Fin m) K → Matrix (Idx m k) (Idx m k) K := fun B => c (centerGL B)
    with hγdef
  have hadd : ∀ B B', cT σ B = -B → cT σ B' = -B' → γ (B + B') = γ B + ρ (centerGL B) (γ B') :=
    fun B B' hB hB' => coc_center_add hc hB hB'
  have hlevi : ∀ A ∈ detK0 m σ, ∀ B, cT σ B = -B →
      γ ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K)) =
        ρ (leviHom σ A) (γ B) :=
    fun A hA B hB => coc_center_levi hc hL hA hB
  have hsl : ∀ A ∈ slG K m, A ∈ detK0 m σ := fun A hA => slG_le_detK0 σ hA
  -- blocks joining `Z` with `E ⊕ E^∨` vanish (the central sign)
  have heps : ∀ B, cT σ B = -B → γ B = blk3 (-1) 0 0 0 1 0 0 0 (-1) * γ B *
      (blk3 (-1) 0 0 0 1 0 0 0 (-1))ᵀ := by
    intro B hB
    have := hlevi (-1) (neg_one_mem_detK0 σ) B hB
    rw [coe_neg_one_GL, cT_neg_one, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg,
      Matrix.mul_one, neg_neg] at this
    rw [hρ, tdI_eps, tdI_eps] at this
    exact this
  have hEZ : ∀ B, cT σ B = -B → bEZ (γ B) = 0 := fun B hB => eq_zero_of_eq_neg' h2 (by
    conv_lhs => rw [heps B hB, levi_sandwich]
    simp)
  have hZE : ∀ B, cT σ B = -B → bZE (γ B) = 0 := fun B hB => eq_zero_of_eq_neg' h2 (by
    conv_lhs => rw [heps B hB, levi_sandwich]
    simp)
  have hFZ : ∀ B, cT σ B = -B → bFZ (γ B) = 0 := fun B hB => eq_zero_of_eq_neg' h2 (by
    conv_lhs => rw [heps B hB, levi_sandwich]
    simp)
  have hZF : ∀ B, cT σ B = -B → bZF (γ B) = 0 := fun B hB => eq_zero_of_eq_neg' h2 (by
    conv_lhs => rw [heps B hB, levi_sandwich]
    simp)
  -- the block `(E^∨, E^∨)`: both factors dual
  have hFF : ∀ B, cT σ B = -B → bFF (γ B) = 0 := by
    refine antiherm_dual_zero hm σ hσ hσ1 h2 hf (r₁ + f) (r₂ + f) _ _
      (Or.inr (Or.inr ⟨rfl, rfl⟩)) (fun B => bFF (γ B)) (fun B B' hB hB' => ?_)
      (fun A hA B hB => ?_)
    · rw [hadd B B' hB hB', bFF_add, hC, center_sandwich, bFF_blk3]
    · rw [hlevi A (hsl A hA) B hB, hLv, levi_sandwich, bFF_blk3, cT_inv_map σ hf,
        cT_inv_map σ hf]
  -- the blocks `(E^∨, E)` and `(E, E^∨)`: one dual factor
  have hFE : ∀ B, cT σ B = -B → bFE (γ B) = 0 := by
    refine antiherm_dual_zero hm σ hσ hσ1 h2 hf (r₁ + f) r₂ _ _
      (Or.inl ⟨rfl, rfl⟩) (fun B => bFE (γ B)) (fun B B' hB hB' => ?_)
      (fun A hA B hB => ?_)
    · rw [hadd B B' hB hB', bFE_add, hC, center_sandwich, bFE_blk3, hFF B' hB', Matrix.zero_mul,
        add_zero]
    · rw [hlevi A (hsl A hA) B hB, hLv, levi_sandwich, bFE_blk3, cT_inv_map σ hf]
      simp only [glTwistF_self]
  have hEF : ∀ B, cT σ B = -B → bEF (γ B) = 0 := by
    refine antiherm_dual_zero hm σ hσ hσ1 h2 hf r₁ (r₂ + f) _ _
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun B => bEF (γ B)) (fun B B' hB hB' => ?_)
      (fun A hA B hB => ?_)
    · rw [hadd B B' hB hB', bEF_add, hC, center_sandwich, bEF_blk3, hFF B' hB', Matrix.mul_zero,
        add_zero]
    · rw [hlevi A (hsl A hA) B hB, hLv, levi_sandwich, bEF_blk3, cT_inv_map σ hf]
      simp only [glTwistF_self]
  -- the block `(Z, Z)`: trivial
  have hZZ : ∀ B, cT σ B = -B → bZZ (γ B) = 0 := by
    intro B hB
    ext i j
    refine antiherm_triv_zero (by omega) σ hσ hσ1 h2 hf (fun B => bZZ (γ B) i j)
      (fun B B' hB hB' => ?_) (fun A hA B hB => ?_) B hB
    · show bZZ (γ (B + B')) i j = bZZ (γ B) i j + bZZ (γ B') i j
      rw [hadd B B' hB hB', bZZ_add, hC, center_sandwich, bZZ_blk3]
      rfl
    · show bZZ (γ _) i j = bZZ (γ B) i j
      rw [hlevi A (hsl A hA) B hB, hLv, levi_sandwich, bZZ_blk3]
  -- the block `(E, E)`: the matching calculation
  obtain ⟨κ, hκ, hκf⟩ := antiherm_nat hm σ hσ hσ1 h2 hf r₁ r₂ (fun B => bEE (γ B))
    (fun B B' hB hB' => by
      show bEE (γ (B + B')) = bEE (γ B) + bEE (γ B')
      rw [hadd B B' hB hB', bEE_add, hC, center_sandwich, bEE_blk3, hFE B' hB', hEF B' hB',
        hFF B' hB']
      simp)
    (fun A hA B hB => by
      show bEE (γ _) = _
      rw [hlevi A (hsl A hA) B hB, hLv, levi_sandwich, bEE_blk3])
  refine ⟨blk3 0 0 0 0 0 0 (κ • 1) 0 0, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    rw [hLv, levi_sandwich]
    simp only [bEE_blk3, bEZ_blk3, bEF_blk3, bZE_blk3, bZZ_blk3, bZF_blk3, bFE_blk3, bFZ_blk3,
      bFF_blk3, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
    congr 1
    by_cases h0 : κ = 0
    · simp [h0]
    · have hA' : (A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r₂) =
          (A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p (r₁ + f)) := by
        ext i j
        exact hκf h0 _
      rw [hA', cT_inv_map_mul σ hf]
  · rintro g ⟨B, hB, hg⟩
    have hgB : g = centerGL B := Units.ext hg
    subst hgB
    rw [hC, center_sandwich]
    simp only [bEE_blk3, bEZ_blk3, bEF_blk3, bZE_blk3, bZZ_blk3, bZF_blk3, bFE_blk3, bFZ_blk3,
      bFF_blk3, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul,
      Matrix.mul_one, blk3_sub, sub_zero, sub_self]
    show γ B = _
    rw [eq_blk3 (γ B), hκ B hB, hEZ B hB, hEF B hB, hZE B hB, hZZ B hB, hZF B hB, hFE B hB,
      hFZ B hB, hFF B hB]

/-- **The center property for `V^{[r]}`** (`family:odd-whole-hom`): the cocycle vanishes on
the center. -/
theorem radCenter_vec_nat (hp : p ≠ 2) (hm : 4 ≤ m) (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K p f x)
    (HZ : Matrix (Fin k) (Fin k) K) (r : ℕ) :
    RadCenterProp (m := m) (vecRepI p r false) σ HZ := by
  intro c hc hL
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hp
  set ρ := vecRepI (ι := Idx m k) (K := K) p r false with hρdef
  have hρ : ∀ g v, ρ g v =
      ((tdI p r false g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) *ᵥ v :=
    fun _ _ => rfl
  set γ : Matrix (Fin m) (Fin m) K → (Idx m k → K) := fun B => c (centerGL B) with hγdef
  have hadd : ∀ B B', cT σ B = -B → cT σ B' = -B' → γ (B + B') = γ B + ρ (centerGL B) (γ B') :=
    fun B B' hB hB' => coc_center_add hc hB hB'
  have hlevi : ∀ A ∈ detK0 m σ, ∀ B, cT σ B = -B →
      γ ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K)) =
        ρ (leviHom σ A) (γ B) :=
    fun A hA B hB => coc_center_levi hc hL hA hB
  have heps : ∀ B, cT σ B = -B → γ B = blk3 (-1) 0 0 0 1 0 0 0 (-1) *ᵥ γ B := by
    intro B hB
    have := hlevi (-1) (neg_one_mem_detK0 σ) B hB
    rw [coe_neg_one_GL, cT_neg_one, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg,
      Matrix.mul_one, neg_neg] at this
    rw [hρ, tdI_eps] at this
    exact this
  have hE : ∀ B, cT σ B = -B → vE (γ B) = 0 := fun B hB => eq_zero_of_eq_neg' h2 (by
    conv_lhs => rw [heps B hB, levi_mulVec]
    simp [Matrix.neg_mulVec])
  have hF : ∀ B, cT σ B = -B → vF (γ B) = 0 := fun B hB => eq_zero_of_eq_neg' h2 (by
    conv_lhs => rw [heps B hB, levi_mulVec]
    simp [Matrix.neg_mulVec])
  have hZ : ∀ B, cT σ B = -B → vZ (γ B) = 0 := by
    intro B hB
    funext z
    refine antiherm_triv_zero hm σ hσ hσ1 h2 hf (fun B => vZ (γ B) z)
      (fun B B' hB hB' => ?_) (fun A hA B hB => ?_) B hB
    · show vZ (γ (B + B')) z = vZ (γ B) z + vZ (γ B') z
      rw [hadd B B' hB hB', hρ, tdI_center, center_mulVec]
      rfl
    · show vZ (γ _) z = vZ (γ B) z
      rw [hlevi A (slG_le_detK0 σ hA) B hB, hρ, tdI_levi, levi_mulVec]
      rfl
  refine ⟨0, fun g _ => map_zero _, ?_⟩
  rintro g ⟨B, hB, hg⟩
  have hgB : g = centerGL B := Units.ext hg
  subst hgB
  rw [map_zero, sub_zero]
  show γ B = 0
  rw [eq_vec3 (γ B), hE B hB, hZ B hB, hF B hB]
  ext x
  rcases x with (x | x) | x <;> rfl

end Center

/-! ## The elements `u(X, 0)` -/

section Odd

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The matrix whose column `b` is `v` and whose other columns vanish. -/
def colMat (b : Fin k) (v : Fin m → K) : Matrix (Fin m) (Fin k) K :=
  fun i j => if j = b then v i else 0

omit [Fact p.Prime] [CharP K p] in
theorem mul_colMat (A : Matrix (Fin m) (Fin m) K) (b : Fin k) (v : Fin m → K) :
    A * colMat b v = colMat b (A *ᵥ v) := by
  ext i j
  by_cases h : j = b <;> simp [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, h]

omit [Fact p.Prime] [CharP K p] in
theorem colMat_add (b : Fin k) (v w : Fin m → K) :
    (colMat b (v + w) : Matrix (Fin m) (Fin k) K) = colMat b v + colMat b w := by
  ext i j
  by_cases h : j = b <;> simp [colMat, h]

omit [Fact p.Prime] [CharP K p] in
theorem eq_sum_colMat (X : Matrix (Fin m) (Fin k) K) : X = ∑ b, colMat b (fun i => X i b) := by
  ext i j
  simp [colMat, Matrix.sum_apply]

omit [Fact p.Prime] [CharP K p] in
/-- An additive function on a vector space with `φ (-x) = φ x` vanishes (`2 ≠ 0`). -/
theorem add_even_zero (h2 : (2 : K) ≠ 0) {α M : Type*} [AddCommGroup α] [AddCommGroup M]
    [Module K M] (φ : α → M) (hadd : ∀ x y, φ (x + y) = φ x + φ y) (heven : ∀ x, φ (-x) = φ x) :
    ∀ x, φ x = 0 := by
  intro x
  have h0 : φ 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact add_eq_left.1 this.symm
  have h1 := hadd x (-x)
  rw [add_neg_cancel, h0, heven] at h1
  exact eq_zero_of_eq_neg' h2 (eq_neg_of_add_eq_zero_left h1.symm)

variable [Fintype K]

/-- **Natural intertwiner matching for `Hom_K(Z, E)`** (`family:odd-whole-hom`). An additive map
`φ : Mat(m × k) → Mat(m × k')` with `φ(A X) = A^{[r]} φ(X)` for `A ∈ SL_m(K)` (`m ≥ 4`) is
`X ↦ X^{[r]} D`. -/
theorem mat_col_nat (hm : 4 ≤ m) {k' : ℕ} (r : ℕ)
    (φ : Matrix (Fin m) (Fin k) K → Matrix (Fin m) (Fin k') K)
    (hadd : ∀ X X', φ (X + X') = φ X + φ X')
    (heq : ∀ A ∈ slG K m, ∀ X, φ ((A : Matrix (Fin m) (Fin m) K) * X) =
      (A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r) * φ X) :
    ∃ D : Matrix (Fin k) (Fin k') K, ∀ X, φ X = X.map (iterateFrobenius K p r) * D := by
  have hcol : ∀ (b : Fin k) (a : Fin k'), ∃ κ : K, ∀ v, (fun i => φ (colMat b v) i a) =
      κ • fun i => iterateFrobenius K p r (v i) := by
    intro b a
    refine vec_nat hm r (fun v i => φ (colMat b v) i a) (fun v w => ?_) (fun A hA v => ?_)
    · funext i
      simp [colMat_add, hadd]
    · funext i
      rw [← mul_colMat, heq A hA]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  choose κ hκ using hcol
  refine ⟨fun b a => κ b a, fun X => ?_⟩
  have h0 : φ 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact add_eq_left.1 this.symm
  have hsum : ∀ s : Finset (Fin k), φ (∑ b ∈ s, colMat b (fun i => X i b)) =
      ∑ b ∈ s, φ (colMat b (fun i => X i b)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert b s hb ih => rw [Finset.sum_insert hb, hadd, ih, Finset.sum_insert hb]
  conv_lhs => rw [eq_sum_colMat X]
  rw [hsum]
  ext i a
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := congrFun (hκ b a (fun i => X i b)) i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [this, mul_comm]
  rfl

/-- **The odd property for `V^{[r₁]} ⊗ V^{[r₂]}`** (`family:odd-whole-hom`). -/
theorem radOdd_pair_nat (hp : p ≠ 2) (hm : 4 ≤ m) (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) (HZ : Matrix (Fin k) (Fin k) K) (hHZ : cT σ HZ = HZ)
    (hdet : IsUnit HZ.det) (r₁ r₂ : ℕ) :
    RadOddProp (m := m) (pairRepI p r₁ false r₂ false) σ HZ := by
  intro c hc hL hC0
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hp
  set ρ := pairRepI (ι := Idx m k) (K := K) p r₁ false r₂ false with hρdef
  have hρ : ∀ g Y, ρ g Y = ((tdI p r₁ false g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) *
      Y * ((tdI p r₂ false g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K)ᵀ :=
    fun _ _ => rfl
  have hC : ∀ (B : Matrix (Fin m) (Fin m) K) Y, ρ (centerGL B) Y =
      blk3 1 0 (B.map (iterateFrobenius K p r₁)) 0 1 0 0 0 1 * Y *
        (blk3 1 0 (B.map (iterateFrobenius K p r₂)) 0 1 0 0 0 1)ᵀ := by
    intro B Y
    rw [hρ, tdI_center, tdI_center]
  have hLv : ∀ (A : GL (Fin m) K) Y, ρ (leviHom σ A) Y =
      blk3 ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r₁)) 0 0 0 1 0 0 0
          ((cT σ ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).map
            (iterateFrobenius K p r₁)) * Y *
        (blk3 ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r₂)) 0 0 0 1 0 0 0
          ((cT σ ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).map
            (iterateFrobenius K p r₂)))ᵀ := by
    intro A Y
    rw [hρ, tdI_levi, tdI_levi]
  have hR : ∀ (X : Matrix (Fin m) (Fin k) K) Y, ρ (radGL σ h2 HZ X 0) Y =
      blk3 1 (X.map (iterateFrobenius K p r₁))
          ((0 - (2 : K)⁻¹ • (X * HZ⁻¹ * cT σ X)).map (iterateFrobenius K p r₁)) 0 1
          ((-(HZ⁻¹ * cT σ X)).map (iterateFrobenius K p r₁)) 0 0 1 * Y *
        (blk3 1 (X.map (iterateFrobenius K p r₂))
          ((0 - (2 : K)⁻¹ • (X * HZ⁻¹ * cT σ X)).map (iterateFrobenius K p r₂)) 0 1
          ((-(HZ⁻¹ * cT σ X)).map (iterateFrobenius K p r₂)) 0 0 1)ᵀ := by
    intro X Y
    rw [hρ, tdI_rad, tdI_rad]
  set δ : Matrix (Fin m) (Fin k) K → Matrix (Idx m k) (Idx m k) K :=
    fun X => c (radGL σ h2 HZ X 0) with hδdef
  have hadd : ∀ X X', δ (X + X') = δ X + ρ (radGL σ h2 HZ X 0) (δ X') :=
    fun X X' => coc_rad_add hσ hHZ hdet h2 hc hC0 X X'
  have hcen : ∀ X B, cT σ B = -B → ρ (centerGL B) (δ X) = δ X :=
    fun X B hB => coc_rad_center h2 hc hC0 X hB
  have hlevi : ∀ A ∈ detK0 m σ, ∀ X, δ ((A : Matrix (Fin m) (Fin m) K) * X) =
      ρ (leviHom σ A) (δ X) := fun A hA X => coc_rad_levi h2 hc hL hA X
  have hsl : ∀ A ∈ slG K m, A ∈ detK0 m σ := fun A hA => slG_le_detK0 σ hA
  have heps : ∀ X, δ (-X) = blk3 (-1) 0 0 0 1 0 0 0 (-1) * δ X *
      (blk3 (-1) 0 0 0 1 0 0 0 (-1))ᵀ := by
    intro X
    have := hlevi (-1) (neg_one_mem_detK0 σ) X
    rw [coe_neg_one_GL, Matrix.neg_mul, Matrix.one_mul] at this
    rw [hρ, tdI_eps, tdI_eps] at this
    exact this
  -- the commuting identities with the center
  obtain ⟨ι, hι0, hσι⟩ := exists_skew σ hσ hσ1
  have hιB : cT σ (ι • (1 : Matrix (Fin m) (Fin m) K)) = -(ι • 1) := by
    rw [cT_smul, cT_one, hσι, neg_smul]
  have hι : ∀ r, iterateFrobenius K p r ι ≠ 0 := fun r => (map_ne_zero _).2 hι0
  have hcι : ∀ X, blk3 1 0 (iterateFrobenius K p r₁ ι • 1) 0 1 0 0 0 1 * δ X *
      (blk3 1 0 (iterateFrobenius K p r₂ ι • 1) 0 1 0 0 0 1)ᵀ = δ X := by
    intro X
    rw [← map_smul_one_frob, ← map_smul_one_frob, ← hC]
    exact hcen X _ hιB
  have hFF : ∀ X, bFF (δ X) = 0 := by
    intro X
    have := congrArg bEF (hcι X)
    rw [center_sandwich, bEF_blk3, Matrix.smul_mul, Matrix.one_mul, add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_left (hι _)
  have hFZ : ∀ X, bFZ (δ X) = 0 := by
    intro X
    have := congrArg bEZ (hcι X)
    rw [center_sandwich, bEZ_blk3, Matrix.smul_mul, Matrix.one_mul, add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_left (hι _)
  have hZF : ∀ X, bZF (δ X) = 0 := by
    intro X
    have := congrArg bZE (hcι X)
    rw [center_sandwich, bZE_blk3, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      Matrix.mul_one, add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_left (hι _)
  have hrad : ∀ X X', ρ (radGL σ h2 HZ X 0) (δ X') = _ := fun X X' => by
    rw [hR, rad_sandwich _ _ _ _ _ _ _ (hFF X') (hFZ X') (hZF X')]
  -- the blocks `(E^∨, E)`, `(E, E^∨)`, `(Z, Z)`: additive and even
  have hFE : ∀ X, bFE (δ X) = 0 := add_even_zero h2 (fun X => bFE (δ X))
    (fun X X' => by rw [hadd, bFE_add, hrad, bFE_blk3])
    (fun X => by rw [heps, levi_sandwich, bFE_blk3]; simp)
  have hEF : ∀ X, bEF (δ X) = 0 := add_even_zero h2 (fun X => bEF (δ X))
    (fun X X' => by rw [hadd, bEF_add, hrad, bEF_blk3])
    (fun X => by rw [heps, levi_sandwich, bEF_blk3]; simp)
  have hZZ : ∀ X, bZZ (δ X) = 0 := add_even_zero h2 (fun X => bZZ (δ X))
    (fun X X' => by rw [hadd, bZZ_add, hrad, bZZ_blk3])
    (fun X => by rw [heps, levi_sandwich, bZZ_blk3])
  -- natural intertwiner matching in the blocks `(E, Z)` and `(Z, E)`
  obtain ⟨D, hD⟩ := mat_col_nat (p := p) hm r₁ (fun X => bEZ (δ X))
    (fun X X' => by
      show bEZ (δ (X + X')) = bEZ (δ X) + bEZ (δ X')
      rw [hadd, bEZ_add, hrad, bEZ_blk3, hZZ, hEF]
      simp)
    (fun A hA X => by
      show bEZ (δ _) = _
      rw [hlevi A (hsl A hA), hLv, levi_sandwich, bEZ_blk3])
  obtain ⟨P, hP⟩ := mat_col_nat (p := p) hm r₂ (fun X => (bZE (δ X))ᵀ)
    (fun X X' => by
      show (bZE (δ (X + X')))ᵀ = (bZE (δ X))ᵀ + (bZE (δ X'))ᵀ
      rw [hadd, bZE_add, hrad, bZE_blk3, hZZ, hFE]
      simp)
    (fun A hA X => by
      show (bZE (δ _))ᵀ = _
      rw [hlevi A (hsl A hA), hLv, levi_sandwich, bZE_blk3, Matrix.transpose_mul,
        Matrix.transpose_transpose])
  have hZE : ∀ X, bZE (δ X) = Pᵀ * (X.map (iterateFrobenius K p r₂))ᵀ := by
    intro X
    have := congrArg Matrix.transpose (hP X)
    rw [Matrix.transpose_transpose, Matrix.transpose_mul] at this
    exact this
  -- the block `(E, E)`
  have hEE : ∀ X X', bEE (δ (X + X')) = bEE (δ X) + bEE (δ X') +
      X.map (iterateFrobenius K p r₁) * (Pᵀ * (X'.map (iterateFrobenius K p r₂))ᵀ) +
      X'.map (iterateFrobenius K p r₁) * D * (X.map (iterateFrobenius K p r₂))ᵀ := by
    intro X X'
    rw [hadd, bEE_add, hrad, bEE_blk3, hZE, hD, hFE, hZZ, hEF]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul]
    abel
  -- comparing the two multiplication orders
  have hPD : Pᵀ = D := by
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin m, i ≠ j :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h⟩
    ext a b
    have hs : ∀ (x : Fin m) (y : Fin k) (r : ℕ),
        (Matrix.single x y (1 : K)).map (iterateFrobenius K p r) = Matrix.single x y 1 := by
      intro x y r
      ext u v
      simp only [Matrix.map_apply, Matrix.single_apply]
      split_ifs <;> simp
    have e1 := hEE (Matrix.single i a 1) (Matrix.single j b 1)
    have e2 := hEE (Matrix.single j b 1) (Matrix.single i a 1)
    rw [add_comm (Matrix.single j b (1 : K)), add_comm (bEE (δ (Matrix.single j b 1)))] at e2
    rw [e1] at e2
    have e3 := congrFun (congrFun e2 i) j
    simp only [hs, Matrix.transpose_single, ← Matrix.mul_assoc, Matrix.single_mul_mul_single,
      Matrix.add_apply, Matrix.single_apply] at e3
    simpa [hij, Ne.symm hij] using e3
  -- the additive remainder of the block `(E, E)` is even
  have hq : ∀ X, bEE (δ X) = X.map (iterateFrobenius K p r₁) * D *
      (X.map (iterateFrobenius K p r₂))ᵀ := by
    intro X
    have := add_even_zero h2 (fun X => bEE (δ X) - X.map (iterateFrobenius K p r₁) * D *
        (X.map (iterateFrobenius K p r₂))ᵀ)
      (fun X X' => by
        show bEE (δ (X + X')) - (X + X').map (iterateFrobenius K p r₁) * D *
            ((X + X').map (iterateFrobenius K p r₂))ᵀ = _ - _ + (_ - _)
        rw [hEE, hPD, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _),
          Matrix.transpose_add]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel)
      (fun X => by
        show bEE (δ (-X)) - (-X).map (iterateFrobenius K p r₁) * D *
            ((-X).map (iterateFrobenius K p r₂))ᵀ = _
        rw [heps, levi_sandwich, bEE_blk3, Matrix.map_neg _ (fun a => map_neg _ a),
          Matrix.map_neg _ (fun a => map_neg _ a)]
        simp) X
    exact sub_eq_zero.1 this
  -- the coboundary of `D` supported on `(Z, Z)`
  refine ⟨blk3 0 0 0 0 D 0 0 0 0, ?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    rw [hLv, levi_sandwich]
    simp
  · rintro g ⟨B, hB, hg⟩
    have hgB : g = centerGL B := Units.ext hg
    subst hgB
    rw [hC, center_sandwich]
    simp
  · rintro g ⟨X, hg⟩
    have hgX : g = radGL σ h2 HZ X 0 := Units.ext hg
    subst hgX
    rw [hR, rad_sandwich _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
    show δ X = _
    rw [eq_blk3 (δ X), hq, hD, hZE, hPD, hFE, hEF, hZZ, hFF, hFZ, hZF]
    simp only [bEE_blk3, bEZ_blk3, bEF_blk3, bZE_blk3, bZZ_blk3, bFE_blk3, blk3_sub]
    refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_assoc]

/-- **The odd property for `V^{[r]}`** (`family:odd-whole-hom`: "For a natural coefficient the same
equations leave `X^{[i]} v₀`, the coboundary of a vector `v₀ ∈ Z^{[i]}`"). -/
theorem radOdd_vec_nat (hp : p ≠ 2) (hm : 4 ≤ m) (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) (HZ : Matrix (Fin k) (Fin k) K) (hHZ : cT σ HZ = HZ)
    (hdet : IsUnit HZ.det) (r : ℕ) :
    RadOddProp (m := m) (vecRepI p r false) σ HZ := by
  intro c hc hL hC0
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hp
  set ρ := vecRepI (ι := Idx m k) (K := K) p r false with hρdef
  have hρ : ∀ g v, ρ g v =
      ((tdI p r false g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) *ᵥ v :=
    fun _ _ => rfl
  set δ : Matrix (Fin m) (Fin k) K → (Idx m k → K) :=
    fun X => c (radGL σ h2 HZ X 0) with hδdef
  have hadd : ∀ X X', δ (X + X') = δ X + ρ (radGL σ h2 HZ X 0) (δ X') :=
    fun X X' => coc_rad_add hσ hHZ hdet h2 hc hC0 X X'
  have hcen : ∀ X B, cT σ B = -B → ρ (centerGL B) (δ X) = δ X :=
    fun X B hB => coc_rad_center h2 hc hC0 X hB
  have hlevi : ∀ A ∈ detK0 m σ, ∀ X, δ ((A : Matrix (Fin m) (Fin m) K) * X) =
      ρ (leviHom σ A) (δ X) := fun A hA X => coc_rad_levi h2 hc hL hA X
  have heps : ∀ X, δ (-X) = blk3 (-1) 0 0 0 1 0 0 0 (-1) *ᵥ δ X := by
    intro X
    have := hlevi (-1) (neg_one_mem_detK0 σ) X
    rw [coe_neg_one_GL, Matrix.neg_mul, Matrix.one_mul] at this
    rw [hρ, tdI_eps] at this
    exact this
  obtain ⟨ι, hι0, hσι⟩ := exists_skew σ hσ hσ1
  have hιB : cT σ (ι • (1 : Matrix (Fin m) (Fin m) K)) = -(ι • 1) := by
    rw [cT_smul, cT_one, hσι, neg_smul]
  have hF : ∀ X, vF (δ X) = 0 := by
    intro X
    have := congrArg vE (hcen X _ hιB)
    rw [hρ, tdI_center, center_mulVec, vE_elim, map_smul_one_frob, Matrix.smul_mulVec,
      Matrix.one_mulVec, add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_left ((map_ne_zero _).2 hι0)
  have hrad : ∀ X X', ρ (radGL σ h2 HZ X 0) (δ X') = _ := fun X X' => by
    rw [hρ, tdI_rad, rad_mulVec]
  have hZ : ∀ X, vZ (δ X) = 0 := add_even_zero h2 (fun X => vZ (δ X))
    (fun X X' => by
      show vZ (δ (X + X')) = vZ (δ X) + vZ (δ X')
      rw [hadd, hrad, hF]
      simp
      rfl)
    (fun X => by
      show vZ (δ (-X)) = vZ (δ X)
      rw [heps, levi_mulVec]
      rfl)
  obtain ⟨D, hD⟩ := mat_col_nat (p := p) (k' := 1) hm r
    (fun X => Matrix.of fun i (_ : Fin 1) => vE (δ X) i)
    (fun X X' => by
      ext i u
      show vE (δ (X + X')) i = vE (δ X) i + vE (δ X') i
      rw [hadd, hrad, hZ, hF]
      simp
      rfl)
    (fun A hA X => by
      ext i u
      show vE (δ _) i = _
      rw [hlevi A (slG_le_detK0 σ hA), hρ, tdI_levi, levi_mulVec]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct])
  set d : Fin k → K := fun b => D b 0 with hd
  have hE : ∀ X, vE (δ X) = X.map (iterateFrobenius K p r) *ᵥ d := by
    intro X
    funext i
    have := congrFun (congrFun (hD X) i) 0
    simp only [Matrix.of_apply] at this
    rw [this]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hd]
  refine ⟨Sum.elim (Sum.elim 0 d) 0, ?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    rw [hρ, tdI_levi, levi_mulVec]
    simp
  · rintro g ⟨B, hB, hg⟩
    have hgB : g = centerGL B := Units.ext hg
    subst hgB
    rw [hρ, tdI_center, center_mulVec]
    simp
  · rintro g ⟨X, hg⟩
    have hgX : g = radGL σ h2 HZ X 0 := Units.ext hg
    subst hgX
    rw [hρ, tdI_rad, rad_mulVec]
    show δ X = _
    rw [eq_vec3 (δ X), hE, hZ, hF]
    ext x
    rcases x with (x | x) | x <;> simp

end Odd

end GroupIso.Classical.P6Unit
