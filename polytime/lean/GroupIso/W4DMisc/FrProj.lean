import GroupIso.W4DMisc.FrSub

/-!
# Transporting images of injections

`transport:frames` (proof of `transport:frames`): "For each `h ∈ H` carrying `im f` to `im g`,
there is a unique `a ∈ GL(E)` with `hf = ga`, because `f` and `g` are injective." Modulo a
subspace `W` with `A W = W`: `A (im F + W) = im G + W` exactly when `A F a⁻¹ ≡ G` modulo
`Hom(E, W)` for some invertible `a` (`map_im_eq_iff`).
-/

namespace GroupIso.W4DMisc

open Matrix

variable {K : Type*} [Field K] {n e : ℕ}

theorem mulVec_mem_of_homSub {W : Submodule K (Fin n → K)} {X : Matrix (Fin n) (Fin e) K}
    (hX : X ∈ homSub W e) (v : Fin e → K) : X *ᵥ v ∈ W := by
  have : X *ᵥ v = ∑ j, v j • fun r => X r j := by
    funext r; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [this]
  exact W.sum_mem fun j _ => W.smul_mem _ (hX j)

theorem range_le_sup_of {W : Submodule K (Fin n → K)} {X Y : Matrix (Fin n) (Fin e) K}
    (hXY : X - Y ∈ homSub W e) :
    LinearMap.range (Matrix.toLin' X) ≤ LinearMap.range (Matrix.toLin' Y) ⊔ W := by
  rintro _ ⟨v, rfl⟩
  have h := mulVec_mem_of_homSub hXY v
  rw [Matrix.sub_mulVec] at h
  refine Submodule.mem_sup.2 ⟨Y *ᵥ v, ⟨v, rfl⟩, X *ᵥ v - Y *ᵥ v, h, ?_⟩
  simp [Matrix.toLin'_apply]

theorem range_mul_le (X : Matrix (Fin n) (Fin e) K) (Y : Matrix (Fin e) (Fin e) K) :
    LinearMap.range (Matrix.toLin' (X * Y)) ≤ LinearMap.range (Matrix.toLin' X) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨Y *ᵥ v, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]⟩

/-- **Transporting images of injections modulo `W`.** -/
theorem map_im_eq_iff {W : Submodule K (Fin n → K)} (A : Matrix (Fin n) (Fin n) K)
    (hA : W.map (Matrix.toLin' A) = W) (hAinj : Function.Injective A.mulVec) (F G : Matrix (Fin n) (Fin e) K)
    (hF : ∀ v, F *ᵥ v ∈ W → v = 0) :
    (LinearMap.range (Matrix.toLin' F) ⊔ W).map (Matrix.toLin' A) =
        LinearMap.range (Matrix.toLin' G) ⊔ W ↔
      ∃ a : GL (Fin e) K, A * F * (a : Matrix (Fin e) (Fin e) K)⁻¹ - G ∈ homSub W e := by
  have hrangeAF : (LinearMap.range (Matrix.toLin' F)).map (Matrix.toLin' A) =
      LinearMap.range (Matrix.toLin' (A * F)) := by
    rw [← LinearMap.range_comp, ← Matrix.toLin'_mul]
  constructor
  · intro heq
    have hcol : ∀ j : Fin e, ∃ w : Fin e → K, (A * F) *ᵥ Pi.single j 1 - G *ᵥ w ∈ W := by
      intro j
      have hmem : (A * F) *ᵥ Pi.single j 1 ∈ LinearMap.range (Matrix.toLin' G) ⊔ W := by
        rw [← heq, Submodule.map_sup, hrangeAF]
        exact Submodule.mem_sup_left ⟨_, rfl⟩
      obtain ⟨y, ⟨w, rfl⟩, z, hz, hyz⟩ := Submodule.mem_sup.1 hmem
      refine ⟨w, ?_⟩
      rw [← hyz]
      simpa [Matrix.toLin'_apply] using hz
    choose w hw using hcol
    let a : Matrix (Fin e) (Fin e) K := Matrix.of fun i j => w j i
    have hKa : A * F - G * a ∈ homSub W e := by
      intro j
      have : (fun r => (A * F - G * a) r j) = (A * F) *ᵥ Pi.single j 1 - G *ᵥ w j := by
        funext r
        simp [Matrix.mulVec_single, Matrix.mul_apply, Matrix.mulVec, dotProduct, a]
      rw [this]; exact hw j
    have hinj : ∀ v, a *ᵥ v = 0 → v = 0 := by
      intro v hv
      apply hF
      have h1 := mulVec_mem_of_homSub hKa v
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec v G a, hv, Matrix.mulVec_zero, sub_zero,
        ← Matrix.mulVec_mulVec v A F] at h1
      rw [← hA] at h1
      obtain ⟨u, hu, hAu⟩ := h1
      have : u = F *ᵥ v := hAinj (by simpa [Matrix.toLin'_apply] using hAu)
      rw [← this]; exact hu
    have hunit : IsUnit a.det := by
      rw [isUnit_iff_ne_zero]
      intro hdet
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
      exact hv0 (hinj v hv)
    refine ⟨nonsingInvUnit a hunit, ?_⟩
    have : A * F * ((nonsingInvUnit a hunit : GL (Fin e) K) : Matrix (Fin e) (Fin e) K)⁻¹ - G =
        (A * F - G * a) * a⁻¹ := by
      rw [show ((nonsingInvUnit a hunit : GL (Fin e) K) : Matrix (Fin e) (Fin e) K) = a from rfl,
        Matrix.sub_mul, Matrix.mul_assoc G a, Matrix.mul_nonsing_inv a hunit,
        Matrix.mul_one]
    rw [this]
    exact mul_mem_homSub hKa _
  · rintro ⟨a, ha⟩
    rw [Submodule.map_sup, hrangeAF, hA]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · have h1 : A * F - G * (a : Matrix (Fin e) (Fin e) K) ∈ homSub W e := by
        have := mul_mem_homSub ha (a : Matrix (Fin e) (Fin e) K)
        rwa [Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.coe_units_inv, Units.inv_mul,
          Matrix.mul_one] at this
      exact (range_le_sup_of h1).trans (sup_le ((range_mul_le G _).trans le_sup_left)
        le_sup_right)
    · have h1 : G - A * F * (a : Matrix (Fin e) (Fin e) K)⁻¹ ∈ homSub W e := by
        have := (homSub W e).neg_mem ha
        simpa using this
      exact (range_le_sup_of h1).trans (sup_le ((range_mul_le _ _).trans le_sup_left)
        le_sup_right)

end GroupIso.W4DMisc
