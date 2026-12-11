import GroupIso.ThreeTensor.TTI2.Deep.T.CanonMath

/-!
# Step T4: padding and orthogonal complements

Elementary facts used by Step T4 of Algorithm `tensor:algorithm` (`tensor:tensor-reductions`) to compute
the canonical pair of `tensor:g7-canonical-boundary` for the space of contractions
`𝓛 ≤ Hom(F_p^{d₂}, F_p^{d₁})` from the square matrices of `TTI2/Deep/T/Canon.lean`:

* `img_post`, `isSmallestMin_post`: composing every map of `𝓛` with an injective map `ι` on the
  left changes neither `b_𝓛` nor its minimizers.
* `isSmallestMin_comp_surj`: for a surjective `Q`, the image under `Q` of the smallest minimizer of
  `b_{𝓛 ∘ Q}` is the smallest minimizer of `b_𝓛`.
* `perp`, `perp_map`: the orthogonal complement `X^⊥ = {y : x ⬝ y = 0 for x ∈ X}` in `K^n` and its
  covariance `(M^{-T} X)^⊥ = M X^⊥`; `perp_eq_bot_iff`, `perp_eq_top_iff`.
-/

namespace GroupIso.W12T

open Module Matrix
open GroupIso.ThreeTensor (img bnum IsSmallestMin img_mono)

section Pad

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **The space `ι ∘ 𝓛`.** -/
def postS {W' : Type*} [AddCommGroup W'] [Module K W'] (𝓛 : Submodule K (V →ₗ[K] W))
    (ι : W →ₗ[K] W') : Submodule K (V →ₗ[K] W') :=
  𝓛.map (LinearMap.llcomp K V W W' ι)

theorem img_post {W' : Type*} [AddCommGroup W'] [Module K W'] (𝓛 : Submodule K (V →ₗ[K] W))
    (ι : W →ₗ[K] W') (U : Submodule K V) : img (postS 𝓛 ι) U = (img 𝓛 U).map ι := by
  apply le_antisymm
  · refine iSup_le fun ⟨B, hB⟩ => ?_
    obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hB
    have e : U.map (LinearMap.llcomp K V W W' ι A) = (U.map A).map ι := by
      rw [← Submodule.map_comp]; rfl
    rw [e]
    exact Submodule.map_mono (le_iSup (fun A : 𝓛 => U.map (A : V →ₗ[K] W)) ⟨A, hA⟩)
  · rw [img, Submodule.map_iSup]
    refine iSup_le fun ⟨A, hA⟩ => ?_
    have e : (U.map A).map ι = U.map (LinearMap.llcomp K V W W' ι A) := by
      rw [← Submodule.map_comp]; rfl
    rw [e]
    exact le_iSup (fun B : postS 𝓛 ι => U.map (B : V →ₗ[K] W'))
      ⟨_, Submodule.mem_map_of_mem hA⟩

theorem bnum_post {W' : Type*} [AddCommGroup W'] [Module K W'] (𝓛 : Submodule K (V →ₗ[K] W))
    {ι : W →ₗ[K] W'} (hι : Function.Injective ι) (U : Submodule K V) :
    bnum (postS 𝓛 ι) U = bnum 𝓛 U := by
  unfold bnum
  rw [img_post, (Submodule.equivMapOfInjective ι hι (img 𝓛 U)).finrank_eq.symm]

theorem isSmallestMin_post {W' : Type*} [AddCommGroup W'] [Module K W'] {𝓛 : Submodule K (V →ₗ[K] W)}
    {ι : W →ₗ[K] W'} (hι : Function.Injective ι) {U : Submodule K V} :
    IsSmallestMin (postS 𝓛 ι) U ↔ IsSmallestMin 𝓛 U := by
  simp only [IsSmallestMin, bnum_post 𝓛 hι]

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- **The smallest minimizer for `𝓛 ∘ Q`, `Q` surjective, maps onto the smallest minimizer for
`𝓛`.** -/
theorem isSmallestMin_comp_surj {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    {𝓛 : Submodule K (V →ₗ[K] W)} {Q : V' →ₗ[K] V} (hQ : Function.Surjective Q)
    {X : Submodule K V'} (hX : IsSmallestMin (compS 𝓛 Q) X) : IsSmallestMin 𝓛 (X.map Q) := by
  have hr : LinearMap.range Q = ⊤ := LinearMap.range_eq_top.2 hQ
  have hsh : finrank K V - finrank K (LinearMap.range Q) = 0 := by
    rw [hr, finrank_top]; omega
  obtain ⟨U₀, hU₀⟩ := GroupIso.ThreeTensor.exists_isSmallestMin 𝓛
  have hc := bnum_comp_comap 𝓛 Q (le_top.trans_eq hr.symm : U₀ ≤ LinearMap.range Q)
  rw [hsh, add_zero] at hc
  have hle : ∀ U', bnum 𝓛 (U'.map Q) ≤ bnum (compS 𝓛 Q) U' := fun U' => by
    have := (bnum_comp_le 𝓛 Q U').2; rwa [hsh, add_zero] at this
  -- `comap Q U₀` minimizes `b_{𝓛 ∘ Q}`
  have hcm : ∀ U', bnum (compS 𝓛 Q) (U₀.comap Q) ≤ bnum (compS 𝓛 Q) U' := fun U' => by
    rw [hc]; exact (hU₀.1 _).trans (hle U')
  have h1 : X ≤ U₀.comap Q := hX.2 _ hcm
  have h2 : X.map Q ≤ U₀ := Submodule.map_le_iff_le_comap.2 h1
  have h3 : ∀ U'', bnum 𝓛 (X.map Q) ≤ bnum 𝓛 U'' := fun U'' => by
    have := hX.1 (U₀.comap Q)
    rw [hc] at this
    exact (hle X).trans (this.trans (hU₀.1 U''))
  have h4 : U₀ ≤ X.map Q := hU₀.2 _ h3
  rw [le_antisymm h2 h4]
  exact hU₀

end Pad

section Perp

variable {K : Type*} [Field K] {n : ℕ}

/-- **The orthogonal complement** `X^⊥ = {y : x ⬝ y = 0 for all x ∈ X}` in `K^n`. -/
def perp (X : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {y | ∀ x ∈ X, x ⬝ᵥ y = 0}
  add_mem' hy hz x hx := by rw [dotProduct_add, hy x hx, hz x hx, add_zero]
  zero_mem' x _ := dotProduct_zero x
  smul_mem' c y hy x hx := by rw [dotProduct_smul, hy x hx, smul_zero]

theorem mem_perp {X : Submodule K (Fin n → K)} {y : Fin n → K} : y ∈ perp X ↔ ∀ x ∈ X, x ⬝ᵥ y = 0 :=
  Iff.rfl

/-- **Covariance of the orthogonal complement**: for `M M' = 1 = M' M`,
`(M'^T X)^⊥ = M X^⊥`. -/
theorem perp_map (M M' : Matrix (Fin n) (Fin n) K) (h1 : M * M' = 1) (h2 : M' * M = 1)
    (X : Submodule K (Fin n → K)) :
    perp (X.map (Matrix.toLin' M'ᵀ)) = (perp X).map (Matrix.toLin' M) := by
  ext y
  simp only [mem_perp, Submodule.mem_map, Matrix.toLin'_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  have key : ∀ x, (M'ᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M' *ᵥ y) := by
    intro x
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  constructor
  · intro h
    refine ⟨M' *ᵥ y, fun x hx => (key x) ▸ h x hx, ?_⟩
    rw [mulVec_mulVec, h1, one_mulVec]
  · rintro ⟨z, hz, rfl⟩ x hx
    rw [key, mulVec_mulVec, h2, one_mulVec]
    exact hz x hx

theorem perp_eq_top_iff (X : Submodule K (Fin n → K)) : perp X = ⊤ ↔ X = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hy : ∀ y, x ⬝ᵥ y = 0 := fun y => (h ▸ (Submodule.mem_top : y ∈ (⊤ : Submodule K _))) x hx
    funext i
    have := hy (Pi.single i 1)
    simpa [dotProduct_single] using this
  · rintro rfl
    refine eq_top_iff.2 fun y _ x hx => ?_
    rw [Submodule.mem_bot] at hx
    rw [hx, zero_dotProduct]

theorem perp_eq_bot_iff (X : Submodule K (Fin n → K)) : perp X = ⊥ ↔ X = ⊤ := by
  constructor
  · intro h
    by_contra hX
    obtain ⟨x, hx⟩ : ∃ x, x ∉ X := by
      by_contra hc; push Not at hc; exact hX (eq_top_iff.2 fun x _ => hc x)
    rw [mem_iff_dot X x] at hx
    push Not at hx
    obtain ⟨a, ha, hax⟩ := hx
    have hmem : a ∈ perp X := fun u hu => by rw [dotProduct_comm]; exact ha u hu
    rw [h, Submodule.mem_bot] at hmem
    subst hmem
    exact hax (zero_dotProduct x)
  · rintro rfl
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    funext i
    have := hy (Pi.single i 1) trivial
    simpa [single_dotProduct] using this

end Perp

end GroupIso.W12T
