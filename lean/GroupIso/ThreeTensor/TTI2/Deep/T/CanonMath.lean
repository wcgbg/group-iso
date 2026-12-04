import GroupIso.ThreeTensor.ZeroBlock
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Step T4: the canonical common zero block, mathematical part of its computation

`tensor:g7-canonical-boundary` (`tensor:common-zero-block-chosen-invariantly`): for a space `𝓛 ≤ Hom(V, W)` the canonical
pair is `(U₀, 𝓛(U₀))` with `U₀` the smallest minimizer of `b_𝓛(U) = codim U + dim 𝓛(U)`
(`ThreeTensor.IsSmallestMin`, the smallest maximizer of `d(U) = dim U - dim 𝓛(U)`). The paper
computes it with one call of the maximum-deficiency algorithm of [IQS18, Theorem 1.5 and
Corollary 1.7(2)] on an amplified space (`tensor:g7-canonical-boundary`). The Lean computation
(`TTI2/Deep/T/Canon.lean`) uses the same cited algorithm differently: one call on `𝓛` gives the
minimum of `b_𝓛`, and one call on `𝓛 ∘ Q_a` for every functional `a`, with `Q_a` a map onto
`ker a`, tests whether `U₀ ≤ ker a` (`p^{dim V}` calls, within the budget). Then `U₀` is the
common kernel of the functionals passing the test. This file proves the mathematics:

* `MinVal 𝓛 m`: `m` is the minimum of `b_𝓛`.
* `img_comp`, `bnum_comp_le`, `bnum_comp_comap`: for `Q : V' → V`, the space `𝓛 ∘ Q` has
  `(𝓛 ∘ Q)(U') = 𝓛(Q U')`, and its values of `b` are those of `b_𝓛` on subspaces of `im Q`, shifted
  by `dim V - rank Q`.
* `minVal_comp_iff`: the test: `m' + (dim V - rank Q) = m` for the minima `m'` of `b_{𝓛∘Q}` and
  `m` of `b_𝓛` exactly when `U₀ ≤ im Q`.
* `eq_of_dot`: a subspace of `K^n` is the common kernel of the functionals vanishing on it.
* `mapS`, `finrank_mapS`, `mapS_span`: transport of subspaces along a ring isomorphism
  `K ≅ K'` of the scalars (the cited algorithm works over the presented prime field).
* `img_span_mats`: for `𝓛` spanned by matrices `S` and `U` spanned by `X`, `𝓛(U)` is spanned by
  the vectors `B x`, `B ∈ S`, `x ∈ X`.
-/

namespace GroupIso.W12T

open Module Matrix
open GroupIso.ThreeTensor (img bnum IsSmallestMin img_mono)

section Abstract

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **`m` is the minimum of `b_𝓛`.** -/
def MinVal (𝓛 : Submodule K (V →ₗ[K] W)) (m : ℕ) : Prop :=
  (∀ U, m ≤ bnum 𝓛 U) ∧ ∃ U, bnum 𝓛 U = m

theorem MinVal.unique {𝓛 : Submodule K (V →ₗ[K] W)} {m m' : ℕ} (h : MinVal 𝓛 m)
    (h' : MinVal 𝓛 m') : m = m' := by
  obtain ⟨U, hU⟩ := h.2
  obtain ⟨U', hU'⟩ := h'.2
  have := h.1 U'
  have := h'.1 U
  omega

theorem minVal_of_isSmallestMin {𝓛 : Submodule K (V →ₗ[K] W)} {U₀ : Submodule K V}
    (h : IsSmallestMin 𝓛 U₀) : MinVal 𝓛 (bnum 𝓛 U₀) :=
  ⟨h.1, U₀, rfl⟩

/-- **The space `𝓛 ∘ Q`.** -/
def compS {V' : Type*} [AddCommGroup V'] [Module K V'] (𝓛 : Submodule K (V →ₗ[K] W))
    (Q : V' →ₗ[K] V) : Submodule K (V' →ₗ[K] W) :=
  𝓛.map (LinearMap.lcomp K W Q)

theorem img_comp {V' : Type*} [AddCommGroup V'] [Module K V'] (𝓛 : Submodule K (V →ₗ[K] W))
    (Q : V' →ₗ[K] V) (U' : Submodule K V') : img (compS 𝓛 Q) U' = img 𝓛 (U'.map Q) := by
  apply le_antisymm
  · refine iSup_le fun ⟨B, hB⟩ => ?_
    obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hB
    have e : U'.map (LinearMap.lcomp K W Q A) = (U'.map Q).map A := by
      rw [← Submodule.map_comp]; rfl
    rw [e]
    exact le_iSup (fun A : 𝓛 => (U'.map Q).map (A : V →ₗ[K] W)) ⟨A, hA⟩
  · refine iSup_le fun ⟨A, hA⟩ => ?_
    have e : (U'.map Q).map A = U'.map (LinearMap.lcomp K W Q A) := by
      rw [← Submodule.map_comp]; rfl
    rw [e]
    exact le_iSup (fun B : compS 𝓛 Q => U'.map (B : V' →ₗ[K] W))
      ⟨_, Submodule.mem_map_of_mem hA⟩

theorem finrank_le_map_add_ker {V' : Type*} [AddCommGroup V'] [Module K V']
    [FiniteDimensional K V'] (Q : V' →ₗ[K] V) (U' : Submodule K V') :
    finrank K U' ≤ finrank K (U'.map Q) + finrank K (LinearMap.ker Q) := by
  have h := LinearMap.finrank_range_add_finrank_ker (Q.domRestrict U')
  rw [LinearMap.range_domRestrict] at h
  have hk : finrank K (LinearMap.ker (Q.domRestrict U')) ≤ finrank K (LinearMap.ker Q) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  omega

theorem finrank_comap_eq {V' : Type*} [AddCommGroup V'] [Module K V']
    [FiniteDimensional K V'] (Q : V' →ₗ[K] V) {U : Submodule K V} (hU : U ≤ LinearMap.range Q) :
    finrank K (U.comap Q) = finrank K U + finrank K (LinearMap.ker Q) := by
  have h := LinearMap.finrank_range_add_finrank_ker (Q.domRestrict (U.comap Q))
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_le hU] at h
  have hk : finrank K (LinearMap.ker (Q.domRestrict (U.comap Q))) =
      finrank K (LinearMap.ker Q) := by
    have e : ((LinearMap.ker Q).comap (U.comap Q).subtype).map (U.comap Q).subtype =
        LinearMap.ker Q := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        have hxc : x ∈ U.comap Q := by
          rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]; exact U.zero_mem
        exact ⟨⟨x, hxc⟩, hx, rfl⟩
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, e]
  omega

variable [FiniteDimensional K V]

/-- **The values of `b_{𝓛 ∘ Q}` bound those of `b_𝓛` on subspaces of `im Q`** (shifted by
`dim V - rank Q`). -/
theorem bnum_comp_le {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    (𝓛 : Submodule K (V →ₗ[K] W)) (Q : V' →ₗ[K] V) (U' : Submodule K V') :
    U'.map Q ≤ LinearMap.range Q ∧
      bnum 𝓛 (U'.map Q) ≤ bnum (compS 𝓛 Q) U' + (finrank K V - finrank K (LinearMap.range Q)) := by
  refine ⟨LinearMap.map_le_range, ?_⟩
  have h1 := finrank_le_map_add_ker Q U'
  have h2 := LinearMap.finrank_range_add_finrank_ker Q
  have h3 : finrank K (U'.map Q) ≤ finrank K (LinearMap.range Q) :=
    Submodule.finrank_mono LinearMap.map_le_range
  have h4 := Submodule.finrank_le (LinearMap.range Q)
  have h5 := Submodule.finrank_le U'
  unfold bnum
  rw [img_comp]
  omega

/-- **On subspaces of `im Q`, the values of `b_𝓛` are attained by `b_{𝓛 ∘ Q}`** (shifted by
`dim V - rank Q`). -/
theorem bnum_comp_comap {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    (𝓛 : Submodule K (V →ₗ[K] W)) (Q : V' →ₗ[K] V) {U : Submodule K V}
    (hU : U ≤ LinearMap.range Q) :
    bnum (compS 𝓛 Q) (U.comap Q) + (finrank K V - finrank K (LinearMap.range Q)) = bnum 𝓛 U := by
  have h1 := finrank_comap_eq Q hU
  have h2 := LinearMap.finrank_range_add_finrank_ker Q
  have h3 : finrank K U ≤ finrank K (LinearMap.range Q) := Submodule.finrank_mono hU
  have h4 := Submodule.finrank_le (LinearMap.range Q)
  have h5 := Submodule.finrank_le (U.comap Q)
  unfold bnum
  rw [img_comp, Submodule.map_comap_eq_of_le hU]
  omega

/-- **The test of a subspace** (the hyperplane test of `TTI2/Deep/T/Canon.lean`): with `m` the
minimum of `b_𝓛`, `m'` the minimum of `b_{𝓛 ∘ Q}` and `U₀` the smallest minimizer of `b_𝓛`,
`m' + (dim V - rank Q) = m` exactly when `U₀ ≤ im Q`. -/
theorem minVal_comp_iff {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    {𝓛 : Submodule K (V →ₗ[K] W)} (Q : V' →ₗ[K] V) {U₀ : Submodule K V}
    (hU₀ : IsSmallestMin 𝓛 U₀) {m m' : ℕ} (hm : MinVal 𝓛 m) (hm' : MinVal (compS 𝓛 Q) m') :
    m' + (finrank K V - finrank K (LinearMap.range Q)) = m ↔ U₀ ≤ LinearMap.range Q := by
  have hm0 : m = bnum 𝓛 U₀ := hm.unique (minVal_of_isSmallestMin hU₀)
  obtain ⟨U', hU'⟩ := hm'.2
  obtain ⟨hle, hb⟩ := bnum_comp_le 𝓛 Q U'
  constructor
  · intro he
    have h1 := hm.1 (U'.map Q)
    have hmin : ∀ U'', bnum 𝓛 (U'.map Q) ≤ bnum 𝓛 U'' := fun U'' => by
      have := hm.1 U''; omega
    exact le_trans (hU₀.2 _ hmin) hle
  · intro hU
    have h1 := bnum_comp_comap 𝓛 Q hU
    have h2 := hm'.1 (U₀.comap Q)
    have h3 := hm.1 (U'.map Q)
    omega

end Abstract

/-! ### Subspaces of `K^n` as common kernels -/

section Dot

variable {K : Type*} [Field K] {n : ℕ}

/-- The functional `x ↦ f x` as a dot product. -/
theorem dual_eq_dot (f : Module.Dual K (Fin n → K)) (x : Fin n → K) :
    f x = (fun i => f (Pi.single i 1)) ⬝ᵥ x := by
  conv_lhs => rw [show x = ∑ i, x i • Pi.single i 1 from by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, dotProduct, mul_comm]

/-- **A subspace of `K^n` is the common kernel of the functionals vanishing on it.** -/
theorem mem_iff_dot (U : Submodule K (Fin n → K)) (x : Fin n → K) :
    x ∈ U ↔ ∀ a : Fin n → K, (∀ u ∈ U, a ⬝ᵥ u = 0) → a ⬝ᵥ x = 0 := by
  constructor
  · intro hx a ha; exact ha x hx
  · intro h
    by_contra hx
    obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    refine hfx ?_
    rw [dual_eq_dot]
    refine h _ fun u hu => ?_
    rw [← dual_eq_dot]
    have : f u ∈ U.map f := Submodule.mem_map_of_mem hu
    rw [hf] at this
    exact this

end Dot

/-! ### Transport along a ring isomorphism of the scalars -/

section Transfer

variable {R R' M M' : Type*} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R' M'] (e : R ≃+* R') (Φ : M ≃+ M')
  (hΦ : ∀ (c : R) (x : M), Φ (c • x) = e c • Φ x)

/-- **The image of a subspace** along `Φ`, semilinear for `e`. -/
def mapS (U : Submodule R M) : Submodule R' M' where
  carrier := Φ '' U
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, U.add_mem hx hy, map_add Φ x y⟩
  zero_mem' := ⟨0, U.zero_mem, map_zero Φ⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    refine ⟨e.symm c • x, U.smul_mem _ hx, ?_⟩
    rw [hΦ, e.apply_symm_apply]

theorem finrank_mapS (U : Submodule R M) : finrank R' (mapS e Φ hΦ U) = finrank R U := by
  let j : U ≃+ mapS e Φ hΦ U :=
    { toFun := fun x => ⟨Φ x, x, x.2, rfl⟩
      invFun := fun y => ⟨Φ.symm y, by
        obtain ⟨x, hx, hxy⟩ := y.2
        rw [← hxy, AddEquiv.symm_apply_apply]; exact hx⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_add' := fun x y => by ext; simp }
  have h := congrArg Cardinal.toNat (lift_rank_eq_of_equiv_equiv (e : R → R') j e.bijective
    fun c x => Subtype.ext (by simp [j, hΦ]))
  simpa [finrank] using h.symm

theorem mapS_span (S : Set M) : mapS e Φ hΦ (Submodule.span R S) = Submodule.span R' (Φ '' S) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [hΦ]; exact Submodule.smul_mem _ _ hy
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Submodule.subset_span hx, rfl⟩

end Transfer

/-! ### Spaces spanned by matrices -/

section Mats

variable {K : Type*} [Field K] {n m : ℕ}

/-- **The space spanned by matrices**, as linear maps. -/
def matS (S : Set (Matrix (Fin m) (Fin n) K)) : Submodule K ((Fin n → K) →ₗ[K] (Fin m → K)) :=
  Submodule.span K (Matrix.toLin' '' S)

theorem matS_eq (S : Set (Matrix (Fin m) (Fin n) K)) :
    matS S = (Submodule.span K S).map (Matrix.toLin' : Matrix (Fin m) (Fin n) K ≃ₗ[K] _).toLinearMap := by
  rw [matS, Submodule.map_span]; rfl

theorem matS_congr {S S' : Set (Matrix (Fin m) (Fin n) K)}
    (h : Submodule.span K S = Submodule.span K S') : matS S = matS S' := by
  rw [matS_eq, matS_eq, h]

/-- **`𝓛(span X)` for `𝓛` spanned by matrices `S`** is spanned by the vectors `B x`. -/
theorem img_matS (S : Set (Matrix (Fin m) (Fin n) K)) (X : Set (Fin n → K)) :
    img (matS S) (Submodule.span K X) =
      Submodule.span K {w | ∃ B ∈ S, ∃ x ∈ X, B *ᵥ x = w} := by
  apply le_antisymm
  · refine iSup_le fun ⟨A, hA⟩ => ?_
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    induction hA using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨B, hB, rfl⟩ := hA
      exact Submodule.subset_span ⟨B, hB, x, hx, (Matrix.toLin'_apply B x).symm⟩
    | zero => exact Submodule.zero_mem _
    | add A A' _ _ h h' => exact Submodule.add_mem _ h h'
    | smul c A _ h => exact Submodule.smul_mem _ c h
  · rw [Submodule.span_le]
    rintro _ ⟨B, hB, x, hx, rfl⟩
    have hBm : Matrix.toLin' B ∈ matS S := Submodule.subset_span ⟨B, hB, rfl⟩
    refine le_iSup (fun A : matS S => (Submodule.span K X).map
      (A : (Fin n → K) →ₗ[K] (Fin m → K))) ⟨_, hBm⟩ ?_
    exact ⟨x, Submodule.subset_span hx, Matrix.toLin'_apply B x⟩

end Mats

end GroupIso.W12T
