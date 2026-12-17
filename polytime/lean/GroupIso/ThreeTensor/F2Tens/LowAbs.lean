import GroupIso.ThreeTensor.Deg3

/-!
# `cubic:low-presentation`: the mathematical statement with the bound on `k`

`tensor:cubic-targets-semisimple-comparison` (`cubic:low-presentation`). `GroupIso.ThreeTensor.cubic_low_presentation`
(`ThreeTensor/Deg3.lean`) gives `M ≅ N₂/P₂` with `P₂ ≤ N₂ ≤ W^{⊕k}` for some `k`, by a
decomposition of `M` into simple modules. This file follows the paper's own construction
(`cubic:low-presentation`) over a field `K` and a `K`-algebra `R` (the group algebra `K D`), which
gives `k = dim M · dim W`:

* `ann_le_of_factors` (`cubic:low-presentation`): if `M` is semisimple and each of its simple
  submodules is isomorphic to a subquotient (a composition factor) of `W`, then every element of
  `R` annihilating `W` annihilates `M`;
* `low_presentation_of_ann` (`cubic:low-presentation`): if every element annihilating `W`
  annihilates `M`, then with bases `w_1, …, w_n` of `W` and `m_1, …, m_m` of `M` the maps
  `φ : R^m → W^{m n}`, `(a_i) ↦ (a_i w_j)_{i,j}` and `ψ : R^m → M`, `(a_i) ↦ Σ_i a_i m_i` are
  `R`-linear, `ψ` is onto and `ker φ ≤ ker ψ`, so `M ≅ φ(R^m)/φ(ker ψ)`;
* `cubic_low_presentation_full`: the lemma, with `k = dim M · dim W`; `R` acts on `W^{⊕k}`
  diagonally (the copy labels are fixed), so the isomorphism is equivariant for every element of
  `R` (in particular for every subgroup of `D`);
* `low_presentation_transfer` (`cubic:low-presentation`): an `R`-linear isomorphism
  carries a quotient-valued affine action (a cocycle) to one on the other side.

The construction in polynomial time is `GroupIso.ThreeTensor.cubic_low_presentation_alg_full`
(`ThreeTensor/F2Tens/LowFull.lean`), in the setting of the head where it is used, and
`GroupIso.ThreeTensor.cubic_low_presentation_general` (`ThreeTensor/F4Cubic/GLowMain.lean`) in
general, for an explicitly given `W₂` and an explicit semisimple `M`.
-/

namespace GroupIso.ThreeTensor

open Module

section LowAbs

variable {K R W M : Type*} [Field K] [Ring R] [Algebra K R] [AddCommGroup W] [Module R W]
  [Module K W] [IsScalarTower K R W] [AddCommGroup M] [Module R M] [Module K M]
  [IsScalarTower K R M]

/-- **An element annihilating `W` annihilates every composition factor of `W` that is
isomorphic to a simple submodule of a semisimple `M`, hence annihilates `M`** (`cubic:low-presentation`: "An element of the group algebra annihilating `W₂` annihilates all its composition
factors, and hence annihilates the semisimple module `M`"). -/
theorem F2Tens.ann_le_of_factors [IsSemisimpleModule R M]
    (hfac : ∀ N : Submodule R M, IsSimpleModule R N →
      ∃ (P' N' : Submodule R W), P' ≤ N' ∧ Nonempty (N ≃ₗ[R] (N' ⧸ P'.comap N'.subtype)))
    (r : R) (hr : ∀ w : W, r • w = 0) (m : M) : r • m = 0 := by
  -- the vectors killed by every annihilator of `W` form a submodule
  let Q : Submodule R M :=
    { carrier := {x | ∀ s : R, (∀ w : W, s • w = 0) → s • x = 0}
      add_mem' := fun {x x'} hx hx' s hs => by rw [smul_add, hx s hs, hx' s hs, add_zero]
      zero_mem' := fun s _ => smul_zero s
      smul_mem' := fun c x hx s hs => by
        rw [smul_smul]
        exact hx (s * c) fun w => by rw [mul_smul, hs] }
  have hQ : Q = ⊤ := by
    rw [eq_top_iff, ← IsSemisimpleModule.sSup_simples_eq_top R M, sSup_le_iff]
    intro N hN x hx s hs
    obtain ⟨P', N', -, ⟨e⟩⟩ := hfac N hN
    have h1 : e (s • ⟨x, hx⟩) = 0 := by
      rw [map_smul]
      obtain ⟨⟨w, hw⟩, hq⟩ := Submodule.mkQ_surjective _ (e ⟨x, hx⟩)
      rw [← hq, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      have : s • (⟨w, hw⟩ : N') = 0 := Subtype.ext (hs w)
      rw [this]
      exact zero_mem _
    have h2 : s • (⟨x, hx⟩ : N) = 0 := e.injective (h1.trans e.map_zero.symm)
    exact congrArg Subtype.val h2
  have hm : m ∈ Q := hQ ▸ Submodule.mem_top
  exact hm r hr

variable [FiniteDimensional K W] [FiniteDimensional K M]

/-- The map `φ : R^m → W^{m n}`, `(a_i) ↦ (a_i w_j)_{(i, j)}` (`cubic:low-presentation`), with the copies
indexed by `Fin (m * n)` through `finProdFinEquiv`. -/
noncomputable def F2Tens.phiL (K : Type*) [Field K] [Algebra K R] [Module K W]
    [IsScalarTower K R W] [FiniteDimensional K W] (m : ℕ) :
    (Fin m → R) →ₗ[R] (Fin (m * finrank K W) → W) :=
  LinearMap.pi fun t => (LinearMap.toSpanSingleton R W
    (Module.finBasis K W (finProdFinEquiv.symm t).2)) ∘ₗ LinearMap.proj (finProdFinEquiv.symm t).1

theorem F2Tens.phiL_apply (m : ℕ) (a : Fin m → R) (t : Fin (m * finrank K W)) :
    F2Tens.phiL (W := W) K m a t =
      a (finProdFinEquiv.symm t).1 • Module.finBasis K W (finProdFinEquiv.symm t).2 := rfl

/-- The map `ψ : R^m → M`, `(a_i) ↦ Σ_i a_i m_i` (`cubic:low-presentation`). -/
noncomputable def F2Tens.psiL (K : Type*) [Field K] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [FiniteDimensional K M] :
    (Fin (finrank K M) → R) →ₗ[R] M :=
  ∑ i, (LinearMap.toSpanSingleton R M (Module.finBasis K M i)) ∘ₗ LinearMap.proj i

theorem F2Tens.psiL_apply (a : Fin (finrank K M) → R) :
    F2Tens.psiL (M := M) K a = ∑ i, a i • Module.finBasis K M i := by
  simp [F2Tens.psiL, LinearMap.sum_apply]

theorem F2Tens.psiL_surjective : Function.Surjective (F2Tens.psiL (R := R) (M := M) K) := by
  intro x
  refine ⟨fun i => algebraMap K R ((Module.finBasis K M).repr x i), ?_⟩
  rw [F2Tens.psiL_apply]
  conv_rhs => rw [← (Module.finBasis K M).sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algebraMap_smul]

theorem F2Tens.ker_phiL_le
    (hann : ∀ r : R, (∀ w : W, r • w = 0) → ∀ m : M, r • m = 0) :
    LinearMap.ker (F2Tens.phiL (W := W) K (finrank K M)) ≤
      LinearMap.ker (F2Tens.psiL (R := R) (M := M) K) := by
  intro a ha
  rw [LinearMap.mem_ker] at ha ⊢
  rw [F2Tens.psiL_apply]
  refine Finset.sum_eq_zero fun i _ => hann (a i) (fun w => ?_) _
  conv_lhs => rw [← (Module.finBasis K W).sum_repr w]
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_comm]
  have := congrFun ha (finProdFinEquiv (i, j))
  rw [F2Tens.phiL_apply, Equiv.symm_apply_apply, Pi.zero_apply] at this
  rw [this, smul_zero]

/-- **The construction of `cubic:low-presentation`**. If every element of
`R` annihilating `W` annihilates `M`, then `M ≅ N₂/P₂` for `N₂ = φ(R^m)` and `P₂ = φ(ker ψ)`,
inside `W^{⊕k}` with `k = dim M · dim W`. -/
theorem F2Tens.low_presentation_of_ann
    (hann : ∀ r : R, (∀ w : W, r • w = 0) → ∀ m : M, r • m = 0) :
    ∃ (P₂ N₂ : Submodule R (Fin (finrank K M * finrank K W) → W)), P₂ ≤ N₂ ∧
      Nonempty (M ≃ₗ[R] (N₂ ⧸ P₂.comap N₂.subtype)) := by
  classical
  set φ := F2Tens.phiL (W := W) (R := R) K (finrank K M)
  set ψ := F2Tens.psiL (R := R) (M := M) K
  let N₂ := LinearMap.range φ
  let P₂ := (LinearMap.ker ψ).map φ
  have hPN : P₂ ≤ N₂ := LinearMap.map_le_range
  refine ⟨P₂, N₂, hPN, ⟨?_⟩⟩
  -- `R^m → N₂/P₂`
  let g : (Fin (finrank K M) → R) →ₗ[R] (N₂ ⧸ P₂.comap N₂.subtype) :=
    (P₂.comap N₂.subtype).mkQ ∘ₗ φ.rangeRestrict
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨⟨_, a, rfl⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨a, rfl⟩
  have hker : LinearMap.ker g = LinearMap.ker ψ := by
    ext a
    simp only [g, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, LinearMap.codRestrict_apply, P₂, Submodule.mem_map]
    constructor
    · rintro ⟨b, hb, hba⟩
      have hab : a - b ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker, map_sub, hba, sub_self]
      have := F2Tens.ker_phiL_le hann hab
      rw [LinearMap.mem_ker, map_sub, LinearMap.mem_ker.1 hb, sub_zero] at this
      exact this
    · intro ha
      exact ⟨a, ha, rfl⟩
  exact (ψ.quotKerEquivOfSurjective F2Tens.psiL_surjective).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hg))

/-- **`cubic:low-presentation`, mathematical part, with the bound on `k`** (`tensor:cubic-targets-semisimple-comparison`).
Let `K` be a field, `R` a `K`-algebra (the group algebra `K D`), `W` (the degree-≤2 tensor module
`W₂`) and `M` finite-dimensional `R`-modules with `M` semisimple, such that every simple type of
`M` occurs as a composition factor of `W`, i.e. as a subquotient `N'/P'`. Then `M ≅ N₂/P₂` for
some `P₂ ≤ N₂ ≤ W^{⊕k}` with `k = dim M · dim W`, where `R` acts on `W^{⊕k}` diagonally (the copy
labels are fixed by `D`). An `R`-linear isomorphism is equivariant for every element of `R`, hence
for every subgroup of `D`; it transfers quotient-valued affine actions
(`F2Tens.low_presentation_transfer`). Proof: the annihilator argument `F2Tens.ann_le_of_factors`
and the construction `F2Tens.low_presentation_of_ann` of the paper. It implies
`cubic_low_presentation`. -/
theorem cubic_low_presentation_full [IsSemisimpleModule R M]
    (hfac : ∀ N : Submodule R M, IsSimpleModule R N →
      ∃ (P' N' : Submodule R W), P' ≤ N' ∧ Nonempty (N ≃ₗ[R] (N' ⧸ P'.comap N'.subtype))) :
    ∃ (P₂ N₂ : Submodule R (Fin (finrank K M * finrank K W) → W)), P₂ ≤ N₂ ∧
      Nonempty (M ≃ₗ[R] (N₂ ⧸ P₂.comap N₂.subtype)) :=
  F2Tens.low_presentation_of_ann (F2Tens.ann_le_of_factors hfac)

end LowAbs

/-- **Transfer of a quotient-valued affine action** (`cubic:low-presentation`: the
presentation "transfers any given quotient-valued affine action on `M` to the displayed
quotient"). For a group `D` acting through `σ : D →* R` and an `R`-linear isomorphism
`e : M ≃ Q`, a cocycle `z : D → M` (`z(gh) = z(g) + σ(g) z(h)`) is carried to the cocycle
`e ∘ z`, and the affine action `x ↦ σ(g) x + z(g)` to `y ↦ σ(g) y + e(z(g))`. -/
theorem F2Tens.low_presentation_transfer {R M Q D : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] [Monoid D] (σ : D →* R) (e : M ≃ₗ[R] Q) (z : D → M)
    (hz : ∀ g h, z (g * h) = z g + σ g • z h) :
    (∀ g h, e (z (g * h)) = e (z g) + σ g • e (z h)) ∧
      ∀ g x, e (σ g • x + z g) = σ g • e x + e (z g) := by
  refine ⟨fun g h => ?_, fun g x => ?_⟩
  · rw [hz, map_add, map_smul]
  · rw [map_add, map_smul]

end GroupIso.ThreeTensor
