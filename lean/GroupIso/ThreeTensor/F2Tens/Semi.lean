import GroupIso.ThreeTensor.Alg3.W7Cubic.Subquot
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Order.ModularLattice
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Trivial subquotients of a sum of simple modules without fixed vectors

Generic helpers for the clause "no type in `𝓛₂` embeds in any `C_j`" of `cubic:detection`
(`cubic:detection`), in the language of `W7Cubic` (families `A : G → V →ₗ[F] V`).

* `le_of_trivial`: if `V` is the sum of invariant subspaces each of which has no invariant
  subspace other than `0` and itself, and `V` has no nonzero fixed vector, then every subquotient
  `N/P` (invariant `P ≤ N`) on which the family acts trivially is zero. Proof: a maximal invariant
  `C` with `P ∩ C = 0` satisfies `P + C = V` (the usual complement argument for a sum of simple
  modules), and `N ∩ C` consists of fixed vectors, so `N = P + (N ∩ C) = P`.
* `tmul_left_le_of_trivial`, `tmul_right_le_of_trivial`: the case `V = X ⊗ Y` with the family
  acting irreducibly on one factor and trivially on the other (`V` is then a sum of copies
  `X ⊗ y`, resp. `x ⊗ Y`, of the irreducible factor).
-/

namespace GroupIso.ThreeTensor.F2Tens

open GroupIso.W7Cubic
open scoped TensorProduct

section Generic

variable {F G V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {A : G → V →ₗ[F] V}

/-- **A trivial subquotient of a sum of simple modules without fixed vectors is zero.** -/
theorem le_of_trivial (𝒵 : Set (Submodule F V)) (hZi : ∀ Z ∈ 𝒵, Inv A Z)
    (hZs : ∀ Z ∈ 𝒵, ∀ U, Inv A U → U ≤ Z → U = ⊥ ∨ U = Z) (htop : sSup 𝒵 = ⊤)
    (hfix : ∀ v, (∀ g, A g v = v) → v = 0) {N P : Submodule F V} (hP : Inv A P)
    (hPN : P ≤ N) (htriv : ∀ g, ∀ x ∈ N, A g x - x ∈ P) : N ≤ P := by
  have hbot : Inv A (⊥ : Submodule F V) := fun g x hx => by
    rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  obtain ⟨C, ⟨hCi, hPC⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance
    {C : Submodule F V | Inv A C ∧ P ⊓ C = ⊥} ⟨⊥, hbot, inf_bot_eq P⟩
  have hsup : P ⊔ C = ⊤ := by
    by_contra hne
    have hex : ∃ Z ∈ 𝒵, ¬ Z ≤ P ⊔ C := by
      by_contra h
      push Not at h
      exact hne (top_unique (htop ▸ sSup_le h))
    obtain ⟨Z, hZ, hZn⟩ := hex
    have hZ0 : Z ⊓ (P ⊔ C) = ⊥ := by
      rcases hZs Z hZ _ ((hZi Z hZ).inf (hP.sup hCi)) inf_le_left with h | h
      · exact h
      · exact absurd (h ▸ inf_le_right) hZn
    refine hmax (C ⊔ Z) ⟨hCi.sup (hZi Z hZ), ?_⟩ (lt_of_le_of_ne le_sup_left fun h => ?_)
    · rw [eq_bot_iff]
      rintro w ⟨hwP, hwCZ⟩
      obtain ⟨c, hc, z, hz, rfl⟩ := Submodule.mem_sup.1 hwCZ
      have hz0 : z = 0 := by
        have hmem : z ∈ Z ⊓ (P ⊔ C) := ⟨hz, by
          have e : z = (c + z) - c := by abel
          rw [e]
          exact sub_mem (Submodule.mem_sup_left hwP) (Submodule.mem_sup_right hc)⟩
        rwa [hZ0, Submodule.mem_bot] at hmem
      subst hz0
      rw [add_zero] at hwP ⊢
      have hmem : c ∈ P ⊓ C := ⟨hwP, hc⟩
      rwa [hPC] at hmem
    · exact hZn (le_sup_of_le_right (h ▸ le_sup_right))
  have hNC : C ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvC, hvN⟩
    rw [Submodule.mem_bot]
    refine hfix v fun g => ?_
    have h1 : A g v - v ∈ P ⊓ C := ⟨htriv g v hvN, sub_mem (hCi g v hvC) hvC⟩
    rw [hPC, Submodule.mem_bot, sub_eq_zero] at h1
    exact h1
  have hNP : N = P := calc N = (P ⊔ C) ⊓ N := by rw [hsup, top_inf_eq]
    _ = P ⊔ C ⊓ N := sup_inf_assoc_of_le C hPN
    _ = P := by rw [hNC, sup_bot_eq]
  exact hNP.le

end Generic

section Tensor

variable {F G X Y : Type*} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [FiniteDimensional F X] [FiniteDimensional F Y]

/-- **`X ⊗ Y` with an irreducible action on `X` and the trivial action on `Y`**: a subquotient on
which the family acts trivially is zero, provided `X ⊗ Y` has no nonzero fixed vector. -/
theorem tmul_left_le_of_trivial (σ : G → X →ₗ[F] X) {A : G → X ⊗[F] Y →ₗ[F] X ⊗[F] Y}
    (hA : ∀ g, A g = TensorProduct.map (σ g) LinearMap.id)
    (hirr : ∀ U : Submodule F X, (∀ g, ∀ u ∈ U, σ g u ∈ U) → U = ⊥ ∨ U = ⊤)
    (hfix : ∀ v, (∀ g, A g v = v) → v = 0) {N P : Submodule F (X ⊗[F] Y)} (hP : Inv A P)
    (hPN : P ≤ N) (htriv : ∀ g, ∀ x ∈ N, A g x - x ∈ P) : N ≤ P := by
  refine le_of_trivial (Set.range fun y : Y => LinearMap.range ((TensorProduct.mk F X Y).flip y))
    ?_ ?_ ?_ hfix hP hPN htriv
  · rintro _ ⟨y, rfl⟩ g _ ⟨x, rfl⟩
    refine ⟨σ g x, ?_⟩
    simp [hA]
  · rintro _ ⟨y, rfl⟩ U hU hUZ
    let U' : Submodule F X := U.comap ((TensorProduct.mk F X Y).flip y)
    have hU' : ∀ g, ∀ u ∈ U', σ g u ∈ U' := by
      intro g u hu
      have := hU g _ hu
      simpa [U', hA] using this
    rcases hirr U' hU' with h | h
    · left
      rw [eq_bot_iff]
      intro v hv
      obtain ⟨x, hx⟩ := hUZ hv
      have hxU : x ∈ U' := by
        show (TensorProduct.mk F X Y).flip y x ∈ U
        rw [hx]; exact hv
      rw [h, Submodule.mem_bot] at hxU
      rw [← hx, hxU, map_zero]
      exact zero_mem _
    · right
      refine le_antisymm hUZ ?_
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ U' := h ▸ Submodule.mem_top
      exact hx
  · rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    have hle : LinearMap.range ((TensorProduct.mk F X Y).flip y) ≤
        sSup (Set.range fun y : Y => LinearMap.range ((TensorProduct.mk F X Y).flip y)) :=
      le_sSup ⟨y, rfl⟩
    exact hle ⟨x, rfl⟩

/-- **`X ⊗ Y` with the trivial action on `X` and an irreducible action on `Y`**: a subquotient
on which the family acts trivially is zero, provided `X ⊗ Y` has no nonzero fixed vector. -/
theorem tmul_right_le_of_trivial (σ : G → Y →ₗ[F] Y) {A : G → X ⊗[F] Y →ₗ[F] X ⊗[F] Y}
    (hA : ∀ g, A g = TensorProduct.map LinearMap.id (σ g))
    (hirr : ∀ U : Submodule F Y, (∀ g, ∀ u ∈ U, σ g u ∈ U) → U = ⊥ ∨ U = ⊤)
    (hfix : ∀ v, (∀ g, A g v = v) → v = 0) {N P : Submodule F (X ⊗[F] Y)} (hP : Inv A P)
    (hPN : P ≤ N) (htriv : ∀ g, ∀ x ∈ N, A g x - x ∈ P) : N ≤ P := by
  refine le_of_trivial (Set.range fun x : X => LinearMap.range (TensorProduct.mk F X Y x))
    ?_ ?_ ?_ hfix hP hPN htriv
  · rintro _ ⟨x, rfl⟩ g _ ⟨y, rfl⟩
    refine ⟨σ g y, ?_⟩
    simp [hA]
  · rintro _ ⟨x, rfl⟩ U hU hUZ
    let U' : Submodule F Y := U.comap (TensorProduct.mk F X Y x)
    have hU' : ∀ g, ∀ u ∈ U', σ g u ∈ U' := by
      intro g u hu
      have := hU g _ hu
      simpa [U', hA] using this
    rcases hirr U' hU' with h | h
    · left
      rw [eq_bot_iff]
      intro v hv
      obtain ⟨y, hy⟩ := hUZ hv
      have hyU : y ∈ U' := by
        show TensorProduct.mk F X Y x y ∈ U
        rw [hy]; exact hv
      rw [h, Submodule.mem_bot] at hyU
      rw [← hy, hyU, map_zero]
      exact zero_mem _
    · right
      refine le_antisymm hUZ ?_
      rintro _ ⟨y, rfl⟩
      have hy : y ∈ U' := h ▸ Submodule.mem_top
      exact hy
  · rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    have hle : LinearMap.range (TensorProduct.mk F X Y x) ≤
        sSup (Set.range fun x : X => LinearMap.range (TensorProduct.mk F X Y x)) :=
      le_sSup ⟨x, rfl⟩
    exact hle ⟨y, rfl⟩

end Tensor

end GroupIso.ThreeTensor.F2Tens
