import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Duality between group homology and cohomology over a field

Support for `conjCoh_dual_eq_id` (`GroupCohom.lean`), the step "finite-dimensional duality" of the
proof of `family:determinant-transfer`: over a field `k`, a map that induces
the identity on `H_n(H, V)` induces, through its transpose, the identity on `H^n(H, V^*)`.

* `homologyMap_eq_id_of_boundary`, `exists_boundary_of_homologyMap_eq_id` (proved): for a
  complex of modules, a chain endomorphism `φ` induces the identity on homology in degree `n`
  exactly when `φ z - z` is a boundary for every cycle `z` of degree `n`.
* `exists_comp_eq_of_ker_le` (proved): over a field, a linear form vanishing on the kernel of `g`
  factors through `g` (extension of linear forms from the range of `g`).
* `pair` (an isomorphism), `pair_d`, `pair_map` (proved): the inhomogeneous `n`-cochains of `V^*`
  are the `k`-dual of the inhomogeneous `n`-chains of `V`, `x ↦ (single s̄ v ↦ x(s̄)(v))`; the
  cochain differential is the transpose of the chain differential, and the cochain map of a
  transposed coefficient map is the transpose of the chain map.
* `cohomology_map_dual_eq_id` (proved): the duality statement. If `z` is an `n`-cocycle of `V^*`,
  then `ψ z - z` pairs to zero with every `n`-cycle (because `φ c - c` is a boundary), so it
  vanishes on the kernel of the chain differential, factors through it, and is a coboundary.
  This is the part of universal coefficients over a field that the proof needs; it holds for every
  `V`, finite-dimensional or not.

All declarations are proved; none uses a cited axiom.
-/

open CategoryTheory

namespace GroupIso.Classical.P6Dual

universe v u

section Elementwise

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}

/-- A chain endomorphism `ψ` of a complex of modules induces the identity on homology in degree `n`
if, for every cycle `x` of degree `n`, `ψ x - x` is a boundary. -/
lemma homologyMap_eq_id_of_boundary {K : HomologicalComplex (ModuleCat.{v} R) c} (ψ : K ⟶ K)
    (n : ι) (h : ∀ x : K.X n, K.d n (c.next n) x = 0 →
      ∃ y : K.X (c.prev n), K.d (c.prev n) n y = ψ.f n x - x) :
    HomologicalComplex.homologyMap ψ n = 𝟙 _ := by
  rw [← cancel_epi (K.homologyπ n), HomologicalComplex.homologyπ_naturality, Category.comp_id]
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  have hx : K.d n (c.next n) (K.iCycles n z) = 0 := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  obtain ⟨y, hy⟩ := h _ hx
  have hz : HomologicalComplex.cyclesMap ψ n z - z = K.toCycles (c.prev n) n y := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance
    have h1 := congrArg (fun m => m.hom z) (HomologicalComplex.cyclesMap_i ψ n)
    have h2 := congrArg (fun m => m.hom y) (K.toCycles_i (c.prev n) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
    rw [map_sub, h1, h2, hy]
  have h3 := congrArg (fun m => m.hom y) (K.toCycles_comp_homologyπ (c.prev n) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h3
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, hz, h3]

/-- If a chain endomorphism `φ` of a complex of modules induces the identity on homology in degree
`n`, then `φ x - x` is a boundary for every cycle `x` of degree `n`. -/
lemma exists_boundary_of_homologyMap_eq_id {K : HomologicalComplex (ModuleCat.{v} R) c}
    (φ : K ⟶ K) (n : ι) (hφ : HomologicalComplex.homologyMap φ n = 𝟙 _) (x : K.X n)
    (hx : K.d n (c.next n) x = 0) :
    ∃ y : K.X (c.prev n), K.d (c.prev n) n y = φ.f n x - x := by
  let S := K.sc n
  let z : K.cycles n := S.moduleCatCyclesIso.inv ⟨x, hx⟩
  have hz : K.iCycles n z = x := S.moduleCatCyclesIso_inv_iCycles_apply ⟨x, hx⟩
  set w := HomologicalComplex.cyclesMap φ n z - z with hw_def
  have hw : K.homologyπ n w = 0 := by
    have := congrArg (fun m => m.hom z) (HomologicalComplex.homologyπ_naturality φ n)
    simp only [hφ, Category.comp_id, ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [hw_def, map_sub, ← this, sub_self]
  have h1 : S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom w) = 0 := by
    have := congrArg (fun m => m.hom w) S.π_moduleCatCyclesIso_hom
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [← this]
    change S.moduleCatHomologyIso.hom (K.homologyπ n w) = 0
    rw [hw, map_zero]
  replace h1 : Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles)
      (S.moduleCatCyclesIso.hom w) = 0 := h1
  rw [Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨y, hy⟩ := h1
  refine ⟨y, ?_⟩
  have h2 := congrArg Subtype.val hy
  have h3 : (S.moduleCatCyclesIso.hom w).val = K.iCycles n w :=
    S.moduleCatCyclesIso_hom_i_apply w
  have h4 := congrArg (fun m => m.hom z) (HomologicalComplex.cyclesMap_i φ n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h4
  rw [h3, hw_def, map_sub, h4, hz] at h2
  exact h2

/-- `homologyMap_eq_id_of_boundary` with the neighbouring indices given explicitly. -/
lemma homologyMap_eq_id_of_boundary' {K : HomologicalComplex (ModuleCat.{v} R) c} (ψ : K ⟶ K)
    (i n j : ι) (hi : c.prev n = i) (hj : c.next n = j)
    (h : ∀ x : K.X n, K.d n j x = 0 → ∃ y : K.X i, K.d i n y = ψ.f n x - x) :
    HomologicalComplex.homologyMap ψ n = 𝟙 _ := by
  subst hi hj
  exact homologyMap_eq_id_of_boundary ψ n h

/-- `exists_boundary_of_homologyMap_eq_id` with the neighbouring indices given explicitly. -/
lemma exists_boundary_of_homologyMap_eq_id' {K : HomologicalComplex (ModuleCat.{v} R) c}
    (φ : K ⟶ K) (i n j : ι) (hi : c.prev n = i) (hj : c.next n = j)
    (hφ : HomologicalComplex.homologyMap φ n = 𝟙 _) (x : K.X n) (hx : K.d n j x = 0) :
    ∃ y : K.X i, K.d i n y = φ.f n x - x := by
  subst hi hj
  exact exists_boundary_of_homologyMap_eq_id φ n hφ x hx

end Elementwise

section Factor

variable {K M M' : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']

/-- Over a field, a linear form `f` that vanishes on the kernel of `g` factors through `g`. -/
lemma exists_comp_eq_of_ker_le (g : M →ₗ[K] M') (f : M →ₗ[K] K)
    (h : ∀ m, g m = 0 → f m = 0) : ∃ f' : M' →ₗ[K] K, f' ∘ₗ g = f := by
  obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨f', hf'⟩ := LinearMap.exists_extend (f ∘ₗ s)
  refine ⟨f', LinearMap.ext fun m => ?_⟩
  have e1 : g m = (LinearMap.range g).subtype (g.rangeRestrict m) := rfl
  rw [LinearMap.comp_apply, e1, ← LinearMap.comp_apply f' (LinearMap.range g).subtype, hf',
    LinearMap.comp_apply]
  have e2 : g.rangeRestrict (s (g.rangeRestrict m)) = g.rangeRestrict m :=
    LinearMap.congr_fun hs _
  have e3 : g (s (g.rangeRestrict m) - m) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val e2
  have := h _ e3
  rwa [map_sub, sub_eq_zero] at this

end Factor

section Pairing

open Rep Finsupp

variable {k H V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- The pairing of inhomogeneous `n`-cochains of `V^*` with inhomogeneous `n`-chains of `V`,
`x ↦ (single s̄ v ↦ x(s̄)(v))`; it identifies the cochains with the `k`-dual of the chains. -/
noncomputable def pair (n : ℕ) :
    ((Fin n → H) → Module.Dual k V) ≃ₗ[k] (((Fin n → H) →₀ V) →ₗ[k] k) :=
  Finsupp.lsum k

@[simp]
lemma pair_single (n : ℕ) (x : (Fin n → H) → Module.Dual k V) (s : Fin n → H) (v : V) :
    pair n x (single s v) = x s v := by
  simp [pair]

variable [Group H] (σ : Representation k H V)

/-- The cochain differential of `V^*` is the transpose of the chain differential of `V`. -/
lemma pair_d (n : ℕ) (x : (groupCohomology.inhomogeneousCochains (Rep.of σ.dual)).X n) :
    pair (n + 1) ((groupCohomology.inhomogeneousCochains (Rep.of σ.dual)).d n (n + 1) x) =
      pair n x ∘ₗ ((groupHomology.inhomogeneousChains (Rep.of σ)).d (n + 1) n).hom := by
  refine Finsupp.lhom_ext fun s v => ?_
  rw [groupCohomology.inhomogeneousCochains.d_def, groupHomology.inhomogeneousChains.d_def,
    LinearMap.comp_apply, groupHomology.inhomogeneousChains.d_single, pair_single]
  simp [inhomogeneousCochains.d_hom_apply, Representation.dual_apply,
    Module.Dual.transpose_apply]

/-- The cochain map of `ψ = φᵀ` is the transpose of the chain map of `φ`. -/
lemma pair_map (f : H →* H) (φ : Rep.of σ ⟶ res f (Rep.of σ))
    (ψ : res f (Rep.of σ.dual) ⟶ Rep.of σ.dual) (hψ : ∀ l v, ψ.hom l v = l (φ.hom v)) (n : ℕ)
    (x : (groupCohomology.inhomogeneousCochains (Rep.of σ.dual)).X n) :
    pair n ((groupCohomology.cochainsMap f ψ).f n x) =
      pair n x ∘ₗ ((groupHomology.chainsMap f φ).f n).hom := by
  refine Finsupp.lhom_ext fun s v => ?_
  rw [LinearMap.comp_apply, groupHomology.chainsMap_f_single, pair_single, pair_single]
  exact hψ _ _

/-- **Duality between homology and cohomology** (`family:determinant-transfer`). Let `f : H → H` be a
homomorphism, `φ : V → V` an `f`-equivariant map and `ψ : V^* → V^*` its transpose
(`ψ(l)(v) = l(φ v)`). If `(f, φ)` induces the identity on `H_n(H, V)`, then `(f, ψ)` induces the
identity on `H^n(H, V^*)`. -/
theorem cohomology_map_dual_eq_id (f : H →* H) (φ : Rep.of σ ⟶ res f (Rep.of σ))
    (ψ : res f (Rep.of σ.dual) ⟶ Rep.of σ.dual) (hψ : ∀ l v, ψ.hom l v = l (φ.hom v)) (n : ℕ)
    (h : groupHomology.map f φ n = 𝟙 _) : groupCohomology.map f ψ n = 𝟙 _ := by
  set C := groupHomology.inhomogeneousChains (Rep.of σ)
  set D := groupCohomology.inhomogeneousCochains (Rep.of σ.dual)
  set φc := groupHomology.chainsMap f φ
  set ψc := groupCohomology.cochainsMap f ψ
  have key : ∀ j : ℕ, (ComplexShape.down ℕ).next n = j → ∀ x : D.X n, D.d n (n + 1) x = 0 →
      ∀ c : C.X n, C.d n j c = 0 → pair n (ψc.f n x - x) c = 0 := by
    intro j hj x hx c hc
    obtain ⟨y, hy⟩ := exists_boundary_of_homologyMap_eq_id' φc (n + 1) n j
      (ChainComplex.prev ℕ n) hj h c hc
    rw [map_sub, LinearMap.sub_apply, pair_map σ f φ ψ hψ, LinearMap.comp_apply,
      ← LinearMap.map_sub, ← hy, ← LinearMap.comp_apply, ← pair_d, hx, map_zero,
      LinearMap.zero_apply]
  cases n with
  | zero =>
    refine homologyMap_eq_id_of_boundary' ψc 0 0 1 CochainComplex.prev_nat_zero
      (CochainComplex.next ℕ 0) fun x hx => ⟨0, ?_⟩
    have h0 : pair 0 (ψc.f 0 x - x) = 0 := LinearMap.ext fun c =>
      key 0 ChainComplex.next_nat_zero x hx c (by rw [C.shape 0 0 (by simp)]; rfl)
    rw [map_zero, ((pair 0).map_eq_zero_iff).1 h0]
  | succ m =>
    refine homologyMap_eq_id_of_boundary' ψc m (m + 1) (m + 2) (CochainComplex.prev_nat_succ m)
      (CochainComplex.next ℕ (m + 1)) fun x hx => ?_
    obtain ⟨f', hf'⟩ := exists_comp_eq_of_ker_le (C.d (m + 1) m).hom
      (pair (m + 1) (ψc.f (m + 1) x - x)) (key m (ChainComplex.next_nat_succ m) x hx)
    refine ⟨(pair m).symm f', (pair (m + 1)).injective ?_⟩
    rw [pair_d, LinearEquiv.apply_symm_apply, hf']

end Pairing

end GroupIso.Classical.P6Dual
