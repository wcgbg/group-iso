import GroupIso.MatrixGroup.MultiplicityDefs
import GroupIso.MatrixGroup.CentralProduct
import GroupIso.Cited.Structural.Steinberg60
import GroupIso.Cited.Textbook.KleidmanLiebeck90
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Multiplicity and normaliser bounds

The centraliser bound and the index bound in `lem:multiplicity-bound`
(`lem:multiplicity-bound`) follow from the isotypic decomposition, Schur's lemma and the outer automorphism bounds for the selected classical groups.
-/

namespace GroupIso.MatrixGroup

open Turing.MultiTapeTM Matrix

/-! ## `lem:multiplicity-bound` -/

/-- **`lem:multiplicity-bound`**, the arithmetic (`lem:multiplicity-bound`): if
`C_* d < f_j a_j²` for every `j` and `Σ_j f_j a_j b_j ≤ κ d`, then
`C_* Σ_j f_j b_j² ≤ κ² d`, i.e. `p^{Σ f_j b_j²} ≤ p^{κ² d / C_*}`. -/
theorem lem_multiplicity_bound_arith {ι : Type*} (s : Finset ι) (f a b : ι → ℕ) (C κ d : ℕ)
    (hlarge : ∀ j ∈ s, C * d < f j * a j ^ 2)
    (hdim : ∑ j ∈ s, f j * a j * b j ≤ κ * d) :
    C * ∑ j ∈ s, f j * b j ^ 2 ≤ κ ^ 2 * d := by
  have hj : ∀ j ∈ s, C * (f j * b j ^ 2) ≤ κ * (f j * a j * b j) := by
    intro j hjs
    have hX : f j * a j * b j ≤ κ * d :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (f i * a i * b i)) hjs).trans hdim
    have hY := hlarge j hjs
    have hpos : 0 < f j * a j ^ 2 := lt_of_le_of_lt (Nat.zero_le _) hY
    have hb : C * b j ≤ κ * a j := by
      have : C * b j * (f j * a j ^ 2) ≤ κ * a j * (f j * a j ^ 2) := by
        calc C * b j * (f j * a j ^ 2) = a j * (C * (f j * a j * b j)) := by ring
          _ ≤ a j * (C * (κ * d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX)
          _ = κ * a j * (C * d) := by ring
          _ ≤ κ * a j * (f j * a j ^ 2) := Nat.mul_le_mul_left _ hY.le
      exact Nat.le_of_mul_le_mul_right this hpos
    calc C * (f j * b j ^ 2) = (C * b j) * (f j * b j) := by ring
      _ ≤ (κ * a j) * (f j * b j) := Nat.mul_le_mul_right _ hb
      _ = κ * (f j * a j * b j) := by ring
  calc C * ∑ j ∈ s, f j * b j ^ 2 = ∑ j ∈ s, C * (f j * b j ^ 2) := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ s, κ * (f j * a j * b j) := Finset.sum_le_sum hj
    _ = κ * ∑ j ∈ s, f j * a j * b j := (Finset.mul_sum _ _ _).symm
    _ ≤ κ * (κ * d) := Nat.mul_le_mul_left _ hdim
    _ = κ ^ 2 * d := by ring

section DivisionGenerators

open Module

/-- **Generation over a division algebra of endomorphisms.** Let `A ≤ End_K(H)` be a subalgebra
of dimension `f` over a finite field `K` in which every nonzero element is surjective. Then `A`
is a division ring, `H` is an `A`-vector space, `f ∣ dim_K H`, and `H` has `dim_K H / f`
elements `φ_i` such that an endomorphism commuting with `A` is determined by its values on the
`φ_i`. -/
theorem division_generators {K H : Type*} [Field K] [Finite K] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] [Nontrivial H] (A : Subalgebra K (Module.End K H))
    (hA : ∀ T ∈ A, T ≠ 0 → Function.Surjective T) :
    finrank K A * (finrank K H / finrank K A) = finrank K H ∧
    ∃ φ : Fin (finrank K H / finrank K A) → H,
      ∀ P P' : Module.End K H, (∀ T ∈ A, P * T = T * P) → (∀ T ∈ A, P' * T = T * P') →
        (∀ i, P (φ i) = P' (φ i)) → P = P' := by
  classical
  have hnzd : NoZeroDivisors A := ⟨fun {a b} hab => by
    by_cases hb : b = 0
    · exact Or.inr hb
    · left
      apply Subtype.ext
      apply LinearMap.ext
      intro ψ
      obtain ⟨χ, rfl⟩ := hA b.1 b.2 (fun h => hb (Subtype.ext h)) ψ
      exact LinearMap.congr_fun (congrArg Subtype.val hab) χ⟩
  have hdom : IsDomain A := NoZeroDivisors.to_isDomain A
  have : Finite H := Module.finite_of_finite K
  have : Finite (Module.End K H) := Module.finite_of_finite K
  have : Fintype A := Fintype.ofFinite A
  let _ : DivisionRing A := Fintype.divisionRingOfIsDomain A
  have htower := Module.finrank_mul_finrank K A H
  have hfpos : 0 < finrank K A := Module.finrank_pos
  have hdiv : finrank K H / finrank K A = finrank A H := by
    rw [← htower, Nat.mul_div_cancel_left _ hfpos]
  refine ⟨by rw [hdiv, htower], ?_⟩
  let bas := Module.finBasis A H
  refine ⟨fun i => bas (Fin.cast hdiv i), fun P P' hP hP' hPP' => ?_⟩
  let toA (Q : Module.End K H) (hQ : ∀ T ∈ A, Q * T = T * Q) : H →ₗ[A] H :=
    { toFun := Q
      map_add' := Q.map_add
      map_smul' := fun T ψ => by
        show Q ((T : Module.End K H) ψ) = (T : Module.End K H) (Q ψ)
        exact LinearMap.congr_fun (hQ T.1 T.2) ψ }
  have h := bas.ext (f₁ := toA P hP) (f₂ := toA P' hP') fun i => by
    show P (bas i) = P' (bas i)
    simpa using hPP' (Fin.cast hdiv.symm i)
  exact LinearMap.ext fun ψ => LinearMap.congr_fun h ψ


/-- **A basis over a division algebra of endomorphisms.** With `A` as in `division_generators`
and `f · m = dim_K H` (`f = dim_K A`), `H` has `m` elements `φ_i` that are linearly independent
over `A`: `Σ_i c_i(φ_i) = 0` with `c_i ∈ A` forces every `c_i = 0`. -/
theorem division_basis {K H : Type*} [Field K] [Finite K] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] [Nontrivial H] (A : Subalgebra K (Module.End K H))
    (hA : ∀ T ∈ A, T ≠ 0 → Function.Surjective T) (m : ℕ)
    (hm : finrank K A * m = finrank K H) :
    ∃ φ : Fin m → H, ∀ c : Fin m → Module.End K H, (∀ i, c i ∈ A) →
      ∑ i, c i (φ i) = 0 → ∀ i, c i = 0 := by
  classical
  have hnzd : NoZeroDivisors A := ⟨fun {a b} hab => by
    by_cases hb : b = 0
    · exact Or.inr hb
    · left
      apply Subtype.ext
      apply LinearMap.ext
      intro ψ
      obtain ⟨χ, rfl⟩ := hA b.1 b.2 (fun h => hb (Subtype.ext h)) ψ
      exact LinearMap.congr_fun (congrArg Subtype.val hab) χ⟩
  have hdom : IsDomain A := NoZeroDivisors.to_isDomain A
  have : Finite H := Module.finite_of_finite K
  have : Finite (Module.End K H) := Module.finite_of_finite K
  have : Fintype A := Fintype.ofFinite A
  let _ : DivisionRing A := Fintype.divisionRingOfIsDomain A
  have htower := Module.finrank_mul_finrank K A H
  have hfpos : 0 < finrank K A := Module.finrank_pos
  have hdiv : m = finrank A H := by
    have : finrank K A * m = finrank K A * finrank A H := by rw [hm, htower]
    exact Nat.eq_of_mul_eq_mul_left hfpos this
  let bas := Module.finBasis A H
  refine ⟨fun i => bas (Fin.cast hdiv i), fun c hc hsum i => ?_⟩
  let c' : Fin (finrank A H) → A := fun k => ⟨c (Fin.cast hdiv.symm k), hc _⟩
  have hsum' : ∑ k, c' k • bas k = 0 := by
    rw [← hsum]
    refine Fintype.sum_equiv (finCongr hdiv.symm) _ _ fun k => ?_
    rfl
  have h0 := Fintype.linearIndependent_iff.1 bas.linearIndependent c' hsum' (Fin.cast hdiv i)
  have := congrArg Subtype.val h0
  simpa [c'] using this

end DivisionGenerators

section SchurGenerators

open Module

variable {K X V G : Type*} [Field K] [Finite K] [AddCommGroup X] [Module K X]
  [FiniteDimensional K X] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (ρ : G → Module.End K X) (σ : G → Module.End K V)

/-- The equivariant linear maps `X → V`. -/
def eqvMaps : Submodule K (X →ₗ[K] V) where
  carrier := {ψ | ∀ g x, ψ (ρ g x) = σ g (ψ x)}
  add_mem' hψ hχ g x := by simp [hψ g x, hχ g x]
  zero_mem' g x := by simp
  smul_mem' a ψ hψ g x := by simp [hψ g x]

/-- The intertwiners of `ρ`. -/
def intMaps : Submodule K (Module.End K X) where
  carrier := {k | ∀ g x, k (ρ g x) = ρ g (k x)}
  add_mem' hk hl g x := by simp [hk g x, hl g x]
  zero_mem' g x := by simp
  smul_mem' a k hk g x := by simp [hk g x]

variable {ρ σ}

omit [Finite K] in
/-- Schur's lemma: a nonzero intertwiner of an irreducible action is bijective. -/
theorem intMaps_bijective
    (hirr : ∀ W : Submodule K X, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    {k : Module.End K X} (hk : k ∈ intMaps ρ) (hk0 : k ≠ 0) : Function.Bijective k := by
  have hinv : ∀ g, ∀ v ∈ LinearMap.ker k, ρ g v ∈ LinearMap.ker k := by
    intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hk g v, hv, map_zero]
  rcases hirr _ hinv with h | h
  · have hinj : Function.Injective k := LinearMap.ker_eq_bot.1 h
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  · exact absurd (LinearMap.ker_eq_top.1 h) hk0

variable (ρ σ) in
/-- Precomposition `ψ ↦ ψ ∘ k` by an intertwiner. -/
def precomp (k : intMaps ρ) : Module.End K (eqvMaps ρ σ) where
  toFun ψ := ⟨ψ.1 ∘ₗ k.1, fun g x => by
    simp only [LinearMap.comp_apply]
    rw [k.2 g x]; exact ψ.2 g _⟩
  map_add' ψ χ := Subtype.ext (LinearMap.add_comp _ _ _)
  map_smul' a ψ := Subtype.ext (LinearMap.smul_comp _ _ _)

omit [Finite K] [FiniteDimensional K X] [FiniteDimensional K V] in
theorem precomp_apply (k : intMaps ρ) (ψ : eqvMaps ρ σ) :
    ((precomp ρ σ k ψ : eqvMaps ρ σ) : X →ₗ[K] V) = ψ.1 ∘ₗ k.1 := rfl

variable (ρ σ) in
/-- Precomposition as a linear map. -/
def precompLin : intMaps ρ →ₗ[K] Module.End K (eqvMaps ρ σ) where
  toFun := precomp ρ σ
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' _ _ := LinearMap.ext fun _ => Subtype.ext (LinearMap.comp_smul _ _ _)

omit [Finite K] [FiniteDimensional K X] [FiniteDimensional K V] in
theorem comp_mem_intMaps (k l : intMaps ρ) : l.1 ∘ₗ k.1 ∈ intMaps ρ := fun g x => by
  simp only [LinearMap.comp_apply]; rw [k.2 g x]; exact l.2 g _

omit [Finite K] [FiniteDimensional K X] [FiniteDimensional K V] in
theorem one_mem_intMaps : (1 : Module.End K X) ∈ intMaps ρ := fun _ _ => rfl

variable (ρ σ) in
/-- The algebra of precompositions by intertwiners, a copy of `End_G(X)^op` acting on
`Hom_G(X, V)`. -/
def precompAlg : Subalgebra K (Module.End K (eqvMaps ρ σ)) where
  carrier := Set.range (precomp ρ σ)
  mul_mem' := by
    rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨⟨_, comp_mem_intMaps k l⟩, LinearMap.ext fun ψ => Subtype.ext rfl⟩
  one_mem' := ⟨⟨1, one_mem_intMaps⟩, LinearMap.ext fun ψ => Subtype.ext rfl⟩
  add_mem' := by
    rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, map_add (precompLin ρ σ) k l⟩
  zero_mem' := ⟨0, map_zero (precompLin ρ σ)⟩
  algebraMap_mem' a := ⟨a • ⟨1, one_mem_intMaps⟩, by
    rw [show precomp ρ σ (a • ⟨1, one_mem_intMaps⟩) = precompLin ρ σ (a • ⟨1, one_mem_intMaps⟩)
      from rfl, map_smul, Algebra.algebraMap_eq_smul_one]
    congr 1⟩


variable (ρ) in
/-- Postcomposition `ψ ↦ c ∘ ψ` by an endomorphism commuting with `σ`. -/
def postcomp (c : Module.End K V) (hc : ∀ g v, c (σ g v) = σ g (c v)) :
    Module.End K (eqvMaps ρ σ) where
  toFun ψ := ⟨c ∘ₗ ψ.1, fun g x => by
    simp only [LinearMap.comp_apply]
    rw [ψ.2 g x, hc]⟩
  map_add' ψ χ := Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' a ψ := Subtype.ext (LinearMap.comp_smul _ _ _)

/-- **Generation of `Hom_G(X, V)` over `End_G(X)`** (`app:matrix-factor-cover`, `lem:multiplicity-bound`). If `X`
is irreducible and `End_G(X)` has dimension `f`, then `H = Hom_G(X, V)` is a vector space over
the division ring `End_G(X)` (acting by precomposition), so `f ∣ dim H`, and `H` has
`dim H / f` generators `φ_i`: an endomorphism of `V` commuting with `G` is determined on `H` by
its values on the `φ_i`. -/
theorem schur_generators
    (hirr : ∀ W : Submodule K X, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    {f : ℕ} (B : Fin f → Module.End K X) (hB : LinearIndependent K B)
    (hBint : ∀ i, B i ∈ intMaps ρ) (hspan : ∀ e ∈ intMaps ρ, e ∈ Submodule.span K (Set.range B))
    [Nontrivial (eqvMaps ρ σ)] :
    f * (finrank K (eqvMaps ρ σ) / f) = finrank K (eqvMaps ρ σ) ∧
    ∃ φ : Fin (finrank K (eqvMaps ρ σ) / f) → eqvMaps ρ σ,
      ∀ c c' : Module.End K V, (∀ g v, c (σ g v) = σ g (c v)) → (∀ g v, c' (σ g v) = σ g (c' v)) →
        (∀ i, c ∘ₗ (φ i).1 = c' ∘ₗ (φ i).1) → ∀ ψ : eqvMaps ρ σ, c ∘ₗ ψ.1 = c' ∘ₗ ψ.1 := by
  classical
  have hE : intMaps ρ = Submodule.span K (Set.range B) := le_antisymm (fun e he => hspan e he)
    (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hBint i))
  have hfinE : finrank K (intMaps ρ) = f := by
    rw [hE, finrank_span_eq_card hB, Fintype.card_fin]
  have hpre_inj : Function.Injective (precompLin ρ σ) := by
    refine (injective_iff_map_eq_zero (precompLin ρ σ)).2 fun k hk => ?_
    by_contra hk0
    have hb := intMaps_bijective hirr k.2 (fun h => hk0 (Subtype.ext h))
    obtain ⟨ψ, hψ⟩ := exists_ne (0 : eqvMaps ρ σ)
    apply hψ
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hb.2 y
    exact LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun hk ψ)) x
  set H := eqvMaps ρ σ
  set K' := precompAlg ρ σ
  -- nonzero elements of `K'` are surjective
  have hsurj : ∀ T : K', T ≠ 0 → Function.Surjective (T : Module.End K H) := by
    intro T hT
    obtain ⟨k, hk⟩ := T.2
    have hk0 : k.1 ≠ 0 := fun h => hT (Subtype.ext (by
      rw [← hk, show k = 0 from Subtype.ext h]
      exact map_zero (precompLin ρ σ)))
    have hb := intMaps_bijective hirr k.2 hk0
    let kinv : Module.End K X := (LinearEquiv.ofBijective k.1 hb).symm.toLinearMap
    have hkk : ∀ x, k.1 (kinv x) = x := fun x =>
      (LinearEquiv.ofBijective k.1 hb).apply_symm_apply x
    have hkinv : kinv ∈ intMaps ρ := fun g x => by
      apply hb.1
      rw [hkk, k.2 g, hkk]
    intro ψ
    refine ⟨precomp ρ σ ⟨kinv, hkinv⟩ ψ, ?_⟩
    rw [← hk]
    apply Subtype.ext; apply LinearMap.ext; intro x
    show ψ.1 (kinv (k.1 x)) = ψ.1 x
    congr 1
    apply hb.1
    rw [hkk]
  have hfinK' : finrank K K' = f := by
    have h1 : Subalgebra.toSubmodule K' = LinearMap.range (precompLin ρ σ) := by
      ext T; exact Iff.rfl
    rw [← Subalgebra.finrank_toSubmodule, h1, LinearMap.finrank_range_of_inj hpre_inj, hfinE]
  have hgen := division_generators K' fun T hT h0 =>
    hsurj ⟨T, hT⟩ fun h => h0 (congrArg Subtype.val h)
  rw [hfinK'] at hgen
  obtain ⟨hmul, φ, hφ⟩ := hgen
  refine ⟨hmul, φ, fun c c' hc hc' hcc' ψ => ?_⟩
  have hcomm : ∀ (d : Module.End K V) (hd : ∀ g v, d (σ g v) = σ g (d v)), ∀ T ∈ K',
      postcomp ρ d hd * T = T * postcomp ρ d hd := by
    rintro d hd _ ⟨k, rfl⟩
    exact LinearMap.ext fun ψ => Subtype.ext rfl
  have h := hφ (postcomp ρ c hc) (postcomp ρ c' hc') (hcomm c hc) (hcomm c' hc')
    (fun i => Subtype.ext (hcc' i))
  exact congrArg Subtype.val (LinearMap.congr_fun h ψ)

/-- **A basis of `Hom_G(X, V)` over `End_G(X)`** (`app:matrix-factor-cover`). If `X` is irreducible,
`End_G(X)` has dimension `f` and `f · m = dim Hom_G(X, V)`, then `Hom_G(X, V)` has `m` elements
`φ_i` independent over `End_G(X)`: `Σ_i φ_i ∘ e_i = 0` with intertwiners `e_i` forces every
`e_i = 0`. -/
theorem schur_basis
    (hirr : ∀ W : Submodule K X, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    {f : ℕ} (B : Fin f → Module.End K X) (hB : LinearIndependent K B)
    (hBint : ∀ i, B i ∈ intMaps ρ) (hspan : ∀ e ∈ intMaps ρ, e ∈ Submodule.span K (Set.range B))
    [Nontrivial (eqvMaps ρ σ)] (m : ℕ) (hm : f * m = finrank K (eqvMaps ρ σ)) :
    ∃ φ : Fin m → eqvMaps ρ σ, ∀ e : Fin m → Module.End K X, (∀ i, e i ∈ intMaps ρ) →
      ∑ i, (φ i).1 ∘ₗ e i = 0 → ∀ i, e i = 0 := by
  classical
  have hE : intMaps ρ = Submodule.span K (Set.range B) := le_antisymm (fun e he => hspan e he)
    (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hBint i))
  have hfinE : finrank K (intMaps ρ) = f := by
    rw [hE, finrank_span_eq_card hB, Fintype.card_fin]
  have hpre_inj : Function.Injective (precompLin ρ σ) := by
    refine (injective_iff_map_eq_zero (precompLin ρ σ)).2 fun k hk => ?_
    by_contra hk0
    have hb := intMaps_bijective hirr k.2 (fun h => hk0 (Subtype.ext h))
    obtain ⟨ψ, hψ⟩ := exists_ne (0 : eqvMaps ρ σ)
    apply hψ
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hb.2 y
    exact LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun hk ψ)) x
  set H := eqvMaps ρ σ
  set K' := precompAlg ρ σ
  have hsurj : ∀ T : K', T ≠ 0 → Function.Surjective (T : Module.End K H) := by
    intro T hT
    obtain ⟨k, hk⟩ := T.2
    have hk0 : k.1 ≠ 0 := fun h => hT (Subtype.ext (by
      rw [← hk, show k = 0 from Subtype.ext h]
      exact map_zero (precompLin ρ σ)))
    have hb := intMaps_bijective hirr k.2 hk0
    let kinv : Module.End K X := (LinearEquiv.ofBijective k.1 hb).symm.toLinearMap
    have hkk : ∀ x, k.1 (kinv x) = x := fun x =>
      (LinearEquiv.ofBijective k.1 hb).apply_symm_apply x
    have hkinv : kinv ∈ intMaps ρ := fun g x => by
      apply hb.1
      rw [hkk, k.2 g, hkk]
    intro ψ
    refine ⟨precomp ρ σ ⟨kinv, hkinv⟩ ψ, ?_⟩
    rw [← hk]
    apply Subtype.ext; apply LinearMap.ext; intro x
    show ψ.1 (kinv (k.1 x)) = ψ.1 x
    congr 1
    apply hb.1
    rw [hkk]
  have hfinK' : finrank K K' = f := by
    have h1 : Subalgebra.toSubmodule K' = LinearMap.range (precompLin ρ σ) := by
      ext T; exact Iff.rfl
    rw [← Subalgebra.finrank_toSubmodule, h1, LinearMap.finrank_range_of_inj hpre_inj, hfinE]
  obtain ⟨φ, hφ⟩ := division_basis K' (fun T hT h0 =>
    hsurj ⟨T, hT⟩ fun h => h0 (congrArg Subtype.val h)) m (by rw [hfinK', hm])
  refine ⟨φ, fun e he hsum i => ?_⟩
  have h1 := hφ (fun i => precomp ρ σ ⟨e i, he i⟩) (fun i => ⟨⟨e i, he i⟩, rfl⟩) (by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [precomp_apply, ZeroMemClass.coe_zero]
    exact hsum) i
  have h2 : precompLin ρ σ ⟨e i, he i⟩ = 0 := h1
  have := hpre_inj (h2.trans (map_zero _).symm)
  exact congrArg Subtype.val this

end SchurGenerators

section MultiplicityCentraliser

open Module

variable {p n : ℕ} [Fact p.Prime] {D : Subgroup (GLin (ZMod p) (Vec p n))}

/-- The tensor map `β(·, m)` as a linear map. -/
noncomputable def tensorLin (n nx nm : ℕ) (tv : List FVec) (m : Vec p nm) :
    Vec p nx →ₗ[ZMod p] Vec p n where
  toFun x := tensorMap n nx nm tv x m
  map_add' x y := by
    simp only [tensorMap, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [tensorMap, Pi.smul_apply, smul_eq_mul, mul_assoc, ← smul_smul, Finset.smul_sum,
      RingHom.id_apply]

theorem tensorMap_add_right (n nx nm : ℕ) (tv : List FVec) (x : Vec p nx) (m m' : Vec p nm) :
    tensorMap n nx nm tv x (m + m') = tensorMap n nx nm tv x m + tensorMap n nx nm tv x m' := by
  simp only [tensorMap, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

theorem tensorMap_smul_right (n nx nm : ℕ) (tv : List FVec) (x : Vec p nx) (a : ZMod p)
    (m : Vec p nm) :
    tensorMap n nx nm tv x (a • m) = a • tensorMap n nx nm tv x m := by
  simp only [tensorMap, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  congr 1; funext α; congr 1; funext β; ring_nf

/-- The action of `D` on `X` through `ρ`, as endomorphisms. -/
def actX {nx : ℕ} (ρ : D →* GLin (ZMod p) (Vec p nx)) (g : D) : Module.End (ZMod p) (Vec p nx) :=
  (ρ g : Vec p nx →ₗ[ZMod p] Vec p nx)

/-- The action of `D` on `V_D`, as endomorphisms. -/
def actV (D : Subgroup (GLin (ZMod p) (Vec p n))) (g : D) : Module.End (ZMod p) (Vec p n) :=
  ((g : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n)

/-- **`lem:multiplicity-bound`**, one isotypic type (`app:matrix-factor-cover`, `lem:multiplicity-bound`). The
equivariant maps `H = Hom_{F_p[D]}(X, V_D) ≅ M` have `p^{nm}` elements, and `H` is generated as a
module over `K = End_{F_p[D]}(X)` by `nm / f` elements `φ_i`: an endomorphism of `V_D` commuting
with `D` is determined on the image of `β` by its values on the `φ_i`. -/
theorem type_generators {f nx nm : ℕ} {tv : List FVec} {gens : List FMat}
    (ρ : D →* GLin (ZMod p) (Vec p nx)) (hT : TypeOK n D (f, nx, nm, tv, gens) ρ) :
    Nat.card (eqvMaps (actX ρ) (actV D)) = p ^ nm ∧
    ∃ φ : Fin (nm / f) → eqvMaps (actX ρ) (actV D),
      ∀ c c' : Module.End (ZMod p) (Vec p n),
        (∀ g v, c (actV D g v) = actV D g (c v)) → (∀ g v, c' (actV D g v) = actV D g (c' v)) →
        (∀ i, c ∘ₗ (φ i).1 = c' ∘ₗ (φ i).1) →
        ∀ x m, c (tensorMap n nx nm tv x m) = c' (tensorMap n nx nm tv x m) := by
  classical
  obtain ⟨-, -, -, -, hnm1⟩ := hT.dims
  set H := eqvMaps (actX ρ) (actV D)
  -- `M ≅ H`
  let ι : Vec p nm →ₗ[ZMod p] H :=
    { toFun m := ⟨tensorLin n nx nm tv m, fun g x => (hT.equivariant g x m).symm⟩
      map_add' m m' := Subtype.ext (LinearMap.ext fun x => tensorMap_add_right n nx nm tv x m m')
      map_smul' a m := Subtype.ext (LinearMap.ext fun x => tensorMap_smul_right n nx nm tv x a m) }
  have hιinj : Function.Injective ι := by
    refine (injective_iff_map_eq_zero ι).2 fun m hm => hT.hom.1 m fun x => ?_
    exact LinearMap.congr_fun (congrArg Subtype.val hm) x
  have hιsurj : Function.Surjective ι := by
    intro ψ
    obtain ⟨m, hm⟩ := hT.hom.2 ψ.1 ψ.2
    exact ⟨m, Subtype.ext (LinearMap.ext fun x => (hm x).symm)⟩
  let eι := LinearEquiv.ofBijective ι ⟨hιinj, hιsurj⟩
  have hcard : Nat.card H = p ^ nm := by
    rw [← Nat.card_congr eι.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  refine ⟨hcard, ?_⟩
  have hfinH : finrank (ZMod p) H = nm := by
    rw [← eι.finrank_eq, Module.finrank_fin_fun]
  have hHnt : Nontrivial H := by
    have : Nontrivial (Vec p nm) := by
      have : Nonempty (Fin nm) := ⟨⟨0, hnm1⟩⟩
      infer_instance
    exact eι.toEquiv.symm.nontrivial
  have hirr : ∀ W : Submodule (ZMod p) (Vec p nx), (∀ g, ∀ v ∈ W, actX ρ g v ∈ W) →
      W = ⊥ ∨ W = ⊤ := fun W hW => by
    refine hT.irreducible.2 W ?_ bot_le le_top
    rintro _ ⟨g, rfl⟩ v hv
    exact hW g v hv
  obtain ⟨B, hB, hBint, hspan⟩ := hT.endDim
  have hgen := schur_generators (σ := actV D) hirr B hB hBint hspan
  rw [hfinH] at hgen
  obtain ⟨-, φ, hφ⟩ := hgen
  refine ⟨φ, fun c c' hc hc' hcc' x m => ?_⟩
  have := hφ c c' hc hc' hcc' (ι m)
  exact LinearMap.congr_fun this x

/-- **A basis of one isotypic type** (`app:matrix-factor-cover`): `Hom_{F_p[D]}(X, V_D) ≅ M` has
`b = nm / f` elements independent over `K = End_{F_p[D]}(X)`. -/
theorem type_basis {f nx nm : ℕ} {tv : List FVec} {gens : List FMat}
    (ρ : D →* GLin (ZMod p) (Vec p nx)) (hT : TypeOK n D (f, nx, nm, tv, gens) ρ) :
    ∃ φ : Fin (nm / f) → eqvMaps (actX ρ) (actV D),
      ∀ e : Fin (nm / f) → Module.End (ZMod p) (Vec p nx), (∀ i, e i ∈ intMaps (actX ρ)) →
        ∑ i, (φ i).1 ∘ₗ e i = 0 → ∀ i, e i = 0 := by
  classical
  obtain ⟨-, -, hfm, -, hnm1⟩ := hT.dims
  set H := eqvMaps (actX ρ) (actV D)
  let ι : Vec p nm →ₗ[ZMod p] H :=
    { toFun m := ⟨tensorLin n nx nm tv m, fun g x => (hT.equivariant g x m).symm⟩
      map_add' m m' := Subtype.ext (LinearMap.ext fun x => tensorMap_add_right n nx nm tv x m m')
      map_smul' a m := Subtype.ext (LinearMap.ext fun x => tensorMap_smul_right n nx nm tv x a m) }
  have hιinj : Function.Injective ι := by
    refine (injective_iff_map_eq_zero ι).2 fun m hm => hT.hom.1 m fun x => ?_
    exact LinearMap.congr_fun (congrArg Subtype.val hm) x
  have hιsurj : Function.Surjective ι := by
    intro ψ
    obtain ⟨m, hm⟩ := hT.hom.2 ψ.1 ψ.2
    exact ⟨m, Subtype.ext (LinearMap.ext fun x => (hm x).symm)⟩
  let eι := LinearEquiv.ofBijective ι ⟨hιinj, hιsurj⟩
  have hfinH : finrank (ZMod p) H = nm := by
    rw [← eι.finrank_eq, Module.finrank_fin_fun]
  have hHnt : Nontrivial H := by
    have : Nontrivial (Vec p nm) := by
      have : Nonempty (Fin nm) := ⟨⟨0, hnm1⟩⟩
      infer_instance
    exact eι.toEquiv.symm.nontrivial
  have hirr : ∀ W : Submodule (ZMod p) (Vec p nx), (∀ g, ∀ v ∈ W, actX ρ g v ∈ W) →
      W = ⊥ ∨ W = ⊤ := fun W hW => by
    refine hT.irreducible.2 W ?_ bot_le le_top
    rintro _ ⟨g, rfl⟩ v hv
    exact hW g v hv
  obtain ⟨B, hB, hBint, hspan⟩ := hT.endDim
  exact schur_basis (σ := actV D) hirr B hB hBint hspan (nm / f)
    (by rw [hfinH, Nat.mul_div_cancel' hfm])

end MultiplicityCentraliser

section Bounds

variable (J : MultiplicityInst)

/-- **`lem:multiplicity-bound`**, the centraliser bound (`lem:multiplicity-bound`, proof of `lem:multiplicity-bound`): `|C_{GL(V_D)}(D)| = ∏_j |GL(b_j, K_j)| ≤ p^{Σ_j f_j b_j²}`, where
`f_j b_j² = nm_j · (nm_j / f_j)`. Together with `lem_multiplicity_bound_arith` this gives
`|C_{GL(V_D)}(D)| ≤ p^{κ² d / C_*}` under the hypotheses of the lemma. Proof: an element `c` of
the centraliser is determined by the maps `c ∘ φ_{j,i}`, where the `φ_{j,i}` are
`b_j = nm_j / f_j` generators of `Hom_{F_p[D]}(X_j, V_D) ≅ M_j` over the division ring
`End_{F_p[D]}(X_j)` (`type_generators`), and each `c ∘ φ_{j,i}` lies in a set of `p^{nm_j}`
elements. -/
theorem lem_multiplicity_bound (hJ : J.Valid) :
    Nat.card {c : GLin (ZMod J.p) (Vec J.p J.n) // ∀ g ∈ J.D, c * g = g * c} ≤
      J.p ^ (J.types.map fun t => t.2.2.1 * (t.2.2.1 / t.1)).sum := by
  classical
  have : Fact J.p.Prime := ⟨hJ.prime⟩
  obtain ⟨ρs, -, hdec⟩ := hJ.decomp
  have hgen := fun j : Fin J.types.length => type_generators (ρs j) (hdec.types_ok j)
  choose hcard φ hφ using hgen
  have hcomm : ∀ c : {c : GLin (ZMod J.p) (Vec J.p J.n) // ∀ g ∈ J.D, c * g = g * c},
      ∀ g v, (c.1 : Module.End (ZMod J.p) (Vec J.p J.n)) (actV J.D g v) =
        actV J.D g ((c.1 : Module.End (ZMod J.p) (Vec J.p J.n)) v) := fun c g v =>
    LinearMap.congr_fun (congrArg Units.val (c.2 g g.2)) v
  let Φ : {c : GLin (ZMod J.p) (Vec J.p J.n) // ∀ g ∈ J.D, c * g = g * c} →
      ((j : Fin J.types.length) → Fin (J.types[j].2.2.1 / J.types[j].1) →
        eqvMaps (actX (ρs j)) (actV J.D)) :=
    fun c j i => postcomp (actX (ρs j)) _ (hcomm c) (φ j i)
  have hΦ : Function.Injective Φ := by
    intro c c' hcc'
    have h1 : ∀ (j : Fin J.types.length) x m, (c.1 : Module.End (ZMod J.p) (Vec J.p J.n))
        (tensorMap J.n _ _ J.types[j].2.2.2.1 x m) =
        (c'.1 : Module.End (ZMod J.p) (Vec J.p J.n)) (tensorMap J.n _ _ J.types[j].2.2.2.1 x m) :=
      fun j => hφ j _ _ (hcomm c) (hcomm c') fun i =>
        congrArg Subtype.val (congrFun (congrFun hcc' j) i)
    have h2 : (⊤ : Submodule (ZMod J.p) (Vec J.p J.n)) ≤
        LinearMap.eqLocus (c.1 : Module.End (ZMod J.p) (Vec J.p J.n)) c'.1 := by
      rw [← hdec.span]
      refine iSup_le fun j => Submodule.span_le.2 ?_
      rintro _ ⟨xm, rfl⟩
      exact h1 j xm.1 xm.2
    apply Subtype.ext; apply Units.ext
    exact LinearMap.ext fun v => h2 (Submodule.mem_top (x := v))
  have : ∀ j, Finite (eqvMaps (actX (ρs j)) (actV J.D)) := fun j =>
    Nat.finite_of_card_ne_zero (by rw [hcard j]; exact pow_ne_zero _ hJ.prime.ne_zero)
  refine (Nat.card_le_card_of_injective Φ hΦ).trans (le_of_eq ?_)
  rw [Nat.card_pi]
  simp only [Nat.card_fun, Nat.card_fin, hcard, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

/-- The selected classical hypothesis of `lem:multiplicity-bound`: `D` is
a central product of quasisimple groups `Q_i` with `|Q_i/Z(Q_i)| > p^{C_* d}`, and every `X_j`
is a natural module (or a dual) of a classical group in characteristic `p`. -/
def SelectedClassical (C_star : ℕ) : Prop :=
  (∃ (r : ℕ) (Q : Fin r → Subgroup (GLin (ZMod J.p) (Vec J.p J.n))),
    (∀ i, IsQuasisimple (Q i)) ∧
    (∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y = y * x) ∧ J.D = ⨆ i, Q i ∧
    ∀ i, J.p ^ (C_star * J.d) < Nat.card (Q i ⧸ Subgroup.center (Q i))) ∧
  ∀ ρs : (j : Fin J.types.length) → J.D →* GLin (ZMod J.p) (Vec J.p J.types[j].2.1),
    (∀ j, LinOnGens J.Dgens J.types[j].2.2.2.2 (ρs j)) →
    ∀ j, IsClassicalNatural 0 0 ((Units.coeHom _).comp (ρs j))

/-- **`lem:multiplicity-bound`**, the dimension of the decomposition (`sec:matrix-selected`, used
at `lem:multiplicity-bound`): `dim_{F_p} V_D = Σ_j f_j a_j b_j`; we need `Σ_j nx_j · (nm_j / f_j) ≤ n`. The type
`X_j` occurs in `V_D` with multiplicity `b_j = nm_j / f_j = dim_{K_j} Hom_{F_p[D]}(X_j, V_D)`,
and the distinct types contribute independent isotypic components.

Proof: choose `End_{F_p[D]}(X_j)`-bases `φ_{j,i}` of the `Hom_{F_p[D]}(X_j, V_D)`
(`type_basis`); the evaluation map `⊕_j X_j^{b_j} → V_D` is injective, since a simple
submodule of its kernel would be isomorphic to some `X_j`, project trivially to the other types
(they are pairwise non-isomorphic) and give an `End(X_j)`-linear relation among the `φ_{j,i}`. -/
theorem decomp_dim_le {p n : ℕ} [Fact p.Prime] {D : Subgroup (GLin (ZMod p) (Vec p n))}
    {types : List TypeData} {ρs : (j : Fin types.length) → D →* GLin (ZMod p) (Vec p types[j].2.1)}
    (hdec : DecompOK n D types ρs) :
    ∑ j : Fin types.length, types[j].2.1 * (types[j].2.2.1 / types[j].1) ≤ n := by
  classical
  let nx : Fin types.length → ℕ := fun j => types[j].2.1
  let b : Fin types.length → ℕ := fun j => types[j].2.2.1 / types[j].1
  have hbas := fun j => type_basis (ρs j) (hdec.types_ok j)
  choose φ hφ using hbas
  let W := (j : Fin types.length) → Fin (b j) → Vec p (nx j)
  -- the evaluation map `Ψ : ⊕_j X_j^{b_j} → V_D`
  let Ψ : W →ₗ[ZMod p] Vec p n := ∑ j, ∑ i : Fin (b j), (φ j i).1 ∘ₗ
    ((LinearMap.proj i : (Fin (b j) → Vec p (nx j)) →ₗ[ZMod p] Vec p (nx j)) ∘ₗ
      (LinearMap.proj j : W →ₗ[ZMod p] (Fin (b j) → Vec p (nx j))))
  have hΨ : ∀ w, Ψ w = ∑ j, ∑ i : Fin (b j), (φ j i).1 (w j i) := fun w => by
    simp [Ψ, LinearMap.sum_apply]
    rfl
  -- the action of `D` on `W`
  let act : D → W → W := fun g w j i => actX (ρs j) g (w j i)
  let Inv : Submodule (ZMod p) W → Prop := fun Y => ∀ g, ∀ w ∈ Y, act g w ∈ Y
  have hΨeq : ∀ g w, Ψ (act g w) = actV D g (Ψ w) := fun g w => by
    rw [hΨ, hΨ, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (φ j i).2 g (w j i)
  have hirr : ∀ j, ∀ U : Submodule (ZMod p) (Vec p (nx j)),
      (∀ g, ∀ v ∈ U, actX (ρs j) g v ∈ U) → U = ⊥ ∨ U = ⊤ := fun j U hU => by
    refine (hdec.types_ok j).irreducible.2 U ?_ bot_le le_top
    rintro _ ⟨g, rfl⟩ v hv
    exact hU g v hv
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    have hKinv : Inv (LinearMap.ker Ψ) := fun g w hw => by
      rw [LinearMap.mem_ker] at hw ⊢
      rw [hΨeq, hw, map_zero]
    obtain ⟨Y, ⟨hYK, hYinv, hYne⟩, hmin⟩ := (wellFounded_lt (α := Submodule (ZMod p) W)).has_min
      {Y | Y ≤ LinearMap.ker Ψ ∧ Inv Y ∧ Y ≠ ⊥} ⟨_, le_rfl, hKinv, hne⟩
    have hYmin : ∀ Z : Submodule (ZMod p) W, Z ≤ Y → Inv Z → Z = ⊥ ∨ Z = Y := by
      intro Z hZY hZ
      by_cases hZb : Z = ⊥
      · exact Or.inl hZb
      · right
        by_contra hZne
        exact hmin Z ⟨hZY.trans hYK, hZ, hZb⟩ (lt_of_le_of_ne hZY hZne)
    obtain ⟨y, hyY, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hYne
    obtain ⟨j, i, hji⟩ : ∃ j i, y j i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hy0 (funext fun j => funext fun i => h j i)
    let π : W →ₗ[ZMod p] Vec p (nx j) :=
      (LinearMap.proj i : (Fin (b j) → Vec p (nx j)) →ₗ[ZMod p] Vec p (nx j)) ∘ₗ
        (LinearMap.proj j : W →ₗ[ZMod p] (Fin (b j) → Vec p (nx j)))
    have hπ : ∀ w, π w = w j i := fun w => rfl
    -- `π` is injective on `Y` and maps it onto `X_j`
    have hπinj : Y ⊓ LinearMap.ker π = ⊥ := by
      rcases hYmin (Y ⊓ LinearMap.ker π) inf_le_left (fun g w hw => ⟨hYinv g w hw.1,
        LinearMap.mem_ker.2 (by
          have h2 : w j i = 0 := LinearMap.mem_ker.1 hw.2
          show actX (ρs j) g (w j i) = 0
          rw [h2, map_zero])⟩) with h | h
      · exact h
      · exfalso
        have : y ∈ Y ⊓ LinearMap.ker π := by rw [h]; exact hyY
        exact hji this.2
    have hπsurj : Y.map π = ⊤ := by
      rcases hirr j (Y.map π) (by
        rintro g _ ⟨w, hw, rfl⟩
        exact ⟨act g w, hYinv g w hw, rfl⟩) with h | h
      · exfalso
        have : π y ∈ Y.map π := ⟨y, hyY, rfl⟩
        rw [h] at this
        exact hji this
      · exact h
    let πY : Y →ₗ[ZMod p] Vec p (nx j) := π.domRestrict Y
    have hπYinj : Function.Injective πY := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro w hw
      have : (w : W) ∈ Y ⊓ LinearMap.ker π := ⟨w.2, hw⟩
      rw [hπinj] at this
      exact (Submodule.mem_bot _).2 (Subtype.ext ((Submodule.mem_bot _).1 this))
    have hπYsurj : Function.Surjective πY := by
      intro x
      have : x ∈ Y.map π := hπsurj ▸ Submodule.mem_top
      obtain ⟨w, hw, rfl⟩ := this
      exact ⟨⟨w, hw⟩, rfl⟩
    let eY := LinearEquiv.ofBijective πY ⟨hπYinj, hπYsurj⟩
    let θ : Vec p (nx j) →ₗ[ZMod p] W := Y.subtype ∘ₗ eY.symm.toLinearMap
    have hθY : ∀ x, θ x ∈ Y := fun x => (eY.symm x).2
    have hπθ : ∀ x, π (θ x) = x := fun x => eY.apply_symm_apply x
    have hθeq : ∀ g x, θ (actX (ρs j) g x) = act g (θ x) := by
      intro g x
      have h1 : act g (θ x) ∈ Y := hYinv g _ (hθY x)
      have h2 : π (act g (θ x)) = actX (ρs j) g x := by
        show actX (ρs j) g ((θ x) j i) = _
        have := hπθ x
        rw [hπ] at this
        rw [this]
      have h3 : πY ⟨θ (actX (ρs j) g x), hθY _⟩ = πY ⟨act g (θ x), h1⟩ := by
        simp only [πY, LinearMap.domRestrict_apply]
        rw [hπθ, h2]
      exact congrArg Subtype.val (hπYinj h3)
    -- coordinates of `θ`
    let c : ∀ j' (i' : Fin (b j')), Module.End (ZMod p) (Vec p (nx j)) →ₗ[ZMod p] _ := fun _ _ =>
      LinearMap.id
    have hcoord : ∀ j' (i' : Fin (b j')), Intertwines (ρs j) (ρs j')
        ((LinearMap.proj i' : (Fin (b j') → Vec p (nx j')) →ₗ[ZMod p] Vec p (nx j')) ∘ₗ
          (LinearMap.proj j' : W →ₗ[ZMod p] (Fin (b j') → Vec p (nx j'))) ∘ₗ θ) := by
      intro j' i' g x
      show (θ ((ρs j g : Vec p (nx j) →ₗ[ZMod p] Vec p (nx j)) x)) j' i' =
        (ρs j' g : Vec p (nx j') →ₗ[ZMod p] Vec p (nx j')) ((θ x) j' i')
      rw [show (ρs j g : Vec p (nx j) →ₗ[ZMod p] Vec p (nx j)) x = actX (ρs j) g x from rfl,
        hθeq]
      rfl
    have hzero : ∀ j', j' ≠ j → ∀ i' : Fin (b j'),
        (LinearMap.proj i' : (Fin (b j') → Vec p (nx j')) →ₗ[ZMod p] Vec p (nx j')) ∘ₗ
          (LinearMap.proj j' : W →ₗ[ZMod p] (Fin (b j') → Vec p (nx j'))) ∘ₗ θ = 0 := by
      intro j' hj' i'
      set e := (LinearMap.proj i' : (Fin (b j') → Vec p (nx j')) →ₗ[ZMod p] Vec p (nx j')) ∘ₗ
          (LinearMap.proj j' : W →ₗ[ZMod p] (Fin (b j') → Vec p (nx j'))) ∘ₗ θ with he
      by_contra he0
      have hint : Intertwines (ρs j) (ρs j') e := hcoord j' i'
      have hker : LinearMap.ker e = ⊥ := by
        rcases hirr j (LinearMap.ker e) (fun g v hv => by
          rw [LinearMap.mem_ker] at hv ⊢
          show e ((ρs j g : Vec p (nx j) →ₗ[ZMod p] Vec p (nx j)) v) = 0
          rw [hint g v, hv, map_zero]) with h | h
        · exact h
        · exact absurd (LinearMap.ker_eq_top.1 h) he0
      have hrange : LinearMap.range e = ⊤ := by
        rcases hirr j' (LinearMap.range e) (by
          rintro g _ ⟨v, rfl⟩
          exact ⟨actX (ρs j) g v, hint g v⟩) with h | h
        · exact absurd (LinearMap.range_eq_bot.1 h) he0
        · exact h
      exact hdec.distinct j j' (Ne.symm hj')
        ⟨LinearEquiv.ofBijective e ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.range_eq_top.1 hrange⟩,
          hint⟩
    -- the relation `Σ_{i'} φ_{j,i'} ∘ e_{i'} = 0`
    let e : Fin (b j) → Module.End (ZMod p) (Vec p (nx j)) := fun i' =>
      (LinearMap.proj i' : (Fin (b j) → Vec p (nx j)) →ₗ[ZMod p] Vec p (nx j)) ∘ₗ
        (LinearMap.proj j : W →ₗ[ZMod p] (Fin (b j) → Vec p (nx j))) ∘ₗ θ
    have hrel : ∑ i', (φ j i').1 ∘ₗ e i' = 0 := by
      apply LinearMap.ext
      intro x
      have h0 : Ψ (θ x) = 0 := hYK (hθY x)
      rw [hΨ, Finset.sum_eq_single j] at h0
      · rw [LinearMap.sum_apply, LinearMap.zero_apply]
        exact h0
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun i' _ => ?_
        have := LinearMap.congr_fun (hzero j' hj' i') x
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
          Function.eval, LinearMap.zero_apply] at this
        rw [this, map_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hei := hφ j e (fun i' => hcoord j i') hrel i
    have : e i = LinearMap.id := LinearMap.ext fun x => hπθ x
    rw [this] at hei
    obtain ⟨-, -, -, hnx1, -⟩ := (hdec.types_ok j).dims
    have : Nontrivial (Vec p (nx j)) := by
      have : Nonempty (Fin (nx j)) := ⟨⟨0, hnx1⟩⟩
      infer_instance
    obtain ⟨v, hv⟩ := exists_ne (0 : Vec p (nx j))
    exact hv (LinearMap.congr_fun hei v)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  have hW : Module.finrank (ZMod p) W = ∑ j, b j * nx j := by
    simp [W, Module.finrank_pi_fintype]
  rw [hW] at hle
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hle
  exact mul_comm _ _

/-- **`lem:multiplicity-bound`**, the order of a constituent image (`lem:multiplicity-bound`: "its
image on `X_j` lies in `GL(a_j, K_j)`"): `|ρ(D)| ≤ p^{f a²} = p^{nx · (nx / f)}`, since `ρ(D)`
commutes with the division algebra `K = End_{F_p[D]}(X)` of dimension `f`, and an endomorphism
commuting with `K` is determined by its values on `nx / f` vectors (`division_generators`). -/
theorem type_image_card_le {p n : ℕ} [Fact p.Prime] {D : Subgroup (GLin (ZMod p) (Vec p n))}
    {t : TypeData} {ρ : D →* GLin (ZMod p) (Vec p t.2.1)} (hT : TypeOK n D t ρ) :
    Nat.card ρ.range ≤ p ^ (t.2.1 * (t.2.1 / t.1)) := by
  classical
  obtain ⟨-, -, -, hnx, -⟩ := hT.dims
  have : Nontrivial (Vec p t.2.1) := by
    have : Nonempty (Fin t.2.1) := ⟨⟨0, hnx⟩⟩
    infer_instance
  let act : D → Module.End (ZMod p) (Vec p t.2.1) := actX ρ
  let A : Subalgebra (ZMod p) (Module.End (ZMod p) (Vec p t.2.1)) :=
    { carrier := intMaps act
      mul_mem' := fun {a b} ha hb => comp_mem_intMaps (ρ := act) ⟨b, hb⟩ ⟨a, ha⟩
      one_mem' := one_mem_intMaps
      add_mem' := fun ha hb => (intMaps act).add_mem ha hb
      zero_mem' := (intMaps act).zero_mem
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (intMaps act).smul_mem c one_mem_intMaps }
  have hirr : ∀ W : Submodule (ZMod p) (Vec p t.2.1), (∀ g, ∀ v ∈ W, act g v ∈ W) →
      W = ⊥ ∨ W = ⊤ := fun W hW => by
    refine hT.irreducible.2 W ?_ bot_le le_top
    rintro _ ⟨g, rfl⟩ v hv
    exact hW g v hv
  obtain ⟨B, hB, hBint, hspan⟩ := hT.endDim
  have hAeq : Subalgebra.toSubmodule A = Submodule.span (ZMod p) (Set.range B) :=
    le_antisymm (fun e he => hspan e he)
      (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hBint i))
  have hfinA : Module.finrank (ZMod p) A = t.1 := by
    rw [← Subalgebra.finrank_toSubmodule, hAeq, finrank_span_eq_card hB, Fintype.card_fin]
  have hsurj : ∀ T ∈ A, T ≠ 0 → Function.Surjective T := fun T hT0 h0 =>
    (intMaps_bijective hirr hT0 h0).2
  obtain ⟨-, φ, hφ⟩ := division_generators A hsurj
  let Φ : ρ.range → (Fin (Module.finrank (ZMod p) (Vec p t.2.1) /
      Module.finrank (ZMod p) A) → Vec p t.2.1) := fun g i =>
    ((g : GLin (ZMod p) (Vec p t.2.1)) : Module.End (ZMod p) (Vec p t.2.1)) (φ i)
  have hcommA : ∀ g : ρ.range, ∀ T ∈ A,
      ((g : GLin (ZMod p) (Vec p t.2.1)) : Module.End (ZMod p) (Vec p t.2.1)) * T =
        T * ((g : GLin (ZMod p) (Vec p t.2.1)) : Module.End (ZMod p) (Vec p t.2.1)) := by
    rintro ⟨_, d, rfl⟩ T hT0
    exact LinearMap.ext fun x => (hT0 d x).symm
  have hΦ : Function.Injective Φ := by
    intro g g' h
    have := hφ _ _ (hcommA g) (hcommA g') fun i => congrFun h i
    exact Subtype.ext (Units.ext this)
  refine (Nat.card_le_card_of_injective Φ hΦ).trans (le_of_eq ?_)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, hfinA,
    Module.finrank_fin_fun]

/-- A classical action in natural coordinates is a homomorphism onto the classical group `T`
with the same kernel, and `|K|^a = |X|`. -/
theorem classical_image {p n nx : ℕ} {D : Subgroup (GLin (ZMod p) (Vec p n))}
    (ρ : D →* GLin (ZMod p) (Vec p nx))
    (hcl : IsClassicalNatural 0 0 ((Units.coeHom _).comp ρ)) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (a : ℕ) (T : Subgroup (GL (Fin a) K))
      (π : D →* GL (Fin a) K), IsClassicalMatrixGroup 0 0 T ∧ π.range = T ∧ π.ker = ρ.ker ∧
      Nat.card (Fin a → K) = Nat.card (Vec p nx) := by
  obtain ⟨K, hK, hKt, hA, a, e, T, hT, h1, h2⟩ := hcl
  choose g hgT hg using h1
  have hgu : ∀ s (h : GL (Fin a) K),
      (∀ y, e ((ρ s : Vec p nx →ₗ[ZMod p] Vec p nx) (e.symm y)) = (h : Matrix _ _ K) *ᵥ y) →
      h = g s := by
    intro s h hh
    apply Units.ext
    apply Matrix.ext_iff_mulVec.2
    intro y
    rw [← hh]
    exact hg s y
  let π : D →* GL (Fin a) K :=
    { toFun := g
      map_one' := (hgu 1 1 fun y => by simp).symm
      map_mul' := fun s t => (hgu (s * t) (g s * g t) fun y => by
        rw [Units.val_mul, ← Matrix.mulVec_mulVec]
        have hs := hg s (e ((ρ t : Vec p nx →ₗ[ZMod p] Vec p nx) (e.symm y)))
        have ht := hg t y
        simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
          LinearEquiv.symm_apply_apply] at hs ht
        rw [← ht, ← hs, map_mul, Units.val_mul, mul_apply_eq_comp]).symm }
  refine ⟨K, hK, hKt, a, T, π, hT, ?_, ?_, ?_⟩
  · ext h
    constructor
    · rintro ⟨s, rfl⟩; exact hgT s
    · intro hh
      obtain ⟨s, hs⟩ := h2 h hh
      exact ⟨s, (hgu s h hs).symm⟩
  · ext s
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    constructor
    · intro h1s
      apply Units.ext
      apply LinearMap.ext
      intro x
      have := hg s (e x)
      simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
        LinearEquiv.symm_apply_apply] at this
      have h1' : g s = 1 := h1s
      rw [h1', Units.val_one, Matrix.one_mulVec] at this
      exact e.injective this
    · intro h1s
      exact (hgu s 1 fun y => by simp [h1s]).symm
  · exact Nat.card_congr e.toEquiv.symm

/-- A homomorphism with commutative image kills the commutator subgroup. -/
theorem commutator_le_ker_of_comm {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : ∀ a b, f a * f b = f b * f a) : commutator G ≤ f.ker := by
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def, hf a b]
  group

set_option maxHeartbeats 400000 in
/-- **`lem:multiplicity-bound`**, the selected factors and their constituents (`lem:multiplicity-bound`). In the setting of `SelectedClassical`, with `C_* ≥ 64 κ` and
`dim V_D ≤ κ d`:

* every type `X_j` has a factor `Q_i` acting nontrivially on it, so the image of `D` on `X_j`
  has order greater than `p^{C_* d}` (a proper normal subgroup of the quasisimple `Q_i` is
  central);
* each factor `Q_i` acts nontrivially on some type `X_{τ i}`, and `τ` is injective; the image of
  `D` on `X_{τ i}` is a classical group `T ≤ GL(a, K)` with `|K|^a = p^{nx_{τ i}}` and `a ≥ 64`
  (from `p^{C_* d} < |T| ≤ |K|^{a²}`), and `Q_i/Z(Q_i) ≅ T/Z(T)`.

The second item uses that `T` is quasisimple (`GroupIso.Cited.kleidmanLiebeck90_classical_quasisimple`):
the images of the commuting factors are normal in `T`, so exactly one is nontrivial and it is
all of `T`. This is the paper's "choose one constituent from each factor". -/
theorem selected_types {p n d κ C_star : ℕ} [Fact p.Prime] {D : Subgroup (GLin (ZMod p) (Vec p n))}
    {types : List TypeData} {ρs : (j : Fin types.length) → D →* GLin (ZMod p) (Vec p types[j].2.1)}
    (hdec : DecompOK n D types ρs) (hn : n ≤ κ * d) (hC : 64 * κ ≤ C_star)
    {r : ℕ} (Q : Fin r → Subgroup (GLin (ZMod p) (Vec p n))) (hQ : ∀ i, IsQuasisimple (Q i))
    (hcomm : ∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y = y * x) (hD : D = ⨆ i, Q i)
    (hbig : ∀ i, p ^ (C_star * d) < Nat.card (Q i ⧸ Subgroup.center (Q i)))
    (hcl : ∀ j, IsClassicalNatural 0 0 ((Units.coeHom _).comp (ρs j))) :
    (∀ j, p ^ (C_star * d) < Nat.card (ρs j).range) ∧
    ∃ τ : Fin r → Fin types.length, Function.Injective τ ∧ ∀ i,
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (a : ℕ) (T : Subgroup (GL (Fin a) K)),
        IsClassicalMatrixGroup 64 0 T ∧ Fintype.card K ^ a = p ^ types[τ i].2.1 ∧
        Nonempty (Q i ⧸ Subgroup.center (Q i) ≃* T ⧸ Subgroup.center T) := by
  classical
  have : Finite (Module.End (ZMod p) (Vec p n)) := Module.finite_of_finite (ZMod p)
  have : Finite (GLin (ZMod p) (Vec p n)) := Finite.of_injective _ Units.val_injective
  have hfinX : ∀ m, Finite (GLin (ZMod p) (Vec p m)) := fun m => by
    have : Finite (Module.End (ZMod p) (Vec p m)) := Module.finite_of_finite (ZMod p)
    exact Finite.of_injective _ Units.val_injective
  have hQD : ∀ i, Q i ≤ D := fun i => hD ▸ le_iSup Q i
  let Kj : Fin types.length → Subgroup (GLin (ZMod p) (Vec p n)) :=
    fun j => (ρs j).ker.map D.subtype
  let ψ : ∀ (j : Fin types.length) (i : Fin r), Q i →* GLin (ZMod p) (Vec p types[j].2.1) :=
    fun j i => (ρs j).comp (Subgroup.inclusion (hQD i))
  have hψker : ∀ j i, ¬ Q i ≤ Kj j → (ψ j i).ker ≤ Subgroup.center (Q i) := by
    intro j i hne
    refine (hQ i).le_center_of_normal inferInstance fun htop => hne ?_
    intro q hq
    have : (⟨q, hq⟩ : Q i) ∈ (ψ j i).ker := htop ▸ Subgroup.mem_top _
    exact ⟨⟨q, hQD i hq⟩, this, rfl⟩
  have hψcard : ∀ j i, ¬ Q i ≤ Kj j → p ^ (C_star * d) < Nat.card (ψ j i).range := by
    intro j i hne
    refine (hbig i).trans_le ?_
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (ψ j i)).toEquiv,
      ← Subgroup.index_eq_card, ← Subgroup.index_eq_card]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Subgroup.index_dvd_of_le (hψker j i hne))
  -- every type has a factor acting nontrivially on it
  have hex : ∀ j, ∃ i, ¬ Q i ≤ Kj j := by
    intro j
    obtain ⟨g, x, hgx⟩ := (hdec.types_ok j).nontrivial
    by_contra h
    simp only [not_exists, not_not] at h
    have hDK : D ≤ Kj j := hD ▸ iSup_le h
    obtain ⟨g', hg', hgg'⟩ := hDK g.2
    have : g' = g := Subtype.ext hgg'
    rw [this] at hg'
    replace hg' : ρs j g = 1 := hg'
    apply hgx
    rw [hg']
    rfl
  have hpartA : ∀ j, p ^ (C_star * d) < Nat.card (ρs j).range := by
    intro j
    obtain ⟨i, hi⟩ := hex j
    refine (hψcard j i hi).trans_le (Nat.card_le_card_of_injective
      (fun y : (ψ j i).range => (⟨y.1, by obtain ⟨q, hq⟩ := y.2; exact ⟨_, hq⟩⟩ : (ρs j).range))
      fun a b h => Subtype.ext (by have := congrArg Subtype.val h; exact this))
  refine ⟨hpartA, ?_⟩
  -- every factor acts nontrivially on some type
  have hexj : ∀ i, ∃ j, ¬ Q i ≤ Kj j := by
    intro i
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨x, hx, y, hy, hxy⟩ := (hQ i).exists_ne_comm
    have htriv : ∀ q ∈ Q i, q = 1 := by
      intro q hq
      have hfix : ∀ (j : Fin types.length) (xm : Vec p types[j].2.1 × Vec p types[j].2.2.1),
          ((q : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n)
          (tensorMap n types[j].2.1 types[j].2.2.1 types[j].2.2.2.1 xm.1 xm.2) =
          tensorMap n types[j].2.1 types[j].2.2.1 types[j].2.2.2.1 xm.1 xm.2 := by
        intro j xm
        obtain ⟨g', hg', hgq⟩ := h j hq
        have := (hdec.types_ok j).equivariant g' xm.1 xm.2
        rw [MonoidHom.mem_ker.1 hg'] at this
        rw [← hgq]
        exact this
      let F : Submodule (ZMod p) (Vec p n) :=
        LinearMap.ker (((q : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) - 1)
      have hF : (⊤ : Submodule (ZMod p) (Vec p n)) ≤ F := by
        rw [← hdec.span]
        refine iSup_le fun j => Submodule.span_le.2 ?_
        rintro _ ⟨xm, rfl⟩
        show _ ∈ LinearMap.ker _
        rw [LinearMap.mem_ker, LinearMap.sub_apply, hfix j xm, one_apply_eq_self, sub_self]
      apply Units.ext
      apply LinearMap.ext
      intro v
      have := hF (Submodule.mem_top (x := v))
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
      exact this
    apply hxy
    rw [htriv x hx, htriv y hy]
  -- the classical images
  have hci := fun j => classical_image (ρs j) (hcl j)
  choose K hK hKt a T π hTcl hπr hπk hcard using hci
  have hnx : ∀ j : Fin types.length, types[j].2.1 ≤ n := fun j => by
    obtain ⟨hf, -, hfm, -, hm⟩ := (hdec.types_ok j).dims
    have h1 : 1 ≤ types[j].2.2.1 / types[j].1 :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hfm) (by omega)
    calc types[j].2.1 ≤ types[j].2.1 * (types[j].2.2.1 / types[j].1) :=
          Nat.le_mul_of_pos_right _ h1
      _ ≤ ∑ k : Fin types.length, types[k].2.1 * (types[k].2.2.1 / types[k].1) :=
          Finset.single_le_sum (f := fun k : Fin types.length =>
            types[k].2.1 * (types[k].2.2.1 / types[k].1)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
      _ ≤ n := decomp_dim_le hdec
  have hx1 : ∀ j : Fin types.length, 1 ≤ types[j].2.1 := fun j =>
    (hdec.types_ok j).dims.2.2.2.1
  have hT64 : ∀ j, IsClassicalMatrixGroup 64 0 (T j) := by
    intro j
    let _ := hK j; let _ := hKt j
    refine ⟨?_, (hTcl j).2⟩
    have hTcard : Nat.card (T j) = Nat.card (ρs j).range := by
      rw [← hπr j, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange (π j)).toEquiv,
        ← Nat.card_congr (QuotientGroup.quotientKerEquivRange (ρs j)).toEquiv]
      exact Nat.card_congr (QuotientGroup.quotientMulEquivOfEq (hπk j)).toEquiv
    have hle : Nat.card (T j) ≤ (p ^ types[j].2.1) ^ a j := by
      have h1 : Nat.card (T j) ≤ Nat.card (GL (Fin (a j)) (K j)) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
      have h2 : Nat.card (GL (Fin (a j)) (K j)) ≤ Nat.card (Matrix (Fin (a j)) (Fin (a j)) (K j)) :=
        Nat.card_le_card_of_injective _ Units.val_injective
      have h3 : Nat.card (Matrix (Fin (a j)) (Fin (a j)) (K j)) = (p ^ types[j].2.1) ^ a j := by
        have := hcard j
        rw [Nat.card_fun, Nat.card_fin, Nat.card_fun, Nat.card_fin, Nat.card_zmod] at this
        show Nat.card (Fin (a j) → Fin (a j) → K j) = _
        rw [Nat.card_fun, Nat.card_fin, Nat.card_fun, Nat.card_fin, this]
      exact h1.trans (h2.trans h3.le)
    have hlt := (hpartA j).trans_le (hTcard.symm.le.trans hle)
    rw [← pow_mul] at hlt
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hlt' := (Nat.pow_lt_pow_iff_right (by omega)).1 hlt
    have hd : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · exfalso
        have h1 := hnx j
        have h2 : n ≤ 0 := by rw [hd0, mul_zero] at hn; exact hn
        have h3 := hx1 j
        omega
      · exact hd0
    have h1 : C_star * d < κ * d * a j :=
      hlt'.trans_le (Nat.mul_le_mul_right _ ((hnx j).trans hn))
    by_contra ha
    rw [not_le] at ha
    have : C_star * d < C_star * d :=
      calc C_star * d < κ * d * a j := h1
        _ ≤ κ * d * 64 := Nat.mul_le_mul_left _ ha.le
        _ = 64 * κ * d := by ring
        _ ≤ C_star * d := Nat.mul_le_mul_right _ hC
    exact lt_irrefl _ this
  have hTq : ∀ j, IsQuasisimple (T j) := fun j => by
    let _ := hK j; let _ := hKt j
    exact GroupIso.Cited.kleidmanLiebeck90_classical_quasisimple (K j) (a j) (T j) (hT64 j)
  -- the image of a factor
  let φ : ∀ j i, Q i →* GL (Fin (a j)) (K j) := fun j i => (π j).comp (Subgroup.inclusion (hQD i))
  have hφker : ∀ j i, (φ j i).ker = (ψ j i).ker := by
    intro j i
    ext q
    simp only [MonoidHom.mem_ker, φ, ψ, MonoidHom.comp_apply]
    rw [← MonoidHom.mem_ker, hπk j, MonoidHom.mem_ker]
  have hφT : ∀ j i, (φ j i).range ≤ T j := fun j i => by
    rintro _ ⟨q, rfl⟩
    rw [← hπr j]; exact ⟨_, rfl⟩
  have hφr : ∀ j i, ¬ Q i ≤ Kj j → (φ j i).range = T j := by
    intro j i hne
    rcases (hTq j).eq_or_commute (hφT j i) (by
      intro t ht x hx
      rw [← hπr j] at ht
      obtain ⟨dd, rfl⟩ := ht
      obtain ⟨q, rfl⟩ := hx
      refine ⟨⟨dd * q * dd⁻¹, factor_normalized Q hcomm (hD ▸ dd.2) i q q.2⟩, ?_⟩
      simp only [φ, MonoidHom.comp_apply]
      rw [← map_mul, ← map_inv, ← map_mul]
      rfl) with h | h
    · exact h
    · exfalso
      apply hne
      have hcom : commutator (Q i) ≤ (φ j i).ker :=
        commutator_le_ker_of_comm _ fun x y => h _ ⟨x, rfl⟩ _ (hφT j i ⟨y, rfl⟩)
      rw [(hQ i).1, hφker] at hcom
      intro q hq
      exact ⟨⟨q, hQD i hq⟩, hcom (Subgroup.mem_top (⟨q, hq⟩ : Q i)), rfl⟩
  have huniq : ∀ j i k, ¬ Q i ≤ Kj j → ¬ Q k ≤ Kj j → i = k := by
    intro j i k hi hk
    by_contra hik
    obtain ⟨x, hx, y, hy, hxy⟩ := (hTq j).exists_ne_comm
    apply hxy
    rw [← hφr j i hi] at hx
    rw [← hφr j k hk] at hy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    simp only [φ, MonoidHom.comp_apply]
    rw [← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext (hcomm i k hik u u.2 v v.2)
  choose τ hτ using hexj
  refine ⟨τ, fun i k h => huniq (τ i) i k (hτ i) (h ▸ hτ k), fun i => ?_⟩
  set j := τ i
  let _ := hK j; let _ := hKt j
  refine ⟨K j, hK j, hKt j, a j, T j, hT64 j, ?_, ?_⟩
  · have := hcard j
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
      Nat.card_eq_fintype_card] at this
    exact this
  · -- `Q_i → T → T/Z(T)` is surjective with kernel `Z(Q_i)`
    let φ' : Q i →* T j := (φ j i).codRestrict (T j) fun q => hφT j i ⟨q, rfl⟩
    have hφ's : Function.Surjective φ' := by
      rintro ⟨t, ht⟩
      rw [← hφr j i (hτ i)] at ht
      obtain ⟨q, rfl⟩ := ht
      exact ⟨q, rfl⟩
    let χ := (QuotientGroup.mk' (Subgroup.center (T j))).comp φ'
    have hχs : Function.Surjective χ := (QuotientGroup.mk'_surjective _).comp hφ's
    have hχk : χ.ker = Subgroup.center (Q i) := by
      apply le_antisymm
      · refine (hQ i).le_center_of_normal inferInstance fun htop => ?_
        -- then `T` is commutative
        obtain ⟨x, hx, y, hy, hxy⟩ := (hTq j).exists_ne_comm
        apply hxy
        obtain ⟨u, hu⟩ := hφ's ⟨x, hx⟩
        have hu' : u ∈ χ.ker := htop ▸ Subgroup.mem_top u
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hu, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hu'
        have := Subgroup.mem_center_iff.1 hu' ⟨y, hy⟩
        exact (congrArg Subtype.val this).symm
      · intro z hz
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
        intro t
        obtain ⟨u, rfl⟩ := hφ's t
        rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hz u)]
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hχk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective χ hχs)⟩

/-- **`lem:multiplicity-bound`**, the index bound (`lem:multiplicity-bound`, proof of `lem:multiplicity-bound`): for a
fixed `κ ≥ 1` and `C_*` large enough, if `dim V_D ≤ κ d` and `D ≤ A₀ ≤ N_{GL(V_D)}(D)` with `D`
the selected classical product, then `[A₀ : D] ≤ p^{O(d)}`. The outer-automorphism bound of the
classical factors (`lem:multiplicity-bound`) is the cited axiom
`GroupIso.Cited.steinberg60_out_classical`.

Proof (`lem:multiplicity-bound`), with `C₁ = 64 κ`: `[A₀ : D] ≤ r^r · ∏_i |Out(Q_i/Z(Q_i))| · |C(D)|`
(`normaliser_index_le`). Each `Q_i/Z(Q_i)` is `T/Z(T)` for a classical group `T` on a distinct
constituent `X_{τ i}` (`selected_types`), so `|Out(Q_i/Z(Q_i))| ≤ p^{c·nx_{τ i}}` by
[Steinberg60]; the constituents have total dimension at most `dim V_D ≤ κ d`
(`decomp_dim_le`); each has `nx² > C_* d`, so `r < κ·nx_{τ i}` and `r^r ≤ 2^{κ Σ nx}`; and
`|C(D)| ≤ p^{κ² d / C_*}` (`lem_multiplicity_bound`, `lem_multiplicity_bound_arith`, with the
constituent orders bounded by `type_image_card_le`). -/
theorem lem_multiplicity_bound_index (κ : ℕ) (hκ : 1 ≤ κ) : ∃ C₁ : ℕ, ∀ C_star ≥ C₁,
    ∃ c : ℕ, ∀ J : MultiplicityInst, J.Valid → J.n ≤ κ * J.d → SelectedClassical J C_star →
      J.D ≤ J.A → J.D.relIndex J.A ≤ J.p ^ (c * J.d) := by
  classical
  obtain ⟨c, hc⟩ := GroupIso.Cited.steinberg60_out_classical
  refine ⟨64 * κ, fun C_star hC => ⟨2 * κ ^ 2 + c * κ, fun J hJ hn hsel hDA => ?_⟩⟩
  have hp := hJ.prime
  have hp2 : 2 ≤ J.p := hp.two_le
  have : Fact J.p.Prime := ⟨hp⟩
  obtain ⟨⟨r, Q, hQ, hcomm, hD, hbig⟩, hcl⟩ := hsel
  obtain ⟨ρs, hρ, hdec⟩ := hJ.decomp
  obtain ⟨hlarge, τ, hτ, hτT⟩ :=
    selected_types hdec hn hC Q hQ hcomm hD hbig (hcl ρs hρ)
  have hC1 : 1 ≤ C_star := le_trans (by omega) hC
  have : Finite (Module.End (ZMod J.p) (Vec J.p J.n)) := Module.finite_of_finite (ZMod J.p)
  have : Finite (GLin (ZMod J.p) (Vec J.p J.n)) := Finite.of_injective _ Units.val_injective
  have hidx := normaliser_index_le Q hQ hcomm J.D J.A hD hDA
    (fun a ha g hg => hJ.normalizes a ha g hg)
  have hcent := lem_multiplicity_bound J hJ
  -- notation for the types
  let f : Fin J.types.length → ℕ := fun j => J.types[j].1
  let x : Fin J.types.length → ℕ := fun j => J.types[j].2.1
  let m : Fin J.types.length → ℕ := fun j => J.types[j].2.2.1
  have hdims : ∀ j, 1 ≤ f j ∧ f j ∣ x j ∧ f j ∣ m j ∧ 1 ≤ x j ∧ 1 ≤ m j := fun j =>
    (hdec.types_ok j).dims
  -- `C_* d < nx_j (nx_j / f_j)`
  have hxl : ∀ j, C_star * J.d < x j * (x j / f j) := fun j =>
    (Nat.pow_lt_pow_iff_right (by omega)).1
      ((hlarge j).trans_le (type_image_card_le (hdec.types_ok j)))
  have hsum : ∑ j, x j * (m j / f j) ≤ κ * J.d := (decomp_dim_le hdec).trans hn
  -- the centraliser
  have hE : (J.types.map fun t => t.2.2.1 * (t.2.2.1 / t.1)).sum ≤ κ ^ 2 * J.d := by
    have harith := lem_multiplicity_bound_arith Finset.univ f (fun j => x j / f j)
      (fun j => m j / f j) C_star κ J.d
      (fun j _ => by
        obtain ⟨hf, hfx, -, -, -⟩ := hdims j
        have : f j * (x j / f j) ^ 2 = x j * (x j / f j) := by
          rw [sq, ← mul_assoc, Nat.mul_div_cancel' hfx]
        rw [this]; exact hxl j)
      (by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hsum
        obtain ⟨hf, hfx, -, -, -⟩ := hdims j
        rw [Nat.mul_div_cancel' hfx])
    have heq : (J.types.map fun t => t.2.2.1 * (t.2.2.1 / t.1)).sum =
        ∑ j, f j * (m j / f j) ^ 2 := by
      rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨hf, -, hfm, -, -⟩ := hdims j
      show m j * (m j / f j) = f j * (m j / f j) ^ 2
      rw [sq, ← mul_assoc, Nat.mul_div_cancel' hfm]
    rw [heq]
    exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) harith
  -- the constituents of the factors
  set y : Fin r → ℕ := fun i => x (τ i)
  have hysum : ∑ i, y i ≤ κ * J.d := by
    calc ∑ i, y i = ∑ j ∈ Finset.univ.image τ, x j := by
          rw [Finset.sum_image fun a _ b _ h => hτ h]
      _ ≤ ∑ j, x j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ ∑ j, x j * (m j / f j) := Finset.sum_le_sum fun j _ => by
          obtain ⟨hf, -, hfm, -, hm⟩ := hdims j
          exact Nat.le_mul_of_pos_right _ (Nat.div_pos (Nat.le_of_dvd (by omega) hfm) (by omega))
      _ ≤ κ * J.d := hsum
  have hout : ∀ i, outCard (Q i ⧸ Subgroup.center (Q i)) ≤ J.p ^ (c * y i) := by
    intro i
    obtain ⟨K, hK, hKt, a, T, hT, hcard, ⟨e⟩⟩ := hτT i
    rw [outCard_congr e]
    have := @hc K hK hKt a T hT
    calc outCard (T ⧸ Subgroup.center T) ≤ Fintype.card K ^ (c * a) := this
      _ = J.p ^ (c * y i) := by rw [mul_comm c a, pow_mul, hcard, ← pow_mul, mul_comm]
  have hprod : ∏ i, outCard (Q i ⧸ Subgroup.center (Q i)) ≤ J.p ^ (c * (κ * J.d)) := by
    calc ∏ i, outCard (Q i ⧸ Subgroup.center (Q i)) ≤ ∏ i, J.p ^ (c * y i) :=
          Finset.prod_le_prod fun i _ => hout i
      _ = J.p ^ (c * ∑ i, y i) := by rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
      _ ≤ J.p ^ (c * (κ * J.d)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hysum)
  -- the permutations of the factors
  have hfact : r ^ r ≤ J.p ^ (κ ^ 2 * J.d) := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; exact Nat.one_le_pow _ _ (by omega)
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ y hne
    have hy0 : 1 ≤ y i₀ := (hdims (τ i₀)).2.2.2.1
    have hd : J.d < y i₀ * y i₀ := by
      have h1 := hxl (τ i₀)
      have h2 : x (τ i₀) / f (τ i₀) ≤ x (τ i₀) := Nat.div_le_self _ _
      calc J.d ≤ C_star * J.d := Nat.le_mul_of_pos_left _ (by omega)
        _ < x (τ i₀) * (x (τ i₀) / f (τ i₀)) := h1
        _ ≤ y i₀ * y i₀ := Nat.mul_le_mul_left _ h2
    have hry : r * y i₀ ≤ κ * J.d := by
      calc r * y i₀ = ∑ _i : Fin r, y i₀ := by simp
        _ ≤ ∑ i, y i := Finset.sum_le_sum fun i _ => hi₀ i (Finset.mem_univ _)
        _ ≤ κ * J.d := hysum
    have hrκ : r ≤ κ * y i₀ := by
      by_contra hcon
      rw [not_le] at hcon
      have : κ * y i₀ * y i₀ < r * y i₀ := Nat.mul_lt_mul_of_pos_right hcon (by omega)
      have : κ * J.d < κ * (y i₀ * y i₀) := Nat.mul_lt_mul_of_pos_left hd (by omega)
      nlinarith
    calc r ^ r = ∏ _i : Fin r, r := by simp
      _ ≤ ∏ i, 2 ^ (κ * y i) := Finset.prod_le_prod fun i _ =>
          (hrκ.trans (Nat.mul_le_mul_left _ (hi₀ i (Finset.mem_univ _)))).trans
            (Nat.lt_two_pow_self).le
      _ = 2 ^ (κ * ∑ i, y i) := by rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
      _ ≤ J.p ^ (κ * ∑ i, y i) := Nat.pow_le_pow_left hp2 _
      _ ≤ J.p ^ (κ ^ 2 * J.d) := Nat.pow_le_pow_right (by omega) (by
          rw [sq, mul_assoc]; exact Nat.mul_le_mul_left _ hysum)
  -- assemble
  calc J.D.relIndex J.A ≤ r ^ r * (∏ i, outCard (Q i ⧸ Subgroup.center (Q i))) *
        Nat.card {c : GLin (ZMod J.p) (Vec J.p J.n) // ∀ g ∈ J.D, c * g = g * c} := hidx
    _ ≤ J.p ^ (κ ^ 2 * J.d) * J.p ^ (c * (κ * J.d)) * J.p ^ (κ ^ 2 * J.d) :=
        Nat.mul_le_mul (Nat.mul_le_mul hfact hprod)
          (hcent.trans (Nat.pow_le_pow_right (by omega) hE))
    _ = J.p ^ ((2 * κ ^ 2 + c * κ) * J.d) := by
        rw [← pow_add, ← pow_add]; congr 1; ring

end Bounds

end GroupIso.MatrixGroup
