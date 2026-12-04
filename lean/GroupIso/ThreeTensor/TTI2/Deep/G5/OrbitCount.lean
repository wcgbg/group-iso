import GroupIso.MatrixGroup.Linear

/-!
# The orbit of a sum of copies of a simple module

For `tensor:balanced-subspace`, Step G5 of `tensor:algorithm`. Since the group normalizes the component, every orbit member is a sum of images of equivariant maps from a simple module (`tensor:balanced-subspace`). For a group `G` normalizing `S`, a module `V = X^{⊕ m}` (explicit copies
`ι_b : X → V` with projections `π_b`) on which `S` acts diagonally through a simple action `x` on
`X`, and `L` the sum of the first `j` copies,

* `orbit_rep`: every image `g L`, `g ∈ G`, is the sum of the images of `j` `S`-equivariant maps
  `X → V`. (For `g ∈ G` some `π_b g⁻¹ ι_0` is nonzero; it intertwines `x` with `x ∘ c_g`, so it
  is bijective by simplicity, and `g ι_i π_b g⁻¹ ι_0`-type maps `g ι_i ψ` are equivariant with
  `range = g (range ι_i)`.)
* `card_homS_le`: there are at most `|C|^m` equivariant maps `X → V`, `C` the commutant of `x`
  (`φ ↦ (π_b φ)_b` is injective).
* `orbit_card_le`: hence `|G · L| ≤ |C|^{m j}`.

With `C = K` (the commutant of a natural module, `W3Coords.classical_fp_centralizer`) this is the
bound `|H · L| ≤ p^{f m j}` of the paper.
-/

namespace GroupIso.W7Deep

open Module GroupIso.MatrixGroup

section OrbitCount

variable {F X V : Type*} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup V] [Module F V]
  {G S : Subgroup (GLin F V)} {m : ℕ} (x : S → (X →ₗ[F] X)) (ι : Fin m → X →ₗ[F] V)
  (π : Fin m → V →ₗ[F] X)

/-- The `S`-equivariant linear maps `X → V`. -/
def HomS : Set (X →ₗ[F] V) := {φ | ∀ (s : S) y, φ (x s y) = ((s : GLin F V) : V →ₗ[F] V) (φ y)}

/-- The commutant of the action `x` of `S` on `X`. -/
def CentS : Set (X →ₗ[F] X) := {φ | ∀ (s : S) y, φ (x s y) = x s (φ y)}

/-- **Explicit copies** `V = X^{⊕ m}` on which `S` acts diagonally through `x`. -/
structure Copies : Prop where
  equiv : ∀ (s : S) b y, ((s : GLin F V) : V →ₗ[F] V) (ι b y) = ι b (x s y)
  proj : ∀ b b' y, π b (ι b' y) = if b = b' then y else 0
  sum : ∀ v, ∑ b, ι b (π b v) = v

variable {x ι π}

theorem Copies.proj_equiv (h : Copies x ι π) (s : S) (b : Fin m) (v : V) :
    π b (((s : GLin F V) : V →ₗ[F] V) v) = x s (π b v) := by
  conv_lhs => rw [← h.sum v]
  rw [map_sum, map_sum]
  simp only [h.equiv, h.proj]
  rw [Finset.sum_ite_eq]
  simp

/-- The sum of the first `j` copies. -/
def firstCopies (ι : Fin m → X →ₗ[F] V) {j : ℕ} (hj : j ≤ m) : Submodule F V :=
  ⨆ i : Fin j, LinearMap.range (ι (Fin.castLE hj i))

/-- **An image of the sum of the first `j` copies is a sum of images of equivariant maps.** -/
theorem orbit_rep [FiniteDimensional F X] (h : Copies x ι π)
    (hnorm : ∀ g ∈ G, ∀ s ∈ S, g⁻¹ * s * g ∈ S)
    (hirr : ∀ W : Submodule F X, (∀ (s : S), ∀ y ∈ W, x s y ∈ W) → W = ⊥ ∨ W = ⊤)
    {j : ℕ} (hj : j ≤ m) {g : GLin F V} (hg : g ∈ G) :
    ∃ φ : Fin j → HomS x, (firstCopies ι hj).map (g : V →ₗ[F] V) =
      ⨆ i, LinearMap.range (φ i).1 := by
  classical
  have h0 : (0 : X →ₗ[F] V) ∈ HomS x := fun s y => by simp
  by_cases hj0 : j = 0
  · subst hj0
    refine ⟨Fin.elim0, ?_⟩
    simp [firstCopies]
  by_cases hX : ∃ y : X, y ≠ 0
  swap
  · push Not at hX
    refine ⟨fun _ => ⟨0, h0⟩, ?_⟩
    have hb : firstCopies ι hj = ⊥ := by
      refine eq_bot_iff.2 (iSup_le fun i => ?_)
      rintro _ ⟨y, rfl⟩
      rw [hX y, map_zero]; exact Submodule.zero_mem _
    simp [hb]
  obtain ⟨y₀, hy₀⟩ := hX
  have hm : 0 < m := by omega
  set i0 : Fin m := ⟨0, hm⟩
  set gi : V →ₗ[F] V := ((g⁻¹ : GLin F V) : V →ₗ[F] V)
  have hgi : ∀ v, (g : V →ₗ[F] V) (gi v) = v := fun v => by
    show ((g * g⁻¹ : GLin F V) : V →ₗ[F] V) v = v
    rw [mul_inv_cancel]; rfl
  have hgi' : ∀ v, gi ((g : V →ₗ[F] V) v) = v := fun v => by
    show ((g⁻¹ * g : GLin F V) : V →ₗ[F] V) v = v
    rw [inv_mul_cancel]; rfl
  -- the conjugate of `s` by `g`
  let cg : S → S := fun s => ⟨g⁻¹ * s * g, hnorm g hg s s.2⟩
  have hcg : ∀ (s : S) v, gi (((s : GLin F V) : V →ₗ[F] V) v) = ((cg s : GLin F V) : V →ₗ[F] V) (gi v) := by
    intro s v
    show ((g⁻¹ * s : GLin F V) : V →ₗ[F] V) v = ((g⁻¹ * s * g * g⁻¹ : GLin F V) : V →ₗ[F] V) v
    rw [mul_assoc (g⁻¹ * s), mul_inv_cancel, mul_one]
  have hcg' : ∀ (s : S) v, (g : V →ₗ[F] V) (((cg s : GLin F V) : V →ₗ[F] V) v) =
      ((s : GLin F V) : V →ₗ[F] V) ((g : V →ₗ[F] V) v) := by
    intro s v
    show ((g * (g⁻¹ * s * g) : GLin F V) : V →ₗ[F] V) v = ((s * g : GLin F V) : V →ₗ[F] V) v
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  -- the maps `χ_b = π_b g⁻¹ ι_0`
  let χ : Fin m → X →ₗ[F] X := fun b => π b ∘ₗ gi ∘ₗ ι i0
  have hχ : ∀ b (s : S) y, χ b (x s y) = x (cg s) (χ b y) := by
    intro b s y
    simp only [χ, LinearMap.comp_apply]
    rw [← h.equiv, hcg, h.proj_equiv]
  obtain ⟨b, hb⟩ : ∃ b, χ b ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hy₀
    have h1 : gi (ι i0 y₀) = 0 := by
      rw [← h.sum (gi (ι i0 y₀))]
      refine Finset.sum_eq_zero fun b _ => ?_
      have : π b (gi (ι i0 y₀)) = χ b y₀ := rfl
      rw [this, hall b, LinearMap.zero_apply, map_zero]
    have h2 : ι i0 y₀ = 0 := by rw [← hgi (ι i0 y₀), h1, map_zero]
    have h3 := h.proj i0 i0 y₀
    simp only [↓reduceIte] at h3
    rw [h2, map_zero] at h3
    exact h3.symm
  set ψ := χ b
  have hker : LinearMap.ker ψ = ⊥ := by
    rcases hirr (LinearMap.ker ψ) (fun s y hy => by
      rw [LinearMap.mem_ker] at hy ⊢; rw [hχ, hy, map_zero]) with h' | h'
    · exact h'
    · exact absurd (LinearMap.ker_eq_top.1 h') hb
  have hsurj : Function.Surjective ψ :=
    LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 hker)
  -- the equivariant maps `g ι_i ψ`
  have hφ : ∀ i : Fin j, (g : V →ₗ[F] V) ∘ₗ ι (Fin.castLE hj i) ∘ₗ ψ ∈ HomS x := by
    intro i s y
    simp only [LinearMap.comp_apply]
    rw [hχ, ← h.equiv, hcg']
  refine ⟨fun i => ⟨_, hφ i⟩, ?_⟩
  rw [firstCopies, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  simp only
  rw [LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_eq_top.2 hsurj,
    Submodule.map_top]

/-- **At most `|C|^m` equivariant maps `X → V`.** -/
theorem card_homS_le [Finite F] [FiniteDimensional F X] (h : Copies x ι π) :
    Nat.card (HomS x) ≤ Nat.card (CentS x) ^ m := by
  classical
  have : Finite (X →ₗ[F] X) := Module.finite_of_finite F
  let Φ : HomS x → (Fin m → CentS x) := fun φ b => ⟨π b ∘ₗ φ.1, fun s y => by
    simp only [LinearMap.comp_apply]; rw [φ.2, h.proj_equiv]⟩
  have hΦ : Function.Injective Φ := by
    intro φ φ' he
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    rw [← h.sum (φ.1 y), ← h.sum (φ'.1 y)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := congrArg Subtype.val (congrFun he b)
    exact congrArg (ι b) (LinearMap.congr_fun this y)
  refine (Nat.card_le_card_of_injective Φ hΦ).trans (le_of_eq ?_)
  rw [Nat.card_fun, Nat.card_fin]

/-- **The orbit bound**: the images `g L`, `g ∈ G`, of the sum `L` of the first `j` copies are at
most `|C|^{m j}`, `C` the commutant of `x`. -/
theorem orbit_card_le [Finite F] [FiniteDimensional F X] [FiniteDimensional F V]
    (h : Copies x ι π) (hnorm : ∀ g ∈ G, ∀ s ∈ S, g⁻¹ * s * g ∈ S)
    (hirr : ∀ W : Submodule F X, (∀ (s : S), ∀ y ∈ W, x s y ∈ W) → W = ⊥ ∨ W = ⊤)
    {j : ℕ} (hj : j ≤ m) :
    Nat.card {W : Submodule F V // ∃ g ∈ G, W = (firstCopies ι hj).map (g : V →ₗ[F] V)} ≤
      Nat.card (CentS x) ^ (m * j) := by
  classical
  have : Finite (X →ₗ[F] V) := Module.finite_of_finite F
  have hrep := fun (W : {W : Submodule F V //
      ∃ g ∈ G, W = (firstCopies ι hj).map (g : V →ₗ[F] V)}) =>
    orbit_rep h hnorm hirr hj W.2.choose_spec.1
  choose φ hφ using hrep
  have hinj : Function.Injective φ := by
    intro W W' he
    apply Subtype.ext
    rw [W.2.choose_spec.2, W'.2.choose_spec.2, hφ W, hφ W', he]
  refine (Nat.card_le_card_of_injective φ hinj).trans ?_
  rw [Nat.card_fun, Nat.card_fin, pow_mul]
  exact Nat.pow_le_pow_left (card_homS_le h) j

end OrbitCount

end GroupIso.W7Deep
