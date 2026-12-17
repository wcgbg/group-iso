import GroupIso.ThreeTensor.Algebras

/-!
# Projected contractions: rank defects and field images

The rank arguments in the proof of `tensor:projected-pairing-contractions` (proof of `tensor:projected-pairing-contractions`), for operators on a finite-dimensional `F_p`-space `A`.

* `finrank_range_add_le`, `finrank_range_comp_le_left`, `finrank_range_comp_le_right`: ranks
  are subadditive and do not grow under composition.
* `finrank_range_sub_compress`: for an idempotent `P`,
  `rank(D - P D P) ≤ rank((I - P) D) + rank(P D (I - P)) ≤ 2 dim ker P` (`tensor:projected-pairing-contractions`,
  where `dim_𝔽 ker P ≤ 2` gives the bound `4f`).
* `injOn_annOf`, `finrank_annOf_le_of_ne_zero`, `fieldQuot_eq_zero_of_finrank_lt`: an element
  with nonzero image in a field quotient acts invertibly on the annihilator of the kernel, so its
  rank is at least the dimension of that annihilator; an element of smaller rank has zero image
  (`tensor:projected-pairing-contractions`).
* `fieldQuot_eq_one_of_idem`: the image of an idempotent `P` whose kernel is smaller than the
  annihilator is one (`tensor:projected-pairing-contractions`).

Not a numbered environment by itself; part of the mathematical core of
`tensor:projected-pairing-contractions`, completed in `W17Paired/Values.lean`.
-/

namespace GroupIso.W17Paired

open Module GroupIso.ThreeTensor

variable (p : ℕ) [Fact p.Prime] {A : Type*} [AddCommGroup A] [Module (ZMod p) A]
  [Module.Finite (ZMod p) A]

/-! ### Ranks -/

/-- Ranks are subadditive. -/
theorem finrank_range_add_le (f g : Module.End (ZMod p) A) :
    finrank (ZMod p) (LinearMap.range (f + g)) ≤
      finrank (ZMod p) (LinearMap.range f) + finrank (ZMod p) (LinearMap.range g) :=
  (Submodule.finrank_mono (LinearMap.range_add_le f g)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Ranks are subadditive (difference). -/
theorem finrank_range_sub_le (f g : Module.End (ZMod p) A) :
    finrank (ZMod p) (LinearMap.range (f - g)) ≤
      finrank (ZMod p) (LinearMap.range f) + finrank (ZMod p) (LinearMap.range g) := by
  rw [sub_eq_add_neg]
  refine (finrank_range_add_le p f (-g)).trans ?_
  rw [LinearMap.range_neg]

/-- The rank of a composition is at most the rank of the left factor. -/
theorem finrank_range_comp_le_left (f g : Module.End (ZMod p) A) :
    finrank (ZMod p) (LinearMap.range (f ∘ₗ g)) ≤ finrank (ZMod p) (LinearMap.range f) :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range g f)

/-- The rank of a composition is at most the rank of the right factor. -/
theorem finrank_range_comp_le_right (f g : Module.End (ZMod p) A) :
    finrank (ZMod p) (LinearMap.range (f ∘ₗ g)) ≤ finrank (ZMod p) (LinearMap.range g) := by
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le f _

omit [Module.Finite (ZMod p) A] in
/-- The range of `I - P` lies in the kernel of an idempotent `P`. -/
theorem range_one_sub_le_ker {P : Module.End (ZMod p) A} (hP : P ∘ₗ P = P) :
    LinearMap.range (1 - P) ≤ LinearMap.ker P := by
  rintro _ ⟨u, rfl⟩
  have := LinearMap.congr_fun hP u
  simp only [LinearMap.comp_apply] at this
  simp [this]

/-- **The compression error** (`tensor:projected-pairing-contractions`): for an idempotent `P`,
`rank(D - P D P) ≤ rank((I - P) D) + rank(P D (I - P)) ≤ 2 dim ker P`. -/
theorem finrank_range_sub_compress {P : Module.End (ZMod p) A} (hP : P ∘ₗ P = P)
    (D : Module.End (ZMod p) A) :
    finrank (ZMod p) (LinearMap.range (D - P ∘ₗ D ∘ₗ P)) ≤
      2 * finrank (ZMod p) (LinearMap.ker P) := by
  have he : D - P ∘ₗ D ∘ₗ P = (1 - P) ∘ₗ D + (P ∘ₗ D) ∘ₗ (1 - P) := by
    ext u; simp [LinearMap.comp_apply]
  have h1 : finrank (ZMod p) (LinearMap.range (1 - P)) ≤ finrank (ZMod p) (LinearMap.ker P) :=
    Submodule.finrank_mono (range_one_sub_le_ker p hP)
  rw [he]
  refine (finrank_range_add_le p _ _).trans ?_
  have := finrank_range_comp_le_left p (1 - P) D
  have := finrank_range_comp_le_right p (P ∘ₗ D) (1 - P)
  omega

/-! ### Field images -/

variable {𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A)} {K : Type*} [Field K]

omit [Module.Finite (ZMod p) A] in
/-- The annihilator of the kernel of a ring homomorphism is stable under the algebra. -/
theorem mem_annOf_mul (φ : 𝓑 →+* K) (u : 𝓑) {w : A}
    (hw : w ∈ annOf p (RingHom.ker φ : Set 𝓑)) :
    (u : Module.End (ZMod p) A) w ∈ annOf p (RingHom.ker φ : Set 𝓑) := by
  rw [mem_annOf] at hw ⊢
  intro k hk
  have : k * u ∈ RingHom.ker φ := Ideal.mul_mem_right u _ hk
  exact hw _ this

omit [Module.Finite (ZMod p) A] in
/-- **An element with nonzero field image is injective on the annihilator** (`tensor:projected-pairing-contractions`): `v u - 1` lies in the kernel for `φ(v) = φ(u)⁻¹`. -/
theorem injOn_annOf (φ : 𝓑 →+* K) (hφ : Function.Surjective φ) (u : 𝓑) (hu : φ u ≠ 0) {w : A}
    (hw : w ∈ annOf p (RingHom.ker φ : Set 𝓑)) (h0 : (u : Module.End (ZMod p) A) w = 0) :
    w = 0 := by
  obtain ⟨v, hv⟩ := hφ (φ u)⁻¹
  have hk : v * u - 1 ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_mul, hv, inv_mul_cancel₀ hu, map_one, sub_self]
  have := (mem_annOf p).1 hw _ hk
  simpa [Subalgebra.coe_mul, h0] using this

/-- **An element with nonzero field image has rank at least the dimension of the annihilator**
(`tensor:projected-pairing-contractions`: it "would act invertibly on `A_𝒱`, and hence have rank at least
`f(a - r)`"). -/
theorem finrank_annOf_le_of_ne_zero (φ : 𝓑 →+* K) (hφ : Function.Surjective φ) (u : 𝓑)
    (hu : φ u ≠ 0) :
    finrank (ZMod p) (annOf p (RingHom.ker φ : Set 𝓑)) ≤
      finrank (ZMod p) (LinearMap.range (u : Module.End (ZMod p) A)) := by
  set N := annOf p (RingHom.ker φ : Set 𝓑)
  have hinj : Function.Injective ((u : Module.End (ZMod p) A).domRestrict N) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨w, hw⟩ h
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at h
    exact (Submodule.mem_bot _).2 (Subtype.ext (injOn_annOf p φ hφ u hu hw h))
  rw [← LinearMap.finrank_range_of_inj hinj]
  exact Submodule.finrank_mono (by
    rintro _ ⟨w, rfl⟩
    exact ⟨w, rfl⟩)

/-- **A defect of small rank has zero field image** (`tensor:projected-pairing-contractions`). -/
theorem fieldQuot_eq_zero_of_finrank_lt (φ : 𝓑 →+* K) (hφ : Function.Surjective φ) (u : 𝓑)
    (h : finrank (ZMod p) (LinearMap.range (u : Module.End (ZMod p) A)) <
      finrank (ZMod p) (annOf p (RingHom.ker φ : Set 𝓑))) : φ u = 0 := by
  by_contra hu
  exact absurd (finrank_annOf_le_of_ne_zero p φ hφ u hu) (not_le.2 h)

/-- **The image of the projection is one** (`tensor:projected-pairing-contractions`): an idempotent `P ∈ 𝓑` has
idempotent image in the field, and the image is not zero, since otherwise the annihilator would
lie in `ker P`. -/
theorem fieldQuot_eq_one_of_idem (φ : 𝓑 →+* K) (P : 𝓑) (hP : P * P = P)
    (h : finrank (ZMod p) (LinearMap.ker (P : Module.End (ZMod p) A)) <
      finrank (ZMod p) (annOf p (RingHom.ker φ : Set 𝓑))) : φ P = 1 := by
  have hi : φ P * φ P = φ P := by rw [← map_mul, hP]
  have h2 : φ P * (φ P - 1) = 0 := by rw [mul_sub, mul_one, hi, sub_self]
  rcases mul_eq_zero.1 h2 with h0 | h1
  · exfalso
    have hle : annOf p (RingHom.ker φ : Set 𝓑) ≤ LinearMap.ker (P : Module.End (ZMod p) A) :=
      fun w hw => (mem_annOf p).1 hw P (RingHom.mem_ker.2 h0)
    exact absurd (Submodule.finrank_mono hle) (not_le.2 h)
  · exact sub_eq_zero.1 h1

end GroupIso.W17Paired
