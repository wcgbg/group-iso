import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The invariant pairings are semilinear lines: the bound on their images

`tensor:pairing-map-its-parameters` (the proof of `tensor:affine-normalization`): "`B_i ≅ Hom_D(V_j^*, V_ℓ)` is
zero unless the two indicated simple `D`-modules are isomorphic. In the nonzero case, put
`𝕂 = End_D(V_j^*)` ... The space `B_i` is one-dimensional over this field. Conjugation by each
`h ∈ H` induces a field automorphism `σ_h` of `𝕂`, and `h(λη) = σ_h(λ) h(η)`. Hence `B_i` is a
semilinear line."

Abstract setting: a group `G` with a normal subgroup `D`, two representations
`A : G → GL_a(K)` and `B : G → GL_b(K)` over a finite field `K`, both irreducible under `D`, and
the space of invariant pairings `𝔅 = {N ∈ K^{a × b} : A(δ) N B(δ)ᵀ = N for δ ∈ D}` (the
`D`-fixed vectors of `V_A ⊗ V_B` written as matrices), on which `h ∈ G` acts by
`N ↦ A(h) N B(h)ᵀ`.

* `range_top`, `ker_bot`: a nonzero invariant pairing is bijective (Schur);
* `commSub`: the commutant `𝕂 = {X : A(δ) X = X A(δ), δ ∈ D}` of `A(D)`; every nonzero element
  is invertible (`isUnit_of_mem_comm`), so `𝕂` is a finite division ring, hence a field
  (`littleWedderburn`), with a cyclic group of units;
* `mulRight_bijective`: for a nonzero `N₀ ∈ 𝔅`, `X ↦ X N₀` is a bijection `𝕂 → 𝔅` (so `𝔅` is one
  dimensional over `𝕂`);
* `finrank_pairSp_le`: `dim 𝔅 ≤ a`;
* `card_range_le`: the image of `G` acting on `𝔅` has at most `|𝔅|² = |K|^{2 dim 𝔅}` elements:
  the action of `h` is determined by `A(h) N₀ B(h)ᵀ ∈ 𝔅` and by `A(h) ζ A(h)⁻¹ ∈ 𝕂`, for a generator
  `ζ` of `𝕂^×` (this is the bound `|ΓL_1(𝕂)| ≤ e (p^e - 1)` of a semilinear line, `transport:joint-core`, in the weaker form needed by `evaluation:controlled-catalogue`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W16Jz

open Matrix Module

variable {K : Type*} [Field K] {G : Type*} [Group G] {a b : ℕ}

section Defs

variable (D : Subgroup G)

/-- Irreducibility under `D`: every subspace invariant under `A(D)` is `0` or everything. -/
def IrrOn {n : ℕ} (A : G →* Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ W : Submodule K (Fin n → K), (∀ δ ∈ D, W.map (Matrix.toLin' (A δ)) ≤ W) → W = ⊥ ∨ W = ⊤

variable (A : G →* Matrix (Fin a) (Fin a) K) (B : G →* Matrix (Fin b) (Fin b) K)

/-- **The invariant pairings** `𝔅 = {N : A(δ) N B(δ)ᵀ = N, δ ∈ D}`. -/
def pairSp : Submodule K (Matrix (Fin a) (Fin b) K) where
  carrier := {N | ∀ δ ∈ D, A δ * N * (B δ)ᵀ = N}
  add_mem' {N N'} hN hN' δ hδ := by
    rw [Matrix.mul_add, Matrix.add_mul, hN δ hδ, hN' δ hδ]
  zero_mem' δ _ := by rw [Matrix.mul_zero, Matrix.zero_mul]
  smul_mem' c N hN δ hδ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hN δ hδ]

/-- **The commutant** `𝕂 = End_D(V_A)` of `A(D)`. -/
def commSub : Subalgebra K (Matrix (Fin a) (Fin a) K) where
  carrier := {X | ∀ δ ∈ D, A δ * X = X * A δ}
  mul_mem' {X Y} hX hY δ hδ := by
    rw [← Matrix.mul_assoc, hX δ hδ, Matrix.mul_assoc, hY δ hδ, Matrix.mul_assoc]
  add_mem' {X Y} hX hY δ hδ := by
    rw [Matrix.mul_add, Matrix.add_mul, hX δ hδ, hY δ hδ]
  algebraMap_mem' c δ _ := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]

end Defs

variable {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) K} {B : G →* Matrix (Fin b) (Fin b) K}

theorem mul_inv_hom {n : ℕ} (A : G →* Matrix (Fin n) (Fin n) K) (g : G) : A g * A g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem inv_mul_hom {n : ℕ} (A : G →* Matrix (Fin n) (Fin n) K) (g : G) : A g⁻¹ * A g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem mem_pairSp {N : Matrix (Fin a) (Fin b) K} :
    N ∈ pairSp D A B ↔ ∀ δ ∈ D, A δ * N * (B δ)ᵀ = N := Iff.rfl

/-- `A(δ) N = N B(δ⁻¹)ᵀ` for an invariant pairing. -/
theorem pair_comm {N : Matrix (Fin a) (Fin b) K} (hN : N ∈ pairSp D A B) {δ : G} (hδ : δ ∈ D) :
    A δ * N = N * (B δ⁻¹)ᵀ := by
  conv_rhs => rw [← hN δ hδ]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul, ← map_mul, inv_mul_cancel,
    map_one, Matrix.transpose_one, Matrix.mul_one]

/-- The transpose of an invariant pairing is an invariant pairing with the roles exchanged. -/
theorem transpose_mem {N : Matrix (Fin a) (Fin b) K} (hN : N ∈ pairSp D A B) :
    Nᵀ ∈ pairSp D B A := by
  intro δ hδ
  have := congrArg Matrix.transpose (hN δ hδ)
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_assoc] at this

/-- **A nonzero invariant pairing is surjective** (Schur): its range is invariant under `A(D)`. -/
theorem range_top (hA : IrrOn D A) {N : Matrix (Fin a) (Fin b) K} (hN : N ∈ pairSp D A B)
    (h0 : N ≠ 0) : LinearMap.range (Matrix.toLin' N) = ⊤ := by
  have hinv : ∀ δ ∈ D, (LinearMap.range (Matrix.toLin' N)).map (Matrix.toLin' (A δ)) ≤
      LinearMap.range (Matrix.toLin' N) := by
    intro δ hδ
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨(B δ⁻¹)ᵀ *ᵥ v, ?_⟩
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, pair_comm hN hδ]
  rcases hA _ hinv with hb | ht
  · exfalso
    apply h0
    have : Matrix.toLin' N = 0 := LinearMap.range_eq_bot.1 hb
    exact Matrix.toLin'.injective (by rw [this, map_zero])
  · exact ht

/-- **A nonzero invariant pairing is injective** (Schur, for the transpose). -/
theorem ker_bot (hB : IrrOn D B) {N : Matrix (Fin a) (Fin b) K} (hN : N ∈ pairSp D A B)
    (h0 : N ≠ 0) : Function.Injective N.mulVec := by
  have hT := range_top hB (transpose_mem hN) (fun h => h0 (by
    rw [← Matrix.transpose_transpose N, h, Matrix.transpose_zero]))
  have hlin : ∀ v w, N *ᵥ (v - w) = N *ᵥ v - N *ᵥ w := fun v w => Matrix.mulVec_sub _ _ _
  intro v w hvw
  rw [← sub_eq_zero]
  set u := v - w
  have hu : N *ᵥ u = 0 := by rw [hlin, hvw, sub_self]
  funext i
  obtain ⟨y, hy⟩ : Pi.single i 1 ∈ LinearMap.range (Matrix.toLin' Nᵀ) := by rw [hT]; trivial
  rw [Matrix.toLin'_apply] at hy
  have := Matrix.dotProduct_mulVec y N u
  rw [hu, dotProduct_zero, ← Matrix.mulVec_transpose, hy] at this
  rw [Pi.zero_apply]
  simpa [single_dotProduct] using this.symm

/-- A nonzero element of the commutant is injective (its kernel is invariant under `A(D)`). -/
theorem inj_of_mem_comm (hA : IrrOn D A) {X : Matrix (Fin a) (Fin a) K} (hX : X ∈ commSub D A)
    (h0 : X ≠ 0) : Function.Injective X.mulVec := by
  have hinv : ∀ δ ∈ D, (LinearMap.ker (Matrix.toLin' X)).map (Matrix.toLin' (A δ)) ≤
      LinearMap.ker (Matrix.toLin' X) := by
    intro δ hδ
    rintro _ ⟨v, hv, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hX δ hδ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rcases hA _ hinv with hb | ht
  · intro v w hvw
    have : v - w ∈ LinearMap.ker (Matrix.toLin' X) := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_sub, hvw, sub_self]
    rw [hb, Submodule.mem_bot, sub_eq_zero] at this
    exact this
  · exfalso
    apply h0
    have : Matrix.toLin' X = 0 := LinearMap.ker_eq_top.1 ht
    exact Matrix.toLin'.injective (by rw [this, map_zero])

/-- `X N₀` is an invariant pairing for `X` in the commutant. -/
theorem mul_mem_pair {N₀ : Matrix (Fin a) (Fin b) K} (hN₀ : N₀ ∈ pairSp D A B)
    {X : Matrix (Fin a) (Fin a) K} (hX : X ∈ commSub D A) : X * N₀ ∈ pairSp D A B := by
  intro δ hδ
  rw [← Matrix.mul_assoc, hX δ hδ, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (A δ) N₀,
    hN₀ δ hδ]

/-- A nonzero element of the commutant is a unit of the commutant. -/
theorem isUnit_of_mem_comm (hA : IrrOn D A) (X : commSub D A) (h0 : X ≠ 0) : IsUnit X := by
  have hX0 : (X : Matrix (Fin a) (Fin a) K) ≠ 0 := fun h => h0 (Subtype.ext h)
  have hu : IsUnit (X : Matrix (Fin a) (Fin a) K) :=
    Matrix.mulVec_injective_iff_isUnit.1 (inj_of_mem_comm hA X.2 hX0)
  have hdet : IsUnit (X : Matrix (Fin a) (Fin a) K).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hmem : (X : Matrix (Fin a) (Fin a) K)⁻¹ ∈ commSub D A := by
    intro δ hδ
    have e := X.2 δ hδ
    set Y := (X : Matrix (Fin a) (Fin a) K)
    have h1 : Y⁻¹ * (A δ * Y) * Y⁻¹ = Y⁻¹ * A δ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    have h2 : Y⁻¹ * (Y * A δ) * Y⁻¹ = A δ * Y⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    rw [← h2, ← e, h1]
  refine ⟨⟨X, ⟨_, hmem⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · exact Matrix.mul_nonsing_inv _ hdet
  · exact Matrix.nonsing_inv_mul _ hdet

/-- **`X ↦ X N₀` is a bijection from the commutant onto the invariant pairings** for a nonzero
invariant pairing `N₀`. -/
theorem mulRight_bijective (hA : IrrOn D A) (hB : IrrOn D B) {N₀ : Matrix (Fin a) (Fin b) K}
    (hN₀ : N₀ ∈ pairSp D A B) (h0 : N₀ ≠ 0) :
    Function.Bijective (fun X : commSub D A => (⟨(X : Matrix (Fin a) (Fin a) K) * N₀,
      mul_mem_pair hN₀ X.2⟩ : pairSp D A B)) := by
  have hsurj := range_top hA hN₀ h0
  -- a matrix killed by `N₀` on the right is zero
  have hz : ∀ Y : Matrix (Fin a) (Fin a) K, Y * N₀ = 0 → Y = 0 := by
    intro Y hY
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨w, hw⟩ : v ∈ LinearMap.range (Matrix.toLin' N₀) := by rw [hsurj]; trivial
    rw [← hw, map_zero, LinearMap.zero_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hY,
      map_zero, LinearMap.zero_apply]
  refine ⟨fun X Y hXY => ?_, fun N => ?_⟩
  · have e : ((X : Matrix (Fin a) (Fin a) K) - (Y : Matrix (Fin a) (Fin a) K)) * N₀ = 0 := by
      have := congrArg Subtype.val hXY
      simp only at this
      rw [Matrix.sub_mul, this, sub_self]
    exact Subtype.ext (sub_eq_zero.1 (hz _ e))
  · -- a left inverse of `N₀`
    have hker : LinearMap.ker (Matrix.toLin' N₀) = ⊥ :=
      LinearMap.ker_eq_bot.2 fun v w h => ker_bot hB hN₀ h0 (by simpa [Matrix.toLin'_apply] using h)
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
    set Yg := LinearMap.toMatrix' g
    have hYg : Yg * N₀ = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hg, Matrix.toLin'_one]
    set X := (N : Matrix (Fin a) (Fin b) K) * Yg
    have hXN : X * N₀ = N := by rw [Matrix.mul_assoc, hYg, Matrix.mul_one]
    have hX : X ∈ commSub D A := by
      intro δ hδ
      have e : (A δ * X - X * A δ) * N₀ = 0 := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, hXN, Matrix.mul_assoc, pair_comm hN₀ hδ,
          ← Matrix.mul_assoc, hXN, pair_comm N.2 hδ, sub_self]
      exact sub_eq_zero.1 (hz _ e)
    exact ⟨⟨X, hX⟩, Subtype.ext hXN⟩

variable [Fintype K]

/-- **The invariant pairings have dimension at most `a`.** -/
theorem finrank_pairSp_le (hA : IrrOn D A) (hB : IrrOn D B) :
    finrank K (pairSp D A B) ≤ a := by
  by_cases hex : ∃ N₀ ∈ pairSp D A B, N₀ ≠ 0
  · obtain ⟨N₀, hN₀, h0⟩ := hex
    have hbij := mulRight_bijective hA hB hN₀ h0
    -- the linear map `X ↦ X N₀` on the commutant
    let φ : (commSub D A).toSubmodule →ₗ[K] pairSp D A B :=
      { toFun := fun X => ⟨(X : Matrix (Fin a) (Fin a) K) * N₀, mul_mem_pair hN₀ X.2⟩
        map_add' := fun X Y => Subtype.ext (Matrix.add_mul _ _ _)
        map_smul' := fun c X => Subtype.ext (Matrix.smul_mul _ _ _) }
    have hφ : Function.Surjective φ := fun N => by
      obtain ⟨X, hX⟩ := hbij.2 N
      exact ⟨⟨X.1, X.2⟩, Subtype.ext (congrArg Subtype.val hX)⟩
    -- a nonzero vector
    have ha : 0 < a := by
      by_contra h
      push Not at h
      apply h0
      ext i
      exact absurd i.2 (by omega)
    let v₀ : Fin a → K := Pi.single ⟨0, ha⟩ 1
    let ψ : (commSub D A).toSubmodule →ₗ[K] (Fin a → K) :=
      { toFun := fun X => (X : Matrix (Fin a) (Fin a) K) *ᵥ v₀
        map_add' := fun X Y => Matrix.add_mulVec _ _ _
        map_smul' := fun c X => Matrix.smul_mulVec _ _ _ }
    have hψ : Function.Injective ψ := by
      intro X Y hXY
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk] at hXY
      by_contra hne
      set Xm := (X : Matrix (Fin a) (Fin a) K)
      set Ym := (Y : Matrix (Fin a) (Fin a) K)
      have hsub : Xm - Ym ≠ 0 := fun h => hne (Subtype.ext (sub_eq_zero.1 h))
      have hmem : Xm - Ym ∈ commSub D A := Subalgebra.sub_mem _ X.2 Y.2
      have hinj := inj_of_mem_comm hA hmem hsub
      have : (Xm - Ym) *ᵥ v₀ = (Xm - Ym) *ᵥ 0 := by
        rw [Matrix.sub_mulVec, hXY, sub_self, Matrix.mulVec_zero]
      have h1 := congrFun (hinj this) ⟨0, ha⟩
      simp [v₀] at h1
    calc finrank K (pairSp D A B) ≤ finrank K (commSub D A).toSubmodule :=
          LinearMap.finrank_range_le φ |>.trans_eq' (by rw [LinearMap.range_eq_top.2 hφ, finrank_top])
      _ ≤ finrank K (Fin a → K) := LinearMap.finrank_le_finrank_of_injective hψ
      _ = a := by simp
  · push Not at hex
    have : pairSp D A B = ⊥ := (Submodule.eq_bot_iff _).2 hex
    rw [this, finrank_bot]
    exact Nat.zero_le _

/-- **The image of `G` acting on the invariant pairings has at most `|𝔅|²` elements**
(`tensor:pairing-map-its-parameters`): for every function `F` on `G` that is constant on the classes of elements
acting alike on `𝔅`, `|F(G)| ≤ |K|^{2 dim 𝔅}`. -/
theorem card_range_le (hD : ∀ (h : G), ∀ δ ∈ D, h⁻¹ * δ * h ∈ D) (hA : IrrOn D A)
    (hB : IrrOn D B) {X : Type*} (F : G → X)
    (hF : ∀ h h', (∀ N ∈ pairSp D A B, A h * N * (B h)ᵀ = A h' * N * (B h')ᵀ) → F h = F h') :
    Nat.card (Set.range F) ≤ Fintype.card K ^ (2 * finrank K (pairSp D A B)) := by
  classical
  have hcardB : Nat.card (pairSp D A B) = Fintype.card K ^ finrank K (pairSp D A B) := by
    have := Fintype.ofFinite (pairSp D A B)
    rw [Nat.card_eq_fintype_card (α := pairSp D A B),
      Module.card_eq_pow_finrank (K := K) (V := pairSp D A B)]
  by_cases hex : ∃ N₀ ∈ pairSp D A B, N₀ ≠ 0
  · obtain ⟨N₀, hN₀, h0⟩ := hex
    have hbij := mulRight_bijective hA hB hN₀ h0
    have hcardE : Nat.card (commSub D A) = Nat.card (pairSp D A B) :=
      Nat.card_congr (Equiv.ofBijective _ hbij)
    -- the commutant is a field with a cyclic group of units
    have ha : 0 < a := by
      by_contra h
      push Not at h
      apply h0
      ext i
      exact absurd i.2 (by omega)
    have : Nontrivial (commSub D A) := ⟨⟨0, 1, fun h => by
      have := congrArg (fun X : commSub D A => (X : Matrix (Fin a) (Fin a) K) ⟨0, ha⟩ ⟨0, ha⟩) h
      simp at this⟩⟩
    let _ : DivisionRing (commSub D A) := DivisionRing.ofIsUnitOrEqZero fun X => by
      by_cases hX : X = 0
      · exact Or.inr hX
      · exact Or.inl (isUnit_of_mem_comm hA X hX)
    let _ : Field (commSub D A) := littleWedderburn (commSub D A)
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_monoid_generator (α := (commSub D A)ˣ)
    set z : Matrix (Fin a) (Fin a) K := ((ζ : commSub D A) : Matrix (Fin a) (Fin a) K)
    -- every element of the commutant is `0` or a power of `z`
    have hpow : ∀ Y : commSub D A, Y = 0 ∨ ∃ k : ℕ, (Y : Matrix (Fin a) (Fin a) K) = z ^ k := by
      intro Y
      by_cases hY : Y = 0
      · exact Or.inl hY
      · right
        obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.1 (hζ (Units.mk0 Y hY))
        refine ⟨k, ?_⟩
        have := congrArg (fun u : (commSub D A)ˣ => ((u : commSub D A) : Matrix (Fin a) (Fin a) K))
          hk
        simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at this
        rw [← this]
        exact (SubmonoidClass.coe_pow _ _).trans rfl
    -- the signature of `h`
    let sig : G → Matrix (Fin a) (Fin b) K × Matrix (Fin a) (Fin a) K :=
      fun h => (A h * N₀ * (B h)ᵀ, A h * z * A h⁻¹)
    have hconj : ∀ (h : G) (k : ℕ), A h * z ^ k = (A h * z * A h⁻¹) ^ k * A h := by
      intro h k
      induction k with
      | zero => simp
      | succ k ih =>
        calc A h * z ^ (k + 1) = (A h * z ^ k) * z := by rw [pow_succ, Matrix.mul_assoc]
          _ = ((A h * z * A h⁻¹) ^ k * A h) * z := by rw [ih]
          _ = (A h * z * A h⁻¹) ^ k * (A h * z * (A h⁻¹ * A h)) := by
              rw [inv_mul_hom, Matrix.mul_one, Matrix.mul_assoc]
          _ = (A h * z * A h⁻¹) ^ (k + 1) * A h := by
              rw [pow_succ]; simp only [Matrix.mul_assoc]
    have hact : ∀ h h', sig h = sig h' → ∀ N ∈ pairSp D A B,
        A h * N * (B h)ᵀ = A h' * N * (B h')ᵀ := by
      intro h h' hs N hN
      obtain ⟨Y, hY⟩ := hbij.2 ⟨N, hN⟩
      have hYN : (Y : Matrix (Fin a) (Fin a) K) * N₀ = N := congrArg Subtype.val hY
      rw [← hYN]
      have h1 : A h * N₀ * (B h)ᵀ = A h' * N₀ * (B h')ᵀ := congrArg Prod.fst hs
      have h2 : A h * z * A h⁻¹ = A h' * z * A h'⁻¹ := congrArg Prod.snd hs
      rcases hpow Y with rfl | ⟨k, hk⟩
      · simp
      · have e : ∀ g : G, A g * (z ^ k * N₀) * (B g)ᵀ =
            (A g * z * A g⁻¹) ^ k * (A g * N₀ * (B g)ᵀ) := fun g => by
          rw [← Matrix.mul_assoc, hconj]; simp only [Matrix.mul_assoc]
        rw [hk, e, e, h1, h2]
    -- the signatures lie in `𝔅 × 𝕂`
    have hsig : ∀ h, (sig h).1 ∈ pairSp D A B ∧ (sig h).2 ∈ commSub D A := by
      intro h
      refine ⟨fun δ hδ => ?_, fun δ hδ => ?_⟩
      · have hδ' := hD h δ hδ
        have e1 : A δ * A h = A h * A (h⁻¹ * δ * h) := by
          rw [← map_mul, ← map_mul]; group
        have e2 : B δ * B h = B h * B (h⁻¹ * δ * h) := by
          rw [← map_mul, ← map_mul]; group
        show A δ * (A h * N₀ * (B h)ᵀ) * (B δ)ᵀ = A h * N₀ * (B h)ᵀ
        calc A δ * (A h * N₀ * (B h)ᵀ) * (B δ)ᵀ = (A δ * A h) * N₀ * (B δ * B h)ᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = (A h * A (h⁻¹ * δ * h)) * N₀ * (B h * B (h⁻¹ * δ * h))ᵀ := by rw [e1, e2]
          _ = A h * (A (h⁻¹ * δ * h) * N₀ * (B (h⁻¹ * δ * h))ᵀ) * (B h)ᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = A h * N₀ * (B h)ᵀ := by rw [hN₀ _ hδ']
      · have hδ' := hD h δ hδ
        have e1 : A δ * A h = A h * A (h⁻¹ * δ * h) := by
          rw [← map_mul, ← map_mul]; group
        have e3 : A h⁻¹ * A δ = A (h⁻¹ * δ * h) * A h⁻¹ := by
          rw [← map_mul, ← map_mul]; group
        have hz : A (h⁻¹ * δ * h) * z = z * A (h⁻¹ * δ * h) := (ζ : commSub D A).2 _ hδ'
        show A δ * (A h * z * A h⁻¹) = A h * z * A h⁻¹ * A δ
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.mul_assoc (A h), hz,
          Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, e3]
    -- count
    let sig' : G → pairSp D A B × commSub D A := fun h => (⟨_, (hsig h).1⟩, ⟨_, (hsig h).2⟩)
    have hsig' : ∀ h h', sig' h = sig' h' → F h = F h' := by
      intro h h' e
      refine hF h h' (hact h h' ?_)
      have e1 := congrArg (fun x => (x.1 : Matrix (Fin a) (Fin b) K)) e
      have e2 := congrArg (fun x => (x.2 : Matrix (Fin a) (Fin a) K)) e
      exact Prod.ext e1 e2
    let F' : Set.range sig' → X := fun s => F (Classical.choose s.2)
    have hsub : Set.range F ⊆ Set.range F' := by
      rintro _ ⟨h, rfl⟩
      refine ⟨⟨sig' h, h, rfl⟩, ?_⟩
      exact hsig' _ _ (Classical.choose_spec (⟨h, rfl⟩ : ∃ h', sig' h' = sig' h))
    calc Nat.card (Set.range F) ≤ Nat.card (Set.range F') := Nat.card_mono (Set.toFinite _) hsub
      _ ≤ Nat.card (Set.range sig') := Finite.card_range_le F'
      _ ≤ Nat.card (pairSp D A B × commSub D A) := Nat.card_mono (Set.toFinite _)
          (Set.subset_univ _) |>.trans_eq (Nat.card_univ)
      _ = Fintype.card K ^ (2 * finrank K (pairSp D A B)) := by
          rw [Nat.card_prod, hcardE, hcardB, ← pow_add, two_mul]
  · push Not at hex
    have hall : ∀ h h', F h = F h' := fun h h' => hF h h' fun N hN => by rw [hex N hN]; simp
    have hsub : Set.range F ⊆ {F 1} := by
      rintro _ ⟨h, rfl⟩
      exact hall h 1
    calc Nat.card (Set.range F) ≤ Nat.card ({F 1} : Set X) :=
          Nat.card_mono (Set.toFinite _) hsub
      _ = 1 := by simp
      _ ≤ _ := Nat.one_le_pow _ _ Fintype.card_pos

end GroupIso.W16Jz
