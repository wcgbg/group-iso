import GroupIso.Classical.OddWhole.OrthCentre

/-!
# Orthogonal factors: the cocycle on the radical outside its centre

Helpers for the radical step `std_radical_pair` (`family:odd-whole-hom`), in the standard
coordinates of `OrthStd.lean`. All proved.

* `rad_sand_shape`: the two-sided action of `u(Y, C)` on matrices whose blocks `(F, F)`, `(F, Z)`,
  `(Z, F)` vanish.
* `hom_cols`: an additive map `β : Mat(k × m) → Mat(m × k')` with `β(Y gᵀ) = g^{[r]} β(Y)` for
  `g ∈ SL_m(K)` is `Y ↦ (Y^{[r]})ᵀ K'` (natural intertwiner matching, `family:odd-whole-hom`, from
  `hom_nat`).
* `chi_form`: a function `χ` of `Y ∈ Hom_K(E, Z)` with the cocycle identity of the radical, the
  central sign and Levi equivariance, whose values have vanishing blocks `(F, F)`, `(F, Z)`,
  `(Z, F)` (the commuting identities with the centre, `family:odd-whole-hom`), is the coboundary of a
  matrix `D` supported on `Z ⊗ Z` (`family:odd-whole-hom`): the additive diagonal blocks vanish by the
  central sign, the blocks `(E, Z)` and `(Z, E)` are `Y^{[r₁]ᵀ} K₁` and `K₂ᵀ Y^{[r₂]}` by
  intertwiner matching, comparing the two multiplication orders gives `H₁ K₂ᵀ = K₁ H₂ᵀ`, and the
  remaining `(E, E)` block is `Y^{[r₁]ᵀ} K₁ H₂ᵀ Y^{[r₂]}` up to an additive even remainder, which
  vanishes. Then `D = H₁⁻¹ K₁` on `Z ⊗ Z`.
-/

namespace GroupIso.Classical.P6Orth

open Matrix GroupIso.Classical

section Shape

variable {K : Type} [Field K] {m k n : ℕ} (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

/-- The two-sided action of `u(Y, C)` on a matrix with vanishing blocks `(F, F)`, `(F, Z)`,
`(Z, F)`. -/
theorem rad_sand_shape (H₁ H₂ : Matrix (Fin k) (Fin k) K) (Y₁ Y₂ : Matrix (Fin k) (Fin m) K)
    (C₁ C₂ : Matrix (Fin m) (Fin m) K) (X : Matrix (Fin n) (Fin n) K)
    (hFF : blk σ .F .F X = 0) (hFZ : blk σ .F .Z X = 0) (hZF : blk σ .Z .F X = 0) :
    radM σ H₁ Y₁ C₁ * X * (radM σ H₂ Y₂ C₂)ᵀ =
      mk9 σ (blk σ .E .E X + C₁ * blk σ .F .E X + Y₁ᵀ * H₁ * blk σ .Z .E X +
          blk σ .E .F X * C₂ᵀ + (blk σ .E .Z X + Y₁ᵀ * H₁ * blk σ .Z .Z X) * (Y₂ᵀ * H₂)ᵀ)
        (blk σ .E .F X) (blk σ .E .Z X + Y₁ᵀ * H₁ * blk σ .Z .Z X - blk σ .E .F X * Y₂ᵀ)
        (blk σ .F .E X) 0 0
        (blk σ .Z .E X - Y₁ * blk σ .F .E X + blk σ .Z .Z X * (Y₂ᵀ * H₂)ᵀ) 0 (blk σ .Z .Z X) := by
  conv_lhs => rw [eq_mk9 σ X]
  rw [hFF, hFZ, hZF, radM, radM, mk9_transpose, mk9_mul, mk9_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, Matrix.transpose_one, Matrix.transpose_zero, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.transpose_neg, Matrix.add_mul, Matrix.mul_assoc]
  congr 1 <;> abel

end Shape

section Cols

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

/-- **Natural intertwiner matching for columns** (`family:odd-whole-hom`): an additive map
`β : Mat(k × m) → Mat(m × k')` with `β(Y gᵀ) = g^{[r]} β(Y)` for `g ∈ SL_m(K)`, `m ≥ 3`, is
`Y ↦ (Y^{[r]})ᵀ K'`. -/
theorem hom_cols (hm : 3 ≤ m) (r : ℕ) {k k' : ℕ}
    (β : Matrix (Fin k) (Fin m) K → Matrix (Fin m) (Fin k') K)
    (hadd : ∀ Y Y', β (Y + Y') = β Y + β Y')
    (heq : ∀ g ∈ slG K m, ∀ Y, β (Y * (g : Matrix (Fin m) (Fin m) K)ᵀ) =
      ((twistHom p m r g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * β Y) :
    ∃ K' : Matrix (Fin k) (Fin k') K, ∀ Y, β Y = (Y.map (iterateFrobenius K p r))ᵀ * K' := by
  set φ := iterateFrobenius K p r
  have h0 : β 0 = 0 := by
    have := hadd 0 0; simp only [add_zero] at this
    exact left_eq_add.mp this
  have hrow : ∀ (l : Fin k) (j : Fin k'), ∃ κ : K, ∀ y : Fin m → K,
      (fun i => β (vecMulVec (Pi.single l 1) y) i j) = κ • fun i => φ (y i) := by
    intro l j
    refine hom_nat hm r (fun y => fun i => β (vecMulVec (Pi.single l 1) y) i j) ?_ ?_
    · intro y y'
      funext i
      rw [vecMulVec_add, hadd]
      rfl
    · intro g hg y
      funext i
      rw [vecMulVec_mulVec_right, heq g hg]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  choose κ hκ using hrow
  refine ⟨Matrix.of fun l j => κ l j, fun Y => ?_⟩
  have hsum : ∀ s : Finset (Fin k), β (∑ l ∈ s, vecMulVec (Pi.single l 1) (Y l)) =
      ∑ l ∈ s, Matrix.of fun i j => κ l j * φ (Y l i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert l s hl ih =>
      rw [Finset.sum_insert hl, hadd, ih, Finset.sum_insert hl]
      congr 1
      ext i j
      have := congrFun (hκ l j (Y l)) i
      simpa using this
  conv_lhs => rw [eq_sum_rows Y]
  rw [hsum]
  ext i j
  simp [Matrix.mul_apply, mul_comm]

end Cols

section Chi

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m k n : ℕ}
  (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

omit [Fact p.Prime] [CharP K p] in
/-- `(E_la)ᵀ N E_l'b = N_ll' E_ab`. -/
theorem single_sandwich {k : ℕ} (N : Matrix (Fin k) (Fin k) K) (l l' : Fin k) (a b : Fin m) :
    (single l a (1 : K))ᵀ * N * single l' b (1 : K) = single a b (N l l') := by
  rw [Matrix.transpose_single, Matrix.single_mul_mul_single, one_mul, mul_one]

omit [Fact p.Prime] [CharP K p] in
theorem single_one_map {k : ℕ} (f : K →+* K) (l : Fin k) (a : Fin m) :
    (single l a (1 : K)).map f = single l a 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] [CharP K p] in
/-- An additive even function vanishes (characteristic not two). -/
theorem even_additive_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module K B]
    (h2 : (2 : K) ≠ 0) (f : A → B) (hadd : ∀ x y, f (x + y) = f x + f y)
    (heven : ∀ x, f (-x) = f x) : ∀ x, f x = 0 := by
  intro x
  have h0 : f 0 = 0 := by
    have := hadd 0 0; simp only [add_zero] at this
    exact left_eq_add.mp this
  have h := hadd x (-x)
  rw [add_neg_cancel, h0, heven, ← two_smul K (f x)] at h
  exact (smul_eq_zero.1 h.symm).resolve_left h2

/-- **The cocycle on the radical outside its centre** (`family:odd-whole-hom`). Let `χ` be a function
of `Y ∈ Mat(k × m)` (the parameter of `u(Y, C)`) with values in `Mat(n, K)` whose blocks `(F, F)`,
`(F, Z)`, `(Z, F)` vanish, with the cocycle identity of the radical, the central sign and Levi
equivariance. Then `χ` is the coboundary of a matrix supported on `Z ⊗ Z`. -/
theorem chi_form (hm : 3 ≤ m) (h2 : (2 : K) ≠ 0) (r₁ r₂ : ℕ) (H₁ H₂ : Matrix (Fin k) (Fin k) K)
    (hH₁ : IsUnit H₁.det) (C₁ C₂ : Matrix (Fin k) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (χ : Matrix (Fin k) (Fin m) K → Matrix (Fin n) (Fin n) K)
    (hshape : ∀ Y, blk σ .F .F (χ Y) = 0 ∧ blk σ .F .Z (χ Y) = 0 ∧ blk σ .Z .F (χ Y) = 0)
    (hadd : ∀ Y Y', χ (Y + Y') = χ Y + radM σ H₁ (Y.map (iterateFrobenius K p r₁)) (C₁ Y) *
      χ Y' * (radM σ H₂ (Y.map (iterateFrobenius K p r₂)) (C₂ Y))ᵀ)
    (hneg : ∀ Y, χ (-Y) =
      leviM σ (-1 : GL (Fin m) K) * χ Y * (leviM σ (-1 : GL (Fin m) K))ᵀ)
    (hlevi : ∀ g ∈ slG K m, ∀ Y, χ (Y * (g : Matrix (Fin m) (Fin m) K)ᵀ) =
      leviM σ (twistHom p m r₁ g) * χ Y * (leviM σ (twistHom p m r₂ g))ᵀ) :
    ∃ DZ : Matrix (Fin k) (Fin k) K, ∀ Y (C₁' C₂' : Matrix (Fin m) (Fin m) K),
      χ Y = radM σ H₁ (Y.map (iterateFrobenius K p r₁)) C₁' * mk9 σ 0 0 0 0 0 0 0 0 DZ *
        (radM σ H₂ (Y.map (iterateFrobenius K p r₂)) C₂')ᵀ - mk9 σ 0 0 0 0 0 0 0 0 DZ := by
  set φ₁ := iterateFrobenius K p r₁ with hφ₁
  set φ₂ := iterateFrobenius K p r₂ with hφ₂
  have hm2 : 2 ≤ m := by omega
  -- the cocycle identity, blockwise
  have hadd9 : ∀ Y Y' (B₁ B₂ : Blk), blk σ B₁ B₂ (χ (Y + Y')) = blk σ B₁ B₂ (χ Y) +
      blk σ B₁ B₂ (radM σ H₁ (Y.map φ₁) (C₁ Y) * χ Y' * (radM σ H₂ (Y.map φ₂) (C₂ Y))ᵀ) :=
    fun Y Y' B₁ B₂ => by rw [hadd Y Y', blk_add]
  have hadd9' : ∀ Y Y' (B₁ B₂ : Blk), blk σ B₁ B₂ (χ (Y + Y')) = blk σ B₁ B₂ (χ Y) +
      blk σ B₁ B₂ (mk9 σ (blk σ .E .E (χ Y') + C₁ Y * blk σ .F .E (χ Y') +
          (Y.map φ₁)ᵀ * H₁ * blk σ .Z .E (χ Y') + blk σ .E .F (χ Y') * (C₂ Y)ᵀ +
          (blk σ .E .Z (χ Y') + (Y.map φ₁)ᵀ * H₁ * blk σ .Z .Z (χ Y')) * ((Y.map φ₂)ᵀ * H₂)ᵀ)
        (blk σ .E .F (χ Y'))
        (blk σ .E .Z (χ Y') + (Y.map φ₁)ᵀ * H₁ * blk σ .Z .Z (χ Y') -
          blk σ .E .F (χ Y') * (Y.map φ₂)ᵀ)
        (blk σ .F .E (χ Y')) 0 0
        (blk σ .Z .E (χ Y') - Y.map φ₁ * blk σ .F .E (χ Y') +
          blk σ .Z .Z (χ Y') * ((Y.map φ₂)ᵀ * H₂)ᵀ) 0 (blk σ .Z .Z (χ Y'))) :=
    fun Y Y' B₁ B₂ => by
      rw [hadd9, rad_sand_shape σ _ _ _ _ _ _ _ (hshape Y').1 (hshape Y').2.1 (hshape Y').2.2]
  -- the central sign, blockwise
  have hneg9 : ∀ Y (B₁ B₂ : Blk), blk σ B₁ B₂ (χ (-Y)) =
      blk σ B₁ B₂ (leviM σ (-1 : GL (Fin m) K) * χ Y * (leviM σ (-1 : GL (Fin m) K))ᵀ) :=
    fun Y B₁ B₂ => by rw [hneg Y]
  simp only [levi_sandwich] at hneg9
  -- Levi equivariance, blockwise
  have hlevi9 : ∀ g ∈ slG K m, ∀ Y (B₁ B₂ : Blk),
      blk σ B₁ B₂ (χ (Y * (g : Matrix (Fin m) (Fin m) K)ᵀ)) =
        blk σ B₁ B₂ (leviM σ (twistHom p m r₁ g) * χ Y * (leviM σ (twistHom p m r₂ g))ᵀ) :=
    fun g hg Y B₁ B₂ => by rw [hlevi g hg Y]
  simp only [levi_sandwich] at hlevi9
  -- Step 1: the additive diagonal blocks vanish by the central sign
  have hEF : ∀ Y, blk σ .E .F (χ Y) = 0 :=
    even_additive_zero h2 (fun Y => blk σ .E .F (χ Y))
      (fun Y Y' => by simpa using hadd9' Y Y' .E .F)
      (fun Y => by simpa [Units.val_neg] using hneg9 Y .E .F)
  have hFE : ∀ Y, blk σ .F .E (χ Y) = 0 :=
    even_additive_zero h2 (fun Y => blk σ .F .E (χ Y))
      (fun Y Y' => by simpa using hadd9' Y Y' .F .E)
      (fun Y => by simpa [Units.val_neg] using hneg9 Y .F .E)
  have hZZ : ∀ Y, blk σ .Z .Z (χ Y) = 0 :=
    even_additive_zero h2 (fun Y => blk σ .Z .Z (χ Y))
      (fun Y Y' => by simpa using hadd9' Y Y' .Z .Z)
      (fun Y => by simpa [Units.val_neg] using hneg9 Y .Z .Z)
  -- Step 2: natural intertwiner matching for the blocks `(E, Z)` and `(Z, E)`
  obtain ⟨K₁, hK₁⟩ := hom_cols hm r₁ (fun Y => blk σ .E .Z (χ Y))
    (fun Y Y' => by simpa [hEF, hZZ] using hadd9' Y Y' .E .Z)
    (fun g hg Y => by simpa using hlevi9 g hg Y .E .Z)
  obtain ⟨K₂, hK₂⟩ := hom_cols hm r₂ (fun Y => (blk σ .Z .E (χ Y))ᵀ)
    (fun Y Y' => by
      have := hadd9' Y Y' .Z .E
      simp only [hFE, hZZ, blk_mk9_ZE, Matrix.mul_zero, Matrix.zero_mul, sub_zero,
        add_zero] at this
      rw [this, Matrix.transpose_add])
    (fun g hg Y => by
      have := hlevi9 g hg Y .Z .E
      rw [blk_mk9_ZE] at this
      rw [this, Matrix.transpose_mul, Matrix.transpose_transpose])
  have hEZ : ∀ Y, blk σ .E .Z (χ Y) = (Y.map φ₁)ᵀ * K₁ := hK₁
  have hZE : ∀ Y, blk σ .Z .E (χ Y) = K₂ᵀ * Y.map φ₂ := fun Y => by
    rw [← Matrix.transpose_transpose (blk σ .Z .E (χ Y)), hK₂ Y, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  -- Step 3: the block `(E, E)`
  have hEE_add : ∀ Y Y', blk σ .E .E (χ (Y + Y')) = blk σ .E .E (χ Y) + (blk σ .E .E (χ Y') +
      (Y.map φ₁)ᵀ * H₁ * (K₂ᵀ * Y'.map φ₂) + (Y'.map φ₁)ᵀ * K₁ * (H₂ᵀ * Y.map φ₂)) := by
    intro Y Y'
    have := hadd9' Y Y' .E .E
    simp only [hFE, hEF, hZZ, hEZ, hZE, blk_mk9_EE, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.transpose_mul, Matrix.transpose_transpose] at this
    rw [this]
  -- comparing the two multiplication orders
  have hN : H₁ * K₂ᵀ = K₁ * H₂ᵀ := by
    ext l l'
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin m, a ≠ b :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    have e1 := hEE_add (single l a (1 : K)) (single l' b (1 : K))
    have e2 := hEE_add (single l' b (1 : K)) (single l a (1 : K))
    rw [add_comm (single l' b (1 : K))] at e2
    rw [e2] at e1
    simp only [single_one_map] at e1
    have e3 := congrFun (congrFun e1 a) b
    simp only [Matrix.add_apply, ← Matrix.mul_assoc] at e3
    rw [show (single l a (1 : K))ᵀ * H₁ * K₂ᵀ * single l' b (1 : K) =
          single a b ((H₁ * K₂ᵀ) l l') by
        rw [Matrix.mul_assoc _ H₁, single_sandwich],
      show (single l' b (1 : K))ᵀ * K₁ * H₂ᵀ * single l a (1 : K) =
          single b a ((K₁ * H₂ᵀ) l' l) by
        rw [Matrix.mul_assoc _ K₁, single_sandwich],
      show (single l' b (1 : K))ᵀ * H₁ * K₂ᵀ * single l a (1 : K) =
          single b a ((H₁ * K₂ᵀ) l' l) by
        rw [Matrix.mul_assoc _ H₁, single_sandwich],
      show (single l a (1 : K))ᵀ * K₁ * H₂ᵀ * single l' b (1 : K) =
          single a b ((K₁ * H₂ᵀ) l l') by
        rw [Matrix.mul_assoc _ K₁, single_sandwich]] at e3
    simp only [Matrix.single_apply, hab, Ne.symm hab, and_self, ite_true, ite_false] at e3
    linear_combination -e3
  -- the additive even remainder of the block `(E, E)` vanishes
  have hε := even_additive_zero h2
    (fun Y => blk σ .E .E (χ Y) - (Y.map φ₁)ᵀ * K₁ * (H₂ᵀ * Y.map φ₂))
    (fun Y Y' => by
      simp only [hEE_add, Matrix.map_add _ (map_add φ₁), Matrix.map_add _ (map_add φ₂),
        Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      have : (Y.map φ₁)ᵀ * H₁ * (K₂ᵀ * Y'.map φ₂) = (Y.map φ₁)ᵀ * K₁ * (H₂ᵀ * Y'.map φ₂) := by
        rw [Matrix.mul_assoc _ H₁, ← Matrix.mul_assoc H₁, hN, Matrix.mul_assoc K₁,
          ← Matrix.mul_assoc]
      rw [this]
      abel)
    (fun Y => by
      have := hneg9 Y .E .E
      simp only [Units.val_neg, Units.val_one, blk_mk9_EE, Matrix.neg_mul, Matrix.one_mul,
        Matrix.transpose_neg, Matrix.transpose_one, Matrix.mul_neg, Matrix.mul_one,
        neg_neg] at this
      simp only [this, Matrix.map_neg _ (map_neg φ₁), Matrix.map_neg _ (map_neg φ₂),
        Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg])
  have hEE : ∀ Y, blk σ .E .E (χ Y) = (Y.map φ₁)ᵀ * K₁ * (H₂ᵀ * Y.map φ₂) := fun Y =>
    sub_eq_zero.1 (hε Y)
  -- the coboundary of `D` supported on `Z ⊗ Z`
  refine ⟨H₁⁻¹ * K₁, fun Y C₁' C₂' => ?_⟩
  rw [rad_sand_shape σ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
  rw [mk9_sub]
  simp only [blk_mk9_EE, blk_mk9_EF, blk_mk9_EZ, blk_mk9_FE, blk_mk9_ZE, blk_mk9_ZZ,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero, sub_self]
  refine mat_ext σ fun B₁ B₂ => ?_
  cases B₁ <;> cases B₂ <;>
    simp only [blk_mk9_EE, blk_mk9_EF, blk_mk9_EZ, blk_mk9_FE, blk_mk9_FF, blk_mk9_FZ,
      blk_mk9_ZE, blk_mk9_ZF, blk_mk9_ZZ]
  · rw [hEE, Matrix.mul_assoc _ H₁, Matrix.mul_nonsing_inv_cancel_left _ _ hH₁,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · exact hEF Y
  · rw [hEZ, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hH₁]
  · exact hFE Y
  · exact (hshape Y).1
  · exact (hshape Y).2.1
  · rw [hZE, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc H₁⁻¹ K₁, ← hN, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH₁,
      Matrix.one_mul]
  · exact (hshape Y).2.2
  · exact hZZ Y

end Chi

end GroupIso.Classical.P6Orth
