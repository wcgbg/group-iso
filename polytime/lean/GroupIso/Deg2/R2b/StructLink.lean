import GroupIso.MatrixGroup.LC.LinkCore

/-!
# The structural part of `transport:joint-core`: composing diagonal links

`thm:large-component` (item 4 of `thm:large-component`: "coordinate identifications realising the
diagonal links") and `transport:joint-core` (the proof of `transport:joint-core`, which identifies the
natural module of every block of a selected factor with a field twist of the natural module of
its first block, or of its dual). The links of `thm:large-component` relate consecutive blocks of
a factor (`LinkSpec`); this file composes them.

A relation between `A₀ : ι → GL(a₀, K₀)` and `A : ι → GL(a, K)` is a field isomorphism
`σ : K₀ ≅ K`, the natural/dual alternative `δ` and an invertible `P` with
`A(q) P = P φ(A₀(q))` for every `q`, where `φ = twistHom σ δ` (`σ` entrywise, followed by the
inverse transpose when `δ` holds).

* `natM δ h`: `h`, or its inverse transpose `(h⁻¹)ᵀ` (the action on the natural module or on its
  dual).
* `twistHom_comp`, `invT_twistHom`, `twistHom_val'`: the twists compose.
* `chain_step`: a relation followed by a link is a relation.
* `twistEquiv`: the additive isomorphism `y ↦ P σ(y)` of a relation, which carries the action
  `natM δ (A₀(q))` to `A(q)` (`twistEquiv_mulVec`).

Everything here is proved.
-/

namespace GroupIso.Deg2.R2bStruct

open Matrix GroupIso.MatrixGroup.LCLink

/-! ### Twists -/

section Twist

variable {K₀ K₁ K₂ : Type*} [CommRing K₀] [CommRing K₁] [CommRing K₂] {a : ℕ}

/-- `h` or its inverse transpose: the action of `h` on the natural module or on its dual. -/
def natM (δ : Bool) (h : GL (Fin a) K₀) : Matrix (Fin a) (Fin a) K₀ :=
  if δ then (((h⁻¹ : GL (Fin a) K₀)) : Matrix (Fin a) (Fin a) K₀)ᵀ
  else (h : Matrix (Fin a) (Fin a) K₀)

theorem natM_mul (δ : Bool) (g h : GL (Fin a) K₀) : natM δ (g * h) = natM δ g * natM δ h := by
  cases δ
  · simp [natM]
  · simp [natM, Matrix.transpose_mul]

theorem natM_one (δ : Bool) : natM δ (1 : GL (Fin a) K₀) = 1 := by
  cases δ <;> simp [natM]

/-- The value of a twist is `σ` applied entrywise to `natM`. -/
theorem twistHom_val' (σ : K₀ →+* K₁) (δ : Bool) (h : GL (Fin a) K₀) :
    ((twistHom σ δ h : GL (Fin a) K₁) : Matrix (Fin a) (Fin a) K₁) = (natM δ h).map σ := by
  cases δ
  · simp [twistHom, natM]
  · simp only [twistHom, ↓reduceIte, MonoidHom.comp_apply, natM]
    rw [Matrix.transpose_map]
    show ((((Units.map (σ.mapMatrix : Matrix (Fin a) (Fin a) K₀ →+* _).toMonoidHom h)⁻¹ :
      GL (Fin a) K₁)) : Matrix (Fin a) (Fin a) K₁)ᵀ = _
    rw [← map_inv]
    rfl

/-- The matrix `σ(X)` of a unit. -/
theorem units_map_val (σ : K₁ →+* K₂) (X : GL (Fin a) K₁) :
    ((Units.map (σ.mapMatrix : Matrix (Fin a) (Fin a) K₁ →+* _).toMonoidHom X :
      GL (Fin a) K₂) : Matrix (Fin a) (Fin a) K₂) = (X : Matrix (Fin a) (Fin a) K₁).map σ := rfl

/-- Applying `σ₂` entrywise to a twist by `σ₁` is the twist by `σ₂ ∘ σ₁`. -/
theorem map_twistHom (σ₁ : K₀ →+* K₁) (σ₂ : K₁ →+* K₂) (δ : Bool) (h : GL (Fin a) K₀) :
    ((twistHom σ₁ δ h : GL (Fin a) K₁) : Matrix (Fin a) (Fin a) K₁).map σ₂ =
      ((twistHom (σ₂.comp σ₁) δ h : GL (Fin a) K₂) : Matrix (Fin a) (Fin a) K₂) := by
  rw [twistHom_val', twistHom_val', Matrix.map_map]
  rfl

/-- The inverse of a twist is the twist of the inverse. -/
theorem twistHom_inv_val (σ : K₀ →+* K₁) (δ : Bool) (h : GL (Fin a) K₀) :
    (((twistHom σ δ h)⁻¹ : GL (Fin a) K₁) : Matrix (Fin a) (Fin a) K₁) =
      ((twistHom σ δ h⁻¹ : GL (Fin a) K₁) : Matrix (Fin a) (Fin a) K₁) := by
  rw [map_inv]

/-- The inverse transpose of a twist is the twist with the other alternative. -/
theorem invT_twistHom (σ : K₀ →+* K₁) (δ : Bool) (h : GL (Fin a) K₀) :
    ((((twistHom σ δ h)⁻¹ : GL (Fin a) K₁)) : Matrix (Fin a) (Fin a) K₁)ᵀ =
      ((twistHom σ (!δ) h : GL (Fin a) K₁) : Matrix (Fin a) (Fin a) K₁) := by
  rw [twistHom_inv_val, twistHom_val', twistHom_val']
  cases δ
  · simp [natM, Matrix.transpose_map]
  · simp [natM, Matrix.transpose_map]

end Twist

/-! ### Composing a relation with a link -/

section Chain

variable {ι : Type*} {K₀ K₁ K₂ : Type*} [CommRing K₀] [CommRing K₁] [CommRing K₂] {a₀ a₁ a₂ : ℕ}

/-- If `X P = P Y` with `P S = S P = 1`, then `S X⁻¹ = Y⁻¹ S`. -/
theorem inv_conj {X : GL (Fin a₁) K₁} {Y : GL (Fin a₀) K₁} {P : Matrix (Fin a₁) (Fin a₀) K₁}
    {S : Matrix (Fin a₀) (Fin a₁) K₁} (hPS : P * S = 1) (hSP : S * P = 1)
    (h : (X : Matrix (Fin a₁) (Fin a₁) K₁) * P = P * (Y : Matrix (Fin a₀) (Fin a₀) K₁)) :
    S * ((X⁻¹ : GL (Fin a₁) K₁) : Matrix (Fin a₁) (Fin a₁) K₁) =
      ((Y⁻¹ : GL (Fin a₀) K₁) : Matrix (Fin a₀) (Fin a₀) K₁) * S := by
  have hSX : S * (X : Matrix (Fin a₁) (Fin a₁) K₁) = (Y : Matrix (Fin a₀) (Fin a₀) K₁) * S := by
    calc S * (X : Matrix (Fin a₁) (Fin a₁) K₁) = S * (X : Matrix (Fin a₁) (Fin a₁) K₁) * (P * S) := by
          rw [hPS, Matrix.mul_one]
      _ = S * ((X : Matrix (Fin a₁) (Fin a₁) K₁) * P) * S := by simp only [Matrix.mul_assoc]
      _ = (Y : Matrix (Fin a₀) (Fin a₀) K₁) * S := by
          rw [h, ← Matrix.mul_assoc, hSP, Matrix.one_mul]
  calc S * ((X⁻¹ : GL (Fin a₁) K₁) : Matrix (Fin a₁) (Fin a₁) K₁)
      = ((Y⁻¹ : GL (Fin a₀) K₁) : Matrix (Fin a₀) (Fin a₀) K₁) * (Y : Matrix (Fin a₀) (Fin a₀) K₁) *
          S * ((X⁻¹ : GL (Fin a₁) K₁) : Matrix (Fin a₁) (Fin a₁) K₁) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    _ = ((Y⁻¹ : GL (Fin a₀) K₁) : Matrix (Fin a₀) (Fin a₀) K₁) * (S * (X : Matrix (Fin a₁) (Fin a₁) K₁))
          * ((X⁻¹ : GL (Fin a₁) K₁) : Matrix (Fin a₁) (Fin a₁) K₁) := by
        rw [hSX]; simp only [Matrix.mul_assoc]
    _ = ((Y⁻¹ : GL (Fin a₀) K₁) : Matrix (Fin a₀) (Fin a₀) K₁) * S := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mul_one]

/-- **A relation followed by a link is a relation** (`thm:large-component`, `transport:joint-core`): from
`A₁(q) P₁ = P₁ φ₁(A₀(q))` and `A₂(q) T = T φ₂(A₁(q))`, with `P₁` and `T` invertible, there is an
invertible `P₂` with `A₂(q) P₂ = P₂ φ(A₀(q))`, where `φ` twists by `σ₂ ∘ σ₁` and the composite
alternative. -/
theorem chain_step (A₀ : ι → GL (Fin a₀) K₀) (A₁ : ι → GL (Fin a₁) K₁)
    (A₂ : ι → GL (Fin a₂) K₂) (σ₁ : K₀ →+* K₁) (δ₁ : Bool)
    {P₁ : Matrix (Fin a₁) (Fin a₀) K₁} {S₁ : Matrix (Fin a₀) (Fin a₁) K₁} (hPS : P₁ * S₁ = 1)
    (hSP : S₁ * P₁ = 1)
    (h₁ : ∀ q, (A₁ q : Matrix (Fin a₁) (Fin a₁) K₁) * P₁ =
      P₁ * (twistHom σ₁ δ₁ (A₀ q) : Matrix (Fin a₀) (Fin a₀) K₁))
    (σ₂ : K₁ →+* K₂) (δ₂ : Bool) {T : Matrix (Fin a₂) (Fin a₁) K₂}
    {T' : Matrix (Fin a₁) (Fin a₂) K₂} (hTT : T * T' = 1) (hTT' : T' * T = 1)
    (h₂ : ∀ q, (A₂ q : Matrix (Fin a₂) (Fin a₂) K₂) * T =
      T * (twistHom σ₂ δ₂ (A₁ q) : Matrix (Fin a₁) (Fin a₁) K₂)) :
    ∃ (P₂ : Matrix (Fin a₂) (Fin a₀) K₂) (S₂ : Matrix (Fin a₀) (Fin a₂) K₂),
      P₂ * S₂ = 1 ∧ S₂ * P₂ = 1 ∧
      ∀ q, (A₂ q : Matrix (Fin a₂) (Fin a₂) K₂) * P₂ =
        P₂ * (twistHom (σ₂.comp σ₁) (xor δ₁ δ₂) (A₀ q) : Matrix (Fin a₀) (Fin a₀) K₂) := by
  have hmap1 : (P₁.map σ₂) * (S₁.map σ₂) = 1 := by
    rw [← Matrix.map_mul, hPS, Matrix.map_one _ σ₂.map_zero σ₂.map_one]
  have hmap2 : (S₁.map σ₂) * (P₁.map σ₂) = 1 := by
    rw [← Matrix.map_mul, hSP, Matrix.map_one _ σ₂.map_zero σ₂.map_one]
  cases δ₂
  · refine ⟨T * P₁.map σ₂, S₁.map σ₂ * T', ?_, ?_, fun q => ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P₁.map σ₂), hmap1, Matrix.one_mul, hTT]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc T', hTT', Matrix.one_mul, hmap2]
    · have hq := h₂ q
      rw [twistHom_val', show natM false (A₁ q) = (A₁ q : Matrix (Fin a₁) (Fin a₁) K₁) from rfl]
        at hq
      rw [← Matrix.mul_assoc, hq, Matrix.mul_assoc, ← Matrix.map_mul, h₁ q, Matrix.map_mul,
        map_twistHom, Matrix.mul_assoc, Bool.xor_false]
  · refine ⟨T * (S₁.map σ₂)ᵀ, (P₁.map σ₂)ᵀ * T', ?_, ?_, fun q => ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (S₁.map σ₂)ᵀ, ← Matrix.transpose_mul, hmap1,
        Matrix.transpose_one, Matrix.one_mul, hTT]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc T', hTT', Matrix.one_mul, ← Matrix.transpose_mul,
        hmap2, Matrix.transpose_one]
    · have hq := h₂ q
      rw [twistHom_val'] at hq
      have hc := inv_conj hPS hSP (h₁ q)
      have hc' := congrArg (fun M => (M.map σ₂)ᵀ) hc
      simp only [Matrix.map_mul, Matrix.transpose_mul] at hc'
      rw [← Matrix.mul_assoc, hq, Matrix.mul_assoc, Bool.xor_true]
      rw [show natM true (A₁ q) = (((A₁ q)⁻¹ : GL (Fin a₁) K₁) : Matrix (Fin a₁) (Fin a₁) K₁)ᵀ
        from rfl, Matrix.transpose_map, hc', Matrix.mul_assoc]
      congr 2
      rw [twistHom_inv_val, map_twistHom, ← twistHom_inv_val, invT_twistHom]

end Chain

/-! ### The additive identification of a relation -/

section Equiv

variable {K₀ K : Type*} [CommRing K₀] [CommRing K] {a₀ a : ℕ}

/-- The additive isomorphism `y ↦ P σ(y)` of an invertible `P` and a ring isomorphism `σ`. -/
def twistEquiv (σ : K₀ ≃+* K) {P : Matrix (Fin a) (Fin a₀) K} {S : Matrix (Fin a₀) (Fin a) K}
    (hPS : P * S = 1) (hSP : S * P = 1) : (Fin a₀ → K₀) ≃+ (Fin a → K) where
  toFun y := P *ᵥ fun i => σ (y i)
  invFun z := fun i => σ.symm ((S *ᵥ z) i)
  left_inv y := by
    funext i
    simp only [Matrix.mulVec_mulVec, hSP, Matrix.one_mulVec, RingEquiv.symm_apply_apply]
  right_inv z := by
    simp only [RingEquiv.apply_symm_apply]
    rw [show (fun i => (S *ᵥ z) i) = S *ᵥ z from rfl, Matrix.mulVec_mulVec, hPS,
      Matrix.one_mulVec]
  map_add' y y' := by
    simp only [Pi.add_apply, map_add]
    rw [show (fun i => σ (y i) + σ (y' i)) = (fun i => σ (y i)) + (fun i => σ (y' i)) from rfl,
      Matrix.mulVec_add]

theorem twistEquiv_apply (σ : K₀ ≃+* K) {P : Matrix (Fin a) (Fin a₀) K}
    {S : Matrix (Fin a₀) (Fin a) K} (hPS : P * S = 1) (hSP : S * P = 1) (y : Fin a₀ → K₀) :
    twistEquiv σ hPS hSP y = P *ᵥ fun i => σ (y i) := rfl

/-- **The identification of a relation carries the natural (or dual) action of `A₀(q)` to
`A(q)`.** -/
theorem twistEquiv_mulVec (σ : K₀ ≃+* K) (δ : Bool) {P : Matrix (Fin a) (Fin a₀) K}
    {S : Matrix (Fin a₀) (Fin a) K} (hPS : P * S = 1) (hSP : S * P = 1) {h₀ : GL (Fin a₀) K₀}
    {h : GL (Fin a) K}
    (hrel : (h : Matrix (Fin a) (Fin a) K) * P =
      P * (twistHom (σ : K₀ →+* K) δ h₀ : Matrix (Fin a₀) (Fin a₀) K)) (y : Fin a₀ → K₀) :
    twistEquiv σ hPS hSP (natM δ h₀ *ᵥ y) = (h : Matrix (Fin a) (Fin a) K) *ᵥ
      twistEquiv σ hPS hSP y := by
  rw [twistEquiv_apply, twistEquiv_apply, Matrix.mulVec_mulVec, hrel, ← Matrix.mulVec_mulVec,
    twistHom_val']
  congr 1
  funext i
  exact RingHom.map_mulVec (σ : K₀ →+* K) (natM δ h₀) y i

/-- The inverse direction of `twistEquiv_mulVec`. -/
theorem twistEquiv_symm_mulVec (σ : K₀ ≃+* K) (δ : Bool) {P : Matrix (Fin a) (Fin a₀) K}
    {S : Matrix (Fin a₀) (Fin a) K} (hPS : P * S = 1) (hSP : S * P = 1) {h₀ : GL (Fin a₀) K₀}
    {h : GL (Fin a) K}
    (hrel : (h : Matrix (Fin a) (Fin a) K) * P =
      P * (twistHom (σ : K₀ →+* K) δ h₀ : Matrix (Fin a₀) (Fin a₀) K)) (z : Fin a → K) :
    (twistEquiv σ hPS hSP).symm ((h : Matrix (Fin a) (Fin a) K) *ᵥ z) =
      natM δ h₀ *ᵥ (twistEquiv σ hPS hSP).symm z := by
  apply (twistEquiv σ hPS hSP).injective
  rw [AddEquiv.apply_symm_apply, twistEquiv_mulVec σ δ hPS hSP hrel, AddEquiv.apply_symm_apply]

end Equiv

end GroupIso.Deg2.R2bStruct
