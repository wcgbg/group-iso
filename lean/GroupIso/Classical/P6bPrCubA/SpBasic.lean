import GroupIso.Classical.P6bPrCubA.Weight

/-!
# The symplectic coordinate argument: planes

Part of the coordinate argument for one symplectic factor (`tensor:binary-insertion-support`), in the
namespace `GroupIso.Classical.P6bPrCubA`.

* `adm3_single`: three elements of one factor of order dividing three with
  `(g_j - 1)(g_l - 1) = 0` (`j ≠ l`) form an admissible triple (on twisted modules the relation is
  mapped by the Frobenius; on duals it follows from `g⁻¹ = g²` and `(g² - 1) = (g - 1)²`).
* `slotL J r d y`: the functional `x ↦ x ⬝ φ_r(N y)` on the position with twist `r` and dual flag
  `d`, `N = J` for a natural and `N = 1` for a dual position (the polar identification). For
  `g ∈ Sp(J)`, `slotL y ∘ ρ(g) = slotL (g⁻¹ y)` (`slotL_comp`).
* `ev3 f₁ f₂ f₃`: evaluation of a cubic tensor on three functionals; `triF J … u x y z` is the
  (additive, semilinear) form of `u` on the three positions.
* `sp_planes_vanish`: if `TriKilled`, then `triF … u x y z = 0` whenever `x, y, z` lie in three
  mutually orthogonal hyperbolic planes (`PlaneTriple`): the symplectic transvection pairs of the
  planes form an admissible triple, and `slotL x ∘ E(g) = slotL x` for `x` in the plane of `g`.
-/

namespace GroupIso.Classical.P6bPrCubA

open Matrix GroupIso.Classical
open scoped TensorProduct

/-! ## Admissible triples in one factor -/

section Single

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

omit [CharP K 2] in
theorem sub_one_mul_toLin {A B : Matrix (Fin n) (Fin n) K} (h : (A - 1) * (B - 1) = 0) :
    (Matrix.toLinAlgEquiv' A - 1) * (Matrix.toLinAlgEquiv' B - 1) = 0 := by
  rw [← map_one Matrix.toLinAlgEquiv', ← map_sub, ← map_sub, ← map_mul, h, map_zero]

theorem mat_add_self (X : Matrix (Fin n) (Fin n) K) : X + X = 0 := by
  rw [← two_smul K X, CharTwo.two_eq_zero, zero_smul]

theorem sq_sub_one (X : Matrix (Fin n) (Fin n) K) : X * X - 1 = (X - 1) * (X - 1) := by
  have e : (X - 1) * (X - 1) = X * X - 1 - (X - 1) - (X - 1) := by noncomm_ring
  rw [e, sub_sub, mat_add_self, sub_zero]

theorem twistDual_sub_mul [Fintype K] (r : ℕ) (d : Bool) {g h : GL (Fin n) K} (hg : g ^ 3 = 1)
    (hh : h ^ 3 = 1)
    (hgh : ((g : Matrix (Fin n) (Fin n) K) - 1) * ((h : Matrix (Fin n) (Fin n) K) - 1) = 0)
    (hhg : ((h : Matrix (Fin n) (Fin n) K) - 1) * ((g : Matrix (Fin n) (Fin n) K) - 1) = 0) :
    ((twistDualHom 2 n r d g : Matrix (Fin n) (Fin n) K) - 1) *
      ((twistDualHom 2 n r d h : Matrix (Fin n) (Fin n) K) - 1) = 0 := by
  set φ := iterateFrobenius K 2 r
  have hmap : ∀ M : Matrix (Fin n) (Fin n) K, M.map φ - 1 = (M - 1).map φ := fun M => by
    have h1 := map_sub (φ.mapMatrix (m := Fin n)) M 1
    rw [map_one] at h1
    simpa [RingHom.mapMatrix_apply] using h1.symm
  cases d with
  | false =>
    simp only [twistDualHom, Bool.false_eq_true, ↓reduceIte]
    rw [twistHom_coe, twistHom_coe, hmap, hmap, ← Matrix.map_mul, hgh, Matrix.map_zero _
      (map_zero φ)]
  | true =>
    simp only [twistDualHom, ↓reduceIte, MonoidHom.coe_comp, Function.comp_apply]
    have hinv : ∀ k : GL (Fin n) K, k ^ 3 = 1 →
        (dualHom n (twistHom 2 n r k) : Matrix (Fin n) (Fin n) K) =
          (((k : Matrix (Fin n) (Fin n) K) * k).map φ)ᵀ := by
      intro k hk
      have hk' : k⁻¹ = k * k := by
        rw [inv_eq_iff_mul_eq_one, ← pow_two, ← pow_succ', hk]
      show ((((twistHom 2 n r k)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ = _
      rw [← map_inv, hk', map_mul, Units.val_mul, twistHom_coe, Matrix.map_mul]
    rw [hinv g hg, hinv h hh, ← Matrix.transpose_one, ← Matrix.transpose_sub,
      ← Matrix.transpose_sub, ← Matrix.transpose_mul, hmap, hmap, ← Matrix.map_mul, sq_sub_one,
      sq_sub_one]
    have : ((h : Matrix (Fin n) (Fin n) K) - 1) * ((h : Matrix (Fin n) (Fin n) K) - 1) *
        (((g : Matrix (Fin n) (Fin n) K) - 1) * ((g : Matrix (Fin n) (Fin n) K) - 1)) = 0 := by
      set A := (h : Matrix (Fin n) (Fin n) K) - 1
      set B := (g : Matrix (Fin n) (Fin n) K) - 1
      rw [show A * A * (B * B) = A * (A * B) * B by noncomm_ring, hhg, mul_zero, zero_mul]
    rw [this, Matrix.map_zero _ (map_zero φ), Matrix.transpose_zero]

end Single

section Adm

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

omit [Fintype K] in
theorem basicRep_mulSingle_eq (i : Fin t) (r : ℕ) (d : Bool) (g : (Fm i).derived) :
    basicRep (Fm := Fm) 2 i r d (Pi.mulSingle i g) =
      Matrix.toLinAlgEquiv' (twistDualHom 2 (ns i) r d (g : GL (Fin (ns i)) K) :
        Matrix (Fin (ns i)) (Fin (ns i)) K) :=
  LinearMap.ext fun v => by rw [basicRep_mulSingle_self, Matrix.toLinAlgEquiv'_apply]

/-- Three elements of one factor of order dividing three with `(g_j - 1)(g_l - 1) = 0` form an
admissible triple. -/
theorem adm3_single (i : Fin t) (g : Fin 3 → (Fm i).derived) (h3 : ∀ j, g j ^ 3 = 1)
    (hX : ∀ j l, j ≠ l →
      (((g j : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
        (((g l : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0) :
    Adm3 (fun j => (Pi.mulSingle i (g j) : KProd K ns Fm)) := by
  have h3' : ∀ j, (g j : GL (Fin (ns i)) K) ^ 3 = 1 := fun j => by
    rw [← Subgroup.coe_pow, h3 j, Subgroup.coe_one]
  refine ⟨fun j => ?_, fun j l => ?_, fun s j l hjl => ?_⟩
  · simp only
    rw [← Pi.mulSingle_pow, h3 j, Pi.mulSingle_one]
  · by_cases hjl : j = l
    · rw [hjl]
    · have hc : Commute (g j) (g l) := by
        have e : ((g j : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *
            ((g l : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) =
            ((g l : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *
            ((g j : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) := by
          rw [← sub_eq_zero]
          have e' : ∀ A B : Matrix (Fin (ns i)) (Fin (ns i)) K,
              A * B - B * A = (A - 1) * (B - 1) - (B - 1) * (A - 1) := fun A B => by
            noncomm_ring
          rw [e', hX j l hjl, hX l j (Ne.symm hjl), sub_zero]
        exact Subtype.ext (Units.ext (by simpa [Subgroup.coe_mul, Units.val_mul] using e))
      exact hc.map (MonoidHom.mulSingle (fun i => (Fm i).derived) i)
  · cases s with
    | none =>
      show ((1 : Representation K (KProd K ns Fm) (Fin 1 → K)) _ - 1) *
        ((1 : Representation K (KProd K ns Fm) (Fin 1 → K)) _ - 1) = 0
      simp
    | some x =>
      obtain ⟨i', r, d⟩ := x
      by_cases hi : i' = i
      · subst hi
        show (basicRep (Fm := Fm) 2 i' r d (Pi.mulSingle i' (g j)) - 1) *
          (basicRep (Fm := Fm) 2 i' r d (Pi.mulSingle i' (g l)) - 1) = 0
        rw [basicRep_mulSingle_eq, basicRep_mulSingle_eq]
        exact sub_one_mul_toLin (twistDual_sub_mul r d (h3' j) (h3' l) (hX j l hjl)
          (hX l j (Ne.symm hjl)))
      · show (basicRep (Fm := Fm) 2 i' r d (Pi.mulSingle i (g j)) - 1) *
          (basicRep (Fm := Fm) 2 i' r d (Pi.mulSingle i (g l)) - 1) = 0
        rw [basicRep_mulSingle_ne hi, sub_self, zero_mul]

end Adm

/-! ## Transvection pairs on orthogonal planes -/

section Pairs

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

omit [CharP K 2] in
theorem tpair_mulVec' (v w p q u : Fin n → K) :
    tpair v w p q *ᵥ u = u + (q ⬝ᵥ u) • w + (p ⬝ᵥ u + (q ⬝ᵥ u) * (p ⬝ᵥ w)) • v := by
  rw [tpair, ← Matrix.mulVec_mulVec, tv_mulVec, tv_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]

omit [CharP K 2] in
theorem tpair_sub_one_mulVec (v w p q u : Fin n → K) :
    (tpair v w p q - 1) *ᵥ u = (q ⬝ᵥ u) • w + (p ⬝ᵥ u + (q ⬝ᵥ u) * (p ⬝ᵥ w)) • v := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, tpair_mulVec']
  abel

omit [CharP K 2] in
/-- Transvection pairs on orthogonal planes: `(g - 1)(g' - 1) = 0`. -/
theorem tpair_sub_mul {v w p q v' w' p' q' : Fin n → K} (h1 : p ⬝ᵥ v' = 0) (h2 : p ⬝ᵥ w' = 0)
    (h3 : q ⬝ᵥ v' = 0) (h4 : q ⬝ᵥ w' = 0) :
    (tpair v w p q - 1) * (tpair v' w' p' q' - 1) = 0 := by
  apply mat_ext
  intro u
  rw [← Matrix.mulVec_mulVec, tpair_sub_one_mulVec v' w' p' q' u, tpair_sub_one_mulVec]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2, h3, h4, mul_zero, add_zero,
    zero_mul, zero_smul, Matrix.zero_mulVec]

theorem vec_add_self (x : Fin n → K) : x + x = 0 := by
  rw [← two_smul K x, CharTwo.two_eq_zero, zero_smul]

theorem tpair_mulVec_v {v w p q : Fin n → K} (h : TQ v w p q) : tpair v w p q *ᵥ v = w := by
  rw [tpair_mulVec h.2.2.1, h.1, h.2.2.2, one_smul, zero_add, one_smul, add_comm, ← add_assoc,
    vec_add_self, zero_add]

omit [CharP K 2] in
theorem tpair_mulVec_w {v w p q : Fin n → K} (h : TQ v w p q) :
    tpair v w p q *ᵥ w = v + w := by
  rw [tpair_mulVec h.2.2.1, h.2.1, h.2.2.1, zero_smul, add_zero, add_zero, one_smul, add_comm]

/-- `(g + g²) v = v` for the first vector of a transvection pair. -/
theorem tpair_add_sq {v w p q : Fin n → K} (h : TQ v w p q) :
    tpair v w p q *ᵥ v + tpair v w p q *ᵥ (tpair v w p q *ᵥ v) = v := by
  rw [tpair_mulVec_v h, tpair_mulVec_w h, add_left_comm, vec_add_self, add_zero]

end Pairs

/-! ## Slot functionals -/

section SlotL

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

/-- Entrywise Frobenius `x ↦ x^{[r]}`. -/
def frobV (r : ℕ) (x : Fin n → K) : Fin n → K := fun i => iterateFrobenius K 2 r (x i)

omit [Fintype K] in
theorem frobV_add (r : ℕ) (x y : Fin n → K) : frobV r (x + y) = frobV r x + frobV r y := by
  funext i; simp [frobV, map_add]

omit [Fintype K] in
theorem frobV_smul (r : ℕ) (a : K) (x : Fin n → K) :
    frobV r (a • x) = iterateFrobenius K 2 r a • frobV r x := by
  funext i; simp [frobV, map_mul]

/-- The vector of the slot functional: `φ_r(N y)`, `N = J` (natural) or `N = 1` (dual). -/
def slotVec (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (y : Fin n → K) : Fin n → K :=
  frobV r (if d then y else J *ᵥ y)

/-- The slot functional `x ↦ x ⬝ φ_r(N y)`. -/
def slotL (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (y : Fin n → K) :
    (Fin n → K) →ₗ[K] K :=
  dotL (slotVec J r d y)

omit [Fintype K] in
theorem slotL_apply (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (y x : Fin n → K) :
    slotL J r d y x = x ⬝ᵥ slotVec J r d y := rfl

omit [Fintype K] in
theorem slotVec_add (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (y y' : Fin n → K) :
    slotVec J r d (y + y') = slotVec J r d y + slotVec J r d y' := by
  cases d <;> simp [slotVec, Matrix.mulVec_add, frobV_add]

omit [Fintype K] in
theorem slotVec_smul (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (a : K) (y : Fin n → K) :
    slotVec J r d (a • y) = iterateFrobenius K 2 r a • slotVec J r d y := by
  cases d <;> simp [slotVec, Matrix.mulVec_smul, frobV_smul]

omit [Fintype K] in
theorem slotL_add (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (y y' : Fin n → K) :
    slotL J r d (y + y') = slotL J r d y + slotL J r d y' := by
  refine LinearMap.ext fun x => ?_
  simp only [slotL_apply, slotVec_add, dotProduct_add, LinearMap.add_apply]

omit [Fintype K] in
theorem slotL_smul (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (a : K) (y : Fin n → K) :
    slotL J r d (a • y) = iterateFrobenius K 2 r a • slotL J r d y := by
  refine LinearMap.ext fun x => ?_
  simp only [slotL_apply, slotVec_smul, dotProduct_smul, LinearMap.smul_apply]

omit [Fintype K] [CharP K 2] in
theorem dot_mulVec_eq (M : Matrix (Fin n) (Fin n) K) (x w : Fin n → K) :
    (M *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (Mᵀ *ᵥ w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

omit [Fintype K] in
theorem frobV_mulVec (r : ℕ) (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    frobV r (M *ᵥ x) = M.map (iterateFrobenius K 2 r) *ᵥ frobV r x := by
  funext i
  exact RingHom.map_mulVec (iterateFrobenius K 2 r) M x i

/-- **Transformation law**: for `g ∈ Sp(J)`, `slotL y ∘ ρ(g) = slotL (g⁻¹ y)` on every natural,
dual or twisted position. -/
theorem slotL_comp (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) {g : GL (Fin n) K}
    (hg : g ∈ spG J) (y : Fin n → K) :
    slotL J r d y ∘ₗ Matrix.toLinAlgEquiv' (twistDualHom 2 n r d g : Matrix (Fin n) (Fin n) K) =
      slotL J r d (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ y) := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, Matrix.toLinAlgEquiv'_apply, slotL_apply, slotL_apply,
    dot_mulVec_eq]
  congr 1
  set φ := iterateFrobenius K 2 r
  have hgi : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * g = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hgi' : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  cases d with
  | false =>
    simp only [twistDualHom, Bool.false_eq_true, ↓reduceIte, slotVec]
    rw [twistHom_coe, ← Matrix.transpose_map, ← frobV_mulVec, Matrix.mulVec_mulVec]
    congr 1
    -- `gᵀ J = J g⁻¹`
    have hsp : (g : Matrix (Fin n) (Fin n) K)ᵀ * J * g = J := by
      have := hg
      simpa [spG, formStab, Matrix.map_id] using this
    have : (g : Matrix (Fin n) (Fin n) K)ᵀ * J =
        J * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
      calc (g : Matrix (Fin n) (Fin n) K)ᵀ * J
          = (g : Matrix (Fin n) (Fin n) K)ᵀ * J * (g * ((g⁻¹ : GL (Fin n) K) :
              Matrix (Fin n) (Fin n) K)) := by rw [hgi', Matrix.mul_one]
        _ = J * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
              rw [← Matrix.mul_assoc, hsp]
    rw [this, ← Matrix.mulVec_mulVec]
  | true =>
    simp only [twistDualHom, ↓reduceIte, MonoidHom.coe_comp, Function.comp_apply, slotVec]
    show ((((twistHom 2 n r g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀᵀ *ᵥ frobV r y = _
    rw [Matrix.transpose_transpose, ← map_inv, twistHom_coe, ← frobV_mulVec]

end SlotL

/-! ## Evaluation of cubic tensors -/

section Ev3

variable {K : Type} [Field K] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]

/-- Evaluation of a cubic tensor on three functionals. -/
noncomputable def ev3 (f₁ : V₁ →ₗ[K] K) (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K) :
    V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap ∘ₗ
    TensorProduct.map f₁ ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map f₂ f₃)

theorem ev3_tmul (f₁ : V₁ →ₗ[K] K) (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K) (x : V₁) (y : V₂)
    (z : V₃) : ev3 f₁ f₂ f₃ (x ⊗ₜ (y ⊗ₜ z)) = f₁ x * (f₂ y * f₃ z) := by
  simp [ev3]

theorem ev3_map (f₁ : V₁ →ₗ[K] K) (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K) (A : V₁ →ₗ[K] V₁)
    (B : V₂ →ₗ[K] V₂) (C : V₃ →ₗ[K] V₃) (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    ev3 f₁ f₂ f₃ (TensorProduct.map A (TensorProduct.map B C) u) =
      ev3 (f₁ ∘ₗ A) (f₂ ∘ₗ B) (f₃ ∘ₗ C) u := by
  induction u using TensorProduct.inductionOn with
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | tmul y z => simp [ev3_tmul]
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem ev3_add_left (f f' : V₁ →ₗ[K] K) (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K)
    (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) : ev3 (f + f') f₂ f₃ u = ev3 f f₂ f₃ u + ev3 f' f₂ f₃ u := by
  simp [ev3, TensorProduct.map_add_left]

theorem ev3_add_mid (f₁ : V₁ →ₗ[K] K) (f f' : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K)
    (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) : ev3 f₁ (f + f') f₃ u = ev3 f₁ f f₃ u + ev3 f₁ f' f₃ u := by
  simp [ev3, TensorProduct.map_add_left, TensorProduct.map_add_right, LinearMap.comp_add]

theorem ev3_add_right (f₁ : V₁ →ₗ[K] K) (f₂ : V₂ →ₗ[K] K) (f f' : V₃ →ₗ[K] K)
    (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) : ev3 f₁ f₂ (f + f') u = ev3 f₁ f₂ f u + ev3 f₁ f₂ f' u := by
  simp [ev3, TensorProduct.map_add_right, LinearMap.comp_add]

theorem ev3_smul_left (a : K) (f₁ : V₁ →ₗ[K] K) (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K)
    (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) : ev3 (a • f₁) f₂ f₃ u = a * ev3 f₁ f₂ f₃ u := by
  simp [ev3, TensorProduct.map_smul_left]

theorem ev3_smul_mid (a : K) (f₁ : V₁ →ₗ[K] K) (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K)
    (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) : ev3 f₁ (a • f₂) f₃ u = a * ev3 f₁ f₂ f₃ u := by
  simp [ev3, TensorProduct.map_smul_left, TensorProduct.map_smul_right, LinearMap.comp_smul]

theorem ev3_smul_right (a : K) (f₁ : V₁ →ₗ[K] K) (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K)
    (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) : ev3 f₁ f₂ (a • f₃) u = a * ev3 f₁ f₂ f₃ u := by
  simp [ev3, TensorProduct.map_smul_right, LinearMap.comp_smul]

end Ev3

/-! ## Vanishing on mutually orthogonal hyperbolic planes -/

section Planes

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- `x, y, z` lie in three mutually orthogonal hyperbolic planes, spanned by `x, w₁`, `y, w₂`
and `z, w₃` with `B(x, w₁) = B(y, w₂) = B(z, w₃) = 1`. -/
def PlaneTriple (B : V →ₗ[K] V →ₗ[K] K) (x y z w₁ w₂ w₃ : V) : Prop :=
  B x w₁ = 1 ∧ B y w₂ = 1 ∧ B z w₃ = 1 ∧
    (∀ a ∈ ({x, w₁} : Set V), ∀ b ∈ ({y, w₂} : Set V), B a b = 0 ∧ B b a = 0) ∧
    (∀ a ∈ ({x, w₁} : Set V), ∀ b ∈ ({z, w₃} : Set V), B a b = 0 ∧ B b a = 0) ∧
    (∀ a ∈ ({y, w₂} : Set V), ∀ b ∈ ({z, w₃} : Set V), B a b = 0 ∧ B b a = 0)

end Planes

section SpPlanes

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- The bilinear form `B(x, y) = x ⬝ J y`. -/
noncomputable def bJ {n : ℕ} (J : Matrix (Fin n) (Fin n) K) :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K :=
  Matrix.toLinearMap₂' K J

omit [Fintype K] [CharP K 2] in
theorem bJ_apply {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    bJ J x y = x ⬝ᵥ J *ᵥ y :=
  Matrix.toLinearMap₂'_apply' _ _ _

/-- The form of a cubic tensor on the three positions of one symplectic factor. -/
noncomputable def triF {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (x y z : Fin n → K) : K :=
  ev3 (slotL J r₁ d₁ x) (slotL J r₂ d₂ y) (slotL J r₃ d₃ z) u

/-- The functional of a vector of a transvection-pair plane absorbs `E(g)`. -/
theorem slotL_comp_eP {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool)
    {v w : Fin n → K} (hTQ : TQ v w (J *ᵥ v) (J *ᵥ w)) (hmem : tpairGL hTQ ∈ spG J) :
    slotL J r d v ∘ₗ eP (Matrix.toLinAlgEquiv'
      (twistDualHom 2 n r d (tpairGL hTQ) : Matrix (Fin n) (Fin n) K)) = slotL J r d v := by
  set M := Matrix.toLinAlgEquiv' (twistDualHom 2 n r d (tpairGL hTQ) : Matrix (Fin n) (Fin n) K)
  have hc := slotL_comp J r d hmem
  have hinv : (((tpairGL hTQ)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      tpair v w (J *ᵥ v) (J *ᵥ w) * tpair v w (J *ᵥ v) (J *ᵥ w) := by
    have h3 := tpairGL_pow_three hTQ
    have : (tpairGL hTQ)⁻¹ = tpairGL hTQ * tpairGL hTQ := by
      rw [inv_eq_iff_mul_eq_one, ← pow_two, ← pow_succ', h3]
    rw [this, Units.val_mul, tpairGL_coe]
  have e1 : slotL J r d v ∘ₗ M = slotL J r d (tpair v w (J *ᵥ v) (J *ᵥ w) *ᵥ
      (tpair v w (J *ᵥ v) (J *ᵥ w) *ᵥ v)) := by
    rw [hc, hinv, Matrix.mulVec_mulVec]
  have e2 : slotL J r d v ∘ₗ (M * M) = slotL J r d (tpair v w (J *ᵥ v) (J *ᵥ w) *ᵥ v) := by
    rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, e1, hc, hinv]
    congr 1
    set T := tpair v w (J *ᵥ v) (J *ᵥ w)
    have h3 : T ^ 3 = 1 := tpair_pow_three hTQ
    have hT4 : T * T * (T * T) = T := by
      calc T * T * (T * T) = T ^ 3 * T := by
              simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
        _ = T := by rw [h3, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show T * T * T * T = T * T * (T * T) by rw [Matrix.mul_assoc (T * T)], hT4]
  rw [eP, LinearMap.comp_add, e1, e2, ← slotL_add, add_comm, tpair_add_sq hTQ]

omit [Fintype K] [CharP K 2] in
theorem planeTriple_orth {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {x y z w₁ w₂ w₃ : Fin n → K}
    (hPT : PlaneTriple (bJ J) x y z w₁ w₂ w₃) (j l : Fin 3) (hjl : j ≠ l) :
    bJ J (![x, y, z] j) (![x, y, z] l) = 0 ∧ bJ J (![x, y, z] j) (![w₁, w₂, w₃] l) = 0 ∧
      bJ J (![w₁, w₂, w₃] j) (![x, y, z] l) = 0 ∧
      bJ J (![w₁, w₂, w₃] j) (![w₁, w₂, w₃] l) = 0 := by
  obtain ⟨-, -, -, h12, h13, h23⟩ := hPT
  have m1 : x ∈ ({x, w₁} : Set (Fin n → K)) := by simp
  have m1' : w₁ ∈ ({x, w₁} : Set (Fin n → K)) := by simp
  have m2 : y ∈ ({y, w₂} : Set (Fin n → K)) := by simp
  have m2' : w₂ ∈ ({y, w₂} : Set (Fin n → K)) := by simp
  have m3 : z ∈ ({z, w₃} : Set (Fin n → K)) := by simp
  have m3' : w₃ ∈ ({z, w₃} : Set (Fin n → K)) := by simp
  fin_cases j <;> fin_cases l
  all_goals first
    | exact absurd rfl hjl
    | simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      first
        | exact ⟨(h12 _ m1 _ m2).1, (h12 _ m1 _ m2').1, (h12 _ m1' _ m2).1, (h12 _ m1' _ m2').1⟩
        | exact ⟨(h13 _ m1 _ m3).1, (h13 _ m1 _ m3').1, (h13 _ m1' _ m3).1, (h13 _ m1' _ m3').1⟩
        | exact ⟨(h12 _ m1 _ m2).2, (h12 _ m1' _ m2).2, (h12 _ m1 _ m2').2, (h12 _ m1' _ m2').2⟩
        | exact ⟨(h23 _ m2 _ m3).1, (h23 _ m2 _ m3').1, (h23 _ m2' _ m3).1, (h23 _ m2' _ m3').1⟩
        | exact ⟨(h13 _ m1 _ m3).2, (h13 _ m1' _ m3).2, (h13 _ m1 _ m3').2, (h13 _ m1' _ m3').2⟩
        | exact ⟨(h23 _ m2 _ m3).2, (h23 _ m2' _ m3).2, (h23 _ m2 _ m3').2, (h23 _ m2' _ m3').2⟩

/-- **Vanishing on mutually orthogonal hyperbolic planes** (`tensor:binary-insertion-support`): if every
admissible triple kills `P`, the form of `u ∈ P` vanishes on `x, y, z` in three mutually
orthogonal hyperbolic planes of the symplectic factor: the symplectic transvection pairs on the
three planes form an admissible triple. -/
theorem sp_planes_vanish (i : Fin t) (J : Matrix (Fin (ns i)) (Fin (ns i)) K)
    (hJF : Fm i = .symplectic J) (hV : (ClForm.symplectic J : ClForm K (ns i)).Valid)
    (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P)
    {x y z w₁ w₂ w₃ : Fin (ns i) → K} (hPT : PlaneTriple (bJ J) x y z w₁ w₂ w₃) {u}
    (hu : u ∈ P) : triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y z = 0 := by
  obtain ⟨hJ, hJd, -⟩ := hV
  set vs : Fin 3 → Fin (ns i) → K := ![x, y, z]
  set ws : Fin 3 → Fin (ns i) → K := ![w₁, w₂, w₃]
  have hvw : ∀ j, vs j ⬝ᵥ J *ᵥ ws j = 1 := by
    obtain ⟨h1, h2, h3, -⟩ := hPT
    intro j; fin_cases j
    · simpa [vs, ws, bJ_apply] using h1
    · simpa [vs, ws, bJ_apply] using h2
    · simpa [vs, ws, bJ_apply] using h3
  have hTQ : ∀ j, TQ (vs j) (ws j) (J *ᵥ vs j) (J *ᵥ ws j) := fun j => tq_sympl J hJ hJd (hvw j)
  have hmem : ∀ j, tpairGL (hTQ j) ∈ (Fm i).derived := fun j => by
    rw [hJF]; exact tpairGL_mem_spG J hJ hJd (hTQ j)
  have hmemS : ∀ j, tpairGL (hTQ j) ∈ spG J := fun j => tpairGL_mem_spG J hJ hJd (hTQ j)
  set gs : Fin 3 → (Fm i).derived := fun j => ⟨tpairGL (hTQ j), hmem j⟩
  have hA : Adm3 (fun j => (Pi.mulSingle i (gs j) : KProd K ns Fm)) := by
    refine adm3_single i gs (fun j => Subtype.ext ?_) (fun j l hjl => ?_)
    · show tpairGL (hTQ j) ^ 3 = 1
      exact tpairGL_pow_three (hTQ j)
    · show ((tpairGL (hTQ j) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
        ((tpairGL (hTQ l) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0
      obtain ⟨o1, o2, o3, o4⟩ := planeTriple_orth hPT l j (Ne.symm hjl)
      rw [tpairGL_coe, tpairGL_coe]
      apply tpair_sub_mul
      · rw [dotProduct_comm, ← bJ_apply]; exact o1
      · rw [dotProduct_comm, ← bJ_apply]; exact o3
      · rw [dotProduct_comm, ← bJ_apply]; exact o2
      · rw [dotProduct_comm, ← bJ_apply]; exact o4
  have hk := hW _ hA u hu
  have hrep : ∀ (r : ℕ) (d : Bool) (j : Fin 3),
      sRep (Fm := Fm) 2 (i, r, d) (Pi.mulSingle i (gs j)) =
        Matrix.toLinAlgEquiv' (twistDualHom 2 (ns i) r d (tpairGL (hTQ j)) :
          Matrix (Fin (ns i)) (Fin (ns i)) K) := fun r d j =>
    basicRep_mulSingle_eq i r d (gs j)
  simp only [hrep] at hk
  have e1 := slotL_comp_eP J r₁ d₁ (hTQ 0) (hmemS 0)
  have e2 := slotL_comp_eP J r₂ d₂ (hTQ 1) (hmemS 1)
  have e3 := slotL_comp_eP J r₃ d₃ (hTQ 2) (hmemS 2)
  unfold triF
  change ev3 (slotL J r₁ d₁ (vs 0)) (slotL J r₂ d₂ (vs 1)) (slotL J r₃ d₃ (vs 2)) u = 0
  rw [← e1, ← e2, ← e3, ← ev3_map, hk, map_zero]

end SpPlanes

end GroupIso.Classical.P6bPrCubA
