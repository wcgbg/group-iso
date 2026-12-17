import GroupIso.Classical.W4PrA.PairSp

/-!
# Two positions in one special unitary factor: functionals and blocks

Helpers for `GroupIso.Classical.binary_two_factors_unitary_pair` (`tensor:binary-insertion-support`), in the namespace `GroupIso.W4PrA`, characteristic 2. `h(x, y) = σ(x) ⬝ H y` is the
Hermitian form (`P6bPrCubA.hf`).

* `slotU σ H r d y`: the functional `x ↦ x ⬝ φ_r(N y)` with `N y = σ(y) H` at a natural position
  (`x ↦ φ_r`-twist of `h(y, x)`) and `N y = y` at a dual position; for `g ∈ U(σ, H)`,
  `slotU y ∘ ρ(g) = slotU (g⁻¹ y)` (`slotU_comp`). It is `uψ σ r d`-semilinear in `y`.
* `slotU_comp_eP`: the functional of a vector fixed by `E(g) = g + g²` absorbs `E(g)`.
* `unit_tq`, `unit_moved`: the product of the unitary transvections along a hyperbolic pair lies
  in `SU`, has order three (`tpairGL_pow_three`) and moves every vector of the plane of the pair
  (in the span of two orthonormal vectors there is such a pair, see `pair_inv_unit`).
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section SlotU

variable {K : Type} [Field K] [CharP K 2] {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)

/-- Entrywise `σ`. -/
def σv (y : Fin n → K) : Fin n → K := fun i => σ (y i)

/-- The twist of a position: `φ_r` at a dual position, `φ_r ∘ σ` at a natural one. -/
noncomputable def uψ (r : ℕ) (d : Bool) : K →+* K :=
  if d then iterateFrobenius K 2 r else (iterateFrobenius K 2 r).comp (σ : K →+* K)

/-- The slot functional of a unitary factor. -/
def slotU (r : ℕ) (d : Bool) (y : Fin n → K) : (Fin n → K) →ₗ[K] K :=
  dotL (frobV r (if d then y else σv σ y ᵥ* H))

theorem slotU_add (r : ℕ) (d : Bool) (y y' : Fin n → K) :
    slotU σ H r d (y + y') = slotU σ H r d y + slotU σ H r d y' := by
  refine LinearMap.ext fun x => ?_
  have hσ : σv σ (y + y') = σv σ y + σv σ y' := by funext i; simp [σv]
  cases d <;> simp [slotU, dotL, hσ, Matrix.add_vecMul, frobV_add, dotProduct_add]

theorem slotU_smul (r : ℕ) (d : Bool) (a : K) (y : Fin n → K) :
    slotU σ H r d (a • y) = uψ σ r d a • slotU σ H r d y := by
  refine LinearMap.ext fun x => ?_
  have hσ : σv σ (a • y) = σ a • σv σ y := by funext i; simp [σv]
  cases d
  · simp only [slotU, Bool.false_eq_true, ↓reduceIte, hσ, Matrix.smul_vecMul, frobV_smul,
      LinearMap.smul_apply, uψ]
    simp [dotL, dotProduct_smul]
  · simp only [slotU, ↓reduceIte, frobV_smul, LinearMap.smul_apply, uψ]
    simp [dotL, dotProduct_smul]

theorem slotU_zero (r : ℕ) (d : Bool) : slotU σ H r d (0 : Fin n → K) = 0 := by
  have := slotU_smul σ H r d 0 0
  simpa using this

variable [Fintype K]

/-- **Transformation law** of the unitary slot functionals. -/
theorem slotU_comp (r : ℕ) (d : Bool) {g : GL (Fin n) K} (hg : g ∈ uG σ H) (y : Fin n → K) :
    slotU σ H r d y ∘ₗ Matrix.toLinAlgEquiv' (twistDualHom 2 n r d g : Matrix (Fin n) (Fin n) K) =
      slotU σ H r d (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ y) := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, Matrix.toLinAlgEquiv'_apply, slotU, dotL, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [dot_mulVec_eq]
  congr 1
  cases d with
  | false =>
    simp only [twistDualHom, Bool.false_eq_true, ↓reduceIte]
    rw [twistHom_coe, ← Matrix.transpose_map, ← frobV_mulVec]
    congr 1
    -- `gᵀ (σ(y) H) = σ(g⁻¹ y) H`, i.e. `H g = (σ(g⁻¹))ᵀ H`
    have hu : ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * g = H := by
      have := hg
      simpa [uG, formStab] using this
    have hmap : ∀ A B : Matrix (Fin n) (Fin n) K, (A * B).map σ = A.map σ * B.map σ :=
      fun A B => by ext i j; simp [Matrix.mul_apply, map_sum]
    have hgi : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have key : H * g = ((((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).map σ)ᵀ * H := by
      calc H * g = ((((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).map σ)ᵀ *
            (((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * g) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, ← hmap, hgi]
            simp
        _ = _ := by rw [hu]
    have hσv : σv σ (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ y) =
        (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).map σ *ᵥ σv σ y := by
      funext i
      exact RingHom.map_mulVec (σ : K →+* K) _ y i
    rw [hσv, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, ← Matrix.vecMul_transpose,
      Matrix.vecMul_vecMul, key]
  | true =>
    simp only [twistDualHom, ↓reduceIte, MonoidHom.coe_comp, Function.comp_apply]
    show ((((twistHom 2 n r g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀᵀ *ᵥ frobV r y = _
    rw [Matrix.transpose_transpose, ← map_inv, twistHom_coe, ← frobV_mulVec]

/-- The functional of a vector moved by `E(g)` absorbs `E(g)`. -/
theorem slotU_comp_eP (r : ℕ) (d : Bool) {g : GL (Fin n) K} (hmem : g ∈ uG σ H)
    (h3 : g ^ 3 = 1) {y : Fin n → K}
    (hy : (g : Matrix (Fin n) (Fin n) K) *ᵥ y +
      (g : Matrix (Fin n) (Fin n) K) *ᵥ ((g : Matrix (Fin n) (Fin n) K) *ᵥ y) = y) :
    slotU σ H r d y ∘ₗ eP (Matrix.toLinAlgEquiv'
      (twistDualHom 2 n r d g : Matrix (Fin n) (Fin n) K)) = slotU σ H r d y := by
  set M := Matrix.toLinAlgEquiv' (twistDualHom 2 n r d g : Matrix (Fin n) (Fin n) K)
  set T := (g : Matrix (Fin n) (Fin n) K)
  have hc := slotU_comp σ H r d hmem
  have hinv : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = T * T := by
    have : g⁻¹ = g * g := by
      rw [inv_eq_iff_mul_eq_one, ← pow_two, ← pow_succ', h3]
    rw [this, Units.val_mul]
  have hT3 : T * T * T = 1 := by
    have := congrArg (fun x : GL (Fin n) K => (x : Matrix (Fin n) (Fin n) K)) h3
    simpa [pow_succ, T] using this
  have e1 : slotU σ H r d y ∘ₗ M = slotU σ H r d (T *ᵥ (T *ᵥ y)) := by
    rw [hc, hinv, Matrix.mulVec_mulVec]
  have e2 : slotU σ H r d y ∘ₗ (M * M) = slotU σ H r d (T *ᵥ y) := by
    rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, e1, hc, hinv]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT3, Matrix.one_mul]
  rw [eP, LinearMap.comp_add, e1, e2, ← slotU_add, add_comm, hy]

end SlotU

section Blocks

variable {K : Type} [Field K] [CharP K 2] {n : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

/-- The transvection pair along a hyperbolic pair `(e, f)` of the Hermitian form. -/
theorem unit_tq (hV : (ClForm.unitary σ H : ClForm K n).Valid) {e f : Fin n → K}
    (he : hf σ H e e = 0) (hf' : hf σ H f f = 0) (hef : hf σ H e f = 1) :
    ∃ hTQ : TQ e f (σv σ e ᵥ* H) (σv σ f ᵥ* H), tpairGL hTQ ∈ suG σ H := by
  have hσ := hV.2.1
  have hH := hV.2.2.1
  have hTQ : TQ e f (σv σ e ᵥ* H) (σv σ f ᵥ* H) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold σv; rw [hf_dot]; exact he
    · unfold σv; rw [hf_dot]; exact hf'
    · unfold σv; rw [hf_dot]; exact hef
    · unfold σv; rw [hf_dot, hf_swap σ H hσ hH, hef, map_one]
  exact ⟨hTQ, (suG σ H).mul_mem (tvGL_mem_suG hV hTQ.1) (tvGL_mem_suG hV hTQ.2.1)⟩

/-- A transvection pair moves every vector of its plane: `(T + T²)(a e + b f) = a e + b f`. -/
theorem unit_moved {v w p q : Fin n → K} (h : TQ v w p q) (a b : K) :
    tpair v w p q *ᵥ (a • v + b • w) + tpair v w p q *ᵥ (tpair v w p q *ᵥ (a • v + b • w)) =
      a • v + b • w := by
  have hv := tpair_mulVec_v h
  have hw := tpair_mulVec_w h
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hv, hw]
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (a * w i + b * v i + b * w i) * h2

end Blocks

end GroupIso.W4PrA
