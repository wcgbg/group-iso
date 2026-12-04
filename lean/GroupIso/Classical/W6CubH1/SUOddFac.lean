import GroupIso.Classical.W6CubH1.SUOddGrp

/-!
# The odd unitary parabolic on the blocks of one factor (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`: "For twist
exponent `r_i` their Levi constituents are `A^{[r_i]}`, `K_{χ^{2^{r_i}}}`, `(A^{[r_i+f]})^*`"),
namespace `GroupIso.W6CubH1`. For `V^{[r]}` the action of `h` is `h^{[r]}` in the blocks
`(E, t, E^{\bar *})`; for `V^{[r]*}` it is `((h^{-1})^{[r]})ᵀ` in the blocks `(E^{\bar *}, t, E)`.
The Levi, central and quotient elements act as required by `odd_core`:

* `levN_act`, `levD_act`: `diag(A, A^{-†}, χ(A))` acts by `A^{[r]} ⊕ χ(A)^{2^r} ⊕ (A^{[r+f]})^{-T}`
  (natural) and `A^{[r+f]} ⊕ χ(A)^{-2^r} ⊕ (A^{[r]})^{-T}` (dual);
* `cN_act`, `cD_act`: `u(0, Z)` adds a function of the lower block to the upper block;
* `uN_act`, `uD_act`: `u(X, Z)` maps `t` to `t + X^{[r]}` (natural) or `t + X^{[r+f]}` (dual).

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical GroupIso.W4AdjR GroupIso.Classical.P6bC2BA Matrix
open GroupIso.Classical.P6Unit (cT cT_apply cT_mul cT_add cT_neg cT_smul cT_cT cT_one cT_zero suI
  mem_suI detK0)

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

local notation "Fr" r => iterateFrobenius K 2 r

omit [CharP K 2] in
@[simp] theorem colv_zero : colv (0 : Matrix (Fin m) (Fin 1) K) = 0 := rfl
omit [CharP K 2] in
@[simp] theorem rowv_zero : rowv (0 : Matrix (Fin 1) (Fin m) K) = 0 := rfl

omit [CharP K 2] in
theorem sc_map (φ : K →+* K) (c : K) : (sc c).map φ = sc (φ c) := by
  ext i j
  rfl

section Blocks

variable (σ : K ≃+* K) {f : ℕ} (hσf : ∀ x, σ x = iterateFrobenius K 2 f x) (r : ℕ)
include hσf

theorem cT_map_frob {α β : Type*} (M : Matrix α β K) :
    (cT σ M).map (Fr r) = (M.map (Fr (r + f)))ᵀ := by
  ext i j
  rw [Matrix.map_apply, cT_apply, frob_sigma σ hσf]
  rfl

omit hσf in
theorem twist_inv_T (A : GL (Fin m) K) (s : ℕ) :
    (((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).map (Fr s))ᵀ =
      ((((twistHom 2 m s A)⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K)ᵀ := by
  rw [← map_inv]
  rfl

/-- The Levi on a natural factor. -/
theorem levN_act (χ : GL (Fin m) K →* Kˣ) (A : GL (Fin m) K)
    (x : (Fin m → K) × (K × (Fin m → K))) :
    ioE ((levFMat σ χ A).map (Fr r) *ᵥ ioE.symm x) =
      (tw r A *ᵥ x.1, ((Fr r) (χ A : K) * x.2.1,
        ((((twistHom 2 m (r + f) A)⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ x.2.2)) := by
  rw [levFMat, B3_map, ioE_B3, cT_map_frob σ hσf, twist_inv_T, sc_map]
  simp [Matrix.map_zero _ (map_zero _), tw, twistHom]

/-- The Levi on a dual factor. -/
theorem levD_act (χ : GL (Fin m) K →* Kˣ) (A : GL (Fin m) K)
    (x : (Fin m → K) × (K × (Fin m → K))) :
    ioD (((levFMat σ χ A⁻¹).map (Fr r))ᵀ *ᵥ ioD.symm x) =
      (tw (r + f) A *ᵥ x.1, ((Fr r) (χ A⁻¹ : K) * x.2.1,
        ((((twistHom 2 m r A)⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ x.2.2)) := by
  rw [levFMat, B3_map, B3_transpose, ioD_B3, inv_inv, cT_map_frob σ hσf, sc_map]
  simp only [Matrix.map_zero _ (map_zero _), Matrix.transpose_zero, Matrix.transpose_transpose,
    Matrix.zero_mulVec, add_zero, zero_add, colv_zero, rowv_zero, zero_dotProduct, smul_zero]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [sc]
  · rw [twist_inv_T]

omit hσf in
/-- A central element on a natural factor. -/
theorem cN_act (Z : Matrix (Fin m) (Fin m) K) (x : (Fin m → K) × (K × (Fin m → K))) :
    ioE ((B3 1 Z 0 1 0 0 0 0 1 : Matrix (Io m) (Io m) K).map (Fr r) *ᵥ ioE.symm x) =
      (x.1 + Z.map (Fr r) *ᵥ x.2.2, x.2) := by
  rw [B3_map, ioE_B3]
  simp [Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]

omit hσf in
/-- A central element on a dual factor. -/
theorem cD_act (Z : Matrix (Fin m) (Fin m) K) (x : (Fin m → K) × (K × (Fin m → K))) :
    ioD (((B3 1 Z 0 1 0 0 0 0 1 : Matrix (Io m) (Io m) K).map (Fr r))ᵀ *ᵥ ioD.symm x) =
      (x.1 + (Z.map (Fr r))ᵀ *ᵥ x.2.2, x.2) := by
  rw [B3_map, B3_transpose, ioD_B3]
  simp [Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]

omit hσf in
/-- A quotient element on a natural factor. -/
theorem uN_act (X : Matrix (Fin m) (Fin 1) K) (Z : Matrix (Fin m) (Fin m) K)
    (x : (Fin m → K) × (K × (Fin m → K))) :
    ioE ((uOMat σ X Z).map (Fr r) *ᵥ ioE.symm x) =
      (x.1 + x.2.1 • vtw r (colv X) + Z.map (Fr r) *ᵥ x.2.2,
        (x.2.1 + rowv ((cT σ X).map (Fr r)) ⬝ᵥ x.2.2, x.2.2)) := by
  rw [uOMat, B3_map, ioE_B3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Matrix.map_one _ (map_zero _) (map_one _)]
    rw [add_right_comm]
    rfl
  · simp [Matrix.map_zero _ (map_zero _), add_comm]
  · simp [Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]

/-- A quotient element on a dual factor (through `u(X, Z)^{-1} = u(X, Z^†)`). -/
theorem uD_act (X : Matrix (Fin m) (Fin 1) K) (Z : Matrix (Fin m) (Fin m) K)
    (x : (Fin m → K) × (K × (Fin m → K))) :
    ioD (((uOMat σ X (cT σ Z)).map (Fr r))ᵀ *ᵥ ioD.symm x) =
      (x.1 + x.2.1 • vtw (r + f) (colv X) + ((cT σ Z).map (Fr r))ᵀ *ᵥ x.2.2,
        (x.2.1 + rowv ((X.map (Fr r))ᵀ) ⬝ᵥ x.2.2, x.2.2)) := by
  rw [uOMat, B3_map, B3_transpose, ioD_B3, cT_map_frob σ hσf r X]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Matrix.map_one _ (map_zero _) (map_one _)]
    rw [add_right_comm]
    rfl
  · simp [Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _), add_comm]
  · simp [Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]

end Blocks

end GroupIso.W6CubH1
