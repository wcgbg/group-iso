import GroupIso.Classical.W4AdjR.SUOddLevi
import GroupIso.Classical.W4AdjR.SUOddHom

/-!
# The odd-dimensional special unitary group in characteristic two: the radical

Helpers for `GroupIso.Classical.P6bC2BA.su_adjoint_h1_odd` (`family:binary-acyclic`), namespace
`GroupIso.W4AdjR`, for a cocycle of `End_K(V)` on `suO` normalized to vanish on the Levi
`levO(detK0)`:

* `center_suO` ("Kill the center value `a Z` by the first-half projector, as above"): on the
  center `u(0, Z)` the cocycle is the coboundary of a Levi-fixed element; the block
  `End_K(E ⊕ E^{\bar *})` is the even-dimensional `radical_su`, the vector blocks and the block
  `End_K(K t)` vanish by `herm_vec_zero₂` and `herm_triv_zero₂`;
* `noncentral_suO` ("A first remaining grade then factors through the radical quotient and has
  exactly the two possibilities `a X`, `b X^†` ... `(a + b)(X Y^† + Y X^†) = 0` ... forces
  `a = b`. The projector onto `K t` removes these values. No later first grade is allowed by the
  same Hom matching"): once the cocycle also vanishes on the center, its value at `u(X, Z)`
  depends only on `X`, is fixed by the center, and is the coboundary of `a E_{tt}`.

All proved.
-/

namespace GroupIso.W4AdjR

open Matrix GroupIso.Classical GroupIso.Classical.P6Sym GroupIso.Classical.P6bC2BA
open GroupIso.Classical.P6Unit (cT cT_apply cT_mul cT_add cT_neg cT_smul cT_cT cT_one cT_zero suI
  mem_suI detK0)

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

/-! ## Additive maps on `hermS` -/

section HermS

variable [Fintype K]

/-- `herm_vec_zero₂` for functions on `hermS`. -/
theorem hermS_vec_zero (hm : 5 ≤ m) {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K 2 f x) (a : ℕ)
    (L : GL (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hL : L = (fun g => glTwistF (K := K) (F := K) 2 m a g) ∨
      L = fun g => ((glTwistF (K := K) (F := K) 2 m a g)⁻¹)ᵀ)
    (Φ : hermS m σ → (Fin m → K)) (hadd : ∀ Z W, Φ (Z + W) = Φ Z + Φ W)
    (heq : ∀ A ∈ slG K m, ∀ Z, Φ (hermConj hσ (A : Matrix (Fin m) (Fin m) K) Z) = L A *ᵥ Φ Z) :
    ∀ Z, Φ Z = 0 := by
  classical
  let φ : Matrix (Fin m) (Fin m) K → (Fin m → K) := fun B =>
    if h : cT σ B = B then Φ ⟨B, h⟩ else 0
  have hφ : ∀ B (h : cT σ B = B), φ B = Φ ⟨B, h⟩ := fun B h => by simp only [φ, h, ↓reduceDIte]
  have := herm_vec_zero₂ hm σ hσ hσ1 hf a L hL φ
    (fun B B' hB hB' => by
      rw [hφ B hB, hφ B' hB', ← hadd]
      exact hφ _ (by rw [cT_add, hB, hB']))
    (fun A hA B hB => by
      rw [hφ B hB, ← heq A hA]
      exact hφ _ (sandwich_mem_hermS hσ _ ⟨B, hB⟩))
  intro Z
  rw [← hφ Z Z.2]
  exact this Z Z.2

/-- `herm_triv_zero₂` for functions on `hermS`. -/
theorem hermS_triv_zero (hm : 4 ≤ m) {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K 2 f x)
    (Φ : hermS m σ → K) (hadd : ∀ Z W, Φ (Z + W) = Φ Z + Φ W)
    (heq : ∀ A ∈ slG K m, ∀ Z, Φ (hermConj hσ (A : Matrix (Fin m) (Fin m) K) Z) = Φ Z) :
    ∀ Z, Φ Z = 0 := by
  classical
  let φ : Matrix (Fin m) (Fin m) K → K := fun B => if h : cT σ B = B then Φ ⟨B, h⟩ else 0
  have hφ : ∀ B (h : cT σ B = B), φ B = Φ ⟨B, h⟩ := fun B h => by simp only [φ, h, ↓reduceDIte]
  have := herm_triv_zero₂ hm σ hσ hσ1 hf φ
    (fun B B' hB hB' => by
      rw [hφ B hB, hφ B' hB', ← hadd]
      exact hφ _ (by rw [cT_add, hB, hB']))
    (fun A hA B hB => by
      rw [hφ B hB, ← heq A hA]
      exact hφ _ (sandwich_mem_hermS hσ _ ⟨B, hB⟩))
  intro Z
  rw [← hφ Z Z.2]
  exact this Z Z.2

end HermS

/-! ## Columns -/

/-- The column matrix of a vector. -/
def col (x : Fin m → K) : Matrix (Fin m) (Fin 1) K := Matrix.of fun i _ => x i

omit [Field K] [CharP K 2] in
theorem col_vec (X : Matrix (Fin m) (Fin 1) K) : col (fun i => X i 0) = X := by
  ext i j
  fin_cases j
  rfl

omit [CharP K 2] in
theorem mul_col (A : Matrix (Fin m) (Fin m) K) (x : Fin m → K) : A * col x = col (A *ᵥ x) := by
  ext i j
  simp [col, Matrix.mul_apply, Matrix.mulVec, dotProduct]

omit [CharP K 2] in
theorem mul_vec_apply (A : Matrix (Fin m) (Fin m) K) (X : Matrix (Fin m) (Fin 1) K) :
    (fun i => (A * X) i 0) = A *ᵥ fun i => X i 0 := by
  funext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- The twisted dual factor `((A^{[f]})⁻¹)ᵀ` is `A^{-†}`. -/
theorem glTwistF_dual_eq {σ : K ≃+* K} {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K 2 f x)
    (A : GL (Fin m) K) :
    ((glTwistF (K := K) (F := K) 2 m f A)⁻¹)ᵀ =
      cT σ (((A⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K) := by
  rw [← (twistDualHom_eq_glTwistF 2 m f A).2, twistDualHom_true_coe]
  ext i j
  simp [cT, hf]

theorem glTwistF_eq_map {σ : K ≃+* K} {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K 2 f x)
    (A : GL (Fin m) K) :
    glTwistF (K := K) (F := K) 2 m f A = (A : Matrix (Fin m) (Fin m) K).map σ := by
  rw [P6Unit.glTwistF_self]
  ext i j
  simp [hf]

/-! ## The center -/

theorem uU_inv_coe (σ : K ≃+* K) (Z : hermS m σ) :
    ((((uU σ (Multiplicative.ofAdd Z) : su0 m σ) : GL (Ix m) K))⁻¹ : GL (Ix m) K) =
      ((uU σ (Multiplicative.ofAdd (-Z)) : su0 m σ) : GL (Ix m) K) := by
  rw [← Subgroup.coe_inv, ← map_inv]
  rfl

/-- `adS` of the center in blocks. -/
theorem adS_cO (σ : K ≃+* K) (Z : hermS m σ) (M : Matrix (Io m) (Io m) K) :
    adS (suO m σ) (cO σ (Multiplicative.ofAdd Z)) M =
      fromBlocks (adS (su0 m σ) (uU σ (Multiplicative.ofAdd Z)) M.toBlocks₁₁)
        (uMat m (Z : Matrix (Fin m) (Fin m) K) * M.toBlocks₁₂)
        (M.toBlocks₂₁ * uMat m (-(Z : Matrix (Fin m) (Fin m) K))) M.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  change adS (suO m σ) (dHom σ (uU σ (Multiplicative.ofAdd Z))) _ = _
  rw [adS_dHom, uU_inv_coe]
  rfl

omit [CharP K 2] in
theorem uMat_mul_fromRows (Z : Matrix (Fin m) (Fin m) K) (v₁ v₂ : Matrix (Fin m) (Fin 1) K) :
    uMat m Z * fromRows v₁ v₂ = fromRows (v₁ + Z * v₂) v₂ := by
  simp [uMat, fromBlocks_mul_fromRows]

omit [CharP K 2] in
theorem fromCols_mul_uMat (Z : Matrix (Fin m) (Fin m) K) (w₁ w₂ : Matrix (Fin 1) (Fin m) K) :
    fromCols w₁ w₂ * uMat m Z = fromCols w₁ (w₁ * Z + w₂) := by
  simp [uMat, fromCols_mul_fromBlocks]

/-- **The center step** (`family:binary-acyclic`, "Kill the center value `a Z` by the first-half
projector, as above"). Let `C(Z)` be the values on the center `u(0, Z)` of a cocycle that vanishes
on the Levi. The block `End_K(E ⊕ E^{\bar *})` is `radical_su`; the vector blocks
`Hom(E^{\bar *}, K t)`, `Hom(K t, E^{\bar *})` vanish (dual targets), then
`Hom(E, K t)`, `Hom(K t, E)`; the block `End_K(K t)` vanishes (`herm_triv_zero₂`). -/
theorem center_suO {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
    [Fintype K] {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K 2 f x) (hm : 6 ≤ m)
    (C : hermS m σ → Matrix (Io m) (Io m) K)
    (hadd : ∀ Z W, C (Z + W) = C Z + adS (suO m σ) (cO σ (Multiplicative.ofAdd Z)) (C W))
    (hequiv : ∀ (A : detK0 m σ) Z,
      C (hermConj hσσ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) Z) =
        adS (suO m σ) (levO hσσ A) (C Z)) :
    ∃ β₁ : Matrix (Io m) (Io m) K, (∀ A, adS (suO m σ) (levO hσσ A) β₁ = β₁) ∧
      ∀ Z, C Z = adS (suO m σ) (cO σ (Multiplicative.ofAdd Z)) β₁ - β₁ := by
  have hadd' := fun Z W => hadd Z W
  have hequiv' := fun A Z => hequiv A Z
  simp only [adS_cO, adS_levO] at hadd' hequiv'
  have h11 : ∀ Z W, (C (Z + W)).toBlocks₁₁ =
      (C Z).toBlocks₁₁ + adS (su0 m σ) (uU σ (Multiplicative.ofAdd Z)) (C W).toBlocks₁₁ :=
    fun Z W => congrArg toBlocks₁₁ (hadd' Z W)
  have e11 : ∀ (A : detK0 m σ) Z,
      (C (hermConj hσσ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) Z)).toBlocks₁₁ =
      adS (su0 m σ) (levU hσσ A) (C Z).toBlocks₁₁ := fun A Z => congrArg toBlocks₁₁ (hequiv' A Z)
  obtain ⟨β₀, hβ₀lev, hβ₀⟩ := radical_su hσσ hσ1 hf hm (fun Z => (C Z).toBlocks₁₁) h11 e11
  have h12 : ∀ Z W, (C (Z + W)).toBlocks₁₂ =
      (C Z).toBlocks₁₂ + uMat m (Z : Matrix (Fin m) (Fin m) K) * (C W).toBlocks₁₂ :=
    fun Z W => congrArg toBlocks₁₂ (hadd' Z W)
  have e12 : ∀ (A : detK0 m σ) Z,
      (C (hermConj hσσ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) Z)).toBlocks₁₂ =
      levUMat σ (A : GL (Fin m) K) * (C Z).toBlocks₁₂ := fun A Z =>
    congrArg toBlocks₁₂ (hequiv' A Z)
  have h21 : ∀ Z W, (C (Z + W)).toBlocks₂₁ =
      (C Z).toBlocks₂₁ + (C W).toBlocks₂₁ * uMat m (-(Z : Matrix (Fin m) (Fin m) K)) :=
    fun Z W => congrArg toBlocks₂₁ (hadd' Z W)
  have e21 : ∀ (A : detK0 m σ) Z,
      (C (hermConj hσσ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) Z)).toBlocks₂₁ =
      (C Z).toBlocks₂₁ * levUMat σ ((A : GL (Fin m) K)⁻¹) :=
    fun A Z => congrArg toBlocks₂₁ (hequiv' A Z)
  have h22 : ∀ Z W, (C (Z + W)).toBlocks₂₂ = (C Z).toBlocks₂₂ + (C W).toBlocks₂₂ :=
    fun Z W => congrArg toBlocks₂₂ (hadd' Z W)
  have e22 : ∀ (A : detK0 m σ) Z,
      (C (hermConj hσσ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) Z)).toBlocks₂₂ =
      (C Z).toBlocks₂₂ := fun A Z =>
    (congrArg toBlocks₂₂ (hequiv' A Z)).trans (toBlocks_fromBlocks₂₂ _ _ _ _)
  have hm5 : 5 ≤ m := by omega
  -- `Hom(E^{\bar *}, K t)`-part of the column: `v₂`
  have hv2 : ∀ Z, (C Z).toBlocks₁₂.toRows₂ = 0 := by
    have := hermS_vec_zero hm5 hσσ hσ1 hf f _ (Or.inr rfl)
      (fun Z => fun i => (C Z).toBlocks₁₂.toRows₂ i 0)
      (fun Z W => by
        funext i
        have := congrFun (congrFun (congrArg toRows₂ (h12 Z W)) i) 0
        rw [← fromRows_toRows (C W).toBlocks₁₂, uMat_mul_fromRows] at this
        simpa [toRows₂_add'] using this)
      (fun A hA Z => by
        have := congrArg toRows₂ (e12 ⟨A, slG_le_detK0 σ hA⟩ Z)
        rw [← fromRows_toRows (C Z).toBlocks₁₂, levUMat_mul_fromRows, toRows₂_fromRows] at this
        simp only [] at this
        rw [this, mul_vec_apply, glTwistF_dual_eq hf])
    intro Z
    ext i j
    fin_cases j
    exact congrFun (this Z) i
  have hv1 : ∀ Z, (C Z).toBlocks₁₂.toRows₁ = 0 := by
    have := hermS_vec_zero hm5 hσσ hσ1 hf 0 _ (Or.inl rfl)
      (fun Z => fun i => (C Z).toBlocks₁₂.toRows₁ i 0)
      (fun Z W => by
        funext i
        have := congrFun (congrFun (congrArg toRows₁ (h12 Z W)) i) 0
        rw [← fromRows_toRows (C W).toBlocks₁₂, uMat_mul_fromRows, hv2 W] at this
        simpa [toRows₁_add'] using this)
      (fun A hA Z => by
        have := congrArg toRows₁ (e12 ⟨A, slG_le_detK0 σ hA⟩ Z)
        rw [← fromRows_toRows (C Z).toBlocks₁₂, levUMat_mul_fromRows, toRows₁_fromRows] at this
        simp only [] at this
        rw [this, mul_vec_apply, P6Unit.glTwistF_self, map_frob_zero])
    intro Z
    ext i j
    fin_cases j
    exact congrFun (this Z) i
  -- the row: `w₁ ∈ Hom(E, K t)` (dual target), then `w₂`
  have hw1 : ∀ Z, (C Z).toBlocks₂₁.toCols₁ = 0 := by
    have := hermS_vec_zero hm5 hσσ hσ1 hf 0 _ (Or.inr rfl)
      (fun Z => fun i => (C Z).toBlocks₂₁.toCols₁ 0 i)
      (fun Z W => by
        funext i
        have := congrFun (congrFun (congrArg toCols₁ (h21 Z W)) 0) i
        rw [← fromCols_toCols (C W).toBlocks₂₁, fromCols_mul_uMat] at this
        simpa [toCols₁_add'] using this)
      (fun A hA Z => by
        have := congrArg toCols₁ (e21 ⟨A, slG_le_detK0 σ hA⟩ Z)
        rw [← fromCols_toCols (C Z).toBlocks₂₁, fromCols_mul_levUMat, toCols₁_fromCols] at this
        simp only [] at this
        rw [this]
        funext i
        rw [P6Unit.glTwistF_self, map_frob_zero, Matrix.coe_units_inv]
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm])
    intro Z
    ext i j
    fin_cases i
    exact congrFun (this Z) j
  have hw2 : ∀ Z, (C Z).toBlocks₂₁.toCols₂ = 0 := by
    have := hermS_vec_zero hm5 hσσ hσ1 hf f _ (Or.inl rfl)
      (fun Z => fun i => (C Z).toBlocks₂₁.toCols₂ 0 i)
      (fun Z W => by
        funext i
        have := congrFun (congrFun (congrArg toCols₂ (h21 Z W)) 0) i
        rw [← fromCols_toCols (C W).toBlocks₂₁, fromCols_mul_uMat, hw1 W] at this
        simpa [toCols₂_add'] using this)
      (fun A hA Z => by
        have := congrArg toCols₂ (e21 ⟨A, slG_le_detK0 σ hA⟩ Z)
        rw [← fromCols_toCols (C Z).toBlocks₂₁, fromCols_mul_levUMat, toCols₂_fromCols] at this
        simp only [] at this
        rw [this]
        funext i
        rw [glTwistF_eq_map hf]
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, cT, mul_comm])
    intro Z
    ext i j
    fin_cases i
    exact congrFun (this Z) j
  -- `End_K(K t)`
  have hs : ∀ Z, (C Z).toBlocks₂₂ = 0 := by
    have := hermS_triv_zero (by omega) hσσ hσ1 hf (fun Z => (C Z).toBlocks₂₂ 0 0)
      (fun Z W => by simp [h22 Z W])
      (fun A hA Z => by simp [e22 ⟨A, slG_le_detK0 σ hA⟩ Z])
    intro Z
    ext i j
    fin_cases i; fin_cases j
    exact this Z
  refine ⟨fromBlocks β₀ 0 0 0, fun A => ?_, fun Z => ?_⟩
  · rw [adS_levO]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul, hβ₀lev]
  · rw [adS_cO]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul, fromBlocks_sub', sub_zero]
    conv_lhs => rw [← fromBlocks_toBlocks (C Z)]
    rw [← fromRows_toRows (C Z).toBlocks₁₂, ← fromCols_toCols (C Z).toBlocks₂₁, hv1, hv2, hw1,
      hw2, hs, fromRows_zero, fromCols_zero]
    congr 1
    exact hβ₀ Z

/-! ## The non-central part -/

/-- The block of `M` in position `E × E`. -/
def blkA (M : Matrix (Io m) (Io m) K) : Matrix (Fin m) (Fin m) K := M.toBlocks₁₁.toBlocks₁₁
/-- The block of `M` in position `E × E^{\bar *}`. -/
def blkB (M : Matrix (Io m) (Io m) K) : Matrix (Fin m) (Fin m) K := M.toBlocks₁₁.toBlocks₁₂
/-- The block of `M` in position `E^{\bar *} × E^{\bar *}`. -/
def blkD (M : Matrix (Io m) (Io m) K) : Matrix (Fin m) (Fin m) K := M.toBlocks₁₁.toBlocks₂₂
/-- The block of `M` in position `E × K t`. -/
def blkE (M : Matrix (Io m) (Io m) K) : Matrix (Fin m) (Fin 1) K := M.toBlocks₁₂.toRows₁
/-- The block of `M` in position `K t × E^{\bar *}`. -/
def blkH (M : Matrix (Io m) (Io m) K) : Matrix (Fin 1) (Fin m) K := M.toBlocks₂₁.toCols₂

omit [Field K] [CharP K 2] in
theorem B3_blk (M : Matrix (Io m) (Io m) K) :
    M = B3 (blkA M) (blkB M) (blkC M) (blkD M) (blkE M) (blkF M) (blkG M) (blkH M) (blkK M) := by
  rw [B3, blkA, blkB, blkC, blkD, blkE, blkF, blkG, blkH, blkK, fromBlocks_toBlocks,
    fromRows_toRows, fromCols_toCols, fromBlocks_toBlocks]

omit [Field K] [CharP K 2] in
@[simp] theorem blk_B3 (a b c d e f g h k) :
    blkA (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) = a ∧
    blkB (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) = b ∧
    blkD (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) = d ∧
    blkE (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) = e ∧
    blkH (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) = h := by
  simp [blkA, blkB, blkD, blkE, blkH, B3]

theorem uOG_congr {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) {X X' : Matrix (Fin m) (Fin 1) K}
    {Z Z' : Matrix (Fin m) (Fin m) K} (h : RadOK σ X Z) (h' : RadOK σ X' Z') (eX : X = X')
    (eZ : Z = Z') : uOG hσσ X Z h = uOG hσσ X' Z' h' := by
  subst eX eZ
  rfl

omit [CharP K 2] in
theorem radOK_canon {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) {θ : K} (hθ : θ + σ θ = 1)
    (X : Matrix (Fin m) (Fin 1) K) : RadOK σ X (θ • (X * cT σ X)) := by
  unfold RadOK
  rw [cT_smul, cT_mul, cT_cT hσσ, ← add_smul, hθ, one_smul]

theorem herm_of_radOK {σ : K ≃+* K} {X : Matrix (Fin m) (Fin 1) K}
    {Z Z' : Matrix (Fin m) (Fin m) K} (h : RadOK σ X Z) (h' : RadOK σ X Z') :
    cT σ (Z' - Z) = Z' - Z := by
  have e1 : cT σ Z = X * cT σ X - Z := eq_sub_of_add_eq' h
  have e2 : cT σ Z' = X * cT σ X - Z' := eq_sub_of_add_eq' h'
  have e3 : cT σ (Z' - Z) = cT σ Z' - cT σ Z := by
    rw [sub_eq_add_neg, cT_add, cT_neg, ← sub_eq_add_neg]
  rw [e3, e1, e2, sub_sub_sub_cancel_left, sub_eq_add₂ (K := K), sub_eq_add₂ (K := K), add_comm]

theorem uOG_inv_coe {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (X : Matrix (Fin m) (Fin 1) K)
    (Z : Matrix (Fin m) (Fin m) K) (h : RadOK σ X Z) :
    ((((uOG hσσ X Z h : suO m σ) : GL (Io m) K))⁻¹ : GL (Io m) K) = uOMat σ X (cT σ Z) := rfl

/-- `u(X, Z)` acting on a matrix fixed by the center. -/
theorem adS_uOG_B3 {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (X : Matrix (Fin m) (Fin 1) K)
    (Z : Matrix (Fin m) (Fin m) K) (h : RadOK σ X Z) (N Q : Matrix (Fin m) (Fin m) K)
    (P : Matrix (Fin m) (Fin 1) K) (S : Matrix (Fin 1) (Fin m) K) (r : Matrix (Fin 1) (Fin 1) K) :
    adS (suO m σ) (uOG hσσ X Z h) (B3 N Q 0 N P 0 0 S r) =
      B3 N (N * cT σ Z + Q + Z * N + X * S + (P + X * r) * cT σ X) 0 N (N * X + P + X * r) 0 0
        (cT σ X * N + S + r * cT σ X) r := by
  rw [adS_apply, uOG_inv_coe, uOG_coe, uOMat, uOMat, B3_mul, B3_mul]
  congr 1 <;> simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.add_mul] <;> abel

omit [CharP K 2] in
theorem levO_inv_coe {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (A : detK0 m σ) :
    ((((levO hσσ A : suO m σ) : GL (Io m) K))⁻¹ : GL (Io m) K) =
      ((levO hσσ A⁻¹ : suO m σ) : GL (Io m) K) := by
  rw [map_inv]
  rfl

omit [CharP K 2] in
/-- The Levi acting on the nine blocks. -/
theorem adS_levO_B3 {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (A : detK0 m σ) (a b c d e f g h k) :
    adS (suO m σ) (levO hσσ A) (B3 a b c d e f g h k) =
      B3 (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * a *
          (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * b *
          cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (cT σ (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * c *
          (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (cT σ (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * d *
          cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * e)
        (cT σ (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * f)
        (g * (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (h * cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) k := by
  rw [adS_apply, levO_inv_coe, levO_coe, levO_coe, B3_mul, B3_mul]
  have e : (((A⁻¹ : detK0 m σ) : GL (Fin m) K)⁻¹ : GL (Fin m) K) = (A : GL (Fin m) K) := by
    rw [Subgroup.coe_inv, inv_inv]
  rw [e]
  congr 1 <;> simp [Matrix.mul_assoc]

/-- **The non-central step** (`family:binary-acyclic`). Let `c` be a cocycle of `End_K(V)` on `suO`
vanishing on the Levi `levO(detK0)` and on the center `u(0, Z)`. Then `c(u(X, Z)) = D(X)` depends
only on `X`, is fixed by `u(0, 1)`, so `D(X) = B3 N Q 0 N P 0 0 S r`; Hom matching gives
`N = 0`, `r = 0` (`vec_matDual_zero`, `vec_triv_zero`), `P = a X`, `S = b X^†` (`vec_nat`); the
cocycle identity in the top block gives `(a + b)(X Y^† + Y X^†) = 0`, so `a = b`, and then
`Q(X) - a X X^†` is additive and vanishes (`vec_mat_zero`). Hence `c(u(X, Z))` is the
coboundary of `a E_{tt}`, the projector onto `K t`. -/
theorem noncentral_suO {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
    [Fintype K] {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K 2 f x) (hm : 5 ≤ m)
    (c : suO m σ → Matrix (Io m) (Io m) K)
    (hc : ∀ g h, c (g * h) = c g + adS (suO m σ) g (c h))
    (hlev : ∀ A, c (levO hσσ A) = 0) (hcen : ∀ Z, c (cO σ (Multiplicative.ofAdd Z)) = 0) :
    ∃ β₂ : Matrix (Io m) (Io m) K, (∀ A, adS (suO m σ) (levO hσσ A) β₂ = β₂) ∧
      ∀ X Z (h : RadOK σ X Z), c (uOG hσσ X Z h) = adS (suO m σ) (uOG hσσ X Z h) β₂ - β₂ := by
  classical
  obtain ⟨θ, hθ⟩ := exists_add_inv_eq_one₂ σ hσ1 hσσ
  set D : Matrix (Fin m) (Fin 1) K → Matrix (Io m) (Io m) K :=
    fun X => c (uOG hσσ X (θ • (X * cT σ X)) (radOK_canon hσσ hθ X)) with hDdef
  -- independence of `Z`
  have hD : ∀ X Z (h : RadOK σ X Z), c (uOG hσσ X Z h) = D X := by
    intro X Z h
    have h' := radOK_canon hσσ hθ X
    have e : uOG hσσ X Z h = uOG hσσ X (θ • (X * cT σ X)) h' *
        cO σ (Multiplicative.ofAdd ⟨Z - θ • (X * cT σ X), herm_of_radOK h' h⟩) := by
      rw [uOG_mul_cO]
      exact uOG_congr hσσ _ _ rfl (by simp)
    rw [e, hc, hcen, map_zero, add_zero]
  -- `D X` is fixed by `u(0, 1)`
  let one' : hermS m σ := ⟨1, cT_one σ⟩
  have hfix : ∀ X, adS (suO m σ) (cO σ (Multiplicative.ofAdd one')) (D X) = D X := by
    intro X
    have h' := radOK_canon hσσ hθ X
    have hcomm : cO σ (Multiplicative.ofAdd one') * uOG hσσ X (θ • (X * cT σ X)) h' =
        uOG hσσ X (θ • (X * cT σ X)) h' * cO σ (Multiplicative.ofAdd one') := by
      rw [uOG_mul_cO, cO_eq_uOG hσσ, uOG_mul]
      exact uOG_congr hσσ _ _ (zero_add X) (by simp [one', add_comm])
    have := congrArg c hcomm
    rw [hc, hc, hcen, zero_add, map_zero, add_zero] at this
    exact this
  have hcO1 : ∀ M : Matrix (Io m) (Io m) K,
      adS (suO m σ) (cO σ (Multiplicative.ofAdd one')) M =
        B3 (blkA M + blkC M) (-(blkA M + blkC M) + (blkB M + blkD M)) (blkC M)
          (-blkC M + blkD M) (blkE M + blkF M) (blkF M) (blkG M)
          (-blkG M + blkH M) (blkK M) := by
    intro M
    conv_lhs => rw [B3_blk M]
    rw [adS_apply]
    have e1 : ((((cO σ (Multiplicative.ofAdd one') : suO m σ) : GL (Io m) K))⁻¹ : GL (Io m) K) =
        ((cO σ (Multiplicative.ofAdd (-one')) : suO m σ) : GL (Io m) K) := by
      rw [← Subgroup.coe_inv, ← map_inv]
      rfl
    rw [e1, cO_coe, cO_coe, B3_mul, B3_mul]
    congr 1 <;> simp [one']
  have hblk : ∀ X, blkC (D X) = 0 ∧ blkF (D X) = 0 ∧ blkG (D X) = 0 ∧ blkD (D X) = blkA (D X) := by
    intro X
    have := hfix X
    rw [hcO1] at this
    conv_rhs at this => rw [B3_blk (D X)]
    rw [B3_inj] at this
    obtain ⟨h1, h2, -, -, h5, -, -, h8, -⟩ := this
    have hC : blkC (D X) = 0 := by simpa using h1
    have hF : blkF (D X) = 0 := by simpa using h5
    have hG : blkG (D X) = 0 := by
      rw [neg_add_eq_sub, sub_eq_self] at h8
      exact h8
    refine ⟨hC, hF, hG, ?_⟩
    rw [hC, add_zero, ← sub_eq_zero] at h2
    rw [← sub_eq_zero, ← h2]
    abel
  set N := fun X => blkA (D X) with hN
  set Q := fun X => blkB (D X) with hQ
  set P := fun X => blkE (D X) with hP
  set S := fun X => blkH (D X) with hS
  set r := fun X => blkK (D X) with hr
  have hDf : ∀ X, D X = B3 (N X) (Q X) 0 (N X) (P X) 0 0 (S X) (r X) := by
    intro X
    obtain ⟨h1, h2, h3, h4⟩ := hblk X
    conv_lhs => rw [B3_blk (D X)]
    rw [h1, h2, h3, h4]
  -- the cocycle identity on two radical elements
  have hadd : ∀ X Y, D (X + Y) = D X + adS (suO m σ)
      (uOG hσσ X (θ • (X * cT σ X)) (radOK_canon hσσ hθ X)) (D Y) := by
    intro X Y
    rw [← hD _ _ (radOK_add hσσ (radOK_canon hσσ hθ X) (radOK_canon hσσ hθ Y)), ← uOG_mul, hc]
  have hadd' : ∀ X Y, D (X + Y) = B3 (N X) (Q X) 0 (N X) (P X) 0 0 (S X) (r X) + B3 (N Y)
      (N Y * cT σ (θ • (X * cT σ X)) + Q Y + θ • (X * cT σ X) * N Y + X * S Y +
        (P Y + X * r Y) * cT σ X) 0 (N Y) (N Y * X + P Y + X * r Y) 0 0
      (cT σ X * N Y + S Y + r Y * cT σ X) (r Y) := by
    intro X Y
    rw [hadd, hDf X, hDf Y, adS_uOG_B3]
  -- Levi equivariance
  have hlevD : ∀ (A : detK0 m σ) X, D (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * X) =
      adS (suO m σ) (levO hσσ A) (D X) := by
    intro A X
    have := congrArg c (levO_mul_uOG hσσ A (radOK_canon hσσ hθ X))
    rw [hc, hc, hlev, zero_add, map_zero, add_zero, hD, hD] at this
    exact this.symm
  have hlevD' : ∀ (A : detK0 m σ) X, D (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * X) =
      B3 (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * N X *
          (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Q X *
          cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (cT σ (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
          (0 : Matrix (Fin m) (Fin m) K) *
          (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (cT σ (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * N X *
          cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * P X)
        (cT σ (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
          (0 : Matrix (Fin m) (Fin 1) K))
        ((0 : Matrix (Fin 1) (Fin m) K) *
          (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (S X * cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) (r X) := by
    intro A X
    rw [hlevD, hDf X, adS_levO_B3]
  have comp : ∀ {M M' : Matrix (Io m) (Io m) K}, M = M' →
      blkA M = blkA M' ∧ blkB M = blkB M' ∧ blkE M = blkE M' ∧ blkH M = blkH M' ∧
        blkK M = blkK M' := by
    rintro M M' rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hNadd : ∀ X Y, N (X + Y) = N X + N Y := fun X Y => by
    have := (comp (hadd' X Y)).1
    rw [B3_add] at this
    simp only [blk_B3] at this
    exact this
  have hradd : ∀ X Y, r (X + Y) = r X + r Y := fun X Y => by
    have := (comp (hadd' X Y)).2.2.2.2
    rw [B3_add, blkK_B3] at this
    exact this
  have hNeq : ∀ (A : detK0 m σ) X, N (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * X) =
      ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * N X *
        (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := fun A X => by
    have := (comp (hlevD' A X)).1
    simp only [blk_B3] at this
    exact this
  have hreq : ∀ (A : detK0 m σ) X, r (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * X) =
      r X := fun A X => by
    have := (comp (hlevD' A X)).2.2.2.2
    rw [blkK_B3] at this
    exact this
  -- `N = 0`, `r = 0`
  have hN0 : ∀ X, N X = 0 := by
    have := vec_matDual_zero hm (fun x => N (col x)) (fun x y => by
        rw [← hNadd]
        rfl)
      (fun A hA x => by
        rw [← mul_col]
        exact hNeq ⟨A, slG_le_detK0 σ hA⟩ (col x))
    intro X
    rw [← col_vec X]
    exact this _
  have hr0 : ∀ X, r X = 0 := by
    have := vec_triv_zero (by omega) (fun x => r (col x) 0 0) (fun x y => by
        rw [show col (x + y) = col x + col y from rfl, hradd]
        rfl)
      (fun A hA x => by
        rw [← mul_col, hreq ⟨A, slG_le_detK0 σ hA⟩])
    intro X
    ext i j
    fin_cases i; fin_cases j
    rw [← col_vec X]
    exact this _
  -- `P = a X`, `S = b X^†`
  have hPadd : ∀ X Y, P (X + Y) = P X + P Y := fun X Y => by
    have := (comp (hadd' X Y)).2.2.1
    rw [B3_add] at this
    simp only [blk_B3] at this
    refine this.trans ?_
    rw [hN0, hr0]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  have hSadd : ∀ X Y, S (X + Y) = S X + S Y := fun X Y => by
    have := (comp (hadd' X Y)).2.2.2.1
    rw [B3_add] at this
    simp only [blk_B3] at this
    refine this.trans ?_
    rw [hN0, hr0]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  have hPeq : ∀ (A : detK0 m σ) X, P (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * X) =
      ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * P X := fun A X => by
    have := (comp (hlevD' A X)).2.2.1
    simp only [blk_B3] at this
    exact this
  have hSeq : ∀ (A : detK0 m σ) X, S (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * X) =
      S X * cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := fun A X => by
    have := (comp (hlevD' A X)).2.2.2.1
    simp only [blk_B3] at this
    exact this
  have hQeq : ∀ (A : detK0 m σ) X, Q (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * X) =
      ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Q X *
        cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := fun A X => by
    have := (comp (hlevD' A X)).2.1
    simp only [blk_B3] at this
    exact this
  obtain ⟨a, ha⟩ := P6Unit.vec_nat (p := 2) (by omega) 0 (fun x i => P (col x) i 0)
    (fun x y => by
      funext i
      rw [show col (x + y) = col x + col y from rfl, hPadd]
      rfl)
    (fun A hA x => by
      rw [← mul_col, hPeq ⟨A, slG_le_detK0 σ hA⟩, map_frob_zero, mul_vec_apply])
  obtain ⟨b, hb⟩ := P6Unit.vec_nat (p := 2) (by omega) f (fun x i => S (col x) 0 i)
    (fun x y => by
      funext i
      rw [show col (x + y) = col x + col y from rfl, hSadd]
      rfl)
    (fun A hA x => by
      rw [← mul_col, hSeq ⟨A, slG_le_detK0 σ hA⟩]
      funext i
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, cT, hf, mul_comm])
  have hPa : ∀ X, P X = a • X := by
    intro X
    ext i j
    fin_cases j
    have := congrFun (ha (fun i => X i 0)) i
    simp only [col_vec, iterateFrobenius_zero, RingHom.id_apply] at this
    simpa using this
  have hSb : ∀ X, S X = b • cT σ X := by
    intro X
    ext i j
    fin_cases i
    have := congrFun (hb (fun i => X i 0)) j
    simp only [col_vec] at this
    simpa [cT, hf] using this
  -- the top block
  have hQadd : ∀ X Y, Q (X + Y) = Q X + Q Y + b • (X * cT σ Y) + a • (Y * cT σ X) :=
    fun X Y => by
    have := (comp (hadd' X Y)).2.1
    rw [B3_add] at this
    simp only [blk_B3] at this
    refine this.trans ?_
    rw [hN0, hr0, hPa, hSb]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_smul,
      Matrix.smul_mul]
    abel
  have hab : a = b := by
    have hm2 : 2 ≤ m := by omega
    let e₀ : Matrix (Fin m) (Fin 1) K := col (Pi.single ⟨0, by omega⟩ 1)
    let e₁ : Matrix (Fin m) (Fin 1) K := col (Pi.single ⟨1, by omega⟩ 1)
    have h1 := hQadd e₀ e₁
    have h2 := hQadd e₁ e₀
    rw [add_comm e₁ e₀] at h2
    have h3 := congrFun (congrFun (h1.symm.trans h2) ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [e₀, e₁, col, Matrix.mul_apply, cT, Pi.single_apply, Fin.ext_iff] at h3
    rw [← sub_eq_zero, sub_eq_add₂ (K := K)]
    linear_combination h3 + a * (CharTwo.two_eq_zero : (2 : K) = 0)
  subst hab
  have hQ0 : ∀ X, Q X - a • (X * cT σ X) = 0 := by
    have := vec_mat_zero hm 0 f (fun x => Q (col x) - a • (col x * cT σ (col x)))
      (fun x y => by
        rw [show col (x + y) = col x + col y from rfl, hQadd]
        simp only [cT_add, Matrix.mul_add, Matrix.add_mul, smul_add]
        abel)
      (fun A hA x => by
        have hT : ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 f))ᵀ =
            cT σ (A : Matrix (Fin m) (Fin m) K) := by
          ext i j
          simp [cT, hf]
        rw [← mul_col, hQeq ⟨A, slG_le_detK0 σ hA⟩, map_frob_zero, hT, cT_mul]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc])
    intro X
    rw [← col_vec X]
    exact this _
  have hQa : ∀ X, Q X = a • (X * cT σ X) := fun X => sub_eq_zero.1 (hQ0 X)
  refine ⟨B3 0 0 0 0 0 0 0 0 (a • 1), fun A => ?_, fun X Z h => ?_⟩
  · rw [adS_levO_B3]
    simp
  · rw [hD, hDf, adS_uOG_B3, B3_sub, hN0, hr0, hPa, hSb, hQa]
    congr 1 <;> simp

end GroupIso.W4AdjR
