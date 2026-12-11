import GroupIso.Classical.C2BA.SUAdjEven

/-!
# The odd-dimensional special unitary group in characteristic two: the parabolic

Helpers for `GroupIso.Classical.P6bC2BA.su_adjoint_h1_odd` (`family:binary-acyclic`: "In odd dimension write `V = E ⊕ K t ⊕ E^{\bar *}` ... The Levi is `GL(m, K)` ...
its radical consists of `u(X, Z)`, `Z + Z^† = X X^†`"), namespace `GroupIso.W4AdjR`. We order the
coordinates as `V = (E ⊕ E^{\bar *}) ⊕ K t` (`Io m = Ix m ⊕ Fin 1`), with the Hermitian Gram matrix
`hypO = diag(hypH, 1)` (`hypH = [[0, 1], [1, 0]]`), so that the even-dimensional Siegel parabolic
of `su0` sits block-diagonally inside `suO = SU(σ, hypO)`:

* `B3`: matrices in the nine blocks of `(E ⊕ E^{\bar *}) ⊕ K t`, with `B3_mul`, `cT_B3`;
* `dHom : su0 → suO`, `g ↦ diag(g, 1)`; the Levi `levO A = diag(A, A^{-†}, 1)` for
  `det A ∈ K₀` (the subgroup of the paper's Levi on which `χ = det^{q₀ - 1}` is trivial; it has
  odd index `q₀ + 1` there) and the center `cO Z = u(0, Z)`, `Z` Hermitian;
* the radical elements `uOG X Z = u(X, Z)`, `Z + Z^† = X X^†` (`RadOK`), with `uOG_mul`,
  `levO_mul_uOG`, `uOG_mul_cO`;
* `parO`: the stabilizer of `E` (lower blocks zero), of odd index (`parO_index_odd`: the center
  is a `2`-group fixing only the trivial coset, `mem_parO_of_conj`); `parO0 ≤ parO`: the
  elements acting trivially on `K t`, of odd index in `parO` (a kernel of a homomorphism to
  `K^×`); `parO0_decomp`: `parO0 = levO(detK0) · u(X, Z)`.

All proved.
-/

namespace GroupIso.W4AdjR

open Matrix GroupIso.Classical GroupIso.Classical.P6Sym GroupIso.Classical.P6bC2BA
open GroupIso.Classical.P6Unit (cT cT_apply cT_mul cT_add cT_neg cT_smul cT_cT cT_one cT_zero suI
  mem_suI detK0)

variable {K : Type} [Field K] {m : ℕ}

/-- The coordinates `(E ⊕ E^{\bar *}) ⊕ K t`. -/
abbrev Io (m : ℕ) := Ix m ⊕ Fin 1

/-! ## Nine blocks -/

theorem fromRows_add' {α β γ : Type*} (a b : Matrix α γ K) (c d : Matrix β γ K) :
    fromRows a c + fromRows b d = fromRows (a + b) (c + d) := by
  ext (i | i) j <;> rfl

theorem fromCols_add' {α β γ : Type*} (a b : Matrix γ α K) (c d : Matrix γ β K) :
    fromCols a c + fromCols b d = fromCols (a + b) (c + d) := by
  ext i (j | j) <;> rfl

theorem cT_fromBlocks' (σ : K ≃+* K) {α β γ δ : Type*} (a : Matrix α γ K) (b : Matrix α δ K)
    (c : Matrix β γ K) (d : Matrix β δ K) :
    cT σ (fromBlocks a b c d) = fromBlocks (cT σ a) (cT σ c) (cT σ b) (cT σ d) := by
  simp only [cT, fromBlocks_map, fromBlocks_transpose]

/-- A matrix on `(E ⊕ E^{\bar *}) ⊕ K t` from its nine blocks. -/
def B3 (a b c d : Matrix (Fin m) (Fin m) K) (e f : Matrix (Fin m) (Fin 1) K)
    (g h : Matrix (Fin 1) (Fin m) K) (k : Matrix (Fin 1) (Fin 1) K) : Matrix (Io m) (Io m) K :=
  fromBlocks (fromBlocks a b c d) (fromRows e f) (fromCols g h) k

theorem B3_mul (a b c d e f g h k a' b' c' d' e' f' g' h' k') :
    (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) * B3 a' b' c' d' e' f' g' h' k' =
      B3 (a * a' + b * c' + e * g') (a * b' + b * d' + e * h') (c * a' + d * c' + f * g')
        (c * b' + d * d' + f * h') (a * e' + b * f' + e * k') (c * e' + d * f' + f * k')
        (g * a' + h * c' + k * g') (g * b' + h * d' + k * h') (g * e' + h * f' + k * k') := by
  simp only [B3, fromBlocks_multiply, fromBlocks_mul_fromRows, fromCols_mul_fromBlocks,
    fromRows_mul_fromCols, fromCols_mul_fromRows]
  simp only [fromBlocks_add, fromRows_add', fromCols_add', fromRows_mul, mul_fromCols]

theorem B3_add (a b c d e f g h k a' b' c' d' e' f' g' h' k') :
    (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) + B3 a' b' c' d' e' f' g' h' k' =
      B3 (a + a') (b + b') (c + c') (d + d') (e + e') (f + f') (g + g') (h + h') (k + k') := by
  simp only [B3, fromBlocks_add, fromRows_add', fromCols_add']

theorem B3_neg (a b c d e f g h k) :
    -(B3 a b c d e f g h k : Matrix (Io m) (Io m) K) = B3 (-a) (-b) (-c) (-d) (-e) (-f) (-g) (-h)
      (-k) := by
  simp only [B3, fromBlocks_neg, fromRows_neg, fromCols_neg]

theorem B3_sub (a b c d e f g h k a' b' c' d' e' f' g' h' k') :
    (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) - B3 a' b' c' d' e' f' g' h' k' =
      B3 (a - a') (b - b') (c - c') (d - d') (e - e') (f - f') (g - g') (h - h') (k - k') := by
  simp only [sub_eq_add_neg, B3_neg, B3_add]

omit [Field K] in
theorem B3_inj {a b c d e f g h k a' b' c' d' e' f' g' h' k'} :
    (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) = B3 a' b' c' d' e' f' g' h' k' ↔
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' ∧ h = h' ∧ k = k' := by
  constructor
  · intro H
    simp only [B3, fromBlocks_inj] at H
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := H
    obtain ⟨h5a, h5b⟩ := fromRows_inj h5
    obtain ⟨h6a, h6b⟩ := fromCols_inj h6
    exact ⟨h1, h2, h3, h4, h5a, h5b, h6a, h6b, h7⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

omit [Field K] in
theorem exists_B3 (M : Matrix (Io m) (Io m) K) :
    ∃ a b c d e f g h k, M = B3 a b c d e f g h k :=
  ⟨_, _, _, _, _, _, _, _, _, by
    rw [B3, fromBlocks_toBlocks, fromRows_toRows, fromCols_toCols, fromBlocks_toBlocks]⟩

theorem B3_one : (1 : Matrix (Io m) (Io m) K) = B3 1 0 0 1 0 0 0 0 1 := by
  simp only [B3, fromRows_zero, fromCols_zero, fromBlocks_one]

theorem B3_zero : (0 : Matrix (Io m) (Io m) K) = B3 0 0 0 0 0 0 0 0 0 := by
  simp only [B3, fromRows_zero, fromCols_zero, fromBlocks_zero]

theorem cT_B3 (σ : K ≃+* K) (a b c d e f g h k) :
    cT σ (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) =
      B3 (cT σ a) (cT σ c) (cT σ b) (cT σ d) (cT σ g) (cT σ h) (cT σ e) (cT σ f) (cT σ k) := by
  simp only [cT, B3, fromBlocks_map, fromBlocks_transpose, fromRows_map, fromCols_map,
    transpose_fromRows, transpose_fromCols]

/-- `x + x = 0` in characteristic `2`. -/
theorem add_self₂ [CharP K 2] {M : Type*} [AddCommGroup M] [Module K M] (x : M) : x + x = 0 := by
  rw [← two_smul K, CharTwo.two_eq_zero, zero_smul]

@[simp] theorem two_nsmul₂ [CharP K 2] {M : Type*} [AddCommGroup M] [Module K M] (x : M) :
    (2 : ℕ) • x = 0 := by
  rw [two_nsmul, add_self₂ (K := K)]

@[simp] theorem two_zsmul₂ [CharP K 2] {M : Type*} [AddCommGroup M] [Module K M] (x : M) :
    (2 : ℤ) • x = 0 := by
  rw [two_zsmul, add_self₂ (K := K)]

theorem fromBlocks_sub' {α β γ δ : Type*} (a a' : Matrix α γ K) (b b' : Matrix α δ K)
    (c c' : Matrix β γ K) (d d' : Matrix β δ K) :
    fromBlocks a b c d - fromBlocks a' b' c' d' =
      fromBlocks (a - a') (b - b') (c - c') (d - d') := by
  ext (i | i) (j | j) <;> rfl

theorem neg_eq₂' [CharP K 2] {M : Type*} [AddCommGroup M] [Module K M] (x : M) : -x = x :=
  (eq_neg_of_add_eq_zero_left (add_self₂ (K := K) x)).symm

theorem sub_eq_add₂ [CharP K 2] {M : Type*} [AddCommGroup M] [Module K M] (x y : M) :
    x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq₂' (K := K)]

/-! ## The group -/

variable (m) in
/-- The Hermitian Gram matrix `diag(hypH, 1)` on `(E ⊕ E^{\bar *}) ⊕ K t`. -/
def hypO : Matrix (Io m) (Io m) K := B3 0 1 1 0 0 0 0 0 1

theorem hypO_eq : hypO (K := K) m = fromBlocks (hypH m) 0 0 1 := by
  rw [hypO, B3, fromRows_zero, fromCols_zero]
  rfl

variable (m) in
/-- `SU(σ, hypO)`. -/
abbrev suO (σ : K ≃+* K) : Subgroup (GL (Io m) K) := suI σ (hypO (K := K) m)

/-- `diag(g, 1)`. -/
def dO (g : Matrix (Ix m) (Ix m) K) : Matrix (Io m) (Io m) K := fromBlocks g 0 0 1

theorem dO_mul (g h : Matrix (Ix m) (Ix m) K) : dO (g * h) = dO g * dO h := by
  simp [dO, fromBlocks_multiply]

theorem dO_one : dO (1 : Matrix (Ix m) (Ix m) K) = 1 := by
  simp [dO, fromBlocks_one]

theorem dO_B3 (a b c d : Matrix (Fin m) (Fin m) K) :
    dO (fromBlocks a b c d) = B3 a b c d 0 0 0 0 1 := by
  rw [dO, B3, fromRows_zero, fromCols_zero]

theorem dO_mem {σ : K ≃+* K} {g : GL (Ix m) K} (hg : g ∈ su0 m σ) :
    cT σ (dO (g : Matrix (Ix m) (Ix m) K)) * hypO m * dO g = hypO m ∧
      (dO (g : Matrix (Ix m) (Ix m) K)).det = 1 := by
  refine ⟨?_, ?_⟩
  · rw [dO, cT_fromBlocks', hypO_eq]
    simp only [cT_zero, cT_one, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, Matrix.mul_one]
    rw [hg.1]
  · rw [dO, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact hg.2

/-- `g ↦ diag(g, 1)`, `su0 → suO`. -/
noncomputable def dHom (σ : K ≃+* K) : su0 m σ →* suO m σ where
  toFun g := ⟨⟨dO ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K),
      dO (((g : GL (Ix m) K)⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K),
      by rw [← dO_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, dO_one],
      by rw [← dO_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, dO_one]⟩, dO_mem g.2⟩
  map_one' := Subtype.ext (Units.ext dO_one)
  map_mul' g h := Subtype.ext (Units.ext (dO_mul _ _))

@[simp] theorem dHom_coe (σ : K ≃+* K) (g : su0 m σ) :
    (((dHom σ g : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) =
      dO ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) := rfl

theorem dHom_inv_coe (σ : K ≃+* K) (g : su0 m σ) :
    ((((dHom σ g : suO m σ) : GL (Io m) K))⁻¹ : GL (Io m) K) =
      ((dHom σ g⁻¹ : suO m σ) : GL (Io m) K) := by
  rw [map_inv]
  rfl

/-- The Levi `A ↦ diag(A, A^{-†}, 1)`, `det A ∈ K₀`. -/
noncomputable def levO {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) : detK0 m σ →* suO m σ :=
  (dHom σ).comp (levU hσσ)

theorem levO_coe {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (A : detK0 m σ) :
    (((levO hσσ A : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) =
      B3 ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) 0 0
        (cT σ (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) 0 0 0 0 1 := by
  change dO (levUMat σ (A : GL (Fin m) K)) = _
  rw [levUMat, dO_B3]

/-- The center `Z ↦ u(0, Z)`, `Z` Hermitian. -/
noncomputable def cO (σ : K ≃+* K) [CharP K 2] : Multiplicative (hermS m σ) →* suO m σ :=
  (dHom σ).comp (uU σ)

theorem cO_coe (σ : K ≃+* K) [CharP K 2] (Z : hermS m σ) :
    (((cO σ (Multiplicative.ofAdd Z) : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) =
      B3 1 (Z : Matrix (Fin m) (Fin m) K) 0 1 0 0 0 0 1 := by
  change dO (uMat m (Z : Matrix (Fin m) (Fin m) K)) = _
  rw [uMat, dO_B3]

/-! ## The radical -/

/-- `u(X, Z)`. -/
def uOMat (σ : K ≃+* K) (X : Matrix (Fin m) (Fin 1) K) (Z : Matrix (Fin m) (Fin m) K) :
    Matrix (Io m) (Io m) K :=
  B3 1 Z 0 1 X 0 0 (cT σ X) 1

/-- The radical condition `Z + Z^† = X X^†`. -/
def RadOK (σ : K ≃+* K) (X : Matrix (Fin m) (Fin 1) K) (Z : Matrix (Fin m) (Fin m) K) : Prop :=
  Z + cT σ Z = X * cT σ X

theorem uOMat_mul (σ : K ≃+* K) (X Y : Matrix (Fin m) (Fin 1) K) (Z W : Matrix (Fin m) (Fin m) K) :
    uOMat σ X Z * uOMat σ Y W = uOMat σ (X + Y) (Z + W + X * cT σ Y) := by
  rw [uOMat, uOMat, uOMat, B3_mul, cT_add]
  congr 1 <;> simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add] <;> abel

theorem uOMat_zero (σ : K ≃+* K) : uOMat σ (0 : Matrix (Fin m) (Fin 1) K) 0 = 1 := by
  rw [uOMat, cT_zero, B3_one]

variable [CharP K 2]

omit [CharP K 2] in
theorem radOK_add {σ : K ≃+* K} {X Y : Matrix (Fin m) (Fin 1) K} {Z W : Matrix (Fin m) (Fin m) K}
    (hσσ : ∀ x, σ (σ x) = x) (h : RadOK σ X Z) (h' : RadOK σ Y W) :
    RadOK σ (X + Y) (Z + W + X * cT σ Y) := by
  unfold RadOK at *
  rw [cT_add, cT_add, cT_mul, cT_cT hσσ, cT_add]
  have e : Z + W + X * cT σ Y + (cT σ Z + cT σ W + Y * cT σ X) =
      (Z + cT σ Z) + (W + cT σ W) + X * cT σ Y + Y * cT σ X := by abel
  rw [e, h, h']
  simp only [Matrix.add_mul, Matrix.mul_add]
  abel

theorem uOMat_mem {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) {X : Matrix (Fin m) (Fin 1) K}
    {Z : Matrix (Fin m) (Fin m) K} (h : RadOK σ X Z) :
    cT σ (uOMat σ X Z) * hypO m * uOMat σ X Z = hypO m ∧ (uOMat σ X Z).det = 1 := by
  refine ⟨?_, ?_⟩
  · rw [uOMat, hypO, cT_B3, B3_mul, B3_mul, cT_cT hσσ]
    simp only [cT_one, cT_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    rw [h]
    simp only [add_self₂ (K := K)]
  · rw [uOMat, B3, det_fromBlocks_one₂₂, fromRows_mul_fromCols, fromBlocks_sub']
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero]
    rw [det_fromBlocks_zero₂₁, det_one, mul_one]

/-- The inverse `u(X, Z)⁻¹ = u(X, Z^†)`. -/
theorem uOMat_inv {σ : K ≃+* K} {X : Matrix (Fin m) (Fin 1) K} {Z : Matrix (Fin m) (Fin m) K}
    (h : RadOK σ X Z) : uOMat σ X Z * uOMat σ X (cT σ Z) = 1 := by
  have e : Z + cT σ Z + X * cT σ X = 0 := by rw [h, add_self₂ (K := K)]
  rw [uOMat_mul, e, add_self₂ (K := K), uOMat_zero]

omit [CharP K 2] in
theorem radOK_cT {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) {X : Matrix (Fin m) (Fin 1) K}
    {Z : Matrix (Fin m) (Fin m) K} (h : RadOK σ X Z) : RadOK σ X (cT σ Z) := by
  unfold RadOK at *
  rw [cT_cT hσσ, add_comm, h]

/-- The radical element `u(X, Z)` of `suO`. -/
noncomputable def uOG {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (X : Matrix (Fin m) (Fin 1) K)
    (Z : Matrix (Fin m) (Fin m) K) (h : RadOK σ X Z) : suO m σ :=
  ⟨⟨uOMat σ X Z, uOMat σ X (cT σ Z), uOMat_inv h, by
      have := uOMat_inv (radOK_cT hσσ h)
      rwa [cT_cT hσσ] at this⟩, uOMat_mem hσσ h⟩

@[simp] theorem uOG_coe {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (X : Matrix (Fin m) (Fin 1) K)
    (Z : Matrix (Fin m) (Fin m) K) (h : RadOK σ X Z) :
    (((uOG hσσ X Z h : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) = uOMat σ X Z := rfl

theorem uOG_mul {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) {X Y : Matrix (Fin m) (Fin 1) K}
    {Z W : Matrix (Fin m) (Fin m) K} (h : RadOK σ X Z) (h' : RadOK σ Y W) :
    uOG hσσ X Z h * uOG hσσ Y W h' = uOG hσσ (X + Y) (Z + W + X * cT σ Y) (radOK_add hσσ h h') :=
  Subtype.ext (Units.ext (uOMat_mul σ X Y Z W))

theorem radOK_herm {σ : K ≃+* K} {X : Matrix (Fin m) (Fin 1) K} {Z W : Matrix (Fin m) (Fin m) K}
    (h : RadOK σ X Z) (hW : cT σ W = W) : RadOK σ X (Z + W) := by
  unfold RadOK at *
  rw [cT_add, hW, show Z + W + (cT σ Z + W) = Z + cT σ Z + (W + W) by abel, add_self₂ (K := K),
    add_zero, h]

theorem uOG_mul_cO {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) {X : Matrix (Fin m) (Fin 1) K}
    {Z : Matrix (Fin m) (Fin m) K} (h : RadOK σ X Z) (W : hermS m σ) :
    uOG hσσ X Z h * cO σ (Multiplicative.ofAdd W) =
      uOG hσσ X (Z + (W : Matrix (Fin m) (Fin m) K)) (radOK_herm h W.2) := by
  apply Subtype.ext
  apply Units.ext
  change uOMat σ X Z * (((cO σ (Multiplicative.ofAdd W) : suO m σ) : GL (Io m) K) :
    Matrix (Io m) (Io m) K) = uOMat σ X (Z + W)
  rw [cO_coe, uOMat, uOMat, B3_mul]
  congr 1 <;> simp [add_comm]

theorem cO_eq_uOG {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (W : hermS m σ) :
    cO σ (Multiplicative.ofAdd W) = uOG hσσ 0 (W : Matrix (Fin m) (Fin m) K) (by
      unfold RadOK
      rw [W.2, add_self₂ (K := K), Matrix.zero_mul]) := by
  apply Subtype.ext
  apply Units.ext
  rw [cO_coe, uOG_coe, uOMat, cT_zero]

omit [CharP K 2] in
theorem radOK_levi {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (A : Matrix (Fin m) (Fin m) K)
    {X : Matrix (Fin m) (Fin 1) K} {Z : Matrix (Fin m) (Fin m) K} (h : RadOK σ X Z) :
    RadOK σ (A * X) (A * Z * cT σ A) := by
  unfold RadOK at *
  have e : A * Z * cT σ A + cT σ (A * Z * cT σ A) = A * (Z + cT σ Z) * cT σ A := by
    rw [cT_mul, cT_mul, cT_cT hσσ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [e, h, cT_mul]
  simp only [Matrix.mul_assoc]

/-- `levO A · u(X, Z) = u(A X, A Z A^†) · levO A`. -/
theorem levO_mul_uOG {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (A : detK0 m σ)
    {X : Matrix (Fin m) (Fin 1) K} {Z : Matrix (Fin m) (Fin m) K} (h : RadOK σ X Z) :
    levO hσσ A * uOG hσσ X Z h =
      uOG hσσ (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * X)
        (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Z *
          cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (radOK_levi hσσ _ h) * levO hσσ A := by
  have e1 : cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      cT σ (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← cT_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, cT_one]
  apply Subtype.ext
  apply Units.ext
  change (((levO hσσ A : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) * uOMat σ X Z =
    uOMat σ _ _ * (((levO hσσ A : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K)
  rw [levO_coe, uOMat, uOMat, B3_mul, B3_mul, cT_mul]
  congr 1 <;> simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  · rw [Matrix.mul_assoc _ (cT σ _), e1, Matrix.mul_one]
  · rw [Matrix.mul_assoc, e1, Matrix.mul_one]

/-! ## The parabolic -/

omit [CharP K 2] in
theorem hypO_mul_self : hypO (K := K) m * hypO m = 1 := by
  rw [hypO, B3_mul, B3_one]
  congr 1 <;> simp

omit [CharP K 2] in
theorem cT_hypO (σ : K ≃+* K) : cT σ (hypO (K := K) m) = hypO m := by
  rw [hypO, cT_B3]
  simp [cT_one, cT_zero]

omit [CharP K 2] in
/-- `g⁻¹ = hypO g^† hypO` on `suO`. -/
theorem suO_inv_coe {σ : K ≃+* K} (g : suO m σ) :
    (((g⁻¹ : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) =
      hypO m * cT σ ((g : GL (Io m) K) : Matrix (Io m) (Io m) K) * hypO m := by
  have hu := (g.2 : (g : GL (Io m) K) ∈ suO m σ).1
  have e : ((g⁻¹ : suO m σ) : GL (Io m) K) = ((g : GL (Io m) K))⁻¹ := rfl
  rw [e, Matrix.coe_units_inv]
  refine Matrix.inv_eq_left_inv ?_
  calc hypO m * cT σ ((g : GL (Io m) K) : Matrix (Io m) (Io m) K) * hypO m *
        ((g : GL (Io m) K) : Matrix (Io m) (Io m) K) =
      hypO m * (cT σ ((g : GL (Io m) K) : Matrix (Io m) (Io m) K) * hypO m *
        ((g : GL (Io m) K) : Matrix (Io m) (Io m) K)) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hu, hypO_mul_self]

omit [CharP K 2] in
theorem hyp_conj_B3 (σ : K ≃+* K) (a b c d e f g h k) :
    hypO m * cT σ (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) * hypO m =
      B3 (cT σ d) (cT σ b) (cT σ c) (cT σ a) (cT σ h) (cT σ g) (cT σ f) (cT σ e) (cT σ k) := by
  rw [cT_B3, hypO, B3_mul, B3_mul]
  congr 1 <;> simp

/-- The block of `M` in position `E^{\bar *} × E`. -/
def blkC (M : Matrix (Io m) (Io m) K) : Matrix (Fin m) (Fin m) K := M.toBlocks₁₁.toBlocks₂₁
/-- The block of `M` in position `E^{\bar *} × K t`. -/
def blkF (M : Matrix (Io m) (Io m) K) : Matrix (Fin m) (Fin 1) K := M.toBlocks₁₂.toRows₂
/-- The block of `M` in position `K t × E`. -/
def blkG (M : Matrix (Io m) (Io m) K) : Matrix (Fin 1) (Fin m) K := M.toBlocks₂₁.toCols₁
/-- The block of `M` in position `K t × K t`. -/
def blkK (M : Matrix (Io m) (Io m) K) : Matrix (Fin 1) (Fin 1) K := M.toBlocks₂₂

omit [Field K] [CharP K 2] in
@[simp] theorem blkC_B3 (a b c d e f g h k) : blkC (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) =
    c := by simp [blkC, B3]
omit [Field K] [CharP K 2] in
@[simp] theorem blkF_B3 (a b c d e f g h k) : blkF (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) =
    f := by simp [blkF, B3]
omit [Field K] [CharP K 2] in
@[simp] theorem blkG_B3 (a b c d e f g h k) : blkG (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) =
    g := by simp [blkG, B3]
omit [Field K] [CharP K 2] in
@[simp] theorem blkK_B3 (a b c d e f g h k) : blkK (B3 a b c d e f g h k : Matrix (Io m) (Io m) K) =
    k := by simp [blkK, B3]

variable (m) in
/-- The stabilizer of `E` in `suO`: the blocks `E^{\bar *} × E`, `E^{\bar *} × K t` and `K t × E`
vanish. -/
noncomputable def parO (σ : K ≃+* K) : Subgroup (suO m σ) where
  carrier := {g | blkC ((g : GL (Io m) K) : Matrix (Io m) (Io m) K) = 0 ∧
    blkF ((g : GL (Io m) K) : Matrix (Io m) (Io m) K) = 0 ∧
    blkG ((g : GL (Io m) K) : Matrix (Io m) (Io m) K) = 0}
  one_mem' := by
    change blkC (1 : Matrix (Io m) (Io m) K) = 0 ∧ blkF (1 : Matrix (Io m) (Io m) K) = 0 ∧
      blkG (1 : Matrix (Io m) (Io m) K) = 0
    simp [B3_one]
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    change blkC (((x : GL (Io m) K) : Matrix (Io m) (Io m) K) * ((y : GL (Io m) K) :
      Matrix (Io m) (Io m) K)) = 0 ∧ blkF (((x : GL (Io m) K) : Matrix (Io m) (Io m) K) *
      ((y : GL (Io m) K) : Matrix (Io m) (Io m) K)) = 0 ∧ blkG (((x : GL (Io m) K) :
      Matrix (Io m) (Io m) K) * ((y : GL (Io m) K) : Matrix (Io m) (Io m) K)) = 0
    obtain ⟨a, b, c, d, e, f, g, h, k, hX⟩ := exists_B3 ((x : GL (Io m) K) : Matrix (Io m) (Io m) K)
    obtain ⟨a', b', c', d', e', f', g', h', k', hY⟩ :=
      exists_B3 ((y : GL (Io m) K) : Matrix (Io m) (Io m) K)
    rw [hX] at hx ⊢
    rw [hY] at hy ⊢
    simp only [blkC_B3, blkF_B3, blkG_B3] at hx hy
    obtain ⟨rfl, rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl, rfl⟩ := hy
    rw [B3_mul]
    simp
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at *
    rw [suO_inv_coe]
    obtain ⟨a, b, c, d, e, f, g, h, k, hX⟩ := exists_B3 ((x : GL (Io m) K) : Matrix (Io m) (Io m) K)
    rw [hX] at hx ⊢
    simp only [blkC_B3, blkF_B3, blkG_B3] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    rw [hyp_conj_B3]
    simp [cT_zero]

omit [CharP K 2] in
theorem mem_parO_iff {σ : K ≃+* K} (g : suO m σ) : g ∈ parO m σ ↔
    blkC ((g : GL (Io m) K) : Matrix (Io m) (Io m) K) = 0 ∧
    blkF ((g : GL (Io m) K) : Matrix (Io m) (Io m) K) = 0 ∧
    blkG ((g : GL (Io m) K) : Matrix (Io m) (Io m) K) = 0 := Iff.rfl

theorem cO_mem_parO (σ : K ≃+* K) (Z : hermS m σ) : cO σ (Multiplicative.ofAdd Z) ∈ parO m σ := by
  rw [mem_parO_iff, cO_coe]
  simp

omit [CharP K 2] in
/-- `c^† Z c = 0` for every Hermitian `Z` forces `c = 0` (`Z = E_kk`). -/
theorem eq_zero_of_herm_sandwich {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) {ι : Type*} [Fintype ι]
    (c : Matrix (Fin m) ι K) (h : ∀ Z : Matrix (Fin m) (Fin m) K, cT σ Z = Z → cT σ c * Z * c = 0) :
    c = 0 := by
  classical
  ext k i
  have hE : cT σ (Matrix.single k k (1 : K)) = Matrix.single k k 1 := by
    ext a b
    rw [cT_apply, Matrix.single_apply, Matrix.single_apply]
    by_cases h1 : k = b ∧ k = a
    · obtain ⟨rfl, rfl⟩ := h1
      simp
    · have h2 : ¬(k = a ∧ k = b) := fun h => h1 ⟨h.2, h.1⟩
      simp only [h1, h2, ↓reduceIte, map_zero]
  have := congrFun (congrFun (h _ hE) i) i
  have hent : (cT σ c * Matrix.single k k (1 : K) * c) i i = σ (c k i) * c k i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [Matrix.mul_apply, Matrix.single_apply]
    · intro b _ hb
      simp [Matrix.mul_apply, Ne.symm hb]
    · simp
  rw [hent, Matrix.zero_apply] at this
  rcases mul_eq_zero.1 this with h0 | h0
  · have := congrArg σ h0
    rwa [hσσ, map_zero] at this
  · exact h0

omit [CharP K 2] in
/-- A row `g` with `g^† g = 0` vanishes. -/
theorem eq_zero_of_cT_mul_self {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (g : Matrix (Fin 1) (Fin m) K)
    (h : cT σ g * g = 0) : g = 0 := by
  have := eq_zero_of_herm_sandwich (m := 1) hσσ g fun Z hZ => by
    have hZ' : Z = Z 0 0 • 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp
    rw [hZ', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h, smul_zero]
  exact this

/-- If every `g⁻¹ u(0, Z) g` lies in `parO`, so does `g`: the block `E^{\bar *} × E` of
`g⁻¹ u(0, Z) g` is `c^† Z c` for the corresponding block `c` of `g`; then `g⁻¹ g = 1` gives the
other two blocks. -/
theorem mem_parO_of_conj {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (x : suO m σ)
    (hx : ∀ Z : hermS m σ, x⁻¹ * cO σ (Multiplicative.ofAdd Z) * x ∈ parO m σ) :
    x ∈ parO m σ := by
  have hinv1 : (((x⁻¹ : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) *
      ((x : GL (Io m) K) : Matrix (Io m) (Io m) K) = 1 := by
    rw [← Units.val_mul]
    change (((x⁻¹ * x : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) = 1
    rw [inv_mul_cancel]
    rfl
  rw [suO_inv_coe] at hinv1
  obtain ⟨a, b, c, d, e, f, g, h, k, hX⟩ := exists_B3 ((x : GL (Io m) K) : Matrix (Io m) (Io m) K)
  rw [hX, hyp_conj_B3, B3_mul, B3_one, B3_inj] at hinv1
  obtain ⟨-, -, h3, h2, -, h6, -, -, -⟩ := hinv1
  have key : ∀ Z : hermS m σ, cT σ c * (Z : Matrix (Fin m) (Fin m) K) * c = 0 := by
    intro Z
    have hZ := ((mem_parO_iff _).1 (hx Z)).1
    change blkC ((((x⁻¹ : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) *
      (((cO σ (Multiplicative.ofAdd Z) : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) *
        ((x : GL (Io m) K) : Matrix (Io m) (Io m) K)) = 0 at hZ
    rw [suO_inv_coe, hX, hyp_conj_B3, cO_coe, B3_mul, B3_mul, blkC_B3] at hZ
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero] at hZ
    rw [show cT σ c * (Z : Matrix (Fin m) (Fin m) K) * c =
        (cT σ c * a + (cT σ c * (Z : Matrix (Fin m) (Fin m) K) + cT σ a) * c + (0 + cT σ g) * g) -
          (cT σ c * a + cT σ a * c + cT σ g * g) by
      simp only [Matrix.add_mul, zero_add]; abel, hZ, h3, sub_zero]
  have hc : c = 0 := eq_zero_of_herm_sandwich hσσ c fun Z hZ => key ⟨Z, hZ⟩
  subst hc
  simp only [cT_zero, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero] at h3 h2 h6
  have hg : g = 0 := eq_zero_of_cT_mul_self hσσ g h3
  subst hg
  simp only [cT_zero, Matrix.zero_mul, add_zero] at h2 h6
  -- `a^† d = 1`, so `a^†` is invertible and `a^† f = 0` gives `f = 0`
  have hda : d * cT σ a = 1 := mul_eq_one_comm.1 h2
  have hf : f = 0 := by
    calc f = d * cT σ a * f := by rw [hda, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, h6, Matrix.mul_zero]
  rw [mem_parO_iff, hX]
  simp [hf]

variable [Fintype K]

/-- **`parO` has odd index** (`family:binary-acyclic`): the center `{u(0, Z)}` is a `2`-group whose
only fixed point on `suO / parO` is the trivial coset (`mem_parO_of_conj`). -/
theorem parO_index_odd {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) : Odd (parO m σ).index := by
  classical
  let U : Subgroup (suO m σ) := (cO (m := m) σ).range
  have hU : IsPGroup 2 U := by
    rintro ⟨_, x, rfl⟩
    refine ⟨1, Subtype.ext ?_⟩
    simp only [pow_one, Subgroup.coe_pow, OneMemClass.coe_one]
    rw [← map_pow]
    have : x ^ 2 = 1 := by
      change Multiplicative.ofAdd (2 • x.toAdd) = Multiplicative.ofAdd 0
      congr 1
      rw [two_nsmul]
      ext i j
      show (x.toAdd : Matrix (Fin m) (Fin m) K) i j + (x.toAdd : Matrix (Fin m) (Fin m) K) i j = 0
      exact CharTwo.add_self_eq_zero _
    rw [this, map_one]
  have hfix : MulAction.fixedPoints U (suO m σ ⧸ parO m σ) =
      {((1 : suO m σ) : suO m σ ⧸ parO m σ)} := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    simp only [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
    constructor
    · intro hx
      rw [QuotientGroup.eq, mul_one, inv_mem_iff]
      refine mem_parO_of_conj hσσ g fun Z => ?_
      have := hx ⟨(cO σ (Multiplicative.ofAdd Z))⁻¹, U.inv_mem ⟨_, rfl⟩⟩
      rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, QuotientGroup.eq] at this
      simpa [mul_assoc] using this
    · intro hx u
      obtain ⟨_, x, rfl⟩ := u
      rw [QuotientGroup.eq, mul_one, inv_mem_iff] at hx
      rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, QuotientGroup.eq]
      refine (parO m σ).mul_mem ((parO m σ).inv_mem ((parO m σ).mul_mem ?_ hx)) hx
      exact cO_mem_parO σ (Multiplicative.toAdd x)
  have h := hU.card_modEq_card_fixedPoints (suO m σ ⧸ parO m σ)
  have h1 : Nat.card ↥({((1 : suO m σ) : suO m σ ⧸ parO m σ)} :
      Set (suO m σ ⧸ parO m σ)) = 1 := Nat.card_unique
  rw [hfix, h1] at h
  rw [Subgroup.index, Nat.odd_iff]
  exact h

/-! ## The kernel of the action on `K t` -/

omit [CharP K 2] [Fintype K] in
theorem blkK_mul_of_mem (X Y : Matrix (Io m) (Io m) K) (hX : blkG X = 0) (hY : blkF Y = 0) :
    blkK (X * Y) 0 0 = blkK X 0 0 * blkK Y 0 0 := by
  obtain ⟨a, b, c, d, e, f, g, h, k, rfl⟩ := exists_B3 X
  obtain ⟨a', b', c', d', e', f', g', h', k', rfl⟩ := exists_B3 Y
  simp only [blkG_B3, blkF_B3] at hX hY
  subst hX hY
  rw [B3_mul, blkK_B3, blkK_B3, blkK_B3]
  simp [Matrix.mul_apply]

omit [CharP K 2] [Fintype K] in
theorem blkK_mul_parO {σ : K ≃+* K} {x y : suO m σ} (hx : x ∈ parO m σ) (hy : y ∈ parO m σ) :
    blkK (((x * y : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) 0 0 =
      blkK ((x : GL (Io m) K) : Matrix (Io m) (Io m) K) 0 0 *
        blkK ((y : GL (Io m) K) : Matrix (Io m) (Io m) K) 0 0 :=
  blkK_mul_of_mem _ _ hx.2.2 hy.2.1

omit [CharP K 2] [Fintype K] in
theorem blkK_one : blkK (1 : Matrix (Io m) (Io m) K) 0 0 = 1 := by
  rw [B3_one, blkK_B3]
  rfl

/-- The action of `parO` on `K t`, a homomorphism to `K^×`. -/
noncomputable def tEntry (σ : K ≃+* K) : parO m σ →* Kˣ where
  toFun x := ⟨blkK (((x : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) 0 0,
    blkK ((((x⁻¹ : parO m σ) : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) 0 0,
    by rw [← blkK_mul_parO x.2 x⁻¹.2, ← Subgroup.coe_mul, mul_inv_cancel]; exact blkK_one,
    by rw [← blkK_mul_parO x⁻¹.2 x.2, ← Subgroup.coe_mul, inv_mul_cancel]; exact blkK_one⟩
  map_one' := Units.ext blkK_one
  map_mul' x y := Units.ext (blkK_mul_parO x.2 y.2)

variable (m) in
/-- The elements of `parO` acting trivially on `K t`. -/
noncomputable def parO0 (σ : K ≃+* K) : Subgroup (suO m σ) :=
  (tEntry (m := m) σ).ker.map (parO m σ).subtype

/-- **`parO0` has odd index**: `[parO : parO0]` is the order of a subgroup of `K^×`, which is odd
in characteristic `2`, and `[suO : parO]` is odd (`parO_index_odd`). -/
theorem parO0_index_isUnit {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) :
    IsUnit ((parO0 m σ).index : K) := by
  classical
  have h1 : Odd (tEntry (m := m) σ).ker.index := by
    rw [Subgroup.index_ker]
    have hdvd : Nat.card (tEntry (m := m) σ).range ∣ Nat.card Kˣ :=
      Subgroup.card_subgroup_dvd_card _
    have hq : Odd (Nat.card Kˣ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units]
      have h2 : 2 ∣ Fintype.card K :=
        (CharP.cast_eq_zero_iff K 2 _).1 (FiniteField.cast_card_eq_zero K)
      have hpos := Fintype.card_pos (α := K)
      obtain ⟨t, ht⟩ := h2
      exact ⟨t - 1, by omega⟩
    exact Odd.of_dvd_nat hq hdvd
  have hodd : Odd (parO0 m σ).index := by
    rw [parO0, Subgroup.index_map_subtype]
    exact h1.mul (parO_index_odd hσσ)
  obtain ⟨k, hk⟩ := hodd
  rw [hk]
  push_cast
  rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  exact isUnit_one

omit [Fintype K] in
/-- **The decomposition of `parO0`**: every element is `levO(A) u(X, Z)`. With blocks
`a, b, d, e, h` (the others are `0` or `1`), unitarity gives `a^† d = 1`,
`b^† d + d^† b = h^† h` and `h = e^† d`; then `A = a`, `X = d^† e`, `Z = d^† b`. -/
theorem parO0_decomp {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) {x : suO m σ}
    (hx : x ∈ parO0 m σ) :
    ∃ (A : detK0 m σ) (X : Matrix (Fin m) (Fin 1) K) (Z : Matrix (Fin m) (Fin m) K)
      (h : RadOK σ X Z), x = levO hσσ A * uOG hσσ X Z h := by
  obtain ⟨⟨x, hxP⟩, hker, rfl⟩ := hx
  have hk : blkK ((x : GL (Io m) K) : Matrix (Io m) (Io m) K) 0 0 = 1 :=
    congrArg Units.val (MonoidHom.mem_ker.1 hker)
  have hu : cT σ ((x : GL (Io m) K) : Matrix (Io m) (Io m) K) * hypO m *
      ((x : GL (Io m) K) : Matrix (Io m) (Io m) K) = hypO m := x.2.1
  have hdet : ((x : GL (Io m) K) : Matrix (Io m) (Io m) K).det = 1 := x.2.2
  obtain ⟨hc, hf, hg⟩ := (mem_parO_iff x).1 hxP
  obtain ⟨a, b, c, d, e, f, g, h, k, hX⟩ := exists_B3 ((x : GL (Io m) K) : Matrix (Io m) (Io m) K)
  rw [hX, blkC_B3] at hc
  rw [hX, blkF_B3] at hf
  rw [hX, blkG_B3] at hg
  rw [hX, blkK_B3] at hk
  subst hc hf hg
  have hk1 : k = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simpa using hk
  subst hk1
  rw [hX, hypO, cT_B3, B3_mul, B3_mul, B3_inj] at hu
  simp only [cT_zero, cT_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add] at hu
  obtain ⟨-, had, -, hbd, -, -, -, hh, -⟩ := hu
  -- `had : a^† d = 1`, `hbd : b^† d + d^† b + h^† h = 0`, `hh : e^† d + h = 0`
  have hda : cT σ d * a = 1 := by
    have := congrArg (cT σ) had
    rwa [cT_mul, cT_cT hσσ, cT_one] at this
  have had' : a * cT σ d = 1 := mul_eq_one_comm.1 hda
  have hh' : h = cT σ e * d := (eq_of_add_eq_zero₂ (K := K) hh).symm
  let A : GL (Fin m) K := ⟨a, cT σ d, had', hda⟩
  have hAdet : A ∈ detK0 m σ := by
    change σ a.det = a.det
    have h1 : a.det * d.det = 1 := by
      rw [hX, B3, det_fromBlocks_one₂₂, fromRows_mul_fromCols, fromBlocks_sub'] at hdet
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hdet
      rwa [det_fromBlocks_zero₂₁] at hdet
    have h2 : σ d.det * a.det = 1 := by rw [← det_cT, ← det_mul, hda, det_one]
    have hd0 : d.det ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact zero_ne_one h1
    calc σ a.det = σ a.det * (σ d.det * a.det) := by rw [h2, mul_one]
      _ = σ (a.det * d.det) * a.det := by rw [map_mul]; ring
      _ = a.det := by rw [h1, map_one, one_mul]
  have hrad : RadOK σ (cT σ d * e) (cT σ d * b) := by
    unfold RadOK
    simp only [cT_mul, cT_cT hσσ]
    have e1 : cT σ d * b + cT σ b * d = cT σ h * h := by
      rw [← sub_eq_zero, sub_eq_add₂ (K := K)]
      exact hbd
    rw [e1, hh']
    simp only [cT_mul, cT_cT hσσ, Matrix.mul_assoc]
  refine ⟨⟨A, hAdet⟩, _, _, hrad, ?_⟩
  apply Subtype.ext
  apply Units.ext
  change ((x : GL (Io m) K) : Matrix (Io m) (Io m) K) =
    (((levO hσσ ⟨A, hAdet⟩ : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) *
      uOMat σ (cT σ d * e) (cT σ d * b)
  have hAinv : ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = cT σ d := rfl
  rw [hX, levO_coe, uOMat, B3_mul]
  change B3 a b 0 d e 0 0 h 1 = B3 _ _ _ _ _ _ _ _ _
  rw [hAinv, cT_cT hσσ, cT_mul, cT_cT hσσ, ← hh']
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
  rw [← Matrix.mul_assoc, had', Matrix.one_mul, ← Matrix.mul_assoc, had', Matrix.one_mul]

end GroupIso.W4AdjR
