import GroupIso.Classical.CharTwo.OrthH1.Levi

/-!
# `family:orthogonal-h1` in characteristic two: the radical of the parabolic

Helpers for `GroupIso.Classical.omegaStab_h1_split` and `omegaStab_h1_nonsplit` (`family:first-cohomology-characteristic-two`), in block coordinates `V = E ⊕ E^* ⊕ Z` (`OddWhole/OrthBlock.lean`) for a quadratic
form `Q(x, y, z) = x ⬝ y + q_Z(z)` with `q_Z` of polar Gram matrix `H` (`family:orthogonal-h1`).

* `RadOK q_Z Y C`: the condition `yᵀ C y + q_Z(Y y) = 0` under which the radical element
  `u(Y, C) = [[1, C, YᵀH], [0, 1, 0], [0, -Y, 1]]` is an isometry (`family:orthogonal-h1`, with
  `X = YᵀH`, `X^† = H⁻¹ Xᵀ`; the condition `tᵀ B t = Q_Z(X^† t)` there). Its centre is
  `{u(0, B) : B alternating}` (`radOK_zero_iff`); products, Levi conjugates and the choice of `C`
  (`radOK_mul`, `radOK_conj`, `exists_radOK`, `radOK_sub`).
* `centre_form2`: on the centre, a cocycle of `V^{[r₁]} ⊗ V^{[r₂]}` that is Levi equivariant is
  `B ↦ κ B^{[r₁]}` in the block `E ⊗ E` and zero elsewhere, with `κ = 0` unless the two twists
  agree (`family:orthogonal-h1`: "kill the only possible center map `aB` in the matched
  case by the first-half projector. No center map exists otherwise").
* `chi_form2`: outside the centre, a Levi-equivariant cocycle function of `Y` whose values have
  vanishing blocks `(F, F)`, `(F, Z)`, `(Z, F)` (the commuting identities with the centre) is the
  coboundary of a matrix supported on `Z ⊗ Z` (`family:orthogonal-h1`).

Characteristic-free; all proved. The odd-characteristic versions (`P6Orth.centre_form`,
`P6Orth.chi_form`) use the central sign `diag(-1, -1, 1)`, which is trivial in characteristic two;
here stabilizers of transvections and additivity are used instead.
-/

namespace GroupIso.Classical.P6bC2OrthH1

open Matrix GroupIso.Classical GroupIso.Classical.P6Orth

/-! ## The radical condition -/

section RadOK

variable {K : Type} [Field K] {m k : ℕ}

/-- The radical element `u(Y, C)` is an isometry: `yᵀ C y + q_Z(Y y) = 0` for all `y`. -/
def RadOK (qZ : QuadraticForm K (Fin k → K)) (Y : Matrix (Fin k) (Fin m) K)
    (C : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ y : Fin m → K, (C *ᵥ y) ⬝ᵥ y + qZ (Y *ᵥ y) = 0

theorem alt_quad_zero {A : Matrix (Fin m) (Fin m) K} (hA : IsAlt A) (y : Fin m → K) :
    (A *ᵥ y) ⬝ᵥ y = 0 := by
  have h := (hA.congr (Matrix.of fun (_ : Fin 1) j => y j)).2 0
  rw [← h]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem isAlt_of_quad {B : Matrix (Fin m) (Fin m) K} (h : ∀ y : Fin m → K, (B *ᵥ y) ⬝ᵥ y = 0) :
    IsAlt B := by
  have hd : ∀ i, B i i = 0 := fun i => by
    have := h (Pi.single i 1); simpa [Matrix.mulVec_single] using this
  refine ⟨?_, hd⟩
  ext i j
  have := h (Pi.single i 1 + Pi.single j 1)
  simp [Matrix.mulVec_add, Matrix.mulVec_single, dotProduct_add, hd] at this
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  linear_combination this

theorem radOK_zero_iff (qZ : QuadraticForm K (Fin k → K)) (B : Matrix (Fin m) (Fin m) K) :
    RadOK qZ (0 : Matrix (Fin k) (Fin m) K) B ↔ IsAlt B := by
  simp only [RadOK, Matrix.zero_mulVec, QuadraticMap.map_zero, add_zero]
  exact ⟨isAlt_of_quad, fun hB y => alt_quad_zero hB y⟩

theorem transpose_mulVec_dot (Y : Matrix (Fin k) (Fin m) K) (v : Fin k → K) (y : Fin m → K) :
    (Yᵀ *ᵥ v) ⬝ᵥ y = v ⬝ᵥ (Y *ᵥ y) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

theorem radOK_mul {qZ : QuadraticForm K (Fin k → K)} {H : Matrix (Fin k) (Fin k) K}
    (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y)
    {Y Y' : Matrix (Fin k) (Fin m) K} {C C' : Matrix (Fin m) (Fin m) K}
    (h : RadOK qZ Y C) (h' : RadOK qZ Y' C') :
    RadOK qZ (Y + Y') (C + C' - Yᵀ * H * Y') := by
  intro y
  have e1 := h y
  have e2 := h' y
  have hpol := hqZ (Y *ᵥ y) (Y' *ᵥ y)
  rw [QuadraticMap.polar] at hpol
  have e3 : ((Yᵀ * H * Y') *ᵥ y) ⬝ᵥ y = (Y *ᵥ y) ⬝ᵥ H *ᵥ (Y' *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, transpose_mulVec_dot, dotProduct_comm]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, add_dotProduct, sub_dotProduct, e3]
  linear_combination e1 + e2 + hpol

theorem radOK_conj {qZ : QuadraticForm K (Fin k → K)} {Y : Matrix (Fin k) (Fin m) K}
    {C : Matrix (Fin m) (Fin m) K} (h : RadOK qZ Y C) (A : Matrix (Fin m) (Fin m) K) :
    RadOK qZ (Y * Aᵀ) (A * C * Aᵀ) := by
  intro y
  have := h (Aᵀ *ᵥ y)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  exact this

theorem radOK_sub {qZ : QuadraticForm K (Fin k → K)} {Y : Matrix (Fin k) (Fin m) K}
    {C C' : Matrix (Fin m) (Fin m) K} (h : RadOK qZ Y C) (h' : RadOK qZ Y C') : IsAlt (C' - C) :=
  isAlt_of_quad fun y => by
    rw [Matrix.sub_mulVec, sub_dotProduct]
    linear_combination h' y - h y

theorem exists_radOK (qZ : QuadraticForm K (Fin k → K)) (Y : Matrix (Fin k) (Fin m) K) :
    ∃ C, RadOK qZ Y C :=
  ⟨-qMat (qZ.comp (Matrix.toLin' Y)), fun y => by
    rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm, ← quad_eq_dot]
    simp⟩

end RadOK

/-! ## The centre of the radical -/

section Centre

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m k n : ℕ}
  (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

/-- **The cocycle on the centre of the radical** (`family:orthogonal-h1` in split type, `family:orthogonal-h1`
in nonsplit type). Let `F` be a function of the alternating `m × m` matrices with values in
`Mat(n, K)` satisfying the cocycle identity of the centre `{u(0, B)}` of the radical for
`V^{[r₁]} ⊗ V^{[r₂]}` and Levi equivariance for `SL_m(K)`. Then `F(B)` is `κ B^{[r₁]}` in the block
`E ⊗ E` and zero elsewhere, and `κ = 0` unless `r₁` and `r₂` define the same Frobenius twist of `K`
(`m ≥ 5`, any characteristic). -/
theorem centre_form2 (hm : 5 ≤ m) (r₁ r₂ : ℕ) (H₁ H₂ : Matrix (Fin k) (Fin k) K)
    (F : Matrix (Fin m) (Fin m) K → Matrix (Fin n) (Fin n) K)
    (hFadd : ∀ A A', IsAlt A → IsAlt A' → F (A + A') =
      F A + radM σ H₁ 0 (A.map (iterateFrobenius K p r₁)) * F A' *
        (radM σ H₂ 0 (A.map (iterateFrobenius K p r₂)))ᵀ)
    (hFlevi : ∀ g ∈ slG K m, ∀ A, IsAlt A →
      F ((g : Matrix (Fin m) (Fin m) K) * A * (g : Matrix (Fin m) (Fin m) K)ᵀ) =
        leviM σ (twistHom p m r₁ g) * F A * (leviM σ (twistHom p m r₂ g))ᵀ) :
    ∃ κ : K, (κ ≠ 0 → ∀ s, iterateFrobenius K p r₁ s = iterateFrobenius K p r₂ s) ∧
      ∀ A, IsAlt A → F A = mk9 σ (κ • A.map (iterateFrobenius K p r₁)) 0 0 0 0 0 0 0 0 := by
  set φ₁ := iterateFrobenius K p r₁ with hφ₁
  set φ₂ := iterateFrobenius K p r₂ with hφ₂
  have hm3 : 3 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  set i₀ : Fin m := ⟨0, by omega⟩
  set j₀ : Fin m := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  obtain ⟨x, hxi, hxj⟩ := exists_third hm3 i₀ j₀
  have hadd9 : ∀ A A', IsAlt A → IsAlt A' → ∀ B₁ B₂ : Blk,
      blk σ B₁ B₂ (F (A + A')) = blk σ B₁ B₂ (F A) + blk σ B₁ B₂ (radM σ H₁ 0 (A.map φ₁) * F A' *
        (radM σ H₂ 0 (A.map φ₂))ᵀ) := fun A A' hA hA' B₁ B₂ => by
    rw [hFadd A A' hA hA', blk_add]
  simp only [zsand] at hadd9
  have hlevi9 : ∀ g ∈ slG K m, ∀ A, IsAlt A → ∀ B₁ B₂ : Blk,
      blk σ B₁ B₂ (F ((g : Matrix (Fin m) (Fin m) K) * A * (g : Matrix (Fin m) (Fin m) K)ᵀ)) =
        blk σ B₁ B₂ (leviM σ (twistHom p m r₁ g) * F A * (leviM σ (twistHom p m r₂ g))ᵀ) :=
    fun g hg A hA B₁ B₂ => by rw [hFlevi g hg A hA]
  simp only [levi_sandwich] at hlevi9
  have hT9 : ∀ (i j : Fin m) (hij : i ≠ j) A, IsAlt A → ∀ B₁ B₂ : Blk,
      blk σ B₁ B₂ (F (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ)) =
        blk σ B₁ B₂ (F ((tGL hij (1 : K) : Matrix (Fin m) (Fin m) K) * A *
          (tGL hij (1 : K) : Matrix (Fin m) (Fin m) K)ᵀ)) := fun _ _ _ _ _ _ _ => rfl
  have hD9 : ∀ (i y : Fin m) (hyi : y ≠ i) (s : K) (hs : s ≠ 0) A, IsAlt A → ∀ B₁ B₂ : Blk,
      blk σ B₁ B₂ (F (Matrix.diagonal (dd i y s) * A * (Matrix.diagonal (dd i y s))ᵀ)) =
        blk σ B₁ B₂ (F ((diagGL (dd i y s) (dd_ne_zero i y hs) : Matrix (Fin m) (Fin m) K) * A *
          (diagGL (dd i y s) (dd_ne_zero i y hs) : Matrix (Fin m) (Fin m) K)ᵀ)) :=
    fun _ _ _ _ _ _ _ _ _ => rfl
  -- `E^* ⊗ E^*`
  have hFF : ∀ A, IsAlt A → blk σ .F .F (F A) = 0 := by
    refine alt_hom_FF' hm (fun A => blk σ .F .F (F A)) (fun A A' hA hA' => ?_)
      fun i j hij A hA => ?_
    · simpa using hadd9 A A' hA hA' .F .F
    · rw [hT9 i j hij A hA, hlevi9 _ (tGL_mem_slG hij 1) A hA, blk_mk9_FF, twist_tGL_inv,
        twist_tGL_inv, Matrix.transpose_transpose]
  -- `E^* ⊗ Z` and `Z ⊗ E^*`
  have hFZ : ∀ A, IsAlt A → blk σ .F .Z (F A) = 0 := by
    refine alt_hom_Fcols hm (fun A => blk σ .F .Z (F A)) (fun A A' hA hA' => ?_)
      fun i j hij A hA => ?_
    · simpa using hadd9 A A' hA hA' .F .Z
    · rw [hT9 i j hij A hA, hlevi9 _ (tGL_mem_slG hij 1) A hA, blk_mk9_FZ, twist_tGL_inv]
  have hZF : ∀ A, IsAlt A → blk σ .Z .F (F A) = 0 := by
    have h := alt_hom_Fcols hm (fun A => (blk σ .Z .F (F A))ᵀ) (fun A A' hA hA' => ?_)
      fun i j hij A hA => ?_
    · intro A hA
      rw [← Matrix.transpose_transpose (blk σ .Z .F (F A)), h A hA, Matrix.transpose_zero]
    · have := hadd9 A A' hA hA' .Z .F
      simp only [blk_mk9_ZF] at this
      simp only [this, Matrix.transpose_add]
    · rw [hT9 i j hij A hA, hlevi9 _ (tGL_mem_slG hij 1) A hA, blk_mk9_ZF, twist_tGL_inv,
        Matrix.transpose_transpose, Matrix.transpose_mul]
  -- `Z ⊗ Z`
  have hZZ : ∀ A, IsAlt A → blk σ .Z .Z (F A) = 0 := by
    refine alt_inv_zero hm3 (fun A => blk σ .Z .Z (F A)) (fun A A' hA hA' => ?_)
      fun i j hij A hA => ?_
    · simpa using hadd9 A A' hA hA' .Z .Z
    · rw [hT9 i j hij A hA, hlevi9 _ (tGL_mem_slG hij 1) A hA, blk_mk9_ZZ]
  -- `E ⊗ Z` and `Z ⊗ E`
  have hEZ : ∀ A, IsAlt A → blk σ .E .Z (F A) = 0 := by
    refine alt_hom_Ecols hm2 (fun A => blk σ .E .Z (F A)) (fun A A' hA hA' => ?_)
      fun i j hij A hA => ?_
    · have := hadd9 A A' hA hA' .E .Z
      simpa [hFZ A' hA'] using this
    · rw [hT9 i j hij A hA, hlevi9 _ (tGL_mem_slG hij 1) A hA, blk_mk9_EZ, twist_tGL]
  have hZE : ∀ A, IsAlt A → blk σ .Z .E (F A) = 0 := by
    have h := alt_hom_Ecols hm2 (fun A => (blk σ .Z .E (F A))ᵀ) (fun A A' hA hA' => ?_)
      fun i j hij A hA => ?_
    · intro A hA
      rw [← Matrix.transpose_transpose (blk σ .Z .E (F A)), h A hA, Matrix.transpose_zero]
    · have := hadd9 A A' hA hA' .Z .E
      simp only [blk_mk9_ZE, hZF A' hA', Matrix.zero_mul, add_zero] at this
      simp only [this, Matrix.transpose_add]
    · rw [hT9 i j hij A hA, hlevi9 _ (tGL_mem_slG hij 1) A hA, blk_mk9_ZE, twist_tGL,
        Matrix.transpose_mul, Matrix.transpose_transpose]
  -- `E ⊗ E^*` and `E^* ⊗ E`
  have hEF : ∀ A, IsAlt A → blk σ .E .F (F A) = 0 := by
    refine alt_hom_EF' hm (fun A => blk σ .E .F (F A)) (fun A A' hA hA' => ?_)
      fun i j hij A hA => ?_
    · have := hadd9 A A' hA hA' .E .F
      simpa [hFF A' hA'] using this
    · rw [hT9 i j hij A hA, hlevi9 _ (tGL_mem_slG hij 1) A hA, blk_mk9_EF, twist_tGL,
        twist_tGL_inv, Matrix.transpose_transpose]
  have hFE : ∀ A, IsAlt A → blk σ .F .E (F A) = 0 := by
    have h := alt_hom_EF' hm (fun A => (blk σ .F .E (F A))ᵀ) (fun A A' hA hA' => ?_)
      fun i j hij A hA => ?_
    · intro A hA
      rw [← Matrix.transpose_transpose (blk σ .F .E (F A)), h A hA, Matrix.transpose_zero]
    · have := hadd9 A A' hA hA' .F .E
      simp only [hFF A' hA', Matrix.zero_mul, add_zero, blk_mk9_FE] at this
      simp only [this, Matrix.transpose_add]
    · rw [hT9 i j hij A hA, hlevi9 _ (tGL_mem_slG hij 1) A hA, blk_mk9_FE, twist_tGL,
        twist_tGL_inv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc]
  -- `E ⊗ E`
  obtain ⟨κ, hκφ, hκ⟩ := alt_hom_EE' hm hij₀ φ₁ φ₂ (fun A => blk σ .E .E (F A))
    (fun A A' hA hA' => by
      have := hadd9 A A' hA hA' .E .E
      simpa [hFF A' hA', hEF A' hA', hFE A' hA'] using this)
    (fun i j hij A hA => by
      rw [hT9 i j hij A hA, hlevi9 _ (tGL_mem_slG hij 1) A hA, blk_mk9_EE, twist_tGL,
        twist_tGL])
    (fun s c hs => by
      have e := hD9 i₀ j₀ (Ne.symm hij₀) s hs _ (isAlt_smul_altE c i₀ j₀) .E .E
      rw [hlevi9 _ (dd_mem (Ne.symm hij₀) hs) _ (isAlt_smul_altE c i₀ j₀), blk_mk9_EE,
        diagonal_altE, dd_i (Ne.symm hij₀), dd_x, mul_inv_cancel₀ hs, one_mul, twist_diagGL,
        twist_diagGL] at e
      conv_lhs => rw [e]
      rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
        dd_i (Ne.symm hij₀), dd_x, map_inv₀])
    (fun s c hs => by
      have e := hD9 i₀ x hxi s hs _ (isAlt_smul_altE c i₀ j₀) .E .E
      rw [hlevi9 _ (dd_mem hxi hs) _ (isAlt_smul_altE c i₀ j₀), blk_mk9_EE,
        diagonal_altE, dd_i hxi, dd_other (Ne.symm hij₀) (Ne.symm hxj), mul_one, twist_diagGL,
        twist_diagGL] at e
      rw [e, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, dd_i hxi,
        dd_other (Ne.symm hij₀) (Ne.symm hxj), map_one, mul_one])
  refine ⟨κ, hκφ, fun A hA => mat_ext σ fun B₁ B₂ => ?_⟩
  cases B₁ <;> cases B₂ <;>
    simp only [blk_mk9_EE, blk_mk9_EF, blk_mk9_EZ, blk_mk9_FE, blk_mk9_FF, blk_mk9_FZ,
      blk_mk9_ZE, blk_mk9_ZF, blk_mk9_ZZ]
  · exact hκ A hA
  · exact hEF A hA
  · exact hEZ A hA
  · exact hFE A hA
  · exact hFF A hA
  · exact hFZ A hA
  · exact hZE A hA
  · exact hZF A hA
  · exact hZZ A hA

end Centre

/-! ## The radical outside its centre -/

section Chi

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m k n : ℕ}
  (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

omit [Fact p.Prime] [CharP K p] in
theorem map_transpose_transvection (f : K →+* K) (i j : Fin m) :
    ((transvection i j (1 : K))ᵀ).map f = (transvection i j (1 : K))ᵀ := by
  rw [Matrix.transpose_map, transvection_map]

/-- **The cocycle on the radical outside its centre** (`family:orthogonal-h1`). Let `χ` be a function
of `Y ∈ Mat(k × m)` (the parameter of `u(Y, C)`) with values in `Mat(n, K)` whose blocks `(F, F)`,
`(F, Z)`, `(Z, F)` vanish (the commuting identities with the centre), with the cocycle identity of
the radical and Levi equivariance for `SL_m(K)`. Then `χ` is the coboundary of a matrix supported on
`Z ⊗ Z` ("The endomorphism supported by `D₀` on `Z` removes the remaining values by a coboundary").
The blocks `E ⊗ E^*`, `E^* ⊗ E` and `Z ⊗ Z` vanish by stabilizers of transvections (`y_hom_EF`,
`y_inv_zero`); the blocks `E ⊗ Z`, `Z ⊗ E` are `Y^{[r₁]ᵀ} K₁` and `K₂ᵀ Y^{[r₂]}` by natural
intertwiner matching (`hom_cols`); comparing the two orders of a product (`family:orthogonal-h1`:
"Choose distinct coordinates of `E` for the single nonzero rows of `X, Y`") gives
`H^{[r₁]} K₂ᵀ = K₁ H^{[r₂]}`; and the rest of the block `E ⊗ E` is an additive equivariant map,
hence zero (`y_hom_EE`). Any characteristic, `m ≥ 5`. -/
theorem chi_form2 (hm : 5 ≤ m) (r₁ r₂ : ℕ) (H : Matrix (Fin k) (Fin k) K) (hHt : Hᵀ = H)
    (hHu : IsUnit H.det) (C₁ C₂ : Matrix (Fin k) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (χ : Matrix (Fin k) (Fin m) K → Matrix (Fin n) (Fin n) K)
    (hshape : ∀ Y, blk σ .F .F (χ Y) = 0 ∧ blk σ .F .Z (χ Y) = 0 ∧ blk σ .Z .F (χ Y) = 0)
    (hadd : ∀ Y Y', χ (Y + Y') = χ Y + radM σ (H.map (iterateFrobenius K p r₁))
      (Y.map (iterateFrobenius K p r₁)) (C₁ Y) * χ Y' *
        (radM σ (H.map (iterateFrobenius K p r₂)) (Y.map (iterateFrobenius K p r₂)) (C₂ Y))ᵀ)
    (hlevi : ∀ g ∈ slG K m, ∀ Y, χ (Y * (g : Matrix (Fin m) (Fin m) K)ᵀ) =
      leviM σ (twistHom p m r₁ g) * χ Y * (leviM σ (twistHom p m r₂ g))ᵀ) :
    ∃ DZ : Matrix (Fin k) (Fin k) K, ∀ Y (C₁' C₂' : Matrix (Fin m) (Fin m) K),
      χ Y = radM σ (H.map (iterateFrobenius K p r₁)) (Y.map (iterateFrobenius K p r₁)) C₁' *
        mk9 σ 0 0 0 0 0 0 0 0 DZ *
          (radM σ (H.map (iterateFrobenius K p r₂)) (Y.map (iterateFrobenius K p r₂)) C₂')ᵀ -
        mk9 σ 0 0 0 0 0 0 0 0 DZ := by
  set φ₁ := iterateFrobenius K p r₁ with hφ₁
  set φ₂ := iterateFrobenius K p r₂ with hφ₂
  set H₁ := H.map φ₁ with hH₁
  set H₂ := H.map φ₂ with hH₂
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hH₂t : H₂ᵀ = H₂ := by rw [hH₂, ← Matrix.transpose_map, hHt]
  have hH₁u : IsUnit H₁.det := by
    have := RingHom.map_det φ₁ H
    rw [RingHom.mapMatrix_apply] at this
    rw [hH₁, ← this]; exact hHu.map φ₁
  -- the cocycle identity, blockwise
  have hadd9 : ∀ Y Y' (B₁ B₂ : Blk), blk σ B₁ B₂ (χ (Y + Y')) = blk σ B₁ B₂ (χ Y) +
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
      rw [hadd Y Y', blk_add,
        rad_sand_shape σ _ _ _ _ _ _ _ (hshape Y').1 (hshape Y').2.1 (hshape Y').2.2]
  have hlevi9 : ∀ g ∈ slG K m, ∀ Y (B₁ B₂ : Blk),
      blk σ B₁ B₂ (χ (Y * (g : Matrix (Fin m) (Fin m) K)ᵀ)) =
        blk σ B₁ B₂ (leviM σ (twistHom p m r₁ g) * χ Y * (leviM σ (twistHom p m r₂ g))ᵀ) :=
    fun g hg Y B₁ B₂ => by rw [hlevi g hg Y]
  simp only [levi_sandwich] at hlevi9
  have hT9 : ∀ (i j : Fin m) (hij : i ≠ j) Y (B₁ B₂ : Blk),
      blk σ B₁ B₂ (χ (Y * (transvection i j (1 : K))ᵀ)) =
        blk σ B₁ B₂ (χ (Y * ((tGL hij (1 : K) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ)) :=
    fun _ _ _ _ _ _ => rfl
  -- `E ⊗ E^*`, `E^* ⊗ E`, `Z ⊗ Z`
  have hEF : ∀ Y, blk σ .E .F (χ Y) = 0 := by
    refine y_hom_EF hm (fun Y => blk σ .E .F (χ Y)) (fun Y Y' => ?_) fun i j hij Y => ?_
    · simpa using hadd9 Y Y' .E .F
    · rw [hT9 i j hij Y, hlevi9 _ (tGL_mem_slG hij 1) Y, blk_mk9_EF, twist_tGL, twist_tGL_inv,
        Matrix.transpose_transpose]
  have hFE : ∀ Y, blk σ .F .E (χ Y) = 0 := by
    have h := y_hom_EF hm (fun Y => (blk σ .F .E (χ Y))ᵀ) (fun Y Y' => ?_) fun i j hij Y => ?_
    · intro Y
      rw [← Matrix.transpose_transpose (blk σ .F .E (χ Y)), h Y, Matrix.transpose_zero]
    · have := hadd9 Y Y' .F .E
      simp only [blk_mk9_FE] at this
      simp only [this, Matrix.transpose_add]
    · rw [hT9 i j hij Y, hlevi9 _ (tGL_mem_slG hij 1) Y, blk_mk9_FE, twist_tGL, twist_tGL_inv,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc]
  have hZZ : ∀ Y, blk σ .Z .Z (χ Y) = 0 := by
    refine y_inv_zero hm2 (fun Y => blk σ .Z .Z (χ Y)) (fun Y Y' => ?_) fun i j hij Y => ?_
    · simpa using hadd9 Y Y' .Z .Z
    · rw [hT9 i j hij Y, hlevi9 _ (tGL_mem_slG hij 1) Y, blk_mk9_ZZ]
  -- `E ⊗ Z` and `Z ⊗ E`: natural intertwiner matching
  obtain ⟨K₁, hK₁⟩ := hom_cols hm3 r₁ (fun Y => blk σ .E .Z (χ Y)) (fun Y Y' => by
      have := hadd9 Y Y' .E .Z
      simpa [hEF, hZZ] using this) fun g hg Y => by
    rw [hlevi9 g hg Y, blk_mk9_EZ]
  obtain ⟨K₂, hK₂⟩ := hom_cols hm3 r₂ (fun Y => (blk σ .Z .E (χ Y))ᵀ) (fun Y Y' => by
      have := hadd9 Y Y' .Z .E
      simp only [blk_mk9_ZE, hFE, hZZ, Matrix.mul_zero, Matrix.zero_mul, sub_zero,
        add_zero] at this
      simp only [this, Matrix.transpose_add]) fun g hg Y => by
    rw [hlevi9 g hg Y, blk_mk9_ZE, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hZE : ∀ Y, blk σ .Z .E (χ Y) = K₂ᵀ * Y.map φ₂ := by
    intro Y
    rw [← Matrix.transpose_transpose (blk σ .Z .E (χ Y)), hK₂ Y, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  -- the block `E ⊗ E`: the cross term
  have hEE : ∀ Y Y' : Matrix (Fin k) (Fin m) K,
      blk σ .E .E (χ (Y + Y')) = blk σ .E .E (χ Y) + blk σ .E .E (χ Y') +
      (Y.map φ₁)ᵀ * H₁ * (K₂ᵀ * Y'.map φ₂) + (Y'.map φ₁)ᵀ * K₁ * (H₂ * Y.map φ₂) := by
    intro Y Y'
    have := hadd9 Y Y' .E .E
    simp only [blk_mk9_EE, hFE, hEF, hZZ, hZE, hK₁, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.transpose_mul, Matrix.transpose_transpose, hH₂t] at this
    rw [this]
    simp only [Matrix.mul_assoc]
    abel
  have hsym : ∀ Y Y' : Matrix (Fin k) (Fin m) K,
      (Y.map φ₁)ᵀ * (H₁ * K₂ᵀ) * Y'.map φ₂ + (Y'.map φ₁)ᵀ * (K₁ * H₂) * Y.map φ₂ =
      (Y'.map φ₁)ᵀ * (H₁ * K₂ᵀ) * Y.map φ₂ + (Y.map φ₁)ᵀ * (K₁ * H₂) * Y'.map φ₂ := by
    intro Y Y'
    have e1 := hEE Y Y'
    have e2 := hEE Y' Y
    rw [add_comm Y' Y, e1, add_comm (blk σ .E .E (χ Y')) (blk σ .E .E (χ Y))] at e2
    simp only [add_assoc, add_right_inj] at e2
    simpa only [Matrix.mul_assoc] using e2
  have hN : H₁ * K₂ᵀ = K₁ * H₂ := by
    ext s t
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin m, i ≠ j := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
      simp [Fin.ext_iff]⟩
    have e := congrFun (congrFun (hsym (single s i 1) (single t j 1)) i) j
    simp only [single_one_map, single_sandwich, Matrix.add_apply, Matrix.single_apply, hij,
      Ne.symm hij, and_true, ite_true, ite_false, and_false, add_zero, zero_add] at e
    exact e
  -- the coboundary matrix
  set D := H₁⁻¹ * K₁ with hD
  have hH₁D : H₁ * D = K₁ := by rw [hD, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hH₁u,
    Matrix.one_mul]
  have hDH₂ : D * H₂ = K₂ᵀ := by
    rw [hD, Matrix.mul_assoc, ← hN, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH₁u,
      Matrix.one_mul]
  -- the rest of the block `E ⊗ E` vanishes
  have hrest := y_hom_EE hm3
    (fun Y : Matrix (Fin k) (Fin m) K => blk σ .E .E (χ Y) - (Y.map φ₁)ᵀ * (K₁ * H₂) * Y.map φ₂)
    (fun Y Y' => by
      have hN' : ∀ M : Matrix (Fin k) (Fin m) K, K₁ * (H₂ * M) = H₁ * (K₂ᵀ * M) := by
        intro M; rw [← Matrix.mul_assoc, ← hN, Matrix.mul_assoc]
      rw [hEE, Matrix.map_add _ (map_add φ₁), Matrix.map_add _ (map_add φ₂),
        Matrix.transpose_add]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hN']
      abel)
    (fun i j hij Y => by
      rw [hT9 i j hij Y, hlevi9 _ (tGL_mem_slG hij 1) Y, blk_mk9_EE, twist_tGL, twist_tGL,
        Matrix.map_mul, Matrix.map_mul, map_transpose_transvection, map_transpose_transvection,
        Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc])
  refine ⟨D, fun Y C₁' C₂' => ?_⟩
  rw [rad_sand_shape σ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
  refine mat_ext σ fun B₁ B₂ => ?_
  cases B₁ <;> cases B₂ <;>
    simp only [blk_sub, blk_mk9_EE, blk_mk9_EF, blk_mk9_EZ, blk_mk9_FE, blk_mk9_FF, blk_mk9_FZ,
      blk_mk9_ZE, blk_mk9_ZF, blk_mk9_ZZ, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      sub_zero, sub_self]
  · have := hrest Y
    simp only [sub_eq_zero] at this
    rw [this, Matrix.transpose_mul, Matrix.transpose_transpose, hH₂t, ← hH₁D]
    simp only [Matrix.mul_assoc]
  · exact hEF Y
  · rw [hK₁, ← hH₁D, Matrix.mul_assoc]
  · exact hFE Y
  · exact (hshape Y).1
  · exact (hshape Y).2.1
  · rw [hZE, Matrix.transpose_mul, Matrix.transpose_transpose, hH₂t, ← hDH₂, Matrix.mul_assoc]
  · exact (hshape Y).2.2
  · exact hZZ Y

end Chi

end GroupIso.Classical.P6bC2OrthH1
