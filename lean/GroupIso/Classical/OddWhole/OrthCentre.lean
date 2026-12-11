import GroupIso.Classical.OddWhole.OrthAlt
import GroupIso.Classical.OddWhole.OrthRadNat

/-!
# Orthogonal factors: the cocycle on the centre of the radical

Helpers for the radical step `std_radical_pair` (`family:odd-whole-hom`), in the standard coordinates
of `OrthStd.lean`. All proved.

* `zsand`, `osand`, `wsand`: the two-sided action `X ↦ g X g'ᵀ` of the centre `u(0, A)` of the
  radical, of the centre `v(0, B)` of the opposite radical and of `w`, blockwise.
* `centre_form`: a function `F` of the alternating matrices `A` with the cocycle identity of the
  centre (`F(A + A') = F(A) + u(0, A) · F(A')`) and Levi equivariance (`F(g A gᵀ) = ℓ(g) · F(A)`,
  `g ∈ SL_m(K)`) is `A ↦ κ A^{[r₁]}` in the block `E ⊗ E` and zero elsewhere, with `κ = 0` unless
  the twists `r₁`, `r₂` act alike on `K`. This is `family:odd-whole-hom` ("Its first radical grade is
  an additive equivariant map from the parameter module; Lemma family:parabolic-hom leaves only the
  top map `Z ↦ a Z^{[i]}` when the two twists match, and none otherwise"), proved directly: the
  central sign `diag(-1, -1, 1)` kills the blocks joining `Z` with `E ⊕ E^∨`, `alt_invariant_zero`
  the block `End_K(Z)`, and the stabilizers of the elementary alternating matrices (`OrthAlt.lean`)
  the other blocks.
-/

namespace GroupIso.Classical.P6Orth

open Matrix GroupIso.Classical

section Sand

variable {K : Type} [Field K] {m k n : ℕ} (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

/-- The two-sided action of the centre `u(0, A)` of the radical, blockwise. -/
theorem zsand (H₁ H₂ : Matrix (Fin k) (Fin k) K) (A₁ A₂ : Matrix (Fin m) (Fin m) K)
    (X : Matrix (Fin n) (Fin n) K) :
    radM σ H₁ 0 A₁ * X * (radM σ H₂ 0 A₂)ᵀ =
      mk9 σ (blk σ .E .E X + A₁ * blk σ .F .E X + (blk σ .E .F X + A₁ * blk σ .F .F X) * A₂ᵀ)
        (blk σ .E .F X + A₁ * blk σ .F .F X) (blk σ .E .Z X + A₁ * blk σ .F .Z X)
        (blk σ .F .E X + blk σ .F .F X * A₂ᵀ) (blk σ .F .F X) (blk σ .F .Z X)
        (blk σ .Z .E X + blk σ .Z .F X * A₂ᵀ) (blk σ .Z .F X) (blk σ .Z .Z X) := by
  conv_lhs => rw [eq_mk9 σ X]
  rw [radM, radM, mk9_transpose, mk9_mul, mk9_mul]
  simp [Matrix.add_mul]

/-- The two-sided action of the centre `v(0, B)` of the opposite radical, blockwise. -/
theorem osand (H₁ H₂ : Matrix (Fin k) (Fin k) K) (B₁ B₂ : Matrix (Fin m) (Fin m) K)
    (X : Matrix (Fin n) (Fin n) K) :
    oradM σ H₁ 0 B₁ * X * (oradM σ H₂ 0 B₂)ᵀ =
      mk9 σ (blk σ .E .E X) (blk σ .E .E X * B₂ᵀ + blk σ .E .F X) (blk σ .E .Z X)
        (B₁ * blk σ .E .E X + blk σ .F .E X)
        ((B₁ * blk σ .E .E X + blk σ .F .E X) * B₂ᵀ + (B₁ * blk σ .E .F X + blk σ .F .F X))
        (B₁ * blk σ .E .Z X + blk σ .F .Z X)
        (blk σ .Z .E X) (blk σ .Z .E X * B₂ᵀ + blk σ .Z .F X) (blk σ .Z .Z X) := by
  conv_lhs => rw [eq_mk9 σ X]
  rw [oradM, oradM, mk9_transpose, mk9_mul, mk9_mul]
  simp [Matrix.add_mul]

/-- The two-sided action of `w`, blockwise. -/
theorem wsand (J₁ J₂ : Matrix (Fin m) (Fin m) K) (X : Matrix (Fin n) (Fin n) K) :
    wM σ J₁ * X * (wM σ J₂)ᵀ =
      mk9 σ (J₁ * blk σ .F .F X * J₂ᵀ) (J₁ * blk σ .F .E X * J₂ᵀ) (J₁ * blk σ .F .Z X)
        (J₁ * blk σ .E .F X * J₂ᵀ) (J₁ * blk σ .E .E X * J₂ᵀ) (J₁ * blk σ .E .Z X)
        (blk σ .Z .F X * J₂ᵀ) (blk σ .Z .E X * J₂ᵀ) (blk σ .Z .Z X) := by
  conv_lhs => rw [eq_mk9 σ X]
  rw [wM, wM, mk9_transpose, mk9_mul, mk9_mul]
  simp [Matrix.mul_assoc]

/-- A matrix equal to its negative vanishes (characteristic not two). -/
theorem mat_eq_zero_of_eq_neg {a b : ℕ} (h2 : (2 : K) ≠ 0)
    {M : Matrix (Fin a) (Fin b) K} (h : M = -M) : M = 0 := by
  have h22 : (2 : K) • M = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.1 h22).resolve_left h2

end Sand

section Torus

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

/-- The torus element `diag(s at i, s⁻¹ at x)`. -/
noncomputable def dd (i x : Fin m) (s : K) : Fin m → K :=
  Function.update (Function.update (1 : Fin m → K) i s) x s⁻¹

omit [CharP K p] in
theorem dd_i {i x : Fin m} (hxi : x ≠ i) (s : K) : dd i x s i = s := by
  simp [dd, Function.update_of_ne hxi.symm]

omit [CharP K p] in
theorem dd_x (i x : Fin m) (s : K) : dd i x s x = s⁻¹ := by
  simp [dd]

omit [CharP K p] in
theorem dd_other {i x l : Fin m} (hli : l ≠ i) (hlx : l ≠ x) (s : K) : dd i x s l = 1 := by
  simp [dd, Function.update_of_ne hli, Function.update_of_ne hlx]

omit [CharP K p] in
theorem dd_ne_zero (i x : Fin m) {s : K} (hs : s ≠ 0) : ∀ l, dd i x s l ≠ 0 := by
  intro l
  by_cases hlx : l = x
  · subst hlx; simp [dd_x, hs]
  · by_cases hli : l = i
    · subst hli; rw [dd_i (Ne.symm hlx)]; exact hs
    · rw [dd_other hli hlx]; exact one_ne_zero

omit [CharP K p] in
theorem dd_mem {i x : Fin m} (hxi : x ≠ i) {s : K} (hs : s ≠ 0) :
    diagGL (dd i x s) (dd_ne_zero i x hs) ∈ slG K m :=
  diag_two_mem_slG hxi (mul_inv_cancel₀ hs) _

theorem twist_diagGL (r : ℕ) (d : Fin m → K) (hd : ∀ l, d l ≠ 0) :
    ((twistHom p m r (diagGL d hd) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      Matrix.diagonal fun l => iterateFrobenius K p r (d l) := by
  change (Matrix.diagonal d).map (iterateFrobenius K p r) = _
  simp

theorem twist_diagGL_inv (r : ℕ) (d : Fin m → K) (hd : ∀ l, d l ≠ 0) :
    (((twistHom p m r (diagGL d hd))⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      Matrix.diagonal fun l => iterateFrobenius K p r (d l)⁻¹ := by
  rw [← map_inv]
  change (Matrix.diagonal fun l => (d l)⁻¹).map (iterateFrobenius K p r) = _
  simp

end Torus

section Centre

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m k n : ℕ}
  (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

/-- **The cocycle on the centre of the radical** (`family:odd-whole-hom`). Let `F` be a function of
the alternating `m × m` matrices with values in `Mat(n, K)` satisfying the cocycle identity of the
centre `{u(0, A)}` of the radical for `V^{[r₁]} ⊗ V^{[r₂]}` and Levi equivariance. Then `F(A)` is
`κ A^{[r₁]}` in the block `E ⊗ E` and zero elsewhere, and `κ = 0` unless `r₁` and `r₂` define the
same Frobenius twist of `K` (`m ≥ 5` even, characteristic not two). -/
theorem centre_form (hm : 5 ≤ m) (hme : Even m) (h2 : (2 : K) ≠ 0) (r₁ r₂ : ℕ)
    (H₁ H₂ : Matrix (Fin k) (Fin k) K)
    (F : Matrix (Fin m) (Fin m) K → Matrix (Fin n) (Fin n) K)
    (hFadd : ∀ A A', Aᵀ = -A → A'ᵀ = -A' → F (A + A') =
      F A + radM σ H₁ 0 (A.map (iterateFrobenius K p r₁)) * F A' *
        (radM σ H₂ 0 (A.map (iterateFrobenius K p r₂)))ᵀ)
    (hFlevi : ∀ g ∈ slG K m, ∀ A, Aᵀ = -A →
      F ((g : Matrix (Fin m) (Fin m) K) * A * (g : Matrix (Fin m) (Fin m) K)ᵀ) =
        leviM σ (twistHom p m r₁ g) * F A * (leviM σ (twistHom p m r₂ g))ᵀ) :
    ∃ κ : K, (κ ≠ 0 → ∀ s, iterateFrobenius K p r₁ s = iterateFrobenius K p r₂ s) ∧
      ∀ A, Aᵀ = -A → F A = mk9 σ (κ • A.map (iterateFrobenius K p r₁)) 0 0 0 0 0 0 0 0 := by
  set φ₁ := iterateFrobenius K p r₁ with hφ₁
  set φ₂ := iterateFrobenius K p r₂ with hφ₂
  have hm3 : 3 ≤ m := by omega
  set i₀ : Fin m := ⟨0, by omega⟩
  set j₀ : Fin m := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  obtain ⟨x, hxi, hxj⟩ := exists_third hm3 i₀ j₀
  -- the cocycle identity, blockwise
  have hadd9 : ∀ A A', Aᵀ = -A → A'ᵀ = -A' → ∀ B₁ B₂ : Blk,
      blk σ B₁ B₂ (F (A + A')) = blk σ B₁ B₂ (F A) + blk σ B₁ B₂ (radM σ H₁ 0 (A.map φ₁) * F A' *
        (radM σ H₂ 0 (A.map φ₂))ᵀ) := fun A A' hA hA' B₁ B₂ => by
    rw [hFadd A A' hA hA', blk_add]
  simp only [zsand] at hadd9
  -- Levi equivariance, blockwise
  have hlevi9 : ∀ g ∈ slG K m, ∀ A, Aᵀ = -A → ∀ B₁ B₂ : Blk,
      blk σ B₁ B₂ (F ((g : Matrix (Fin m) (Fin m) K) * A * (g : Matrix (Fin m) (Fin m) K)ᵀ)) =
        blk σ B₁ B₂ (leviM σ (twistHom p m r₁ g) * F A * (leviM σ (twistHom p m r₂ g))ᵀ) :=
    fun g hg A hA B₁ B₂ => by rw [hFlevi g hg A hA]
  simp only [levi_sandwich] at hlevi9
  -- transvections
  have hT9 : ∀ (i j : Fin m) (hij : i ≠ j) A, Aᵀ = -A → ∀ B₁ B₂ : Blk,
      blk σ B₁ B₂ (F (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ)) =
        blk σ B₁ B₂ (F ((tGL hij (1 : K) : Matrix (Fin m) (Fin m) K) * A *
          (tGL hij (1 : K) : Matrix (Fin m) (Fin m) K)ᵀ)) := fun _ _ _ _ _ _ _ => rfl
  -- the torus `diag(s at i, s⁻¹ at x)`
  have hD9 : ∀ (i y : Fin m) (hyi : y ≠ i) (s : K) (hs : s ≠ 0) A, Aᵀ = -A → ∀ B₁ B₂ : Blk,
      blk σ B₁ B₂ (F (Matrix.diagonal (dd i y s) * A * (Matrix.diagonal (dd i y s))ᵀ)) =
        blk σ B₁ B₂ (F ((diagGL (dd i y s) (dd_ne_zero i y hs) : Matrix (Fin m) (Fin m) K) * A *
          (diagGL (dd i y s) (dd_ne_zero i y hs) : Matrix (Fin m) (Fin m) K)ᵀ)) :=
    fun _ _ _ _ _ _ _ _ _ => rfl
  -- Step 0: the central sign kills the blocks joining `Z` with `E ⊕ E^∨`
  have hneg9 : ∀ A, Aᵀ = -A → ∀ B₁ B₂ : Blk, blk σ B₁ B₂ (F A) =
      blk σ B₁ B₂ (leviM σ (-1 : GL (Fin m) K) * F A * (leviM σ (-1 : GL (Fin m) K))ᵀ) := by
    intro A hA B₁ B₂
    have h := hFlevi (-1) (neg_one_mem_slG hme) A hA
    rw [twist_neg_one, twist_neg_one] at h
    rw [← h]
    congr 2
    simp [Units.val_neg]
  simp only [levi_sandwich] at hneg9
  have hEZ : ∀ A, Aᵀ = -A → blk σ .E .Z (F A) = 0 := fun A hA =>
    mat_eq_zero_of_eq_neg h2 (by have := hneg9 A hA .E .Z; simpa [Units.val_neg] using this)
  have hFZ : ∀ A, Aᵀ = -A → blk σ .F .Z (F A) = 0 := fun A hA =>
    mat_eq_zero_of_eq_neg h2 (by have := hneg9 A hA .F .Z; simpa [Units.val_neg] using this)
  have hZE : ∀ A, Aᵀ = -A → blk σ .Z .E (F A) = 0 := fun A hA =>
    mat_eq_zero_of_eq_neg h2 (by have := hneg9 A hA .Z .E; simpa [Units.val_neg] using this)
  have hZF : ∀ A, Aᵀ = -A → blk σ .Z .F (F A) = 0 := fun A hA =>
    mat_eq_zero_of_eq_neg h2 (by have := hneg9 A hA .Z .F; simpa [Units.val_neg] using this)
  -- Step 1: the block `End_K(Z)`
  have hZZ : ∀ A, Aᵀ = -A → blk σ .Z .Z (F A) = 0 := by
    intro A hA
    ext a b
    have hz := alt_invariant_zero hm3 h2 (fun A => fun a => blk σ .Z .Z (F A) a b)
      (fun A A' hA hA' => by
        funext a
        have h := hadd9 A A' hA hA' .Z .Z
        rw [blk_mk9_ZZ] at h
        exact congrFun (congrFun h a) b)
      (fun g hg A hA => by
        funext a
        have h := hlevi9 g hg A hA .Z .Z
        rw [blk_mk9_ZZ] at h
        exact congrFun (congrFun h a) b) A hA
    exact congrFun hz a
  -- Step 2: the block `E^∨ ⊗ E^∨`
  have hFF : ∀ A, Aᵀ = -A → blk σ .F .F (F A) = 0 := by
    refine alt_hom_FF hm h2 (fun A => blk σ .F .F (F A)) (fun A A' hA hA' => ?_)
      fun i j hij A hA => ?_
    · simpa using hadd9 A A' hA hA' .F .F
    · rw [hT9 i j hij A hA, hlevi9 _ (tGL_mem_slG hij 1) A hA, blk_mk9_FF, twist_tGL_inv,
        twist_tGL_inv, Matrix.transpose_transpose]
  -- Step 3: the blocks `E ⊗ E^∨` and `E^∨ ⊗ E`
  have hEF : ∀ A, Aᵀ = -A → blk σ .E .F (F A) = 0 := by
    refine alt_hom_EF hm h2 hij₀ (fun A => blk σ .E .F (F A)) (fun A A' hA hA' => ?_)
      (fun i j hij A hA => ?_) fun s c hs => ?_
    · have := hadd9 A A' hA hA' .E .F
      simpa [hFF A' hA'] using this
    · rw [hT9 i j hij A hA, hlevi9 _ (tGL_mem_slG hij 1) A hA, blk_mk9_EF, twist_tGL,
        twist_tGL_inv, Matrix.transpose_transpose]
    · have e := hD9 i₀ x hxi s hs _ (smul_altE_transpose c i₀ j₀) .E .F
      rw [hlevi9 _ (dd_mem hxi hs) _ (smul_altE_transpose c i₀ j₀), blk_mk9_EF,
        diagonal_altE, dd_i hxi, dd_other (Ne.symm hij₀) (Ne.symm hxj), mul_one, twist_diagGL,
        twist_diagGL_inv, Matrix.transpose_transpose] at e
      rw [e, Matrix.mul_diagonal, Matrix.diagonal_mul, dd_other (Ne.symm hij₀) (Ne.symm hxj)]
      simp
  have hFE : ∀ A, Aᵀ = -A → blk σ .F .E (F A) = 0 := by
    have h := alt_hom_EF hm h2 hij₀ (fun A => (blk σ .F .E (F A))ᵀ) (fun A A' hA hA' => ?_)
      (fun i j hij A hA => ?_) fun s c hs => ?_
    · intro A hA
      have := h A hA
      rw [← Matrix.transpose_transpose (blk σ .F .E (F A)), this, Matrix.transpose_zero]
    · have := hadd9 A A' hA hA' .F .E
      simp only [hFF A' hA', Matrix.zero_mul, add_zero, blk_mk9_FE] at this
      simp only [this, Matrix.transpose_add]
    · rw [hT9 i j hij A hA, hlevi9 _ (tGL_mem_slG hij 1) A hA, blk_mk9_FE, twist_tGL,
        twist_tGL_inv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    · have e := hD9 i₀ x hxi s hs _ (smul_altE_transpose c i₀ j₀) .F .E
      rw [hlevi9 _ (dd_mem hxi hs) _ (smul_altE_transpose c i₀ j₀), blk_mk9_FE,
        diagonal_altE, dd_i hxi, dd_other (Ne.symm hij₀) (Ne.symm hxj), mul_one, twist_diagGL,
        twist_diagGL_inv] at e
      rw [Matrix.transpose_apply, Matrix.transpose_apply, e, Matrix.diagonal_transpose,
        Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
        dd_other (Ne.symm hij₀) (Ne.symm hxj)]
      simp
  -- Step 4: the block `E ⊗ E`
  obtain ⟨κ, hκφ, hκ⟩ := alt_hom_EE hm h2 hij₀ φ₁ φ₂ (fun A => blk σ .E .E (F A))
    (fun A A' hA hA' => by
      have := hadd9 A A' hA hA' .E .E
      simpa [hFF A' hA', hEF A' hA', hFE A' hA'] using this)
    (fun i j hij A hA => by
      rw [hT9 i j hij A hA, hlevi9 _ (tGL_mem_slG hij 1) A hA, blk_mk9_EE, twist_tGL,
        twist_tGL])
    (fun s c hs => by
      have e := hD9 i₀ j₀ (Ne.symm hij₀) s hs _ (smul_altE_transpose c i₀ j₀) .E .E
      rw [hlevi9 _ (dd_mem (Ne.symm hij₀) hs) _ (smul_altE_transpose c i₀ j₀), blk_mk9_EE,
        diagonal_altE, dd_i (Ne.symm hij₀), dd_x, mul_inv_cancel₀ hs, one_mul, twist_diagGL,
        twist_diagGL] at e
      conv_lhs => rw [e]
      rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
        dd_i (Ne.symm hij₀), dd_x, map_inv₀])
    (fun s c hs => by
      have e := hD9 i₀ x hxi s hs _ (smul_altE_transpose c i₀ j₀) .E .E
      rw [hlevi9 _ (dd_mem hxi hs) _ (smul_altE_transpose c i₀ j₀), blk_mk9_EE,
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

end GroupIso.Classical.P6Orth
