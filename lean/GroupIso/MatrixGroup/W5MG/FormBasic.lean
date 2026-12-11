import GroupIso.MatrixGroup.LC.LinkCore

/-!
# Invariant forms of classical groups: common tools

Tools for `GroupIso.MatrixGroup.LC.classical_form` (`matrix:local-structural-input-its-construction`: the invariant bilinear,
Hermitian and quadratic forms of a classical group in natural coordinates are found by linear
equations on the generator matrices, and are unique up to scalars).

* `formStab s X`: the matrices `g` with `(g^s)ᵀ X g = X` (`g^s` the entrywise image under the ring
  homomorphism `s`); a subgroup of `GL(a, K)`. For `s = id` these preserve the bilinear form
  `X`, for an involution `s = σ` the `σ`-sesquilinear form `X`.
* `form_unique`: a form invariant under a group with scalar centraliser is a multiple of an
  invariant nondegenerate form of the same kind (`B₀⁻¹ X` commutes with the group).
* `sl_form_zero`: `SL_a(K)`, `a ≥ 3`, preserves no nonzero bilinear or sesquilinear form
  (elementary transvections).
* `polar_inv`: an isometry of a quadratic form `xᵀ A x` preserves its polar form `A + Aᵀ`.
* `zero_of_semi_eig`: a matrix `N` with `N v ∈ K σ(v)` for every vector `v` of a spanning set `P`
  (with a subspace `U ⊆ P` of dimension at least `2` and neighbours `u + v ∈ P`, `u ∈ U`), for an
  involution `σ ≠ 1`, is zero. This is the semilinear analogue of `LCCent.scalar_of_eig`.
* `semi_eig_of`: if `σ(t) N = N t` for a transvection `t = 1 + v φᵀ`, then `N v ∈ K σ(v)`.

All proved.
-/

namespace GroupIso.W5MG

open Matrix Module GroupIso.MatrixGroup GroupIso.MatrixGroup.LCCent

variable {K : Type*} [Field K] {a : ℕ}

/-! ### The stabiliser of a form -/

/-- The matrices `g` with `(g^s)ᵀ X g = X`. -/
def formStab (s : K →+* K) (X : Matrix (Fin a) (Fin a) K) : Subgroup (GL (Fin a) K) where
  carrier := {g | ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * X * g = X}
  one_mem' := by
    show ((1 : Matrix (Fin a) (Fin a) K).map s)ᵀ * X * 1 = X
    rw [Matrix.map_one s (map_zero s) (map_one s), transpose_one, Matrix.one_mul, Matrix.mul_one]
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.map_mul, transpose_mul] at hg hh ⊢
    calc ((h : Matrix (Fin a) (Fin a) K).map s)ᵀ * ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * X *
          ((g : Matrix (Fin a) (Fin a) K) * h) =
        ((h : Matrix (Fin a) (Fin a) K).map s)ᵀ *
          (((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * X * g) * h := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [hg, hh]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have e1 : ((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map s *
        (g : Matrix (Fin a) (Fin a) K).map s = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.map_one s (map_zero s) (map_one s)]
    have e1' : ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ *
        (((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map s)ᵀ = 1 := by
      rw [← transpose_mul, e1, transpose_one]
    have e2 : (g : Matrix (Fin a) (Fin a) K) * ((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) =
        1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have e3 : (((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map s)ᵀ *
        ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ = 1 := by
      rw [← transpose_mul]
      have : (g : Matrix (Fin a) (Fin a) K).map s *
          ((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map s = 1 := by
        rw [← Matrix.map_mul, e2, Matrix.map_one s (map_zero s) (map_one s)]
      rw [this, transpose_one]
    have _ := e1'
    calc (((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map s)ᵀ * X *
          ((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) =
        (((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map s)ᵀ *
          (((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * X * g) *
          ((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) := by rw [hg]
      _ = ((((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map s)ᵀ *
          ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ) * X *
          ((g : Matrix (Fin a) (Fin a) K) *
            ((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [e3, e2, Matrix.one_mul, Matrix.mul_one]

theorem mem_formStab {s : K →+* K} {X : Matrix (Fin a) (Fin a) K} {g : GL (Fin a) K} :
    g ∈ formStab s X ↔ ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * X * g = X := Iff.rfl

theorem map_id_mat (M : Matrix (Fin a) (Fin a) K) : M.map (RingHom.id K) = M := by
  ext i j; rfl

theorem isUnit_det_map_transpose (s : K →+* K) (g : GL (Fin a) K) :
    IsUnit (((g : Matrix (Fin a) (Fin a) K).map s)ᵀ).det := by
  rw [det_transpose]
  have h := RingHom.map_det s (g : Matrix (Fin a) (Fin a) K)
  rw [RingHom.mapMatrix_apply] at h
  rw [← h]
  exact (Matrix.isUnits_det_units g).map s

/-- Cancel an invertible left factor. -/
theorem cancel_left {L M M' : Matrix (Fin a) (Fin a) K} (hL : IsUnit L.det)
    (h : L * M = L * M') : M = M' := by
  have := congrArg (fun Z => L⁻¹ * Z) h
  simpa only [← Matrix.mul_assoc, nonsing_inv_mul L hL, Matrix.one_mul] using this

/-- **Uniqueness of invariant forms.** If the centraliser of `T` consists of scalars, every
`T`-invariant `s`-form is a multiple of a nondegenerate one. -/
theorem form_unique {T : Subgroup (GL (Fin a) K)} (s : K →+* K)
    {B₀ X : Matrix (Fin a) (Fin a) K} (hB₀ : IsUnit B₀.det) (h₀ : T ≤ formStab s B₀)
    (hX : T ≤ formStab s X)
    (hcent : ∀ C : Matrix (Fin a) (Fin a) K,
      (∀ g ∈ T, (g : Matrix (Fin a) (Fin a) K) * C = C * g) →
        ∃ c : K, C = c • (1 : Matrix (Fin a) (Fin a) K)) :
    ∃ c : K, X = c • B₀ := by
  have hBB : B₀ * B₀⁻¹ = 1 := mul_nonsing_inv B₀ hB₀
  obtain ⟨c, hc⟩ := hcent (B₀⁻¹ * X) fun g hg => by
    have h1 : ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * B₀ * g = B₀ := h₀ hg
    have h2 : ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * X * g = X := hX hg
    refine cancel_left (L := ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * B₀)
      (by rw [det_mul]; exact (isUnit_det_map_transpose s g).mul hB₀) ?_
    calc ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * B₀ * ((g : Matrix (Fin a) (Fin a) K) *
          (B₀⁻¹ * X)) = (((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * B₀ * g) * B₀⁻¹ * X := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [h1, hBB, Matrix.one_mul]
      _ = ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * (B₀ * B₀⁻¹) * X * g := by
          rw [hBB, Matrix.mul_one, h2]
      _ = ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * B₀ * (B₀⁻¹ * X * g) := by
          simp only [Matrix.mul_assoc]
  refine ⟨c, ?_⟩
  calc X = B₀ * (B₀⁻¹ * X) := by rw [← Matrix.mul_assoc, hBB, Matrix.one_mul]
    _ = c • B₀ := by rw [hc, Matrix.mul_smul, Matrix.mul_one]

/-! ### `SL` preserves no form -/

theorem single_dot_mulVec_single (M : Matrix (Fin a) (Fin a) K) (i j : Fin a) :
    Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single j 1 = M i j := by
  simp [single_dotProduct]

theorem map_transv_single (s : K →+* K) {i j : Fin a} :
    (1 + vecMulVec (Pi.single i (1 : K)) (Pi.single j 1)).map s =
      1 + vecMulVec (Pi.single i (1 : K)) (Pi.single j 1) := by
  ext k l
  simp only [Matrix.map_apply, Matrix.add_apply, vecMulVec_apply, Matrix.one_apply, Pi.single_apply]
  split_ifs <;> simp

/-- **`SL_a(K)`, `a ≥ 3`, preserves no nonzero bilinear or sesquilinear form**: the elementary
transvection `x ↦ x + x_j e_i` maps `e_j` to `e_j + e_i` and fixes `e_l`, `l ≠ j`, so
`X_{il} = 0` for every `j ∉ {i, l}`. -/
theorem sl_form_zero (s : K →+* K) (ha : 3 ≤ a) {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1})
    {X : Matrix (Fin a) (Fin a) K} (hX : T ≤ formStab s X) : X = 0 := by
  classical
  ext i l
  obtain ⟨j, hji, hjl⟩ : ∃ j : Fin a, j ≠ i ∧ j ≠ l := by
    have hcard : ({i, l} : Finset (Fin a)).card < (Finset.univ : Finset (Fin a)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_two).trans_lt (by omega)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact ⟨j, hj.1, hj.2⟩
  have hvv : (Pi.single j (1 : K) : Fin a → K) ⬝ᵥ Pi.single i 1 = 0 := by
    rw [single_dotProduct, one_mul, Pi.single_eq_of_ne hji]
  have hmem : transv (Pi.single i 1) (Pi.single j 1) hvv ∈ T := by
    rw [← SetLike.mem_coe, hT]
    exact det_transv hvv
  have h := mem_formStab.1 (hX hmem)
  rw [transv_val, map_transv_single] at h
  have h2 := congrArg (fun M => Pi.single j (1 : K) ⬝ᵥ M *ᵥ Pi.single l 1) h
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, transv_mulVec,
    transv_mulVec, single_dotProduct, single_dotProduct, one_mul, one_mul,
    Pi.single_eq_same, Pi.single_eq_of_ne hjl, zero_smul, add_zero, one_smul, add_dotProduct,
    single_dot_mulVec_single, single_dot_mulVec_single] at h2
  rw [Matrix.zero_apply]
  linear_combination h2

/-! ### Polar forms -/

/-- An isometry of the quadratic form `xᵀ A x` preserves its polar form `A + Aᵀ`. -/
theorem polar_inv {A : Matrix (Fin a) (Fin a) K} {g : Matrix (Fin a) (Fin a) K}
    (h : ∀ x, quadForm A (g *ᵥ x) = quadForm A x) : gᵀ * (A + Aᵀ) * g = A + Aᵀ := by
  refine mat_eq_of_dot fun x y => ?_
  have h1 := quad_add (Q := A) (g *ᵥ x) (g *ᵥ y)
  rw [← mulVec_add, h, h, h, quad_add] at h1
  have h2 : pol A (g *ᵥ x) (g *ᵥ y) = pol A x y := by linear_combination -h1
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact h2

theorem polar_mem {A : Matrix (Fin a) (Fin a) K} {g : GL (Fin a) K}
    (h : ∀ x, quadForm A ((g : Matrix (Fin a) (Fin a) K) *ᵥ x) = quadForm A x) :
    g ∈ formStab (RingHom.id K) (A + Aᵀ) := by
  rw [mem_formStab, map_id_mat]
  exact polar_inv h

/-! ### Semilinear eigenvectors -/

section Semi

variable {s : K →+* K} (hss : ∀ c, s (s c) = c)
include hss

theorem cv_ne_zero {u : Fin a → K} (hu : u ≠ 0) : cv s u ≠ 0 := fun h =>
  hu (by rw [← cv_cv hss u, h, cv_zero])

theorem cv_not_mem {u w : Fin a → K} (hw : w ∉ Submodule.span K {u}) :
    cv s w ∉ Submodule.span K {cv s u} := by
  intro h
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h
  refine hw (Submodule.mem_span_singleton.2 ⟨s t, ?_⟩)
  have := congrArg (cv s) ht
  rwa [cv_smul, cv_cv hss, cv_cv hss] at this

/-- Two independent semilinear eigenvectors with a semilinear eigenvector sum have the same
eigenvalue. -/
theorem semi_eig_eq {N : Matrix (Fin a) (Fin a) K} {u w : Fin a → K} (hu : u ≠ 0)
    (hw : w ∉ Submodule.span K {u}) {α β γ : K} (h1 : N *ᵥ u = α • cv s u)
    (h2 : N *ᵥ w = β • cv s w) (h3 : N *ᵥ (u + w) = γ • cv s (u + w)) : β = α ∧ γ = α := by
  rw [mulVec_add, h1, h2, cv_add] at h3
  have h4 : (α - γ) • cv s u + (β - γ) • cv s w = 0 := by
    rw [sub_smul, sub_smul, smul_add] at *
    rw [← sub_eq_zero] at h3
    rw [← h3]
    abel
  obtain ⟨h5, h6⟩ := pair_indep (cv_ne_zero hss hu) (cv_not_mem hss hw) h4
  exact ⟨by linear_combination h6 - h5, by linear_combination -h5⟩

/-- **A matrix with enough semilinear eigenvectors is zero** (for an involution `σ ≠ 1`). Let `P`
be a spanning set of vectors with `N v ∈ K σ(v)`, containing a subspace `U` of dimension at least
`2`, such that every `v ∈ P \ U` has some `u ∈ U \ {0}` with `u + v ∈ P`. Then `N = 0`. -/
theorem zero_of_semi_eig (hs : ∃ c, s c ≠ c) {N : Matrix (Fin a) (Fin a) K}
    (P : (Fin a → K) → Prop) (hP : ∀ v, P v → ∃ μ : K, N *ᵥ v = μ • cv s v)
    (U : Submodule K (Fin a → K)) (hU : 2 ≤ finrank K U) (hUP : ∀ u ∈ U, P u)
    (hadj : ∀ v, P v → v ∉ U → ∃ u ∈ U, u ≠ 0 ∧ P (u + v))
    (hspan : ∀ x, x ∈ Submodule.span K {v | P v}) : N = 0 := by
  obtain ⟨l, hl⟩ := hs
  have hl0 : l ≠ 0 := by rintro rfl; exact hl (map_zero s)
  -- `N` vanishes on `U`
  have hNU : ∀ u ∈ U, N *ᵥ u = 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · simp [hu0]
    obtain ⟨w, hwU, hw⟩ : ∃ w ∈ U, w ∉ Submodule.span K {u} := by
      by_contra h
      push Not at h
      have hle : U ≤ Submodule.span K {u} := h
      have := Submodule.finrank_mono hle
      rw [finrank_span_singleton hu0] at this
      omega
    have hlu0 : l • u ≠ 0 := smul_ne_zero hl0 hu0
    have hw' : w ∉ Submodule.span K {l • u} := by
      rwa [Submodule.span_singleton_smul_eq (IsUnit.mk0 l hl0)]
    obtain ⟨α, hα⟩ := hP u (hUP u hu)
    obtain ⟨α', hα'⟩ := hP (l • u) (hUP _ (U.smul_mem l hu))
    obtain ⟨β, hβ⟩ := hP w (hUP w hwU)
    obtain ⟨γ, hγ⟩ := hP (u + w) (hUP _ (U.add_mem hu hwU))
    obtain ⟨γ', hγ'⟩ := hP (l • u + w) (hUP _ (U.add_mem (U.smul_mem l hu) hwU))
    have e1 := (semi_eig_eq hss hu0 hw hα hβ hγ).1
    have e2 := (semi_eig_eq hss hlu0 hw' hα' hβ hγ').1
    have e3 : (l * α - α' * s l) • cv s u = 0 := by
      have : N *ᵥ (l • u) = l • (α • cv s u) := by rw [mulVec_smul, hα]
      rw [hα', cv_smul] at this
      rw [sub_smul, mul_smul, mul_smul, ← this, sub_self]
    have hα0 : α = 0 := by
      have h4 := (smul_eq_zero.1 e3).resolve_right (cv_ne_zero hss hu0)
      rw [← e2, e1] at h4
      have h5 : (l - s l) * α = 0 := by linear_combination h4
      exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 (Ne.symm hl))
    rw [hα, hα0, zero_smul]
  -- `N` vanishes on `P`
  have hNP : ∀ v, P v → N *ᵥ v = 0 := by
    intro v hv
    by_cases hvU : v ∈ U
    · exact hNU v hvU
    obtain ⟨u, hu, hu0, huv⟩ := hadj v hv hvU
    have hvu : v ∉ Submodule.span K {u} := fun h =>
      hvU ((Submodule.span_singleton_le_iff_mem u U).2 hu h)
    obtain ⟨μ, hμ⟩ := hP v hv
    obtain ⟨ν, hν⟩ := hP (u + v) huv
    have h0 : N *ᵥ u = (0 : K) • cv s u := by rw [hNU u hu, zero_smul]
    have := semi_eig_eq hss hu0 hvu h0 hμ hν
    rw [hμ, this.1, zero_smul]
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, zero_mulVec]
  have hx := hspan x
  induction hx using Submodule.span_induction with
  | mem y hy => exact hNP y hy
  | zero => simp
  | add y z _ _ hy hz => rw [mulVec_add, hy, hz, add_zero]
  | smul t y _ hy => rw [mulVec_smul, hy, smul_zero]

end Semi

theorem map_transv (s : K →+* K) (v φ : Fin a → K) :
    (1 + vecMulVec v φ).map s = 1 + vecMulVec (cv s v) (cv s φ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, vecMulVec_apply, Matrix.one_apply, cv]
  split_ifs <;> simp

/-- If `σ(t) N = N t` for a transvection `t = 1 + v φᵀ`, `φ ≠ 0`, then `N v ∈ K σ(v)`. -/
theorem semi_eig_of (s : K →+* K) {N : Matrix (Fin a) (Fin a) K} {v φ : Fin a → K} (hφ : φ ≠ 0)
    (h : (1 + vecMulVec v φ).map s * N = N * (1 + vecMulVec v φ)) :
    ∃ μ : K, N *ᵥ v = μ • cv s v := by
  rw [map_transv, add_mul, mul_add, one_mul, mul_one] at h
  have h' : vecMulVec (cv s v) (cv s φ) * N = N * vecMulVec v φ := add_left_cancel h
  rw [vecMulVec_mul, mul_vecMulVec] at h'
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hφ
  have hj' : φ j ≠ 0 := hj
  refine ⟨(cv s φ ᵥ* N) j / φ j, funext fun i => ?_⟩
  have := congrFun (congrFun h' i) j
  simp only [vecMulVec_apply] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj']
  linear_combination -this

end GroupIso.W5MG
