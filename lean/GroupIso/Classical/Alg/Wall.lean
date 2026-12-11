import GroupIso.Classical.Basic
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.FieldTheory.Finite.Basic

/-!
# The Wall form in a basis of columns, and Euler's criterion

The spinor norm of `family:classical-characters` is computed in the proof
(`family:classical-characters`) "as the determinant modulo squares of the Wall form on `im(I - g)`
([Taylor92, Thm 11.32 and the definition preceding Thm 11.50]); this uses Gaussian elimination and
a square test". This file gives the two facts behind that computation.

* **The Wall form** `χ_g(u, v) = b_Q(x, v)`, `u = (I - g) x`, is a well-defined bilinear form on
  `W = im(I - g)` for `g ∈ O(Q)` (`wallForm`). Its Gram determinant in any basis has the same
  square class (`isSquare_det_toMatrix₂_iff`). In the basis of the columns `(I - g) e_j`, `j ∈ J`,
  with the preimages `e_j`, the Gram matrix is the submatrix `(B (I - g))_{J × J}` of the product
  of the polar Gram matrix `B` with `I - g` (`isSquare_wallDet_iff`). So `wallDet`, defined with
  a chosen basis and chosen preimages, has the square class of an explicit matrix determinant.
* **Euler's criterion** for `F_q`, `q = p^f` odd: `a ≠ 0` is a square iff
  `a^{(q-1)/2} = 1`, and `(q - 1)/2 = ((p - 1)/2) (1 + p + … + p^{f-1})`
  (`card_div_two_eq`), so the power is computed with `O(p f)` multiplications.
-/

namespace GroupIso.Classical.Alg

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-! ### The polar form -/

/-- The polar form of the quadratic form `v ↦ vᵀ M v` has Gram matrix `M + Mᵀ`. -/
theorem polar_toQuadraticMap_matrix (M : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    QuadraticMap.polar (LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' K M)) x y =
      x ⬝ᵥ ((M + Mᵀ) *ᵥ y) := by
  rw [LinearMap.BilinMap.polar_toQuadraticMap, Matrix.toLinearMap₂'_apply',
    Matrix.toLinearMap₂'_apply', add_mulVec, dotProduct_add, mulVec_transpose,
    dotProduct_comm x (y ᵥ* M), ← dotProduct_mulVec]

/-- An isometry preserves the polar form. -/
theorem polar_isometry {Q : QuadraticForm K (Fin n → K)} {g : GL (Fin n) K} (hg : g ∈ oG Q)
    (x y : Fin n → K) :
    QuadraticMap.polar Q ((g : Matrix (Fin n) (Fin n) K) *ᵥ x)
      ((g : Matrix (Fin n) (Fin n) K) *ᵥ y) = QuadraticMap.polar Q x y := by
  simp only [QuadraticMap.polar, ← mulVec_add, hg _]

/-- The image `W = im(I - g)`. -/
abbrev wallSpace (g : GL (Fin n) K) : Submodule K (Fin n → K) :=
  LinearMap.range (Matrix.toLin' (1 - (g : Matrix (Fin n) (Fin n) K)))

/-- For `g ∈ O(Q)` and `x` fixed by `g`, `b_Q(x, ·)` vanishes on `im(I - g)`. -/
theorem polar_fixed_wall {Q : QuadraticForm K (Fin n → K)} {g : GL (Fin n) K} (hg : g ∈ oG Q)
    {x : Fin n → K} (hx : (1 - (g : Matrix (Fin n) (Fin n) K)) *ᵥ x = 0) {v : Fin n → K}
    (hv : v ∈ wallSpace g) : QuadraticMap.polar Q x v = 0 := by
  obtain ⟨y, rfl⟩ := hv
  have hy : (1 - (g : Matrix (Fin n) (Fin n) K)) *ᵥ y = y - (g : Matrix (Fin n) (Fin n) K) *ᵥ y := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hx' : (g : Matrix (Fin n) (Fin n) K) *ᵥ x = x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hx
    exact hx.symm
  rw [Matrix.toLin'_apply, hy, QuadraticMap.polar_sub_right]
  conv_lhs => rw [← polar_isometry hg x y, hx']
  exact sub_self _

/-- The Wall form is independent of the preimage. -/
theorem polar_wall_congr {Q : QuadraticForm K (Fin n → K)} {g : GL (Fin n) K} (hg : g ∈ oG Q)
    {x x' : Fin n → K}
    (hx : (1 - (g : Matrix (Fin n) (Fin n) K)) *ᵥ x = (1 - (g : Matrix (Fin n) (Fin n) K)) *ᵥ x')
    {v : Fin n → K} (hv : v ∈ wallSpace g) :
    QuadraticMap.polar Q x v = QuadraticMap.polar Q x' v := by
  have h := polar_fixed_wall hg (x := x - x') (by rw [mulVec_sub, hx, sub_self]) hv
  rwa [QuadraticMap.polar_sub_left, sub_eq_zero] at h

theorem wallPre_spec (g : GL (Fin n) K) (u : wallSpace g) :
    (1 - (g : Matrix (Fin n) (Fin n) K)) *ᵥ wallPre g u = u := by
  have := Classical.choose_spec u.2
  rwa [Matrix.toLin'_apply] at this

/-- The Wall form `χ_g(u, v) = b_Q(x, v)`, `u = (I - g) x`, on `im(I - g)`, for `g ∈ O(Q)`. -/
noncomputable def wallForm {Q : QuadraticForm K (Fin n → K)} {g : GL (Fin n) K} (hg : g ∈ oG Q) :
    LinearMap.BilinForm K (wallSpace g) :=
  LinearMap.mk₂ K (fun u v => QuadraticMap.polar Q (wallPre g u) v)
    (fun u u' v => by
      rw [← QuadraticMap.polar_add_left]
      exact polar_wall_congr hg (by rw [mulVec_add, wallPre_spec, wallPre_spec, wallPre_spec,
        Submodule.coe_add]) v.2)
    (fun c u v => by
      rw [← QuadraticMap.polar_smul_left]
      exact polar_wall_congr hg (by rw [mulVec_smul, wallPre_spec, wallPre_spec,
        Submodule.coe_smul]) v.2)
    (fun u v v' => by rw [Submodule.coe_add, QuadraticMap.polar_add_right])
    (fun c u v => by rw [Submodule.coe_smul, QuadraticMap.polar_smul_right, smul_eq_mul])

theorem wallForm_apply {Q : QuadraticForm K (Fin n → K)} {g : GL (Fin n) K} (hg : g ∈ oG Q)
    (u v : wallSpace g) : wallForm hg u v = QuadraticMap.polar Q (wallPre g u) v := rfl

/-! ### Square classes of Gram determinants -/

theorem isSquare_mul_self_mul_iff {d x : K} (hd : d ≠ 0) : IsSquare (d * x * d) ↔ IsSquare x := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / d, ?_⟩
    field_simp
    linear_combination hr
  · rintro ⟨r, rfl⟩
    exact ⟨d * r, by ring⟩

/-- The square class of the Gram determinant does not depend on the basis. -/
theorem isSquare_det_toMatrix₂_iff {W : Type*} [AddCommGroup W] [Module K W] {s : ℕ}
    (χ : LinearMap.BilinForm K W) (b c : Module.Basis (Fin s) K W) :
    IsSquare (LinearMap.toMatrix₂ b b χ).det ↔ IsSquare (LinearMap.toMatrix₂ c c χ).det := by
  rw [← LinearMap.toMatrix₂_mul_basis_toMatrix b b c c χ, det_mul, det_mul, det_transpose]
  have hd : (b.toMatrix c).det ≠ 0 := by
    have h := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip c)
    rw [det_mul, det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  exact (isSquare_mul_self_mul_iff hd).symm

/-- **The spinor norm in a basis of columns.** Let `g ∈ O(Q)` and let the polar form of `Q` have
Gram matrix `B`. If the columns `(I - g) e_{J k}`, `k < r`, form a basis of `im(I - g)`, then
`wallDet Q g` has the square class of `det ((B (I - g))_{J k, J l})`. -/
theorem isSquare_wallDet_iff [Fintype K] {Q : QuadraticForm K (Fin n → K)} {g : GL (Fin n) K}
    (hg : g ∈ oG Q) (B : Matrix (Fin n) (Fin n) K)
    (hB : ∀ x y, QuadraticMap.polar Q x y = x ⬝ᵥ (B *ᵥ y)) {r : ℕ} (J : Fin r → Fin n)
    (hli : LinearIndependent K fun k => (1 - (g : Matrix (Fin n) (Fin n) K)).col (J k))
    (hsp : Submodule.span K (Set.range fun k => (1 - (g : Matrix (Fin n) (Fin n) K)).col (J k)) =
      wallSpace g) :
    IsSquare (wallDet Q g) ↔
      IsSquare (Matrix.of fun k l : Fin r =>
        (B * (1 - (g : Matrix (Fin n) (Fin n) K))) (J k) (J l)).det := by
  classical
  set C := 1 - (g : Matrix (Fin n) (Fin n) K) with hC
  have hmem : ∀ k, C.col (J k) ∈ wallSpace g := fun k =>
    ⟨Pi.single (J k) 1, by rw [Matrix.toLin'_apply, mulVec_single_one]⟩
  let v : Fin r → wallSpace g := fun k => ⟨C.col (J k), hmem k⟩
  have hv : (wallSpace g).subtype ∘ v = fun k => C.col (J k) := rfl
  have hli' : LinearIndependent K v := LinearIndependent.of_comp (wallSpace g).subtype (by
    rw [hv]; exact hli)
  have hsp' : ⊤ ≤ Submodule.span K (Set.range v) := by
    have h : (Submodule.span K (Set.range v)).map (wallSpace g).subtype =
        (⊤ : Submodule K (wallSpace g)).map (wallSpace g).subtype := by
      rw [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp, hv, hsp]
    exact (Submodule.map_injective_of_injective (wallSpace g).injective_subtype h).ge
  set c := Module.Basis.mk hli' hsp'
  have hrs : r = Module.finrank K (wallSpace g) := by
    rw [Module.finrank_eq_card_basis c, Fintype.card_fin]
  set b := Module.finBasis K (wallSpace g)
  have hwall : wallDet Q g = (LinearMap.toMatrix₂ b b (wallForm hg)).det := by
    simp only [wallDet]
    congr 1
    ext i j
    rw [LinearMap.toMatrix₂_apply]
    rfl
  rw [hwall, isSquare_det_toMatrix₂_iff (wallForm hg) b (c.reindex (finCongr hrs))]
  have hre : LinearMap.toMatrix₂ (c.reindex (finCongr hrs)) (c.reindex (finCongr hrs))
      (wallForm hg) = (LinearMap.toMatrix₂ c c (wallForm hg)).submatrix (finCongr hrs).symm
        (finCongr hrs).symm := by
    ext i j
    simp [LinearMap.toMatrix₂_apply, Module.Basis.reindex_apply]
  rw [hre, det_submatrix_equiv_self]
  have hmat : LinearMap.toMatrix₂ c c (wallForm hg) = Matrix.of fun k l : Fin r =>
      (B * C) (J k) (J l) := by
    ext k l
    rw [LinearMap.toMatrix₂_apply, wallForm_apply, Module.Basis.mk_apply, Module.Basis.mk_apply, of_apply]
    rw [polar_wall_congr hg (x' := Pi.single (J k) 1) (by rw [wallPre_spec, mulVec_single_one])
      (hmem l), hB, single_dotProduct, one_mul]
    rw [show C.col (J l) = C *ᵥ Pi.single (J l) 1 from (mulVec_single_one _ _).symm,
      mulVec_mulVec, mulVec_single_one]
    rfl
  rw [hmat]

/-! ### Euler's criterion -/

/-- `(q - 1)/2 = ((p - 1)/2) (1 + p + … + p^{f-1})` for odd `p`, `q = p^f`. -/
theorem card_div_two_eq {p : ℕ} (hp : Odd p) (f : ℕ) :
    p ^ f / 2 = p / 2 * ∑ k ∈ Finset.range f, p ^ k := by
  obtain ⟨m, rfl⟩ := hp
  have key : ∀ f, 2 * m * ∑ k ∈ Finset.range f, (2 * m + 1) ^ k + 1 = (2 * m + 1) ^ f := by
    intro f
    induction f with
    | zero => simp
    | succ f ih => rw [Finset.sum_range_succ, pow_succ, ← ih]; ring
  rw [← key f, show (2 * m + 1) / 2 = m by omega]
  set S := ∑ k ∈ Finset.range f, (2 * m + 1) ^ k
  rw [show 2 * m * S + 1 = 1 + 2 * (m * S) by ring, Nat.add_mul_div_left _ _ (by norm_num)]
  simp

end GroupIso.Classical.Alg
