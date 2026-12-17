import GroupIso.MatrixGroup.LC.CentBasic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Commutator

/-!
# The centraliser of a classical group: `Ω`

The case `Ω_a(K, Q) = [O(Q), O(Q)]` of `GroupIso.MatrixGroup.LCLink.classical_centralizer_scalar`
(`matrix:local-structural-input-its-construction`, `thm:large-component`): a matrix commuting with every element of `Ω`, for a quadratic
form `Q(x) = xᵀ Q x` with nondegenerate polar form `β(x, y) = xᵀ (Q + Qᵀ) y` (`pol`) and a totally
singular subspace `U` of dimension at least `4`, is scalar. Nothing here depends on the
characteristic.

* The Siegel transformation `S(u, v) : x ↦ x + β(v, x) u - β(u, x) v` (`sieg`), for singular
  orthogonal `u`, `v`, lies in `O(Q)` (`siegGL_mem`).
* `sieg_mem_omega`: if moreover `w` is singular and orthogonal to `u` and `v`, and
  `β(u, x) = β(v, x) = 0`, `β(w, x) = 1` for some `x`, then `S(u, v)` is the commutator of
  `S(u, f)` and `S(w, v)` with the singular vector `f = x - Q(x) w`, so it lies in `Ω`.
* `omega_eig`: every singular `v` is an eigenvector of a matrix `C` commuting with `Ω`. Take
  `u, w ∈ U ∩ v^⊥` with `w, u, v` independent. Then `C` commutes with `S(v, u)` and `S(v, w)`,
  hence preserves their images `K v + K u` and `K v + K w`, whose intersection is `K v`.
* Every singular `v ∉ U` has a nonzero `u ∈ U ∩ v^⊥`, so `u + v` is singular; and the singular
  vectors span `K^a` (if `β(z, u₀) ≠ 0` for some `u₀ ∈ U`, then `z + t u₀` is singular for some
  `t`). So `scalar_of_eig` applies (`omega_scalar`).

All proved.
-/

namespace GroupIso.MatrixGroup.LCCent

open Matrix Module
open scoped commutatorElement

variable {K : Type*} [Field K] {a : ℕ}

/-! ### Quadratic forms -/

section Quad

/-- The polar form `β(x, y) = xᵀ (Q + Qᵀ) y`. -/
def pol (Q : Matrix (Fin a) (Fin a) K) (x y : Fin a → K) : K := x ⬝ᵥ (Q + Qᵀ) *ᵥ y

variable {Q : Matrix (Fin a) (Fin a) K}

@[simp] theorem pol_add_left (x y z : Fin a → K) : pol Q (x + y) z = pol Q x z + pol Q y z := by
  simp [pol, add_dotProduct]

@[simp] theorem pol_add_right (x y z : Fin a → K) : pol Q x (y + z) = pol Q x y + pol Q x z := by
  simp [pol, mulVec_add, dotProduct_add]

@[simp] theorem pol_sub_left (x y z : Fin a → K) : pol Q (x - y) z = pol Q x z - pol Q y z := by
  simp [pol, sub_dotProduct]

@[simp] theorem pol_sub_right (x y z : Fin a → K) : pol Q x (y - z) = pol Q x y - pol Q x z := by
  simp [pol, mulVec_sub, dotProduct_sub]

@[simp] theorem pol_smul_left (c : K) (x y : Fin a → K) : pol Q (c • x) y = c * pol Q x y := by
  simp [pol, smul_dotProduct]

@[simp] theorem pol_smul_right (c : K) (x y : Fin a → K) : pol Q x (c • y) = c * pol Q x y := by
  simp [pol, mulVec_smul, dotProduct_smul]

@[simp] theorem pol_neg_left (x y : Fin a → K) : pol Q (-x) y = -pol Q x y := by
  simp [pol, neg_dotProduct]

@[simp] theorem pol_neg_right (x y : Fin a → K) : pol Q x (-y) = -pol Q x y := by
  simp [pol, mulVec_neg, dotProduct_neg]

theorem pol_eq_dotL (x y : Fin a → K) : pol Q x y = dotL (x ᵥ* (Q + Qᵀ)) y := by
  rw [pol, dotL_apply, dotProduct_mulVec]

theorem pol_comm (x y : Fin a → K) : pol Q y x = pol Q x y := by
  simp only [pol, add_mulVec, dotProduct_add]
  rw [dotProduct_mulVec y Q x, dotProduct_comm (y ᵥ* Q), ← mulVec_transpose,
    dotProduct_mulVec x Q y, dotProduct_comm (x ᵥ* Q) y, ← mulVec_transpose]
  ring

theorem quad_add (x y : Fin a → K) :
    quadForm Q (x + y) = quadForm Q x + quadForm Q y + pol Q x y := by
  simp only [quadForm, pol, add_mulVec, mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_mulVec y Q x, dotProduct_comm (y ᵥ* Q), ← mulVec_transpose]
  ring

theorem quad_smul (c : K) (x : Fin a → K) : quadForm Q (c • x) = c * c * quadForm Q x := by
  simp only [quadForm, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem quad_neg (x : Fin a → K) : quadForm Q (-x) = quadForm Q x := by
  simp [quadForm, mulVec_neg]

theorem pol_self (x : Fin a → K) : pol Q x x = 2 * quadForm Q x := by
  have := quad_add (Q := Q) x x
  rw [← two_smul K x, quad_smul] at this
  linear_combination -this

theorem quad_sub (x y : Fin a → K) :
    quadForm Q (x - y) = quadForm Q x + quadForm Q y - pol Q x y := by
  rw [sub_eq_add_neg, quad_add, quad_neg, ← neg_one_smul K y, pol_smul_right]
  ring

/-- On a totally singular subspace the polar form vanishes. -/
theorem pol_eq_zero_of_ts {W : Submodule K (Fin a → K)} (hW : ∀ x ∈ W, quadForm Q x = 0)
    {x y : Fin a → K} (hx : x ∈ W) (hy : y ∈ W) : pol Q x y = 0 := by
  have := quad_add (Q := Q) x y
  rw [hW _ (W.add_mem hx hy), hW x hx, hW y hy] at this
  linear_combination -this

end Quad

/-! ### Siegel transformations -/

section Siegel

variable (Q : Matrix (Fin a) (Fin a) K)

/-- The Siegel transformation `x ↦ x + β(v, x) u - β(u, x) v`. -/
def sieg (u v : Fin a → K) : Matrix (Fin a) (Fin a) K :=
  1 + vecMulVec u (v ᵥ* (Q + Qᵀ)) - vecMulVec v (u ᵥ* (Q + Qᵀ))

variable {Q}

theorem sieg_mulVec (u v x : Fin a → K) :
    sieg Q u v *ᵥ x = x + pol Q v x • u - pol Q u x • v := by
  rw [sieg, sub_mulVec, add_mulVec, one_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, op_smul_eq_smul, ← dotProduct_mulVec, ← dotProduct_mulVec]
  rfl

theorem mat_ext_mulVec {M N : Matrix (Fin a) (Fin a) K} (h : ∀ x, M *ᵥ x = N *ᵥ x) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext h)

theorem sieg_quad {u v : Fin a → K} (hu : quadForm Q u = 0) (hv : quadForm Q v = 0)
    (huv : pol Q u v = 0) (x : Fin a → K) : quadForm Q (sieg Q u v *ᵥ x) = quadForm Q x := by
  rw [sieg_mulVec, quad_sub, quad_add, quad_smul, quad_smul, hu, hv]
  simp only [pol_add_left, pol_smul_left, pol_smul_right, pol_comm x u, pol_comm x v, huv]
  ring

theorem sieg_mul_sieg_neg {u v : Fin a → K} (hu : quadForm Q u = 0) (hv : quadForm Q v = 0)
    (huv : pol Q u v = 0) : sieg Q u v * sieg Q u (-v) = 1 := by
  refine mat_ext_mulVec fun x => ?_
  have hvu : pol Q v u = 0 := by rw [pol_comm, huv]
  have huu : pol Q u u = 0 := by rw [pol_self, hu, mul_zero]
  have hvv : pol Q v v = 0 := by rw [pol_self, hv, mul_zero]
  rw [← mulVec_mulVec, sieg_mulVec, sieg_mulVec, one_mulVec]
  simp only [pol_add_right, pol_sub_right, pol_smul_right, pol_neg_left, pol_neg_right, hvu, huu,
    hvv, huv]
  module

theorem sieg_neg_mul_sieg {u v : Fin a → K} (hu : quadForm Q u = 0) (hv : quadForm Q v = 0)
    (huv : pol Q u v = 0) : sieg Q u (-v) * sieg Q u v = 1 := by
  have h := sieg_mul_sieg_neg (Q := Q) (u := u) (v := -v) hu (by rw [quad_neg, hv])
    (by rw [pol_neg_right, huv, neg_zero])
  rwa [neg_neg] at h

/-- The Siegel transformation as an element of `GL(a, K)`. -/
def siegGL {u v : Fin a → K} (hu : quadForm Q u = 0) (hv : quadForm Q v = 0)
    (huv : pol Q u v = 0) : GL (Fin a) K :=
  ⟨sieg Q u v, sieg Q u (-v), sieg_mul_sieg_neg hu hv huv, sieg_neg_mul_sieg hu hv huv⟩

theorem siegGL_val {u v : Fin a → K} (hu : quadForm Q u = 0) (hv : quadForm Q v = 0)
    (huv : pol Q u v = 0) :
    ((siegGL hu hv huv : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) = sieg Q u v := rfl

theorem siegGL_mem {u v : Fin a → K} (hu : quadForm Q u = 0) (hv : quadForm Q v = 0)
    (huv : pol Q u v = 0) : siegGL hu hv huv ∈ orthSub Q :=
  fun x => sieg_quad hu hv huv x

/-- **The commutator identity** `S(u, f) S(w, v) = S(u, v) S(w, v) S(u, f)` for `u, v, w`
pairwise orthogonal, `u`, `v` singular, `β(u, f) = β(v, f) = 0` and `β(w, f) = 1`. -/
theorem sieg_comm {u v w f : Fin a → K} (huu : pol Q u u = 0) (hvv : pol Q v v = 0)
    (huv : pol Q u v = 0) (huw : pol Q u w = 0) (hvw : pol Q v w = 0) (huf : pol Q u f = 0)
    (hvf : pol Q v f = 0) (hwf : pol Q w f = 1) :
    sieg Q u f * sieg Q w v = sieg Q u v * sieg Q w v * sieg Q u f := by
  have hvu : pol Q v u = 0 := by rw [pol_comm, huv]
  have hwu : pol Q w u = 0 := by rw [pol_comm, huw]
  have hfv : pol Q f v = 0 := by rw [pol_comm, hvf]
  have hfw : pol Q f w = 1 := by rw [pol_comm, hwf]
  refine mat_ext_mulVec fun x => ?_
  simp only [← mulVec_mulVec, sieg_mulVec, pol_add_right, pol_sub_right, pol_smul_right,
    huu, hvv, huv, huw, hvw, huf, hvf, hwf, hvu, hwu, hfv, hfw]
  module

/-- **Siegel transformations lie in `Ω = [O(Q), O(Q)]`**: for singular, pairwise orthogonal
`u`, `v`, `w` and a vector `x` with `β(u, x) = β(v, x) = 0`, `β(w, x) = 1`. -/
theorem sieg_mem_omega {u v w x : Fin a → K} (hu : quadForm Q u = 0) (hv : quadForm Q v = 0)
    (hw : quadForm Q w = 0) (huv : pol Q u v = 0) (huw : pol Q u w = 0) (hvw : pol Q v w = 0)
    (hux : pol Q u x = 0) (hvx : pol Q v x = 0) (hwx : pol Q w x = 1) :
    siegGL hu hv huv ∈ ⁅orthSub Q, orthSub Q⁆ := by
  set f := x - quadForm Q x • w with hf_def
  have hww : pol Q w w = 0 := by rw [pol_self, hw, mul_zero]
  have hf : quadForm Q f = 0 := by
    rw [hf_def, quad_sub, quad_smul, hw, pol_smul_right, pol_comm, hwx]
    ring
  have huf : pol Q u f = 0 := by
    rw [hf_def, pol_sub_right, pol_smul_right, hux, huw]; ring
  have hvf : pol Q v f = 0 := by
    rw [hf_def, pol_sub_right, pol_smul_right, hvx, hvw]; ring
  have hwf : pol Q w f = 1 := by
    rw [hf_def, pol_sub_right, pol_smul_right, hwx, hww]; ring
  have hwv : pol Q w v = 0 := by rw [pol_comm, hvw]
  let L := siegGL hu hf huf
  let X := siegGL hw hv hwv
  have hL : L ∈ orthSub Q := siegGL_mem _ _ _
  have hX : X ∈ orthSub Q := siegGL_mem _ _ _
  have hLX : L * X = siegGL hu hv huv * X * L := Units.ext (sieg_comm
    (by rw [pol_self, hu, mul_zero]) (by rw [pol_self, hv, mul_zero]) huv huw hvw huf hvf hwf)
  have hcomm : ⁅L, X⁆ = siegGL hu hv huv := by
    rw [commutatorElement_def, hLX]
    group
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator hL hX

end Siegel

/-! ### The case `Ω` -/

section Omega

variable {Q : Matrix (Fin a) (Fin a) K}

/-- **Singular vectors are eigenvectors** of a matrix commuting with `Ω`, when there is a totally
singular subspace of dimension at least `4`. -/
theorem omega_eig (hQu : IsUnit (Q + Qᵀ).det) {U : Submodule K (Fin a → K)}
    (hU : 4 ≤ finrank K U) (hUs : ∀ x ∈ U, quadForm Q x = 0) {C : Matrix (Fin a) (Fin a) K}
    (hC : ∀ g ∈ ⁅orthSub Q, orthSub Q⁆, (g : Matrix (Fin a) (Fin a) K) * C = C * g)
    {v : Fin a → K} (hv : quadForm Q v = 0) : ∃ μ : K, C *ᵥ v = μ • v := by
  by_cases hv0 : v = 0
  · exact ⟨0, by simp [hv0]⟩
  have hW := finrank_inf_ker U (v ᵥ* (Q + Qᵀ))
  obtain ⟨u, hu, w, hw, hind⟩ :=
    exists_indep_three (W := U ⊓ LinearMap.ker (dotL (v ᵥ* (Q + Qᵀ)))) (by omega) hv0
  obtain ⟨huU, huk⟩ := Submodule.mem_inf.1 hu
  obtain ⟨hwU, hwk⟩ := Submodule.mem_inf.1 hw
  have hvu : pol Q v u = 0 := by rw [pol_eq_dotL]; exact huk
  have hvw : pol Q v w = 0 := by rw [pol_eq_dotL]; exact hwk
  have huw : pol Q u w = 0 := pol_eq_zero_of_ts hUs huU hwU
  have hwu : pol Q w u = 0 := by rw [pol_comm, huw]
  obtain ⟨x₁, hx₁⟩ := dual_vec hQu hind ![1, 0, 0]
  obtain ⟨x₂, hx₂⟩ := dual_vec hQu hind ![0, 1, 0]
  have hwx₁ : pol Q w x₁ = 1 := hx₁ 0
  have hux₁ : pol Q u x₁ = 0 := hx₁ 1
  have hvx₁ : pol Q v x₁ = 0 := hx₁ 2
  have hwx₂ : pol Q w x₂ = 0 := hx₂ 0
  have hux₂ : pol Q u x₂ = 1 := hx₂ 1
  have hvx₂ : pol Q v x₂ = 0 := hx₂ 2
  have hS₁ := hC _ (sieg_mem_omega hv (hUs u huU) (hUs w hwU) hvu hvw huw hvx₁ hux₁ hwx₁)
  have hS₂ := hC _ (sieg_mem_omega hv (hUs w hwU) (hUs u huU) hvw hvu hwu hvx₂ hwx₂ hux₂)
  rw [siegGL_val] at hS₁ hS₂
  -- `C` preserves the images `K v + K u` and `K v + K w` of `S(v, u) - 1` and `S(v, w) - 1`
  have himage : ∀ {y z : Fin a → K}, (sieg Q v y * C = C * sieg Q v y) → pol Q v z = 0 →
      pol Q y z = 1 → C *ᵥ v = pol Q y (C *ᵥ z) • v - pol Q v (C *ᵥ z) • y := by
    intro y z hS hvz hyz
    have h1 : v = sieg Q v y *ᵥ z - z := by
      rw [sieg_mulVec, hvz, hyz, one_smul, zero_smul, sub_zero]; abel
    have h2 : C *ᵥ (sieg Q v y *ᵥ z) = sieg Q v y *ᵥ (C *ᵥ z) := by
      rw [mulVec_mulVec, mulVec_mulVec, hS]
    rw [h1, mulVec_sub, h2, sieg_mulVec]
    rw [← h1]
    abel
  have e₁ := himage hS₁ hvx₂ hux₂
  have e₂ := himage hS₂ hvx₁ hwx₁
  -- `K v + K u` meets `K v + K w` in `K v`
  have hzero := Fintype.linearIndependent_iff.1 hind
    ![pol Q v (C *ᵥ x₁), -pol Q v (C *ᵥ x₂), pol Q u (C *ᵥ x₂) - pol Q w (C *ᵥ x₁)] (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [neg_smul, sub_smul]
      have := e₁.symm.trans e₂
      rw [← sub_eq_zero] at this
      rw [← this]
      abel) 1
  have hβ : pol Q v (C *ᵥ x₂) = 0 := by simpa using hzero
  exact ⟨pol Q u (C *ᵥ x₂), by rw [e₁, hβ, zero_smul, sub_zero]⟩

/-- **`Ω`**: a matrix commuting with `Ω_a(K, Q) = [O(Q), O(Q)]`, for a quadratic form with
nondegenerate polar form and a totally singular subspace of dimension at least `4`, is scalar. -/
theorem omega_scalar (hQu : IsUnit (Q + Qᵀ).det) {U : Submodule K (Fin a → K)}
    (hU : 4 ≤ finrank K U) (hUs : ∀ x ∈ U, quadForm Q x = 0) {T : Subgroup (GL (Fin a) K)}
    (hT : T = ⁅orthSub Q, orthSub Q⁆) {C : Matrix (Fin a) (Fin a) K}
    (hC : ∀ g ∈ T, (g : Matrix (Fin a) (Fin a) K) * C = C * g) :
    ∃ c : K, C = c • (1 : Matrix (Fin a) (Fin a) K) := by
  subst hT
  obtain ⟨u₀, hu₀, hu₀0⟩ := exists_ne_zero_of_finrank (W := U) (by omega)
  refine scalar_of_eig (fun v => quadForm Q v = 0) (fun v hv => omega_eig hQu hU hUs hC hv) U
    hUs hu₀ hu₀0 ?_ ?_
  · -- singular vectors outside `U` have singular neighbours `u + v`, `u ∈ U`
    intro v hv _
    have := finrank_inf_ker U (v ᵥ* (Q + Qᵀ))
    obtain ⟨u, hu, hu0⟩ :=
      exists_ne_zero_of_finrank (W := U ⊓ LinearMap.ker (dotL (v ᵥ* (Q + Qᵀ)))) (by omega)
    obtain ⟨huU, huk⟩ := Submodule.mem_inf.1 hu
    have hvu : pol Q v u = 0 := by rw [pol_eq_dotL]; exact huk
    refine ⟨u, huU, hu0, ?_⟩
    show quadForm Q (u + v) = 0
    rw [quad_add, hUs u huU, hv, pol_comm, hvu]
    ring
  · -- the singular vectors span
    intro x
    set S := Submodule.span K {v | quadForm Q v = 0}
    have hUS : ∀ u ∈ U, u ∈ S := fun u hu => Submodule.subset_span (hUs u hu)
    have hz : ∀ z, pol Q z u₀ ≠ 0 → z ∈ S := by
      intro z hz
      set t := -quadForm Q z / pol Q z u₀
      have hsing : quadForm Q (z + t • u₀) = 0 := by
        rw [quad_add, quad_smul, hUs u₀ hu₀, pol_smul_right]
        simp only [t]
        field_simp
        ring
      have h1 : z + t • u₀ ∈ S := Submodule.subset_span hsing
      have h2 : t • u₀ ∈ S := hUS _ (U.smul_mem t hu₀)
      simpa using S.sub_mem h1 h2
    obtain ⟨j, hj⟩ := exists_dot_ne_zero hQu hu₀0
    have hy : pol Q (Pi.single j 1) u₀ ≠ 0 := by
      rw [pol, single_dotProduct, one_mul]
      exact hj
    by_cases hx : pol Q x u₀ = 0
    · have h1 : x + Pi.single j 1 ∈ S := hz _ (by rw [pol_add_left, hx, zero_add]; exact hy)
      simpa using S.sub_mem h1 (hz _ hy)
    · exact hz x hx

end Omega

end GroupIso.MatrixGroup.LCCent
