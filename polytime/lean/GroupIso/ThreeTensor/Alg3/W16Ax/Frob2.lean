import GroupIso.ThreeTensor.Alg3.W16Ax.Pos2
import GroupIso.ThreeTensor.Alg3.W11Ax.Witness

/-!
# The map `Γ³V → V^{[1]} ⊗ V` in characteristic two

For a tensor `f` symmetric in its first two positions and any matrix `h` over a field with
`2 = 0`, the coefficients `f(i, i, j)` transform by `h^{[1]} ⊗ h`, where `h^{[1]}` squares the
entries (`phi2_act`): the quadratic form `u ↦ Σ u_a u_b G(a, b)` of a symmetric bilinear form is
additive when `2 = 0`. So `f ↦ (f(i, i, j))_{i, j}` maps the invariant tensors `Γ³V` to
`V^{[1]} ⊗ V`, with kernel the symmetric tensors vanishing on repeated letters (`Lam2`). This is
the two-position module `L(3ω₁) = V^{[1]} ⊗ V` of Steinberg's tensor-product theorem in
`cubic:binary-pure-powers`, here as an explicit quotient of `Γ³V`. The file also gives coordinates for
`V ⊗ V` (`basis2`).
-/

namespace GroupIso.W16Ax

open GroupIso.W11Ax Matrix
open scoped TensorProduct Kronecker

variable {K : Type} [Field K] {n : ℕ}

/-- The bilinear form of `G`. -/
def bi (G : Fin n → Fin n → K) (u v : Fin n → K) : K := ∑ a, u a * ∑ b, v b * G a b

theorem bi_sq_add (h2 : (2 : K) = 0) {G : Fin n → Fin n → K} (hG : ∀ a b, G b a = G a b)
    (u v : Fin n → K) : bi G (u + v) (u + v) = bi G u u + bi G v v := by
  have hs : bi G v u = bi G u v := by
    simp only [bi, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hG]; ring
  have e : bi G (u + v) (u + v) = bi G u u + bi G v v + bi G u v + bi G v u := by
    simp only [bi, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [e, hs]
  linear_combination bi G u v * h2

theorem bi_single (G : Fin n → Fin n → K) (k : Fin n) (x : K) :
    bi G (Pi.single k x) (Pi.single k x) = x ^ 2 * G k k := by
  simp only [bi, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

theorem bi_sq_sum (h2 : (2 : K) = 0) {G : Fin n → Fin n → K} (hG : ∀ a b, G b a = G a b)
    (u : Fin n → K) : bi G u u = ∑ k, u k ^ 2 * G k k := by
  classical
  have key : ∀ s : Finset (Fin n), bi G (∑ k ∈ s, Pi.single k (u k))
      (∑ k ∈ s, Pi.single k (u k)) = ∑ k ∈ s, u k ^ 2 * G k k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [bi]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, bi_sq_add h2 hG, ih, bi_single]
  have := key Finset.univ
  rwa [Finset.univ_sum_single] at this

/-- `f ↦ (f(i, i, j))_{i, j}`. -/
def phi2 : (Idx n → K) →ₗ[K] (Fin n × Fin n → K) where
  toFun f ι := f (ι.1, ι.1, ι.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem phi2_apply (f : Idx n → K) (i j : Fin n) : phi2 f (i, j) = f (i, i, j) := rfl

/-- **`(f(i, i, j))` transforms by `h^{[1]} ⊗ h`** (`2 = 0`, `f` symmetric in its first two
positions). -/
theorem phi2_act (h2 : (2 : K) = 0) {f : Idx n → K} (hf : ∀ a b c, f (b, a, c) = f (a, b, c))
    (h : Matrix (Fin n) (Fin n) K) :
    phi2 (act h f) = (h.map (· ^ 2) ⊗ₖ h) *ᵥ phi2 f := by
  funext ⟨i, j⟩
  rw [phi2_apply, act_apply]
  have hG : ∀ a b, (∑ c, h j c * f (b, a, c)) = ∑ c, h j c * f (a, b, c) := fun a b => by
    simp only [hf]
  have := bi_sq_sum h2 (G := fun a b => ∑ c, h j c * f (a, b, c)) hG (h i)
  simp only [bi] at this
  simp only
  rw [this]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.map_apply,
    phi2_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The tensor basis `e_i ⊗ e_j` of `V ⊗ V`. -/
noncomputable def basis2 (n : ℕ) (K : Type) [Field K] :
    Module.Basis (Fin n × Fin n) K ((Fin n → K) ⊗[K] (Fin n → K)) :=
  (Pi.basisFun K (Fin n)).tensorProduct (Pi.basisFun K (Fin n))

theorem basis2_equivariant (A B : Matrix (Fin n) (Fin n) K) (x : (Fin n → K) ⊗[K] (Fin n → K)) :
    (basis2 n K).equivFun (TensorProduct.map (Matrix.mulVecLin A) (Matrix.mulVecLin B) x) =
      (A ⊗ₖ B) *ᵥ (basis2 n K).equivFun x := by
  have hm : ∀ M : Matrix (Fin n) (Fin n) K, LinearMap.toMatrix (Pi.basisFun K (Fin n))
      (Pi.basisFun K (Fin n)) (Matrix.mulVecLin M) = M := fun M => by
    rw [LinearMap.toMatrix_eq_toMatrix']
    exact LinearMap.toMatrix'_toLin' M
  have hT : LinearMap.toMatrix (basis2 n K) (basis2 n K)
      (TensorProduct.map (Matrix.mulVecLin A) (Matrix.mulVecLin B)) = A ⊗ₖ B := by
    rw [basis2, TensorProduct.toMatrix_map, hm, hm]
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    ← LinearMap.toMatrix_mulVec_repr (basis2 n K) (basis2 n K), hT]

end GroupIso.W16Ax
