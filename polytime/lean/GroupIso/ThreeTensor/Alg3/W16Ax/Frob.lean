import GroupIso.ThreeTensor.Alg3.W16Ax.Pos

/-!
# The diagonal of an invariant tensor in characteristic three

For an invariant tensor `f ∈ Γ³V` (in coordinates, `Gam3`) and any matrix `h` over a field with
`3 = 0`, `(h ⊗ h ⊗ h) f` has diagonal `h^{[1]} · diag f`, where `h^{[1]}` cubes the entries
(`diag_act`). So the diagonal is a map `Γ³V → V^{[1]}` of modules, with kernel the invariant tensors
with zero diagonal (`GamP3`, `W16Ax/Pos.lean`); this is the quotient `Γ³V / L(ω₁+ω₂) ≅ V^{[1]}` of
`cubic:ternary-pure-powers` ("For `p = 3`, `L(3ω₁) = V^{[1]}` is already on the lower-degree list"). The
proof: the cubic form `u ↦ f(u, u, u)` of a symmetric trilinear form is additive when `3 = 0`.
-/

namespace GroupIso.W16Ax

open GroupIso.W11Ax Matrix

variable {K : Type} [Field K] {n : ℕ}

/-- The trilinear form of `f`: `T(u, v, w) = Σ u_a v_b w_c f(a, b, c)`. -/
def tri (f : Idx n → K) (u v w : Fin n → K) : K :=
  ∑ a, u a * ∑ b, v b * ∑ c, w c * f (a, b, c)

theorem tri_add1 (f : Idx n → K) (u u' v w : Fin n → K) :
    tri f (u + u') v w = tri f u v w + tri f u' v w := by
  simp only [tri, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem tri_add2 (f : Idx n → K) (u v v' w : Fin n → K) :
    tri f u (v + v') w = tri f u v w + tri f u v' w := by
  simp only [tri, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem tri_add3 (f : Idx n → K) (u v w w' : Fin n → K) :
    tri f u v (w + w') = tri f u v w + tri f u v w' := by
  simp only [tri, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem tri_sw23 {f : Idx n → K} (hf : f ∈ Gam3) (u v w : Fin n → K) :
    tri f u v w = tri f u w v := by
  have h1 := (mem_Gam3.1 hf).1
  simp only [tri]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [h1 a b c]
  ring

theorem tri_sw12 {f : Idx n → K} (hf : f ∈ Gam3) (u v w : Fin n → K) :
    tri f u v w = tri f v u w := by
  have h1 := (mem_Gam3.1 hf).1
  have h2 := (mem_Gam3.1 hf).2
  simp only [tri, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => ?_
  -- `f (a, b, c) = f (b, a, c)`
  have e : f (a, b, c) = f (b, a, c) := by
    rw [← h2 b a c, h1 c a b, h2 a b c]
  rw [e]
  ring

/-- **The cubic form of a symmetric trilinear form is additive in characteristic three.** -/
theorem tri_cube_add (h3 : (3 : K) = 0) {f : Idx n → K} (hf : f ∈ Gam3) (u v : Fin n → K) :
    tri f (u + v) (u + v) (u + v) = tri f u u u + tri f v v v := by
  simp only [tri_add1, tri_add2, tri_add3]
  have e1 : tri f u v u = tri f u u v := tri_sw23 hf u v u
  have e2 : tri f v u u = tri f u u v := by rw [tri_sw12 hf, e1]
  have e3 : tri f v u v = tri f u v v := by rw [tri_sw12 hf]
  have e4 : tri f v v u = tri f u v v := by rw [tri_sw23 hf, e3]
  rw [e1, e2, e3, e4]
  linear_combination (tri f u u v + tri f u v v) * h3

theorem tri_single (f : Idx n → K) (k : Fin n) (x : K) :
    tri f (Pi.single k x) (Pi.single k x) (Pi.single k x) = x ^ 3 * f (k, k, k) := by
  simp only [tri, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

theorem tri_cube_sum (h3 : (3 : K) = 0) {f : Idx n → K} (hf : f ∈ Gam3) (u : Fin n → K) :
    tri f u u u = ∑ k, u k ^ 3 * f (k, k, k) := by
  classical
  have key : ∀ s : Finset (Fin n), tri f (∑ k ∈ s, Pi.single k (u k))
      (∑ k ∈ s, Pi.single k (u k)) (∑ k ∈ s, Pi.single k (u k)) =
        ∑ k ∈ s, u k ^ 3 * f (k, k, k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [tri]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, tri_cube_add h3 hf, ih, tri_single]
  have := key Finset.univ
  rwa [Finset.univ_sum_single] at this

/-- The diagonal `f ↦ (f(i, i, i))_i`. -/
def diag3 : (Idx n → K) →ₗ[K] (Fin n → K) where
  toFun f i := f (i, i, i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem diag3_apply (f : Idx n → K) (i : Fin n) : diag3 f i = f (i, i, i) := rfl

/-- **The diagonal of an invariant tensor is equivariant into `V^{[1]}`** (`3 = 0`): for every
matrix `h`, `diag((h ⊗ h ⊗ h) f) = h^{[1]} · diag f` with `h^{[1]}` the entrywise cube. -/
theorem diag3_act (h3 : (3 : K) = 0) {f : Idx n → K} (hf : f ∈ Gam3)
    (h : Matrix (Fin n) (Fin n) K) : diag3 (act h f) = h.map (· ^ 3) *ᵥ diag3 f := by
  funext i
  rw [diag3_apply, act_apply]
  have := tri_cube_sum h3 hf (h i)
  simp only [tri] at this
  rw [this]
  simp [mulVec, dotProduct]

/-- An invariant tensor with zero diagonal lies in `GamP3`. -/
theorem diag3_ker {f : Idx n → K} (hf : f ∈ Gam3) (h0 : diag3 f = 0) : f ∈ GamP3 :=
  symZero_le_gamP3 hf fun i => congrFun h0 i

end GroupIso.W16Ax
