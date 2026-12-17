import GroupIso.ThreeTensor.Alg3.W12Ax.MMaps

/-!
# Weight spaces of `V ⊗ V ⊗ V^*` and root elements on them

The three kinds of weights of the mixed product `V ⊗ V ⊗ V^*` (`cubic:highest-weight-setup`: a dominant
weight involving the three positions is one of the signed partitions, or a natural weight):
`ε_i + ε_j - ε_k` with `i, j, k` distinct (index triples `(i, j, k)`, `(j, i, k)`, `wt_dist_iff`),
`2ε_i - ε_k` (the triple `(i, i, k)` only, `wt_two_iff`), and the natural weight `ε_i` (the
triples `(i, b, b)` and `(b, i, b)`, `wt_eps_iff`). It also gives the action of root elements
in coordinates (`actM_tv_apply`, `actM_tv_single`) and the projection onto a one-dimensional
weight space (`prjM_one`).
-/

namespace GroupIso.W12Ax

open Matrix GroupIso.W11Ax

variable {K : Type*} [Field K] {n : ℕ}

/-! ## The three kinds of weights -/

theorem wtM_xyy (x y : Fin n) : wtM (x, y, y) = wtM (x, x, x) := by
  funext l; simp only [wtM]; ring

theorem wtM_xyx (x y : Fin n) : wtM (x, y, x) = wtM (y, y, y) := by
  funext l; simp only [wtM]; ring

/-- The weight space of `ε_i`: the triples `(i, b, b)` and `(b, i, b)`. -/
theorem wt_eps_iff (i : Fin n) (ι : Idx n) :
    wtM ι = wtM (i, i, i) ↔ (ι.1 = i ∧ ι.2.1 = ι.2.2) ∨ (ι.2.1 = i ∧ ι.1 = ι.2.2) := by
  obtain ⟨x, y, z⟩ := ι
  constructor
  · intro h
    have hx := congrFun h x
    have hy := congrFun h y
    have hz := congrFun h z
    simp only [wtM, indZ] at hx hy hz
    by_cases hzy : z = y
    · subst hzy
      left
      refine ⟨?_, rfl⟩
      by_contra hxi
      simp only [Ne.symm hxi, ite_true, ite_false] at hx
      split_ifs at hx <;> omega
    · by_cases hzx : z = x
      · subst hzx
        right
        refine ⟨?_, rfl⟩
        by_contra hyi
        simp only [Ne.symm hyi, ite_true, ite_false] at hy
        split_ifs at hy
        omega
      · simp only [Ne.symm hzy, Ne.symm hzx, ite_true, ite_false] at hz
        split_ifs at hz <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · simp only at h1 h2
      subst h1 h2
      exact wtM_xyy _ _
    · simp only at h1 h2
      subst h1 h2
      exact wtM_xyx _ _

theorem eps_cases {i : Fin n} {ι : Idx n} (hw : wtM ι = wtM (i, i, i)) :
    (∃ c, ι = (i, c, c)) ∨ ∃ c, ι = (c, i, c) := by
  obtain ⟨x, y, z⟩ := ι
  rcases (wt_eps_iff i _).1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    exact Or.inl ⟨y, by rw [h1, h2]⟩
  · simp only at h1 h2
    exact Or.inr ⟨x, by rw [h1, h2]⟩

/-- The weight space of `2ε_i - ε_k` is the line of `(i, i, k)`. -/
theorem wt_two_iff {i k : Fin n} (hik : i ≠ k) (ι : Idx n) :
    wtM ι = wtM (i, i, k) ↔ ι = (i, i, k) := by
  obtain ⟨x, y, z⟩ := ι
  constructor
  · intro h
    have hx := congrFun h x
    have hy := congrFun h y
    have hz := congrFun h z
    have hk := congrFun h k
    simp only [wtM, indZ] at hx hy hz hk
    simp only [ite_true, hik, ite_false] at hk
    have hzk : z = k := by
      by_contra hzk
      simp only [hzk, ite_false] at hk
      split_ifs at hk <;> omega
    subst hzk
    simp only [Prod.mk.injEq, and_true]
    by_cases hxi : x = i
    · subst hxi
      refine ⟨rfl, ?_⟩
      by_contra hyi
      simp only [Ne.symm hyi, ite_true, ite_false] at hy
      split_ifs at hy <;> omega
    · simp only [Ne.symm hxi, ite_true, ite_false] at hx
      split_ifs at hx <;> omega
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

/-- The weight space of `ε_i + ε_j - ε_k` (`i, j, k` distinct): the triples `(i, j, k)` and
`(j, i, k)`. -/
theorem wt_dist_iff {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ι : Idx n) :
    wtM ι = wtM (i, j, k) ↔ ι = (i, j, k) ∨ ι = (j, i, k) := by
  obtain ⟨x, y, z⟩ := ι
  constructor
  · intro h
    have hx := congrFun h x
    have hy := congrFun h y
    have hk := congrFun h k
    simp only [wtM, indZ] at hx hy hk
    simp only [ite_true, hik, hjk, ite_false] at hk
    have hzk : z = k := by
      by_contra hzk
      simp only [hzk, ite_false] at hk
      split_ifs at hk <;> omega
    subst hzk
    simp only [Prod.mk.injEq, and_true]
    by_cases hxi : x = i
    · subst hxi
      left
      refine ⟨rfl, ?_⟩
      by_contra hyj
      simp only [Ne.symm hyj, ite_true, ite_false] at hy
      split_ifs at hy <;> omega
    · by_cases hxj : x = j
      · subst hxj
        right
        refine ⟨rfl, ?_⟩
        by_contra hyi
        simp only [Ne.symm hyi, ite_true, ite_false] at hy
        split_ifs at hy <;> omega
      · simp only [Ne.symm hxi, Ne.symm hxj, ite_true, ite_false] at hx
        split_ifs at hx <;> omega
  · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
    · rfl
    · funext l; simp only [wtM]; ring

/-- Every index triple is of one of the three kinds. -/
theorem triple_cases (κ : Idx n) :
    (κ.1 ≠ κ.2.1 ∧ κ.1 ≠ κ.2.2 ∧ κ.2.1 ≠ κ.2.2) ∨ (κ.1 = κ.2.1 ∧ κ.1 ≠ κ.2.2) ∨
      ∃ i, wtM κ = wtM (i, i, i) := by
  obtain ⟨x, y, z⟩ := κ
  by_cases hyz : y = z
  · subst hyz; exact Or.inr (Or.inr ⟨x, wtM_xyy x y⟩)
  by_cases hxz : x = z
  · subst hxz; exact Or.inr (Or.inr ⟨y, wtM_xyx x y⟩)
  by_cases hxy : x = y
  · exact Or.inr (Or.inl ⟨hxy, hxz⟩)
  · exact Or.inl ⟨hxy, hxz, hyz⟩

/-! ## One-dimensional weight spaces -/

theorem eq_smul_bv {μ : Fin n → ℤ} {κ : Idx n} (hμ : ∀ ι, wtM ι = μ → ι = κ) {f : Idx n → K}
    (hf : SuppM μ f) : f = f κ • bv κ := by
  funext ι
  simp only [Pi.smul_apply, bv, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [h]
  · exact hf ι fun h' => h (hμ ι h')

theorem prjM_one {μ : Fin n → ℤ} {κ : Idx n} (hκ : wtM κ = μ) (hμ : ∀ ι, wtM ι = μ → ι = κ)
    (f : Idx n → K) : prjM μ f = f κ • bv κ := by
  rw [eq_smul_bv hμ (suppM_prjM μ f), prjM_apply]
  simp [hκ]

theorem smul_bv_mem {M : Submodule K (Idx n → K)} {κ : Idx n} {c : K} (hc : c ≠ 0)
    (h : c • bv κ ∈ M) : bv κ ∈ M := by
  have := M.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-! ## Root elements in coordinates -/

theorem inv_transvection {c a : Fin n} (hca : c ≠ a) (t : K) :
    (transvection c a t)⁻¹ = transvection c a (-t) := by
  apply Matrix.inv_eq_right_inv
  rw [transvection_mul_transvection_same c a hca, add_neg_cancel, transvection_zero]

theorem row_tv (c a x : Fin n) (t : K) (F : Fin n → K) :
    ∑ k, transvection c a t x k * F k = F x + if x = c then t * F a else 0 := by
  simp only [transvection_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  by_cases hx : x = c
  · simp [hx]
  · simp [hx]

theorem col_tv (c a z : Fin n) (t : K) (F : Fin n → K) :
    ∑ k, transvection c a t k z * F k = F z + if z = a then t * F c else 0 := by
  simp only [transvection_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  by_cases hz : z = a
  · subst hz; simp
  · simp [hz]

/-- **The root element `1 + t E_{ca}` in coordinates.** -/
theorem actM_tv_apply {c a : Fin n} (hca : c ≠ a) (t : K) (y : Idx n → K) (i j k : Fin n) :
    actM (transvection c a t) y (i, j, k) =
      ((y (i, j, k) + if k = a then -t * y (i, j, c) else 0) +
        if j = c then t * (y (i, a, k) + if k = a then -t * y (i, a, c) else 0) else 0) +
      if i = c then t * ((y (a, j, k) + if k = a then -t * y (a, j, c) else 0) +
        if j = c then t * (y (a, a, k) + if k = a then -t * y (a, a, c) else 0) else 0) else 0 := by
  rw [actM_apply', inv_transvection hca]
  simp only [col_tv, row_tv]

theorem actM_tv_single {c a : Fin n} (hca : c ≠ a) (t : K) (κ ι : Idx n) :
    actM (transvection c a t) (bv κ) ι =
      transvection c a t ι.1 κ.1 * (transvection c a t ι.2.1 κ.2.1 *
        transvection c a (-t) κ.2.2 ι.2.2) := by
  rw [actM_single, inv_transvection hca]

theorem det_tv {c a : Fin n} (hca : c ≠ a) (t : K) : (transvection c a t).det = 1 :=
  det_transvection_of_ne c a hca t

/-! ## Permutations of basis tensors -/

theorem actM_perm_bv (σ : Equiv.Perm (Fin n)) (κ : Idx n) :
    actM (σ.permMatrix K) (bv κ) = bv (pmap σ⁻¹ κ) := by
  funext ι
  rw [actM_perm]
  simp only [bv, pmap]
  congr 1
  apply propext
  obtain ⟨a, b, c⟩ := κ
  obtain ⟨x, y, z⟩ := ι
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; simp
  · rintro ⟨rfl, rfl, rfl⟩; simp

end GroupIso.W12Ax
