import GroupIso.ThreeTensor.Alg3.W11Ax.Generate

/-!
# The mixed product `V ⊗ V ⊗ V^*` of `SL_n(K)` in coordinates

Coordinates for the mixed product `V ⊗ V ⊗ V^*` of the natural module `V = K^n` of `SL_n(K)`:
functions on index triples `Idx n`, with `h` acting by `h ⊗ₖ h ⊗ₖ h^{-t}` (`actM`). The weight of
the basis tensor `e_i ⊗ e_j ⊗ e_k^*` for the diagonal torus is `ε_i + ε_j - ε_k` (`wtM`, with
integer values). As for the pure cube (`W11Ax/Torus.lean`), the diagonal torus of `SL_n(K)`
separates these weights when `|K| ≥ 5`, so `SL_n(K)`-invariant subspaces are sums of weight spaces
(`prjM_mem`; `cubic:highest-weight-setup`, `cubic:detection`, the weights of the mixed product). The file
also computes the action of root elements (`actM_transvection`), permutation matrices
(`actM_perm`) and basis tensors (`act3_single`).

Part of the proof of the mixed type-`A` product in characteristic `p > 3`
(`GroupIso.W12Ax.cubic_witness_linear_mixed`), `cubic:highest-weight-setup` (the list `(**)`) and
`cubic:mixed-powers`.
-/

namespace GroupIso.W12Ax

open Matrix GroupIso.W11Ax
open scoped Kronecker

variable {K : Type*} [Field K] {n : ℕ}

/-! ## Three matrices on the coordinates -/

/-- The action of three matrices `A ⊗ₖ B ⊗ₖ C` on functions on index triples. -/
noncomputable def act3 (A B C : Matrix (Fin n) (Fin n) K) : (Idx n → K) →ₗ[K] (Idx n → K) :=
  Matrix.mulVecLin (A ⊗ₖ (B ⊗ₖ C))

theorem act3_apply (A B C : Matrix (Fin n) (Fin n) K) (f : Idx n → K) (ι : Idx n) :
    act3 A B C f ι = ∑ k₁, A ι.1 k₁ * ∑ k₂, B ι.2.1 k₂ * ∑ k₃, C ι.2.2 k₃ * f (k₁, k₂, k₃) := by
  simp only [act3, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Finset.mul_sum, mul_assoc]

/-- The basis tensor at `κ`. -/
def bv (κ : Idx n) : Idx n → K := fun ι => if ι = κ then 1 else 0

theorem act3_single (A B C : Matrix (Fin n) (Fin n) K) (κ ι : Idx n) :
    act3 A B C (bv κ) ι = A ι.1 κ.1 * (B ι.2.1 κ.2.1 * C ι.2.2 κ.2.2) := by
  obtain ⟨a, b, c⟩ := κ
  rw [act3_apply]
  simp only [bv, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single c (fun x _ hx => by simp [hx]) (by simp)]
  simp

/-- **The mixed action** `h ⊗ₖ h ⊗ₖ h^{-t}` on `V ⊗ V ⊗ V^*`. -/
noncomputable def actM (h : Matrix (Fin n) (Fin n) K) : (Idx n → K) →ₗ[K] (Idx n → K) :=
  act3 h h (h⁻¹)ᵀ

theorem actM_mul (g h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) :
    actM (g * h) f = actM g (actM h f) := by
  simp only [actM, act3, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_inv_rev,
    Matrix.transpose_mul, Matrix.mul_kronecker_mul]

theorem actM_one (f : Idx n → K) : actM (1 : Matrix (Fin n) (Fin n) K) f = f := by
  simp [actM, act3]

/-- A subspace of the mixed product invariant under `SL_n(K)`. -/
def SLInvM (M : Submodule K (Idx n → K)) : Prop :=
  ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 → ∀ f ∈ M, actM h f ∈ M

/-! ## Weights -/

/-- The indicator `[i = l]`, with integer values. -/
def indZ (i l : Fin n) : ℤ := if i = l then 1 else 0

/-- The weight `ε_i + ε_j - ε_k` of the index triple `(i, j, k)`. -/
def wtM (ι : Idx n) (l : Fin n) : ℤ := indZ ι.1 l + indZ ι.2.1 l - indZ ι.2.2 l

theorem wtM_bounds (ι : Idx n) (l : Fin n) : -1 ≤ wtM ι l ∧ wtM ι l ≤ 2 := by
  unfold wtM indZ; split_ifs <;> omega

/-- The projection onto the weight space of weight `μ`. -/
def prjM (μ : Fin n → ℤ) : (Idx n → K) →ₗ[K] (Idx n → K) where
  toFun f ι := if wtM ι = μ then f ι else 0
  map_add' f g := by ext ι; split_ifs <;> simp_all
  map_smul' c f := by ext ι; split_ifs <;> simp_all

theorem prjM_apply (μ : Fin n → ℤ) (f : Idx n → K) (ι : Idx n) :
    prjM μ f ι = if wtM ι = μ then f ι else 0 := rfl

/-- `f` is supported on the weight space of weight `μ`. -/
def SuppM (μ : Fin n → ℤ) (f : Idx n → K) : Prop := ∀ ι, wtM ι ≠ μ → f ι = 0

theorem suppM_prjM (μ : Fin n → ℤ) (f : Idx n → K) : SuppM μ (prjM μ f) := fun ι h => by
  simp [prjM_apply, h]

theorem prjM_of_suppM {μ : Fin n → ℤ} {f : Idx n → K} (h : SuppM μ f) : prjM μ f = f := by
  ext ι
  rw [prjM_apply]
  split_ifs with h'
  · rfl
  · exact (h ι h').symm

/-- The weight decomposition `f = Σ_μ prjM μ f`. -/
theorem sum_prjM (f : Idx n → K) :
    ∑ μ ∈ Finset.univ.image (wtM (n := n)), prjM μ f = f := by
  ext ι
  rw [Finset.sum_apply]
  simp only [prjM_apply]
  rw [Finset.sum_ite_eq (Finset.univ.image wtM) (wtM ι)]
  simp

/-- A multiple of `d ≥ 4` that is a difference of two numbers in `[-1, 2]` is zero. -/
theorem eq_of_dvd_small' {d x y : ℤ} (hd : 4 ≤ d) (hx : -1 ≤ x) (hx3 : x ≤ 2) (hy : -1 ≤ y)
    (hy3 : y ≤ 2) (h : d ∣ x - y) : x = y := by
  have := eq_of_dvd_small (x := x + 1) (y := y + 1) hd (by omega) (by omega) (by omega)
    (by omega) (by simpa using h)
  omega

/-! ## Root elements, permutations and the torus -/

theorem inv_transvection_transpose {c a : Fin n} (hca : c ≠ a) (t : K) :
    ((transvection c a t)⁻¹)ᵀ = transvection a c (-t) := by
  have h1 : transvection c a t * transvection c a (-t) = 1 := by
    rw [transvection_mul_transvection_same c a hca, add_neg_cancel, transvection_zero]
  rw [Matrix.inv_eq_right_inv h1]
  simp [transvection]

/-- The root element `1 + t E_{ca}` acts by `(1 + t E_{ca}) ⊗ (1 + t E_{ca}) ⊗ (1 - t E_{ac})`. -/
theorem actM_transvection {c a : Fin n} (hca : c ≠ a) (t : K) :
    actM (transvection c a t) = act3 (transvection c a t) (transvection c a t)
      (transvection a c (-t)) := by
  rw [actM, inv_transvection_transpose hca]

theorem transvection_apply (c a x y : Fin n) (t : K) :
    transvection c a t x y = (if x = y then 1 else 0) + (if x = c ∧ y = a then t else 0) := by
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  congr 1
  simp only [eq_comm (a := c), eq_comm (a := a)]

theorem inv_permMatrix_transpose (σ : Equiv.Perm (Fin n)) :
    ((σ.permMatrix K)⁻¹)ᵀ = σ.permMatrix K := by
  have h1 : σ.permMatrix K * σ⁻¹.permMatrix K = 1 := by
    rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  rw [Matrix.inv_eq_right_inv h1, transpose_permMatrix, inv_inv]

theorem actM_perm (σ : Equiv.Perm (Fin n)) (f : Idx n → K) (ι : Idx n) :
    actM (σ.permMatrix K) f ι = f (pmap σ ι) := by
  rw [actM, inv_permMatrix_transpose, act3_apply]
  simp only [row_perm]
  rfl

theorem actM_det_perm {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = 1) :
    (σ.permMatrix K).det = 1 := det_permMatrix_even hσ

section Finite

variable [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
theorem dg_mul_dg (a b : Fin n) (t : Kˣ) : dg a b t * dg b a t = 1 := by
  simp only [dg, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext l
  by_cases ha : l = a <;> by_cases hb : l = b
  · subst ha; subst hb; simp
  · subst ha; simp [hb]
  · subst hb; simp [ha]
  · simp [ha, hb]

omit [Fintype K] [DecidableEq K] in
theorem actM_dg (a b : Fin n) (t : Kˣ) (f : Idx n → K) (ι : Idx n) :
    actM (dg a b t) f ι = (t : K) ^ (ind ι.1 a + ind ι.2.1 a + ind ι.2.2 b) *
      ((t⁻¹ : Kˣ) : K) ^ (ind ι.1 b + ind ι.2.1 b + ind ι.2.2 a) * f ι := by
  rw [actM, Matrix.inv_eq_right_inv (dg_mul_dg a b t), act3_apply]
  have hT : (dg b a t)ᵀ = dg b a t := by simp [dg]
  rw [hT]
  simp only [dg, W11Ax.row_diagonal, ite_pow_ind, pow_add]
  ring

omit [Fintype K] [DecidableEq K] in
theorem ind_cast (i l : Fin n) : ((ind i l : ℕ) : ℤ) = indZ i l := by
  unfold ind indZ; split_ifs <;> simp

variable {M : Submodule K (Idx n → K)}

/-- The torus filter `w_a - w_b ≡ m (mod q - 1)` preserves invariant subspaces. -/
theorem filtM_mem (hM : SLInvM M) {a b : Fin n} (m : ℕ) {f : Idx n → K} (hf : f ∈ M) :
    (fun ι => if ((Fintype.card K : ℤ) - 1 ∣ wtM ι a - wtM ι b - m) then f ι else 0) ∈ M := by
  have e : (fun ι => if ((Fintype.card K : ℤ) - 1 ∣ wtM ι a - wtM ι b - m) then f ι else 0) =
      -∑ t : Kˣ, (((t⁻¹ : Kˣ) : K) ^ m) • actM (dg a b t) f := by
    ext ι
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, actM_dg]
    have : ∑ t : Kˣ, ((t⁻¹ : Kˣ) : K) ^ m * ((t : K) ^ (ind ι.1 a + ind ι.2.1 a + ind ι.2.2 b) *
        ((t⁻¹ : Kˣ) : K) ^ (ind ι.1 b + ind ι.2.1 b + ind ι.2.2 a) * f ι) =
        (∑ t : Kˣ, ((t : K) ^ (ind ι.1 a + ind ι.2.1 a + ind ι.2.2 b) *
          ((t⁻¹ : Kˣ) : K) ^ (m + (ind ι.1 b + ind ι.2.1 b + ind ι.2.2 a)))) * f ι := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [this, sum_units]
    have hc : ((ind ι.1 a + ind ι.2.1 a + ind ι.2.2 b : ℕ) : ℤ) -
        ((m + (ind ι.1 b + ind ι.2.1 b + ind ι.2.2 a) : ℕ) : ℤ) = wtM ι a - wtM ι b - m := by
      push_cast
      simp only [ind_cast, wtM]
      ring
    rw [hc]
    split_ifs <;> simp
  rw [e]
  exact M.neg_mem (M.sum_mem fun t _ => M.smul_mem _ (hM _ (det_dg a b t) f hf))

theorem filtSM_mem (hM : SLInvM M) (b : Fin n) (m : Fin n → ℕ) (S : Finset (Fin n))
    {f : Idx n → K} (hf : f ∈ M) :
    (fun ι => if (∀ a ∈ S, a ≠ b →
      ((Fintype.card K : ℤ) - 1 ∣ wtM ι a - wtM ι b - m a)) then f ι else 0) ∈ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hf
  | insert a S ha ih =>
    by_cases hab : a = b
    · subst hab
      convert ih using 2 with ι
      simp
    · convert filtM_mem (a := a) (b := b) hM (m a) ih using 1
      ext ι
      simp only [Finset.mem_insert, forall_eq_or_imp]
      by_cases h1 : ((Fintype.card K : ℤ) - 1 ∣ wtM ι a - wtM ι b - m a) <;>
        simp [h1, hab]

omit [Field K] in
theorem wtM_eq_zero {ι : Idx n} {l : Fin n} (h1 : ι.1 ≠ l) (h2 : ι.2.1 ≠ l) (h3 : ι.2.2 ≠ l) :
    wtM ι l = 0 := by
  simp [wtM, indZ, h1, h2, h3]

/-- **Weight projections preserve `SL_n(K)`-invariant subspaces of the mixed product**
(`|K| ≥ 5`, `n ≥ 8`). -/
theorem prjM_mem (hM : SLInvM M) (hn : 8 ≤ n) (hq : 5 ≤ Fintype.card K) (μ : Fin n → ℤ)
    {f : Idx n → K} (hf : f ∈ M) : prjM μ f ∈ M := by
  classical
  by_cases hμ : ∃ κ : Idx n, wtM κ = μ
  swap
  · have : prjM μ f = 0 := by
      ext ι
      simp only [prjM_apply, Pi.zero_apply]
      exact ite_eq_right_iff.2 fun h => absurd ⟨ι, h⟩ hμ
    rw [this]
    exact M.zero_mem
  obtain ⟨κ, rfl⟩ := hμ
  obtain ⟨b, hb⟩ := exists_not_mem [κ.1, κ.2.1, κ.2.2] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  have hκb : wtM κ b = 0 := wtM_eq_zero (Ne.symm hb.1) (Ne.symm hb.2.1) (Ne.symm hb.2.2)
  have hq4 : (4 : ℤ) ≤ (Fintype.card K : ℤ) - 1 := by
    have : (5 : ℤ) ≤ Fintype.card K := by exact_mod_cast hq
    linarith
  set m : Fin n → ℕ := fun a => (wtM κ a + ((Fintype.card K : ℤ) - 1)).toNat with hm
  have hmv : ∀ a, (m a : ℤ) = wtM κ a + ((Fintype.card K : ℤ) - 1) := fun a => by
    have := (wtM_bounds κ a).1
    rw [hm]
    exact Int.toNat_of_nonneg (by omega)
  convert filtSM_mem hM b m Finset.univ hf using 1
  ext ι
  rw [prjM_apply]
  congr 1
  apply propext
  constructor
  · intro h a _ _
    rw [h, hκb, hmv]
    exact ⟨-1, by ring⟩
  · intro H
    obtain ⟨a₀, ha₀⟩ := exists_not_mem [ι.1, ι.2.1, ι.2.2, κ.1, κ.2.1, κ.2.2, b] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha₀
    have hι0 : wtM ι a₀ = 0 := wtM_eq_zero (Ne.symm ha₀.1) (Ne.symm ha₀.2.1) (Ne.symm ha₀.2.2.1)
    have hκ0 : wtM κ a₀ = 0 :=
      wtM_eq_zero (Ne.symm ha₀.2.2.2.1) (Ne.symm ha₀.2.2.2.2.1) (Ne.symm ha₀.2.2.2.2.2.1)
    have hb0 : wtM ι b = 0 := by
      have h1 := H a₀ (Finset.mem_univ _) ha₀.2.2.2.2.2.2
      rw [hι0, hmv, hκ0] at h1
      have h2 : (Fintype.card K : ℤ) - 1 ∣ wtM ι b - 0 := by
        have := dvd_sub (dvd_refl ((Fintype.card K : ℤ) - 1)) h1
        rw [show (Fintype.card K : ℤ) - 1 - (0 - wtM ι b - (0 + ((Fintype.card K : ℤ) - 1))) =
          2 * ((Fintype.card K : ℤ) - 1) + (wtM ι b - 0) by ring] at this
        exact (dvd_add_right (dvd_mul_left _ _)).1 this
      exact eq_of_dvd_small' hq4 (wtM_bounds ι b).1 (wtM_bounds ι b).2 (by norm_num)
        (by norm_num) h2
    funext l
    by_cases hl : l = b
    · subst hl; rw [hb0, hκb]
    · have h1 := H l (Finset.mem_univ _) hl
      rw [hb0, hmv] at h1
      have h2 : (Fintype.card K : ℤ) - 1 ∣ wtM ι l - wtM κ l := by
        have := dvd_add h1 (dvd_refl ((Fintype.card K : ℤ) - 1))
        rwa [show wtM ι l - 0 - (wtM κ l + ((Fintype.card K : ℤ) - 1)) +
          ((Fintype.card K : ℤ) - 1) = wtM ι l - wtM κ l by ring] at this
      exact eq_of_dvd_small' hq4 (wtM_bounds ι l).1 (wtM_bounds ι l).2 (wtM_bounds κ l).1
        (wtM_bounds κ l).2 h2

end Finite

end GroupIso.W12Ax
