import GroupIso.ThreeTensor.Alg3.W11Ax.Act

/-!
# Weight spaces of `SL_n(K)`-submodules of the tensor cube

A subspace `M` of the tensor cube (in coordinates, `Act.lean`) that is invariant under `SL_n(K)`
(`SLInv`) is the sum of its weight spaces for the diagonal torus: `prjW μ f ∈ M` for `f ∈ M`
(`prjW_mem`), when `|K| ≥ 5` and `n ≥ 8`. The torus elements `diag(t, t⁻¹)` at two letters `a, b`
act on a basis tensor of weight `w` by `t^{w_a - w_b}`; averaging against the characters of `K^×`
(`FiniteField.sum_pow_units`) isolates the congruence classes of `w_a - w_b` modulo `|K| - 1`,
which determine the weight among the weights of the cube when `|K| - 1 > 3`. This is the step
"use the weights" of `cubic:weight-multiplicities` for the finite group, where the finite torus separates
the weights of the cube because `q ≥ 5`.
-/

namespace GroupIso.W11Ax

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- A subspace of the tensor cube invariant under `SL_n(K)`. -/
def SLInv (M : Submodule K (Idx n → K)) : Prop :=
  ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 → ∀ f ∈ M, act h f ∈ M

/-- A letter outside a short list. -/
theorem exists_not_mem (l : List (Fin n)) (h : l.length < n) : ∃ a : Fin n, a ∉ l := by
  classical
  have h1 : l.toFinset.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (List.toFinset_card_le l) h
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  exact ⟨a, fun h' => ha (List.mem_toFinset.2 h')⟩

/-- A multiple of an integer `d ≥ 4` that is a difference of two numbers in `[0, 3]` is zero. -/
theorem eq_of_dvd_small {d x y : ℤ} (hd : 4 ≤ d) (hx : 0 ≤ x) (hx3 : x ≤ 3) (hy : 0 ≤ y)
    (hy3 : y ≤ 3) (h : d ∣ x - y) : x = y := by
  obtain ⟨k, hk⟩ := h
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · nlinarith
  · subst hk0; linarith
  · nlinarith

section Finite

variable [Fintype K] [DecidableEq K]

/-- The torus element `diag(t at a, t⁻¹ at b)`. -/
noncomputable def dg (a b : Fin n) (t : Kˣ) : Matrix (Fin n) (Fin n) K :=
  diagonal fun l => (if l = a then (t : K) else 1) * (if l = b then ((t⁻¹ : Kˣ) : K) else 1)

omit [Fintype K] [DecidableEq K] in
theorem det_dg (a b : Fin n) (t : Kˣ) : (dg a b t).det = 1 := by
  simp only [dg, det_diagonal, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
    ite_true]
  simp

omit [Fintype K] [DecidableEq K] in
theorem ite_pow_ind (i l : Fin n) (x : K) : (if i = l then x else 1) = x ^ ind i l := by
  unfold ind; split_ifs <;> simp

omit [Fintype K] [DecidableEq K] in
theorem act_dg (a b : Fin n) (t : Kˣ) (f : Idx n → K) (ι : Idx n) :
    act (dg a b t) f ι = (t : K) ^ wt ι a * ((t⁻¹ : Kˣ) : K) ^ wt ι b * f ι := by
  rw [dg, act_diagonal]
  simp only [ite_pow_ind, wt, pow_add]
  ring

/-- Character sums over `K^×`: `Σ_t t^i t^{-j} = -[q - 1 ∣ i - j]`. -/
theorem sum_units (i j : ℕ) :
    ∑ t : Kˣ, ((t : K) ^ i * ((t⁻¹ : Kˣ) : K) ^ j) =
      if ((Fintype.card K : ℤ) - 1 ∣ (i : ℤ) - j) then -1 else 0 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have key : ∀ t : Kˣ, ((t⁻¹ : Kˣ) : K) = (t : K) ^ (Fintype.card K - 2) := by
    intro t
    rw [Units.val_inv_eq_inv_val]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show Fintype.card K - 2 + 1 = Fintype.card K - 1 by omega]
    exact FiniteField.pow_card_sub_one_eq_one _ t.ne_zero
  simp_rw [key, ← pow_mul, ← pow_add]
  rw [FiniteField.sum_pow_units]
  congr 1
  apply propext
  rw [← Int.natCast_dvd_natCast]
  have e : ((i + (Fintype.card K - 2) * j : ℕ) : ℤ) =
      ((i : ℤ) - j) + ((Fintype.card K : ℤ) - 1) * j := by
    push_cast [Nat.cast_sub hq]
    ring
  rw [e, Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one]
  exact dvd_add_left (dvd_mul_right _ _)

variable {M : Submodule K (Idx n → K)}

/-- The torus filter `w_a - w_b ≡ m (mod q - 1)` preserves invariant subspaces. -/
theorem filt_mem (hM : SLInv M) {a b : Fin n} (m : ℕ) {f : Idx n → K} (hf : f ∈ M) :
    (fun ι => if ((Fintype.card K : ℤ) - 1 ∣ (wt ι a : ℤ) - (m + wt ι b)) then f ι else 0) ∈ M := by
  have e : (fun ι => if ((Fintype.card K : ℤ) - 1 ∣ (wt ι a : ℤ) - (m + wt ι b)) then f ι else 0) =
      -∑ t : Kˣ, (((t⁻¹ : Kˣ) : K) ^ m) • act (dg a b t) f := by
    ext ι
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, act_dg]
    have : ∑ t : Kˣ, ((t⁻¹ : Kˣ) : K) ^ m * ((t : K) ^ wt ι a * ((t⁻¹ : Kˣ) : K) ^ wt ι b * f ι) =
        (∑ t : Kˣ, ((t : K) ^ wt ι a * ((t⁻¹ : Kˣ) : K) ^ (m + wt ι b))) * f ι := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [this, sum_units]
    push_cast
    split_ifs <;> simp
  rw [e]
  exact M.neg_mem (M.sum_mem fun t _ => M.smul_mem _ (hM _ (det_dg a b t) f hf))

theorem filtS_mem (hM : SLInv M) (b : Fin n) (μ : Fin n → ℕ) (S : Finset (Fin n)) {f : Idx n → K}
    (hf : f ∈ M) :
    (fun ι => if (∀ a ∈ S, a ≠ b →
      ((Fintype.card K : ℤ) - 1 ∣ (wt ι a : ℤ) - (μ a + wt ι b))) then f ι else 0) ∈ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hf
  | insert a S ha ih =>
    by_cases hab : a = b
    · subst hab
      convert ih using 2 with ι
      simp
    · convert filt_mem (a := a) (b := b) hM (μ a) ih using 1
      ext ι
      simp only [Finset.mem_insert, forall_eq_or_imp]
      by_cases h1 : ((Fintype.card K : ℤ) - 1 ∣ (wt ι a : ℤ) - (μ a + wt ι b)) <;>
        simp [h1, hab]

/-- **Weight projections preserve `SL_n(K)`-invariant subspaces** (`|K| ≥ 5`, `n ≥ 8`). -/
theorem prjW_mem (hM : SLInv M) (hn : 8 ≤ n) (hq : 5 ≤ Fintype.card K) (μ : Fin n → ℕ)
    {f : Idx n → K} (hf : f ∈ M) : prjW μ f ∈ M := by
  classical
  by_cases hμ : ∃ κ : Idx n, wt κ = μ
  swap
  · have : prjW μ f = 0 := by
      ext ι
      simp only [prjW_apply, Pi.zero_apply]
      exact ite_eq_right_iff.2 fun h => absurd ⟨ι, h⟩ hμ
    rw [this]
    exact M.zero_mem
  obtain ⟨κ, rfl⟩ := hμ
  obtain ⟨b, hb⟩ := exists_not_mem [κ.1, κ.2.1, κ.2.2] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  have hκb : wt κ b = 0 := wt_eq_zero (Ne.symm hb.1) (Ne.symm hb.2.1) (Ne.symm hb.2.2)
  have hq4 : (4 : ℤ) ≤ (Fintype.card K : ℤ) - 1 := by
    have : (5 : ℤ) ≤ Fintype.card K := by exact_mod_cast hq
    linarith
  convert filtS_mem hM b (wt κ) Finset.univ hf using 1
  ext ι
  rw [prjW_apply]
  congr 1
  apply propext
  constructor
  · intro h a _ hab
    rw [h, hκb]
    simp
  · intro H
    obtain ⟨a₀, ha₀⟩ := exists_not_mem [ι.1, ι.2.1, ι.2.2, κ.1, κ.2.1, κ.2.2, b] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha₀
    have hι0 : wt ι a₀ = 0 := wt_eq_zero (Ne.symm ha₀.1) (Ne.symm ha₀.2.1) (Ne.symm ha₀.2.2.1)
    have hκ0 : wt κ a₀ = 0 :=
      wt_eq_zero (Ne.symm ha₀.2.2.2.1) (Ne.symm ha₀.2.2.2.2.1) (Ne.symm ha₀.2.2.2.2.2.1)
    have hb0 : wt ι b = 0 := by
      have h1 := H a₀ (Finset.mem_univ _) ha₀.2.2.2.2.2.2
      rw [hι0, hκ0] at h1
      have := eq_of_dvd_small hq4 (le_refl 0) (by norm_num) (Int.natCast_nonneg (wt ι b))
        (by exact_mod_cast wt_le ι b) (by simpa using h1)
      omega
    funext l
    by_cases hl : l = b
    · subst hl; rw [hb0, hκb]
    · have h1 := H l (Finset.mem_univ _) hl
      rw [hb0] at h1
      have := eq_of_dvd_small hq4 (Int.natCast_nonneg (wt ι l)) (by exact_mod_cast wt_le ι l)
        (Int.natCast_nonneg (wt κ l)) (by exact_mod_cast wt_le κ l) (by simpa using h1)
      exact_mod_cast this

end Finite

end GroupIso.W11Ax
