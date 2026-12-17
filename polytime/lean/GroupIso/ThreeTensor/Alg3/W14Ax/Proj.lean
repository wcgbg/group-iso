import GroupIso.ThreeTensor.Alg3.W14Ax.Sp

/-!
# Weight projections on the symplectic cube

The weight projections `prjM μ` (diagonal in the tensor basis) preserve every `Sp`-invariant
subspace of the cube in characteristic `p ≥ 5` (`pres_prj`): the Cartan derivations act by the
weights modulo `p`; by Fermat's little theorem `1 - (h - c)^{p-1}` projects onto an eigenvalue `c`
of a diagonal operator with eigenvalues in `F_p`; and two weights of the cube that agree modulo
`p ≥ 5` agree (`wt_eq_of_dvd`: a difference of two weights of the cube has coordinates of total
absolute value at most `6` and even coordinate sum).

This is the weight separation used throughout the symplectic case of the highest-weight
construction of `cubic:detection`. All proved.
-/

namespace GroupIso.W14Ax

open Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ## Fermat's little theorem in the prime field -/

section Fermat

variable {p : ℕ} [Fact p.Prime] [CharP K p]

open Classical in
theorem intCast_pow_pred (z : ℤ) : ((z : K)) ^ (p - 1) = if (z : K) = 0 then 0 else 1 := by
  have hp := (Fact.out : p.Prime).two_le
  split_ifs with h
  · rw [h, zero_pow]; omega
  · have h' : (z : ZMod p) ≠ 0 := by
      intro h0; apply h
      have := congrArg (ZMod.castHom (dvd_refl p) K) h0
      simpa using this
    have := congrArg (ZMod.castHom (dvd_refl p) K) (ZMod.pow_card_sub_one_eq_one h')
    simpa using this

end Fermat

/-! ## Weight separation modulo `p ≥ 5` -/

theorem sum_abs_wz (x : Lt m) : ∑ i, |wz x i| = 1 := by
  simp only [wz, apply_ite abs, abs_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  split_ifs <;> simp

theorem sum_wz (x : Lt m) : ∑ i, wz x i = if x.2 then -1 else 1 := by
  simp only [wz]
  rw [Finset.sum_ite_eq]
  simp

theorem sgz_cases (x : Lt m) :
    (if x.2 then (-1 : ℤ) else 1) = 1 ∨ (if x.2 then (-1 : ℤ) else 1) = -1 := by
  cases x.2 <;> simp

/-- **Weight separation**: two weights of the cube that agree modulo a prime `p ≥ 5` agree. -/
theorem wt_eq_of_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {ι κ : I3 (Lt m)}
    (h : ∀ i, (p : ℤ) ∣ wt ι i - wt κ i) : wt ι = wt κ := by
  set d : Fin m → ℤ := fun i => wt ι i - wt κ i with hd
  have habs : ∀ i, |d i| ≤ |wz ι.1 i| + |wz ι.2.1 i| + |wz ι.2.2 i| + |wz κ.1 i| +
      |wz κ.2.1 i| + |wz κ.2.2 i| := by
    intro i
    simp only [hd, wt]
    refine abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [le_abs_self (wz ι.1 i), neg_abs_le (wz ι.1 i), le_abs_self (wz ι.2.1 i),
      neg_abs_le (wz ι.2.1 i), le_abs_self (wz ι.2.2 i), neg_abs_le (wz ι.2.2 i),
      le_abs_self (wz κ.1 i), neg_abs_le (wz κ.1 i), le_abs_self (wz κ.2.1 i),
      neg_abs_le (wz κ.2.1 i), le_abs_self (wz κ.2.2 i), neg_abs_le (wz κ.2.2 i)]
  have hsum : ∑ i, |d i| ≤ 6 := by
    calc ∑ i, |d i| ≤ ∑ i, (|wz ι.1 i| + |wz ι.2.1 i| + |wz ι.2.2 i| + |wz κ.1 i| +
          |wz κ.2.1 i| + |wz κ.2.2 i|) := Finset.sum_le_sum fun i _ => habs i
      _ = 6 := by
        simp only [Finset.sum_add_distrib, sum_abs_wz]; norm_num
  have hpar : ∑ i, d i = ((if ι.1.2 then -1 else 1) + (if ι.2.1.2 then -1 else 1) +
      (if ι.2.2.2 then -1 else 1)) - ((if κ.1.2 then -1 else 1) + (if κ.2.1.2 then -1 else 1) +
      (if κ.2.2.2 then -1 else 1)) := by
    simp only [hd, wt, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_wz]
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, d i₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext fun i => by have := hc i; simp only [hd] at this; linarith)
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hle : ∀ i, d i ≠ 0 → (p : ℤ) ≤ |d i| := fun i hi =>
    Int.le_of_dvd (abs_pos.2 hi) ((dvd_abs _ _).2 (h i))
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ |d i| := fun i _ => abs_nonneg _
  have hrest : ∀ i, i ≠ i₀ → d i = 0 := by
    intro i hi
    by_contra hdi
    have h1 := hle i hdi
    have h2 := hle i₀ hi₀
    have h3 : |d i| + |d i₀| ≤ ∑ j, |d j| := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have := Finset.single_le_sum (fun j hj => abs_nonneg (d j))
        (Finset.mem_erase.2 ⟨Ne.symm hi, Finset.mem_univ i₀⟩)
      linarith
    linarith
  have hsingle : ∑ i, d i = d i₀ :=
    Finset.sum_eq_single i₀ (fun i _ hi => hrest i hi) (by simp)
  have hle6 : |d i₀| ≤ 6 := (Finset.single_le_sum hnn (Finset.mem_univ i₀)).trans hsum
  have h5 := hle i₀ hi₀
  rcases sgz_cases ι.1 with h₁ | h₁ <;> rcases sgz_cases ι.2.1 with h₂ | h₂ <;>
    rcases sgz_cases ι.2.2 with h₃ | h₃ <;> rcases sgz_cases κ.1 with h₄ | h₄ <;>
    rcases sgz_cases κ.2.1 with h₅ | h₅ <;> rcases sgz_cases κ.2.2 with h₆ | h₆ <;>
  · rw [h₁, h₂, h₃, h₄, h₅, h₆] at hpar
    rw [hsingle] at hpar
    have h6 : d i₀ = 6 ∨ d i₀ = -6 ∨ d i₀ = 0 ∨ d i₀ = 2 ∨ d i₀ = -2 ∨ d i₀ = 4 ∨ d i₀ = -4 := by
      omega
    have hdvd : (p : ℤ) ∣ d i₀ := h i₀
    have hnot6 : ¬(p : ℤ) ∣ 6 := by
      intro hd6
      have h6' : p ∣ 6 := by exact_mod_cast hd6
      have hle' := Nat.le_of_dvd (by norm_num) h6'
      interval_cases p
      · exact absurd h6' (by decide)
      · exact absurd hp (by decide)
    rcases h6 with h6 | h6 | h6 | h6 | h6 | h6 | h6
    · exact hnot6 (h6 ▸ hdvd)
    · exact hnot6 (dvd_neg.1 (by rw [h6] at hdvd; simpa using hdvd))
    all_goals first
      | (exact hi₀ h6)
      | (rw [h6] at h5; norm_num at h5; omega)

/-- Weights equal in `K` (characteristic `p ≥ 5`) are equal. -/
theorem wt_eq_of_cast {p : ℕ} [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) {ι κ : I3 (Lt m)}
    (h : ∀ i, (wt ι i : K) = (wt κ i : K)) : wt ι = wt κ := by
  refine wt_eq_of_dvd (Fact.out : p.Prime) hp5 fun i => ?_
  have := h i
  rw [← sub_eq_zero, ← Int.cast_sub] at this
  exact (CharP.intCast_eq_zero_iff K p _).1 this

/-! ## The projections -/

/-- The projection onto the weight space of weight `μ`. -/
def prjM (μ : Fin m → ℤ) : Matrix (I3 (Lt m)) (I3 (Lt m)) K :=
  diagonal fun ι => if wt ι = μ then 1 else 0

theorem prjM_mulVec (μ : Fin m → ℤ) (f : I3 (Lt m) → K) :
    (prjM μ : Matrix (I3 (Lt m)) (I3 (Lt m)) K) *ᵥ f = fun ι => if wt ι = μ then f ι else 0 := by
  funext ι
  simp [prjM, Matrix.mulVec_diagonal]

section Pres

variable {p : ℕ} [Fact p.Prime] [CharP K p] {Y : Submodule K (I3 (Lt m) → K)}

open Classical in
theorem pres_prjS (p : ℕ) [Fact p.Prime] [CharP K p] (hY : SpInv Y) (h12 : (12 : K) ≠ 0)
    (μ : Fin m → ℤ) (S : Finset (Fin m)) :
    Pres Y (diagonal fun ι : I3 (Lt m) =>
      if ∀ i ∈ S, (wt ι i : K) = (μ i : K) then (1 : K) else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (pres_one (Y := Y))
  | insert i S hi ih =>
    have e : (diagonal fun ι : I3 (Lt m) =>
        if ∀ j ∈ insert i S, (wt ι j : K) = (μ j : K) then (1 : K) else 0) =
        (1 - (diagonal (fun ι : I3 (Lt m) => (wt ι i : K)) - (μ i : K) • 1) ^ (p - 1)) *
          diagonal fun ι : I3 (Lt m) =>
            if ∀ j ∈ S, (wt ι j : K) = (μ j : K) then (1 : K) else 0 := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub, Matrix.diagonal_pow,
        ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal]
      congr 1
      funext ι
      simp only [Pi.pow_apply]
      rw [show (wt ι i : K) - μ i = ((wt ι i - μ i : ℤ) : K) by push_cast; ring,
        intCast_pow_pred (p := p)]
      have hc : ((wt ι i - μ i : ℤ) : K) = 0 ↔ (wt ι i : K) = (μ i : K) := by
        push_cast; exact sub_eq_zero
      simp only [Finset.forall_mem_insert, hc]
      by_cases h1 : (wt ι i : K) = (μ i : K) <;> by_cases h2 : ∀ j ∈ S, (wt ι j : K) = (μ j : K) <;>
        simp [h1, h2]
    rw [e]
    exact pres_mul (pres_sub pres_one (pres_pow (pres_sub (pres_wt hY h12 i)
      (pres_smul _ pres_one)) _)) ih

/-- **Weight projections preserve `Sp`-invariant subspaces** (`p ≥ 5`). -/
theorem pres_prj (hp5 : 5 ≤ p) (hY : SpInv Y) (h12 : (12 : K) ≠ 0) (κ : I3 (Lt m)) :
    Pres Y (prjM (wt κ)) := by
  classical
  have := pres_prjS p hY h12 (wt κ) Finset.univ
  unfold prjM
  convert this using 2
  funext ι
  simp only [Finset.mem_univ, true_implies]
  by_cases h : wt ι = wt κ
  · simp [h]
  · have : ¬∀ i, (wt ι i : K) = (wt κ i : K) := fun h' => h (wt_eq_of_cast hp5 h')
    simp [h, this]

theorem prj_mem (hp5 : 5 ≤ p) (hY : SpInv Y) (h12 : (12 : K) ≠ 0) (κ : I3 (Lt m))
    {f : I3 (Lt m) → K} (hf : f ∈ Y) : (fun ι => if wt ι = wt κ then f ι else 0) ∈ Y := by
  rw [← prjM_mulVec]; exact pres_prj hp5 hY h12 κ f hf

end Pres

/-- The weight decomposition `f = Σ_μ prj_μ f`. -/
theorem sum_prj (f : I3 (Lt m) → K) :
    ∑ μ ∈ Finset.univ.image (wt (m := m)), (fun ι => if wt ι = μ then f ι else 0) = f := by
  funext ι
  rw [Finset.sum_apply]
  rw [Finset.sum_ite_eq (Finset.univ.image wt) (wt ι)]
  simp

end GroupIso.W14Ax
