import GroupIso.ThreeTensor.Alg3.W15Ax.OGen
import GroupIso.ThreeTensor.Alg3.W14Ax.Weights

/-!
# Weight spaces of the orthogonal cube

The triples of letters `OL m k = Lt m ⊕ Fin k` of a given weight (`cubic:highest-weight-setup`, `cubic:weight-multiplicities`, the patterns `111`, `112`, `123`, for the orthogonal groups):

* `3ε_a`, `2ε_a + ε_b`, `ε_a + ε_b + ε_c` (distinct classes): only hyperbolic letters, as for the
  symplectic cube (`eqO_T3`, `eqO_T2`, `eqO_T1`; the sum of the absolute values of the coordinates
  is `3`, which forces three hyperbolic letters);
* `ε_a + ε_b` (distinct classes): the permutations of `(a, b, z)`, `z` anisotropic (`eqO_B`);
* `ε_a`: the letter `a` and two cancelling letters (partners, or two anisotropic letters)
  (`eqO_C`);
* `0`: an anisotropic letter and two cancelling letters (`eqO_D`).

Every triple is of one of these kinds (`triple_cases`). All proved.
-/

namespace GroupIso.W15Ax

open Matrix GroupIso.W14Ax

variable {K : Type*} [Field K] {m k : ℕ}

/-! ## Norms and parities -/

/-- The sum of the absolute values of the coordinates. -/
def nrm (μ : Fin m → ℤ) : ℤ := ∑ i, |μ i|

/-- The sum of the coordinates. -/
def csum (μ : Fin m → ℤ) : ℤ := ∑ i, μ i

theorem nrm_add_le (μ ν : Fin m → ℤ) : nrm (μ + ν) ≤ nrm μ + nrm ν := by
  unfold nrm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

theorem nrm_wz (x : Lt m) : nrm (wz x) = 1 := sum_abs_wz x

theorem nrm_zero : nrm (0 : Fin m → ℤ) = 0 := by simp [nrm]

theorem csum_wz (x : Lt m) : csum (wz x) = 1 ∨ csum (wz x) = -1 := by
  unfold csum; rw [sum_wz]; split_ifs <;> simp

theorem csum_add (μ ν : Fin m → ℤ) : csum (μ + ν) = csum μ + csum ν := by
  simp [csum, Finset.sum_add_distrib]

theorem wtO_eq (ι : I3 (OL m k)) : wtO ι = wzO ι.1 + wzO ι.2.1 + wzO ι.2.2 := rfl

theorem nrm_wzO_le (x : OL m k) : nrm (wzO x) ≤ 1 := by
  cases x with
  | inl a => simp [nrm_wz]
  | inr z => simp [nrm_zero]

/-- The norm of a weight with a zero letter is at most `2`. -/
theorem nrm_le_two_of_isZ {ι : I3 (OL m k)} (h : IsZ ι.1 ∨ IsZ ι.2.1 ∨ IsZ ι.2.2) :
    nrm (wtO ι) ≤ 2 := by
  obtain ⟨x, y, z⟩ := ι
  have hx := nrm_wzO_le x
  have hy := nrm_wzO_le y
  have hz := nrm_wzO_le z
  have z0 : ∀ u : OL m k, IsZ u → wzO u = 0 := by
    intro u hu; cases u with
    | inl a => exact absurd hu (by simp [IsZ])
    | inr w => rfl
  rw [wtO_eq]
  rcases h with h | h | h <;> simp only at h
  · rw [z0 x h, zero_add]; exact (nrm_add_le _ _).trans (by linarith)
  · rw [z0 y h, add_zero]; exact (nrm_add_le _ _).trans (by linarith)
  · rw [z0 z h, add_zero]; exact (nrm_add_le _ _).trans (by linarith)

theorem nrm_T3 (a : Lt m) : nrm (fun i => 3 * wz a i) = 3 := by
  unfold nrm
  simp only [abs_mul]
  rw [← Finset.mul_sum]
  have := sum_abs_wz a
  norm_num [this]

theorem abs_sum_of_disjoint {a b : Lt m} (hab : a.1 ≠ b.1) (s t : ℤ) (i : Fin m) :
    |s * wz a i + t * wz b i| = |s| * |wz a i| + |t| * |wz b i| := by
  by_cases ha : a.1 = i
  · rw [wz_of_ne (fun h => hab (ha.trans h.symm))]; simp [abs_mul]
  · rw [wz_of_ne ha]; simp [abs_mul]

theorem nrm_T2 {a b : Lt m} (hab : a.1 ≠ b.1) : nrm (fun i => 2 * wz a i + wz b i) = 3 := by
  unfold nrm
  have e : ∀ i, |2 * wz a i + wz b i| = 2 * |wz a i| + |wz b i| := fun i => by
    have := abs_sum_of_disjoint hab 2 1 i
    simpa using this
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_abs_wz]
  norm_num

theorem nrm_B {a b : Lt m} (hab : a.1 ≠ b.1) : nrm (fun i => wz a i + wz b i) = 2 := by
  unfold nrm
  have e : ∀ i, |wz a i + wz b i| = |wz a i| + |wz b i| := fun i => by
    have := abs_sum_of_disjoint hab 1 1 i
    simpa using this
  simp only [e, Finset.sum_add_distrib, sum_abs_wz]
  norm_num

theorem nrm_T1 {a b c : Lt m} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) :
    nrm (fun i => wz a i + wz b i + wz c i) = 3 := by
  unfold nrm
  have e : ∀ i, |wz a i + wz b i + wz c i| = |wz a i| + |wz b i| + |wz c i| := fun i => by
    by_cases ha : a.1 = i
    · rw [wz_of_ne (fun h => hab (ha.trans h.symm)), wz_of_ne (fun h => hac (ha.trans h.symm))]
      simp
    · rw [wz_of_ne ha]
      have := abs_sum_of_disjoint hbc 1 1 i
      simpa using this
  simp only [e, Finset.sum_add_distrib, sum_abs_wz]
  norm_num

/-- **A weight of norm `3` comes from three hyperbolic letters.** -/
theorem all_inl_of_nrm {ι : I3 (OL m k)} (h : 3 ≤ nrm (wtO ι)) :
    ∃ x y z : Lt m, ι = (.inl x, .inl y, .inl z) := by
  obtain ⟨x, y, z⟩ := ι
  rcases x with x | x
  · rcases y with y | y
    · rcases z with z | z
      · exact ⟨x, y, z, rfl⟩
      · have := nrm_le_two_of_isZ (ι := (.inl x, .inl y, .inr z)) (by simp [IsZ]); omega
    · have := nrm_le_two_of_isZ (ι := (.inl x, .inr y, z)) (by simp [IsZ]); omega
  · have := nrm_le_two_of_isZ (ι := (.inr x, y, z)) (by simp [IsZ]); omega

theorem wtO_inl (x y z : Lt m) : wtO ((.inl x, .inl y, .inl z) : I3 (OL m k)) = wt (x, y, z) := by
  funext i; simp [wtO, wt]

/-! ## Weights with three hyperbolic letters -/

theorem eqO_T3 {a : Lt m} {ι : I3 (OL m k)} (h : wtO ι = fun i => 3 * wz a i) :
    ι = (.inl a, .inl a, .inl a) := by
  obtain ⟨x, y, z, rfl⟩ := all_inl_of_nrm (by rw [h, nrm_T3])
  rw [wtO_inl] at h
  have := eq_of_wt_T3 h
  simp only [Prod.mk.injEq] at this ⊢
  obtain ⟨rfl, rfl, rfl⟩ := this
  simp

theorem eqO_T2 {a b : Lt m} (hab : a.1 ≠ b.1) {ι : I3 (OL m k)}
    (h : wtO ι = fun i => 2 * wz a i + wz b i) :
    ι = (.inl a, .inl a, .inl b) ∨ ι = (.inl a, .inl b, .inl a) ∨ ι = (.inl b, .inl a, .inl a) := by
  obtain ⟨x, y, z, rfl⟩ := all_inl_of_nrm (by rw [h, nrm_T2 hab])
  rw [wtO_inl] at h
  rcases eq_of_wt_T2 hab h with e | e | e <;> simp only [Prod.mk.injEq] at e <;>
    obtain ⟨rfl, rfl, rfl⟩ := e <;> simp

theorem eqO_T1 {a b c : Lt m} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1)
    {ι : I3 (OL m k)} (h : wtO ι = fun i => wz a i + wz b i + wz c i) :
    ι = (.inl a, .inl b, .inl c) ∨ ι = (.inl a, .inl c, .inl b) ∨ ι = (.inl b, .inl a, .inl c) ∨
      ι = (.inl b, .inl c, .inl a) ∨ ι = (.inl c, .inl a, .inl b) ∨
      ι = (.inl c, .inl b, .inl a) := by
  obtain ⟨x, y, z, rfl⟩ := all_inl_of_nrm (by rw [h, nrm_T1 hab hac hbc])
  rw [wtO_inl] at h
  rcases eq_of_wt_T1 hab hac hbc h with e | e | e | e | e | e <;>
    simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;> simp

/-! ## Cancelling letters -/

/-- Two letters whose weights cancel: partners, or two anisotropic letters. -/
def Cancel (u v : OL m k) : Prop := v = ptO u ∨ (IsZ u ∧ IsZ v)

theorem wzO_add_of_cancel {u v : OL m k} (h : Cancel u v) : wzO u + wzO v = 0 := by
  rcases h with rfl | ⟨hu, hv⟩
  · rw [wzO_ptO]; abel
  · cases u with
    | inl a => exact absurd hu (by simp [IsZ])
    | inr z =>
      cases v with
      | inl b => exact absurd hv (by simp [IsZ])
      | inr w => simp

theorem cancel_of_wz {u v : Lt m} (h : wz u + wz v = 0) : v = pt u := by
  apply wz_inj
  rw [wz_pt]; funext i; have := congrFun h i; simp only [Pi.add_apply, Pi.zero_apply] at this
  simp only [Pi.neg_apply]; linarith

theorem csum_odd (x : Lt m) : Odd (csum (wz x)) := by
  rcases csum_wz x with h | h <;> rw [h] <;> decide

/-- **Triples of weight `ε_a`**. -/
theorem eqO_C {a : Lt m} {ι : I3 (OL m k)} (h : wtO ι = wz a) :
    (ι.1 = .inl a ∧ Cancel ι.2.1 ι.2.2) ∨ (ι.2.1 = .inl a ∧ Cancel ι.1 ι.2.2) ∨
      (ι.2.2 = .inl a ∧ Cancel ι.1 ι.2.1) := by
  obtain ⟨x, y, z⟩ := ι
  rw [wtO_eq] at h
  have hodd := csum_odd a
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp only [wzO_inl, wzO_inr, add_zero, zero_add] at h
  · -- three hyperbolic letters
    have h' : wt (x, y, z) = wz a := by rw [← h]; rfl
    rcases form4_of_wt h' with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only at e1 e2 <;>
      subst e1
    · left; exact ⟨rfl, Or.inl (by simp [e2])⟩
    · right; left; exact ⟨rfl, Or.inl (by simp [e2])⟩
    · right; right; exact ⟨rfl, Or.inl (by simp [e2])⟩
  · exfalso
    rw [← h, csum_add] at hodd
    rcases csum_wz x with h1 | h1 <;> rcases csum_wz y with h2 | h2 <;> rw [h1, h2] at hodd <;>
      exact absurd hodd (by decide)
  · exfalso
    rw [← h, csum_add] at hodd
    rcases csum_wz x with h1 | h1 <;> rcases csum_wz z with h2 | h2 <;> rw [h1, h2] at hodd <;>
      exact absurd hodd (by decide)
  · left; rw [wz_inj h]; exact ⟨rfl, Or.inr ⟨trivial, trivial⟩⟩
  · exfalso
    rw [← h, csum_add] at hodd
    rcases csum_wz y with h1 | h1 <;> rcases csum_wz z with h2 | h2 <;> rw [h1, h2] at hodd <;>
      exact absurd hodd (by decide)
  · right; left; rw [wz_inj h]; exact ⟨rfl, Or.inr ⟨trivial, trivial⟩⟩
  · right; right; rw [wz_inj h]; exact ⟨rfl, Or.inr ⟨trivial, trivial⟩⟩
  · exfalso
    rw [← h] at hodd
    exact absurd hodd (by simp [csum])

/-- **Triples of weight `0`**. -/
theorem eqO_D {ι : I3 (OL m k)} (h : wtO ι = 0) :
    (IsZ ι.1 ∧ Cancel ι.2.1 ι.2.2) ∨ (IsZ ι.2.1 ∧ Cancel ι.1 ι.2.2) ∨
      (IsZ ι.2.2 ∧ Cancel ι.1 ι.2.1) := by
  obtain ⟨x, y, z⟩ := ι
  rw [wtO_eq] at h
  have par : ∀ (u v w : Lt m), wz u + wz v + wz w ≠ 0 := by
    intro u v w e
    have := congrArg csum e
    rw [csum_add, csum_add] at this
    have h0 : csum (0 : Fin m → ℤ) = 0 := by simp [csum]
    rw [h0] at this
    rcases csum_wz u with h1 | h1 <;> rcases csum_wz v with h2 | h2 <;>
      rcases csum_wz w with h3 | h3 <;> omega
  have one : ∀ u : Lt m, wz u ≠ 0 := by
    intro u e
    have := congrArg nrm e
    rw [nrm_wz, nrm_zero] at this
    exact absurd this (by norm_num)
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp only [wzO_inl, wzO_inr, add_zero, zero_add] at h
  · exact absurd h (par x y z)
  · right; right; exact ⟨trivial, Or.inl (by simp [cancel_of_wz h])⟩
  · right; left; exact ⟨trivial, Or.inl (by simp [cancel_of_wz h])⟩
  · exact absurd h (one x)
  · left; exact ⟨trivial, Or.inl (by simp [cancel_of_wz h])⟩
  · exact absurd h (one y)
  · exact absurd h (one z)
  · left; exact ⟨trivial, Or.inr ⟨trivial, trivial⟩⟩

/-- **Triples of weight `ε_a + ε_b`** (distinct classes). -/
theorem eqO_B {a b : Lt m} (hab : a.1 ≠ b.1) {ι : I3 (OL m k)}
    (h : wtO ι = fun i => wz a i + wz b i) :
    ∃ z : Fin k, ι = (.inl a, .inl b, .inr z) ∨ ι = (.inl b, .inl a, .inr z) ∨
      ι = (.inl a, .inr z, .inl b) ∨ ι = (.inl b, .inr z, .inl a) ∨
      ι = (.inr z, .inl a, .inl b) ∨ ι = (.inr z, .inl b, .inl a) := by
  have heven : csum (fun i => wz a i + wz b i) = csum (wz a) + csum (wz b) :=
    csum_add (wz a) (wz b)
  have hN := nrm_B hab
  -- two hyperbolic letters of weights adding up to `ε_a + ε_b`
  have two : ∀ u v : Lt m, (wz u + wz v = fun i => wz a i + wz b i) →
      (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    intro u v e
    have ea := congrFun e a.1
    have eb := congrFun e b.1
    simp only [Pi.add_apply, wz_of_eq (rfl : a.1 = a.1), wz_of_ne hab, wz_of_ne (Ne.symm hab),
      wz_of_eq (rfl : b.1 = b.1), add_zero, zero_add] at ea eb
    have hu := sgz_cases' u; have hv := sgz_cases' v
    have ha := sgz_cases' a; have hb := sgz_cases' b
    by_cases hua : u.1 = a.1
    · rw [wz_of_eq hua, wz_of_ne (fun h => hab (hua.symm.trans h))] at *
      by_cases hvb : v.1 = b.1
      · rw [wz_of_eq hvb] at eb
        rw [wz_of_ne (fun h => hab (h.symm.trans hvb))] at ea
        left
        exact ⟨letter_eq hua (by omega), letter_eq hvb (by omega)⟩
      · rw [wz_of_ne hvb] at eb; omega
    · rw [wz_of_ne hua] at ea
      by_cases hva : v.1 = a.1
      · rw [wz_of_eq hva] at ea
        rw [wz_of_ne (fun h => hab (hva.symm.trans h))] at eb
        by_cases hub : u.1 = b.1
        · rw [wz_of_eq hub] at eb
          right
          exact ⟨letter_eq hub (by omega), letter_eq hva (by omega)⟩
        · rw [wz_of_ne hub] at eb; omega
      · rw [wz_of_ne hva] at ea; omega
  obtain ⟨x, y, z⟩ := ι
  rw [wtO_eq] at h
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp only [wzO_inl, wzO_inr, add_zero, zero_add] at h
  · exfalso
    have := congrArg csum h
    rw [csum_add, csum_add, heven] at this
    rcases csum_wz x with h1 | h1 <;> rcases csum_wz y with h2 | h2 <;>
      rcases csum_wz z with h3 | h3 <;> rcases csum_wz a with h4 | h4 <;>
      rcases csum_wz b with h5 | h5 <;> omega
  · rcases two x y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, Or.inl rfl⟩
    · exact ⟨z, Or.inr (Or.inl rfl)⟩
  · rcases two x z h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨y, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨y, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  · exfalso; have := congrArg nrm h; rw [nrm_wz, hN] at this; norm_num at this
  · rcases two y z h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact ⟨x, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  · exfalso; have := congrArg nrm h; rw [nrm_wz, hN] at this; norm_num at this
  · exfalso; have := congrArg nrm h; rw [nrm_wz, hN] at this; norm_num at this
  · exfalso; have := congrArg nrm h; rw [nrm_zero, hN] at this; norm_num at this

end GroupIso.W15Ax
