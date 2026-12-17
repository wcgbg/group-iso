import GroupIso.Deg2.Alg3.Proj

/-!
# Source coordinates within a summand, by a capped fold

The coordinates of a summand of a tensor module are mixed-radix numbers, first factor most
significant (`def:tensor-module` with the Kronecker products of `Prelim/TensorModule.lean`). A child
on selected coordinates (`transport:selected-coordinates-splitting-parameter`) reads its coordinates from the parent's through the
selections of its factors; this file computes that source coordinate by a fold whose products are
capped, so that it runs in polynomial time on every input, and proves that the fold is exact when
the products stay below the cap (on valid instances, the cap is `dim Z + 1`).

* `srcCL`: the source coordinate within a summand, for factor data `(dn, sl, dold)` (new
  dimension, selected coordinates, old dimension), first factor most significant;
* `srcFold_spec`: the reversed capped fold of `srcStep` computes `srcCL`;
* `capFold_eq'`: capped products.
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

/-- One step of the source fold: the factor `y = (dn, sl, dold)` takes the last digit of the new
coordinate; products are capped at `cap`. -/
def srcStep (cap : ℕ) (st : ℕ × ℕ × ℕ) (y : ℕ × List ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (st.1 / y.1, min (st.2.1 + y.2.1.getD (st.1 % y.1) 0 * st.2.2) cap, min (st.2.2 * y.2.2) cap)

/-- The product of the new dimensions of factor data. -/
def pdn (ys : List (ℕ × List ℕ × ℕ)) : ℕ := (ys.map fun y => y.1).prod

/-- The product of the old dimensions of factor data. -/
def pdo (ys : List (ℕ × List ℕ × ℕ)) : ℕ := (ys.map fun y => y.2.2).prod

/-- The source coordinate within a summand with factor data `ys`. -/
def srcCL : List (ℕ × List ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | y :: ys, k => y.2.1.getD (k / pdn ys) 0 * pdo ys + srcCL ys (k % pdn ys)

/-- Factor data with positive dimensions whose selections stay in range. -/
def DataOK (ys : List (ℕ × List ℕ × ℕ)) : Prop :=
  ∀ y ∈ ys, 0 < y.1 ∧ 0 < y.2.2 ∧ ∀ a < y.1, y.2.1.getD a 0 < y.2.2

theorem pdn_pos {ys : List (ℕ × List ℕ × ℕ)} (h : DataOK ys) : 0 < pdn ys := by
  induction ys with
  | nil => simp [pdn]
  | cons y ys ih =>
    simp only [pdn, List.map_cons, List.prod_cons] at ih ⊢
    exact Nat.mul_pos (h y (List.mem_cons_self ..)).1 (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem pdo_pos {ys : List (ℕ × List ℕ × ℕ)} (h : DataOK ys) : 0 < pdo ys := by
  induction ys with
  | nil => simp [pdo]
  | cons y ys ih =>
    simp only [pdo, List.map_cons, List.prod_cons] at ih ⊢
    exact Nat.mul_pos (h y (List.mem_cons_self ..)).2.1
      (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem srcCL_lt {ys : List (ℕ × List ℕ × ℕ)} (h : DataOK ys) {k : ℕ} (hk : k < pdn ys) :
    srcCL ys k < pdo ys := by
  induction ys generalizing k with
  | nil => simp [srcCL, pdo]
  | cons y ys ih =>
    have h' : DataOK ys := fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨-, -, hsel⟩ := h y (List.mem_cons_self ..)
    have hP := pdn_pos h'
    simp only [pdn, List.map_cons, List.prod_cons] at hk
    have hq : k / pdn ys < y.1 := (Nat.div_lt_iff_lt_mul hP).2 hk
    have h1 := ih h' (Nat.mod_lt k hP)
    have h2 := hsel _ hq
    simp only [srcCL, pdo, List.map_cons, List.prod_cons]
    unfold pdo at h1
    calc y.2.1.getD (k / pdn ys) 0 * (ys.map fun y => y.2.2).prod + srcCL ys (k % pdn ys)
        < (y.2.1.getD (k / pdn ys) 0 + 1) * (ys.map fun y => y.2.2).prod := by
          rw [Nat.succ_mul]; omega
      _ ≤ y.2.2 * (ys.map fun y => y.2.2).prod := Nat.mul_le_mul_right _ h2

/-- **The reversed capped fold of `srcStep` computes `srcCL`**, when the products stay below the
cap. -/
theorem srcFold_spec {cap : ℕ} {ys : List (ℕ × List ℕ × ℕ)} (h : DataOK ys) {k acc mult : ℕ}
    (hcap : acc + mult * pdo ys ≤ cap) :
    ys.reverse.foldl (srcStep cap) (k, acc, mult) =
      (k / pdn ys, acc + srcCL ys (k % pdn ys) * mult, mult * pdo ys) := by
  induction ys with
  | nil => simp [pdn, pdo, srcCL]
  | cons y ys ih =>
    have h' : DataOK ys := fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨hdn, hdo, hsel⟩ := h y (List.mem_cons_self ..)
    have hP := pdn_pos h'
    have hQ := pdo_pos h'
    have hQ' : pdo (y :: ys) = y.2.2 * pdo ys := by simp [pdo]
    have hP' : pdn (y :: ys) = y.1 * pdn ys := by simp [pdn]
    rw [hQ'] at hcap
    have hle : mult * pdo ys ≤ mult * (y.2.2 * pdo ys) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hdo)
    rw [List.reverse_cons, List.foldl_append, ih h' (by omega), List.foldl_cons, List.foldl_nil]
    have hq : k / pdn ys % y.1 < y.1 := Nat.mod_lt _ hdn
    have h1 := srcCL_lt h' (Nat.mod_lt k hP)
    have h2 := hsel _ hq
    have hsum : acc + srcCL ys (k % pdn ys) * mult +
        y.2.1.getD (k / pdn ys % y.1) 0 * (mult * pdo ys) ≤ cap := by
      have e1 : srcCL ys (k % pdn ys) * mult ≤ (pdo ys - 1) * mult :=
        Nat.mul_le_mul_right _ (by omega)
      have e2 : y.2.1.getD (k / pdn ys % y.1) 0 * (mult * pdo ys) ≤
          (y.2.2 - 1) * (mult * pdo ys) := Nat.mul_le_mul_right _ (by omega)
      have e3 : (pdo ys - 1) * mult + (y.2.2 - 1) * (mult * pdo ys) + mult ≤
          mult * (y.2.2 * pdo ys) := by
        obtain ⟨a, ha⟩ : ∃ a, pdo ys = a + 1 := ⟨pdo ys - 1, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, y.2.2 = b + 1 := ⟨y.2.2 - 1, by omega⟩
        rw [ha, hb]; simp only [Nat.add_sub_cancel]; ring_nf; omega
      omega
    simp only [srcStep]
    rw [min_eq_left hsum, min_eq_left (by rw [Nat.mul_assoc, Nat.mul_comm (pdo ys)]; omega), hP', hQ']
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show k / pdn ys / y.1 = k / (y.1 * pdn ys)
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    · show acc + srcCL ys (k % pdn ys) * mult + y.2.1.getD (k / pdn ys % y.1) 0 * (mult * pdo ys) =
        acc + srcCL (y :: ys) (k % (y.1 * pdn ys)) * mult
      simp only [srcCL]
      rw [Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod]
      ring
    · show mult * pdo ys * y.2.2 = mult * (y.2.2 * pdo ys)
      ring

/-- Products capped at `cap`. -/
theorem capFold_eq' (cap : ℕ) (g : ℕ × List ℕ × ℕ → ℕ) (l : List (ℕ × List ℕ × ℕ)) :
    ∀ a, a ≤ cap → l.foldl (fun acc y => min (acc * g y) cap) a = min (a * (l.map g).prod) cap := by
  induction l with
  | nil => intro a ha; simp [ha]
  | cons y l ih =>
    intro a ha
    rw [List.foldl_cons, ih _ (min_le_right _ _), List.map_cons, List.prod_cons]
    by_cases h : a * g y ≤ cap
    · rw [min_eq_left h, Nat.mul_assoc]
    · rw [min_eq_right (Nat.le_of_not_le h)]
      rcases Nat.eq_zero_or_pos (l.map g).prod with h0 | h0
      · simp [h0]
      · rw [min_eq_right (Nat.le_mul_of_pos_right _ h0), min_eq_right]
        rw [← Nat.mul_assoc]
        exact (Nat.le_of_not_le h).trans (Nat.le_mul_of_pos_right _ h0)

end GroupIso.Deg2.Alg3
