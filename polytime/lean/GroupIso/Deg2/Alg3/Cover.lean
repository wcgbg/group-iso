import GroupIso.Deg2.Alg3.Compress
import GroupIso.Deg2.Alg3.SrcCL

/-!
# Two coordinate selections that cover a tensor module

`transport:selected-coordinates-splitting-parameter`: the coordinate blocks with label in `A` and those with label in `I_i \ A`
together cover `Z` (every coordinate has exactly one index in position `i`), so
`ker pr_A ∩ ker pr_{I_i \ A} = 0`. This file proves the covering at the level of the walks of
`Deg2/Alg3/Compress.lean`: if, summand by summand, every old coordinate comes from one of two
selections, then every coordinate of `Z` is a source coordinate of one of them (`srcS_cover2`).
For a summand, `srcC_cover` gives the coordinates in the range of `srcC` by their digits.
-/

namespace GroupIso.Deg2.Alg3

section Cover

variable {d : ℕ → ℕ}

/-- The old coordinate `z` of the summand of the record `r` is a source coordinate of it. -/
def Cov (r : WRec) (z : ℕ) : Prop := r.1 = true ∧ ∃ k < r.2.2.1, r.2.2.2 k = z

/-- **Two walks cover the old coordinates**, when they cover each summand. -/
theorem srcS_cover2 {d1 d2 om1 om2 : ℕ → ℕ} {sel1 sel2 : ℕ → ℕ → ℕ} {rs1 rs2 : List WRec}
    {Z1 Z2 Z : TensorShape} {ks1 ks2 : List Bool}
    (h1 : RecRel d d1 om1 sel1 rs1 Z1 Z ks1) (h2 : RecRel d d2 om2 sel2 rs2 Z2 Z ks2)
    (hc : List.Forall₂ (fun r1 r2 => ∀ z < r1.2.1, Cov r1 z ∨ Cov r2 z) rs1 rs2) :
    ∀ z < shapeDim d Z, (∃ K < shapeDim d1 Z1, srcS d d1 sel1 Z1 Z ks1 K = z) ∨
      (∃ K < shapeDim d2 Z2, srcS d d2 sel2 Z2 Z ks2 K = z) := by
  induction h1 generalizing rs2 Z2 ks2 with
  | nil => intro z hz; simp [shapeDim] at hz
  | @keep r rs c' c Z' Zt ks hcc hr1 hr2 hr3 hr4 hrest ih =>
    obtain ⟨r2, rs2', hhead, htail, rfl⟩ : ∃ r2 rs2', (∀ z < r.2.1, Cov r z ∨ Cov r2 z) ∧
        List.Forall₂ (fun r1 r2 => ∀ z < r1.2.1, Cov r1 z ∨ Cov r2 z) rs rs2' ∧
        rs2 = r2 :: rs2' := by
      cases hc with
      | cons h t => exact ⟨_, _, h, t, rfl⟩
    intro z hz
    simp only [shapeDim, List.map_cons, List.sum_cons] at hz
    have hs1 : ∀ K, srcS d d1 sel1 (c' :: Z') (c :: Zt) (true :: ks) K =
        if K < compDim d1 c' then srcC d d1 sel1 c' c K
        else compDim d c + srcS d d1 sel1 Z' Zt ks (K - compDim d1 c') := fun _ => rfl
    cases h2 with
    | @keep r2 rs2'' c2' c2 Z2' Zt2 ks2' hcc2 hq1 hq2 hq3 hq4 hrest2 =>
      have hs2 : ∀ K, srcS d d2 sel2 (c2' :: Z2') (c :: Zt) (true :: ks2') K =
          if K < compDim d2 c2' then srcC d d2 sel2 c2' c K
          else compDim d c + srcS d d2 sel2 Z2' Zt ks2' (K - compDim d2 c2') := fun _ => rfl
      by_cases hzc : z < compDim d c
      · rcases hhead z (hr2 ▸ hzc) with ⟨-, k, hk, hkz⟩ | ⟨-, k, hk, hkz⟩
        · rw [hr3] at hk
          refine Or.inl ⟨k, by simp only [shapeDim, List.map_cons, List.sum_cons]; omega, ?_⟩
          rw [hs1, ite_eq_left hk, ← hr4 k hk, hkz]
        · rw [hq3] at hk
          refine Or.inr ⟨k, by simp only [shapeDim, List.map_cons, List.sum_cons]; omega, ?_⟩
          rw [hs2, ite_eq_left hk, ← hq4 k hk, hkz]
      · rcases ih hrest2 htail (z - compDim d c) (by unfold shapeDim; omega) with
          ⟨K, hK, hKz⟩ | ⟨K, hK, hKz⟩
        · refine Or.inl ⟨compDim d1 c' + K, by
            simp only [shapeDim, List.map_cons, List.sum_cons]; unfold shapeDim at hK; omega, ?_⟩
          rw [hs1, ite_eq_right (by omega), Nat.add_sub_cancel_left, hKz]; omega
        · refine Or.inr ⟨compDim d2 c2' + K, by
            simp only [shapeDim, List.map_cons, List.sum_cons]; unfold shapeDim at hK; omega, ?_⟩
          rw [hs2, ite_eq_right (by omega), Nat.add_sub_cancel_left, hKz]; omega
    | @drop r2 rs2'' c2 Z2' Zt2 ks2' hq1 hq2 hrest2 =>
      by_cases hzc : z < compDim d c
      · rcases hhead z (hr2 ▸ hzc) with ⟨-, k, hk, hkz⟩ | ⟨hc2, -⟩
        · rw [hr3] at hk
          refine Or.inl ⟨k, by simp only [shapeDim, List.map_cons, List.sum_cons]; omega, ?_⟩
          rw [hs1, ite_eq_left hk, ← hr4 k hk, hkz]
        · rw [hq1] at hc2; exact absurd hc2 (by simp)
      · rcases ih hrest2 htail (z - compDim d c) (by unfold shapeDim; omega) with
          ⟨K, hK, hKz⟩ | ⟨K, hK, hKz⟩
        · refine Or.inl ⟨compDim d1 c' + K, by
            simp only [shapeDim, List.map_cons, List.sum_cons]; unfold shapeDim at hK; omega, ?_⟩
          rw [hs1, ite_eq_right (by omega), Nat.add_sub_cancel_left, hKz]; omega
        · refine Or.inr ⟨K, hK, ?_⟩
          rw [srcS_drop, hKz]; omega
  | @drop r rs c Z' Zt ks hr1 hr2 hrest ih =>
    obtain ⟨r2, rs2', hhead, htail, rfl⟩ : ∃ r2 rs2', (∀ z < r.2.1, Cov r z ∨ Cov r2 z) ∧
        List.Forall₂ (fun r1 r2 => ∀ z < r1.2.1, Cov r1 z ∨ Cov r2 z) rs rs2' ∧
        rs2 = r2 :: rs2' := by
      cases hc with
      | cons h t => exact ⟨_, _, h, t, rfl⟩
    intro z hz
    simp only [shapeDim, List.map_cons, List.sum_cons] at hz
    cases h2 with
    | @keep r2 rs2'' c2' c2 Z2' Zt2 ks2' hcc2 hq1 hq2 hq3 hq4 hrest2 =>
      have hs2 : ∀ K, srcS d d2 sel2 (c2' :: Z2') (c :: Zt) (true :: ks2') K =
          if K < compDim d2 c2' then srcC d d2 sel2 c2' c K
          else compDim d c + srcS d d2 sel2 Z2' Zt ks2' (K - compDim d2 c2') := fun _ => rfl
      by_cases hzc : z < compDim d c
      · rcases hhead z (hr2 ▸ hzc) with ⟨hc1, -⟩ | ⟨-, k, hk, hkz⟩
        · rw [hr1] at hc1; exact absurd hc1 (by simp)
        · rw [hq3] at hk
          refine Or.inr ⟨k, by simp only [shapeDim, List.map_cons, List.sum_cons]; omega, ?_⟩
          rw [hs2, ite_eq_left hk, ← hq4 k hk, hkz]
      · rcases ih hrest2 htail (z - compDim d c) (by unfold shapeDim; omega) with
          ⟨K, hK, hKz⟩ | ⟨K, hK, hKz⟩
        · refine Or.inl ⟨K, hK, ?_⟩
          rw [srcS_drop, hKz]; omega
        · refine Or.inr ⟨compDim d2 c2' + K, by
            simp only [shapeDim, List.map_cons, List.sum_cons]; unfold shapeDim at hK; omega, ?_⟩
          rw [hs2, ite_eq_right (by omega), Nat.add_sub_cancel_left, hKz]; omega
    | @drop r2 rs2'' c2 Z2' Zt2 ks2' hq1 hq2 hrest2 =>
      by_cases hzc : z < compDim d c
      · rcases hhead z (hr2 ▸ hzc) with ⟨hc1, -⟩ | ⟨hc2, -⟩
        · rw [hr1] at hc1; exact absurd hc1 (by simp)
        · rw [hq1] at hc2; exact absurd hc2 (by simp)
      · rcases ih hrest2 htail (z - compDim d c) (by unfold shapeDim; omega) with
          ⟨K, hK, hKz⟩ | ⟨K, hK, hKz⟩
        · refine Or.inl ⟨K, hK, ?_⟩
          rw [srcS_drop, hKz]; omega
        · refine Or.inr ⟨K, hK, ?_⟩
          rw [srcS_drop, hKz]; omega

/-! ### Covering within a summand -/

/-- The selection of `y` reaches the old coordinate `q`. -/
def Reach (y : ℕ × List ℕ × ℕ) (q : ℕ) : Prop := ∃ a < y.1, y.2.1.getD a 0 = q

theorem srcCL_cover1 {ys : List (ℕ × List ℕ × ℕ)} (h : ∀ y ∈ ys, ∀ q < y.2.2, Reach y q) :
    ∀ z < pdo ys, ∃ k < pdn ys, srcCL ys k = z := by
  induction ys with
  | nil => intro z hz; exact ⟨0, by simp [pdn], by simp [pdo] at hz; simp [srcCL, hz]⟩
  | cons y ys ih =>
    intro z hz
    have hB : 0 < pdo ys := by
      rcases Nat.eq_zero_or_pos (pdo ys) with h0 | h0
      · exfalso
        have e : pdo (y :: ys) = y.2.2 * pdo ys := by simp [pdo]
        rw [e, h0, Nat.mul_zero] at hz
        omega
      · exact h0
    have hq : z / pdo ys < y.2.2 := (Nat.div_lt_iff_lt_mul hB).2 (by simpa [pdo, Nat.mul_comm] using hz)
    obtain ⟨a, ha, hqa⟩ := h y (List.mem_cons_self ..) _ hq
    obtain ⟨k2, hk2, hk2z⟩ := ih (fun y' hy' => h y' (List.mem_cons_of_mem _ hy')) _ (Nat.mod_lt z hB)
    refine ⟨a * pdn ys + k2, ?_, ?_⟩
    · simp only [pdn, List.map_cons, List.prod_cons]
      calc a * pdn ys + k2 < (a + 1) * pdn ys := by rw [Nat.succ_mul]; unfold pdn at hk2 ⊢; omega
        _ ≤ y.1 * pdn ys := Nat.mul_le_mul_right _ ha
    · have hP : 0 < pdn ys := lt_of_le_of_lt (Nat.zero_le _) hk2
      simp only [srcCL]
      rw [Nat.add_comm (a * pdn ys) k2, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hk2,
        zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk2, hqa, hk2z, Nat.div_add_mod']

/-- Both selections reach every old coordinate of the factor. -/
def Full (y1 y2 : ℕ × List ℕ × ℕ) : Prop := ∀ q < y1.2.2, Reach y1 q ∧ Reach y2 q

/-- Every old coordinate of the factor is reached by one of the selections. -/
def Part (y1 y2 : ℕ × List ℕ × ℕ) : Prop := ∀ q < y1.2.2, Reach y1 q ∨ Reach y2 q

/-- Aligned factor data, all of them `Full`. -/
def AllFull : List (ℕ × List ℕ × ℕ) → List (ℕ × List ℕ × ℕ) → Prop
  | [], [] => True
  | y1 :: l1, y2 :: l2 => y1.2.2 = y2.2.2 ∧ Full y1 y2 ∧ AllFull l1 l2
  | _, _ => False

/-- Aligned factor data, all `Full` except at most one `Part`. -/
def CovL : List (ℕ × List ℕ × ℕ) → List (ℕ × List ℕ × ℕ) → Prop
  | [], [] => True
  | y1 :: l1, y2 :: l2 => y1.2.2 = y2.2.2 ∧
      ((Full y1 y2 ∧ CovL l1 l2) ∨ (Part y1 y2 ∧ AllFull l1 l2))
  | _, _ => False

theorem allFull_cover {ys1 ys2 : List (ℕ × List ℕ × ℕ)} (h : AllFull ys1 ys2) :
    pdo ys1 = pdo ys2 ∧ (∀ z < pdo ys1, ∃ k < pdn ys1, srcCL ys1 k = z) ∧
      (∀ z < pdo ys2, ∃ k < pdn ys2, srcCL ys2 k = z) := by
  have key : pdo ys1 = pdo ys2 ∧ (∀ y ∈ ys1, ∀ q < y.2.2, Reach y q) ∧
      (∀ y ∈ ys2, ∀ q < y.2.2, Reach y q) := by
    induction ys1 generalizing ys2 with
    | nil => cases ys2 with
      | nil => exact ⟨rfl, by simp, by simp⟩
      | cons _ _ => exact absurd h (by simp [AllFull])
    | cons y1 l1 ih => cases ys2 with
      | nil => exact absurd h (by simp [AllFull])
      | cons y2 l2 =>
        obtain ⟨he, hf, hr⟩ := h
        obtain ⟨h1, h2, h3⟩ := ih hr
        refine ⟨by simp only [pdo, List.map_cons, List.prod_cons] at h1 ⊢; rw [he, h1], ?_, ?_⟩
        · intro y hy q hq
          rcases List.mem_cons.1 hy with rfl | hy
          · exact (hf q hq).1
          · exact h2 y hy q hq
        · intro y hy q hq
          rcases List.mem_cons.1 hy with rfl | hy
          · exact (hf q (he ▸ hq)).2
          · exact h3 y hy q hq
  exact ⟨key.1, srcCL_cover1 key.2.1, srcCL_cover1 key.2.2⟩

theorem srcCL_cons_eq {y : ℕ × List ℕ × ℕ} {ys : List (ℕ × List ℕ × ℕ)} {a k2 : ℕ}
    (hk2 : k2 < pdn ys) : srcCL (y :: ys) (a * pdn ys + k2) = y.2.1.getD a 0 * pdo ys + srcCL ys k2 := by
  have hP : 0 < pdn ys := lt_of_le_of_lt (Nat.zero_le _) hk2
  simp only [srcCL]
  rw [Nat.add_comm (a * pdn ys) k2, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hk2,
    zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk2]

theorem lt_pdn_cons {y : ℕ × List ℕ × ℕ} {ys : List (ℕ × List ℕ × ℕ)} {a k2 : ℕ} (ha : a < y.1)
    (hk2 : k2 < pdn ys) : a * pdn ys + k2 < pdn (y :: ys) := by
  simp only [pdn, List.map_cons, List.prod_cons]
  calc a * pdn ys + k2 < (a + 1) * pdn ys := by rw [Nat.succ_mul]; unfold pdn at hk2 ⊢; omega
    _ ≤ y.1 * pdn ys := Nat.mul_le_mul_right _ ha

/-- **Two selections cover a summand** (`CovL`). -/
theorem srcCL_cover2 {ys1 ys2 : List (ℕ × List ℕ × ℕ)} (h : CovL ys1 ys2) :
    ∀ z < pdo ys1, (∃ k < pdn ys1, srcCL ys1 k = z) ∨ (∃ k < pdn ys2, srcCL ys2 k = z) := by
  induction ys1 generalizing ys2 with
  | nil => intro z hz; exact Or.inl ⟨0, by simp [pdn], by simp [pdo] at hz; simp [srcCL, hz]⟩
  | cons y1 l1 ih =>
    cases ys2 with
    | nil => exact absurd h (by simp [CovL])
    | cons y2 l2 =>
      intro z hz
      obtain ⟨he, hrest⟩ := h
      have hpo : pdo (y1 :: l1) = y1.2.2 * pdo l1 := by simp [pdo]
      rw [hpo] at hz
      have hB : 0 < pdo l1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hz; omega
      have hq : z / pdo l1 < y1.2.2 := (Nat.div_lt_iff_lt_mul hB).2 hz
      have hr : z % pdo l1 < pdo l1 := Nat.mod_lt z hB
      have hz' : z = z / pdo l1 * pdo l1 + z % pdo l1 := (Nat.div_add_mod' z (pdo l1)).symm
      rcases hrest with ⟨hf, hc⟩ | ⟨hp, hall⟩
      · have heq : pdo l1 = pdo l2 := by
          clear ih hz hq hr hz' hB hpo
          induction l1 generalizing l2 with
          | nil => cases l2 with
            | nil => rfl
            | cons _ _ => exact absurd hc (by simp [CovL])
          | cons x1 m1 ihm => cases l2 with
            | nil => exact absurd hc (by simp [CovL])
            | cons x2 m2 =>
              obtain ⟨hxe, hxr⟩ := hc
              simp only [pdo, List.map_cons, List.prod_cons]
              rcases hxr with ⟨-, hc'⟩ | ⟨-, hall'⟩
              · have := ihm m2 hc'; unfold pdo at this; rw [hxe, this]
              · have := (allFull_cover hall').1; unfold pdo at this; rw [hxe, this]
        rcases ih hc _ hr with ⟨k2, hk2, hk2z⟩ | ⟨k2, hk2, hk2z⟩
        · obtain ⟨⟨a, ha, hqa⟩, -⟩ := hf _ hq
          refine Or.inl ⟨a * pdn l1 + k2, lt_pdn_cons ha hk2, ?_⟩
          rw [srcCL_cons_eq hk2, hqa, hk2z]; exact hz'.symm
        · obtain ⟨-, ⟨a, ha, hqa⟩⟩ := hf _ hq
          refine Or.inr ⟨a * pdn l2 + k2, lt_pdn_cons ha hk2, ?_⟩
          rw [srcCL_cons_eq hk2, hqa, hk2z, ← heq]; exact hz'.symm
      · obtain ⟨heq, hc1, hc2⟩ := allFull_cover hall
        obtain ⟨k1, hk1, hk1z⟩ := hc1 _ hr
        obtain ⟨k2, hk2, hk2z⟩ := hc2 _ (heq ▸ hr)
        rcases hp _ hq with ⟨a, ha, hqa⟩ | ⟨a, ha, hqa⟩
        · refine Or.inl ⟨a * pdn l1 + k1, lt_pdn_cons ha hk1, ?_⟩
          rw [srcCL_cons_eq hk1, hqa, hk1z]; exact hz'.symm
        · refine Or.inr ⟨a * pdn l2 + k2, lt_pdn_cons ha hk2, ?_⟩
          rw [srcCL_cons_eq hk2, hqa, hk2z, ← heq]; exact hz'.symm

end Cover

end GroupIso.Deg2.Alg3
