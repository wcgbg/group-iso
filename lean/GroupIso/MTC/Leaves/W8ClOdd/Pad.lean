import GroupIso.MTC.Leaves.W7.SQGluePolyTime

/-!
# Padding an instance of the semisimple step with a unary budget

For `GroupIso.W7ClOdd.ssq_odd` (`linear:represented-algebra-outputs`, bound `linear:represented-algebra-outputs`). The odd-characteristic
semisimple step on a fixed factor runs in time polynomial in `|K_j|^{a_j}` (it enumerates vectors
of the natural module `K_j^{a_j}`), so its instance carries a unary budget. `padQ y b` appends
`b` zero elements to the spanning list `gens` (and to `stars`): the algebra, the involution and
the specification are unchanged (`svalid_padQ`, `spec_of_padQ`), and `gens.length` serves as the
budget.
-/

namespace GroupIso.W8ClOdd

open GroupIso.MTC.Leaves GroupIso.W7MTC Turing.MultiTapeTM

/-- The instance `y` with `b` zero elements appended to `gens` and to `stars`. -/
def padQ (y : StarQInst) (b : ℕ) : StarQInst :=
  ⟨y.p, y.sizes, y.fields, y.gens ++ List.replicate b [], y.stars ++ List.replicate b [], y.h⟩

variable {y : StarQInst} {b : ℕ}

theorem getD_append_replicate {α : Type*} (L : List α) (d : α) (b l : ℕ) :
    (L ++ List.replicate b d).getD l d = L.getD l d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hl : l < L.length
  · rw [List.getElem?_append_left hl]
  · push Not at hl
    rw [List.getElem?_append_right hl, List.getElem?_eq_none hl, List.getElem?_replicate]
    split_ifs <;> rfl

theorem length_padQ_gens : (padQ y b).gens.length = y.gens.length + b := by
  simp [padQ]

theorem decT_padQ (Z : List FMat) : (padQ y b).decT Z = y.decT Z := rfl

/-- The involution conditions are those of `y` (when `stars` is not longer than `gens`). -/
theorem invOK_padQ_iff (hlen : y.stars.length ≤ y.gens.length) (τ : y.Target →+ y.Target) :
    (padQ y b).InvOK τ ↔ y.InvOK τ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun l hl => ?_, h2⟩
    have := h1 l (by rw [length_padQ_gens]; omega)
    simp only [padQ, getD_append_replicate] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun l hl => ?_, h2⟩
    simp only [padQ, getD_append_replicate]
    by_cases hl' : l < y.gens.length
    · exact h1 l hl'
    · push Not at hl'
      rw [List.getD_eq_default _ _ hl', List.getD_eq_default _ _ (hlen.trans hl')]
      change τ (y.decT []) = y.decT []
      have h0 : y.decT [] = 0 := by
        funext k
        rw [decT_apply]
        exact decMat_nil _ _
      rw [h0, map_zero]

/-- Padding preserves validity. -/
theorem svalid_padQ (hlen : y.stars.length ≤ y.gens.length) (hy : SValid y) :
    SValid (padQ y b) := by
  obtain ⟨hp, hf, ha, hF, hspan, τ, hτ, hu, hh⟩ := hy
  refine ⟨hp, hf, ha, hF, fun z => ?_, τ, (invOK_padQ_iff hlen τ).2 hτ, hu, hh⟩
  obtain ⟨c, hc⟩ := hspan z
  let c' : ℕ → ℕ := fun l => if h : l < y.gens.length then c ⟨l, h⟩ else 0
  refine ⟨fun l => c' l, ?_⟩
  rw [← hc]
  change ∑ l : Fin (padQ y b).gens.length, c' l • y.decT ((padQ y b).gens.getD l []) = _
  rw [Fin.sum_univ_eq_sum_range (fun l => c' l • y.decT ((padQ y b).gens.getD l [])),
    length_padQ_gens, Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range b) (fun l _ => by simp [c']), add_zero,
    ← Fin.sum_univ_eq_sum_range (fun l => c' l • y.decT ((padQ y b).gens.getD l []))]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [c', dite_eq_left l.isLt, padQ, getD_append_replicate]

/-- The specification transfers back from the padded instance. -/
theorem spec_of_padQ (hlen : y.stars.length ≤ y.gens.length) {out : StarQOut}
    (h : (padQ y b).Spec out) : y.Spec out := fun τ hτ =>
  h τ ((invOK_padQ_iff hlen τ).2 hτ)

/-! ### Polynomial time -/

theorem replicate_nil_polyTime :
    ComputableInPolyTime (fun b : ℕ => List.replicate b ([] : List FMat))
    encUnary (encList (encList QTMTInst.encFMat)) := by
  polytime

theorem padTuple_polyTime : ComputableInPolyTime
    (fun z : StarQInst.Tuple × ℕ => ((z.1.1, z.1.2.1, z.1.2.2.1,
      z.1.2.2.2.1 ++ List.replicate z.2 [], z.1.2.2.2.2.1 ++ List.replicate z.2 [],
      z.1.2.2.2.2.2) : StarQInst.Tuple))
    (encPair StarQInst.encTuple encUnary) StarQInst.encTuple := by
  polytime

theorem padQ_polyTime : ComputableInPolyTime (fun z : StarQInst × ℕ => padQ z.1 z.2)
    (encPair StarQInst.enc encUnary) StarQInst.enc := by
  have hs : ComputableInPolyTime StarQInst.equivTuple.symm StarQInst.encTuple StarQInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [StarQInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have ht : ComputableInPolyTime (fun z : StarQInst × ℕ => (StarQInst.equivTuple z.1, z.2))
      (encPair StarQInst.enc encUnary) (encPair StarQInst.encTuple encUnary) :=
    (equivTuple_polyTime.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  exact hs.comp (padTuple_polyTime.comp ht)

end GroupIso.W8ClOdd
