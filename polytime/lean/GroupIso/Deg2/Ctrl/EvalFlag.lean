import GroupIso.Deg2.Alg2.Steps
import GroupIso.Deg2.R1.Find
import GroupIso.Deg2.Ctrl.EvalSplit

/-!
# Step R1 keeps at most two active factors per summand

`rewrite:step-flag` (step R1 of `rewrite:common-algorithm`) and `transport:degree-two-evaluation` ("R1 replaces active
factors by composition factors"). In the algorithm of step R1 (`Alg2.flagOf` with
`R1.findR1`, `Alg2.q1Of`, `Alg2.f1Of` with `Alg2.fibCall`):

* the quotient call `Alg2.quotCall` and the fibre call `Alg2.fibCall` keep the tensor structure
  and the bookkeeping of the parent;
* the call of the single grade `R1.gradeCall` (computed in the adapted coordinates
  `R1.bcCall`, which keep the tensor structure and the bookkeeping) has one summand, the summand
  of the grade label with each factor replaced by the module of its level, of the same kind
  (`R1.grade_kind`, `R1.gOm_gFac`). So its number of active factors is that of a summand of the
  parent (`activeLe2_gradeCall`).
-/

namespace GroupIso.Deg2.W4Eval

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.Deg2.R1
  GroupIso.Deg2.W3Eval

variable {R : RootPar} {g : CallSt} {lv : List (List ℕ)} {θ r : ℕ}

/-- **The call of the single grade keeps at most two active factors per summand.** -/
theorem activeLe2_gradeCall (hg : Pre g R) (hθ : θ < g.1.D) (ha : ActiveLe2 g) :
    ActiveLe2 (gradeCall g lv θ r) := by
  intro c hc
  rw [grade_shape, List.mem_singleton] at hc
  subst hc
  have hci := (compIdx_spec (d := g.1.d) hθ).1
  have hlen := gLen_compLen hg hθ
  have h2 : List.Forall₂ (fun x' x : Factor =>
      (kindOf (gradeCall g lv θ r) x'.idx == 0) = (kindOf g x.idx == 0))
      (gC' g θ) (g.1.shape.getD (gci g θ) []) := by
    rw [comp_eq_map_range (gci g θ), gC']
    refine List.forall₂_iff_get.2 ⟨by simp [hlen], fun t h1 _ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at h1
    have hidx : (gFac g θ t).idx < (gMods g θ).length := (gIdx_spec (gKey_mem h1)).1
    rw [grade_kind hidx, gOm_gFac hg hθ h1]
  rw [filter_length_eq_of_forall₂ h2]
  exact ha _ (getD_mem_of_lt hci [])

/-- The single-grade output of `findR1` keeps at most two active factors per summand. -/
theorem activeLe2_findR1 {f : CallSt} (hf : Pre f R)
    (hm : 1 ≤ mOf f) (ha : ActiveLe2 f) (hnone : (findR1 r f).1 = none) :
    ActiveLe2 (findR1 r f).2 := by
  have had := adData_ok hf
  obtain ⟨hbc, hadp⟩ := bcCall_ok hf had
  set J := bcCall f (adData f) with hJ
  set lv := levsOf (adData f) with hlv
  have hmJ : 1 ≤ mOf J := hbc.m_eq ▸ hm
  have haJ : ActiveLe2 J := ha
  unfold findR1 at hnone ⊢
  rw [← hJ, ← hlv] at hnone ⊢
  cases hmid : midθ J (kaps J lv) with
  | some θ => rw [hmid] at hnone; simp at hnone
  | none =>
    simp only [Option.elim_none]
    obtain ⟨θ, hθ⟩ := jumpθ_isSome hbc.pre hadp hmJ hmid
    rw [hθ, Option.getD_some]
    exact activeLe2_gradeCall hbc.pre (jumpθ_ok hbc.pre hθ).lt haJ

end GroupIso.Deg2.W4Eval
