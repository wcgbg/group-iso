import GroupIso.Deg2.Alg3.Steps
import GroupIso.Deg2.Ctrl.Defs

/-!
# Step R3 keeps at most two active factors per summand

`rewrite:step-split` (step R3(c) of `rewrite:common-algorithm`) and `transport:degree-two-evaluation` ("R3 only selects
summands of auxiliary factors"). The children of step R3 (`Alg3.qsAlg`, `Alg3.fsAlg`) are label
projections `Alg3.lblCall` of calls with the tensor structure and bookkeeping of the parent. A
summand of a label projection is a kept summand of the parent with its factors relabelled, and a
relabelled factor names a module of the same kind (`Alg3.lp_kind`, `Alg3.compRel_newComp`). So
the number of active factors of each summand is unchanged (`activeLe2_lblCall`).
-/

namespace GroupIso.Deg2.W4Eval

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.Deg2.W3Eval

/-- Related components whose factors have kinds of the same nullity have the same number of
active factors. -/
theorem filter_length_eq_of_forall₂ {k k' : ℕ → ℕ} {c' c : Component}
    (h : List.Forall₂ (fun x' x : Factor => (k' x'.idx == 0) = (k x.idx == 0)) c' c) :
    (c'.filter fun x => k' x.idx == 0).length = (c.filter fun x => k x.idx == 0).length := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    rename_i a b _ _
    simp only [List.filter_cons, hab]
    split <;> simp [ih]

variable {r : ℕ} {g : CallSt} {i : ℕ} {S : List (ℕ × ℕ)}

/-- **A label projection keeps at most two active factors per summand.** -/
theorem activeLe2_lblCall (hp : PlanOK g) (ha : ActiveLe2 g) : ActiveLe2 (lblCall r g i S) := by
  intro c hc
  rw [lp_shape] at hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hc1, hk⟩ := lp_mem_K.1 hc0
  have hrel := compRel_newComp hp hc1 hk
  have h2 : List.Forall₂ (fun x' x : Factor =>
      (kindOf (lblCall r g i S) x'.idx == 0) = (kindOf g x.idx == 0))
      (newComp g i S c0) (g.1.shape.getD c0 []) := by
    rw [comp_eq_map_range c0, newComp]
    refine List.forall₂_iff_get.2 ⟨by simp, fun t h1 _ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at h1
    have hm := key_mem hp hc1 hk h1
    rw [lp_kind (newIdx_lt hm), lpKey, newIdx_getD hm]
  rw [filter_length_eq_of_forall₂ h2]
  exact ha _ (getD_mem_of_lt hc1 [])

/-- The quotient child of step R3 keeps at most two active factors per summand. -/
theorem activeLe2_qsAlg {memb : PermGrp × List ℕ → Option SLP} {f : CallSt} (hp : PlanOK f)
    (ha : ActiveLe2 f) (x : SelData) (rl : List ℕ) :
    ActiveLe2 (qsAlg memb r (f, x, rl)) :=
  activeLe2_lblCall (g := g1Of memb f x.2.2 rl) ⟨hp.1, hp.2, hp.3⟩ ha

/-- The fibre child of step R3 keeps at most two active factors per summand. -/
theorem activeLe2_fsAlg {memb : PermGrp × List ℕ → Option SLP} {f : CallSt} (hp : PlanOK f)
    (ha : ActiveLe2 f) (x : SelData) (rl : List ℕ) (ans : List ℕ × List (List ℕ)) :
    ActiveLe2 (fsAlg memb r (f, x, rl, ans)) :=
  activeLe2_lblCall (g := corrCall (fibCall memb (g1Of memb f x.2.2 rl, faOf f x.1 x.2.1, ans))
    (srcAOf f x.1 x.2.1)) ⟨hp.1, hp.2, hp.3⟩ ha

end GroupIso.Deg2.W4Eval
