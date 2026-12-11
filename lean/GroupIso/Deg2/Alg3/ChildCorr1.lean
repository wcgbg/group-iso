import GroupIso.Deg2.Alg3.ChildDefs
import GroupIso.Deg2.Alg3.LblTr

/-!
# Linear combinations and coordinate kernels over `F_p`

Supporting lemmas for the restriction of a call to `ker pr_A` (`transport:r3-selected-summands-exact-fibers`,
`transport:reset`): the decoded linear combination `lincomb` is the product of the matrix of
columns `vs` with the coefficients (`cc_lincomb`); the span of `vs` is its range (`cc_span`); and
the matrix `colsAt sl vs` is that matrix followed by the coordinate selection `sl`
(`cc_colsAt`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.GroupIsoSec.CohomAlg Matrix

section LinComb

variable {p : ℕ} [Fact p.Prime]

/-- The matrix whose columns are the decoded vectors `vs`. -/
def ccMat (p D : ℕ) (vs : List FVec) : Matrix (Fin D) (Fin vs.length) (ZMod p) :=
  fun k l => decVec (decFp p) D vs[l] k

theorem cc_vel_map (vs : List FVec) (k : ℕ) {l : ℕ} (hl : l < vs.length) :
    ((FpA.vel (vs.map fun v => v.getD k []) l : ℕ) : ZMod p) = decFp p (vs[l].getD k []) := by
  simp only [FpA.vel, decFp]
  rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map]

/-- **The decoded linear combination** is the matrix of columns `vs` applied to the coefficients. -/
theorem cc_lincomb (D : ℕ) (vs : List FVec) (lam : FVec) :
    decVec (decFp p) D (lincomb p D vs lam) =
      (ccMat p D vs).mulVec (decVec (decFp p) vs.length lam) := by
  funext k
  simp only [decVec, lincomb, Matrix.mulVec, dotProduct, ccMat]
  rw [FpA.getD_map_range _ _ k.2, FpA.decFp_singleton, FpA.cast_dotP]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cc_vel_map vs k l.2]
  rfl

/-- The span of the decoded vectors is the range of the matrix of columns. -/
theorem cc_span (D : ℕ) (vs : List FVec) :
    spanVecs (decFp p) D vs = LinearMap.range (ccMat p D vs).mulVecLin := by
  rw [Matrix.range_mulVecLin, spanVecs]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hv
    exact ⟨⟨l, hl⟩, rfl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨vs[l], List.getElem_mem _, rfl⟩

omit [Fact p.Prime] in
/-- The coordinate matrix `colsAt sl vs` is the matrix of columns followed by the selection. -/
theorem cc_colsAt {D : ℕ} {sl : List ℕ} (hlt : ∀ s ∈ sl, s < D) (vs : List FVec)
    (lam : Fin vs.length → ZMod p) :
    (decMat (decFp p) sl.length vs.length (colsAt sl vs)).mulVec lam =
      prL D sl.length sl ((ccMat p D vs).mulVec lam) := by
  funext k
  have hk : sl.getD k 0 < D := hlt _ (getD_mem_of_lt k.2 0)
  rw [prL_apply, vv, dite_eq_left hk]
  have e1 : ∀ l : Fin vs.length, ((colsAt sl vs).getD k []).getD l [] =
      vs[l].getD (sl.getD k 0) [] := fun l => by
    simp only [colsAt, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem k.2, List.getElem?_eq_getElem l.2, Option.map_some,
      Option.getD_some]
    rfl
  simp only [Matrix.mulVec, dotProduct, decMat, ccMat, decVec]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [e1 l]

theorem cc_lincomb_wf (D : ℕ) (vs : List FVec) (lam : FVec) :
    WellFormedVec p 1 D (lincomb p D vs lam) := by
  refine ⟨by simp [lincomb], fun e he => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by
    rw [List.mem_singleton.1 ha]; exact dotP_lt (Fact.out : p.Prime).pos _ _ _⟩

theorem cc_spanVecs_append (D : ℕ) (l1 l2 : List FVec) :
    spanVecs (decFp p) D (l1 ++ l2) = spanVecs (decFp p) D l1 ⊔ spanVecs (decFp p) D l2 := by
  unfold spanVecs
  rw [← Submodule.span_union]
  congr 1
  ext w
  simp only [List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨v, hv | hv, rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, Or.inl hv, rfl⟩
    · exact ⟨v, Or.inr hv, rfl⟩

theorem cc_length_le_of_li {D : ℕ} {vs : List FVec}
    (h : LinearIndependent (ZMod p) fun i : Fin vs.length => decVec (decFp p) D vs[i]) :
    vs.length ≤ D := by
  have := h.fintype_card_le_finrank
  simpa using this

end LinComb

end GroupIso.Deg2.Alg3
