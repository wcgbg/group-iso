import GroupIso.Deg2.W10Shifts.ShTrC

/-!
# The scalar-shift tuples in characteristic two: the candidates of a summand

For `W10Shifts.combineL2_tracked` (`family:projected-equation-construction`), facts about the candidate basis
`basisS` of a summand of a model:

* `basisS_span`, `basisS_li`: on a tracked summand it is a basis of the span of the projections of
  the relations;
* `decMat_c0L`, `decMat_candV`: the pivot `c₀` and the candidates, read as square matrices, are
  their copies `Coord` padded by `idR`;
* `candV_inj`: distinct coefficient vectors give distinct candidates.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W6Cl GroupIso.W9Forms Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg

noncomputable section

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "V[" n "] " v => decVec (decFp R.p) n v

variable (M : ModelPres) (L : List FVec)

/-- The number of coordinates of one copy of the summand `j`. -/
abbrev mJ (j : Fin M.s) : ℕ := (M.S j).a * (M.S j).b * (M.S j).field.deg

theorem getD_S (j : Fin M.s) : M.summands.getD j defS = M.S j := List.getD_eq_getElem _ _ j.2

omit hR in
theorem basisS_eq (j : Fin M.s) :
    basisS R.p M.summands L j =
      if trk (M.S j) then FpLA.spanBasis R.p (mJ M j) (projS M.summands L j) else [] := by
  simp only [basisS, getD_S]
  rfl

theorem basisS_span (j : Fin M.s) (htrk : trk (M.S j) = true) :
    spanVecs (decFp R.p) (mJ M j) (basisS R.p M.summands L j) =
      spanVecs (decFp R.p) (mJ M j) (projS M.summands L j) := by
  rw [basisS_eq, ite_eq_left htrk, FpLA.spanBasis_span]

theorem li_of_eq {n : ℕ} {l l' : List FVec} (h : l = l')
    (hl : LinearIndependent (ZMod R.p) fun t : Fin l.length => V[n] l[t]) :
    LinearIndependent (ZMod R.p) fun t : Fin l'.length => V[n] l'[t] := by
  subst h; exact hl

theorem basisS_li (j : Fin M.s) :
    LinearIndependent (ZMod R.p) fun t : Fin (basisS R.p M.summands L j).length =>
      V[mJ M j] (basisS R.p M.summands L j)[t] := by
  by_cases htrk : trk (M.S j) = true
  · refine li_of_eq (by rw [basisS_eq, ite_eq_left htrk])
      (FpLA.spanBasis_linearIndependent (p := R.p) (mJ M j) (projS M.summands L j))
  · refine li_of_eq (show ([] : List FVec) = _ by rw [basisS_eq, ite_eq_right htrk]) ?_
    have : IsEmpty (Fin ([] : List FVec).length) := by simp only [List.length_nil]; infer_instance
    exact linearIndependent_empty_type

omit hR in
theorem trk_of_actS {j : Fin M.s} (h : actS R.p M.summands L j = true) : trk (M.S j) = true := by
  by_contra htrk
  simp only [actS, basisS_eq M L j, ite_eq_right htrk, List.length_nil, lt_self_iff_false,
    decide_false, Bool.false_eq_true] at h

/-- On an inactive tracked summand the projections span zero. -/
theorem span_eq_bot_of_not_actS {j : Fin M.s} (htrk : trk (M.S j) = true)
    (h : actS R.p M.summands L j = false) :
    spanVecs (decFp R.p) (mJ M j) (projS M.summands L j) = ⊥ := by
  rw [← basisS_span M L j htrk]
  have : basisS R.p M.summands L j = [] := by
    simp only [actS, decide_eq_false_iff_not, not_lt, Nat.le_zero, List.length_eq_zero_iff] at h
    exact h
  rw [this]
  unfold spanVecs
  simp

omit hR in
theorem decVec_sliceL_zero {n : ℕ} (u : FVec) : (V[n] (sliceL u 0 n)) = V[n] u := by
  funext k
  simp only [decVec]
  rw [sliceL_getD _ _ _ _ k.2, Nat.zero_add]

variable [∀ j, Fact (M.S j).field.p.Prime] [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

/-- **The pivot** `c₀` read as a square matrix. -/
theorem decMat_c0L (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p) (j : Fin M.s)
    (hab : (M.S j).a ≤ (M.S j).b) :
    decMat (M.S j).field.dec (M.S j).a (M.S j).a (c0L R.p M.summands L j) =
      Coord R.p (M.S j) (V[mJ M j] ((basisS R.p M.summands L j).getD 0 [])) *
        (idR (M.S j).a (M.S j).b)ᵀ := by
  have e : c0L R.p M.summands L j = xMat ((basisS R.p M.summands L j).getD 0 []) 0 (M.S j).a
      (M.S j).b (degL (M.S j)) := by
    simp only [c0L, getD_S]
  rw [e, decMat_xMat_slice (M.S j) (hfield j).1 (hfield j).2 _ 0 hab, decVec_sliceL_zero]

/-- **A candidate** read as a square matrix. -/
theorem decMat_candV (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p) (j : Fin M.s)
    (hab : (M.S j).a ≤ (M.S j).b) (co : FVec) :
    decMat (M.S j).field.dec (M.S j).a (M.S j).a
        (xMat (candV R.p M.summands L j co) 0 (M.S j).a (M.S j).b (degL (M.S j))) =
      Coord R.p (M.S j) (V[mJ M j] (candV R.p M.summands L j co)) *
        (idR (M.S j).a (M.S j).b)ᵀ := by
  rw [decMat_xMat_slice (M.S j) (hfield j).1 (hfield j).2 _ 0 hab, decVec_sliceL_zero]

omit [∀ j, Fact (M.S j).field.p.Prime] [∀ j, Fact (Irreducible (M.S j).field.toPoly)] in
theorem candV_dec (j : Fin M.s) (co : FVec) :
    (V[mJ M j] (candV R.p M.summands L j co)) =
      ∑ t : Fin (basisS R.p M.summands L j).length,
        (V[(basisS R.p M.summands L j).length] co) t • V[mJ M j] (basisS R.p M.summands L j)[t] :=
            by
  have e : candV R.p M.summands L j co = combo R.p (mJ M j) co (basisS R.p M.summands L j) := by
    simp only [candV, getD_S]; rfl
  rw [e, combo_dec]

omit [∀ j, Fact (M.S j).field.p.Prime] [∀ j, Fact (Irreducible (M.S j).field.toPoly)] in
theorem candV_mem (j : Fin M.s) (co : FVec) :
    (V[mJ M j] (candV R.p M.summands L j co)) ∈
      spanVecs (decFp R.p) (mJ M j) (basisS R.p M.summands L j) := by
  rw [candV_dec]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨_, List.getElem_mem _, rfl⟩

omit hR in
/-- Digit vectors are determined by their decoding. -/
theorem digit_eq {k : ℕ} {u u' : FVec} (hu : u.length = k ∧ ∀ e ∈ u, ∃ c < R.p, e = [c])
    (hu' : u'.length = k ∧ ∀ e ∈ u', ∃ c < R.p, e = [c]) (h : (V[k] u) = V[k] u') : u = u' := by
  refine List.ext_getElem (hu.1.trans hu'.1.symm) fun t h1 h2 => ?_
  obtain ⟨c, hc, hce⟩ := hu.2 _ (List.getElem_mem h1)
  obtain ⟨c', hc', hce'⟩ := hu'.2 _ (List.getElem_mem h2)
  have := congrFun h ⟨t, hu.1 ▸ h1⟩
  simp only [decVec, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, hce, hce',
    decFp, List.headD_cons] at this
  have hv := congrArg ZMod.val this
  rw [ZMod.val_cast_of_lt hc, ZMod.val_cast_of_lt hc'] at hv
  rw [hce, hce', hv]

omit [∀ j, Fact (M.S j).field.p.Prime] [∀ j, Fact (Irreducible (M.S j).field.toPoly)] in
/-- **Distinct coefficient vectors give distinct candidates.** -/
theorem candV_inj (j : Fin M.s) {co co' : FVec}
    {budget : ℕ} (hco : co ∈ allVecs R.p (basisS R.p M.summands L j).length budget)
    (hco' : co' ∈ allVecs R.p (basisS R.p M.summands L j).length budget)
    (h : (V[mJ M j] (candV R.p M.summands L j co)) = V[mJ M j] (candV R.p M.summands L j co')) :
    co = co' := by
  refine digit_eq (mem_allVecs_digit hco) (mem_allVecs_digit hco') ?_
  rw [candV_dec, candV_dec] at h
  have h0 : (∑ t : Fin (basisS R.p M.summands L j).length,
      ((V[(basisS R.p M.summands L j).length] co) t -
        (V[(basisS R.p M.summands L j).length] co') t) •
        (V[mJ M j] (basisS R.p M.summands L j)[t])) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have hli := basisS_li (R := R) M L j
  have := Fintype.linearIndependent_iff.1 hli _ h0
  funext t
  exact sub_eq_zero.1 (this t)

end

end GroupIso.W10Shifts
