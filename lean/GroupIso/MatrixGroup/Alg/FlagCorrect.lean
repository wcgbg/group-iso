import GroupIso.MatrixGroup.Alg.BlockSpec

/-!
# `thm:group-1`: correctness of the algorithm

`flagAlg_spec`: on valid instances, the output of `flagAlg` meets `FlagOut.Spec` (`thm:group-1`): the flag is an invariant composition flag (`flagL_spec`) whose graded kernel is
`O_p(H)` (`thm_group_1_kernel`), and the blocks of each factor are permuted transitively with
irreducible, linearly primitive stabilisers (`layerBlocks_spec`).
-/

namespace GroupIso.MatrixGroup.Alg

open GroupIso.GroupIsoSec.ModAlg

variable {p d : ℕ}

theorem flag_eq_lower (F : List (List FVec)) (X : List (List (List FVec))) (i : ℕ) :
    FlagOut.flag p d (F, X) i = vecSpan p d (([] :: F).getD i []) := by
  cases i with
  | zero => simp [FlagOut.flag, vecSpan, spanVecs]
  | succ i => simp [FlagOut.flag]

theorem flag_eq_upper (F : List (List FVec)) (X : List (List (List FVec))) (i : ℕ) :
    FlagOut.flag p d (F, X) (i + 1) = vecSpan p d (F.getD i []) := by
  simp [FlagOut.flag]

theorem flagOutOf_getD (budget : ℕ) (gens : List FMat) (F : List (List FVec)) {i : ℕ}
    (hi : i < F.length) : (flagOutOf p d budget gens F).2.getD i [] =
      layerBlocks p d budget gens (([] :: F).getD i []) (F.getD i []) := by
  simp only [flagOutOf]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

/-- **Correctness of the algorithm of `thm:group-1`**. -/
theorem flagAlg_spec (I : MatGrpInst) (hI : I.Valid) : FlagOut.Spec I.p I.d (flagAlg I) I.H := by
  have : Fact I.p.Prime := ⟨hI.prime⟩
  set F := flagL I.p I.d I.budget I.gens with hF
  have hout : flagAlg I = flagOutOf I.p I.d I.budget I.gens F := rfl
  obtain ⟨hflag, hbasis⟩ := flagL_spec I.gens hI.gens hI.budget
    (flagOutOf I.p I.d I.budget I.gens F).2
  have hlen : FlagOut.len (flagAlg I) = F.length := rfl
  -- the hypotheses of each factor
  have hlayer : ∀ i < F.length,
      IsInvariant I.H (vecSpan I.p I.d (([] :: F).getD i [])) ∧
      IsInvariant I.H (vecSpan I.p I.d (F.getD i [])) ∧
      IsIrreducibleRel I.H (vecSpan I.p I.d (([] :: F).getD i [])) (vecSpan I.p I.d (F.getD i [])) := by
    intro i hi
    have h1 := hflag.invariant i hi.le
    have h2 := hflag.invariant (i + 1) hi
    have h3 := hflag.irreducible i hi
    rw [flag_eq_lower] at h1 h3
    rw [flag_eq_upper] at h2 h3
    exact ⟨h1, h2, h3⟩
  have hspec : ∀ i < F.length, _ := fun i hi =>
    layerBlocks_spec (budget := I.budget) hI.gens hI.budget (hlayer i hi).1 (hlayer i hi).2.1
      (hlayer i hi).2.2
  rw [hout]
  refine ⟨⟨fun l hl v hv => (hbasis l hl).wf v hv, fun l hl l' hl' v hv => ?_⟩, hflag,
    thm_group_1_kernel I.H hflag, by simp [flagOutOf, FlagOut.len], fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi a ha => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    exact (hspec i (List.mem_range.1 hi)).2.2.2.2 l' hl' v hv
  · have hi' : i < F.length := hi
    unfold FlagOut.nblocks FlagOut.block
    rw [flagOutOf_getD (p := I.p) (d := I.d) I.budget I.gens F hi', flag_eq_lower, flag_eq_upper]
    exact (hspec i hi).1
  · have hi' : i < F.length := hi
    unfold FlagOut.nblocks FlagOut.block
    rw [flagOutOf_getD (p := I.p) (d := I.d) I.budget I.gens F hi', flag_eq_lower]
    exact (hspec i hi).2.1
  · have hi' : i < F.length := hi
    unfold FlagOut.nblocks FlagOut.block
    rw [flagOutOf_getD (p := I.p) (d := I.d) I.budget I.gens F hi', flag_eq_lower]
    exact (hspec i hi).2.2.1
  · have hi' : i < F.length := hi
    unfold FlagOut.nblocks at ha
    unfold FlagOut.block
    rw [flagOutOf_getD (p := I.p) (d := I.d) I.budget I.gens F hi'] at ha ⊢
    rw [flag_eq_lower]
    exact (hspec i hi).2.2.2.1 a ha

end GroupIso.MatrixGroup.Alg
