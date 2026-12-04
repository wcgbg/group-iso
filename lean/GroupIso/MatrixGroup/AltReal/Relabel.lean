import GroupIso.MatrixGroup.AltReal.Stars

/-!
# `app:matrix-alternating-realization`: the letter permutations of the genuine candidate

`app:matrix-alternating-realization`. With the letters of the genuine candidate listed in the order of `starsOf`
(the relabelling `lamI`), the letter permutation computed for an element `s` of `S` is
`lamI ∘ ι s ∘ lamI⁻¹` (`actSt_permRep`).
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup GroupIso.GroupIsoSec.ModAlg Matrix

variable {p : ℕ} [Fact p.Prime]

section Genuine

variable {n a m : ℕ} {gS : List FMat} {ι : matGroup p n gS ≃* alternatingGroup (Fin a)}
  {ε : Tens p a m →ₗ[ZMod p] Vec p n} {hm : 0 < m} {O G : List FVec}
  {hlen : (starsOf p n O G).length = a} {hmem : ∀ j, Tst ε hm O j ∈ starsOf p n O G}
  {hinj : Function.Injective (Tst ε hm O)}

theorem lamI_val (j : Fin a) :
    (lamI ε hm O G hlen hmem hinj j : ℕ) =
      @List.idxOf _ instBEqOfDecidableEq (Tst ε hm O j) (starsOf p n O G) := rfl

theorem getD_starsOf (i : Fin a) :
    (starsOf p n O G).getD i [] = Tst ε hm O ((lamI ε hm O G hlen hmem hinj).symm i) := by
  set j := (lamI ε hm O G hlen hmem hinj).symm i
  have hj : (lamI ε hm O G hlen hmem hinj j : ℕ) = i := by simp [j]
  rw [lamI_val] at hj
  have hlt := @List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ (hmem j)
  rw [List.getD_eq_getElem _ _ (by omega)]
  have := @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _ hlt
  simp only [hj] at this
  exact this

theorem actSt_permRep (h : GenPres (matGroup p n gS) ι ε)
    (hO : ∀ z, z ∈ O ↔ ∃ j k, j ≠ k ∧ z = encV (root ε hm j k))
    {x : FMat} (s : matGroup p n gS)
    (hs : ((s : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) = matLin p n x) :
    PermRep a (actSt p n O (starsOf p n O G) x)
      (lamI ε hm O G hlen hmem hinj * (ι s : Equiv.Perm (Fin a)) *
        (lamI ε hm O G hlen hmem hinj)⁻¹) := by
  refine ⟨by simp [actSt, hlen], fun i => ?_⟩
  simp only [actSt]
  rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map, List.getElem_range,
    getD_starsOf i, imgC_Tst hm hO h s hs]
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  rw [lamI_val]

end Genuine

end GroupIso.W4AltDom
