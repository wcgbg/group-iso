import GroupIso.ThreeTensor.Alg2.HeadFull
import GroupIso.ThreeTensor.Alg2.HeadRadical

/-!
# The head of the local step, assembled

`thm:deg3`: the test `Q/E = 0` (`headFull`, `Head.lean`), the complete transporter in
that case (`head_full_alg`, `HeadFull.lean`) and the semisimple head otherwise (`head_radical`,
`HeadRadical.lean`) give the statement of `GroupIso.ThreeTensor.Alg.deg3_head`.
-/

namespace GroupIso.ThreeTensor.Alg2

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.ThreeTensor.Alg (LocInst HeadOut HeadSpec encHeadOut)

/-- **Removing the translations of the action kernel, and the semisimple head** (`thm:deg3`): the statement of `GroupIso.ThreeTensor.Alg.deg3_head`, from `head_full_alg` and
`head_radical`. -/
theorem deg3_head_alg : ∃ alg : LocInst → HeadOut,
    ComputableInPolyTime alg LocInst.enc encHeadOut ∧ ∀ J : LocInst, J.Valid → HeadSpec J (alg J) := by
  obtain ⟨memb, hmembPT, hmemb⟩ := GroupIso.Cited.sims71_membership
  obtain ⟨full, hfullPT, hfull⟩ := head_full_alg
  obtain ⟨rad, hradPT, hrad⟩ := head_radical
  refine ⟨headAlg memb full rad, ?_, fun J hJ => ?_⟩
  · unfold headAlg
    exact ComputableInPolyTime.ite (headFull_polyTime hmembPT)
      ((Alg.sumInl' _ _).comp hfullPT) ((Alg.sumInr' _ _).comp hradPT)
  · have hmemb' : MembOK memb := fun G σ hG hσ => hmemb G σ hG hσ
    obtain ⟨ρ₀, hρ₀⟩ := hJ.base.2.2.rep
    obtain ⟨ch₀, hch₀⟩ := hJ.base.2.2.cocycle ρ₀ hρ₀
    -- the test does not depend on the lift
    have hiff : headFull memb J = true ↔ HeadFull J := by
      constructor
      · intro h ρ hρ ch hch
        exact (headFull_iff hmemb' hJ hρ hch).1 h
      · intro h
        exact (headFull_iff hmemb' hJ hρ₀ hch₀).2 (h ρ₀ hρ₀ ch₀ hch₀)
    unfold headAlg
    split_ifs with h
    · exact hfull J hJ (hiff.1 h)
    · exact hrad J hJ (fun hF => h (hiff.2 hF))

end GroupIso.ThreeTensor.Alg2
