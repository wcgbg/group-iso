import GroupIso.Deg2.R2.ConvDropOK

/-!
# The conversion: deleting unused converted factors

`rewrite:step-flag` ("delete unused factors") and `transport:charge-conversion-dimension-it-removes`. The statement `conv_drop` moved here,
unchanged, from `Deg2/R2/ConvDrop.lean` (which keeps its specification `DropOK`), so that it can
import the files of its proof: `Deg2/R2/ConvDropDef.lean` (the algorithm `dropCall` and its
polynomial time), `Deg2/R2/ConvDropRel.lean` (the relation to the old call) and
`Deg2/R2/ConvDropOK.lean` (correctness).
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-- **Deleting unused active factors** (a step of the conversion: `rewrite:step-flag`, `transport:charge-conversion-dimension-it-removes`). Given a call `f` and flags `del` marking active factor modules that occur in no
tensor summand, the call with these modules deleted and the factors of the tensor summands
renumbered is computable in polynomial time. The tensor module, `N`, `P`, the translations and
the points are unchanged (the summands keep their factors, with new indices), so the group, the
transporter and `m` are unchanged; the deleted modules are active, so `v` decreases and `b` does
not change.

Proved (moved here unchanged from `Deg2/R2/ConvDrop.lean`): the algorithm is `dropCall`
(`Deg2/R2/ConvDropDef.lean`), with its certificate `dropCall_polyTime` and its correctness
`dropOK` (`Deg2/R2/ConvDropOK.lean`). -/
theorem conv_drop : ∃ drop : CallSt × List Bool → CallSt,
    ComputableInPolyTime drop (encPair encCallSt (encList encBool)) encCallSt ∧
      ∀ R : RootPar, ∀ f del, Pre f R →
        (∀ i < nmod f, del.getD i false = true → kindOf f i = 0 ∧ usedB f i = false) →
        DropOK R f del (drop (f, del)) :=
  ⟨dropCall, dropCall_polyTime, fun _ _ _ hf hdel => dropOK ⟨hf, hdel⟩⟩

end GroupIso.Deg2.W3Convert
