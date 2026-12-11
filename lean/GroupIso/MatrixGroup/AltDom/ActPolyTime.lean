import GroupIso.MatrixGroup.AltDom.ActPolyParts

/-!
# `thm:alternating-dominant-actions`, item 2: polynomial time of the alternating actions

`thm:alternating-dominant-actions`. The algorithm `actAlg` runs in polynomial time given its three parameters
(the block action, the point transporter and the realisation): it makes `O(t^2)` transporter calls,
`t` realisation calls on instances of polynomial size, and list operations on vectors of length
`d` and matrices of size at most the total auxiliary dimension, which is polynomial in the encoded
length of the realisation outputs (in unary). Proved from the compositional certificates of
`GroupIso.MatrixGroup.AltDom.ActPolyParts` (`W5AltDom.altList_polyTime'` for the block data,
`W5AltDom.genMat_polyTime'` for the assembled matrices); no cited axiom.
-/

namespace GroupIso.W4AltDom

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup
open GroupIso.MatrixGroup.W3AltDom

/-- **The alternating actions run in polynomial time** (`thm:alternating-dominant-actions`): the running time of
`actAlg`, given the block action `ba`, the point transporter `tr` and the realisation `rz` in
polynomial time. The data of the alternating blocks is a map over the blocks
(`W5AltDom.altList_polyTime'`), and the matrix of each generator is a map over the generators of
`H` (`W5AltDom.genMat_polyTime'`); the total auxiliary dimension is read off the realisation
outputs, which list `a` and `m` in unary. -/
theorem actAlg_polyTime {ba : LargeCompInst × ℕ → LC.BlockOut}
    (hba : ComputableInPolyTime ba (encPair LargeCompInst.enc encUnary) LC.encBlockOut)
    {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
    (htr : ComputableInPolyTime tr (encPair PermGrp.enc (encPair encUnary encUnary))
      (encPair (encOption (encPair encPermL encPermLs)) SLP.enc))
    {rz : AltRealInst → AltRealOut} (hrz : ComputableInPolyTime rz HomogInst.enc encAltRealOut) :
    ComputableInPolyTime (actAlg ba tr rz) (encPair AltDomInst.enc (encList encBool))
      encAltPart := by
  have hJ : ComputableInPolyTime (fun x : AltDomInst × List Bool => x.1)
      (encPair AltDomInst.enc (encList encBool)) AltDomInst.enc := fst _ _
  have halt := W5AltDom.altList_polyTime' hba htr hrz hJ (snd _ _)
  have hJ' : ComputableInPolyTime (fun q : (AltDomInst × List Bool) × ℕ => q.1.1)
      (encPair (encPair AltDomInst.enc (encList encBool)) encUnary) AltDomInst.enc :=
    (fst _ _).comp (fst _ _)
  have hgen := W5AltDom.genMat_polyTime' hba htr hrz hJ' (halt.comp (fst _ _)) (snd _ _)
  have hn : ComputableInPolyTime (fun x : AltDomInst × List Bool =>
      List.range x.1.base.base.gens.length) (encPair AltDomInst.enc (encList encBool))
      (encList encUnary) := by
    have := W5AltDom.mgGens_polyTime' (W5AltDom.lcBase_polyTime' (W5AltDom.altBase_polyTime' hJ))
    exact range.comp ((length_list _).comp this)
  have hmats := mapWithInput (f := fun (x : AltDomInst × List Bool) (j : ℕ) =>
    genMat ba tr rz x.1 (altList ba tr rz x.1 x.2) j) hn hgen
  exact halt.prod hmats

end GroupIso.W4AltDom
