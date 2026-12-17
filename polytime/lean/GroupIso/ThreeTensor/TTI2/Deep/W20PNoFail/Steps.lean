import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.PCov
import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.PVal
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Kern
import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.Cands

/-!
# The patterns with at least two pairs without a failing triple: the self-dual selector

`W20PNoFail.paired_noFail_gl`, the mixed general-linear pattern (exactly two pairs paired), was
stated here; it is moved unchanged to `TTI2/Deep/W20PNoFail/GL.lean` (so that its proof can use
`TTI2/Deep/W20PNoFail/Marks.lean`, which imports this file) and proved there from the marks
`(x, φ)` with `P_{x,φ} = I - x ⊗ φ` (`tensor:mixed-general-linear-pattern`) of `TTI2/Deep/W21PGL/`.

The self-dual counterpart, the compatible field-value maps of the projected operators
(`W20PNoFail.sd_field_sys`), was stated here and is now proved in
`TTI2/Deep/W20PNoFail/SdSys.lean`.

`allPB C I`: all three pairs of arguments are paired (the self-dual pattern,
`tensor:pairing-coordinate-formulas`(i)).
-/

namespace GroupIso.W20PNoFail

open Matrix Module Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL tCall zeroC)
open GroupIso.W12Cubic (Dh)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Jz (commSub)
open GroupIso.W16Pair (ExtOut encExtOut ExtOK manyB pairB)
open GroupIso.W16T3b (lamM)
open GroupIso.W17Bal (needT slcN)
open GroupIso.W18Paired (tupM inOmM kerB jSl nZ)
open QTMTInst (encFMat encFVec)

/-- **All three pairs of arguments are paired**: the self-dual pattern
(`tensor:pairing-coordinate-formulas`(i)). -/
noncomputable def allPB (C : ℕ) (I : QTMTInst) : Bool :=
  pairB C I 0 && pairB C I 1 && pairB C I 2

end GroupIso.W20PNoFail
