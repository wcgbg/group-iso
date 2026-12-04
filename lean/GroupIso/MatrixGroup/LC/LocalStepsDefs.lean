import GroupIso.MatrixGroup.LC.Block

/-!
# `thm:large-component`, item 1: the block group in the list representation

`matrix:step-2-large-local-components-diagonal-links` (`P_s`, the image of the block stabiliser) and `thm:group-1`. The output format
and the specification of the sub-step `GroupIso.MatrixGroup.LC.block_action`, moved unchanged
from `GroupIso.MatrixGroup.LC.LocalSteps` so that the algorithms proving the sub-steps
(`MatrixGroup/LC/LocalBlk*.lean`) can use them:

* `BlockOut`, `encBlockOut`: basis vectors of `U_s` modulo `L_s`, lifts, their matrices on the
  block, and `|P_s|`;
* `basOf`: the decoded basis vectors;
* `BlockSpec`: the specification of the block action.
-/

namespace GroupIso.MatrixGroup.LC

open Turing.MultiTapeTM

/-- The output of `block_action`: basis vectors of `U_s` modulo `L_s`, lifts in `H` generating
the stabiliser modulo the block kernel, their matrices on the block, and `|P_s|`. -/
abbrev BlockOut : Type := List FVec × List FMat × List FMat × ℕ

/-- The encoding of `BlockOut` (the order in binary). -/
noncomputable abbrev encBlockOut : BlockOut ↪ List Bool :=
  encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFMat)
    (encPair (encList QTMTInst.encFMat) encNat))

/-- The decoded basis vectors of a block output. -/
noncomputable def basOf (p d : ℕ) (b : BlockOut) : Fin b.1.length → Vec p d :=
  fun k => decVec (decFp p) d b.1[k]

variable {p d : ℕ}

/-- **Specification of the block action** (`matrix:step-2-large-local-components-diagonal-links`, `thm:group-1`) for the block `U/L`:
the listed vectors are a basis of `U` modulo `L` (`d_s` of them, spanning modulo `L`); the listed
lifts lie in `H` and generate `Stab_H(U)` together with the block kernel; the listed matrices are
invertible `d_s × d_s` matrices, the `j`-th being the action of the `j`-th lift on `U/L` in these
coordinates; and the last entry is `|P_s|`, the order of the group they generate. -/
structure BlockSpec (H : Subgroup (GLin (ZMod p) (Vec p d))) (L U : Submodule (ZMod p) (Vec p d))
    (b : BlockOut) : Prop where
  wf : ∀ v ∈ b.1, WellFormedVec p 1 d v
  dim : b.1.length = Module.finrank (ZMod p) U - Module.finrank (ZMod p) L
  span : L ⊔ vecSpan p d b.1 = U
  lifts : LiftsOK p d H b.2.1
  gen : matGroup p d b.2.1 ⊔ blockKer H L U = stabSub H U
  len : b.2.2.1.length = b.2.1.length
  mats : ∀ M ∈ b.2.2.1, MatOK p b.1.length M
  rel : ∀ j (hj : j < b.2.1.length) (y : Vec p b.1.length),
    matLin p d b.2.1[j] (liftL (basOf p d b) y) -
      liftL (basOf p d b) (matLin p b.1.length (b.2.2.1.getD j []) y) ∈ L
  ord : b.2.2.2 = Nat.card (matGroup p b.1.length b.2.2.1)

end GroupIso.MatrixGroup.LC
