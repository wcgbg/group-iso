import GroupIso.MatrixGroup.LC.LocalStepsDefs
import GroupIso.MatrixGroup.LC.LocalBlkCorrect
import GroupIso.MatrixGroup.LC.LocalBlkPolyTime

/-!
# `thm:large-component`, item 1: the block group and lifts

`matrix:step-2-large-local-components-diagonal-links` (`P_i`, the image of the block stabiliser), `sec:matrix-group` and `app:matrix-operations`
(permutation-group operations with words in the original generators, additional actions on a
disjoint union) and `thm:group-1` (block stabilisers from the action on the blocks). Two algorithmic
sub-steps of the local construction (`GroupIso.MatrixGroup.LC.local_component`), both proved:

* `block_action`: for a block `W_s = U_s/L_s`, a basis of `U_s` modulo `L_s`, lifts generating
  `Stab_H(U_s)` modulo the block kernel, their matrices on the block (generators of
  `P_s ≤ GL(d_s, p)`) and `|P_s|` (`BlockSpec`, in `GroupIso.MatrixGroup.LC.LocalStepsDefs`).
  Proved from `Cited.sims71_pointwiseStabilizer` and `Cited.sims71_order`.
* `lift_gens`: lifts to `Stab_H(U_s)` of listed elements of `P_s`. Proved from
  `Cited.sims71_membership`.

The algorithms, their polynomial time and their correctness are in
`MatrixGroup/LC/LocalBlk*.lean` (namespace `GroupIso.MatrixGroup.W3Local`).
-/

namespace GroupIso.MatrixGroup.LC

open Turing.MultiTapeTM

/-- **The block action** (`matrix:step-2-large-local-components-diagonal-links`; proof `thm:group-1`, `app:matrix-operations`). Given
`H ≤ GL(d, p)`, the decompositions of `thm:group-1` and a block index `s`, a basis of `U_s`
modulo `L_s`, lifts generating the block stabiliser modulo the block kernel, their matrices on
the block and the order `|P_s|` are computable in time `p^{O(d)}·poly(insize)`.

Proof (`W3Local.blockAlg`). `H` permutes its `t ≤ d` blocks (`FlagOut.Spec.permuted`; the blocks
are distinct subspaces, `W3Local.U_injective`). The pairs `(h, π h)`, with `π h` the permutation
of the blocks listed by subspace comparisons over `F_p`, act faithfully on the disjoint union of
the `p^d` vectors and the blocks (`app:matrix-operations`), and `Stab_H(U_s)` is the stabiliser of the
point of block `s` (`Cited.sims71_pointwiseStabilizer`); its straight-line program, evaluated on
the generators of `H`, gives lifts generating `Stab_H(U_s)` itself (`W3Local.stabLifts_spec`). A
basis of `U_s` modulo `L_s` is chosen greedily from the listed spanning vectors (`Alg.selB`), and
the matrix of a lift on the block has as columns the coordinates of the images of the basis
vectors modulo `L_s` (`Alg.coefs`). `|P_s|` is the order of the group of these matrices acting
faithfully on the `p^{d_s} ≤ budget` vectors (`Cited.sims71_order`).

Cited inputs: `Cited.sims71_pointwiseStabilizer`, `Cited.sims71_order` (no CFSG). -/
theorem block_action : ∃ alg : LargeCompInst × ℕ → BlockOut,
    ComputableInPolyTime alg (encPair LargeCompInst.enc encUnary) encBlockOut ∧
      ∀ J : LargeCompInst, J.Valid → ∀ s < FlagOut.t J.flag,
        BlockSpec J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
          (FlagOut.U J.base.p J.base.d J.flag s) (alg (J, s)) := by
  obtain ⟨ps, hpsP, hpsS⟩ := Cited.sims71_pointwiseStabilizer
  obtain ⟨ord, hordP, hordS⟩ := Cited.sims71_order
  exact ⟨W3Local.blockAlg ps ord, W3Local.blockAlg_polyTime hpsP hordP,
    fun J hJ s hs => W3Local.blockAlg_spec hpsS hordS hJ hs⟩

/-- **Lifts of elements of the block group** (`sec:matrix-group`: "All group computations retain
words in the original generators, action maps, and their full kernels"; `app:matrix-operations`: constructive
membership returns a straight-line program). Given the instance, a block index `s` with its block
action (`BlockSpec`) and a list of elements of `P_s = ⟨mats⟩ ≤ GL(d_s, p)`, lifts in
`Stab_H(U_s)` acting on `U_s/L_s` by the listed matrices are computable in time
`p^{O(d)}·poly(insize)`.

Proof (`W3Local.liftAlg`). `P_s` acts faithfully on its `p^{d_s} ≤ budget` vectors; constructive
membership (`Cited.sims71_membership`) writes each listed element as a straight-line program in
the listed matrices, and evaluating the same program on the listed lifts (products and inverses
of matrices over `F_p`) gives an element of `Stab_H(U_s)` with that image, since the block action
is a homomorphism (`W3Local.liftOne_spec`).

Cited input: `Cited.sims71_membership` (no CFSG). -/
theorem lift_gens : ∃ alg : ((LargeCompInst × ℕ) × BlockOut) × List FMat → List FMat,
    ComputableInPolyTime alg (encPair (encPair (encPair LargeCompInst.enc encUnary) encBlockOut)
      (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat) ∧
      ∀ (J : LargeCompInst) (s : ℕ) (b : BlockOut) (ys : List FMat), J.Valid →
        s < FlagOut.t J.flag →
        BlockSpec J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
          (FlagOut.U J.base.p J.base.d J.flag s) b →
        LiftsOK J.base.p b.1.length (matGroup J.base.p b.1.length b.2.2.1) ys →
        (alg (((J, s), b), ys)).length = ys.length ∧
        LiftsOK J.base.p J.base.d J.base.H (alg (((J, s), b), ys)) ∧
        ∀ j (hj : j < ys.length), ∃ g ∈ stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s),
          (g : Vec J.base.p J.base.d →ₗ[ZMod J.base.p] Vec J.base.p J.base.d) =
            matLin J.base.p J.base.d ((alg (((J, s), b), ys)).getD j []) ∧
          ∀ y, (g : Vec J.base.p J.base.d →ₗ[ZMod J.base.p] Vec J.base.p J.base.d)
              (liftL (basOf J.base.p J.base.d b) y) -
            liftL (basOf J.base.p J.base.d b) (matLin J.base.p b.1.length ys[j] y) ∈
              FlagOut.L J.base.p J.base.d J.flag s := by
  obtain ⟨mem, hmemP, hmemS⟩ := Cited.sims71_membership
  exact ⟨W3Local.liftAlg mem, W3Local.liftAlg_polyTime hmemP,
    fun J s b ys hJ hs hb hys => W3Local.liftAlg_spec hmemS J s b ys hJ hs hb hys⟩

end GroupIso.MatrixGroup.LC
