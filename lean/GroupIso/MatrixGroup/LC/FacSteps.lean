import GroupIso.MatrixGroup.LC.FacExist

/-!
# `app:matrix-links`: the algorithmic sub-steps

`app:matrix-links` (proof of `app:matrix-links`) and `app:matrix-operations`. The
construction of the factors of `C` (`GroupIso.MatrixGroup.LCLinks.facAlg`) composes four
polynomial-time operations on subgroups of `H` represented, as everywhere in §5, by listed lifts
generating them modulo `O_p(H)` (`liftGroup`). Their statements were first made here and have
moved, unchanged, to the files where they are proved:

* `fac_mblk`: generators of `M_blk` (`app:matrix-links`), `GroupIso.MatrixGroup.LC.FacMblkMain`;
* `fac_central`: the elements of a subgroup of `M_blk` central in a given set of local components
  (the kernels `J_i` and their intersections, `app:matrix-links`, and centres, `app:matrix-links`), `GroupIso.MatrixGroup.LC.FacCentMain`;
* `fac_derived`: the derived subgroup modulo `O_p(H)` (`C = M_blk'` and `Q_I = R_I'`, `app:matrix-links`), `GroupIso.MatrixGroup.LC.FacDerived`;
* `fac_central_test`: whether one element of `M_blk` is central in one local component (the
  test `J_i = J_j` by mutual generator membership, `app:matrix-links`),
  `GroupIso.MatrixGroup.LC.FacTest`.

None uses the classification of finite simple groups.
-/

namespace GroupIso.MatrixGroup.LCLinks

end GroupIso.MatrixGroup.LCLinks
