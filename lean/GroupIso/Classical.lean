import GroupIso.Classical.Basic
import GroupIso.Classical.Duality
import GroupIso.Classical.Models
import GroupIso.Classical.GLTensor
import GroupIso.Classical.Tools
import GroupIso.Classical.Cocycles
import GroupIso.Classical.GroupCohom
import GroupIso.Classical.StabConj
import GroupIso.Classical.CentralExt
import GroupIso.Classical.AugDescent
import GroupIso.Classical.DerivedTransfer
import GroupIso.Classical.Comparison
import GroupIso.Classical.TensorMaps
import GroupIso.Classical.OddChar
import GroupIso.Classical.BinaryTools
import GroupIso.Classical.BinaryTransport
import GroupIso.Classical.QuadSing
import GroupIso.Classical.CharTwo
import GroupIso.Classical.CohomTransfer
import GroupIso.Classical.Pairing
import GroupIso.Classical.Alg.ModelPres
import GroupIso.Classical.Alg.Defs
import GroupIso.Classical.Alg.Det
import GroupIso.Classical.Alg.DetPolyTime
import GroupIso.Classical.Alg.Wall
import GroupIso.Classical.Alg.Characters
import GroupIso.Classical.Alg.CharactersPolyTime
import GroupIso.Classical.Alg.Shifts
import GroupIso.Classical.Alg.ShiftsPolyTime
import GroupIso.Classical.Alg.ReprRed
import GroupIso.Classical.Alg.Embed
import GroupIso.Classical.Alg.EmbedPolyTime
import GroupIso.Classical.Alg.ReprRedMain
import GroupIso.Classical.Algorithms
import GroupIso.Classical.CentralChar
import GroupIso.Classical.Alg.Cogen.W5.CrossProof
import GroupIso.Classical.F1ClCoh.CubicFull
import GroupIso.Classical.F1ClCoh.FiniteGlDual
import GroupIso.Classical.F1ClCoh.InsertionDescent
import GroupIso.Classical.F1ClCoh.ParabolicAdd
import GroupIso.Classical.F1ClInj.OrthProj
import GroupIso.Classical.F1ClInj.OrthTypes
import GroupIso.Classical.F1ClInj.SquareTypes
import GroupIso.Classical.F2ClCoh.InsMain
import GroupIso.Classical.F2ClCoh.InsertionDescentGen
import GroupIso.Classical.F2ClMod.BinaryPoly
import GroupIso.Classical.F3ReprRed.Full
import GroupIso.Classical.F4Alg8.InsSum
import GroupIso.Classical.F4Alg8.PrimMain
import GroupIso.Classical.F4Inj.Assembly
import GroupIso.Classical.F4Inj.BinaryTypes
import GroupIso.Classical.F4Inj.Lifting
import GroupIso.Classical.F4Inj.Socle

/-!
Aggregator for `GroupIso.Classical`: imports every module of this section (§6, `sec:classical-representations`, and Appendix C, `app:classical`).

* `Classical/Basic.lean`: cohomology of subquotients, classical groups, enveloping algebras.
* `Classical/Duality.lean`: the duality facts of the §6 preliminaries (`family:cogenerators`):
  `D(A)` is an injective cogenerator, and indecomposable injectives cogenerate.
* `Classical/Models.lean`: the target models (`family:odd-target-models` and `family:binary-target-models`).
* `Classical/Tools.lean`: §6.2 tools (splitting, cogenerator, affine projection, scalar shifts,
  characters).
* `Classical/Cocycles.lean`: the elementary cocycle lemmas of Appendix C.2
  (`family:quotient-cocycles`, `family:product-cocycles`, degree one of
  `family:normal-restriction`).
* `Classical/Comparison.lean`: Appendix C.2 (finite-field comparison and descent). Its step
  lemmas are in `Classical/GroupCohom.lean` (conjugation actions on group (co)homology),
  `Classical/StabConj.lean` (the stabilization step of `family:determinant-transfer`),
  `Classical/CentralExt.lean` (trivial coefficients, `family:trivial-h2`),
  `Classical/AugDescent.lean` (`family:augmentation-descent`) and
  `Classical/DerivedTransfer.lean` (`family:derived-transfer`).
* `Classical/TensorMaps.lean`: Appendix C.2, the Hom calculations (`family:finite-tensor-maps`,
  proved; the Hom part of `family:finite-gl`; `family:parabolic-hom`).
* `Classical/OddChar.lean`: Appendix C.3 (odd characteristic).
* `Classical/CentralChar.lean`: separation of composition factors by one group element acting
  through coprime polynomials (the `Z`-components of the unitary and non-split orthogonal Levis,
  `family:su-square`, `family:orthogonal-density`).
* `Classical/BinaryTools.lean`: cocycle tools for `family:binary-acyclic` (extensions, central
  scalars, perfect groups, transport along surjections).
* `Classical/BinaryTransport.lean`: transport of `H^1 = 0` between the Kronecker, matrix and
  tensor-product coordinates of tensor modules.
* `Classical/CharTwo.lean`: Appendix C.4 (characteristic two, squares and orthogonal groups).
* `Classical/QuadSing.lean`: totally singular subspaces of quadratic forms in characteristic two
  (maximal totally singular dimensions over finite fields, Witt decompositions), used by
  `CharTwo.lean`.
* `Classical/CohomTransfer.lean`: transfer of low-degree cohomology (descent along surjections,
  inflation from a factor, quotients by kernels, perfect groups, the two-block product
  computation, comparison with Mathlib's `groupCohomology`).
* `Classical/Pairing.lean`: cubic pairing submodules and cubic cohomology.
* `Classical/Algorithms.lean`: the algorithmic statements (`family:representation-reduction`
  and the algorithmic parts of `family:scalar-shifts`, `family:classical-characters`). Their
  instance and answer types are in `Classical/Alg/Defs.lean`.
* `Classical/Alg/`: the algorithms of §6 (namespace `GroupIso.Classical.Alg`).
  `Det.lean`, `DetPolyTime.lean`: determinants over `F_q` by Gaussian elimination.
  `Wall.lean`: the Wall form in a basis of columns, Euler's criterion.
  `Characters.lean`, `CharactersPolyTime.lean`: the algorithm of `family:classical-characters`.
  `Shifts.lean`, `ShiftsPolyTime.lean`: the algorithm of `family:scalar-shifts`.
  `ReprRed.lean`, `ReprRedMain.lean`, `ReprRedCogen.lean`: `family:representation-reduction`
  combines the odd and characteristic-two cogenerator algorithms
  (`W3Cogen.reprRed_oddModel_alg` and `W3Cogen.reprRed_twoModel_alg`) with the linear-algebra
  embedding of `family:cogenerator` (`Embed.lean`, `EmbedPolyTime.lean`).
-/
