import GroupIso.Deg2.F4Transp.InterEncMain
import GroupIso.GroupIsoSec.F4Transp.H2Dims
import GroupIso.Verification.Audit

/-! Axiom audit for faithfulness wave 4, key `Transp`. All proved; no new axiom.

* `transport:intersection` (proof of `transport:intersection`), clause (ii) with original
  comparison representations in the original-group encoding and the clause "When the displayed
  groups are images of originally encoded groups, the algorithm also computes the full kernels and
  lifts of the comparison actions" (`transport:intersection`):
  `GroupIso.Deg2.transport_intersection_enc` (`Deg2/F4Transp/InterEncMain.lean`), for the instance
  format `GroupIso.Deg2.IntersectEncInst` (`Deg2/F4Transp/InterEncDefs.lean`). The algorithm runs
  `thm:deg2` on the instance of `transport:intersection` for the original product `H₁ × H₂`
  (`F4Transp.qInstE`) and projects the answer at the end; the full kernels are the projections of
  the full preimages for `H₂ = 1` and `H₁ = 1`.
* `group:h2-transport` (cost paragraph `group:cost`), the argument dimension of
  the cubic calls measured in the original instance:
  `GroupIso.GroupIsoSec.F4Transp.h2_call_dims_reductions` (`GroupIsoSec/F4Transp/H2Dims.lean`):
  every cubic call of the degree-two loop, on the coset instance of a coefficient grade of a Sylow
  restriction of the input `J`, has total argument dimension at most `d + 2 log_p n` with
  `d = Σ dims J` and `n = |Q_J|`.
-/

namespace GroupIso.Verification

-- `Deg2/F4Transp/InterEnc*.lean`: `transport:intersection` in the original encoding.
#assert_proved GroupIso.Deg2.transport_intersection_enc
  GroupIso.F4Transp.algE_spec GroupIso.F4Transp.algE_polyTime GroupIso.F4Transp.coreE_spec
  GroupIso.F4Transp.coreE_polyTime GroupIso.F4Transp.kerL1_spec GroupIso.F4Transp.kerL2_spec
  GroupIso.F4Transp.preim_ker1 GroupIso.F4Transp.preim_ker2 GroupIso.F4Transp.ker1I_valid
  GroupIso.F4Transp.ker2I_valid GroupIso.F4Transp.coreConv_spec GroupIso.F4Transp.trans_iffE
  GroupIso.F4Transp.splitL_rep GroupIso.F4Transp.colsP_specE GroupIso.F4Transp.colsP_firstE
  GroupIso.F4Transp.wCols_firstE GroupIso.F4Transp.qInstE_valid GroupIso.F4Transp.qHE_eq
  GroupIso.F4Transp.rhoE_repOK GroupIso.F4Transp.gensE_rep GroupIso.F4Transp.bigPsi_injective
  GroupIso.F4Transp.permRep_sumHom GroupIso.F4Transp.permRep_split
  GroupIso.F4Transp.genGroup_sub_top GroupIso.F4Transp.qInstE_polyTime
  GroupIso.F4Transp.coreConv_polyTime GroupIso.F4Transp.dispI_polyTime

-- `GroupIsoSec/F4Transp/H2Dims.lean`: the cubic calls of `group:h2-transport`.
#assert_proved GroupIso.GroupIsoSec.F4Transp.h2_call_dims_reductions
  GroupIso.GroupIsoSec.F4Transp.gD_sylowRes_le GroupIso.GroupIsoSec.F4Transp.gD_gradeTwo_le

end GroupIso.Verification
