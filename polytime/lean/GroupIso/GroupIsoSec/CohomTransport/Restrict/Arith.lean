import GroupIso.Algo.FpArith.Arith
import GroupIso.Prelim.TensorMatrixValues
import GroupIso.Repr.PermSLP
import GroupIso.Algo.FqLinAlg.Spec

/-! The shared list arithmetic of `GroupIso.FpArith`, available under the original names. -/

namespace GroupIso.GroupIsoSec.CohomAlg2

export GroupIso.FpArith (md elt vel dotStep dotP ent colL matMulP matVecP normMatP idMatP unitV
  matInvP vecAddP vecNegP normVecP cochAddP cochNegP cochZeroP normCochP pmul pnorm
  getD_map_range md_eq cast_md md_lt md_le decFp_singleton decFp_eq_vel decFp_eq_elt dotP_foldl
  cast_dotP decMat_matMulP decVec_matVecP decMat_normMatP decMat_idMatP decVec_unitV
  decMat_matInvP decVec_vecAddP decVec_vecNegP decVec_normVecP decVec_nil wellFormed_normVecP
  wellFormed_vecAddP wellFormed_vecNegP permRep_pmul permRep_pnorm permRep_range)

end GroupIso.GroupIsoSec.CohomAlg2
