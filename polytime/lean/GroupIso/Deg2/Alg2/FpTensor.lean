import GroupIso.Deg2.Alg2.FpArith
import GroupIso.Algo.FpArith.Tensor

/-! The shared tensor-matrix operations over `F_p`, available under the original names. -/

namespace GroupIso.Deg2.Alg2.FpA

export GroupIso.FpArith (facEntry compStep compEntry capDim shapeStep shapeEntry tensorMatP toT
  shapeT FacOK mv_factorMat_nondual facEntry_toT factorMat_twist facEntry_cast compFold_spec
  compEntry_cast capFold_eq capDim_eq shapeFold_left shapeFold_spec compDim_le_shapeDim
  decMat_tensorMatP)

end GroupIso.Deg2.Alg2.FpA
