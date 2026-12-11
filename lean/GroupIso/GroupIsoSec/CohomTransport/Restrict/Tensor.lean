import GroupIso.GroupIsoSec.CohomTransport.Restrict.Arith
import GroupIso.Algo.FpArith.Tensor

/-! The shared tensor-matrix operations over `F_p` and the twist-zero interfaces used by the cohomology restriction. -/

namespace GroupIso.GroupIsoSec.CohomAlg2

export GroupIso.FpArith (facEntry compStep compEntry capDim shapeStep shapeEntry tensorMatP toT
  shapeT FacOK mv_factorMat_nondual facEntry_toT capFold_eq capDim_eq shapeFold_left
  compDim_le_shapeDim)

open Matrix GroupIso.GroupIsoSec.CohomAlg

section Spec

variable {p : ℕ} [hp : Fact p.Prime] {dims : List ℕ} {as ais : List FMat}
  {M : (k : ℕ) → Matrix (Fin (dims.getD k 0)) (Fin (dims.getD k 0)) (ZMod p)}

theorem facEntry_cast (hM : FacOK p dims as ais M) (f : Factor) (_hf : f.twist = 0) (a b : ℕ) :
    ((facEntry p dims as ais (toT f) a b : ℕ) : ZMod p) =
      mv (factorMat p (fun k => dims.getD k 0) M f) a b :=
  GroupIso.FpArith.facEntry_cast hM f a b

theorem compFold_spec (hM : FacOK p dims as ais M) (c : Component) (_hc : ∀ f ∈ c, f.twist = 0)
    (i j acc : ℕ) :
    let st := (c.map toT).reverse.foldl (compStep p dims as ais) (i, j, acc)
    st.1 = i / compDim (fun k => dims.getD k 0) c ∧
      st.2.1 = j / compDim (fun k => dims.getD k 0) c ∧
      ((st.2.2 : ℕ) : ZMod p) = acc * mv (compMat p (fun k => dims.getD k 0) M c)
        (i % compDim (fun k => dims.getD k 0) c) (j % compDim (fun k => dims.getD k 0) c) :=
  GroupIso.FpArith.compFold_spec hM c i j acc

theorem compEntry_cast (hM : FacOK p dims as ais M) (c : Component) (_hc : ∀ f ∈ c, f.twist = 0)
    {i j : ℕ} (hi : i < compDim (fun k => dims.getD k 0) c)
    (hj : j < compDim (fun k => dims.getD k 0) c) :
    ((compEntry p dims as ais (c.map toT) i j : ℕ) : ZMod p) =
      mv (compMat p (fun k => dims.getD k 0) M c) i j :=
  GroupIso.FpArith.compEntry_cast hM c hi hj

theorem shapeFold_spec (hM : FacOK p dims as ais M) (D : ℕ) (Z : TensorShape)
    (_hZ : ∀ c ∈ Z, ∀ f ∈ c, f.twist = 0)
    (hD : ∀ c ∈ Z, compDim (fun k => dims.getD k 0) c ≤ D) (i j : ℕ) :
    ∀ o, o ≤ i → o ≤ j →
      (((shapeT Z).foldl (shapeStep p D dims as ais i j) (o, 0)).2 : ZMod p) =
        mv (shapeMat p (fun k => dims.getD k 0) M Z) (i - o) (j - o) :=
  GroupIso.FpArith.shapeFold_spec hM D Z hD i j

theorem decMat_tensorMatP (hM : FacOK p dims as ais M) (Z : TensorShape)
    (_hZ : ∀ c ∈ Z, ∀ f ∈ c, f.twist = 0) :
    decMat (decFp p) (shapeDim (fun k => dims.getD k 0) Z) (shapeDim (fun k => dims.getD k 0) Z)
        (tensorMatP p (shapeDim (fun k => dims.getD k 0) Z) dims as ais (shapeT Z)) =
      shapeMat p (fun k => dims.getD k 0) M Z :=
  GroupIso.FpArith.decMat_tensorMatP hM Z

end Spec

end GroupIso.GroupIsoSec.CohomAlg2
