import GroupIso.Classical.Alg.Cogen.W13.BlkSep
import GroupIso.Classical.Alg.Cogen.W11.SemiPoly
import GroupIso.Classical.Alg.Cogen.W11.SumPoly

/-!
# The instance of the single-factor components in polynomial time

A helper for `W11Cogen.twoEnvCover_alg_same`, namespace `GroupIso.W13Cogen`: the instance
`blkInst I` with the single-factor components of the shape (`blkB`) and `P = N = 0` is computed in
polynomial time (`blkPair_polyTime`); it filters the list of components. Hence so is the answer
`blkAlg tgt` of `W11Cogen.twoEnvCover_alg_same`, the direct sum of the answer of an algorithm
`tgt` on `blkInst I` and of the products of distinct factors (`blkAlg_polyTime`).
-/

namespace GroupIso.W13Cogen

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.Classical.Alg
  GroupIso.Classical.W5Cogen GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.MatrixGroup.Alg GroupIso.W11Cogen GroupIso.W12Cogen

/-- **The instance of the single-factor components**: the same field, factors, generators and
budget, the single-factor components of the shape, and `P = N = 0`. -/
abbrev blkInst (I : ReprRedInst) : ReprRedInst := subInst I (I.shape.filter blkB)

theorem blkT_polyTime : ComputableInPolyTime blkT (encList encF3) encBool := by
  unfold blkT
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem blkT_polyTime' {c : γ → List (ℕ × Bool × ℕ)}
    (hc : ComputableInPolyTime c enc (encList encF3)) :
    ComputableInPolyTime (fun x => blkT (c x)) enc encBool :=
  blkT_polyTime.comp hc

end Compositional

/-- `blkInst` on tuples. -/
def blkInstT (t : ReprRedInst.Tuple) : ReprRedInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1.filter blkT, [], [], t.2.2.2.2.2.2)

theorem blkInstT_polyTime : ComputableInPolyTime blkInstT Alg.encTI Alg.encTI := by
  unfold blkInstT
  polytime

theorem shapeT_filter_blkB (Z : TensorShape) :
    shapeT (Z.filter blkB) = (shapeT Z).filter blkT := by
  simp only [shapeT, List.filter_map]
  rfl

theorem equivTuple_blkInst (I : ReprRedInst) :
    ReprRedInst.equivTuple (blkInst I) = blkInstT (ReprRedInst.equivTuple I) := by
  change (I.p, I.dims, I.gens, shapeT (I.shape.filter blkB), ([] : List FVec), ([] : List FVec),
    I.budget) = blkInstT (I.p, I.dims, I.gens, shapeT I.shape, I.P, I.N, I.budget)
  rw [shapeT_filter_blkB]
  rfl

/-- **The instance of the single-factor components is computed in polynomial time.** -/
theorem blkPair_polyTime : ComputableInPolyTime
    (fun x : ReprRedInst × W4Cogen.FieldData => (blkInst x.1, x.2))
    (encPair ReprRedInst.enc W4Cogen.encFD) (encPair ReprRedInst.enc W4Cogen.encFD) := by
  have hin : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
      ReprRedInst.equivTuple x.1) (encPair ReprRedInst.enc W4Cogen.encFD) Alg.encTI :=
    (ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]).comp
      (ComputableInPolyTime.fst _ _)
  have hout : ComputableInPolyTime ReprRedInst.equivTuple.symm Alg.encTI ReprRedInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [ReprRedInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have heq : (fun x : ReprRedInst × W4Cogen.FieldData => blkInst x.1) =
      fun x => ReprRedInst.equivTuple.symm (blkInstT (ReprRedInst.equivTuple x.1)) := by
    funext x
    rw [← equivTuple_blkInst, Equiv.symm_apply_apply]
  have h1 : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData => blkInst x.1)
      (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedInst.enc := by
    rw [heq]
    exact hout.comp (blkInstT_polyTime.comp hin)
  exact h1.prod (ComputableInPolyTime.snd _ _)

/-- **The answer for a shape with a same-factor component**, given an algorithm `tgt` for the
single-factor components: the direct sum of `tgt (blkInst I, fd)` and of the products of distinct
factors in explicit coordinates. -/
noncomputable def blkAlg (tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut)
    (x : ReprRedInst × W4Cogen.FieldData) : ReprRedOut :=
  sumOut (tgt (blkInst x.1, x.2)) (shapeOut (crossInst x.1))

theorem blkAlg_polyTime {tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut}
    (ht : ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc) :
    ComputableInPolyTime (blkAlg tgt) (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc := by
  have h1 : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData => tgt (blkInst x.1, x.2))
      (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc :=
    ht.comp (g := fun x : ReprRedInst × W4Cogen.FieldData => (blkInst x.1, x.2)) blkPair_polyTime
  have h2 : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
      (tgt (blkInst x.1, x.2), shapeOut (crossInst x.1)))
      (encPair ReprRedInst.enc W4Cogen.encFD) (encPair ReprRedOut.enc ReprRedOut.enc) :=
    h1.prod crossOut_polyTime
  unfold blkAlg
  exact sumOut_polyTime.comp (g := fun x : ReprRedInst × W4Cogen.FieldData =>
      (tgt (blkInst x.1, x.2), shapeOut (crossInst x.1))) h2

end GroupIso.W13Cogen
