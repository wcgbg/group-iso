import GroupIso.Classical.Alg.Cogen.W14.FoldSize
import GroupIso.Classical.Alg.Cogen.W13.BlkPoly
import GroupIso.Classical.Alg.Cogen.W10.LinAlg

/-!
# The answers for the blocks of the factors in polynomial time

A helper for `W13Cogen.blockEnvCover_alg` (`family:binary-images`, `family:representation-reduction`), namespace
`GroupIso.W14Cogen`. Given an algorithm `tgt` for the components of one factor, the answer for a
shape all of whose components are single-factor is the repeated direct sum (`sumFold`) over the
factors `a < t` of the answers for the blocks of `a` (`W12Cogen.blockB a`): the empty answer if
the block has degree at most one (`W10Cogen.linB`), and `tgt` on the instance of the block
otherwise.

* `blockT`, `shapeT_filter_blockB`: the block of a factor on tuples.
* `facInst`, `facPair_polyTime`: the instance of the block of a factor, in polynomial time.
* `facAns`, `allAns`, `allAns_polyTime`: the answer.
-/

namespace GroupIso.W14Cogen

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.Classical.Alg
  GroupIso.Classical.W5Cogen GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.MatrixGroup.Alg GroupIso.W11Cogen GroupIso.W12Cogen GroupIso.W13Cogen

/-- The block of the factor `a` on tuples: nonempty components all of whose factors have index
`a`. -/
def blockT (a : ℕ) (c : List (ℕ × Bool × ℕ)) : Bool :=
  decide (0 < c.length) && c.all fun f => f.1 == a

theorem blockB_eq_blockT (a : ℕ) (c : Component) : blockB a c = blockT a (c.map toT) := by
  cases c with
  | nil => rfl
  | cons f c => simp [blockB, blockT, toT, List.all_map, Function.comp_def]

theorem blockT_polyTime : ComputableInPolyTime (fun x : ℕ × List (ℕ × Bool × ℕ) => blockT x.1 x.2)
    (encPair encUnary (encList encF3)) encBool := by
  unfold blockT
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem blockT_polyTime' {a : γ → ℕ} {c : γ → List (ℕ × Bool × ℕ)}
    (ha : ComputableInPolyTime a enc encUnary) (hc : ComputableInPolyTime c enc (encList encF3)) :
    ComputableInPolyTime (fun x => blockT (a x) (c x)) enc encBool :=
  blockT_polyTime.comp (g := fun x => (a x, c x)) (ha.prod hc)

end Compositional

/-- The instance of the block of the factor `a`: the same field, factors, generators and budget,
the components of the block of `a`, and `P = N = 0`. -/
abbrev facInst (I : ReprRedInst) (a : ℕ) : ReprRedInst := subInst I (I.shape.filter (blockB a))

/-- `facInst` on tuples. -/
def facInstT (a : ℕ) (t : ReprRedInst.Tuple) : ReprRedInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1.filter (blockT a), [], [], t.2.2.2.2.2.2)

theorem facInstT_polyTime : ComputableInPolyTime (fun x : ℕ × ReprRedInst.Tuple => facInstT x.1 x.2)
    (encPair encUnary Alg.encTI) Alg.encTI := by
  unfold facInstT
  polytime

theorem shapeT_filter_blockB (a : ℕ) (Z : TensorShape) :
    shapeT (Z.filter (blockB a)) = (shapeT Z).filter (blockT a) := by
  simp only [shapeT, List.filter_map]
  congr 1
  refine List.filter_congr fun c _ => ?_
  rw [Function.comp_apply, blockB_eq_blockT]

theorem equivTuple_facInst (I : ReprRedInst) (a : ℕ) :
    ReprRedInst.equivTuple (facInst I a) = facInstT a (ReprRedInst.equivTuple I) := by
  change (I.p, I.dims, I.gens, shapeT (I.shape.filter (blockB a)), ([] : List FVec),
    ([] : List FVec), I.budget) = facInstT a (I.p, I.dims, I.gens, shapeT I.shape, I.P, I.N, I.budget)
  rw [shapeT_filter_blockB]
  rfl

/-- **The instance of the block of a factor is computed in polynomial time.** -/
theorem facPair_polyTime : ComputableInPolyTime
    (fun x : (ReprRedInst × W4Cogen.FieldData) × ℕ => (facInst x.1.1 x.2, x.1.2))
    (encPair (encPair ReprRedInst.enc W4Cogen.encFD) encUnary)
    (encPair ReprRedInst.enc W4Cogen.encFD) := by
  have hin : ComputableInPolyTime (fun x : (ReprRedInst × W4Cogen.FieldData) × ℕ =>
      (x.2, ReprRedInst.equivTuple x.1.1))
      (encPair (encPair ReprRedInst.enc W4Cogen.encFD) encUnary) (encPair encUnary Alg.encTI) :=
    (ComputableInPolyTime.snd _ _).prod
      ((ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hout : ComputableInPolyTime ReprRedInst.equivTuple.symm Alg.encTI ReprRedInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [ReprRedInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have heq : (fun x : (ReprRedInst × W4Cogen.FieldData) × ℕ => facInst x.1.1 x.2) =
      fun x => ReprRedInst.equivTuple.symm (facInstT x.2 (ReprRedInst.equivTuple x.1.1)) := by
    funext x
    rw [← equivTuple_facInst, Equiv.symm_apply_apply]
  have h1 : ComputableInPolyTime (fun x : (ReprRedInst × W4Cogen.FieldData) × ℕ => facInst x.1.1 x.2)
      (encPair (encPair ReprRedInst.enc W4Cogen.encFD) encUnary) ReprRedInst.enc := by
    rw [heq]
    exact hout.comp (facInstT_polyTime.comp (g := fun x : (ReprRedInst × W4Cogen.FieldData) × ℕ =>
      (x.2, ReprRedInst.equivTuple x.1.1)) hin)
  exact h1.prod ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))

/-- **The answer for the block of the factor `a`**: empty if the block has degree at most one,
otherwise `tgt` on the instance of the block. -/
noncomputable def facAns (tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut)
    (x : ReprRedInst × W4Cogen.FieldData) (a : ℕ) : ReprRedOut :=
  if W10Cogen.linB (facInst x.1 a) then W10Cogen.emptyOut else tgt (facInst x.1 a, x.2)

/-- **The answer for a shape of single-factor components**: the direct sum of the answers for the
blocks of the factors. -/
noncomputable def allAns (tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut)
    (x : ReprRedInst × W4Cogen.FieldData) : ReprRedOut :=
  sumFold ((List.range x.1.t).map (facAns tgt x))

theorem facAns_polyTime {tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut}
    (ht : ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc) :
    ComputableInPolyTime (fun x : (ReprRedInst × W4Cogen.FieldData) × ℕ => facAns tgt x.1 x.2)
      (encPair (encPair ReprRedInst.enc W4Cogen.encFD) encUnary) ReprRedOut.enc := by
  have hl : ComputableInPolyTime
      (fun x : (ReprRedInst × W4Cogen.FieldData) × ℕ => W10Cogen.linB (facInst x.1.1 x.2))
      (encPair (encPair ReprRedInst.enc W4Cogen.encFD) encUnary) encBool :=
    W10Cogen.linB_polyTime.comp (g := fun x : (ReprRedInst × W4Cogen.FieldData) × ℕ =>
      (facInst x.1.1 x.2, x.1.2)) facPair_polyTime
  have hg : ComputableInPolyTime
      (fun x : (ReprRedInst × W4Cogen.FieldData) × ℕ => tgt (facInst x.1.1 x.2, x.1.2))
      (encPair (encPair ReprRedInst.enc W4Cogen.encFD) encUnary) ReprRedOut.enc :=
    ht.comp (g := fun x : (ReprRedInst × W4Cogen.FieldData) × ℕ => (facInst x.1.1 x.2, x.1.2))
      facPair_polyTime
  exact ComputableInPolyTime.ite hl (ComputableInPolyTime.const _) hg

/-- **The answer for a shape of single-factor components is computed in polynomial time**, given
a polynomial-time algorithm for the components of one factor. -/
theorem allAns_polyTime {tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut}
    (ht : ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc) :
    ComputableInPolyTime (allAns tgt) (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc := by
  have ht' : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData => List.range x.1.t)
      (encPair ReprRedInst.enc W4Cogen.encFD) (encList encUnary) := by
    have hI : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
        ReprRedInst.equivTuple x.1) (encPair ReprRedInst.enc W4Cogen.encFD) Alg.encTI :=
      (ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]).comp
        (ComputableInPolyTime.fst _ _)
    have hr : ComputableInPolyTime (fun t : ReprRedInst.Tuple => List.range t.2.1.length)
        Alg.encTI (encList encUnary) := by
      polytime
    exact hr.comp hI
  have hm : ComputableInPolyTime
      (fun x : ReprRedInst × W4Cogen.FieldData => (List.range x.1.t).map (facAns tgt x))
      (encPair ReprRedInst.enc W4Cogen.encFD) (encList ReprRedOut.enc) :=
    mapWithInput (f := fun x a => facAns tgt x a) ht' (facAns_polyTime ht)
  exact sumFold_polyTime.comp (g := fun x : ReprRedInst × W4Cogen.FieldData =>
    (List.range x.1.t).map (facAns tgt x)) hm

end GroupIso.W14Cogen
