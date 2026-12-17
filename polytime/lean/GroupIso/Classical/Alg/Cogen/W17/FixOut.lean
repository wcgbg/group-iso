import GroupIso.Classical.Alg.Cogen.W12.Glue

/-!
# The degree-two part modulo its fixed vectors, as a target model in explicit coordinates

A helper for `W16Cogen.factorEnvCover_typed` (`family:representation-reduction`), namespace
`GroupIso.W17Cogen`. For the components of one special linear factor in characteristic two the
target model is the degree-two part `M₂` of `M` (the same-factor squares and adjoints, possibly
with Frobenius twists, over `F_2`) modulo its fixed vectors `M₂^D`: over the defining field these
are the tensor squares `T`, the adjoint modules modulo their scalar subspaces and the simple
twisted products of `family:binary-images`, "On a nonorthogonal nontrivial injective in `I_rem`
use its identity map [...] For adjoint modules modulo scalar subspaces, also use
Lemmas `family:trivial-h2` and `family:quotient-cocycles`" (`family:representation-reduction`). This file
defines the answer and computes it in polynomial time; its facts are in `FixSpec.lean`.

* `deg2B`, `deg2T`: a component of length two.
* `fixL`: a basis of the vectors fixed by the listed generator matrices (the admissible maps from
  the trivial line, `Alg.homSolsL`).
* `fqOut`: the answer: the module `M₂` presented by `W11Cogen.shapeOut` (one kind-`0` summand
  `Mat(a × b, F_p)` per component, `toModel` block-diagonal), with denominator the fixed vectors
  and the relations of the model their images under `toModel`.
* `fqOut_polyTime`.
-/

namespace GroupIso.W17Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.W5Cogen
  GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.W11Cogen Turing.MultiTapeTM

/-! ### The answer -/

/-- A component of length two. -/
def deg2B (c : Component) : Bool := c.length == 2

/-- A component of length two, on tuples. -/
def deg2T (c : List (ℕ × Bool × ℕ)) : Bool := c.length == 2

/-- **A basis of the fixed vectors** of the matrices `G` on `F_p^N`: the admissible maps from the
trivial line `F_p` (one generator matrix `[1]` for each matrix of `G`) to `F_p^N` with the action
`G` and denominator `0` (`Alg.homSolsL`, a basis of the solutions of one linear system). -/
@[irreducible] def fixL (p N : ℕ) (G : List FMat) : List FVec :=
  homSolsL p N 1 (G.map fun _ => ([[[1]]] : FMat)) G [[[1]]] [] (idMatL N) []

/-- **The answer**: the degree-two part `M₂` of `M` (`W11Cogen.shapeOut` of the instance with the
components of length two), with the fixed vectors `M₂^D` as denominator of `I = E` and their images
under `toModel` as the relations of the model. -/
def fqOut (I : ReprRedInst) : ReprRedOut :=
  let o := shapeOut (W12Cogen.subInst I (I.shape.filter deg2B))
  let B := fixL I.p o.modI.dim o.modI.act
  ⟨{ o.modI with B := B }, { o.modE with B := B }, [], o.pi, [],
    ⟨o.model.summands, B.map (mulVecRL I.p (sumNat (o.model.summands.map SumPres.size))
      o.modI.dim o.toModel)⟩, o.toModel⟩

/-! ### Polynomial time -/

/-- `fqOut` on tuples. -/
def fqOutT (t : ReprRedInst.Tuple) : ReprRedOut.Tuple :=
  let sh := t.2.2.2.1.filter deg2T
  let N := shDimL t.2.1 sh
  let G := genMatsL t.1 N t.2.1 t.2.2.1 sh
  let B := fixL t.1 N G
  let S := sh.map (shapeSumL t.1 t.2.1)
  (((N, G, idMatL N, B), (N, G, idMatL N, B)), [], idMatL N, [],
    ⟨S, B.map (mulVecRL t.1 (sumNat (S.map SumPres.size)) N (shToModelL t.2.1 sh))⟩,
    shToModelL t.2.1 sh)

theorem shapeT_filter_deg2 (Z : TensorShape) :
    shapeT (Z.filter deg2B) = (shapeT Z).filter deg2T := by
  simp only [shapeT, List.filter_map]
  congr 1
  refine List.filter_congr fun c _ => ?_
  simp [deg2B, deg2T]

theorem equivTuple_fqOut (I : ReprRedInst) :
    ReprRedOut.equivTuple (fqOut I) = fqOutT (ReprRedInst.equivTuple I) := by
  change ReprRedOut.equivTuple (fqOut I) = fqOutT
    (I.p, I.dims, I.gens, shapeT I.shape, I.P, I.N, I.budget)
  unfold fqOutT fqOut shapeOut shModIL shModelL
  rw [← shapeT_filter_deg2]
  rfl

theorem fixL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat => fixL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFMat))) (encList encFVec) := by
  unfold fixL
  refine homSolsL_polyTime' (by polytime) (by polytime) (by polytime) ?_ (by polytime)
    (by polytime) (by polytime) (idMatL_polyTime' (by polytime)) (by polytime)
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem fixL_polyTime' {p N : γ → ℕ} {G : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hN : ComputableInPolyTime N enc encUnary)
    (hG : ComputableInPolyTime G enc (encList encFMat)) :
    ComputableInPolyTime (fun x => fixL (p x) (N x) (G x)) enc (encList encFVec) :=
  fixL_polyTime.comp (g := fun x => (p x, N x, G x)) (hp.prod (hN.prod hG))

end Compositional

section Parts

/-- The components of length two, on tuples. -/
abbrev shF (t : ReprRedInst.Tuple) : List (List (ℕ × Bool × ℕ)) := t.2.2.2.1.filter deg2T

theorem shF_polyTime : ComputableInPolyTime shF encTI (encList (encList encF3)) := by
  unfold shF deg2T; polytime

theorem fqD_polyTime : ComputableInPolyTime (fun t : ReprRedInst.Tuple => shDimL t.2.1 (shF t))
    encTI encUnary := shDimL_polyTime' (by polytime) shF_polyTime

theorem fqG_polyTime : ComputableInPolyTime (fun t : ReprRedInst.Tuple => genMatsL t.1
    (shDimL t.2.1 (shF t)) t.2.1 t.2.2.1 (shF t)) encTI (encList encFMat) :=
  genMatsL_polyTime' (by polytime) fqD_polyTime (by polytime) (by polytime) shF_polyTime

theorem fqB_polyTime : ComputableInPolyTime (fun t : ReprRedInst.Tuple => fixL t.1
    (shDimL t.2.1 (shF t)) (genMatsL t.1 (shDimL t.2.1 (shF t)) t.2.1 t.2.2.1 (shF t))) encTI
    (encList encFVec) := fixL_polyTime' (by polytime) fqD_polyTime fqG_polyTime

theorem fqS_polyTime : ComputableInPolyTime (fun t : ReprRedInst.Tuple =>
    (shF t).map (shapeSumL t.1 t.2.1)) encTI (encList SumPres.enc) := by
  have h3 : ComputableInPolyTime (fun x : ℕ × List ℕ × List (List (ℕ × Bool × ℕ)) =>
      x.2.2.map (shapeSumL x.1 x.2.1))
      (encPair encUnary (encPair (encList encUnary) (encList (encList encF3))))
      (encList SumPres.enc) := by polytime
  exact h3.comp (g := fun t : ReprRedInst.Tuple => (t.1, t.2.1, shF t))
    ((by polytime : ComputableInPolyTime (fun t : ReprRedInst.Tuple => t.1) encTI encUnary).prod
      ((by polytime : ComputableInPolyTime (fun t : ReprRedInst.Tuple => t.2.1) encTI
        (encList encUnary)).prod shF_polyTime))

theorem fqT_polyTime : ComputableInPolyTime (fun t : ReprRedInst.Tuple =>
    shToModelL t.2.1 (shF t)) encTI encFMat :=
  shToModelL_polyTime' (by polytime) shF_polyTime

theorem fqm_polyTime : ComputableInPolyTime (fun t : ReprRedInst.Tuple =>
    sumNat (((shF t).map (shapeSumL t.1 t.2.1)).map SumPres.size)) encTI encUnary :=
  sumNat_polyTime.comp (g := fun t : ReprRedInst.Tuple =>
      ((shF t).map (shapeSumL t.1 t.2.1)).map SumPres.size)
    (ComputableInPolyTime.mapWith (size_polyTime.comp (g := fun y : ReprRedInst.Tuple × SumPres =>
      y.2) (ComputableInPolyTime.snd _ _)) ComputableInPolyTime.id' fqS_polyTime)

/-- The relations of `fqOutT`. -/
abbrev fqR (t : ReprRedInst.Tuple) : List FVec :=
  (fixL t.1 (shDimL t.2.1 (shF t)) (genMatsL t.1 (shDimL t.2.1 (shF t)) t.2.1 t.2.2.1 (shF t))).map
    (mulVecRL t.1 (sumNat (((shF t).map (shapeSumL t.1 t.2.1)).map SumPres.size))
      (shDimL t.2.1 (shF t)) (shToModelL t.2.1 (shF t)))

theorem fqR_polyTime : ComputableInPolyTime fqR encTI (encList encFVec) := by
  have hfst : ComputableInPolyTime (fun q : ReprRedInst.Tuple × FVec => q.1)
      (encPair encTI encFVec) encTI := ComputableInPolyTime.fst _ _
  have hsnd : ComputableInPolyTime (fun q : ReprRedInst.Tuple × FVec => q.2)
      (encPair encTI encFVec) encFVec := ComputableInPolyTime.snd _ _
  have hp : ComputableInPolyTime (fun t : ReprRedInst.Tuple => t.1) encTI encUnary := by polytime
  have hstep : ComputableInPolyTime (fun q : ReprRedInst.Tuple × FVec =>
      mulVecRL q.1.1 (sumNat (((shF q.1).map (shapeSumL q.1.1 q.1.2.1)).map SumPres.size))
        (shDimL q.1.2.1 (shF q.1)) (shToModelL q.1.2.1 (shF q.1)) q.2) (encPair encTI encFVec)
      encFVec :=
    mulVecRL_polyTime' (hp.comp (g := fun q : ReprRedInst.Tuple × FVec => q.1) hfst)
      (fqm_polyTime.comp (g := fun q : ReprRedInst.Tuple × FVec => q.1) hfst)
      (fqD_polyTime.comp (g := fun q : ReprRedInst.Tuple × FVec => q.1) hfst)
      (fqT_polyTime.comp (g := fun q : ReprRedInst.Tuple × FVec => q.1) hfst) hsnd
  exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' fqB_polyTime

theorem fqOutT_eq (t : ReprRedInst.Tuple) : fqOutT t =
    (((shDimL t.2.1 (shF t), genMatsL t.1 (shDimL t.2.1 (shF t)) t.2.1 t.2.2.1 (shF t),
      idMatL (shDimL t.2.1 (shF t)), fixL t.1 (shDimL t.2.1 (shF t))
        (genMatsL t.1 (shDimL t.2.1 (shF t)) t.2.1 t.2.2.1 (shF t))),
     (shDimL t.2.1 (shF t), genMatsL t.1 (shDimL t.2.1 (shF t)) t.2.1 t.2.2.1 (shF t),
      idMatL (shDimL t.2.1 (shF t)), fixL t.1 (shDimL t.2.1 (shF t))
        (genMatsL t.1 (shDimL t.2.1 (shF t)) t.2.1 t.2.2.1 (shF t)))), [],
      idMatL (shDimL t.2.1 (shF t)), [], ⟨(shF t).map (shapeSumL t.1 t.2.1), fqR t⟩,
      shToModelL t.2.1 (shF t)) := rfl

end Parts

theorem fqOutT_polyTime : ComputableInPolyTime fqOutT encTI encTO := by
  have hA := idMatL_polyTime' fqD_polyTime
  have hM := modelMk_polyTime' fqS_polyTime fqR_polyTime
  have hQ := fqD_polyTime.prod (fqG_polyTime.prod (hA.prod fqB_polyTime))
  rw [show fqOutT = _ from funext fqOutT_eq]
  exact (hQ.prod hQ).prod ((ComputableInPolyTime.const _).prod
    (hA.prod ((ComputableInPolyTime.const _).prod (hM.prod fqT_polyTime))))

/-- **`fqOut` is computed in polynomial time.** -/
theorem fqOut_polyTime : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
    fqOut x.1) (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc := by
  have hin : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
      ReprRedInst.equivTuple x.1) (encPair ReprRedInst.enc W4Cogen.encFD) encTI :=
    (ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]).comp
      (ComputableInPolyTime.fst _ _)
  have hout : ComputableInPolyTime ReprRedOut.equivTuple.symm encTO ReprRedOut.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [ReprRedOut.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have heq : (fun x : ReprRedInst × W4Cogen.FieldData => fqOut x.1) =
      fun x => ReprRedOut.equivTuple.symm (fqOutT (ReprRedInst.equivTuple x.1)) := by
    funext x
    rw [← equivTuple_fqOut, Equiv.symm_apply_apply]
  rw [heq]
  exact hout.comp (fqOutT_polyTime.comp hin)

end GroupIso.W17Cogen
