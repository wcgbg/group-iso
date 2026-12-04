import GroupIso.Classical.Alg.Cogen.W11.SemiMain
import GroupIso.Classical.Alg.Cogen.W5.UnivPoly

/-!
# The semisimple shapes in polynomial time

A helper for `W9Cogen.twoEnvCover_alg_sq`, namespace `GroupIso.W11Cogen`: the test `semiB` whether
the shape is semisimple (every component has at most one factor or two factors of distinct
indices; `semiB_iff`) and the answer `shapeOut (crossInst I)` are computed in polynomial time
(`semiB_polyTime`, `crossOut_polyTime`).
-/

namespace GroupIso.W11Cogen

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.Classical.Alg
  GroupIso.Classical.W5Cogen GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.MatrixGroup.Alg

/-! ### The test -/

/-- The semisimplicity test on tuples. -/
def semiT (x : ReprRedInst.Tuple) : Bool :=
  x.2.2.2.1.all fun c => decide (c.length < 2) || crossT c

theorem crossT_polyTime : ComputableInPolyTime crossT (encList encF3) encBool := by
  unfold crossT
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem crossT_polyTime' {c : γ → List (ℕ × Bool × ℕ)}
    (hc : ComputableInPolyTime c enc (encList encF3)) :
    ComputableInPolyTime (fun x => crossT (c x)) enc encBool :=
  crossT_polyTime.comp hc

end Compositional

theorem semiT_polyTime : ComputableInPolyTime semiT encTI encBool := by
  unfold semiT
  polytime

/-- The semisimplicity test. -/
def semiB (I : ReprRedInst) : Bool := semiT (ReprRedInst.equivTuple I)

theorem semiB_iff (I : ReprRedInst) : semiB I = true ↔ SemiShape I.shape := by
  simp only [semiB, semiT, ReprRedInst.equivTuple, Equiv.coe_fn_mk, List.all_eq_true,
    List.mem_map, Bool.or_eq_true, decide_eq_true_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, List.length_map, SemiShape]
  refine forall₂_congr fun c _ => ?_
  rw [Nat.lt_succ_iff]
  rfl

theorem semiB_polyTime : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData => semiB x.1)
    (encPair ReprRedInst.enc W4Cogen.encFD) encBool := by
  have hI : ComputableInPolyTime ReprRedInst.equivTuple ReprRedInst.enc encTI :=
    ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]
  exact semiT_polyTime.comp (hI.comp (ComputableInPolyTime.fst _ _))

/-! ### The answer -/

theorem shDimL_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (List (ℕ × Bool × ℕ)) => shDimL x.1 x.2)
    (encPair (encList encUnary) (encList (encList encF3))) encUnary := by
  unfold shDimL
  polytime

theorem shToModelL_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (List (ℕ × Bool × ℕ)) => shToModelL x.1 x.2)
    (encPair (encList encUnary) (encList (encList encF3))) encFMat := by
  unfold shToModelL
  polytime

theorem shModelL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List (ℕ × Bool × ℕ)) => shModelL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList (encList encF3)))) ModelPres.enc := by
  unfold shModelL
  have h3 : ComputableInPolyTime (fun x : ℕ × List ℕ × List (List (ℕ × Bool × ℕ)) =>
      x.2.2.map (shapeSumL x.1 x.2.1))
      (encPair encUnary (encPair (encList encUnary) (encList (encList encF3))))
      (encList SumPres.enc) := by polytime
  exact modelMk_polyTime' h3 (ComputableInPolyTime.const _)

/-- The answer `shapeOut (crossInst I)` on tuples. -/
def crossOutT (t : ReprRedInst.Tuple) : ReprRedOut.Tuple :=
  let sh := t.2.2.2.1.filter crossT
  (((shDimL t.2.1 sh, Alg.genMatsL t.1 (shDimL t.2.1 sh) t.2.1 t.2.2.1 sh, idMatL (shDimL t.2.1 sh),
      []), (shDimL t.2.1 sh, Alg.genMatsL t.1 (shDimL t.2.1 sh) t.2.1 t.2.2.1 sh,
      idMatL (shDimL t.2.1 sh), [])), [], idMatL (shDimL t.2.1 sh), [], shModelL t.1 t.2.1 sh,
    shToModelL t.2.1 sh)

section Compositional2

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem shDimL_polyTime' {dims : γ → List ℕ} {sh : γ → List (List (ℕ × Bool × ℕ))}
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hs : ComputableInPolyTime sh enc (encList (encList encF3))) :
    ComputableInPolyTime (fun x => shDimL (dims x) (sh x)) enc encUnary :=
  shDimL_polyTime.comp (g := fun x => (dims x, sh x)) (hd.prod hs)

@[fun_prop]
theorem shToModelL_polyTime' {dims : γ → List ℕ} {sh : γ → List (List (ℕ × Bool × ℕ))}
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hs : ComputableInPolyTime sh enc (encList (encList encF3))) :
    ComputableInPolyTime (fun x => shToModelL (dims x) (sh x)) enc encFMat :=
  shToModelL_polyTime.comp (g := fun x => (dims x, sh x)) (hd.prod hs)

@[fun_prop]
theorem shModelL_polyTime' {p : γ → ℕ} {dims : γ → List ℕ} {sh : γ → List (List (ℕ × Bool × ℕ))}
    (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hs : ComputableInPolyTime sh enc (encList (encList encF3))) :
    ComputableInPolyTime (fun x => shModelL (p x) (dims x) (sh x)) enc ModelPres.enc :=
  shModelL_polyTime.comp (g := fun x => (p x, dims x, sh x)) (hp.prod (hd.prod hs))

end Compositional2

theorem crossOutT_polyTime : ComputableInPolyTime crossOutT encTI encTO := by
  have hsh : ComputableInPolyTime (fun t : ReprRedInst.Tuple => t.2.2.2.1.filter crossT) encTI
      (encList (encList encF3)) := by polytime
  have hD : ComputableInPolyTime (fun t : ReprRedInst.Tuple => shDimL t.2.1 (t.2.2.2.1.filter crossT))
      encTI encUnary := shDimL_polyTime' (by polytime) hsh
  have hG : ComputableInPolyTime (fun t : ReprRedInst.Tuple => Alg.genMatsL t.1
      (shDimL t.2.1 (t.2.2.2.1.filter crossT)) t.2.1 t.2.2.1 (t.2.2.2.1.filter crossT)) encTI
      (encList encFMat) := genMatsL_polyTime' (by polytime) hD (by polytime) (by polytime) hsh
  have hA := idMatL_polyTime' hD
  have hM : ComputableInPolyTime (fun t : ReprRedInst.Tuple =>
      shModelL t.1 t.2.1 (t.2.2.2.1.filter crossT)) encTI ModelPres.enc :=
    shModelL_polyTime' (by polytime) (by polytime) hsh
  have hT : ComputableInPolyTime (fun t : ReprRedInst.Tuple =>
      shToModelL t.2.1 (t.2.2.2.1.filter crossT)) encTI encFMat :=
    shToModelL_polyTime' (by polytime) hsh
  have hB : ComputableInPolyTime (fun _ : ReprRedInst.Tuple => ([] : List FVec)) encTI
      (encList encFVec) := ComputableInPolyTime.const _
  have hQ := hD.prod (hG.prod (hA.prod hB))
  unfold crossOutT
  exact (hQ.prod hQ).prod ((ComputableInPolyTime.const _).prod
    (hA.prod ((ComputableInPolyTime.const _).prod (hM.prod hT))))

theorem shapeT_filter (Z : TensorShape) : shapeT (Z.filter crossB) = (shapeT Z).filter crossT := by
  simp only [shapeT, List.filter_map]
  rfl

theorem equivTuple_crossOut (I : ReprRedInst) :
    ReprRedOut.equivTuple (shapeOut (crossInst I)) = crossOutT (ReprRedInst.equivTuple I) := by
  change ReprRedOut.equivTuple (shapeOut (crossInst I)) = crossOutT
    (I.p, I.dims, I.gens, shapeT I.shape, I.P, I.N, I.budget)
  unfold crossOutT shapeOut shModIL
  rw [← shapeT_filter]
  rfl

/-- **`shapeOut (crossInst I)` is computed in polynomial time.** -/
theorem crossOut_polyTime : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
    shapeOut (crossInst x.1)) (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc := by
  have hin : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
      ReprRedInst.equivTuple x.1) (encPair ReprRedInst.enc W4Cogen.encFD) Alg.encTI :=
    (ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]).comp
      (ComputableInPolyTime.fst _ _)
  have hout : ComputableInPolyTime ReprRedOut.equivTuple.symm Alg.encTO ReprRedOut.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [ReprRedOut.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have heq : (fun x : ReprRedInst × W4Cogen.FieldData => shapeOut (crossInst x.1)) =
      fun x => ReprRedOut.equivTuple.symm (crossOutT (ReprRedInst.equivTuple x.1)) := by
    funext x
    rw [← equivTuple_crossOut, Equiv.symm_apply_apply]
  rw [heq]
  exact hout.comp (crossOutT_polyTime.comp hin)

end GroupIso.W11Cogen
