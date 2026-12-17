import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.Bad
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupPoly
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadPoly

/-!
# The bad-tuple family with at least two pairs: polynomial time

Not a section of the paper: the bad-tuple family `W19Paired.badM alg2` is computed in polynomial
time when the algorithm `alg2` of `transport:degree-two-evaluation` is (`badM_polyTime`): at most
`budget⁶` listed triples of marks for the first failing source triple (`W19Paired.failP`) and as
candidate images, and for each image at most `budget³` listed scalar triples, each with one exact
degree-2 instance (`W19Paired.instP`, a list-level edit of the call), combined by
`transport:union` (`W16T3b.unionOut`).
-/

namespace GroupIso.W19Paired

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W18Paired (encMP encTri triplesP tupOK tupP Tri triplesP_polyTime tupOK_polyTime
  tupP_polyTime)
open GroupIso.W17Bal (encIT pairBal_polyTime n0L n0L_polyTime kAll kAll_polyTime resI)
open GroupIso.W18Bal (resI_polyTime' flatM_polyTime' vec2_polyTime')
open GroupIso.Deg2 (EvalQTMTInst CataloguePres)
open GroupIso.Deg2.Alg (CallSt encCallSt encQT tuple_polyTime compress compress_polyTime)
open GroupIso.Deg2.Alg2 (qtmtOfTuple_polyTime)
open GroupIso.W9Deep (othJ othL lcC1 qp_polyTime qdk_polyTime qx_polyTime)
open GroupIso.W10DeepG2 (unitRows unitRows_polyTime evalOfTuple_polyTime)
open GroupIso.W5Deep (sgT sgT_polyTime)
open GroupIso.W11DeepT (TCore encTCore vec2 zeroV cat0 vec2_polyTime zeroV_polyTime cList
  cList_polyTime)
open GroupIso.W14G7P (AltOut encAlt)
open GroupIso.W16Pair (pairB)
open GroupIso.GroupIsoSec.CohomAlg2 (matMulP_polyTime' matInvP_polyTime')

/-- The encoding of a scalar triple. -/
noncomputable abbrev encK3 : FMat × FMat × FMat ↪ List Bool :=
  encPair encFMat (encPair encFMat encFMat)

/-! ### Explicit forms -/

/-- The shape of the observation module in tuple form. -/
def sh6T (i : ℕ) : List (List (ℕ × Bool × ℕ)) :=
  (sh6 i).map (List.map fun f => (f.idx, f.dual, f.twist))

/-- The instance `instP` in tuple form. -/
def instPT (i : ℕ) (t : QTMTInst.Tuple) (n : ℕ) (x y : FVec) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, sh6T i, [], unitRows n, cList t.2.2.1 n, x, y,
    t.2.2.2.2.2.2.2.2.2.2.2)

theorem instP_eq (C : ℕ) (I : QTMTInst) (i : ℕ) (S S' : Tri) (cs : FMat × FMat × FMat) :
    instP C I i S S' cs = QTMTInst.equivTuple.symm (instPT i (QTMTInst.equivTuple I) (d6 I i)
      (x6 C I i I.x S cs) (x6 C I i I.y S' ([], [], []))) := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  rfl

/-- The listed vector of six copies, explicitly. -/
theorem x6_eq (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (S : Tri) (cs : FMat × FMat × FMat) :
    x6 C I i t S cs =
      vec2 I.field.p (I.d i) S.1.1 (obsP C I i t S.1 cs.1) ++
        (vec2 I.field.p (I.d i) S.2.1.1 (obsP C I i t S.2.1 cs.2.1) ++
          (vec2 I.field.p (I.d i) S.2.2.1 (obsP C I i t S.2.2 cs.2.2) ++
            (vec2 I.field.p (I.d i) S.1.2 (zeroV (I.d (othJ i) * I.d (othL i))) ++
              (vec2 I.field.p (I.d i) S.2.1.2 (zeroV (I.d (othJ i) * I.d (othL i))) ++
                (vec2 I.field.p (I.d i) S.2.2.2 (zeroV (I.d (othJ i) * I.d (othL i))) ++ []))))) :=
  rfl

theorem toList_eq_elim {α : Type*} (o : Option α) : o.toList = o.elim [] fun x => [x] := by
  cases o <;> rfl

/-! ### Certificates -/

variable {γ : Type} {enc : γ ↪ List Bool}
variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

theorem opBLc_polyTime' (i : ℕ) {I : γ → QTMTInst} {t ξ : γ → FVec} {c : γ → FMat}
    (hI : ComputableInPolyTime I enc QTMTInst.enc) (ht : ComputableInPolyTime t enc encFVec)
    (hξ : ComputableInPolyTime ξ enc encFVec) (hc : ComputableInPolyTime c enc encFMat) :
    ComputableInPolyTime (fun x => opBLc C (I x) i (t x) (ξ x) (c x)) enc encFMat := by
  have hN := (n0L_polyTime hC i).comp hI
  unfold opBLc
  exact matMulP_polyTime' (qp_polyTime.comp hI) ((qdk_polyTime _).comp hI)
    (resI_polyTime' hC i hI ht hξ hc)
    (matInvP_polyTime' (qp_polyTime.comp hI) ((qdk_polyTime _).comp hI) hN)

theorem obsP_polyTime' (i : ℕ) {I : γ → QTMTInst} {t : γ → FVec} {v : γ → FVec × FVec}
    {c : γ → FMat} (hI : ComputableInPolyTime I enc QTMTInst.enc)
    (ht : ComputableInPolyTime t enc encFVec) (hv : ComputableInPolyTime v enc encMP)
    (hc : ComputableInPolyTime c enc encFMat) :
    ComputableInPolyTime (fun x => obsP C (I x) i (t x) (v x) (c x)) enc encFVec := by
  have hp := qp_polyTime.comp hI
  have hd := (qdk_polyTime (othJ i)).comp hI
  have hP := GroupIso.W18Paired.prjL_polyTime' hC i hI hv
  have hO := opBLc_polyTime' hC i hI ht ((fst _ _).comp hv) hc
  have hD : ComputableInPolyTime (fun x => dOpc C (I x) i (t x) (v x) (c x)) enc encFMat := by
    unfold dOpc
    exact matMulP_polyTime' hp hd (matMulP_polyTime' hp hd hP hO) hP
  unfold obsP
  exact flatM_polyTime' i hI (matMulP_polyTime' hp hd hD ((n0L_polyTime hC i).comp hI))

theorem x6_polyTime' (i : ℕ) {I : γ → QTMTInst} {t : γ → FVec} {S : γ → Tri}
    {cs : γ → FMat × FMat × FMat} (hI : ComputableInPolyTime I enc QTMTInst.enc)
    (ht : ComputableInPolyTime t enc encFVec) (hS : ComputableInPolyTime S enc encTri)
    (hcs : ComputableInPolyTime cs enc encK3) :
    ComputableInPolyTime (fun x => x6 C (I x) i (t x) (S x) (cs x)) enc encFVec := by
  have m1 : ComputableInPolyTime (fun x => (S x).1) enc encMP := (fst _ _).comp hS
  have m2 : ComputableInPolyTime (fun x => (S x).2.1) enc encMP :=
    (fst _ _).comp ((snd _ _).comp hS)
  have m3 : ComputableInPolyTime (fun x => (S x).2.2) enc encMP :=
    (snd _ _).comp ((snd _ _).comp hS)
  have c1 : ComputableInPolyTime (fun x => (cs x).1) enc encFMat := (fst _ _).comp hcs
  have c2 : ComputableInPolyTime (fun x => (cs x).2.1) enc encFMat :=
    (fst _ _).comp ((snd _ _).comp hcs)
  have c3 : ComputableInPolyTime (fun x => (cs x).2.2) enc encFMat :=
    (snd _ _).comp ((snd _ _).comp hcs)
  have hp := qp_polyTime.comp hI
  have hn := (qdk_polyTime i).comp hI
  have hdd : ComputableInPolyTime (fun x => (I x).d (othJ i) * (I x).d (othL i)) enc encUnary :=
    GroupIso.MatrixGroup.LCLinks.mulU_polyTime' ((qdk_polyTime _).comp hI)
      ((qdk_polyTime _).comp hI)
  have hz := zeroV_polyTime.comp hdd
  have v1 := vec2_polyTime' hp hn ((fst _ _).comp m1) (obsP_polyTime' hC i hI ht m1 c1)
  have v2 := vec2_polyTime' hp hn ((fst _ _).comp m2) (obsP_polyTime' hC i hI ht m2 c2)
  have v3 := vec2_polyTime' hp hn ((fst _ _).comp m3) (obsP_polyTime' hC i hI ht m3 c3)
  have w1 := vec2_polyTime' hp hn ((snd _ _).comp m1) hz
  have w2 := vec2_polyTime' hp hn ((snd _ _).comp m2) hz
  have w3 := vec2_polyTime' hp hn ((snd _ _).comp m3) hz
  have e : (fun x => x6 C (I x) i (t x) (S x) (cs x)) = fun x =>
      vec2 (I x).field.p ((I x).d i) (S x).1.1 (obsP C (I x) i (t x) (S x).1 (cs x).1) ++
        (vec2 (I x).field.p ((I x).d i) (S x).2.1.1 (obsP C (I x) i (t x) (S x).2.1 (cs x).2.1) ++
          (vec2 (I x).field.p ((I x).d i) (S x).2.2.1
              (obsP C (I x) i (t x) (S x).2.2 (cs x).2.2) ++
            (vec2 (I x).field.p ((I x).d i) (S x).1.2
                (zeroV ((I x).d (othJ i) * (I x).d (othL i))) ++
              (vec2 (I x).field.p ((I x).d i) (S x).2.1.2
                  (zeroV ((I x).d (othJ i) * (I x).d (othL i))) ++
                (vec2 (I x).field.p ((I x).d i) (S x).2.2.2
                  (zeroV ((I x).d (othJ i) * (I x).d (othL i))) ++ []))))) :=
    funext fun x => x6_eq C (I x) i (t x) (S x) (cs x)
  rw [e]
  clear e hp hn hdd hz m1 m2 m3 c1 c2 c3 hI ht hS hcs
  polytime

omit hC in
theorem d6_polyTime (i : ℕ) : ComputableInPolyTime (fun I : QTMTInst => d6 I i) QTMTInst.enc
    encUnary := by
  have h1 := qdk_polyTime i
  have h2 := qdk_polyTime (othJ i)
  have h3 := qdk_polyTime (othL i)
  unfold d6
  polytime

omit hC in
theorem instPT_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst.Tuple × ℕ × FVec × FVec => instPT i z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair encQT (encPair encUnary (encPair encFVec encFVec))) encQT := by
  have hu := unitRows_polyTime
  have hc := cList_polyTime
  unfold instPT
  polytime

/-- The input of an exact comparison: the call, the source and target triples, the scalars. -/
noncomputable abbrev encE : QTMTInst × Tri × Tri × (FMat × FMat × FMat) ↪ List Bool :=
  encPair QTMTInst.enc (encPair encTri (encPair encTri encK3))

theorem evalP_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × Tri × Tri × (FMat × FMat × FMat) => evalP C z.1 i z.2.1 z.2.2.1 z.2.2.2)
    encE EvalQTMTInst.enc := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × Tri × Tri × (FMat × FMat × FMat) => z.1)
      encE QTMTInst.enc := fst _ _
  have hX := x6_polyTime' hC i hI (qx_polyTime.comp hI) ((fst _ _).comp (snd _ _))
    ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hY := x6_polyTime' hC i hI (GroupIso.W15Alt.qy_polyTime.comp hI)
    ((fst _ _).comp ((snd _ _).comp (snd _ _))) (cs := fun _ => ([], [], []))
    (const (([], [], []) : FMat × FMat × FMat))
  have hinst : ComputableInPolyTime
      (fun z : QTMTInst × Tri × Tri × (FMat × FMat × FMat) => instP C z.1 i z.2.1 z.2.2.1 z.2.2.2)
      encE QTMTInst.enc := by
    have e : (fun z : QTMTInst × Tri × Tri × (FMat × FMat × FMat) =>
        instP C z.1 i z.2.1 z.2.2.1 z.2.2.2) = fun z => QTMTInst.equivTuple.symm (instPT i
          (QTMTInst.equivTuple z.1) (d6 z.1 i) (x6 C z.1 i z.1.x z.2.1 z.2.2.2)
          (x6 C z.1 i z.1.y z.2.2.1 ([], [], []))) :=
      funext fun z => instP_eq C z.1 i z.2.1 z.2.2.1 z.2.2.2
    rw [e]
    have hT := (instPT_polyTime i).comp
      (g := fun z : QTMTInst × Tri × Tri × (FMat × FMat × FMat) =>
        (QTMTInst.equivTuple z.1, d6 z.1 i, x6 C z.1 i z.1.x z.2.1 z.2.2.2,
          x6 C z.1 i z.1.y z.2.2.1 ([], [], [])))
      ((tuple_polyTime.comp hI).prod (((d6_polyTime i).comp hI).prod (hX.prod hY)))
    exact qtmtOfTuple_polyTime.comp
      (g := fun z : QTMTInst × Tri × Tri × (FMat × FMat × FMat) =>
        instPT i (QTMTInst.equivTuple z.1) (d6 z.1 i) (x6 C z.1 i z.1.x z.2.1 z.2.2.2)
          (x6 C z.1 i z.1.y z.2.2.1 ([], [], []))) hT
  have e : (fun z : QTMTInst × Tri × Tri × (FMat × FMat × FMat) =>
      evalP C z.1 i z.2.1 z.2.2.1 z.2.2.2) = fun z =>
      EvalQTMTInst.equivTuple.symm (instP C z.1 i z.2.1 z.2.2.1 z.2.2.2, z.1.dims.length, cat0) :=
    rfl
  rw [e]
  have hl : ComputableInPolyTime
      (fun z : QTMTInst × Tri × Tri × (FMat × FMat × FMat) => z.1.dims.length) encE encUnary :=
    (length_list _).comp (GroupIso.W9Deep.qdims_polyTime.comp hI)
  exact evalOfTuple_polyTime.comp
    (g := fun z : QTMTInst × Tri × Tri × (FMat × FMat × FMat) =>
      (instP C z.1 i z.2.1 z.2.2.1 z.2.2.2, z.1.dims.length, cat0))
    (hinst.prod (hl.prod (const _)))

theorem kTri_polyTime (i : ℕ) : ComputableInPolyTime (fun I : QTMTInst => kTri C I i)
    QTMTInst.enc (encList encK3) := by
  have hk := kAll_polyTime hC i
  unfold kTri
  refine flatMapWithInput hk ?_
  refine flatMapWithInput (hk.comp (fst _ _)) ?_
  exact mapWithInput (f := fun (q : (QTMTInst × FMat) × FMat) (c : FMat) => (q.1.2, q.2, c))
    (hk.comp ((fst _ _).comp (fst _ _))) (by polytime)

variable {alg2 : EvalQTMTInst → TransOut}
  (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
include halg2

theorem uniP_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × Tri × Tri => uniP alg2 C z.1 i z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair encTri encTri)) QTMTInst.encOut := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × Tri × Tri => z.1)
      (encPair QTMTInst.enc (encPair encTri encTri)) QTMTInst.enc := fst _ _
  have hm := GroupIso.W5Deep.qm_polyTime.comp hI
  have ha : ComputableInPolyTime
      (fun q : (QTMTInst × Tri × Tri) × (FMat × FMat × FMat) =>
        alg2 (evalP C q.1.1 i q.1.2.1 q.1.2.2 q.2))
      (encPair (encPair QTMTInst.enc (encPair encTri encTri)) encK3) QTMTInst.encOut :=
    halg2.comp (g := fun q : (QTMTInst × Tri × Tri) × (FMat × FMat × FMat) =>
        evalP C q.1.1 i q.1.2.1 q.1.2.2 q.2) ((evalP_polyTime hC i).comp
      (g := fun q : (QTMTInst × Tri × Tri) × (FMat × FMat × FMat) =>
        (q.1.1, q.1.2.1, q.1.2.2, q.2))
      (((fst _ _).comp (fst _ _)).prod (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod
        (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod (snd _ _)))))
  have hl : ComputableInPolyTime (fun z : QTMTInst × Tri × Tri =>
      (kTri C z.1 i).map fun cs => alg2 (evalP C z.1 i z.2.1 z.2.2 cs))
      (encPair QTMTInst.enc (encPair encTri encTri)) (encList QTMTInst.encOut) :=
    mapWithInput (f := fun (z : QTMTInst × Tri × Tri) cs => alg2 (evalP C z.1 i z.2.1 z.2.2 cs))
      ((kTri_polyTime hC i).comp hI) ha
  have e : (fun z : QTMTInst × Tri × Tri => uniP alg2 C z.1 i z.2.1 z.2.2) =
      (fun w : ℕ × List TransOut => GroupIso.W16T3b.unionOut w.1 w.2) ∘
        (fun z : QTMTInst × Tri × Tri =>
          (z.1.m, (kTri C z.1 i).map fun cs => alg2 (evalP C z.1 i z.2.1 z.2.2 cs))) := by
    funext z
    simp only [Function.comp_apply]
    rfl
  rw [e]
  exact GroupIso.W16T3b.unionOut_polyTime.comp (hm.prod hl)

attribute [local irreducible] uniP in
theorem ansP_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × Tri => ansP alg2 C z.1 i z.2)
    (encPair QTMTInst.enc encTri) (encList (encPair encPermL encPermLs)) := by
  have e : (fun z : QTMTInst × Tri => ansP alg2 C z.1 i z.2) = fun z =>
      (triplesP z.1 i).flatMap fun S' => (uniP alg2 C z.1 i z.2 S').elim [] fun x => [x] := by
    funext z
    rw [ansP, List.filterMap_eq_flatMap_toList]
    exact congrArg (fun F => List.flatMap F (triplesP z.1 i)) (funext fun S' => toList_eq_elim _)
  rw [e]
  have ha : ComputableInPolyTime
      (fun q : (QTMTInst × Tri) × Tri => uniP alg2 C q.1.1 i q.1.2 q.2)
      (encPair (encPair QTMTInst.enc encTri) encTri) QTMTInst.encOut :=
    (uniP_polyTime hC halg2 i).comp
      (g := fun q : (QTMTInst × Tri) × Tri => (q.1.1, q.1.2, q.2))
      (((fst _ _).comp (fst _ _)).prod (((snd _ _).comp (fst _ _)).prod (snd _ _)))
  refine flatMapWithInput ((triplesP_polyTime i).comp (fst _ _)) ?_
  exact optionElimWithInput (value := fun q : (QTMTInst × Tri) × Tri =>
      uniP alg2 C q.1.1 i q.1.2 q.2) (fallback := fun _ => [])
    (body := fun _ x => [x]) ha (const _) (by polytime)

/-- **The candidate cosets are computed in polynomial time** when the degree-2 algorithm is. -/
theorem cosP_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × Tri => cosP alg2 C z.1 i z.2) (encPair QTMTInst.enc encTri) encTCore := by
  have ha := ansP_polyTime hC halg2 i
  have hm := GroupIso.W5Deep.qm_polyTime.comp (fst QTMTInst.enc encTri)
  have hc := compress_polyTime sgT_polyTime
  have hfst : ComputableInPolyTime (fun z : QTMTInst × Tri =>
      (ansP alg2 C z.1 i z.2).map Prod.fst) (encPair QTMTInst.enc encTri) encPermLs := by polytime
  have hhd : ComputableInPolyTime (fun z : QTMTInst × Tri =>
      ((ansP alg2 C z.1 i z.2).headD ([], [])).2) (encPair QTMTInst.enc encTri) encPermLs :=
    (snd _ _).comp (listHeadDWithInput ha (const _))
  have hk := hc.comp (g := fun z : QTMTInst × Tri =>
    (z.1.m, ((ansP alg2 C z.1 i z.2).headD ([], [])).2)) (hm.prod hhd)
  exact (const _).prod (hfst.prod hk)

omit halg2 in
theorem failP_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => failP C z.1 i z.2) encIT encTri := by
  have hl := (triplesP_polyTime i).comp (fst QTMTInst.enc encFVec)
  have ht := (by polytime : ComputableInPolyTime (fun b : Bool => !b) encBool encBool).comp
    (tupOK_polyTime hC i)
  simp only [Function.comp_def] at hl ht
  have hf : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      (triplesP z.1 i).find? fun S => !tupOK C z.1 i z.2 S) encIT (encOption encTri) :=
    findWithInput (test := fun (z : QTMTInst × FVec) S => !tupOK C z.1 i z.2 S)
      (list := fun z => triplesP z.1 i) hl ht
  have hd : ComputableInPolyTime (fun o : Option Tri => o.getD (([], []), ([], []), ([], [])))
      (encOption encTri) encTri := by polytime
  unfold failP
  exact hd.comp hf

/-- **The bad-tuple family is computed in polynomial time** when the degree-2 algorithm is. -/
theorem badM_polyTime : ComputableInPolyTime (badM alg2 C) encCallSt encAlt := by
  have hq : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hqx : ComputableInPolyTime (fun g : CallSt => (g.1, g.1.x)) encCallSt encIT :=
    hq.prod (qx_polyTime.comp hq)
  have hp : ∀ i, ComputableInPolyTime (fun g : CallSt =>
      pairB C g.1 i && tupP C g.1 i g.1.x) encCallSt encBool := by
    intro i
    have h1 := (pairBal_polyTime hC i).comp hq
    have h2 := (tupP_polyTime hC i).comp hqx
    simp only [Function.comp_def] at h1 h2
    exact (by polytime : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encPair encBool encBool) encBool).comp (h1.prod h2)
  have hB : ∀ i, ComputableInPolyTime (badI alg2 C i) encCallSt encAlt := by
    intro i
    have hS := (failP_polyTime hC i).comp hqx
    have hc := (cosP_polyTime hC halg2 i).comp
      (g := fun g : CallSt => (g.1, failP C g.1 i g.1.x)) (hq.prod hS)
    have h0 : ComputableInPolyTime (fun _ : CallSt => (none : Option CallSt)) encCallSt
        (encOption encCallSt) := const _
    exact h0.prod hc
  unfold badM
  exact ComputableInPolyTime.ite (hp 0) (hB 0) (ComputableInPolyTime.ite (hp 1) (hB 1) (hB 2))

end GroupIso.W19Paired
