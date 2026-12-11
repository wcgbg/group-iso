import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GBad
import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GPoly
import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.Poly

/-!
# The mixed general-linear pattern: the bad-tuple family in polynomial time

Not a section of the paper: the bad-tuple family `W21PGL.badMG alg2` of the mixed general-linear
pattern is computed in polynomial time when the algorithm `alg2` of
`transport:degree-two-evaluation` is (`badMG_polyTime`), as `W19Paired.badM_polyTime`: at most
`budget⁶` listed triples of marks of the shape of the orientation for the first failing source
triple (`W21PGL.failG`) and as candidate images, and for each image at most `budget³` listed
scalar triples, each with one exact degree-2 instance (`W21PGL.instG`, a list-level edit of the
call), combined by `transport:union` (`W16T3b.unionOut`).
-/

namespace GroupIso.W21PGL

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W17Bal (encIT pairBal_polyTime n0L n0L_polyTime kAll kAll_polyTime resI)
open GroupIso.W18Bal (flatM_polyTime' vec2_polyTime')
open GroupIso.W19Paired (encK3 opBLc opBLc_polyTime' kTri kTri_polyTime toList_eq_elim csK)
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
open GroupIso.GroupIsoSec.CohomAlg2 (matMulP_polyTime')

/-! ### Explicit forms -/

/-- The shape of the observation module in tuple form. -/
def sh6GT (i : ℕ) : List (List (ℕ × Bool × ℕ)) :=
  (sh6G i).map (List.map fun f => (f.idx, f.dual, f.twist))

/-- The instance `instG` in tuple form. -/
def instGT (i : ℕ) (t : QTMTInst.Tuple) (n : ℕ) (x y : FVec) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, sh6GT i, [], unitRows n, cList t.2.2.1 n, x, y,
    t.2.2.2.2.2.2.2.2.2.2.2)

theorem instG_eq (C : ℕ) (I : QTMTInst) (i : ℕ) (S S' : TriG) (cs : FMat × FMat × FMat) :
    instG C I i S S' cs = QTMTInst.equivTuple.symm (instGT i (QTMTInst.equivTuple I) (d6G I i)
      (x6G C I i I.x S cs) (x6G C I i I.y S' ([], [], []))) := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  rfl

/-- The listed vector of the observation module, explicitly. -/
theorem x6G_eq (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (S : TriG) (cs : FMat × FMat × FMat) :
    x6G C I i t S cs =
      vec2 I.field.p (I.d i) S.1.1 (obsG C I i t S.1 cs.1) ++
        (vec2 I.field.p (I.d i) S.2.1.1 (obsG C I i t S.2.1 cs.2.1) ++
          (vec2 I.field.p (I.d i) S.2.2.1 (obsG C I i t S.2.2 cs.2.2) ++
            (vec2 I.field.p (I.d (othJ i)) S.1.2.1 (vec2 I.field.p (I.d (othJ i)) S.1.2.2 []) ++
              (vec2 I.field.p (I.d (othJ i)) S.2.1.2.1
                  (vec2 I.field.p (I.d (othJ i)) S.2.1.2.2 []) ++
                (vec2 I.field.p (I.d (othJ i)) S.2.2.2.1
                  (vec2 I.field.p (I.d (othJ i)) S.2.2.2.2 []) ++ []))))) :=
  rfl

/-! ### Certificates -/

variable {γ : Type} {enc : γ ↪ List Bool}
variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

theorem obsG_polyTime' (i : ℕ) {I : γ → QTMTInst} {t : γ → FVec} {v : γ → MLG}
    {c : γ → FMat} (hI : ComputableInPolyTime I enc QTMTInst.enc)
    (ht : ComputableInPolyTime t enc encFVec) (hv : ComputableInPolyTime v enc encMG)
    (hc : ComputableInPolyTime c enc encFMat) :
    ComputableInPolyTime (fun x => obsG C (I x) i (t x) (v x) (c x)) enc encFVec := by
  have hp := qp_polyTime.comp hI
  have hd := (qdk_polyTime (othJ i)).comp hI
  have hP := prjG_polyTime' hC i hI hv
  have hO := opBLc_polyTime' hC i hI ht ((fst _ _).comp hv) hc
  have hD : ComputableInPolyTime (fun x => dOpcG C (I x) i (t x) (v x) (c x)) enc encFMat := by
    unfold dOpcG
    exact matMulP_polyTime' hp hd (matMulP_polyTime' hp hd hP hO) hP
  unfold obsG
  exact flatM_polyTime' i hI (matMulP_polyTime' hp hd hD ((n0L_polyTime hC i).comp hI))

theorem x6G_polyTime' (i : ℕ) {I : γ → QTMTInst} {t : γ → FVec} {S : γ → TriG}
    {cs : γ → FMat × FMat × FMat} (hI : ComputableInPolyTime I enc QTMTInst.enc)
    (ht : ComputableInPolyTime t enc encFVec) (hS : ComputableInPolyTime S enc encTriG)
    (hcs : ComputableInPolyTime cs enc encK3) :
    ComputableInPolyTime (fun x => x6G C (I x) i (t x) (S x) (cs x)) enc encFVec := by
  have m1 : ComputableInPolyTime (fun x => (S x).1) enc encMG := (fst _ _).comp hS
  have m2 : ComputableInPolyTime (fun x => (S x).2.1) enc encMG :=
    (fst _ _).comp ((snd _ _).comp hS)
  have m3 : ComputableInPolyTime (fun x => (S x).2.2) enc encMG :=
    (snd _ _).comp ((snd _ _).comp hS)
  have c1 : ComputableInPolyTime (fun x => (cs x).1) enc encFMat := (fst _ _).comp hcs
  have c2 : ComputableInPolyTime (fun x => (cs x).2.1) enc encFMat :=
    (fst _ _).comp ((snd _ _).comp hcs)
  have c3 : ComputableInPolyTime (fun x => (cs x).2.2) enc encFMat :=
    (snd _ _).comp ((snd _ _).comp hcs)
  have hp := qp_polyTime.comp hI
  have hn := (qdk_polyTime i).comp hI
  have hnj := (qdk_polyTime (othJ i)).comp hI
  have hnil : ComputableInPolyTime (fun _ : γ => ([] : FVec)) enc encFVec := const _
  have v1 := vec2_polyTime' hp hn ((fst _ _).comp m1) (obsG_polyTime' hC i hI ht m1 c1)
  have v2 := vec2_polyTime' hp hn ((fst _ _).comp m2) (obsG_polyTime' hC i hI ht m2 c2)
  have v3 := vec2_polyTime' hp hn ((fst _ _).comp m3) (obsG_polyTime' hC i hI ht m3 c3)
  have u1 := vec2_polyTime' hp hnj ((fst _ _).comp ((snd _ _).comp m1))
    (vec2_polyTime' hp hnj ((snd _ _).comp ((snd _ _).comp m1)) hnil)
  have u2 := vec2_polyTime' hp hnj ((fst _ _).comp ((snd _ _).comp m2))
    (vec2_polyTime' hp hnj ((snd _ _).comp ((snd _ _).comp m2)) hnil)
  have u3 := vec2_polyTime' hp hnj ((fst _ _).comp ((snd _ _).comp m3))
    (vec2_polyTime' hp hnj ((snd _ _).comp ((snd _ _).comp m3)) hnil)
  have e : (fun x => x6G C (I x) i (t x) (S x) (cs x)) = fun x =>
      vec2 (I x).field.p ((I x).d i) (S x).1.1 (obsG C (I x) i (t x) (S x).1 (cs x).1) ++
        (vec2 (I x).field.p ((I x).d i) (S x).2.1.1 (obsG C (I x) i (t x) (S x).2.1 (cs x).2.1) ++
          (vec2 (I x).field.p ((I x).d i) (S x).2.2.1
              (obsG C (I x) i (t x) (S x).2.2 (cs x).2.2) ++
            (vec2 (I x).field.p ((I x).d (othJ i)) (S x).1.2.1
                (vec2 (I x).field.p ((I x).d (othJ i)) (S x).1.2.2 []) ++
              (vec2 (I x).field.p ((I x).d (othJ i)) (S x).2.1.2.1
                  (vec2 (I x).field.p ((I x).d (othJ i)) (S x).2.1.2.2 []) ++
                (vec2 (I x).field.p ((I x).d (othJ i)) (S x).2.2.2.1
                  (vec2 (I x).field.p ((I x).d (othJ i)) (S x).2.2.2.2 []) ++ []))))) :=
    funext fun x => x6G_eq C (I x) i (t x) (S x) (cs x)
  rw [e]
  clear e hp hn hnj hnil m1 m2 m3 c1 c2 c3 hI ht hS hcs
  polytime

omit hC in
theorem d6G_polyTime (i : ℕ) : ComputableInPolyTime (fun I : QTMTInst => d6G I i) QTMTInst.enc
    encUnary := by
  have h1 := qdk_polyTime i
  have h2 := qdk_polyTime (othJ i)
  have h3 := qdk_polyTime (othL i)
  unfold d6G
  polytime

omit hC in
theorem instGT_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst.Tuple × ℕ × FVec × FVec => instGT i z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair encQT (encPair encUnary (encPair encFVec encFVec))) encQT := by
  have hu := unitRows_polyTime
  have hc := cList_polyTime
  unfold instGT
  polytime

/-- The input of an exact comparison: the call, the source and target triples, the scalars. -/
noncomputable abbrev encEG : QTMTInst × TriG × TriG × (FMat × FMat × FMat) ↪ List Bool :=
  encPair QTMTInst.enc (encPair encTriG (encPair encTriG encK3))

theorem evalG_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × TriG × TriG × (FMat × FMat × FMat) =>
      evalG C z.1 i z.2.1 z.2.2.1 z.2.2.2) encEG EvalQTMTInst.enc := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × TriG × TriG × (FMat × FMat × FMat) => z.1)
      encEG QTMTInst.enc := fst _ _
  have hX := x6G_polyTime' hC i hI (qx_polyTime.comp hI) ((fst _ _).comp (snd _ _))
    ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hY := x6G_polyTime' hC i hI (GroupIso.W15Alt.qy_polyTime.comp hI)
    ((fst _ _).comp ((snd _ _).comp (snd _ _))) (cs := fun _ => ([], [], []))
    (const (([], [], []) : FMat × FMat × FMat))
  have hinst : ComputableInPolyTime
      (fun z : QTMTInst × TriG × TriG × (FMat × FMat × FMat) =>
        instG C z.1 i z.2.1 z.2.2.1 z.2.2.2) encEG QTMTInst.enc := by
    have e : (fun z : QTMTInst × TriG × TriG × (FMat × FMat × FMat) =>
        instG C z.1 i z.2.1 z.2.2.1 z.2.2.2) = fun z => QTMTInst.equivTuple.symm (instGT i
          (QTMTInst.equivTuple z.1) (d6G z.1 i) (x6G C z.1 i z.1.x z.2.1 z.2.2.2)
          (x6G C z.1 i z.1.y z.2.2.1 ([], [], []))) :=
      funext fun z => instG_eq C z.1 i z.2.1 z.2.2.1 z.2.2.2
    rw [e]
    have hT := (instGT_polyTime i).comp
      (g := fun z : QTMTInst × TriG × TriG × (FMat × FMat × FMat) =>
        (QTMTInst.equivTuple z.1, d6G z.1 i, x6G C z.1 i z.1.x z.2.1 z.2.2.2,
          x6G C z.1 i z.1.y z.2.2.1 ([], [], [])))
      ((tuple_polyTime.comp hI).prod (((d6G_polyTime i).comp hI).prod (hX.prod hY)))
    exact qtmtOfTuple_polyTime.comp
      (g := fun z : QTMTInst × TriG × TriG × (FMat × FMat × FMat) =>
        instGT i (QTMTInst.equivTuple z.1) (d6G z.1 i) (x6G C z.1 i z.1.x z.2.1 z.2.2.2)
          (x6G C z.1 i z.1.y z.2.2.1 ([], [], []))) hT
  have e : (fun z : QTMTInst × TriG × TriG × (FMat × FMat × FMat) =>
      evalG C z.1 i z.2.1 z.2.2.1 z.2.2.2) = fun z =>
      EvalQTMTInst.equivTuple.symm (instG C z.1 i z.2.1 z.2.2.1 z.2.2.2, z.1.dims.length, cat0) :=
    rfl
  rw [e]
  have hl : ComputableInPolyTime
      (fun z : QTMTInst × TriG × TriG × (FMat × FMat × FMat) => z.1.dims.length) encEG
        encUnary :=
    (length_list _).comp (GroupIso.W9Deep.qdims_polyTime.comp hI)
  exact evalOfTuple_polyTime.comp
    (g := fun z : QTMTInst × TriG × TriG × (FMat × FMat × FMat) =>
      (instG C z.1 i z.2.1 z.2.2.1 z.2.2.2, z.1.dims.length, cat0))
    (hinst.prod (hl.prod (const _)))

/-- The listed triples of the shape of the orientation `i`. -/
theorem triplesGo_polyTime (i : ℕ) : ComputableInPolyTime
    (fun I : QTMTInst => triplesG I i (oG C I i)) QTMTInst.enc (encList encTriG) := by
  have ho : ComputableInPolyTime (fun I : QTMTInst => oG C I i) QTMTInst.enc encBool :=
    pairBal_polyTime hC (othL i)
  have e : (fun I : QTMTInst => triplesG I i (oG C I i)) = fun I =>
      if oG C I i then triplesG I i true else triplesG I i false := by
    funext I
    cases oG C I i <;> rfl
  rw [e]
  exact ComputableInPolyTime.ite ho (triplesG_polyTime i true) (triplesG_polyTime i false)

variable {alg2 : EvalQTMTInst → TransOut}
  (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
include halg2

theorem uniG_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × TriG × TriG => uniG alg2 C z.1 i z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair encTriG encTriG)) QTMTInst.encOut := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × TriG × TriG => z.1)
      (encPair QTMTInst.enc (encPair encTriG encTriG)) QTMTInst.enc := fst _ _
  have hm := GroupIso.W5Deep.qm_polyTime.comp hI
  have ha : ComputableInPolyTime
      (fun q : (QTMTInst × TriG × TriG) × (FMat × FMat × FMat) =>
        alg2 (evalG C q.1.1 i q.1.2.1 q.1.2.2 q.2))
      (encPair (encPair QTMTInst.enc (encPair encTriG encTriG)) encK3) QTMTInst.encOut :=
    halg2.comp (g := fun q : (QTMTInst × TriG × TriG) × (FMat × FMat × FMat) =>
        evalG C q.1.1 i q.1.2.1 q.1.2.2 q.2) ((evalG_polyTime hC i).comp
      (g := fun q : (QTMTInst × TriG × TriG) × (FMat × FMat × FMat) =>
        (q.1.1, q.1.2.1, q.1.2.2, q.2))
      (((fst _ _).comp (fst _ _)).prod (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod
        (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod (snd _ _)))))
  have hl : ComputableInPolyTime (fun z : QTMTInst × TriG × TriG =>
      (kTri C z.1 i).map fun cs => alg2 (evalG C z.1 i z.2.1 z.2.2 cs))
      (encPair QTMTInst.enc (encPair encTriG encTriG)) (encList QTMTInst.encOut) :=
    mapWithInput (f := fun (z : QTMTInst × TriG × TriG) cs =>
      alg2 (evalG C z.1 i z.2.1 z.2.2 cs)) ((kTri_polyTime hC i).comp hI) ha
  have e : (fun z : QTMTInst × TriG × TriG => uniG alg2 C z.1 i z.2.1 z.2.2) =
      (fun w : ℕ × List TransOut => GroupIso.W16T3b.unionOut w.1 w.2) ∘
        (fun z : QTMTInst × TriG × TriG =>
          (z.1.m, (kTri C z.1 i).map fun cs => alg2 (evalG C z.1 i z.2.1 z.2.2 cs))) := by
    funext z
    simp only [Function.comp_apply]
    rfl
  rw [e]
  exact GroupIso.W16T3b.unionOut_polyTime.comp (hm.prod hl)

attribute [local irreducible] uniG in
theorem ansG_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × TriG => ansG alg2 C z.1 i z.2)
    (encPair QTMTInst.enc encTriG) (encList (encPair encPermL encPermLs)) := by
  have e : (fun z : QTMTInst × TriG => ansG alg2 C z.1 i z.2) = fun z =>
      (triplesG z.1 i (oG C z.1 i)).flatMap fun S' =>
        (uniG alg2 C z.1 i z.2 S').elim [] fun x => [x] := by
    funext z
    rw [ansG, List.filterMap_eq_flatMap_toList]
    exact congrArg (fun F => List.flatMap F (triplesG z.1 i (oG C z.1 i)))
      (funext fun S' => toList_eq_elim _)
  rw [e]
  have ha : ComputableInPolyTime
      (fun q : (QTMTInst × TriG) × TriG => uniG alg2 C q.1.1 i q.1.2 q.2)
      (encPair (encPair QTMTInst.enc encTriG) encTriG) QTMTInst.encOut :=
    (uniG_polyTime hC halg2 i).comp
      (g := fun q : (QTMTInst × TriG) × TriG => (q.1.1, q.1.2, q.2))
      (((fst _ _).comp (fst _ _)).prod (((snd _ _).comp (fst _ _)).prod (snd _ _)))
  refine flatMapWithInput ((triplesGo_polyTime hC i).comp (fst _ _)) ?_
  exact optionElimWithInput (value := fun q : (QTMTInst × TriG) × TriG =>
      uniG alg2 C q.1.1 i q.1.2 q.2) (fallback := fun _ => [])
    (body := fun _ x => [x]) ha (const _) (by polytime)

/-- **The candidate cosets are computed in polynomial time** when the degree-2 algorithm is. -/
theorem cosG_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × TriG => cosG alg2 C z.1 i z.2) (encPair QTMTInst.enc encTriG)
      encTCore := by
  have ha := ansG_polyTime hC halg2 i
  have hm := GroupIso.W5Deep.qm_polyTime.comp (fst QTMTInst.enc encTriG)
  have hc := compress_polyTime sgT_polyTime
  have hfst : ComputableInPolyTime (fun z : QTMTInst × TriG =>
      (ansG alg2 C z.1 i z.2).map Prod.fst) (encPair QTMTInst.enc encTriG) encPermLs := by
    polytime
  have hhd : ComputableInPolyTime (fun z : QTMTInst × TriG =>
      ((ansG alg2 C z.1 i z.2).headD ([], [])).2) (encPair QTMTInst.enc encTriG) encPermLs :=
    (snd _ _).comp (listHeadDWithInput ha (const _))
  have hk := hc.comp (g := fun z : QTMTInst × TriG =>
    (z.1.m, ((ansG alg2 C z.1 i z.2).headD ([], [])).2)) (hm.prod hhd)
  exact (const _).prod (hfst.prod hk)

omit halg2 in
theorem failG_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => failG C z.1 i z.2) encIT encTriG := by
  have hl := (triplesGo_polyTime hC i).comp (fst QTMTInst.enc encFVec)
  have ht := (by polytime : ComputableInPolyTime (fun b : Bool => !b) encBool encBool).comp
    (tupOKG_polyTime hC i)
  simp only [Function.comp_def] at hl ht
  have hf : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      (triplesG z.1 i (oG C z.1 i)).find? fun S => !tupOKG C z.1 i z.2 S) encIT
        (encOption encTriG) :=
    findWithInput (test := fun (z : QTMTInst × FVec) S => !tupOKG C z.1 i z.2 S)
      (list := fun z => triplesG z.1 i (oG C z.1 i)) hl ht
  have hd : ComputableInPolyTime
      (fun o : Option TriG => o.getD (([], [], []), ([], [], []), ([], [], [])))
      (encOption encTriG) encTriG := by polytime
  unfold failG
  exact hd.comp hf

/-- **The bad-tuple family is computed in polynomial time** when the degree-2 algorithm is. -/
theorem badMG_polyTime : ComputableInPolyTime (badMG alg2 C) encCallSt encAlt := by
  have hq : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hqx : ComputableInPolyTime (fun g : CallSt => (g.1, g.1.x)) encCallSt encIT :=
    hq.prod (qx_polyTime.comp hq)
  have hp : ∀ i, ComputableInPolyTime (fun g : CallSt =>
      pairB C g.1 i && tupPG C g.1 i (oG C g.1 i) g.1.x) encCallSt encBool := by
    intro i
    have h1 := (pairBal_polyTime hC i).comp hq
    have h2 := (tupPGo_polyTime hC i).comp hqx
    simp only [Function.comp_def] at h1 h2
    exact (by polytime : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encPair encBool encBool) encBool).comp (h1.prod h2)
  have hB : ∀ i, ComputableInPolyTime (badIG alg2 C i) encCallSt encAlt := by
    intro i
    have hS := (failG_polyTime hC i).comp hqx
    have hc := (cosG_polyTime hC halg2 i).comp
      (g := fun g : CallSt => (g.1, failG C g.1 i g.1.x)) (hq.prod hS)
    have h0 : ComputableInPolyTime (fun _ : CallSt => (none : Option CallSt)) encCallSt
        (encOption encCallSt) := const _
    exact h0.prod hc
  unfold badMG
  exact ComputableInPolyTime.ite (hp 0) (hB 0) (ComputableInPolyTime.ite (hp 1) (hB 1) (hB 2))

end GroupIso.W21PGL
