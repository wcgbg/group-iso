import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.PolyA
import GroupIso.ThreeTensor.TTI2.Deep.T.PolyT1

/-!
# The high-rank marked family: polynomial time

`hrWith_polyTime`: the high-rank marked family is computed in polynomial time when the degree-2
algorithm is: at each fixed position `k` (`hrK`), from the certificates of
`TTI2/Deep/W18Unbal/PolyA.lean`, of the pencil lists (`W17Unbal.conM_polyTime`,
`W17Unbal.qM_polyTime`, `W17Unbal.crkK_polyTime`) and of the cosets of Step T1; and at the
unpaired position by `W17Unbal.dispatch3`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt encQT tuple_polyTime compress compress_polyTime)
open GroupIso.Deg2.Alg2 (qtmtOfTuple_polyTime)
open GroupIso.Deg2.Alg2.FpA (dotP)
open GroupIso.W9Deep (lcC1 othJ othL qp_polyTime qdk_polyTime qbudget_polyTime qdims_polyTime)
open GroupIso.W10DeepG2 (unitRows unitRows_polyTime evalOfTuple_polyTime)
open GroupIso.W11DeepT (zeroV vec2 cat0 vec2_polyTime cList encTCore)
open GroupIso.W16Jz (bB)
open GroupIso.W17Unbal (uIdx conM qM)
open GroupIso.W5Deep (sgT sgT_polyTime)
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_polyTime')
open GroupIso.W14G7P (AltOut encAlt)

/-! ### The degree-2 instance -/

/-- The module `A_j ⊕ (V_k ⊗ V_l)` in tuple form. -/
def shapeUT (k : ℕ) : List (List (ℕ × Bool × ℕ)) :=
  [[(othJ k, true, 0)], [(k, false, 0), (othL k, false, 0)]]

/-- `dim A_j + dim V_k · dim V_l` from the list of dimensions. -/
def nnU (k : ℕ) (ds : List ℕ) : ℕ :=
  GroupIso.ThreeTensor.TTI2.natAt ds (othJ k) +
    GroupIso.ThreeTensor.TTI2.natAt ds k * GroupIso.ThreeTensor.TTI2.natAt ds (othL k)

/-- The degree-2 instance in tuple form. -/
def instUT (k : ℕ) (t : QTMTInst.Tuple) (x y : FVec) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, shapeUT k, [], unitRows (nnU k t.2.2.2.1),
    cList t.2.2.1 (nnU k t.2.2.2.1), x, y, t.2.2.2.2.2.2.2.2.2.2.2)

theorem instU_eq (k : ℕ) (I : QTMTInst) (x y : FVec) :
    instU k I x y = QTMTInst.equivTuple.symm (instUT k (QTMTInst.equivTuple I) x y) := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x', y', budget⟩
  simp [instUT, instU, QTMTInst.equivTuple, shapeU, shapeUT, QTMTInst.d, nnU, cList,
    GroupIso.ThreeTensor.TTI2.natAt]

theorem nnU_polyTime (k : ℕ) : ComputableInPolyTime (nnU k) (encList encUnary) encUnary := by
  have h := GroupIso.ThreeTensor.TTI2.natAt_polyTime
  have h0 := h.comp (g := fun ds : List ℕ => (ds, othJ k)) (by polytime)
  have h1 := h.comp (g := fun ds : List ℕ => (ds, k)) (by polytime)
  have h2 := h.comp (g := fun ds : List ℕ => (ds, othL k)) (by polytime)
  unfold nnU
  exact unary_add' h0 (unary_mul' h1 h2)

theorem instUT_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst.Tuple × FVec × FVec => instUT k z.1 z.2.1 z.2.2)
    (encPair encQT (encPair QTMTInst.encFVec QTMTInst.encFVec)) encQT := by
  have hn := nnU_polyTime k
  have hu := unitRows_polyTime
  have hc := GroupIso.W11DeepT.cList_polyTime
  unfold instUT shapeUT
  polytime

theorem evalU_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × FVec × FVec => evalU k z.1 z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) EvalQTMTInst.enc := by
  have hi : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => instU k z.1 z.2.1 z.2.2)
      (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) QTMTInst.enc := by
    have e : (fun z : QTMTInst × FVec × FVec => instU k z.1 z.2.1 z.2.2) =
        fun z => QTMTInst.equivTuple.symm (instUT k (QTMTInst.equivTuple z.1) z.2.1 z.2.2) :=
      funext fun z => instU_eq k z.1 z.2.1 z.2.2
    rw [e]
    refine qtmtOfTuple_polyTime.comp
      (g := fun z : QTMTInst × FVec × FVec => instUT k (QTMTInst.equivTuple z.1) z.2.1 z.2.2) ?_
    exact (instUT_polyTime k).comp
      (g := fun z : QTMTInst × FVec × FVec => (QTMTInst.equivTuple z.1, z.2.1, z.2.2))
      ((tuple_polyTime.comp (fst _ _)).prod (snd _ _))
  have e : (fun z : QTMTInst × FVec × FVec => evalU k z.1 z.2.1 z.2.2) =
      fun z => EvalQTMTInst.equivTuple.symm (instU k z.1 z.2.1 z.2.2, z.1.dims.length, cat0) := rfl
  rw [e]
  have hl : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => z.1.dims.length)
      (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) encUnary := by
    have h := qdims_polyTime
    polytime
  exact evalOfTuple_polyTime.comp
    (g := fun z : QTMTInst × FVec × FVec => (instU k z.1 z.2.1 z.2.2, z.1.dims.length, cat0))
    (hi.prod (hl.prod (const _)))

theorem pairsK_polyTime (k : ℕ) : ComputableInPolyTime (pairsK k) QTMTInst.enc
    (encList (encPair QTMTInst.encFVec QTMTInst.encFVec)) := by
  have hj := allVecs_polyTime' qp_polyTime (qdk_polyTime (othJ k)) qbudget_polyTime
  have hl := allVecs_polyTime' qp_polyTime (qdk_polyTime (othL k)) qbudget_polyTime
  unfold pairsK
  refine flatMapWithInput hj ?_
  refine mapWithInput (f := fun (q : QTMTInst × FVec) (w : FVec) => (q.2, w))
    (hl.comp (fst _ _)) ?_
  polytime

section Fixed

variable {C : ℕ} (hC : lcC1 ≤ C) (k : ℕ) (hk : k < 3)
include hC hk

theorem obsK_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × FVec × FVec => obsK C k z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec)))
    QTMTInst.encFVec := by
  let E := encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec
    QTMTInst.encFVec))
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec × FVec => z.1) E QTMTInst.enc :=
    fst _ _
  have hv : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec × FVec => z.2.1) E
      QTMTInst.encFVec := (fst _ _).comp (snd _ _)
  have hw : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec × FVec => z.2.2.1) E
      QTMTInst.encFVec := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hT : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec × FVec => z.2.2.2) E
      QTMTInst.encFVec := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hp := qp_polyTime.comp hI
  have hdk := (qdk_polyTime k).comp hI
  have hdj := (qdk_polyTime (othJ k)).comp hI
  have hdl := (qdk_polyTime (othL k)).comp hI
  have hη := (GroupIso.W17Unbal.bB_polyTime hC k).comp hI
  have hn : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec × FVec => (bB C z.1 k).length) E
      encUnary := by polytime
  have hcon := (GroupIso.W17Unbal.conM_polyTime k hk).comp
    (g := fun z : QTMTInst × FVec × FVec × FVec => (z.1, z.2.1, z.2.2.2)) (hI.prod (hv.prod hT))
  have hq := (GroupIso.W17Unbal.qM_polyTime k).comp
    (g := fun z : QTMTInst × FVec × FVec × FVec => (z.1, bB C z.1 k, z.2.1)) (hI.prod (hη.prod hv))
  have hx := xVs_polyTime.comp
    (g := fun z : QTMTInst × FVec × FVec × FVec =>
      (z.1.field.p, z.1.d (othJ k), z.1.d (othL k), bB C z.1 k, z.2.2.1))
    (hp.prod (hdj.prod (hdl.prod (hη.prod hw))))
  have hP := projL_polyTime.comp
    (g := fun z : QTMTInst × FVec × FVec × FVec =>
      (z.1.field.p, z.1.d (othL k), (bB C z.1 k).length, qM z.1 k (bB C z.1 k) z.2.1,
        xVs z.1.field.p (z.1.d (othJ k)) (z.1.d (othL k)) (bB C z.1 k) z.2.2.1))
    (hp.prod (hdl.prod (hn.prod (hq.prod hx))))
  exact oVec_polyTime.comp
    (g := fun z : QTMTInst × FVec × FVec × FVec =>
      (z.1.field.p, z.1.d k, z.1.d (othL k), conM z.1 k z.2.1 z.2.2.2,
        projL z.1.field.p (z.1.d (othL k)) (bB C z.1 k).length (qM z.1 k (bB C z.1 k) z.2.1)
          (xVs z.1.field.p (z.1.d (othJ k)) (z.1.d (othL k)) (bB C z.1 k) z.2.2.1)))
    (hp.prod (hdk.prod (hdl.prod (hcon.prod hP))))

theorem pairV_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × FVec × FVec => pairV C k z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec)))
    QTMTInst.encFVec := by
  have ho := obsK_polyTime hC k hk
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec × FVec => z.1)
      (encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec)))
      QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have hdj := (qdk_polyTime (othJ k)).comp hI
  exact vec2_polyTime.comp
    (g := fun z : QTMTInst × FVec × FVec × FVec =>
      (z.1.field.p, z.1.d (othJ k), z.2.1, obsK C k z.1 z.2.1 z.2.2.1 z.2.2.2))
    (hp.prod (hdj.prod (((fst _ _).comp (snd _ _)).prod ho)))

theorem okPair_polyTime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × FVec × FVec => okPair C k z.1.1 z.1.2 z.2)
    (encPair (encPair QTMTInst.enc QTMTInst.encFVec) (encPair QTMTInst.encFVec QTMTInst.encFVec))
    encBool := by
  let E := encPair (encPair QTMTInst.enc QTMTInst.encFVec)
    (encPair QTMTInst.encFVec QTMTInst.encFVec)
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × FVec × FVec => z.1.1) E
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hc := (GroupIso.W17Unbal.crkK_polyTime hC k hk).comp
    (g := fun z : (QTMTInst × FVec) × FVec × FVec => (z.1.1, z.1.2, z.2.1))
    (hI.prod (((snd _ _).comp (fst _ _)).prod ((fst _ _).comp (snd _ _))))
  have hη := (GroupIso.W17Unbal.bB_polyTime hC k).comp hI
  have hq := (GroupIso.W17Unbal.qM_polyTime k).comp
    (g := fun z : (QTMTInst × FVec) × FVec × FVec => (z.1.1, bB C z.1.1 k, z.2.1))
    (hI.prod (hη.prod ((fst _ _).comp (snd _ _))))
  have hj := (qdk_polyTime (othJ k)).comp hI
  have hp := qp_polyTime.comp hI
  have hl := (qdk_polyTime (othL k)).comp hI
  have hany : ComputableInPolyTime (fun z : (QTMTInst × FVec) × FVec × FVec =>
      (qM z.1.1 k (bB C z.1.1 k) z.2.1).any fun row =>
        decide (0 < dotP z.1.1.field.p (z.1.1.d (othL k)) row z.2.2)) E encBool := by
    refine anyWithInput hq ?_
    have hI2 : ComputableInPolyTime (fun q : ((QTMTInst × FVec) × FVec × FVec) × FVec => q.1.1.1)
        (encPair E QTMTInst.encFVec) QTMTInst.enc := hI.comp (fst _ _)
    have hd := GroupIso.Deg2.Alg2.FpA.dotP_polyTime'
      (p := fun q : ((QTMTInst × FVec) × FVec × FVec) × FVec => q.1.1.1.field.p)
      (n := fun q => q.1.1.1.d (othL k)) (r := fun q => q.2) (v := fun q => q.1.2.2)
      (qp_polyTime.comp hI2) ((qdk_polyTime (othL k)).comp hI2) (snd _ _) (by polytime)
    exact (show ComputableInPolyTime (fun x : ℕ => decide (0 < x)) encUnary encBool by
      polytime).comp hd
  have hdec := (show ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 ≤ 64 * x.2))
    (encPair encUnary encUnary) encBool by polytime).comp
      (g := fun z : (QTMTInst × FVec) × FVec × FVec =>
        (z.1.1.d (othJ k), GroupIso.W17Unbal.crkK C k z.1.1 z.1.2 z.2.1)) (hj.prod hc)
  have hand := (show ComputableInPolyTime (fun b : Bool × Bool => b.1 && b.2)
    (encPair encBool encBool) encBool by polytime).comp (hdec.prod hany)
  exact hand

theorem firstPair_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec => firstPair C k z.1 z.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) (encOption (encPair QTMTInst.encFVec QTMTInst.encFVec)) := by
  unfold firstPair
  exact findWith (test := fun q : (QTMTInst × FVec) × FVec × FVec => okPair C k q.1.1 q.1.2 q.2)
    (par := fun z => z) (list := fun z => pairsK k z.1) (okPair_polyTime hC k hk) id'
    ((pairsK_polyTime k).comp (fst _ _))

variable {alg2 : EvalQTMTInst → TransOut}
  (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
include halg2

theorem ansU_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × FVec => ansU alg2 C k z.1 (z.2.1, z.2.2))
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec))
    (encList (encPair encPermL encPermLs)) := by
  let E := encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)
  have e : (fun z : QTMTInst × FVec × FVec => ansU alg2 C k z.1 (z.2.1, z.2.2)) = fun z =>
      (pairsK k z.1).flatMap fun vw' =>
        (alg2 (evalU k z.1 (pairV C k z.1 z.2.1 z.2.2 z.1.x)
          (pairV C k z.1 vw'.1 vw'.2 z.1.y))).elim [] fun x => [x] := by
    funext z
    rw [ansU, List.filterMap_eq_flatMap_toList]
    congr 1
    funext vw'
    cases alg2 (evalU k z.1 (pairV C k z.1 z.2.1 z.2.2 z.1.x) (pairV C k z.1 vw'.1 vw'.2 z.1.y)) <;>
      rfl
  rw [e]
  let E2 := encPair E (encPair QTMTInst.encFVec QTMTInst.encFVec)
  have hI : ComputableInPolyTime (fun q : (QTMTInst × FVec × FVec) × FVec × FVec => q.1.1) E2
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hx := GroupIso.W9Deep.qx_polyTime.comp hI
  have hy : ComputableInPolyTime (fun q : (QTMTInst × FVec × FVec) × FVec × FVec => q.1.1.y) E2
      QTMTInst.encFVec := by
    have h := tuple_polyTime
    exact (show ComputableInPolyTime
      (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.2.1) _ _ by polytime).comp hI
  have hsrc := (pairV_polyTime hC k hk).comp
    (g := fun q : (QTMTInst × FVec × FVec) × FVec × FVec => (q.1.1, q.1.2.1, q.1.2.2, q.1.1.x))
    (hI.prod (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod
      (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod hx)))
  have htgt := (pairV_polyTime hC k hk).comp
    (g := fun q : (QTMTInst × FVec × FVec) × FVec × FVec => (q.1.1, q.2.1, q.2.2, q.1.1.y))
    (hI.prod (((fst _ _).comp (snd _ _)).prod (((snd _ _).comp (snd _ _)).prod hy)))
  have ha : ComputableInPolyTime (fun q : (QTMTInst × FVec × FVec) × FVec × FVec =>
      alg2 (evalU k q.1.1 (pairV C k q.1.1 q.1.2.1 q.1.2.2 q.1.1.x)
        (pairV C k q.1.1 q.2.1 q.2.2 q.1.1.y))) E2 QTMTInst.encOut :=
    halg2.comp ((evalU_polyTime k).comp (g := fun q : (QTMTInst × FVec × FVec) × FVec × FVec =>
      (q.1.1, pairV C k q.1.1 q.1.2.1 q.1.2.2 q.1.1.x, pairV C k q.1.1 q.2.1 q.2.2 q.1.1.y))
      (hI.prod (hsrc.prod htgt)))
  refine flatMapWithInput ((pairsK_polyTime k).comp (fst _ _)) ?_
  exact optionElimWithInput (value := fun q : (QTMTInst × FVec × FVec) × FVec × FVec =>
      alg2 (evalU k q.1.1 (pairV C k q.1.1 q.1.2.1 q.1.2.2 q.1.1.x)
        (pairV C k q.1.1 q.2.1 q.2.2 q.1.1.y))) (fallback := fun _ => [])
    (body := fun _ x => [x]) ha (const _) (by polytime)

theorem cosU_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × FVec => cosU alg2 C k z.1 (z.2.1, z.2.2))
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) encTCore := by
  have ha := ansU_polyTime hC k hk halg2
  have hm := GroupIso.W5Deep.qm_polyTime.comp
    (fst QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec))
  have hc := compress_polyTime sgT_polyTime
  have hfst : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec =>
      (ansU alg2 C k z.1 (z.2.1, z.2.2)).map Prod.fst)
      (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) encPermLs := by polytime
  have hhd : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec =>
      ((ansU alg2 C k z.1 (z.2.1, z.2.2)).headD ([], [])).2)
      (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) encPermLs :=
    (snd _ _).comp (listHeadDWithInput ha (const _))
  have hk' := hc.comp (g := fun z : QTMTInst × FVec × FVec =>
    (z.1.m, ((ansU alg2 C k z.1 (z.2.1, z.2.2)).headD ([], [])).2)) (hm.prod hhd)
  exact (const _).prod (hfst.prod hk')

theorem hrK_polyTime : ComputableInPolyTime (hrK alg2 C k) encCallSt encAlt := by
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hx := GroupIso.W9Deep.qx_polyTime.comp hI
  have fx := (firstPair_polyTime hC k hk).comp (g := fun f : CallSt => (f.1, f.1.x)) (hI.prod hx)
  have hcos := cosU_polyTime hC k hk halg2
  unfold hrK
  refine optionElimWithInput (value := fun f : CallSt => firstPair C k f.1 f.1.x)
    (fallback := fun _ => GroupIso.W15Alt.emptyOut)
    (body := fun f vw => (none, cosU alg2 C k f.1 vw)) fx (const _) ?_
  have h := hcos.comp (g := fun q : CallSt × FVec × FVec => (q.1.1, q.2.1, q.2.2)) (by polytime)
  exact (const _).prod h

end Fixed

/-- **The high-rank marked family is computed in polynomial time** when the degree-2 algorithm
is. -/
theorem hrWith_polyTime {C : ℕ} (hC : lcC1 ≤ C) {alg2 : EvalQTMTInst → TransOut}
    (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (hrWith alg2 C) encCallSt encAlt := by
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hu := (GroupIso.W17Unbal.uIdx_polyTime hC).comp hI
  exact GroupIso.W17Unbal.dispatch3 (F := fun k (f : CallSt) => hrK alg2 C k f) hu
    (fun f => GroupIso.W17Unbal.uIdx_lt C f.1) fun k hk => hrK_polyTime hC k hk halg2

end GroupIso.W18Unbal
