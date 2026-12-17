import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.Inj
import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.InstPoly
import GroupIso.ThreeTensor.TTI2.Deep.T.PolyPlan

/-!
# The balanced one-pair pattern: polynomial time of the answer from candidate actions

Not a section of the paper: the frame instance `W18Bal.evalInstF` is a list-level edit of the
call (`evalInstF_polyTime`), and the answer `W18Bal.injOut` from a polynomial-time list of
candidate actions is computed in polynomial time (`injOut_polyTime`), from the algorithm of
`transport:degree-two-evaluation`, the solving algorithm of Step G2, the restricted comparisons
(`W5Deep.rCall`, with the cited membership algorithm) and `transport:union`.
-/

namespace GroupIso.W18Bal

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt encQT tuple_polyTime compress compress_polyTime mulOut
  mulOut_polyTime)
open GroupIso.Deg2.Alg2 (qtmtOfTuple_polyTime fibInst fibInst_polyTime)
open GroupIso.W10DeepG2 (unitRows unitRows_polyTime evalOfTuple_polyTime presInst
  presInst_polyTime)
open GroupIso.W11DeepT (cat0 cList cList_polyTime)
open GroupIso.W4Deep (membA membA_polyTime f1_polyTime qN_polyTime)
open GroupIso.W5Deep (rCall sgT sgT_polyTime)

/-! ### The frame instance -/

/-- The module `(V_k^*)^n` in tuple form. -/
def shapeFT (k n : ℕ) : List (List (ℕ × Bool × ℕ)) := (List.range n).map fun _ => [(k, true, 0)]

theorem shapeF_rep (k : ℕ) : ∀ n, shapeF k n = List.replicate n [⟨k, true, 0⟩]
  | 0 => rfl
  | n + 1 => by rw [shapeF, shapeF_rep k n]; rfl

theorem shapeFT_map (k n : ℕ) :
    (shapeFT k n).map (List.map fun f => (⟨f.1, f.2.1, f.2.2⟩ : Factor)) = shapeF k n := by
  rw [shapeF_rep]
  apply List.ext_getElem <;> simp [shapeFT]

/-- The listed marks as a flat vector. -/
def vecFL (p n : ℕ) (vs : List FVec) : FVec := vs.flatMap fun v => FpLA.toFVec (FpLA.vecN p n v)

theorem vecF_eq (p n : ℕ) : ∀ vs : List FVec, vecF p n vs = vecFL p n vs
  | [] => rfl
  | v :: vs => by rw [vecF, vecF_eq p n vs, vecFL, vecFL, List.flatMap_cons]

/-- The frame instance in tuple form. -/
def instFT (k : ℕ) (t : QTMTInst.Tuple) (vs ws : List FVec) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, shapeFT k vs.length, [],
    unitRows (vs.length * GroupIso.ThreeTensor.TTI2.natAt t.2.2.2.1 k),
    cList t.2.2.1 (vs.length * GroupIso.ThreeTensor.TTI2.natAt t.2.2.2.1 k),
    vecFL t.1.1 (GroupIso.ThreeTensor.TTI2.natAt t.2.2.2.1 k) vs,
    vecFL t.1.1 (GroupIso.ThreeTensor.TTI2.natAt t.2.2.2.1 k) (normF vs.length ws),
    t.2.2.2.2.2.2.2.2.2.2.2)

theorem instF_eq (k : ℕ) (I : QTMTInst) (vs ws : List FVec) :
    instF I k vs ws = QTMTInst.equivTuple.symm (instFT k (QTMTInst.equivTuple I) vs ws) := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  simp only [instF, instFT, QTMTInst.equivTuple, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
    shapeFT_map, vecF_eq, QTMTInst.d, cList, GroupIso.ThreeTensor.TTI2.natAt]

theorem vecFL_polyTime : ComputableInPolyTime
    (fun q : ℕ × ℕ × List FVec => vecFL q.1 q.2.1 q.2.2)
    (encPair encUnary (encPair encUnary (encList QTMTInst.encFVec))) QTMTInst.encFVec := by
  unfold vecFL
  refine flatMapWithInput (f := fun (q : ℕ × ℕ × List FVec) (v : FVec) =>
    FpLA.toFVec (FpLA.vecN q.1 q.2.1 v)) ((snd _ _).comp (snd _ _)) ?_
  exact FpLA.toFVec_polyTime.comp (FpLA.vecN_polyTime.comp
    (g := fun z : (ℕ × ℕ × List FVec) × FVec => (z.1.1, z.1.2.1, z.2)) (by polytime))

theorem shapeFT_polyTime (k : ℕ) : ComputableInPolyTime (shapeFT k) encUnary
    (encList (encList (encPair encUnary (encPair encBool encUnary)))) := by
  unfold shapeFT
  polytime

theorem instFT_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst.Tuple × List FVec × List FVec => instFT k z.1 z.2.1 z.2.2)
    (encPair encQT (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec))) encQT := by
  have hn := GroupIso.ThreeTensor.TTI2.natAt_polyTime
  have hu := unitRows_polyTime
  have hc := cList_polyTime
  have hx := vecFL_polyTime
  have hs := shapeFT_polyTime k
  have hN := GroupIso.W16T3b.normL_polyTime
  unfold instFT normF
  polytime

theorem instF_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × List FVec × List FVec => instF z.1 k z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec)))
    QTMTInst.enc := by
  have e : (fun z : QTMTInst × List FVec × List FVec => instF z.1 k z.2.1 z.2.2) =
      fun z => QTMTInst.equivTuple.symm (instFT k (QTMTInst.equivTuple z.1) z.2.1 z.2.2) :=
    funext fun z => instF_eq k z.1 z.2.1 z.2.2
  rw [e]
  refine qtmtOfTuple_polyTime.comp
    (g := fun z : QTMTInst × List FVec × List FVec =>
      instFT k (QTMTInst.equivTuple z.1) z.2.1 z.2.2) ?_
  exact (instFT_polyTime k).comp
    (g := fun z : QTMTInst × List FVec × List FVec => (QTMTInst.equivTuple z.1, z.2.1, z.2.2))
    ((tuple_polyTime.comp (fst _ _)).prod (snd _ _))

/-- **The frame instance is computed in polynomial time.** -/
theorem evalInstF_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × List FVec × List FVec => evalInstF z.1 k z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec)))
    EvalQTMTInst.enc := by
  have e : (fun z : QTMTInst × List FVec × List FVec => evalInstF z.1 k z.2.1 z.2.2) =
      fun z => EvalQTMTInst.equivTuple.symm (instF z.1 k z.2.1 z.2.2, z.1.dims.length, cat0) :=
    rfl
  rw [e]
  have hl : ComputableInPolyTime (fun z : QTMTInst × List FVec × List FVec => z.1.dims.length)
      (encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec)))
      encUnary := by
    have h := GroupIso.W9Deep.qdims_polyTime
    polytime
  exact evalOfTuple_polyTime.comp
    (g := fun z : QTMTInst × List FVec × List FVec => (instF z.1 k z.2.1 z.2.2, z.1.dims.length, cat0))
    ((instF_polyTime k).prod (hl.prod (const _)))

/-! ### The restricted comparison -/

theorem rCall_polyTime : ComputableInPolyTime
    (fun z : CallSt × List ℕ × List (List ℕ) => rCall z.1 z.2.1 z.2.2)
    (encPair encCallSt (encPair encPermL encPermLs)) encCallSt := by
  have hf : ComputableInPolyTime (fun z : CallSt × List ℕ × List (List ℕ) => z.1.1)
      (encPair encCallSt (encPair encPermL encPermLs)) QTMTInst.enc :=
    f1_polyTime.comp (fst _ _)
  have hJ : ComputableInPolyTime (fun z : CallSt × List ℕ × List (List ℕ) =>
      fibInst membA z.1.1 z.1.1.N z.2.1 z.2.2)
      (encPair encCallSt (encPair encPermL encPermLs)) QTMTInst.enc :=
    (fibInst_polyTime membA_polyTime).comp (g := fun z : CallSt × List ℕ × List (List ℕ) =>
      (z.1.1, z.1.1.N, z.2.1, z.2.2))
      (hf.prod ((qN_polyTime.comp hf).prod (((fst _ _).comp (snd _ _)).prod
        ((snd _ _).comp (snd _ _)))))
  have hb : ComputableInPolyTime (fun z : CallSt × List ℕ × List (List ℕ) => z.1.2)
      (encPair encCallSt (encPair encPermL encPermLs)) GroupIso.Deg2.Alg.encBook :=
    (snd _ _).comp (fst _ _)
  exact hJ.prod hb

/-! ### The answer -/

/-- **The answer for one candidate is computed in polynomial time** when `alg2` and `g2s` are. -/
theorem candOut_polyTime {alg2 : EvalQTMTInst → TransOut}
    (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
    {g2s : CallSt × EvalQTMTInst → TransOut}
    (hg2s : ComputableInPolyTime g2s (encPair encCallSt EvalQTMTInst.enc) QTMTInst.encOut)
    (i : ℕ) : ComputableInPolyTime (fun z : CallSt × List FVec => candOut alg2 g2s i z.1 z.2)
      (encPair encCallSt (encList QTMTInst.encFVec)) QTMTInst.encOut := by
  have hI : ComputableInPolyTime (fun z : CallSt × List FVec => z.1.1)
      (encPair encCallSt (encList QTMTInst.encFVec)) QTMTInst.enc :=
    f1_polyTime.comp (fst _ _)
  have hd := (GroupIso.W9Deep.qdk_polyTime i).comp hI
  have hu := unitRows_polyTime.comp hd
  have hval : ComputableInPolyTime
      (fun z : CallSt × List FVec => alg2 (evalInstF z.1.1 i (unitRows (z.1.1.d i)) z.2))
      (encPair encCallSt (encList QTMTInst.encFVec)) QTMTInst.encOut :=
    halg2.comp ((evalInstF_polyTime i).comp
      (g := fun z : CallSt × List FVec => (z.1.1, unitRows (z.1.1.d i), z.2))
      (hI.prod (hu.prod (snd _ _))))
  -- the body, on the call and the answer of the frame instance
  have hm : ComputableInPolyTime
      (fun w : (CallSt × List FVec) × (List ℕ × List (List ℕ)) => w.1.1.1.m)
      (encPair (encPair encCallSt (encList QTMTInst.encFVec)) (encPair encPermL encPermLs))
      encUnary := GroupIso.W5Deep.qm_polyTime.comp (f1_polyTime.comp ((fst _ _).comp (fst _ _)))
  have hgc : ComputableInPolyTime
      (fun w : (CallSt × List FVec) × (List ℕ × List (List ℕ)) =>
        compress sgT w.1.1.1.m w.2.2)
      (encPair (encPair encCallSt (encList QTMTInst.encFVec)) (encPair encPermL encPermLs))
      encPermLs :=
    (compress_polyTime sgT_polyTime).comp
      (g := fun w : (CallSt × List FVec) × (List ℕ × List (List ℕ)) => (w.1.1.1.m, w.2.2))
      (hm.prod ((snd _ _).comp (snd _ _)))
  have hq : ComputableInPolyTime
      (fun w : (CallSt × List FVec) × (List ℕ × List (List ℕ)) =>
        rCall w.1.1 w.2.1 (compress sgT w.1.1.1.m w.2.2))
      (encPair (encPair encCallSt (encList QTMTInst.encFVec)) (encPair encPermL encPermLs))
      encCallSt :=
    rCall_polyTime.comp
      (g := fun w : (CallSt × List FVec) × (List ℕ × List (List ℕ)) =>
        (w.1.1, w.2.1, compress sgT w.1.1.1.m w.2.2))
      (((fst _ _).comp (fst _ _)).prod (((fst _ _).comp (snd _ _)).prod hgc))
  have hpres : ComputableInPolyTime
      (fun w : (CallSt × List FVec) × (List ℕ × List (List ℕ)) =>
        presInst (rCall w.1.1 w.2.1 (compress sgT w.1.1.1.m w.2.2)).1 i)
      (encPair (encPair encCallSt (encList QTMTInst.encFVec)) (encPair encPermL encPermLs))
      EvalQTMTInst.enc :=
    (presInst_polyTime i).comp (f1_polyTime.comp hq)
  have hans : ComputableInPolyTime
      (fun w : (CallSt × List FVec) × (List ℕ × List (List ℕ)) =>
        g2s (rCall w.1.1 w.2.1 (compress sgT w.1.1.1.m w.2.2),
          presInst (rCall w.1.1 w.2.1 (compress sgT w.1.1.1.m w.2.2)).1 i))
      (encPair (encPair encCallSt (encList QTMTInst.encFVec)) (encPair encPermL encPermLs))
      QTMTInst.encOut :=
    hg2s.comp (hq.prod hpres)
  have hbody : ComputableInPolyTime
      (fun w : (CallSt × List FVec) × (List ℕ × List (List ℕ)) =>
        mulOut w.1.1.1.m w.2.1 (g2s (rCall w.1.1 w.2.1 (compress sgT w.1.1.1.m w.2.2),
          presInst (rCall w.1.1 w.2.1 (compress sgT w.1.1.1.m w.2.2)).1 i)))
      (encPair (encPair encCallSt (encList QTMTInst.encFVec)) (encPair encPermL encPermLs))
      QTMTInst.encOut :=
    mulOut_polyTime.comp
      (g := fun w : (CallSt × List FVec) × (List ℕ × List (List ℕ)) =>
        (w.1.1.1.m, w.2.1, g2s (rCall w.1.1 w.2.1 (compress sgT w.1.1.1.m w.2.2),
          presInst (rCall w.1.1 w.2.1 (compress sgT w.1.1.1.m w.2.2)).1 i)))
      (hm.prod (((fst _ _).comp (snd _ _)).prod hans))
  unfold candOut
  exact optionElimWithInput (encB := encPair encPermL encPermLs)
    (value := fun z : CallSt × List FVec => alg2 (evalInstF z.1.1 i (unitRows (z.1.1.d i)) z.2))
    (fallback := fun _ => (none : TransOut))
    (body := fun z a => mulOut z.1.1.m a.1 (g2s (rCall z.1 a.1 (compress sgT z.1.1.m a.2),
      presInst (rCall z.1 a.1 (compress sgT z.1.1.m a.2)).1 i)))
    hval (const _) hbody

/-- **The answer from candidate actions is computed in polynomial time** when `alg2`, `g2s` and
the candidates are. -/
theorem injOut_polyTime {alg2 : EvalQTMTInst → TransOut}
    (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
    {g2s : CallSt × EvalQTMTInst → TransOut}
    (hg2s : ComputableInPolyTime g2s (encPair encCallSt EvalQTMTInst.enc) QTMTInst.encOut)
    {cands : CallSt → List (List FVec)}
    (hcands : ComputableInPolyTime cands encCallSt (encList (encList QTMTInst.encFVec))) (i : ℕ) :
    ComputableInPolyTime (injOut alg2 g2s cands i) encCallSt QTMTInst.encOut := by
  have hm : ComputableInPolyTime (fun g : CallSt => g.1.m) encCallSt encUnary :=
    GroupIso.W5Deep.qm_polyTime.comp f1_polyTime
  have hl : ComputableInPolyTime (fun g : CallSt => (cands g).map (candOut alg2 g2s i g))
      encCallSt (encList QTMTInst.encOut) :=
    mapWithInput (f := fun (g : CallSt) (c : List FVec) => candOut alg2 g2s i g c) hcands
      (candOut_polyTime halg2 hg2s i)
  exact GroupIso.W16T3b.unionOut_polyTime.comp
    (g := fun g : CallSt => (g.1.m, (cands g).map (candOut alg2 g2s i g))) (hm.prod hl)

end GroupIso.W18Bal
