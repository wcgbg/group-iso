import GroupIso.ThreeTensor.TTI2.Deep.G1.Call
import GroupIso.ThreeTensor.TTI2.Deep.G1.PolyBox
import GroupIso.ThreeTensor.TTI2.PolyTime
import GroupIso.Deg2.Alg2.FibPolyTime

/-!
# Step G1: polynomial time

Not a section of the paper: Step G1 (`g1A`) and its fibre builder (`fib1A membA`) are
polynomial-time (`g1A_polyTime`, `fib1A_polyTime`), from the polynomial-time invariant subspace and
greedy basis of `thm:group-1` (`MatrixGroup.Alg.nextSub`, `selB`), linear algebra over `F_p`, the
layer comparisons (`childInst_polyTime`), the fibre instance (`Deg2.Alg2.fibInst_polyTime`) and
the cited membership algorithm.
-/

namespace GroupIso.W4Deep

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt encQT tuple_polyTime)
open GroupIso.Deg2.Alg2 (fibInst encFibI fibInst_polyTime)
open GroupIso.GroupIsoSec.ModAlg (colsMatR invL units combo invL_polyTime' combo_polyTime')
open GroupIso.MatrixGroup.Alg (nextSub selB nextSub_polyTime' selB_polyTime' colsMatR_polyTime')
open GroupIso.ThreeTensor.TTI (TLoc FibIn encTLoc encFibIn)
open GroupIso.ThreeTensor.TTI2

/-! ### The adapted basis -/

theorem qbud_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.budget) QTMTInst.enc
    encUnary := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.2.2)
    _ _ by polytime)

theorem gensK_polyTime (k : ℕ) : ComputableInPolyTime (fun J : QTMTInst => gensK J k)
    QTMTInst.enc (encList encFMat) := by
  have h := qReps_polyTime
  unfold gensK
  polytime

theorem subK_polyTime (k : ℕ) : ComputableInPolyTime (fun J : QTMTInst => subK J k)
    QTMTInst.enc (encList encFVec) := by
  unfold subK
  exact nextSub_polyTime' qP_polyTime (qd_polyTime k) qbud_polyTime (gensK_polyTime k)
    (ComputableInPolyTime.const _)

theorem lsub_polyTime (k : ℕ) : ComputableInPolyTime (fun J : QTMTInst => (subK J k).length)
    QTMTInst.enc encUnary := by
  have h := subK_polyTime k
  polytime

theorem splitB_polyTime (k : ℕ) : ComputableInPolyTime (fun J : QTMTInst => splitB J k)
    QTMTInst.enc encBool := by
  have h := lsub_polyTime k
  have hd := qd_polyTime k
  unfold splitB
  polytime

theorem colsK_polyTime (k : ℕ) : ComputableInPolyTime (fun J : QTMTInst => colsK J k)
    QTMTInst.enc (encList encFVec) := by
  have h := subK_polyTime k
  have hs := selB_polyTime' qP_polyTime (qd_polyTime k) h
    (GroupIso.GroupIsoSec.ModAlg.units_polyTime.comp (qd_polyTime k))
  unfold colsK
  polytime

theorem bK_polyTime (k : ℕ) : ComputableInPolyTime (fun J : QTMTInst => bK J k)
    QTMTInst.enc encFMat :=
  colsMatR_polyTime' (qd_polyTime k) (colsK_polyTime k)

theorem biK_polyTime (k : ℕ) : ComputableInPolyTime (fun J : QTMTInst => biK J k)
    QTMTInst.enc encFMat :=
  invL_polyTime' qP_polyTime (qd_polyTime k) (bK_polyTime k)

/-! ### The quotient call -/

theorem f1_polyTime : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc :=
  ComputableInPolyTime.fst _ _

theorem qCall_polyTime (k : ℕ) : ComputableInPolyTime (fun f : CallSt => qCall f k) encCallSt
    encCallSt := by
  have hpar : ComputableInPolyTime (fun f : CallSt => ((f.1, (subK f.1 k).length,
      f.1.d k - (subK f.1 k).length, bK f.1 k, biK f.1 k) : CPar)) encCallSt encCPar :=
    f1_polyTime.prod (((lsub_polyTime k).comp f1_polyTime).prod
      ((ComputableInPolyTime.unary_sub' ((qd_polyTime k).comp f1_polyTime)
        ((lsub_polyTime k).comp f1_polyTime)).prod
        (((bK_polyTime k).comp f1_polyTime).prod ((biK_polyTime k).comp f1_polyTime))))
  have h := (childInst_polyTime k).comp hpar
  exact h.prod (ComputableInPolyTime.snd _ _)

theorem g1A_ite (f : CallSt) : g1A f =
    if splitB f.1 0 then some (oneLoc f (qCall f 0)) else
      if splitB f.1 1 then some (oneLoc f (qCall f 1)) else
        if splitB f.1 2 then some (oneLoc f (qCall f 2)) else none := by
  unfold g1A findK
  split_ifs <;> rfl

theorem g1A_polyTime : ComputableInPolyTime g1A encCallSt (encOption encTLoc) := by
  have hs0 := (splitB_polyTime 0).comp f1_polyTime
  have hs1 := (splitB_polyTime 1).comp f1_polyTime
  have hs2 := (splitB_polyTime 2).comp f1_polyTime
  have hq : ∀ k, ComputableInPolyTime (fun f : CallSt => oneLoc f (qCall f k)) encCallSt encTLoc :=
    fun k => oneLoc_polyTime.comp (g := fun f : CallSt => (f, qCall f k))
      (ComputableInPolyTime.id'.prod (qCall_polyTime k))
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have : ComputableInPolyTime (fun f : CallSt =>
      if splitB f.1 0 then some (oneLoc f (qCall f 0)) else
        if splitB f.1 1 then some (oneLoc f (qCall f 1)) else
          if splitB f.1 2 then some (oneLoc f (qCall f 2)) else none) encCallSt
      (encOption encTLoc) := by polytime
  rw [show g1A = _ from funext g1A_ite]
  exact this

/-! ### The fibre call -/

/-- The parameters of the top layer comparison of the argument `k`. -/
def topPar (J : QTMTInst) (k : ℕ) : CPar :=
  (J, (subK J k).length, J.d k - (subK J k).length, bK J k, biK J k)

/-- The dimension of the top layer. -/
def fibDt (J : QTMTInst) (k : ℕ) : ℕ :=
  cdim J k (J.d k - (subK J k).length) 0 * cdim J k (J.d k - (subK J k).length) 1 *
    cdim J k (J.d k - (subK J k).length) 2

/-- The top layers of the listed vectors of `N`. -/
def fibImgs (J : QTMTInst) (k : ℕ) : List FVec :=
  J.N.map (cvec J k (subK J k).length (J.d k - (subK J k).length) (biK J k))

/-- The kernel of the top selection on the listed vectors of `N`. -/
def fibKer (J : QTMTInst) (k : ℕ) : List FVec :=
  FpLA.kernel J.field.p (fibDt J k) J.N.length (colsMatR (fibDt J k) (fibImgs J k))

theorem fibF_eq (J : QTMTInst) (k : ℕ) : fibF J k (biK J k) =
    (fibKer J k).map fun c => combo J.field.p (J.d 0 * J.d 1 * J.d 2) c J.N := rfl

theorem topPar_polyTime (k : ℕ) : ComputableInPolyTime (fun J : QTMTInst => topPar J k)
    QTMTInst.enc encCPar :=
  ComputableInPolyTime.id'.prod ((lsub_polyTime k).prod
    ((ComputableInPolyTime.unary_sub' (qd_polyTime k) (lsub_polyTime k)).prod
      ((bK_polyTime k).prod (biK_polyTime k))))

theorem qN_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.N) QTMTInst.enc
    (encList QTMTInst.encFVec) := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.1)
    _ _ by polytime)

theorem fibDt_polyTime (k : ℕ) : ComputableInPolyTime (fun J : QTMTInst => fibDt J k)
    QTMTInst.enc encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul'
    ((cdim_polyTime k 0).comp (topPar_polyTime k)) ((cdim_polyTime k 1).comp (topPar_polyTime k)))
    ((cdim_polyTime k 2).comp (topPar_polyTime k))

theorem fibImgs_eq (J : QTMTInst) (k : ℕ) : fibImgs J k =
    J.N.map fun a => cvec (topPar J k).1 k (topPar J k).2.1 (topPar J k).2.2.1
      (topPar J k).2.2.2.2 a := rfl

theorem fibImgs_polyTime (k : ℕ) : ComputableInPolyTime (fun J : QTMTInst => fibImgs J k)
    QTMTInst.enc (encList encFVec) := by
  have h := ComputableInPolyTime.mapWith (f := fun x : CPar × FVec =>
    cvec x.1.1 k x.1.2.1 x.1.2.2.1 x.1.2.2.2.2 x.2) (cvec_polyTime k) (topPar_polyTime k)
    qN_polyTime
  simp only [fibImgs_eq]
  exact h

theorem fibKer_polyTime (k : ℕ) : ComputableInPolyTime (fun J : QTMTInst => fibKer J k)
    QTMTInst.enc (encList encFVec) := by
  have hlenN : ComputableInPolyTime (fun J : QTMTInst => J.N.length) QTMTInst.enc encUnary :=
    (show ComputableInPolyTime (fun l : List FVec => l.length) (encList QTMTInst.encFVec) encUnary
      by polytime).comp qN_polyTime
  have hA := colsMatR_polyTime' (fibDt_polyTime k) (fibImgs_polyTime k)
  exact FpLA.kernel_polyTime.comp (g := fun J : QTMTInst => (J.field.p, fibDt J k, J.N.length,
    colsMatR (fibDt J k) (fibImgs J k))) (qP_polyTime.prod ((fibDt_polyTime k).prod (hlenN.prod hA)))

theorem fibF_polyTime (k : ℕ) : ComputableInPolyTime (fun J : QTMTInst => fibF J k (biK J k))
    QTMTInst.enc (encList encFVec) := by
  have hD : ComputableInPolyTime (fun J : QTMTInst => J.d 0 * J.d 1 * J.d 2) QTMTInst.enc
      encUnary := ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (qd_polyTime 0) (qd_polyTime 1)) (qd_polyTime 2)
  have hcombo : ComputableInPolyTime (fun x : QTMTInst × FVec =>
      combo x.1.field.p (x.1.d 0 * x.1.d 1 * x.1.d 2) x.2 x.1.N) (encPair QTMTInst.enc encFVec)
      encFVec :=
    combo_polyTime' (qP_polyTime.comp (ComputableInPolyTime.fst _ _))
      (hD.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
      (qN_polyTime.comp (ComputableInPolyTime.fst _ _))
  simp only [fibF_eq]
  exact ComputableInPolyTime.mapWith (f := fun x : QTMTInst × FVec =>
    combo x.1.field.p (x.1.d 0 * x.1.d 1 * x.1.d 2) x.2 x.1.N) hcombo ComputableInPolyTime.id'
    (fibKer_polyTime k)

theorem membA_polyTime : ComputableInPolyTime membA (encPair PermGrp.enc encPermL)
    (encOption SLP.enc) := (Classical.choose_spec GroupIso.Cited.sims71_membership).1

/-- The inputs of the fibre instance of Step G1 on the argument `k`. -/
def fibZ (x : FibIn) (k : ℕ) : QTMTInst × List FVec × List ℕ × List (List ℕ) :=
  (x.1.1, fibF x.1.1 k (biK x.1.1 k), x.2.2.1, x.2.2.2)

/-- The fibre instance of Step G1 on the argument `k`. -/
noncomputable def fibJ (x : FibIn) (k : ℕ) : QTMTInst :=
  fibInst membA (fibZ x k).1 (fibZ x k).2.1 (fibZ x k).2.2.1 (fibZ x k).2.2.2

/-- The parameters of the bottom layer comparison. -/
noncomputable def botPar (x : FibIn) (k : ℕ) : CPar :=
  (fibJ x k, 0, (subK x.1.1 k).length, bK x.1.1 k, biK x.1.1 k)

theorem fCall_eq (x : FibIn) (k : ℕ) : fCall membA x k =
    ((fun c : CPar => childInst c.1 k c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) (botPar x k), x.1.2) :=
  rfl

theorem fibZ_polyTime (k : ℕ) : ComputableInPolyTime (fun x : FibIn => fibZ x k) encFibIn
    encFibI := by
  have hf : ComputableInPolyTime (fun x : FibIn => x.1.1) encFibIn QTMTInst.enc :=
    f1_polyTime.comp (ComputableInPolyTime.fst _ _)
  exact hf.prod (((fibF_polyTime k).comp hf).prod
    ((show ComputableInPolyTime (fun x : FibIn => x.2.2.1) encFibIn encPermL by polytime).prod
      (show ComputableInPolyTime (fun x : FibIn => x.2.2.2) encFibIn encPermLs by polytime)))

theorem fibJ_polyTime (k : ℕ) : ComputableInPolyTime (fun x : FibIn => fibJ x k) encFibIn
    QTMTInst.enc :=
  (fibInst_polyTime membA_polyTime).comp (fibZ_polyTime k)

theorem botPar_polyTime (k : ℕ) : ComputableInPolyTime (fun x : FibIn => botPar x k) encFibIn
    encCPar := by
  have hf : ComputableInPolyTime (fun x : FibIn => x.1.1) encFibIn QTMTInst.enc :=
    f1_polyTime.comp (ComputableInPolyTime.fst _ _)
  exact (fibJ_polyTime k).prod ((ComputableInPolyTime.const _).prod (((lsub_polyTime k).comp hf).prod
    (((bK_polyTime k).comp hf).prod ((biK_polyTime k).comp hf))))

theorem fCall_polyTime (k : ℕ) : ComputableInPolyTime (fun x : FibIn => fCall membA x k)
    encFibIn encCallSt := by
  have h := ((childInst_polyTime k).comp (botPar_polyTime k)).prod
    (show ComputableInPolyTime (fun x : FibIn => x.1.2) encFibIn GroupIso.Deg2.Alg.encBook by
      polytime)
  rw [show (fun x : FibIn => fCall membA x k) = _ from funext fun x => fCall_eq x k]
  exact h

theorem fib1A_ite (x : FibIn) : fib1A membA x =
    if splitB x.1.1 0 then fCall membA x 0 else
      if splitB x.1.1 1 then fCall membA x 1 else
        if splitB x.1.1 2 then fCall membA x 2 else trivFib x := by
  unfold fib1A findK
  split_ifs <;> rfl

theorem fib1A_polyTime : ComputableInPolyTime (fib1A membA) encFibIn encCallSt := by
  have hf : ComputableInPolyTime (fun x : FibIn => x.1.1) encFibIn QTMTInst.enc :=
    f1_polyTime.comp (ComputableInPolyTime.fst _ _)
  have hs0 := (splitB_polyTime 0).comp hf
  have hs1 := (splitB_polyTime 1).comp hf
  have hs2 := (splitB_polyTime 2).comp hf
  have h0 := fCall_polyTime 0
  have h1 := fCall_polyTime 1
  have h2 := fCall_polyTime 2
  have ht := trivFib_polyTime
  have : ComputableInPolyTime (fun x : FibIn =>
      if splitB x.1.1 0 then fCall membA x 0 else
        if splitB x.1.1 1 then fCall membA x 1 else
          if splitB x.1.1 2 then fCall membA x 2 else trivFib x) encFibIn encCallSt := by
    polytime
  rw [show fib1A membA = _ from funext fib1A_ite]
  exact this

end GroupIso.W4Deep
