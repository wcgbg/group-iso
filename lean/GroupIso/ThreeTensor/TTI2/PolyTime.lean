import GroupIso.ThreeTensor.TTI2.Basic
import GroupIso.Deg2.Alg.PolyTime

/-!
# Polynomial time of the dispatcher

Not a section of the paper: the tests and local constructions of `TTI2/Defs.lean` are
polynomial-time, hence so are the local step `Algs.loc` and the fibre builder `Algs.fib` when the
step algorithms are (`AlgsPT`).
-/

namespace GroupIso.ThreeTensor.TTI2

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt encBook Book origDim cpOf cmOf cgensOf cNOf idL encQT
  tupleC_polyTime cpOf_polyTime cmOf_polyTime cgensOf_polyTime cNOf_polyTime idL_polyTime)
open GroupIso.ThreeTensor.TTI (TLoc TPlan FibIn encTLoc encTPlan encFibIn rootShape)

/-! ### Field accesses -/

/-- The dimensions of the argument spaces of a call. -/
def cdimsOf (f : CallSt) : List ℕ := f.1.dims

theorem cdimsOf_polyTime : ComputableInPolyTime cdimsOf encCallSt (encList encUnary) := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.1) encCallSt
    _ by polytime)

/-- The field presentation of a call, as a pair. -/
def cfieldOf (f : CallSt) : ℕ × List ℕ := (f.1.field.p, f.1.field.poly)

theorem cfieldOf_polyTime :
    ComputableInPolyTime cfieldOf encCallSt (encPair encUnary (encList encUnary)) := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).1) encCallSt
    _ by polytime)

theorem symm_polyTime : ComputableInPolyTime QTMTInst.equivTuple.symm encQT QTMTInst.enc :=
  ComputableInPolyTime.of_eq fun t => by
    simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

/-- The tuple form of `rootShape`. -/
def rootShapeT : List (List (ℕ × Bool × ℕ)) := [[(0, false, 0), (1, false, 0), (2, false, 0)]]

/-! ### Tests -/

theorem initB_polyTime : ComputableInPolyTime initB encCallSt encBool := by
  unfold initB; polytime

theorem zeroB_polyTime : ComputableInPolyTime zeroB encCallSt encBool := by
  have h1 := cNOf_polyTime
  have h2 := cpOf_polyTime
  exact (show ComputableInPolyTime
    (fun f : CallSt => (cNOf f).all fun v => v.all fun e => e.headD 0 % cpOf f == 0) encCallSt
    encBool by polytime)

/-- An entry of a list of numbers. -/
def natAt (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

theorem natAt_polyTime : ComputableInPolyTime (fun p : List ℕ × ℕ => natAt p.1 p.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold natAt; polytime

/-- The dimension `dim A_i` of a call. -/
def dimAt (f : CallSt) (i : ℕ) : ℕ := natAt (cdimsOf f) i

/-- The reference dimension `a_i` of a call. -/
def refAt (f : CallSt) (i : ℕ) : ℕ := natAt f.2.1 i

theorem dimAt_polyTime (i : ℕ) : ComputableInPolyTime (fun f => dimAt f i) encCallSt encUnary := by
  have h := cdimsOf_polyTime
  exact natAt_polyTime.comp (g := fun f : CallSt => (cdimsOf f, i)) (by polytime)

theorem refAt_polyTime (i : ℕ) : ComputableInPolyTime (fun f => refAt f i) encCallSt encUnary :=
  natAt_polyTime.comp (g := fun f : CallSt => (f.2.1, i)) (by polytime)

theorem smallerB_polyTime : ComputableInPolyTime smallerB encCallSt encBool := by
  have d0 := dimAt_polyTime 0
  have d1 := dimAt_polyTime 1
  have d2 := dimAt_polyTime 2
  have r0 := refAt_polyTime 0
  have r1 := refAt_polyTime 1
  have r2 := refAt_polyTime 2
  have : ComputableInPolyTime (fun f : CallSt =>
      (decide (dimAt f 0 ≤ refAt f 0) && decide (dimAt f 1 ≤ refAt f 1) &&
          decide (dimAt f 2 ≤ refAt f 2)) &&
        ((decide (0 < refAt f 0) && decide (128 * dimAt f 0 ≤ 127 * refAt f 0)) ||
          (decide (0 < refAt f 1) && decide (128 * dimAt f 1 ≤ 127 * refAt f 1)) ||
          (decide (0 < refAt f 2) && decide (128 * dimAt f 2 ≤ 127 * refAt f 2))))
      encCallSt encBool := by polytime
  exact this

/-! ### Local constructions -/

theorem bookWith_polyTime : ComputableInPolyTime
    (fun p : CallSt × ℕ => bookWith p.1.1 p.2) (encPair encCallSt encUnary) encBook := by
  have d0 := (dimAt_polyTime 0).comp (g := fun p : CallSt × ℕ => p.1) (ComputableInPolyTime.fst encCallSt encUnary)
  have d1 := (dimAt_polyTime 1).comp (g := fun p : CallSt × ℕ => p.1) (ComputableInPolyTime.fst encCallSt encUnary)
  have d2 := (dimAt_polyTime 2).comp (g := fun p : CallSt × ℕ => p.1) (ComputableInPolyTime.fst encCallSt encUnary)
  have : ComputableInPolyTime (fun p : CallSt × ℕ =>
      (([dimAt p.1 0, dimAt p.1 1, dimAt p.1 2], [], [], [], 0, p.2) : Book))
      (encPair encCallSt encUnary) encBook := by polytime
  exact this

theorem oneLoc_polyTime : ComputableInPolyTime (fun p : CallSt × CallSt => oneLoc p.1 p.2)
    (encPair encCallSt encCallSt) encTLoc := by
  have h1 := cmOf_polyTime.comp (g := fun p : CallSt × CallSt => p.1)
    (ComputableInPolyTime.fst encCallSt encCallSt)
  have : ComputableInPolyTime (fun p : CallSt × CallSt =>
      ((some ([idL (cmOf p.1)], [p.2]), none) : TLoc)) (encPair encCallSt encCallSt) encTLoc := by
    polytime
  exact this

theorem oneLoc_book_polyTime {d : CallSt → ℕ} (hd : ComputableInPolyTime d encCallSt encUnary) :
    ComputableInPolyTime (fun f : CallSt => oneLoc f (f.1, bookWith f.1 (d f))) encCallSt
      encTLoc := by
  have hb : ComputableInPolyTime (fun f : CallSt => bookWith f.1 (d f)) encCallSt encBook :=
    bookWith_polyTime.comp (g := fun f : CallSt => (f, d f))
      ((ComputableInPolyTime.id' (encIn := encCallSt)).prod hd)
  have hc : ComputableInPolyTime (fun f : CallSt => ((f, (f.1, bookWith f.1 (d f))) : CallSt × CallSt))
      encCallSt (encPair encCallSt encCallSt) :=
    (ComputableInPolyTime.id' (encIn := encCallSt)).prod
      ((ComputableInPolyTime.fst QTMTInst.enc encBook).prod hb)
  exact oneLoc_polyTime.comp (g := fun f : CallSt => ((f, (f.1, bookWith f.1 (d f))) : CallSt × CallSt)) hc

theorem initLoc_polyTime : ComputableInPolyTime initLoc encCallSt encTLoc := by
  have d0 := dimAt_polyTime 0
  have d1 := dimAt_polyTime 1
  have d2 := dimAt_polyTime 2
  have hd : ComputableInPolyTime (fun f : CallSt => 2 * (dimAt f 0 + dimAt f 1 + dimAt f 2))
      encCallSt encUnary := by polytime
  exact oneLoc_book_polyTime hd

theorem resetLoc_polyTime : ComputableInPolyTime resetLoc encCallSt encTLoc :=
  oneLoc_book_polyTime (d := origDim) (by unfold origDim; polytime)

theorem zeroLoc_polyTime : ComputableInPolyTime zeroLoc encCallSt encTLoc := by
  have h1 := cmOf_polyTime
  have h2 := cgensOf_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt =>
    ((none, some (idL (cmOf f), cgensOf f)) : TLoc)) encCallSt encTLoc by polytime)

theorem trivFib_polyTime : ComputableInPolyTime trivFib encFibIn encCallSt := by
  have h1 := cfieldOf_polyTime
  have h2 := cmOf_polyTime
  have ht : ComputableInPolyTime (fun x : FibIn =>
      ((cfieldOf x.1, cmOf x.1, x.2.2.2, [0, 0, 0], x.2.2.2.map fun _ => [[], [], []],
        rootShapeT, [], [],
        x.2.2.2.map fun _ => [], [], [], 1) : QTMTInst.Tuple)) encFibIn encQT := by
    polytime
  clear h1 h2
  have hi := symm_polyTime.comp ht
  exact (show ComputableInPolyTime (fun x : FibIn =>
    ((QTMTInst.equivTuple.symm ((cfieldOf x.1, cmOf x.1, x.2.2.2, [0, 0, 0],
        x.2.2.2.map fun _ => [[], [], []],
        rootShapeT, [], [],
        x.2.2.2.map fun _ => [], [], [], 1) : QTMTInst.Tuple), trivBook) : CallSt))
    encFibIn encCallSt by polytime)

/-! ### The dispatcher -/

/-- Polynomial-time certificates of the step algorithms. -/
structure AlgsPT (A : Algs) : Prop where
  g1 : ComputableInPolyTime A.g1 encCallSt (encOption encTLoc)
  fib1 : ComputableInPolyTime A.fib1 encFibIn encCallSt
  g2p : ComputableInPolyTime A.g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc)
  g2s : ComputableInPolyTime A.g2s (encPair encCallSt GroupIso.Deg2.EvalQTMTInst.enc)
    QTMTInst.encOut
  g4 : ComputableInPolyTime A.g4 encCallSt (encOption encTLoc)
  fib4 : ComputableInPolyTime A.fib4 encFibIn encCallSt
  g5 : ComputableInPolyTime A.g5 encCallSt encTLoc
  fib5 : ComputableInPolyTime A.fib5 encFibIn encCallSt

variable {A : Algs}

theorem afterG2_polyTime (h : AlgsPT A) : ComputableInPolyTime A.afterG2 encCallSt encTLoc := by
  have h4 : ComputableInPolyTime (fun f => (A.g4 f).elim (A.g5 f) id) encCallSt encTLoc :=
    ComputableInPolyTime.optionElimWithInput (encB := encTLoc) (body := fun _ o => o) h.g4 h.g5
      (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.ite smallerB_polyTime resetLoc_polyTime h4

theorem afterG1_polyTime (h : AlgsPT A) : ComputableInPolyTime A.afterG1 encCallSt encTLoc := by
  have hb : ComputableInPolyTime
      (fun p : CallSt × GroupIso.Deg2.EvalQTMTInst => ((none, A.g2s (p.1, p.2)) : TLoc))
      (encPair encCallSt GroupIso.Deg2.EvalQTMTInst.enc) encTLoc := by
    have := h.g2s
    clear h
    polytime
  exact ComputableInPolyTime.optionElimWithInput (encB := GroupIso.Deg2.EvalQTMTInst.enc) h.g2p
    (afterG2_polyTime h) hb

theorem afterZero_polyTime (h : AlgsPT A) : ComputableInPolyTime A.afterZero encCallSt encTLoc :=
  ComputableInPolyTime.optionElimWithInput (encB := encTLoc) (body := fun _ o => o) h.g1
    (afterG1_polyTime h) (ComputableInPolyTime.snd _ _)

/-- **The local step is polynomial-time.** -/
theorem loc_polyTime (h : AlgsPT A) : ComputableInPolyTime A.loc encCallSt encTLoc :=
  ComputableInPolyTime.ite initB_polyTime
    (ComputableInPolyTime.ite zeroB_polyTime zeroLoc_polyTime (afterZero_polyTime h))
    initLoc_polyTime

theorem fst_fib_polyTime {β : Type} {encB : β ↪ List Bool} {g : CallSt → β}
    (hg : ComputableInPolyTime g encCallSt encB) :
    ComputableInPolyTime (fun x : FibIn => g x.1) encFibIn encB :=
  hg.comp (g := fun x : FibIn => x.1) (ComputableInPolyTime.fst _ _)

theorem fibG2_polyTime (h : AlgsPT A) : ComputableInPolyTime A.fibG2 encFibIn encCallSt := by
  have h4 : ComputableInPolyTime (fun x : FibIn => (A.g4 x.1).elim (A.fib5 x) fun _ => A.fib4 x)
      encFibIn encCallSt :=
    ComputableInPolyTime.optionElimWithInput (encB := encTLoc) (value := fun x : FibIn => A.g4 x.1)
      (body := fun x _ => A.fib4 x) (fst_fib_polyTime h.g4) h.fib5
      (h.fib4.comp (g := fun p : FibIn × TLoc => p.1) (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.ite (fst_fib_polyTime smallerB_polyTime) trivFib_polyTime h4

theorem fibG1_polyTime (h : AlgsPT A) : ComputableInPolyTime A.fibG1 encFibIn encCallSt :=
  ComputableInPolyTime.optionElimWithInput (encB := GroupIso.Deg2.EvalQTMTInst.enc)
    (value := fun x : FibIn => A.g2p x.1) (body := fun x _ => trivFib x) (fst_fib_polyTime h.g2p)
    (fibG2_polyTime h)
    (trivFib_polyTime.comp (g := fun p : FibIn × GroupIso.Deg2.EvalQTMTInst => p.1)
      (ComputableInPolyTime.fst _ _))

theorem fibZero_polyTime (h : AlgsPT A) : ComputableInPolyTime A.fibZero encFibIn encCallSt :=
  ComputableInPolyTime.optionElimWithInput (encB := encTLoc)
    (value := fun x : FibIn => A.g1 x.1) (body := fun x _ => A.fib1 x) (fst_fib_polyTime h.g1)
    (fibG1_polyTime h)
    (h.fib1.comp (g := fun p : FibIn × TLoc => p.1) (ComputableInPolyTime.fst _ _))

/-- **The fibre builder is polynomial-time.** -/
theorem fib_polyTime (h : AlgsPT A) : ComputableInPolyTime A.fib encFibIn encCallSt :=
  ComputableInPolyTime.ite (fst_fib_polyTime initB_polyTime)
    (ComputableInPolyTime.ite (fst_fib_polyTime zeroB_polyTime) trivFib_polyTime
      (fibZero_polyTime h))
    trivFib_polyTime

end GroupIso.ThreeTensor.TTI2
