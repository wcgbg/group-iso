import GroupIso.ThreeTensor.TTI2.Deep.G5.PolyOrbit

/-!
# Step G5: polynomial time

Not a section of the paper: Step G5 (`g5A C`) and its fibre builder (`fib5A C`) are
polynomial-time (`g5A_polyTime`, `fib5A_polyTime`), from the local data and the orbit
(`TTI2/Deep/G5/PolyFind.lean`, `TTI2/Deep/G5/PolyOrbit.lean`), the fibre instance
(`Deg2.Alg2.fibInst_polyTime`) and the layer comparisons of Step G4 (`W4Deep.childInst_polyTime`,
`W5Deep.fibFG_polyTime`).
-/

namespace GroupIso.W6Deep

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt permInvL permInvL_polyTime' pOf origDim)
open GroupIso.Deg2.Alg2 (fibInst encFibI fibInst_polyTime)
open GroupIso.ThreeTensor.TTI (TLoc encTLoc encFibIn)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (qP_polyTime qd_polyTime qbud_polyTime membA membA_polyTime CPar encCPar
  childInst childInst_polyTime f1_polyTime qN_polyTime)
open GroupIso.W5Deep (rCall qCallG fCallG fibFG bG biG bG_polyTime' biG_polyTime' fibFG_polyTime
  qm_polyTime)

/-! ### The test -/

theorem origDim_polyTime : ComputableInPolyTime origDim encCallSt encUnary := by
  unfold origDim; polytime

theorem test5_eq (C : ℕ) (f : CallSt) (k : ℕ) : test5 C f k =
    (clsK f.1 k && decide (f.1.field.p ^ (C * origDim f) < ordK f.1 k) &&
      decide (2 ≤ (wK f.1 k).length) &&
      (decide (0 < (subL5 f.1 k).length) && decide (3 * (subL5 f.1 k).length ≤ 2 * f.1.d k) &&
        decide (3 * (f.1.d k - (subL5 f.1 k).length) ≤ 2 * f.1.d k)) &&
      decide ((orbL5 f.1 k (subL5 f.1 k)).length ≤ f.1.budget)) := rfl

theorem test5_polyTime (C k : ℕ) : ComputableInPolyTime (fun f : CallSt => test5 C f k) encCallSt
    encBool := by
  have hI := f1_polyTime
  have hcls := (clsK_polyTime k).comp hI
  have hbig : ComputableInPolyTime (fun f : CallSt =>
      decide (f.1.field.p ^ (C * origDim f) < ordK f.1 k)) encCallSt encBool :=
    binary_lt' (binary_pow' (unary_to_binary.comp (qP_polyTime.comp hI))
      (unary_mul' (const C) origDim_polyTime)) ((ordK_polyTime k).comp hI)
  have hw : ComputableInPolyTime (fun f : CallSt => (wK f.1 k).length) encCallSt encUnary :=
    (by polytime : ComputableInPolyTime (fun l : List (List FVec) => l.length)
      (encList (encList QTMTInst.encFVec)) encUnary).comp ((wK_polyTime k).comp hI)
  have hL := (subL5_polyTime k).comp hI
  have hl : ComputableInPolyTime (fun f : CallSt => (subL5 f.1 k).length) encCallSt encUnary :=
    (by polytime : ComputableInPolyTime (fun l : List FVec => l.length)
      (encList QTMTInst.encFVec) encUnary).comp hL
  have hd := (qd_polyTime k).comp hI
  have ho : ComputableInPolyTime (fun f : CallSt => (orbL5 f.1 k (subL5 f.1 k)).length)
      encCallSt encUnary :=
    (by polytime : ComputableInPolyTime (fun l : List (List ℕ) => l.length) encPermLs
      encUnary).comp ((orbL5_polyTime k).comp (g := fun f : CallSt => (f.1, subL5 f.1 k))
        (hI.prod hL))
  have hb := qbud_polyTime.comp hI
  have h : ComputableInPolyTime (fun f : CallSt =>
      (clsK f.1 k && decide (f.1.field.p ^ (C * origDim f) < ordK f.1 k) &&
        decide (2 ≤ (wK f.1 k).length) &&
        (decide (0 < (subL5 f.1 k).length) && decide (3 * (subL5 f.1 k).length ≤ 2 * f.1.d k) &&
          decide (3 * (f.1.d k - (subL5 f.1 k).length) ≤ 2 * f.1.d k)) &&
        decide ((orbL5 f.1 k (subL5 f.1 k)).length ≤ f.1.budget))) encCallSt encBool := by
    clear hI hL
    polytime
  rw [show (fun f : CallSt => test5 C f k) = _ from funext fun f => test5_eq C f k]
  exact h

/-! ### The quotient calls -/

/-- The layer parameters of the quotient call of the coset `u`. -/
noncomputable def qPar5 (k : ℕ) (z : CallSt × List ℕ) : CPar :=
  (fibInst membA z.1.1 z.1.1.N z.2 (gK5 z.1.1 k), (subL5 z.1.1 k).length,
    z.1.1.d k - (subL5 z.1.1 k).length, bG z.1.1.field.p (z.1.1.d k) (subL5 z.1.1 k),
    biG z.1.1.field.p (z.1.1.d k) (subL5 z.1.1 k))

theorem gK5_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => gK5 I k) QTMTInst.enc
    encPermLs :=
  (gensKL5_polyTime k).comp (g := fun I : QTMTInst => (I, subL5 I k))
    (id'.prod (subL5_polyTime k))

theorem qPar5_polyTime (k : ℕ) : ComputableInPolyTime (qPar5 k) (encPair encCallSt encPermL)
    encCPar := by
  have hf : ComputableInPolyTime (fun z : CallSt × List ℕ => z.1.1) (encPair encCallSt encPermL)
      QTMTInst.enc := f1_polyTime.comp (fst _ _)
  have hL := (subL5_polyTime k).comp hf
  have hl : ComputableInPolyTime (fun z : CallSt × List ℕ => (subL5 z.1.1 k).length)
      (encPair encCallSt encPermL) encUnary :=
    (by polytime : ComputableInPolyTime (fun l : List FVec => l.length) (encList encFVec)
      encUnary).comp hL
  have hp := qP_polyTime.comp hf
  have hd := (qd_polyTime k).comp hf
  have hJ : ComputableInPolyTime (fun z : CallSt × List ℕ =>
      fibInst membA z.1.1 z.1.1.N z.2 (gK5 z.1.1 k)) (encPair encCallSt encPermL)
      QTMTInst.enc :=
    (fibInst_polyTime membA_polyTime).comp (g := fun z : CallSt × List ℕ =>
      (z.1.1, z.1.1.N, z.2, gK5 z.1.1 k))
      (hf.prod ((qN_polyTime.comp hf).prod ((snd _ _).prod ((gK5_polyTime k).comp hf))))
  exact hJ.prod (hl.prod ((unary_sub' hd hl).prod ((bG_polyTime' hp hd hL).prod
    (biG_polyTime' hp hd hL))))

theorem qCallG5_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : CallSt × List ℕ => qCallG (rCall z.1 z.2 (gK5 z.1.1 k)) k (subL5 z.1.1 k))
    (encPair encCallSt encPermL) encCallSt :=
  ((childInst_polyTime k).comp (qPar5_polyTime k)).prod
    (show ComputableInPolyTime (fun z : CallSt × List ℕ => z.1.2) (encPair encCallSt encPermL)
      GroupIso.Deg2.Alg.encBook by polytime)

theorem repsL5_polyTime (k : ℕ) : ComputableInPolyTime (fun f : CallSt => repsL5 f k) encCallSt
    encPermLs := by
  have hm := qm_polyTime.comp f1_polyTime
  have ho : ComputableInPolyTime (fun f : CallSt => orbL5 f.1 k (subL5 f.1 k)) encCallSt
      encPermLs :=
    (orbL5_polyTime k).comp (g := fun f : CallSt => (f.1, subL5 f.1 k))
      (f1_polyTime.prod ((subL5_polyTime k).comp f1_polyTime))
  exact mapWithInput (f := fun (f : CallSt) (t : List ℕ) => permInvL f.1.m t) ho
    (permInvL_polyTime' (hm.comp (fst _ _)) (snd _ _))

theorem plan5_polyTime (k : ℕ) : ComputableInPolyTime (fun f : CallSt => plan5 f k) encCallSt
    GroupIso.ThreeTensor.TTI.encTPlan := by
  have hr := repsL5_polyTime k
  have hq := mapWithInput (f := fun (f : CallSt) (u : List ℕ) =>
    qCallG (rCall f u (gK5 f.1 k)) k (subL5 f.1 k)) hr (qCallG5_polyTime k)
  exact hr.prod hq

theorem g5A_ite (C : ℕ) (f : CallSt) : g5A C f =
    if test5 C f 0 then some (some (plan5 f 0), none) else
      if test5 C f 1 then some (some (plan5 f 1), none) else
        if test5 C f 2 then some (some (plan5 f 2), none) else none := by
  unfold g5A findK5
  split_ifs <;> rfl

/-- **Step G5 is polynomial-time.** -/
theorem g5A_polyTime (C : ℕ) : ComputableInPolyTime (g5A C) encCallSt (encOption encTLoc) := by
  have hs0 := test5_polyTime C 0
  have hs1 := test5_polyTime C 1
  have hs2 := test5_polyTime C 2
  have hq : ∀ k, ComputableInPolyTime (fun f : CallSt => (some (plan5 f k), (none : TransOut)))
      encCallSt encTLoc := fun k =>
    ((optionSome _).comp (plan5_polyTime k)).prod (const _)
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have : ComputableInPolyTime (fun f : CallSt =>
      if test5 C f 0 then some (some (plan5 f 0), none) else
        if test5 C f 1 then some (some (plan5 f 1), none) else
          if test5 C f 2 then some (some (plan5 f 2), (none : TransOut)) else none) encCallSt
      (encOption encTLoc) := by
    clear hq
    polytime
  rw [show g5A C = _ from funext (g5A_ite C)]
  exact this

/-! ### The fibre calls -/

/-- The inner instance of the fibre call of the coset `j`: the restricted comparison. -/
noncomputable def fJ1_5 (k : ℕ) (x : GroupIso.ThreeTensor.TTI.FibIn) : QTMTInst :=
  fibInst membA x.1.1 x.1.1.N ((repsL5 x.1 k).getD x.2.1 []) (gK5 x.1.1 k)

/-- The fibre instance of the coset `j`. -/
noncomputable def fJ2_5 (k : ℕ) (x : GroupIso.ThreeTensor.TTI.FibIn) : QTMTInst :=
  fibInst membA (fJ1_5 k x)
    (fibFG (fJ1_5 k x) k (subL5 x.1.1 k).length (biG x.1.1.field.p (x.1.1.d k) (subL5 x.1.1 k)))
    x.2.2.1 x.2.2.2

/-- The layer parameters of the fibre call of the coset `j`. -/
noncomputable def fPar5 (k : ℕ) (x : GroupIso.ThreeTensor.TTI.FibIn) : CPar :=
  (fJ2_5 k x, 0, (subL5 x.1.1 k).length, bG x.1.1.field.p (x.1.1.d k) (subL5 x.1.1 k),
    biG x.1.1.field.p (x.1.1.d k) (subL5 x.1.1 k))

theorem fCallG5_eq (k : ℕ) (x : GroupIso.ThreeTensor.TTI.FibIn) :
    fCallG membA (rCall x.1 ((repsL5 x.1 k).getD x.2.1 []) (gK5 x.1.1 k), 0, x.2.2) k
      (subL5 x.1.1 k) =
      ((fun c : CPar => childInst c.1 k c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) (fPar5 k x), x.1.2) :=
  rfl

theorem fPar5_polyTime (k : ℕ) : ComputableInPolyTime (fPar5 k) encFibIn encCPar := by
  have hx : ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn => x.1) encFibIn
      encCallSt := fst _ _
  have hf := f1_polyTime.comp hx
  have hL := (subL5_polyTime k).comp hf
  have hl : ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      (subL5 x.1.1 k).length) encFibIn encUnary :=
    (by polytime : ComputableInPolyTime (fun l : List FVec => l.length) (encList encFVec)
      encUnary).comp hL
  have hp := qP_polyTime.comp hf
  have hd := (qd_polyTime k).comp hf
  have hu : ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      (repsL5 x.1 k).getD x.2.1 []) encFibIn encPermL :=
    listGetDWithInput ((repsL5_polyTime k).comp hx)
      (show ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn => x.2.1) encFibIn
        encUnary by polytime) []
  have hJ1 : ComputableInPolyTime (fJ1_5 k) encFibIn QTMTInst.enc :=
    (fibInst_polyTime membA_polyTime).comp (g := fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      (x.1.1, x.1.1.N, (repsL5 x.1 k).getD x.2.1 [], gK5 x.1.1 k))
      (hf.prod ((qN_polyTime.comp hf).prod (hu.prod ((gK5_polyTime k).comp hf))))
  have hBi := biG_polyTime' hp hd hL
  have hF : ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      fibFG (fJ1_5 k x) k (subL5 x.1.1 k).length
        (biG x.1.1.field.p (x.1.1.d k) (subL5 x.1.1 k))) encFibIn (encList encFVec) :=
    (fibFG_polyTime k).comp (g := fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      (fJ1_5 k x, (subL5 x.1.1 k).length, biG x.1.1.field.p (x.1.1.d k) (subL5 x.1.1 k)))
      (hJ1.prod (hl.prod hBi))
  have hJ2 : ComputableInPolyTime (fJ2_5 k) encFibIn QTMTInst.enc :=
    (fibInst_polyTime membA_polyTime).comp (g := fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      (fJ1_5 k x, fibFG (fJ1_5 k x) k (subL5 x.1.1 k).length
        (biG x.1.1.field.p (x.1.1.d k) (subL5 x.1.1 k)), x.2.2.1, x.2.2.2))
      (hJ1.prod (hF.prod
        ((show ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn => x.2.2.1) encFibIn
          encPermL by polytime).prod
        (show ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn => x.2.2.2) encFibIn
          encPermLs by polytime))))
  exact hJ2.prod ((const _).prod (hl.prod ((bG_polyTime' hp hd hL).prod hBi)))

theorem fCallG5_polyTime (k : ℕ) : ComputableInPolyTime
    (fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      fCallG membA (rCall x.1 ((repsL5 x.1 k).getD x.2.1 []) (gK5 x.1.1 k), 0, x.2.2) k
        (subL5 x.1.1 k)) encFibIn encCallSt := by
  have h := ((childInst_polyTime k).comp (fPar5_polyTime k)).prod
    (show ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn => x.1.2) encFibIn
      GroupIso.Deg2.Alg.encBook by polytime)
  rw [show (fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      fCallG membA (rCall x.1 ((repsL5 x.1 k).getD x.2.1 []) (gK5 x.1.1 k), 0, x.2.2) k
        (subL5 x.1.1 k)) = _ from funext fun x => fCallG5_eq k x]
  exact h

theorem fib5A_ite (C : ℕ) (x : GroupIso.ThreeTensor.TTI.FibIn) : fib5A C x =
    if test5 C x.1 0 then
      fCallG membA (rCall x.1 ((repsL5 x.1 0).getD x.2.1 []) (gK5 x.1.1 0), 0, x.2.2) 0
        (subL5 x.1.1 0) else
    if test5 C x.1 1 then
      fCallG membA (rCall x.1 ((repsL5 x.1 1).getD x.2.1 []) (gK5 x.1.1 1), 0, x.2.2) 1
        (subL5 x.1.1 1) else
    if test5 C x.1 2 then
      fCallG membA (rCall x.1 ((repsL5 x.1 2).getD x.2.1 []) (gK5 x.1.1 2), 0, x.2.2) 2
        (subL5 x.1.1 2) else trivFib x := by
  unfold fib5A findK5
  split_ifs <;> rfl

/-- **The fibre builder of Step G5 is polynomial-time.** -/
theorem fib5A_polyTime (C : ℕ) : ComputableInPolyTime (fib5A C) encFibIn encCallSt := by
  have hx : ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn => x.1) encFibIn
      encCallSt := fst _ _
  have hs0 := (test5_polyTime C 0).comp hx
  have hs1 := (test5_polyTime C 1).comp hx
  have hs2 := (test5_polyTime C 2).comp hx
  have h0 := fCallG5_polyTime 0
  have h1 := fCallG5_polyTime 1
  have h2 := fCallG5_polyTime 2
  have ht := trivFib_polyTime
  have : ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      if test5 C x.1 0 then
        fCallG membA (rCall x.1 ((repsL5 x.1 0).getD x.2.1 []) (gK5 x.1.1 0), 0, x.2.2) 0
          (subL5 x.1.1 0) else
      if test5 C x.1 1 then
        fCallG membA (rCall x.1 ((repsL5 x.1 1).getD x.2.1 []) (gK5 x.1.1 1), 0, x.2.2) 1
          (subL5 x.1.1 1) else
      if test5 C x.1 2 then
        fCallG membA (rCall x.1 ((repsL5 x.1 2).getD x.2.1 []) (gK5 x.1.1 2), 0, x.2.2) 2
          (subL5 x.1.1 2) else trivFib x) encFibIn encCallSt := by
    clear hx
    polytime
  rw [show fib5A C = _ from funext (fib5A_ite C)]
  exact this

end GroupIso.W6Deep
