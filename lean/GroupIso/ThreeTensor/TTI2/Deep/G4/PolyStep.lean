import GroupIso.ThreeTensor.TTI2.Deep.G4.PolyOrbit

/-!
# Step G4: polynomial time

Not a section of the paper: Step G4 (`g4A`) and its fibre builder (`fib4A`) are polynomial-time
(`g4A_polyTime`, `fib4A_polyTime`), from the decomposition and the orbit
(`TTI2/Deep/G4/PolyFind.lean`, `TTI2/Deep/G4/PolyOrbit.lean`), the fibre instance
(`Deg2.Alg2.fibInst_polyTime`) and the layer comparisons (`W4Deep.childInst_polyTime`).
-/

namespace GroupIso.W5Deep

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt permInvL permInvL_polyTime')
open GroupIso.Deg2.Alg2 (fibInst encFibI fibInst_polyTime)
open GroupIso.GroupIsoSec.ModAlg (colsMatR invL units combo invL_polyTime' combo_polyTime')
open GroupIso.MatrixGroup.Alg (selB selB_polyTime' colsMatR_polyTime')
open GroupIso.ThreeTensor.TTI (TLoc encTLoc encFibIn)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (qP_polyTime qd_polyTime qbud_polyTime membA membA_polyTime CPar encCPar
  childInst childInst_polyTime cdim cdim_polyTime cvec cvec_polyTime f1_polyTime qN_polyTime)

/-! ### The adapted basis -/

theorem bG_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p d : γ → ℕ} {Ls : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hL : ComputableInPolyTime Ls enc (encList encFVec)) :
    ComputableInPolyTime (fun x => bG (p x) (d x) (Ls x)) enc encFMat := by
  have hs := selB_polyTime' hp hd hL (GroupIso.GroupIsoSec.ModAlg.units_polyTime.comp hd)
  have hc : ComputableInPolyTime (fun x => colsG (p x) (d x) (Ls x)) enc (encList encFVec) := by
    unfold colsG
    polytime
  exact colsMatR_polyTime' hd hc

theorem biG_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p d : γ → ℕ} {Ls : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hL : ComputableInPolyTime Ls enc (encList encFVec)) :
    ComputableInPolyTime (fun x => biG (p x) (d x) (Ls x)) enc encFMat :=
  invL_polyTime' hp hd (bG_polyTime' hp hd hL)

/-! ### The quotient calls -/

/-- The layer parameters of the quotient call of the coset `u`. -/
noncomputable def qPar (k : ℕ) (z : CallSt × List ℕ) : CPar :=
  (fibInst membA z.1.1 z.1.1.N z.2 (gensKL z.1.1 k), (subL z.1.1 k).length,
    z.1.1.d k - (subL z.1.1 k).length, bG z.1.1.field.p (z.1.1.d k) (subL z.1.1 k),
    biG z.1.1.field.p (z.1.1.d k) (subL z.1.1 k))

theorem qPar_polyTime (k : ℕ) : ComputableInPolyTime (qPar k) (encPair encCallSt encPermL)
    encCPar := by
  have hf : ComputableInPolyTime (fun z : CallSt × List ℕ => z.1.1) (encPair encCallSt encPermL)
      QTMTInst.enc := f1_polyTime.comp (fst _ _)
  have hL := (subL_polyTime k).comp hf
  have hl : ComputableInPolyTime (fun z : CallSt × List ℕ => (subL z.1.1 k).length)
      (encPair encCallSt encPermL) encUnary :=
    (by polytime : ComputableInPolyTime (fun l : List FVec => l.length) (encList encFVec)
      encUnary).comp hL
  have hp := qP_polyTime.comp hf
  have hd := (qd_polyTime k).comp hf
  have hJ : ComputableInPolyTime (fun z : CallSt × List ℕ =>
      fibInst membA z.1.1 z.1.1.N z.2 (gensKL z.1.1 k)) (encPair encCallSt encPermL)
      QTMTInst.enc :=
    (fibInst_polyTime membA_polyTime).comp (g := fun z : CallSt × List ℕ =>
      (z.1.1, z.1.1.N, z.2, gensKL z.1.1 k))
      (hf.prod ((qN_polyTime.comp hf).prod ((snd _ _).prod ((gensKL_polyTime k).comp hf))))
  exact hJ.prod (hl.prod ((unary_sub' hd hl).prod ((bG_polyTime' hp hd hL).prod
    (biG_polyTime' hp hd hL))))

theorem qCallG4_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : CallSt × List ℕ => qCallG (rCall z.1 z.2 (gensKL z.1.1 k)) k (subL z.1.1 k))
    (encPair encCallSt encPermL) encCallSt := by
  have h := ((childInst_polyTime k).comp (qPar_polyTime k)).prod
    (show ComputableInPolyTime (fun z : CallSt × List ℕ => z.1.2) (encPair encCallSt encPermL)
      GroupIso.Deg2.Alg.encBook by polytime)
  exact h

theorem repsL_polyTime (k : ℕ) : ComputableInPolyTime (fun f : CallSt => repsL f k) encCallSt
    encPermLs := by
  have hm := qm_polyTime.comp f1_polyTime
  have ho := (orbL_polyTime k).comp f1_polyTime
  exact mapWithInput (f := fun (f : CallSt) (t : List ℕ) => permInvL f.1.m t) ho
    (permInvL_polyTime' (hm.comp (fst _ _)) (snd _ _))

theorem plan4_polyTime (k : ℕ) : ComputableInPolyTime (fun f : CallSt => plan4 f k) encCallSt
    GroupIso.ThreeTensor.TTI.encTPlan := by
  have hr := repsL_polyTime k
  have hq := mapWithInput (f := fun (f : CallSt) (u : List ℕ) =>
    qCallG (rCall f u (gensKL f.1 k)) k (subL f.1 k)) hr (qCallG4_polyTime k)
  exact hr.prod hq

theorem g4A_ite (f : CallSt) : g4A f =
    if imprimB f.1 0 then some (some (plan4 f 0), none) else
      if imprimB f.1 1 then some (some (plan4 f 1), none) else
        if imprimB f.1 2 then some (some (plan4 f 2), none) else none := by
  unfold g4A
  rw [findK4_ite]
  split_ifs <;> rfl

theorem g4A_polyTime : ComputableInPolyTime g4A encCallSt (encOption encTLoc) := by
  have hs0 := (imprimB_polyTime 0).comp f1_polyTime
  have hs1 := (imprimB_polyTime 1).comp f1_polyTime
  have hs2 := (imprimB_polyTime 2).comp f1_polyTime
  have hq : ∀ k, ComputableInPolyTime (fun f : CallSt => (some (plan4 f k), (none : TransOut)))
      encCallSt encTLoc := fun k =>
    ((optionSome _).comp (plan4_polyTime k)).prod (const _)
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have : ComputableInPolyTime (fun f : CallSt =>
      if imprimB f.1 0 then some (some (plan4 f 0), none) else
        if imprimB f.1 1 then some (some (plan4 f 1), none) else
          if imprimB f.1 2 then some (some (plan4 f 2), (none : TransOut)) else none) encCallSt
      (encOption encTLoc) := by
    clear hq
    polytime
  rw [show g4A = _ from funext g4A_ite]
  exact this

/-! ### The fibre calls -/

/-- The bottom layer of `N`, as a function of the instance, the split point and the inverse
basis. -/
theorem fibFG_eq (k : ℕ) (z : QTMTInst × ℕ × FMat) : fibFG z.1 k z.2.1 z.2.2 =
    (FpLA.kernel z.1.field.p
      (cdim z.1 k (z.1.d k - z.2.1) 0 * cdim z.1 k (z.1.d k - z.2.1) 1 *
        cdim z.1 k (z.1.d k - z.2.1) 2) z.1.N.length
      (colsMatR (cdim z.1 k (z.1.d k - z.2.1) 0 * cdim z.1 k (z.1.d k - z.2.1) 1 *
        cdim z.1 k (z.1.d k - z.2.1) 2)
        (z.1.N.map fun v => cvec (z.1, z.2.1, z.1.d k - z.2.1, ([] : FMat), z.2.2).1 k
          (z.1, z.2.1, z.1.d k - z.2.1, ([] : FMat), z.2.2).2.1
          (z.1, z.2.1, z.1.d k - z.2.1, ([] : FMat), z.2.2).2.2.1
          (z.1, z.2.1, z.1.d k - z.2.1, ([] : FMat), z.2.2).2.2.2.2 v))).map
      fun c => combo z.1.field.p (z.1.d 0 * z.1.d 1 * z.1.d 2) c z.1.N := rfl

theorem fibFG_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × ℕ × FMat => fibFG z.1 k z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair encUnary encFMat)) (encList encFVec) := by
  let E := encPair QTMTInst.enc (encPair encUnary encFMat)
  have hI : ComputableInPolyTime (fun z : QTMTInst × ℕ × FMat => z.1) E QTMTInst.enc := fst _ _
  have hl : ComputableInPolyTime (fun z : QTMTInst × ℕ × FMat => z.2.1) E encUnary :=
    (fst _ _).comp (snd _ _)
  have hBi : ComputableInPolyTime (fun z : QTMTInst × ℕ × FMat => z.2.2) E encFMat :=
    (snd _ _).comp (snd _ _)
  have hpar : ComputableInPolyTime (fun z : QTMTInst × ℕ × FMat =>
      ((z.1, z.2.1, z.1.d k - z.2.1, ([] : FMat), z.2.2) : CPar)) E encCPar :=
    hI.prod (hl.prod ((unary_sub' ((qd_polyTime k).comp hI) hl).prod ((const _).prod hBi)))
  have hDt : ComputableInPolyTime (fun z : QTMTInst × ℕ × FMat =>
      cdim z.1 k (z.1.d k - z.2.1) 0 * cdim z.1 k (z.1.d k - z.2.1) 1 *
        cdim z.1 k (z.1.d k - z.2.1) 2) E encUnary :=
    unary_mul' (unary_mul' ((cdim_polyTime k 0).comp hpar) ((cdim_polyTime k 1).comp hpar))
      ((cdim_polyTime k 2).comp hpar)
  have hN := qN_polyTime.comp hI
  have himgs : ComputableInPolyTime (fun z : QTMTInst × ℕ × FMat =>
      z.1.N.map fun v => cvec (z.1, z.2.1, z.1.d k - z.2.1, ([] : FMat), z.2.2).1 k
          (z.1, z.2.1, z.1.d k - z.2.1, ([] : FMat), z.2.2).2.1
          (z.1, z.2.1, z.1.d k - z.2.1, ([] : FMat), z.2.2).2.2.1
          (z.1, z.2.1, z.1.d k - z.2.1, ([] : FMat), z.2.2).2.2.2.2 v) E (encList encFVec) :=
    mapWith (f := fun x : CPar × FVec => cvec x.1.1 k x.1.2.1 x.1.2.2.1 x.1.2.2.2.2 x.2)
      (cvec_polyTime k) hpar hN
  have hlenN : ComputableInPolyTime (fun z : QTMTInst × ℕ × FMat => z.1.N.length) E encUnary :=
    (show ComputableInPolyTime (fun l : List FVec => l.length) (encList QTMTInst.encFVec) encUnary
      by polytime).comp hN
  have hA := colsMatR_polyTime' hDt himgs
  have hker := FpLA.kernel_polyTime.comp (g := fun z : QTMTInst × ℕ × FMat =>
    (z.1.field.p, cdim z.1 k (z.1.d k - z.2.1) 0 * cdim z.1 k (z.1.d k - z.2.1) 1 *
        cdim z.1 k (z.1.d k - z.2.1) 2, z.1.N.length,
      colsMatR (cdim z.1 k (z.1.d k - z.2.1) 0 * cdim z.1 k (z.1.d k - z.2.1) 1 *
        cdim z.1 k (z.1.d k - z.2.1) 2)
        (z.1.N.map fun v => cvec (z.1, z.2.1, z.1.d k - z.2.1, ([] : FMat), z.2.2).1 k
          (z.1, z.2.1, z.1.d k - z.2.1, ([] : FMat), z.2.2).2.1
          (z.1, z.2.1, z.1.d k - z.2.1, ([] : FMat), z.2.2).2.2.1
          (z.1, z.2.1, z.1.d k - z.2.1, ([] : FMat), z.2.2).2.2.2.2 v)))
    ((qP_polyTime.comp hI).prod (hDt.prod (hlenN.prod hA)))
  have hD : ComputableInPolyTime (fun z : QTMTInst × ℕ × FMat => z.1.d 0 * z.1.d 1 * z.1.d 2) E
      encUnary := unary_mul' (unary_mul' ((qd_polyTime 0).comp hI) ((qd_polyTime 1).comp hI))
        ((qd_polyTime 2).comp hI)
  have hcombo : ComputableInPolyTime (fun x : (QTMTInst × ℕ × FMat) × FVec =>
      combo x.1.1.field.p (x.1.1.d 0 * x.1.1.d 1 * x.1.1.d 2) x.2 x.1.1.N) (encPair E encFVec)
      encFVec :=
    combo_polyTime' ((qP_polyTime.comp hI).comp (fst _ _)) (hD.comp (fst _ _)) (snd _ _)
      (hN.comp (fst _ _))
  have h := mapWithInput (f := fun (z : QTMTInst × ℕ × FMat) (c : FVec) =>
    combo z.1.field.p (z.1.d 0 * z.1.d 1 * z.1.d 2) c z.1.N) hker hcombo
  simp only [fibFG_eq]
  exact h

/-- The inner instance of the fibre call of the coset `j`: the restricted comparison. -/
noncomputable def fJ1 (k : ℕ) (x : GroupIso.ThreeTensor.TTI.FibIn) : QTMTInst :=
  fibInst membA x.1.1 x.1.1.N ((repsL x.1 k).getD x.2.1 []) (gensKL x.1.1 k)

/-- The fibre instance of the coset `j`. -/
noncomputable def fJ2 (k : ℕ) (x : GroupIso.ThreeTensor.TTI.FibIn) : QTMTInst :=
  fibInst membA (fJ1 k x)
    (fibFG (fJ1 k x) k (subL x.1.1 k).length (biG x.1.1.field.p (x.1.1.d k) (subL x.1.1 k)))
    x.2.2.1 x.2.2.2

/-- The layer parameters of the fibre call of the coset `j`. -/
noncomputable def fPar (k : ℕ) (x : GroupIso.ThreeTensor.TTI.FibIn) : CPar :=
  (fJ2 k x, 0, (subL x.1.1 k).length, bG x.1.1.field.p (x.1.1.d k) (subL x.1.1 k),
    biG x.1.1.field.p (x.1.1.d k) (subL x.1.1 k))

theorem fCallG4_eq (k : ℕ) (x : GroupIso.ThreeTensor.TTI.FibIn) :
    fCallG membA (rCall x.1 ((repsL x.1 k).getD x.2.1 []) (gensKL x.1.1 k), 0, x.2.2) k
      (subL x.1.1 k) =
      ((fun c : CPar => childInst c.1 k c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) (fPar k x), x.1.2) :=
  rfl

theorem fPar_polyTime (k : ℕ) : ComputableInPolyTime (fPar k) encFibIn encCPar := by
  have hx : ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn => x.1) encFibIn
      encCallSt := fst _ _
  have hf := f1_polyTime.comp hx
  have hL := (subL_polyTime k).comp hf
  have hl : ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn => (subL x.1.1 k).length)
      encFibIn encUnary :=
    (by polytime : ComputableInPolyTime (fun l : List FVec => l.length) (encList encFVec)
      encUnary).comp hL
  have hp := qP_polyTime.comp hf
  have hd := (qd_polyTime k).comp hf
  have hu : ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      (repsL x.1 k).getD x.2.1 []) encFibIn encPermL :=
    listGetDWithInput ((repsL_polyTime k).comp hx)
      (show ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn => x.2.1) encFibIn
        encUnary by polytime) []
  have hJ1 : ComputableInPolyTime (fJ1 k) encFibIn QTMTInst.enc :=
    (fibInst_polyTime membA_polyTime).comp (g := fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      (x.1.1, x.1.1.N, (repsL x.1 k).getD x.2.1 [], gensKL x.1.1 k))
      (hf.prod ((qN_polyTime.comp hf).prod (hu.prod ((gensKL_polyTime k).comp hf))))
  have hBi := biG_polyTime' hp hd hL
  have hF : ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      fibFG (fJ1 k x) k (subL x.1.1 k).length (biG x.1.1.field.p (x.1.1.d k) (subL x.1.1 k)))
      encFibIn (encList encFVec) :=
    (fibFG_polyTime k).comp (g := fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      (fJ1 k x, (subL x.1.1 k).length, biG x.1.1.field.p (x.1.1.d k) (subL x.1.1 k)))
      (hJ1.prod (hl.prod hBi))
  have hJ2 : ComputableInPolyTime (fJ2 k) encFibIn QTMTInst.enc :=
    (fibInst_polyTime membA_polyTime).comp (g := fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      (fJ1 k x, fibFG (fJ1 k x) k (subL x.1.1 k).length
        (biG x.1.1.field.p (x.1.1.d k) (subL x.1.1 k)), x.2.2.1, x.2.2.2))
      (hJ1.prod (hF.prod
        ((show ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn => x.2.2.1) encFibIn
          encPermL by polytime).prod
        (show ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn => x.2.2.2) encFibIn
          encPermLs by polytime))))
  exact hJ2.prod ((const _).prod (hl.prod ((bG_polyTime' hp hd hL).prod hBi)))

theorem fCallG4_polyTime (k : ℕ) : ComputableInPolyTime
    (fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      fCallG membA (rCall x.1 ((repsL x.1 k).getD x.2.1 []) (gensKL x.1.1 k), 0, x.2.2) k
        (subL x.1.1 k)) encFibIn encCallSt := by
  have h := ((childInst_polyTime k).comp (fPar_polyTime k)).prod
    (show ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn => x.1.2) encFibIn
      GroupIso.Deg2.Alg.encBook by polytime)
  rw [show (fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      fCallG membA (rCall x.1 ((repsL x.1 k).getD x.2.1 []) (gensKL x.1.1 k), 0, x.2.2) k
        (subL x.1.1 k)) = _ from funext fun x => fCallG4_eq k x]
  exact h

theorem fib4A_ite (x : GroupIso.ThreeTensor.TTI.FibIn) : fib4A x =
    if imprimB x.1.1 0 then
      fCallG membA (rCall x.1 ((repsL x.1 0).getD x.2.1 []) (gensKL x.1.1 0), 0, x.2.2) 0
        (subL x.1.1 0) else
    if imprimB x.1.1 1 then
      fCallG membA (rCall x.1 ((repsL x.1 1).getD x.2.1 []) (gensKL x.1.1 1), 0, x.2.2) 1
        (subL x.1.1 1) else
    if imprimB x.1.1 2 then
      fCallG membA (rCall x.1 ((repsL x.1 2).getD x.2.1 []) (gensKL x.1.1 2), 0, x.2.2) 2
        (subL x.1.1 2) else trivFib x := by
  unfold fib4A
  rw [findK4_ite]
  split_ifs <;> rfl

theorem fib4A_polyTime : ComputableInPolyTime fib4A encFibIn encCallSt := by
  have hf : ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn => x.1.1) encFibIn
      QTMTInst.enc := f1_polyTime.comp (fst _ _)
  have hs0 := (imprimB_polyTime 0).comp hf
  have hs1 := (imprimB_polyTime 1).comp hf
  have hs2 := (imprimB_polyTime 2).comp hf
  have h0 := fCallG4_polyTime 0
  have h1 := fCallG4_polyTime 1
  have h2 := fCallG4_polyTime 2
  have ht := trivFib_polyTime
  have : ComputableInPolyTime (fun x : GroupIso.ThreeTensor.TTI.FibIn =>
      if imprimB x.1.1 0 then
        fCallG membA (rCall x.1 ((repsL x.1 0).getD x.2.1 []) (gensKL x.1.1 0), 0, x.2.2) 0
          (subL x.1.1 0) else
      if imprimB x.1.1 1 then
        fCallG membA (rCall x.1 ((repsL x.1 1).getD x.2.1 []) (gensKL x.1.1 1), 0, x.2.2) 1
          (subL x.1.1 1) else
      if imprimB x.1.1 2 then
        fCallG membA (rCall x.1 ((repsL x.1 2).getD x.2.1 []) (gensKL x.1.1 2), 0, x.2.2) 2
          (subL x.1.1 2) else trivFib x) encFibIn encCallSt := by
    clear hf
    polytime
  rw [show fib4A = _ from funext fib4A_ite]
  exact this

end GroupIso.W5Deep
