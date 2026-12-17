import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.InjPoly
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadGlue

/-!
# The balanced one-pair pattern: the injective field-value maps from candidate actions

The outcome of the injective case of `tensor:g7-field-value-exits` in the
balanced one-pair pattern (`tensor:affine-reduction`), for the unpaired argument `i` (the unique `i`
with `B_i ≠ 0`), from a list of candidate actions on the marks of `V_i`: the complete answer
`W18Bal.injOut` (`TTI2/Deep/W18Bal/Inj.lean`), with no candidate coset (exit (a) of Step G7).

* `injI`, `injWith`: the outcome, for the argument `i` and for the unpaired argument;
* `injWith_eq`: in the one-pair pattern, `injWith` is `injI` for the unpaired argument;
* `injWith_polyTime`: it is polynomial-time when the algorithms and the candidates are;
* `injI_ok`: the outcome is correct (`W14G7P.AltOK`) with its charge (`W14G7P.G7Charge`, no plan)
  when the candidates contain the action of every solution.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Bal

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W17Bal
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt tr pOf)
open GroupIso.ThreeTensor.TTI (TRoot PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (lcC1 tCall)
open GroupIso.W11DeepT (locOf)
open GroupIso.W14G7P (AltOut encAlt AltOK G7Charge)
open GroupIso.W16Pair (pairB)

/-- **The complete answer from candidate actions on the marks of `V_i`**, as an outcome of the
remaining alternatives of Step G7 (exit (a)). -/
noncomputable def injI (alg2 : EvalQTMTInst → TransOut) (g2s : CallSt × EvalQTMTInst → TransOut)
    (cands : CallSt → List (List FVec)) (i : ℕ) (g : CallSt) : AltOut :=
  (none, (some (injOut alg2 g2s cands i g), [], []))

/-- **The complete answer for the unpaired argument.** -/
noncomputable def injWith (alg2 : EvalQTMTInst → TransOut) (g2s : CallSt × EvalQTMTInst → TransOut)
    (cands : CallSt → List (List FVec)) (C : ℕ) (g : CallSt) : AltOut :=
  if pairB C g.1 0 then injI alg2 g2s cands 0 g
  else if pairB C g.1 1 then injI alg2 g2s cands 1 g else injI alg2 g2s cands 2 g

/-- In the one-pair pattern with unpaired argument `i`, `injWith` is `injI` for `i`. -/
theorem injWith_eq {alg2 : EvalQTMTInst → TransOut} {g2s : CallSt × EvalQTMTInst → TransOut}
    {cands : CallSt → List (List FVec)} {C : ℕ} {g : CallSt} {i : ℕ} (hi : i < 3)
    (hpi : pairB C g.1 i = true) (hpo : ∀ i' < 3, i' ≠ i → pairB C g.1 i' = false) :
    injWith alg2 g2s cands C g = injI alg2 g2s cands i g := by
  interval_cases i
  · simp [injWith, hpi]
  · simp [injWith, hpi, hpo 0 (by norm_num) (by norm_num)]
  · simp [injWith, hpo 0 (by norm_num) (by norm_num), hpo 1 (by norm_num) (by norm_num)]

/-- **`injWith` is computed in polynomial time** when `alg2`, `g2s` and the candidates are. -/
theorem injWith_polyTime {C : ℕ} (hC : lcC1 ≤ C) {alg2 : EvalQTMTInst → TransOut}
    (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
    {g2s : CallSt × EvalQTMTInst → TransOut}
    (hg2s : ComputableInPolyTime g2s (encPair encCallSt EvalQTMTInst.enc) QTMTInst.encOut)
    {cands : CallSt → List (List FVec)}
    (hcands : ComputableInPolyTime cands encCallSt (encList (encList QTMTInst.encFVec))) :
    ComputableInPolyTime (injWith alg2 g2s cands C) encCallSt encAlt := by
  have hq : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp : ∀ i, ComputableInPolyTime (fun g : CallSt => pairB C g.1 i) encCallSt encBool :=
    fun i => (pairBal_polyTime hC i).comp hq
  have hV : ∀ i, ComputableInPolyTime (injI alg2 g2s cands i) encCallSt encAlt := by
    intro i
    have ho := injOut_polyTime halg2 hg2s hcands i
    have hs : ComputableInPolyTime (fun g : CallSt =>
        ((some (injOut alg2 g2s cands i g), [], []) : GroupIso.W11DeepT.TCore)) encCallSt
        GroupIso.W11DeepT.encTCore := by
      have h1 : ComputableInPolyTime (fun o : TransOut => some o) QTMTInst.encOut
          (encOption QTMTInst.encOut) := by polytime
      exact (h1.comp ho).prod (const _)
    exact (const _).prod hs
  unfold injWith
  exact ComputableInPolyTime.ite (hp 0) (hV 0) (ComputableInPolyTime.ite (hp 1) (hV 1) (hV 2))

/-- **The complete answer from candidate actions is a correct outcome with its charge**: on the
comparison of Step G7 (with `0 < dim V_i`), if the candidates contain the action on the marks of
`V_i` of every solution, `injI` is the complete transporter with at most `L²` generators, and has
no plan. -/
theorem injI_ok {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg2 : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {C : ℕ} {g2s : CallSt × EvalQTMTInst → TransOut}
    (hg2s : ∀ R f J, TInv R f → G2Pres 1 0 C f J → PostT R f (g2s (f, J)))
    {cands : CallSt → List (List FVec)} {R : TRoot} {g : CallSt} (hg : TInv R g) {i : ℕ}
    (hi : i < 3) (hpos : 0 < g.1.d i)
    (hc : ∀ (_ : Fact (pOf g).Prime)
      (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))),
      g.1.RepOK (decFp (pOf g)) ρ → ∀ σ ∈ tr g g.1.m, ∀ h : g.1.H, h.1 = σ →
        ∃ c ∈ cands g, ∀ t : Fin (g.1.d i),
          (ρ i h)⁻¹ᵀ *ᵥ Pi.single t 1 = decVec (decFp (pOf g)) (g.1.d i) (c.getD t [])) :
    AltOK R g (injI alg2 g2s cands i g) ∧
      ((injI alg2 g2s cands i g).1 = none → G7Charge C g (locOf g (injI alg2 g2s cands i g).2)) := by
  have hpost := injOut_post halg2 hg2s hg hi hpos hc (cands := cands)
  refine ⟨⟨fun g' h => by simp [injI] at h, fun _ => ⟨fun a ha => ?_, fun h => by simp [injI] at h,
    fun h => by simp [injI] at h⟩⟩, fun _ pl hpl => ?_⟩
  · simp only [injI, Option.some.injEq] at ha
    rw [← ha]
    exact hpost
  · simp [injI, locOf] at hpl

end GroupIso.W18Bal
