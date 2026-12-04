import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GCands
import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GPoly
import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.Bad
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.Glue

/-!
# The mixed general-linear pattern: the algorithm

The algorithm of the mixed general-linear pattern of `tensor:affine-reduction` with the marks `(x, φ)` of `tensor:mixed-general-linear-pattern`, at the inputs of
`W20PNoFail.paired_noFail_gl` (exactly two paired pairs, source and target outside the explicitly
tested domain, no exit of the marks with a scalar):

* if exactly one of the source and the target has a failing triple (`W21PGL.tupMG`), emptiness
  (`W21PGL.tupMGEmpty_ok`, `tensor:affine-reduction`);
* if both have one, the bad-tuple family (`W21PGL.gl_bad`, `tensor:affine-reduction`);
* otherwise the complete answer of `W18Bal.injI` at the first orientation `i` with `B_i ≠ 0` at
  which some mark of the source has no scalar (`selG`), from the candidate actions of
  `W21PGL.gl_cands` (the second case of `tensor:g7-field-value-exits`, `tensor:affine-reduction`).

* `selG`, `glAlt`, `glAlg`, `glAlg_polyTime`: the algorithm and its polynomial time;
* `exactly_one`: with exactly two paired pairs and `B_i ≠ 0`, exactly one of the other two pairs
  is paired;
* its correctness is `W20PNoFail.paired_noFail_gl` (`TTI2/Deep/W20PNoFail/GL.lean`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL tCall zeroC lcC1)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W14G7P (AltOut encAlt AltOK G7Charge)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (ExtOut encExtOut ExtOK manyB pairB noPairB onePairB)
open GroupIso.W18Paired (inOmM inOmP kerB)
open GroupIso.W18Bal (injI injI_ok)
open GroupIso.W17Bal (emptyExt)
open GroupIso.W20PNoFail (allPB)

/-- **The selected orientation**: `B_i ≠ 0` and some mark of the source has no scalar. -/
noncomputable def selG (C : ℕ) (I : QTMTInst) (i : ℕ) : Bool := pairB C I i && !inOmP C I i I.x

/-- **The complete answer without a failing triple**, at the first selected orientation. -/
noncomputable def glAlt (alg2 : EvalQTMTInst → TransOut) (g2s : CallSt × EvalQTMTInst → TransOut)
    (c₀ c₁ c₂ : CallSt → List (List FVec)) (C : ℕ) (g : CallSt) : AltOut :=
  if selG C g.1 0 then injI alg2 g2s c₀ 0 g
  else if selG C g.1 1 then injI alg2 g2s c₁ 1 g else injI alg2 g2s c₂ 2 g

/-- **The algorithm of the mixed general-linear pattern**: emptiness if the tuple tests differ,
the bad-tuple family `algB` if both fail, the complete answer otherwise. -/
noncomputable def glAlg (alg2 : EvalQTMTInst → TransOut) (g2s : CallSt × EvalQTMTInst → TransOut)
    (c₀ c₁ c₂ : CallSt → List (List FVec)) (algB : CallSt → AltOut) (C : ℕ) (g : CallSt) :
    ExtOut :=
  if (tupMG C g.1 g.1.x == tupMG C g.1 g.1.y) = true then
    (if tupMG C g.1 g.1.x then ((some (algB g), false, [], []) : ExtOut)
      else ((some (glAlt alg2 g2s c₀ c₁ c₂ C g), false, [], []) : ExtOut))
  else emptyExt

theorem injI_polyTime' {alg2 : EvalQTMTInst → TransOut}
    (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
    {g2s : CallSt × EvalQTMTInst → TransOut}
    (hg2s : ComputableInPolyTime g2s (encPair encCallSt EvalQTMTInst.enc) QTMTInst.encOut)
    {cands : CallSt → List (List FVec)}
    (hcands : ComputableInPolyTime cands encCallSt (encList (encList QTMTInst.encFVec))) (i : ℕ) :
    ComputableInPolyTime (injI alg2 g2s cands i) encCallSt encAlt := by
  have ho := GroupIso.W18Bal.injOut_polyTime halg2 hg2s hcands i
  have hs : ComputableInPolyTime (fun g : CallSt =>
      ((some (GroupIso.W18Bal.injOut alg2 g2s cands i g), [], []) : GroupIso.W11DeepT.TCore))
      encCallSt GroupIso.W11DeepT.encTCore := by
    have h1 : ComputableInPolyTime (fun o : TransOut => some o) QTMTInst.encOut
        (encOption QTMTInst.encOut) := by polytime
    exact (h1.comp ho).prod (const _)
  exact (const _).prod hs

/-- **The algorithm is computed in polynomial time.** -/
theorem glAlg_polyTime {C : ℕ} (hC : lcC1 ≤ C) {alg2 : EvalQTMTInst → TransOut}
    (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
    {g2s : CallSt × EvalQTMTInst → TransOut}
    (hg2s : ComputableInPolyTime g2s (encPair encCallSt EvalQTMTInst.enc) QTMTInst.encOut)
    {c₀ c₁ c₂ : CallSt → List (List FVec)}
    (h₀ : ComputableInPolyTime c₀ encCallSt (encList (encList QTMTInst.encFVec)))
    (h₁ : ComputableInPolyTime c₁ encCallSt (encList (encList QTMTInst.encFVec)))
    (h₂ : ComputableInPolyTime c₂ encCallSt (encList (encList QTMTInst.encFVec)))
    {algB : CallSt → AltOut} (hB : ComputableInPolyTime algB encCallSt encAlt) :
    ComputableInPolyTime (glAlg alg2 g2s c₀ c₁ c₂ algB C) encCallSt encExtOut := by
  have hq : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp : ∀ i, ComputableInPolyTime (fun g : CallSt => pairB C g.1 i) encCallSt encBool :=
    fun i => (GroupIso.W17Bal.pairBal_polyTime hC i).comp hq
  have hx : ComputableInPolyTime (fun g : CallSt => (g.1, g.1.x)) encCallSt
      GroupIso.W17Bal.encIT := hq.prod (GroupIso.W9Deep.qx_polyTime.comp hq)
  have hy : ComputableInPolyTime (fun g : CallSt => (g.1, g.1.y)) encCallSt
      GroupIso.W17Bal.encIT := hq.prod (GroupIso.W18FMaps.qy_polyTime.comp hq)
  have hsel : ∀ i, ComputableInPolyTime (fun g : CallSt => selG C g.1 i) encCallSt encBool := by
    intro i
    have hin := (GroupIso.W18Paired.inOmP_polyTime hC i).comp hx
    simp only [Function.comp_def] at hin
    have := hp i
    unfold selG
    polytime
  have htx := (tupMG_polyTime hC).comp hx
  have hty := (tupMG_polyTime hC).comp hy
  simp only [Function.comp_def] at htx hty
  have heq : ComputableInPolyTime (fun g : CallSt =>
      (tupMG C g.1 g.1.x == tupMG C g.1 g.1.y)) encCallSt encBool := by
    have hb : ComputableInPolyTime (fun q : Bool × Bool => q.1 == q.2) (encPair encBool encBool)
        encBool := by polytime
    exact hb.comp (htx.prod hty)
  have hsd : ComputableInPolyTime (glAlt alg2 g2s c₀ c₁ c₂ C) encCallSt encAlt := by
    unfold glAlt
    exact ComputableInPolyTime.ite (hsel 0) (injI_polyTime' halg2 hg2s h₀ 0)
      (ComputableInPolyTime.ite (hsel 1) (injI_polyTime' halg2 hg2s h₁ 1)
        (injI_polyTime' halg2 hg2s h₂ 2))
  have hR : ComputableInPolyTime (fun _ : CallSt => ((false, [], []) : Bool × FVec × FVec))
      encCallSt (encPair encBool (encPair QTMTInst.encFVec QTMTInst.encFVec)) := const _
  have hs : ComputableInPolyTime (fun o : AltOut => some o) encAlt (encOption encAlt) := by
    polytime
  have hw : ComputableInPolyTime (fun g : CallSt =>
      ((some (glAlt alg2 g2s c₀ c₁ c₂ C g), false, [], []) : ExtOut)) encCallSt encExtOut :=
    (hs.comp hsd).prod hR
  have hb' : ComputableInPolyTime (fun g : CallSt => ((some (algB g), false, [], []) : ExtOut))
      encCallSt encExtOut := (hs.comp hB).prod hR
  unfold glAlg
  exact ComputableInPolyTime.ite heq (ComputableInPolyTime.ite htx hb' hw) (const _)

/-- **Exactly one of the other pairs is paired**: with at least two paired pairs, not all three,
and `B_i ≠ 0`. -/
theorem exactly_one {C : ℕ} {I : QTMTInst} (hm : manyB C I = true) (hall : allPB C I = false)
    {i : ℕ} (hi : i < 3) (hpi : pairB C I i = true) : pairB C I (othJ i) ≠ pairB C I (othL i) := by
  simp only [manyB, noPairB, onePairB, allPB, Bool.and_eq_false_iff, Bool.and_eq_true,
    Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_true] at hm hall
  interval_cases i <;> simp only [othJ, othL] <;> norm_num at hpi ⊢ <;>
    revert hm hall <;> rw [hpi] <;>
    cases pairB C I 0 <;> cases pairB C I 1 <;> cases pairB C I 2 <;> simp

/-- No failing triple in the test means none in a paired orientation. -/
theorem tupPG_false {C : ℕ} {I : QTMTInst} {t : FVec} (h : tupMG C I t = false) {i : ℕ}
    (hi : i < 3) (hpi : pairB C I i = true) : tupPG C I i (oG C I i) t = false := by
  simp only [tupMG, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
  interval_cases i
  · rcases h.1.1 with h' | h'
    · rw [hpi] at h'; exact absurd h' (by decide)
    · exact h'
  · rcases h.1.2 with h' | h'
    · rw [hpi] at h'; exact absurd h' (by decide)
    · exact h'
  · rcases h.2 with h' | h'
    · rw [hpi] at h'; exact absurd h' (by decide)
    · exact h'

end GroupIso.W21PGL
