import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Param

/-!
# Step G7: the case analysis of `tensor:affine-reduction` from its two sub-steps

The outcome of `altOf C algJ alg2` (`TTI2/Deep/W15Alt/Defs.lean`) is correct and has the charges
of the paper when `algJ` computes the comparisons inside `J(Z)` (the specification of
`jz_transporter`) and `alg2` meets the specification of `pairing_alternatives`
(`altOf_spec`, `tensor:affine-reduction`):

* if the test (i) of `tensor:affine-direct-exits` holds: emptiness when `w ∉ J(Z)`, otherwise the
  complete answer of the comparison inside `J(Z)` (`ExitI.lean`), a complete answer of exit (a);
* otherwise the outcome of `alg2`, or, for the scalar pairing parameters, the outcome of the
  parameter comparison (`Param.lean`): emptiness or a single candidate coset of exit (b).

Not a numbered environment; all proved.
-/

namespace GroupIso.W15Alt

open Matrix
open GroupIso.Deg2.Alg (CallSt grp tr pOf)
open GroupIso.ThreeTensor.TTI (TRoot PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (tCall zeroC zeroZ tinv_tCall Nsp_tInst)
open GroupIso.W10Deep (jSpan)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12G7 (G7Hyp exitC argFactor3_tCall transFactor_tCall)
open GroupIso.W14G7P (AltOut AltOK G7Charge)

variable {R : TRoot} {C : ℕ} {f : CallSt}

theorem grp_callI (g : CallSt) (m : ℕ) : grp (callI g) m = grp g m := rfl

/-- A complete answer of the comparison is a correct outcome without a plan. -/
theorem ansOut_ok {g : CallSt} {a : GroupIso.TransOut} (h : PostT R g a) :
    AltOK R g (ansOut a) ∧ ((ansOut a).1 = none → G7Charge C g (locOf g (ansOut a).2)) :=
  ⟨⟨fun g' h' => by simp [ansOut] at h', fun _ => ⟨fun a' ha => by
    simp only [ansOut, Option.some.injEq] at ha; exact ha ▸ h,
    fun h' => by simp [ansOut] at h', fun h' => by simp [ansOut] at h'⟩⟩,
    fun _ pl hpl => by simp [ansOut, locOf] at hpl⟩

/-- **The case analysis of `tensor:affine-reduction`**, from the
specifications of its two sub-steps `jz_transporter` and `pairing_alternatives`: on every call `f`
on which Step G7 runs, at the comparison `g = tCall C f`, if the listed translations are not all
zero and the direct test (ii) fails, the outcome of `altOf C algJ alg2` is correct and has the
charges of the paper. -/
theorem altOf_spec {algJ : CallSt → GroupIso.TransOut} {alg2 : CallSt → PairOut}
    (hJspec : ∀ (R : TRoot) (f : CallSt), G7Hyp R C f → ∀ (t : List FVec) (a b : FVec),
      TInv R (jzC C f t a b) →
      (∀ ρ, f.1.RepOK (decFp (pOf f)) ρ → ∀ ch,
        (jzC C f t a b).1.CocycleOK (decFp (pOf f)) ρ ch → ∀ h, ch h ∈ jSpan C f) →
      decVec (decFp (pOf f)) f.1.D a ∈ jSpan C f →
      decVec (decFp (pOf f)) f.1.D b ∈ jSpan C f →
      PostT R (jzC C f t a b) (algJ (jzC C f t a b)))
    (h2spec : ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false →
      (∀ o, (alg2 (tCall C f)).1 = some o →
        AltOK R (tCall C f) o ∧
        (o.1 = none → G7Charge C (tCall C f) (locOf (tCall C f) o.2))) ∧
      ((alg2 (tCall C f)).1 = none →
        ParamOK C f (alg2 (tCall C f)).2.1 (alg2 (tCall C f)).2.2))
    (hf : G7Hyp R C f) (hz : zeroC (tCall C f).1 = false) (hx : exitC (tCall C f) = none) :
    AltOK R (tCall C f) (altOf C algJ alg2 (tCall C f)) ∧
      ((altOf C algJ alg2 (tCall C f)).1 = none →
        G7Charge C (tCall C f) (locOf (tCall C f) (altOf C algJ alg2 (tCall C f)).2)) := by
  have : Fact (pOf f).Prime := ⟨hf.inv.ok.1.1⟩
  have hg : TInv R (tCall C f) := tinv_tCall hf.inv C
  have hN : (tCall C f).1.Nsp (decFp (pOf (tCall C f))) = ⊤ := Nsp_tInst hf.inv.ok.1.2.2 _
  have hJ : ∀ ρ, (tCall C f).1.RepOK (decFp (pOf (tCall C f))) ρ → ∀ h,
      (jz C (tCall C f)).map (Matrix.toLin' ((tCall C f).1.L ρ h)) ≤ jz C (tCall C f) :=
    fun ρ hρ h => hf.input.1 ρ hρ h
  have hJc : ∀ ρ, (tCall C f).1.RepOK (decFp (pOf (tCall C f))) ρ → ∀ ch,
      (tCall C f).1.CocycleOK (decFp (pOf (tCall C f))) ρ ch → ∀ h, ch h ∈ jz C (tCall C f) :=
    fun ρ hρ ch hch h => hf.input.2 ρ hρ ch hch h
  unfold altOf
  by_cases h1 : exitIB C (tCall C f).1 = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : wInB C (tCall C f).1 = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      have hI : PostT R (callI (tCall C f)) (algJ (callI (tCall C f))) := by
        refine hJspec R f hf _ _ _ (tinv_callI hg hN) (callI_lifts hg hJ h1) ?_ ?_
        · show decVec (decFp (pOf (tCall C f))) (tCall C f).1.D (zeroZ (tCall C f).1) ∈
            jz C (tCall C f)
          rw [decVec_zeroZ hg]; exact Submodule.zero_mem _
        · exact (memSpan_jz hg _).1 h2
      have hgrp : grp (callI (tCall C f)) R.m = grp (tCall C f) R.m := grp_callI _ _
      exact ansOut_ok ((GroupIso.W9Deep.postT_transfer (f := tCall C f) (g := callI (tCall C f))
        hgrp (tr_callI hg hN) _).1 hI)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      exact ansOut_ok (exitI_empty hg hN hJ h1 (by simpa using h2))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    have h1' : exitIB C (tCall C f).1 = false := by simpa using h1
    obtain ⟨hsome, hnone⟩ := h2spec R f hf hz hx h1'
    rcases ho : (alg2 (tCall C f)).1 with _ | o
    · simp only [Option.elim_none]
      have hpar : ParamG C (tCall C f) (alg2 (tCall C f)).2.1 (alg2 (tCall C f)).2.2 :=
        hnone ho
      have hP : PostT R (callP (tCall C f) (alg2 (tCall C f)).2.1 (alg2 (tCall C f)).2.2)
          (algJ (callP (tCall C f) (alg2 (tCall C f)).2.1 (alg2 (tCall C f)).2.2)) := by
        refine hJspec R f hf _ _ _ (tinv_callP hg hN _ _) (callP_lifts hJc _ _) ?_ ?_
        · obtain ⟨Ω, π, hxΩ, -, -, -, hπ, ha, -⟩ := hpar
          show decVec (decFp (pOf (tCall C f))) (tCall C f).1.D (GroupIso.Deg2.Alg2.FpA.normVecP
            (tCall C f).1.field.p (tCall C f).1.x.length (alg2 (tCall C f)).2.1) ∈ jz C (tCall C f)
          rw [decVec_norm hg, ha]; exact hπ _ hxΩ
        · obtain ⟨Ω, π, -, hyΩ, -, -, hπ, -, hb⟩ := hpar
          show decVec (decFp (pOf (tCall C f))) (tCall C f).1.D (GroupIso.Deg2.Alg2.FpA.normVecP
            (tCall C f).1.field.p (tCall C f).1.x.length (alg2 (tCall C f)).2.2) ∈ jz C (tCall C f)
          rw [decVec_norm hg, hb]; exact hπ _ hyΩ
      exact paramOut_ok hg hN hJc (argFactor3_tCall.2 hf.args)
        (transFactor_tCall hf.inv hf.args hf.trans C) hx hpar hP
    · simp only [Option.elim_some, id]
      exact hsome o ho

end GroupIso.W15Alt
