import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.Cands
import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.GL
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.Glue
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Glue

/-!
# The patterns with at least two pairs without a failing triple: the algorithm

The proof of `W19Paired.paired_noFail` (`TTI2/Deep/W19Paired/Glue.lean`, `tensor:affine-reduction`):

* the mixed general-linear pattern (not all three pairs paired) is `W20PNoFail.paired_noFail_gl`
  (`TTI2/Deep/W20PNoFail/GL.lean`), proved with the marks `(x, φ)` of `TTI2/Deep/W21PGL/`,
  including the bad-tuple family `W21PGL.gl_bad`;
* in the self-dual pattern (all three pairs paired, `allPB`), the source lies outside the
  explicitly tested domain, so some orientation `i` with `B_i ≠ 0` has a mark of the source without
  a scalar (`selB`: `pairB ∧ ¬ inOmP`); for the first such `i` the field-value maps are injective
  modulo `𝕂` and the candidate actions of `W20PNoFail.sd_cands` give the complete answer of
  `W18Bal.injI` (the second case of `tensor:g7-field-value-exits`: the coset
  of each candidate action by a comparison of degree one, the trivial evaluation presentation of
  `V_i` and Step G2 on the restricted comparison, combined by `transport:union`).

* `selB`, `sdAlt`, `noFailAlg`: the algorithm; `noFailAlg_polyTime`: its polynomial time;
* `paired_noFail_proof`: the statement of `W19Paired.paired_noFail`, proved from
  `W20PNoFail.paired_noFail_gl` (itself proved, with `W21PGL.gl_bad`; the field-value maps
  `W20PNoFail.sd_field_sys` and the admissible marks `W20PNoFail.sd_marks` are proved).
-/

namespace GroupIso.W20PNoFail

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
open GroupIso.W16Pair (ExtOut encExtOut ExtOK manyB pairB)
open GroupIso.W18Paired (tupM inOmM inOmP kerB)
open GroupIso.W18Bal (injI injI_ok)

/-- **The selected orientation**: `B_i ≠ 0` and some mark of the source has no scalar. -/
noncomputable def selB (C : ℕ) (I : QTMTInst) (i : ℕ) : Bool := pairB C I i && !inOmP C I i I.x

/-- **The complete answer in the self-dual pattern** from the candidate actions `c₀`, `c₁`, `c₂`
of the three orientations, at the first selected orientation. -/
noncomputable def sdAlt (alg2 : EvalQTMTInst → TransOut) (g2s : CallSt × EvalQTMTInst → TransOut)
    (c₀ c₁ c₂ : CallSt → List (List FVec)) (C : ℕ) (g : CallSt) : AltOut :=
  if selB C g.1 0 then injI alg2 g2s c₀ 0 g
  else if selB C g.1 1 then injI alg2 g2s c₁ 1 g else injI alg2 g2s c₂ 2 g

/-- **The algorithm**: the complete answer in the self-dual pattern, `algG` otherwise. -/
noncomputable def noFailAlg (alg2 : EvalQTMTInst → TransOut)
    (g2s : CallSt × EvalQTMTInst → TransOut) (c₀ c₁ c₂ : CallSt → List (List FVec))
    (algG : CallSt → ExtOut) (C : ℕ) (g : CallSt) : ExtOut :=
  if allPB C g.1 then ((some (sdAlt alg2 g2s c₀ c₁ c₂ C g), false, [], []) : ExtOut) else algG g

theorem injI_polyTime {alg2 : EvalQTMTInst → TransOut}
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
theorem noFailAlg_polyTime {C : ℕ} (hC : lcC1 ≤ C) {alg2 : EvalQTMTInst → TransOut}
    (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
    {g2s : CallSt × EvalQTMTInst → TransOut}
    (hg2s : ComputableInPolyTime g2s (encPair encCallSt EvalQTMTInst.enc) QTMTInst.encOut)
    {c₀ c₁ c₂ : CallSt → List (List FVec)}
    (h₀ : ComputableInPolyTime c₀ encCallSt (encList (encList QTMTInst.encFVec)))
    (h₁ : ComputableInPolyTime c₁ encCallSt (encList (encList QTMTInst.encFVec)))
    (h₂ : ComputableInPolyTime c₂ encCallSt (encList (encList QTMTInst.encFVec)))
    {algG : CallSt → ExtOut} (hG : ComputableInPolyTime algG encCallSt encExtOut) :
    ComputableInPolyTime (noFailAlg alg2 g2s c₀ c₁ c₂ algG C) encCallSt encExtOut := by
  have hq : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp : ∀ i, ComputableInPolyTime (fun g : CallSt => pairB C g.1 i) encCallSt encBool :=
    fun i => (GroupIso.W17Bal.pairBal_polyTime hC i).comp hq
  have hx : ComputableInPolyTime (fun g : CallSt => (g.1, g.1.x)) encCallSt
      GroupIso.W17Bal.encIT := hq.prod (GroupIso.W9Deep.qx_polyTime.comp hq)
  have hsel : ∀ i, ComputableInPolyTime (fun g : CallSt => selB C g.1 i) encCallSt encBool := by
    intro i
    have hin := (GroupIso.W18Paired.inOmP_polyTime hC i).comp hx
    simp only [Function.comp_def] at hin
    have := hp i
    unfold selB
    polytime
  have hall : ComputableInPolyTime (fun g : CallSt => allPB C g.1) encCallSt encBool := by
    have := hp 0
    have := hp 1
    have := hp 2
    unfold allPB
    polytime
  have hsd : ComputableInPolyTime (sdAlt alg2 g2s c₀ c₁ c₂ C) encCallSt encAlt := by
    unfold sdAlt
    exact ComputableInPolyTime.ite (hsel 0) (injI_polyTime halg2 hg2s h₀ 0)
      (ComputableInPolyTime.ite (hsel 1) (injI_polyTime halg2 hg2s h₁ 1)
        (injI_polyTime halg2 hg2s h₂ 2))
  have hR : ComputableInPolyTime (fun _ : CallSt => ((false, [], []) : Bool × FVec × FVec))
      encCallSt (encPair encBool (encPair QTMTInst.encFVec QTMTInst.encFVec)) := const _
  have hs : ComputableInPolyTime (fun o : AltOut => some o) encAlt (encOption encAlt) := by
    polytime
  have hw : ComputableInPolyTime (fun g : CallSt =>
      ((some (sdAlt alg2 g2s c₀ c₁ c₂ C g), false, [], []) : ExtOut)) encCallSt encExtOut :=
    (hs.comp hsd).prod hR
  unfold noFailAlg
  exact ComputableInPolyTime.ite hall hw hG

/-- **`W19Paired.paired_noFail`** (`tensor:affine-reduction`): proved from
`W20PNoFail.paired_noFail_gl` (proved, with the bad-tuple family `W21PGL.gl_bad`; with
the proved field-value maps `W20PNoFail.sd_field_sys` and admissible marks
`W20PNoFail.sd_marks`). -/
theorem paired_noFail_proof : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algV : CallSt → ExtOut,
    ComputableInPolyTime algV encCallSt encExtOut ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → manyB C (tCall C f).1 = true →
      inOmM C (tCall C f).1 (tCall C f).1.x = false →
      inOmM C (tCall C f).1 (tCall C f).1.y = false →
      tupM C (tCall C f).1 (tCall C f).1.x = tupM C (tCall C f).1 (tCall C f).1.y →
      kerB C (tCall C f).1 0 = false → kerB C (tCall C f).1 1 = false →
      kerB C (tCall C f).1 2 = false →
      tupM C (tCall C f).1 (tCall C f).1.x = false →
      ExtOK R C f (algV (tCall C f)) := by
  obtain ⟨CC, hCands⟩ := sd_cands
  obtain ⟨CG, hG⟩ := paired_noFail_gl
  obtain ⟨C₀, h2⟩ := GroupIso.Deg2.transport_degree_two_evaluation 2 0 0
  obtain ⟨alg2, h2p, h2s⟩ := h2 C₀ le_rfl
  obtain ⟨CS, hS2⟩ := GroupIso.ThreeTensor.TTI2.step_G2_solve 1 0
  refine ⟨max lcC1 (max CC (max CG CS)), fun C hC => ?_⟩
  have hC1 : lcC1 ≤ C := le_trans (le_max_left _ _) hC
  have hCC : CC ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hCG : CG ≤ C :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hC
  have hCS : CS ≤ C :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hC
  obtain ⟨c₀, hc₀p, hc₀⟩ := hCands C hCC 0 (by norm_num)
  obtain ⟨c₁, hc₁p, hc₁⟩ := hCands C hCC 1 (by norm_num)
  obtain ⟨c₂, hc₂p, hc₂⟩ := hCands C hCC 2 (by norm_num)
  obtain ⟨algG, hGp, hGs⟩ := hG C hCG
  obtain ⟨g2s, hg2p, hg2s⟩ := hS2 C hCS
  refine ⟨noFailAlg alg2 g2s c₀ c₁ c₂ algG C, noFailAlg_polyTime hC1 h2p hg2p hc₀p hc₁p hc₂p hGp,
    fun R f hf hz hx h1 hm hox hoy hte hk0 hk1 hk2 htx => ?_⟩
  have hty : tupM C (tCall C f).1 (tCall C f).1.y = false := hte ▸ htx
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  by_cases hall : allPB C (tCall C f).1 = true
  · have e : noFailAlg alg2 g2s c₀ c₁ c₂ algG C (tCall C f) =
        ((some (sdAlt alg2 g2s c₀ c₁ c₂ C (tCall C f)), false, [], []) : ExtOut) := by
      simp [noFailAlg, hall]
    rw [e]
    refine GroupIso.W18Bal.altExt_ok ?_
    -- the complete answer at the orientation `i`
    have key : ∀ i (hi : i < 3) (c : CallSt → List (List FVec)),
        (∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
          zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
          exitIB C (tCall C f).1 = false → allPB C (tCall C f).1 = true →
          tupM C (tCall C f).1 (tCall C f).1.x = false →
          tupM C (tCall C f).1 (tCall C f).1.y = false →
          inOmP C (tCall C f).1 i (tCall C f).1.x = false → kerB C (tCall C f).1 i = false →
          ∀ (_ : Fact (pOf (tCall C f)).Prime)
            (ρ : (i : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d i))
              (Fin ((tCall C f).1.d i)) (ZMod (pOf (tCall C f)))),
            (tCall C f).1.RepOK (decFp (pOf (tCall C f))) ρ →
            ∀ σ ∈ GroupIso.Deg2.Alg.tr (tCall C f) (tCall C f).1.m, ∀ h : (tCall C f).1.H,
              h.1 = σ → ∃ c' ∈ c (tCall C f), ∀ t : Fin ((tCall C f).1.d i),
                (ρ i h)⁻¹ᵀ *ᵥ Pi.single t 1 =
                  decVec (decFp (pOf (tCall C f))) ((tCall C f).1.d i) (c'.getD t [])) →
        inOmP C (tCall C f).1 i (tCall C f).1.x = false → kerB C (tCall C f).1 i = false →
        AltOK R (tCall C f) (injI alg2 g2s c i (tCall C f)) ∧
          ((injI alg2 g2s c i (tCall C f)).1 = none →
            G7Charge C (tCall C f) (locOf (tCall C f) (injI alg2 g2s c i (tCall C f)).2)) := by
      intro i hi c hc hin hki
      exact injI_ok h2s hg2s hg hi (GroupIso.W13G7.pos_of_not_zeroN hf.inv hf.nz hi)
        (hc R f hf hz hx h1 hall htx hty hin hki)
    -- the first selected orientation
    have hox' := hox
    simp only [inOmM, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
      Bool.not_false] at hox'
    unfold sdAlt
    by_cases hs0 : selB C (tCall C f).1 0 = true
    · rw [ite_eq_left hs0]
      simp only [selB, Bool.and_eq_true, Bool.not_eq_true'] at hs0
      exact key 0 (by norm_num) c₀ hc₀ hs0.2 hk0
    · rw [ite_eq_right hs0]
      by_cases hs1 : selB C (tCall C f).1 1 = true
      · rw [ite_eq_left hs1]
        simp only [selB, Bool.and_eq_true, Bool.not_eq_true'] at hs1
        exact key 1 (by norm_num) c₁ hc₁ hs1.2 hk1
      · rw [ite_eq_right hs1]
        have hs2 : inOmP C (tCall C f).1 2 (tCall C f).1.x = false := by
          simp only [selB, Bool.and_eq_true, Bool.not_eq_true', not_and,
            Bool.not_eq_false] at hs0 hs1
          simp only [allPB, Bool.and_eq_true] at hall
          have h0 := hs0 hall.1.1
          have h1' := hs1 hall.1.2
          rcases hox' with (h | h) | h
          · rw [hall.1.1, h0] at h; simp at h
          · rw [hall.1.2, h1'] at h; simp at h
          · rw [hall.2] at h; simpa using h
        exact key 2 (by norm_num) c₂ hc₂ hs2 hk2
  · have e : noFailAlg alg2 g2s c₀ c₁ c₂ algG C (tCall C f) = algG (tCall C f) := by
      simp [noFailAlg, hall]
    rw [e]
    exact hGs R f hf hz hx h1 hm hox hoy hte hk0 hk1 hk2 htx (by simpa using hall)

end GroupIso.W20PNoFail
