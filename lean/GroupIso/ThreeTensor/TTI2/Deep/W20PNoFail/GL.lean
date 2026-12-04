import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.Glue

/-!
# The mixed general-linear pattern without a failing triple in the Lean tuple test

`paired_noFail_gl`, moved unchanged from `TTI2/Deep/W20PNoFail/Steps.lean` (its proof uses
`TTI2/Deep/W20PNoFail/Marks.lean`, which imports `Steps.lean`), and proved from the marks `(x, φ)`
of the mixed general-linear pattern (`tensor:mixed-general-linear-pattern`) in `TTI2/Deep/W21PGL/`, with the
bad-tuple family `W21PGL.gl_bad` (`tensor:affine-reduction`), now proved.
-/

namespace GroupIso.W20PNoFail

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL tCall zeroC lcC1)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W14G7P (AltOK G7Charge)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (ExtOut encExtOut ExtOK manyB pairB)
open GroupIso.W18Paired (tupM inOmM inOmP kerB)

/-- **The mixed general-linear pattern without a failing triple in the Lean tuple test**
(`tensor:affine-reduction` for the mixed general-linear pattern
of `tensor:pairing-coordinate-formulas`(ii), with the marks `(x, φ)`, `x ≠ 0`,
`φ(x) = 1`, and `P_{x,φ} = I - x ⊗ φ` of `tensor:mixed-general-linear-pattern`, `tensor:compatible-field-quotients`, `tensor:g7-field-value-exits`, and, when a tuple of these marks fails,
`tensor:field-quotient-alternative` and `tensor:g7-centralizer-progress`).

This is `W19Paired.paired_noFail` restricted to the inputs where not all three pairs are paired
(`allPB = false`; with `manyB` exactly two pairs are paired), so it is true whenever
`paired_noFail` is. In this pattern no mark of `W18Paired.Adm` with a nonzero vector is admissible
(the projection kernel `U_v` is zero, while `X_v` is proper; only marks such as the zero mark,
`W20PNoFail.adm_zero`, are admissible), so the old Lean tuple test `W18Paired.tupM` always
passes and
the paper's own tuple test with the marks `(x, φ)` is run inside the algorithm.

Moved unchanged from `TTI2/Deep/W20PNoFail/Steps.lean`. Proved (`TTI2/Deep/W21PGL/`): the
algorithm `W21PGL.glAlg` runs the projected tuple test of the marks `(x, φ)` (`W21PGL.tupMG`,
the marks `v = (ξ, u, ψ)` of `TTI2/Deep/W21PGL/GMath.lean`, `tensor:affine-reduction`); if exactly one
tensor has a failing triple it returns emptiness (`W21PGL.tupMGEmpty_ok`, `tensor:affine-reduction`);
if both have one, the bad-tuple family `W21PGL.gl_bad` (`tensor:affine-reduction`, proved:
`W21PGL.badMG`, `W21PGL.badIG_ok`, with the observation module of `TTI2/Deep/W21PGL/BCoord.lean`,
the candidate cosets `W21PGL.cosG` and the progress `W21PGL.natSmall_ofG`); otherwise, at the first
orientation `i` with `B_i ≠ 0` at which some mark of the source has no scalar in the sense of the
explicitly tested domain (`W21PGL.selG`, which reuses the domain test `W18Paired.inOmP`), the
compatible field-value maps of these marks (`W21PGL.fsG_spec`, `tensor:putting-field-values-one-field`, `tensor:removing-pairing-terms-from-marked-contractions`) are injective modulo `𝕂` (the marks with a scalar are their kernel,
`W21PGL.lam_of_good2`, `W21PGL.good2_of_lam`, and span zero since the source lies outside the
domain and `kerB = false`), and the candidate actions of `W21PGL.gl_cands` give the complete answer
of `W18Bal.injI` (the second case of `tensor:g7-field-value-exits`). -/
theorem paired_noFail_gl : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algG : CallSt → ExtOut,
    ComputableInPolyTime algG encCallSt encExtOut ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → manyB C (tCall C f).1 = true →
      inOmM C (tCall C f).1 (tCall C f).1.x = false →
      inOmM C (tCall C f).1 (tCall C f).1.y = false →
      tupM C (tCall C f).1 (tCall C f).1.x = tupM C (tCall C f).1 (tCall C f).1.y →
      kerB C (tCall C f).1 0 = false → kerB C (tCall C f).1 1 = false →
      kerB C (tCall C f).1 2 = false →
      tupM C (tCall C f).1 (tCall C f).1.x = false →
      allPB C (tCall C f).1 = false →
      ExtOK R C f (algG (tCall C f)) := by
  obtain ⟨CB, hB⟩ := GroupIso.W21PGL.gl_bad
  obtain ⟨C₀, h2⟩ := GroupIso.Deg2.transport_degree_two_evaluation 2 0 0
  obtain ⟨alg2, h2p, h2s⟩ := h2 C₀ le_rfl
  obtain ⟨CS, hS2⟩ := GroupIso.ThreeTensor.TTI2.step_G2_solve 1 0
  refine ⟨max lcC1 (max CB CS), fun C hC => ?_⟩
  have hC1 : lcC1 ≤ C := le_trans (le_max_left _ _) hC
  have hCB : CB ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hCS : CS ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  obtain ⟨c₀, hc₀p, hc₀⟩ := GroupIso.W21PGL.gl_cands C hC1 0 (by norm_num)
  obtain ⟨c₁, hc₁p, hc₁⟩ := GroupIso.W21PGL.gl_cands C hC1 1 (by norm_num)
  obtain ⟨c₂, hc₂p, hc₂⟩ := GroupIso.W21PGL.gl_cands C hC1 2 (by norm_num)
  obtain ⟨algB, hBp, hBs⟩ := hB C hCB
  obtain ⟨g2s, hg2p, hg2s⟩ := hS2 C hCS
  refine ⟨GroupIso.W21PGL.glAlg alg2 g2s c₀ c₁ c₂ algB C,
    GroupIso.W21PGL.glAlg_polyTime hC1 h2p hg2p hc₀p hc₁p hc₂p hBp,
    fun R f hf hz hx h1 hm hox _ _ hk0 hk1 hk2 _ hall => ?_⟩
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  by_cases heq : GroupIso.W21PGL.tupMG C (tCall C f).1 (tCall C f).1.x =
    GroupIso.W21PGL.tupMG C (tCall C f).1 (tCall C f).1.y
  · by_cases htx : GroupIso.W21PGL.tupMG C (tCall C f).1 (tCall C f).1.x = true
    · -- both tensors have a failing triple: the bad-tuple family
      have e : GroupIso.W21PGL.glAlg alg2 g2s c₀ c₁ c₂ algB C (tCall C f) =
          ((some (algB (tCall C f)), false, [], []) : ExtOut) := by
        have hb : (GroupIso.W21PGL.tupMG C (tCall C f).1 (tCall C f).1.x ==
            GroupIso.W21PGL.tupMG C (tCall C f).1 (tCall C f).1.y) = true := by
          rw [heq]; exact beq_self_eq_true _
        rw [GroupIso.W21PGL.glAlg, ite_eq_left hb, ite_eq_left htx]
      rw [e]
      exact GroupIso.W18Bal.altExt_ok (hBs R f hf hz hx h1 hm hall htx (heq ▸ htx))
    · -- no failing triple: the complete answer
      have htx' : GroupIso.W21PGL.tupMG C (tCall C f).1 (tCall C f).1.x = false := by
        simpa using htx
      have hty' : GroupIso.W21PGL.tupMG C (tCall C f).1 (tCall C f).1.y = false := heq ▸ htx'
      have e : GroupIso.W21PGL.glAlg alg2 g2s c₀ c₁ c₂ algB C (tCall C f) =
          ((some (GroupIso.W21PGL.glAlt alg2 g2s c₀ c₁ c₂ C (tCall C f)), false, [], []) :
            ExtOut) := by
        have hb : (GroupIso.W21PGL.tupMG C (tCall C f).1 (tCall C f).1.x ==
            GroupIso.W21PGL.tupMG C (tCall C f).1 (tCall C f).1.y) = true := by
          rw [heq]; exact beq_self_eq_true _
        rw [GroupIso.W21PGL.glAlg, ite_eq_left hb, ite_eq_right htx]
      rw [e]
      refine GroupIso.W18Bal.altExt_ok ?_
      have key : ∀ i (hi : i < 3) (c : CallSt → List (List FVec)),
          (∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
            pairB C (tCall C f).1 i = true →
            pairB C (tCall C f).1 (othJ i) ≠ pairB C (tCall C f).1 (othL i) →
            GroupIso.W21PGL.tupPG C (tCall C f).1 i (GroupIso.W21PGL.oG C (tCall C f).1 i)
              (tCall C f).1.x = false →
            GroupIso.W21PGL.tupPG C (tCall C f).1 i (GroupIso.W21PGL.oG C (tCall C f).1 i)
              (tCall C f).1.y = false →
            inOmP C (tCall C f).1 i (tCall C f).1.x = false → kerB C (tCall C f).1 i = false →
            ∀ (_ : Fact (pOf (tCall C f)).Prime)
              (ρ : (i : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d i))
                (Fin ((tCall C f).1.d i)) (ZMod (pOf (tCall C f)))),
              (tCall C f).1.RepOK (decFp (pOf (tCall C f))) ρ →
              ∀ σ ∈ GroupIso.Deg2.Alg.tr (tCall C f) (tCall C f).1.m, ∀ h : (tCall C f).1.H,
                h.1 = σ → ∃ c' ∈ c (tCall C f), ∀ t : Fin ((tCall C f).1.d i),
                  (ρ i h)⁻¹ᵀ *ᵥ Pi.single t 1 =
                    decVec (decFp (pOf (tCall C f))) ((tCall C f).1.d i) (c'.getD t [])) →
          pairB C (tCall C f).1 i = true →
          inOmP C (tCall C f).1 i (tCall C f).1.x = false → kerB C (tCall C f).1 i = false →
          AltOK R (tCall C f) (GroupIso.W18Bal.injI alg2 g2s c i (tCall C f)) ∧
            ((GroupIso.W18Bal.injI alg2 g2s c i (tCall C f)).1 = none →
              G7Charge C (tCall C f)
                (locOf (tCall C f) (GroupIso.W18Bal.injI alg2 g2s c i (tCall C f)).2)) := by
        intro i hi c hc hpi hin hki
        exact GroupIso.W18Bal.injI_ok h2s hg2s hg hi
          (GroupIso.W13G7.pos_of_not_zeroN hf.inv hf.nz hi)
          (hc R f hf hpi (GroupIso.W21PGL.exactly_one hm hall hi hpi)
            (GroupIso.W21PGL.tupPG_false htx' hi hpi) (GroupIso.W21PGL.tupPG_false hty' hi hpi)
            hin hki)
      have hox' := hox
      simp only [inOmM, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
        Bool.not_false] at hox'
      unfold GroupIso.W21PGL.glAlt
      by_cases hs0 : GroupIso.W21PGL.selG C (tCall C f).1 0 = true
      · rw [ite_eq_left hs0]
        simp only [GroupIso.W21PGL.selG, Bool.and_eq_true, Bool.not_eq_true'] at hs0
        exact key 0 (by norm_num) c₀ hc₀ hs0.1 hs0.2 hk0
      · rw [ite_eq_right hs0]
        by_cases hs1 : GroupIso.W21PGL.selG C (tCall C f).1 1 = true
        · rw [ite_eq_left hs1]
          simp only [GroupIso.W21PGL.selG, Bool.and_eq_true, Bool.not_eq_true'] at hs1
          exact key 1 (by norm_num) c₁ hc₁ hs1.1 hs1.2 hk1
        · rw [ite_eq_right hs1]
          simp only [GroupIso.W21PGL.selG, Bool.and_eq_true, Bool.not_eq_true', not_and,
            Bool.not_eq_false] at hs0 hs1
          have hs2 : pairB C (tCall C f).1 2 = true ∧
              inOmP C (tCall C f).1 2 (tCall C f).1.x = false := by
            rcases hox' with (h | h) | h
            · exact absurd (hs0 h.1) (by rw [h.2]; decide)
            · exact absurd (hs1 h.1) (by rw [h.2]; decide)
            · exact h
          exact key 2 (by norm_num) c₂ hc₂ hs2.1 hs2.2 hk2
  · -- exactly one tensor has a failing triple: emptiness
    have e : GroupIso.W21PGL.glAlg alg2 g2s c₀ c₁ c₂ algB C (tCall C f) =
        GroupIso.W17Bal.emptyExt := by
      simp [GroupIso.W21PGL.glAlg, heq]
    rw [e]
    exact GroupIso.W21PGL.tupMGEmpty_ok hC1 hf heq

end GroupIso.W20PNoFail
