import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.BadOk
import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.Poly
import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.Main

/-!
# The patterns with at least two pairs: the bad-tuple family and the remaining inputs

The split of `W18Paired.paired_core` (`TTI2/Deep/W18Paired/Core.lean`, the inputs of the self-dual
and mixed general-linear patterns of `tensor:affine-reduction` outside the explicitly tested
domain, with equal projected tuple tests and no exit of the marks with a scalar) by the projected
tuple test of the source (`tensor:affine-reduction`: "test every tuple of at most three marks for each
tensor"):

* `paired_bad`: when the source (hence the target) has a failing triple, the bad-tuple family
  (`tensor:affine-reduction`); proved (`W19Paired.badM`, `W19Paired.badI_ok`, with the progress
  `W19Paired.paired_natSmall`, proved by `W20PNat.natSmall_ofP`);
* `paired_noFail`: the inputs with no failing triple in the Lean test (`tensor:affine-reduction`);
  proved (`W20PNoFail.paired_noFail_proof`, `TTI2/Deep/W20PNoFail/`): the mixed general-linear
  pattern is `W20PNoFail.paired_noFail_gl`, proved with the paper's marks `(x, φ)` in
  `TTI2/Deep/W21PGL/` (including their bad-tuple family `W21PGL.gl_bad`), and the self-dual
  pattern uses the compatible field-value maps of the projected operators
  `W20PNoFail.sd_field_sys`;
* `pairedCore`, `pairedCore_polyTime`, `pairedCore_ok`: the dispatch, its polynomial time and its
  correctness.
-/

namespace GroupIso.W19Paired

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W17Bal (encIT)
open GroupIso.W18Paired (tupM inOmM kerB tupM_polyTime)
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.W9Deep (lcC1 tCall zeroC qx_polyTime)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W14G7P (AltOut encAlt AltOK G7Charge)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (ExtOut encExtOut ExtOK manyB)

/-- **The bad-tuple family of the patterns with at least two pairs** (`tensor:affine-reduction` for
the self-dual and mixed general-linear patterns, with the projected operators of
`tensor:projected-pairing-contractions`, `tensor:field-quotient-alternative` and
`tensor:g7-centralizer-progress`; the charge, `tensor:affine-reduction`, `tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algB` such that, for every root parameter `R` and every call `f` on which Step G7 runs,
at the comparison `g = W9Deep.tCall C f`, under the hypotheses of `W18Paired.paired_core` (at least
two paired pairs, after the direct tests, source and target outside the explicitly tested domain,
equal projected tuple tests, no exit of the marks with a scalar), if the source has a failing
triple of admissible marks in some orientation with `B_i ≠ 0` (`tupM = true`), then `algB g` is a
correct outcome (`W14G7P.AltOK`) with the charge of the paper (`W14G7P.G7Charge`, a bad-tuple
family `W14G7P.TupleCharge`).

In the paper (`tensor:affine-reduction`): fix a failing source tuple; compute its mark transporter
`r H_0`; for each target tuple compare the observations `ε(x) = (D_{v} + 𝕂 P_v)_v` and
`ε(α_{r^{-1}}(y))` under `H_0` by the degree-2 algorithm; the nonempty answers `u K` give the
candidate cosets `r u K`, at most `p^{6s}` of them (`s` the common dimension of the three paired
arguments), and every new large natural constituent of the operator argument `V_j` in a child
has dimension at most `63/64` of `dim V_j`.

Proved: the algorithm is `W19Paired.badM` (the first orientation with a failing source triple, the
first listed failing triple `W19Paired.failP`, and for each listed candidate image triple the union
over the scalar triples `cs ∈ 𝕂³` of the exact degree-2 comparisons `W19Paired.evalP`, by
`transport:degree-two-evaluation` and `transport:union`); its correctness and the count are
`W19Paired.badI_ok`, and the progress of the children is `W19Paired.paired_natSmall` (proved by
`W20PNat.natSmall_ofP`). Deviation (equivalent): instead of the mark transporter followed by
the comparison modulo `𝕂 P_v` under `H_0` (the relations `𝕂 P_v N₀` depend on the marks, so they
are not invariant under `H`), one exact comparison of the marks and of the observations shifted by
`c P_v N₀` is made in `H` for each scalar triple, and the answers for one image are combined by
`transport:union`; the union is the same coset. -/
theorem paired_bad : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algB : CallSt → AltOut,
    ComputableInPolyTime algB encCallSt encAlt ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → manyB C (tCall C f).1 = true →
      inOmM C (tCall C f).1 (tCall C f).1.x = false →
      inOmM C (tCall C f).1 (tCall C f).1.y = false →
      tupM C (tCall C f).1 (tCall C f).1.x = tupM C (tCall C f).1 (tCall C f).1.y →
      kerB C (tCall C f).1 0 = false → kerB C (tCall C f).1 1 = false →
      kerB C (tCall C f).1 2 = false →
      tupM C (tCall C f).1 (tCall C f).1.x = true →
      AltOK R (tCall C f) (algB (tCall C f)) ∧
        ((algB (tCall C f)).1 = none →
          G7Charge C (tCall C f) (locOf (tCall C f) (algB (tCall C f)).2)) := by
  obtain ⟨CN, hN⟩ := paired_natSmall
  obtain ⟨C₀, h2⟩ := GroupIso.Deg2.transport_degree_two_evaluation 2 0 0
  obtain ⟨alg2, h2p, h2s⟩ := h2 C₀ le_rfl
  refine ⟨max lcC1 CN, fun C hC => ?_⟩
  have hC1 : lcC1 ≤ C := le_trans (le_max_left _ _) hC
  have hCN : CN ≤ C := le_trans (le_max_right _ _) hC
  refine ⟨badM alg2 C, badM_polyTime hC1 h2p,
    fun R f hf hz hx h1 hm hox hoy hte hk0 hk1 hk2 htx => ?_⟩
  obtain ⟨i, hi, hpi, htp, he⟩ := badM_eq (alg2 := alg2) htx
  rw [he]
  exact badI_ok h2s hC1 hf hm hi hpi htp
    (fun hF ρ hρ S hS X hX gs hgs hgrp u σ hσ hσH =>
      hN C hCN R f hf hz hx h1 hm hox hoy hte hk0 hk1 hk2 htx i hi hpi hF ρ hρ S hS X hX gs hgs
        hgrp u σ hσ hσH)

/-- **The patterns with at least two pairs without a failing triple in the Lean tuple test**
(`tensor:affine-reduction` for the self-dual and mixed general-linear patterns of
`tensor:pairing-coordinate-formulas`(i), (ii) `tensor:pairing-coordinate-formulas`, with `tensor:compatible-field-quotients`, `tensor:projected-pairing-contractions` and its mixed general-linear version
`tensor:mixed-general-linear-pattern`, and `tensor:g7-field-value-exits`, proof of `tensor:g7-field-value-exits`; and, in the mixed
general-linear pattern, also the bad-tuple family of `tensor:affine-reduction` for the paper's marks).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algV` such that, for every root parameter `R` and every call `f` on which Step G7 runs,
at the comparison `g = W9Deep.tCall C f`, under the hypotheses of `W18Paired.paired_core` (at least
two paired pairs, after the direct tests, neither the source nor the target in the explicitly
tested domain `Ω` (`inOmM`), equal projected tuple tests, and no exit of the marks with a scalar:
`kerB = false` for `i = 0, 1, 2`), if no orientation `i` with `B_i ≠ 0` has a failing triple of
admissible Lean marks for the source (`tupM = false`, hence also for the target), then `algV g`
meets `W16Pair.ExtOK`.

This is `W18Paired.paired_core` with the extra hypothesis `tupM = false`; the case `tupM = true`
is `W19Paired.paired_bad`.

Proved (`W20PNoFail.paired_noFail_proof`, `TTI2/Deep/W20PNoFail/Main.lean`):

* in the self-dual pattern (all three pairs paired, `tensor:pairing-coordinate-formulas`) every nonzero mark has
  an admissible Lean mark `(ξ, η)` with `dim U_v ≤ 2 [𝕂 : F_p]` (`W20PNoFail.sd_marks`, the
  paper's marks `(x, E)`, `tensor:removing-pairing-terms-from-marked-contractions`); for the first orientation `i` at which the source
  has a mark without a scalar, the compatible field-value maps of the projected operators
  (`W20PNoFail.sd_field_sys`, proved: `W19FSys.fsGen` on the projected operators of chosen
  admissible marks of the unit vectors) have the marks with a scalar as their kernel
  modulo `𝕂` (`W20PNoFail.lam_of_good2`, `W20PNoFail.good2_of_lam`), so they are injective
  modulo `𝕂` (the span of the marks with a scalar is zero or everything by `kerB = false`, and
  not everything because the source is outside `Ω_i`); every solution satisfies
  `λ_y ∘ h = ε(β') λ_x^{p^e}` modulo `𝕂` (`W20PNoFail.psys_cov`), which lists its action on the
  marks of `V_i` (`W20PNoFail.sd_cands`), and the complete answer is that of `W18Bal.injI` (the
  coset of each candidate action, the trivial evaluation presentation of `V_i` and Step G2,
  combined by `transport:union`, `tensor:g7-field-value-exits`);
* the mixed general-linear pattern (exactly two pairs) is `W20PNoFail.paired_noFail_gl`, proved in
  `TTI2/Deep/W21PGL/`: there no mark with a nonzero vector is admissible in the Lean test
  (`W18Paired.Adm` asks the projection kernel to be `U_v = U_ξ + U_η`, which is zero when only the
  insertions at `j` occur, while `X_v = N₀ (W_ξ ∩ W_η)` is proper; and symmetrically), so the
  paper's own marks `(x, φ)` with `P_{x,φ} = I - x ⊗ φ` (`tensor:mixed-general-linear-pattern`) are used, with
  their own tuple test `W21PGL.tupMG`, its emptiness exit, their bad-tuple family `W21PGL.gl_bad`
  and their compatible field-value maps. -/
theorem paired_noFail : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algV : CallSt → ExtOut,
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
      ExtOK R C f (algV (tCall C f)) :=
  GroupIso.W20PNoFail.paired_noFail_proof

/-! ### The dispatch -/

/-- An outcome of `AltOut` that is correct with its charge meets `W16Pair.ExtOK` (as
`W18Bal.altExt_ok`). -/
theorem altExt_ok' {R : TRoot} {C : ℕ} {f : CallSt} {o : AltOut}
    (ho : AltOK R (tCall C f) o ∧ (o.1 = none → G7Charge C (tCall C f) (locOf (tCall C f) o.2))) :
    ExtOK R C f ((some o, false, [], []) : ExtOut) := by
  refine ⟨fun o' h => ?_, fun h => by simp at h⟩
  simp only [Option.some.injEq] at h
  subst h
  exact ho

/-- **The dispatch by the projected tuple test of the source**: the bad-tuple family `algB` when
the source has a failing triple, and `algV` otherwise. -/
noncomputable def pairedCore (C : ℕ) (algB : CallSt → AltOut) (algV : CallSt → ExtOut)
    (g : CallSt) : ExtOut :=
  if tupM C g.1 g.1.x then (some (algB g), false, [], []) else algV g

theorem pairedCore_polyTime {C : ℕ} (hC : lcC1 ≤ C) {algB : CallSt → AltOut}
    {algV : CallSt → ExtOut} (hB : ComputableInPolyTime algB encCallSt encAlt)
    (hV : ComputableInPolyTime algV encCallSt encExtOut) :
    ComputableInPolyTime (pairedCore C algB algV) encCallSt encExtOut := by
  have hq : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hx : ComputableInPolyTime (fun g : CallSt => (g.1, g.1.x)) encCallSt encIT :=
    hq.prod (qx_polyTime.comp hq)
  have ht := (tupM_polyTime hC).comp hx
  simp only [Function.comp_def] at ht
  have hR : ComputableInPolyTime (fun _ : CallSt => ((false, [], []) : Bool × FVec × FVec))
      encCallSt (encPair encBool (encPair QTMTInst.encFVec QTMTInst.encFVec)) := const _
  have hs : ComputableInPolyTime (fun o : AltOut => some o) encAlt (encOption encAlt) := by
    polytime
  have hw : ComputableInPolyTime (fun g : CallSt => ((some (algB g), false, [], []) : ExtOut))
      encCallSt encExtOut := (hs.comp hB).prod hR
  unfold pairedCore
  exact ComputableInPolyTime.ite ht hw hV

/-- **The dispatch is correct** when `algB` is correct with its charge on the inputs with a
failing source triple and `algV` meets `W16Pair.ExtOK` on the others. -/
theorem pairedCore_ok {R : TRoot} {C : ℕ} {f : CallSt} {algB : CallSt → AltOut}
    {algV : CallSt → ExtOut}
    (hB : tupM C (tCall C f).1 (tCall C f).1.x = true →
      AltOK R (tCall C f) (algB (tCall C f)) ∧
        ((algB (tCall C f)).1 = none →
          G7Charge C (tCall C f) (locOf (tCall C f) (algB (tCall C f)).2)))
    (hV : tupM C (tCall C f).1 (tCall C f).1.x = false → ExtOK R C f (algV (tCall C f))) :
    ExtOK R C f (pairedCore C algB algV (tCall C f)) := by
  unfold pairedCore
  by_cases ht : tupM C (tCall C f).1 (tCall C f).1.x = true
  · rw [ite_eq_left ht]
    exact altExt_ok' (hB ht)
  · rw [ite_eq_right ht]
    exact hV (by simpa using ht)

end GroupIso.W19Paired
