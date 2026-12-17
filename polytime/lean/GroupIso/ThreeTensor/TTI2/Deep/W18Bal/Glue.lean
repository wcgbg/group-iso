import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.Subs
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.ZPoly

/-!
# The balanced one-pair pattern: the dispatch of the bad-tuple family and the field values

The balanced one-pair pattern of `tensor:affine-reduction` on the inputs
outside the explicitly tested domain with the same result of the tuple tests, from algorithms
`algB` for the bad-tuple family and `algI` for the injective field-value maps
(`TTI2/Deep/W18Bal/Subs.lean`):

* `valsI algB algI fr C i g`: for the unpaired argument `i`, the bad-tuple family `algB` when the source
  has a failing triple (`tensor:affine-reduction`); otherwise, when every mark of the source with a
  scalar is zero, `algI` if the same holds for the target and emptiness if not (`tensor:g7-field-value-exits`, a dimension mismatch of the kernels); and otherwise the kernel case
  `W18Bal.kerOut` (`tensor:g7-field-value-exits`);
* `valsWith algB algI fr C`: `valsI` for the unpaired argument (the unique `i` with `B_i ≠ 0`);
* `valsWith_polyTime`: it is polynomial-time when `algB`, `algI` and the algorithm `fr` of
  `transport:frames` are;
* `valsWith_ok`: it meets `W16Pair.ExtOK` when `algB` and `algI` meet the specifications of
  `W18Bal.bal_bad` and `W18Bal.bal_inj` (`TTI2/Deep/W18Bal/Subs.lean`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Bal

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W17Bal
open GroupIso.Deg2 (FramesInst)
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (lcC1 tCall qx_polyTime)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W14G7P (AltOut encAlt AltOK G7Charge)
open GroupIso.W16Pair (ExtOut encExtOut ExtOK pairB balB)

/-- **The dispatch for the unpaired argument `i`.** -/
noncomputable def valsI (algB algI : CallSt → AltOut) (fr : FramesInst → TransOut) (C i : ℕ)
    (g : CallSt) : ExtOut :=
  if tupB C g.1 i g.1.x then (some (algB g), false, [], [])
  else if z0 C g.1 i g.1.x then
    (if z0 C g.1 i g.1.y then (some (algI g), false, [], []) else emptyExt)
  else kerOut fr C i g

/-- **The bad-tuple family and the field values** for the unpaired argument (`tensor:affine-reduction`). -/
noncomputable def valsWith (algB algI : CallSt → AltOut) (fr : FramesInst → TransOut) (C : ℕ)
    (g : CallSt) : ExtOut :=
  if pairB C g.1 0 then valsI algB algI fr C 0 g
  else if pairB C g.1 1 then valsI algB algI fr C 1 g else valsI algB algI fr C 2 g

/-- In the one-pair pattern with unpaired argument `i`, `valsWith` is `valsI` for `i`. -/
theorem valsWith_eq {algB algI : CallSt → AltOut} {fr : FramesInst → TransOut} {C : ℕ} {g : CallSt} {i : ℕ} (hi : i < 3)
    (hpi : pairB C g.1 i = true) (hpo : ∀ i' < 3, i' ≠ i → pairB C g.1 i' = false) :
    valsWith algB algI fr C g = valsI algB algI fr C i g := by
  interval_cases i
  · simp [valsWith, hpi]
  · simp [valsWith, hpi, hpo 0 (by norm_num) (by norm_num)]
  · simp [valsWith, hpo 0 (by norm_num) (by norm_num), hpo 1 (by norm_num) (by norm_num)]

/-- **`valsWith` is computed in polynomial time** when `algB` and `algI` are. -/
theorem valsWith_polyTime {C : ℕ} (hC : lcC1 ≤ C) {algB algI : CallSt → AltOut}
    (hB : ComputableInPolyTime algB encCallSt encAlt)
    (hI : ComputableInPolyTime algI encCallSt encAlt) {fr : FramesInst → TransOut}
    (hfr : ComputableInPolyTime fr FramesInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (valsWith algB algI fr C) encCallSt encExtOut := by
  have hq : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp : ∀ i, ComputableInPolyTime (fun g : CallSt => pairB C g.1 i) encCallSt encBool :=
    fun i => (pairBal_polyTime hC i).comp hq
  have hx : ComputableInPolyTime (fun g : CallSt => (g.1, g.1.x)) encCallSt encIT :=
    hq.prod (qx_polyTime.comp hq)
  have hy : ComputableInPolyTime (fun g : CallSt => (g.1, g.1.y)) encCallSt encIT :=
    hq.prod (GroupIso.W15Alt.qy_polyTime.comp hq)
  have hR : ComputableInPolyTime (fun _ : CallSt => ((false, [], []) : Bool × FVec × FVec))
      encCallSt (encPair encBool (encPair QTMTInst.encFVec QTMTInst.encFVec)) := const _
  have hwrap : ∀ alg : CallSt → AltOut, ComputableInPolyTime alg encCallSt encAlt →
      ComputableInPolyTime (fun g : CallSt => ((some (alg g), false, [], []) : ExtOut))
        encCallSt encExtOut := by
    intro alg ha
    have hs : ComputableInPolyTime (fun o : AltOut => some o) encAlt (encOption encAlt) := by
      polytime
    exact (hs.comp ha).prod hR
  have h0 : ComputableInPolyTime (fun _ : CallSt => emptyExt) encCallSt encExtOut := const _
  have hV : ∀ i, ComputableInPolyTime (valsI algB algI fr C i) encCallSt encExtOut := by
    intro i
    have ht := (tupB_polyTime hC i).comp hx
    have hzx := (z0_polyTime hC i).comp hx
    have hzy := (z0_polyTime hC i).comp hy
    unfold valsI
    exact ComputableInPolyTime.ite ht (hwrap algB hB)
      (ComputableInPolyTime.ite hzx (ComputableInPolyTime.ite hzy (hwrap algI hI) h0)
        (kerOut_polyTime hC hfr i))
  unfold valsWith
  exact ComputableInPolyTime.ite (hp 0) (hV 0) (ComputableInPolyTime.ite (hp 1) (hV 1) (hV 2))

variable {R : TRoot} {C : ℕ} {f : CallSt}

/-- An outcome of `AltOut` that is correct with its charge meets `W16Pair.ExtOK`. -/
theorem altExt_ok {o : AltOut} (ho : AltOK R (tCall C f) o ∧
      (o.1 = none → G7Charge C (tCall C f) (locOf (tCall C f) o.2))) :
    ExtOK R C f ((some o, false, [], []) : ExtOut) := by
  refine ⟨fun o' h => ?_, fun h => by simp at h⟩
  simp only [Option.some.injEq] at h
  subst h
  exact ho

/-- **The zero test of the unpaired argument gives `zeroP`.** -/
theorem zeroP_of (hC : lcC1 ≤ C) (hf : G7Hyp R C f) {i : ℕ} (hi : i < 3)
    (hpo : ∀ i' < 3, i' ≠ i → pairB C (tCall C f).1 i' = false) {t : FVec}
    (hz : z0 C (tCall C f).1 i t = true) : zeroP C (tCall C f) t := by
  intro i' hi' hpi' _ ρ hρ
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have hirr : ∀ k < 3, IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  have hii : i' = i := by
    by_contra hne
    have := hpo i' hi' hne
    rw [hpi'] at this
    exact absurd this (by decide)
  subst hii
  have hS := setting_g hg hC hρ hirr (irrOn_g hC hf hρ) hpi'
  exact (z0_iff hg hC hρ hi' hirr hS t).1 hz

/-- **The bad-tuple family and the field values are correct** (`tensor:affine-reduction`): on the
comparison of Step G7 in the balanced one-pair pattern, with the source outside the explicitly
tested domain and the same result of the tuple tests for the source and the target, `valsWith`
meets `W16Pair.ExtOK` if `algB` is correct with its charge when both tensors have a failing triple
and `algI` is when neither has one and both have injective field-value maps (`zeroP`). -/
theorem valsWith_ok (hC : lcC1 ≤ C) {algB algI : CallSt → AltOut} {C₀ : ℕ}
    {fr : FramesInst → TransOut} (hfr : ∀ J : FramesInst, J.Valid 2 0 0 1 C₀ → J.Spec (fr J))
    (hf : G7Hyp R C f)
    (hb : balB C (tCall C f).1 = true) (hox : inOmA C (tCall C f).1 (tCall C f).1.x = false)
    (hte : tupA C (tCall C f).1 (tCall C f).1.x = tupA C (tCall C f).1 (tCall C f).1.y)
    (hB : tupA C (tCall C f).1 (tCall C f).1.x = true →
      tupA C (tCall C f).1 (tCall C f).1.y = true →
      AltOK R (tCall C f) (algB (tCall C f)) ∧
        ((algB (tCall C f)).1 = none →
          G7Charge C (tCall C f) (locOf (tCall C f) (algB (tCall C f)).2)))
    (hI : tupA C (tCall C f).1 (tCall C f).1.x = false →
      tupA C (tCall C f).1 (tCall C f).1.y = false →
      zeroP C (tCall C f) (tCall C f).1.x → zeroP C (tCall C f) (tCall C f).1.y →
      AltOK R (tCall C f) (algI (tCall C f)) ∧
        ((algI (tCall C f)).1 = none →
          G7Charge C (tCall C f) (locOf (tCall C f) (algI (tCall C f)).2))) :
    ExtOK R C f (valsWith algB algI fr C (tCall C f)) := by
  obtain ⟨i, hi, hpi, hpo, hin, -⟩ := balB_unique hb
  have htA : ∀ t, tupA C (tCall C f).1 t = tupB C (tCall C f).1 i t := tupA_eq hi hpi hpo
  rw [valsWith_eq hi hpi hpo]
  unfold valsI
  by_cases htx : tupB C (tCall C f).1 i (tCall C f).1.x = true
  · rw [ite_eq_left htx]
    exact altExt_ok (hB (by rw [htA]; exact htx) (by rw [← hte, htA]; exact htx))
  · rw [ite_eq_right htx]
    have htx' : tupB C (tCall C f).1 i (tCall C f).1.x = false := by simpa using htx
    by_cases hzx : z0 C (tCall C f).1 i (tCall C f).1.x = true
    · rw [ite_eq_left hzx]
      by_cases hzy : z0 C (tCall C f).1 i (tCall C f).1.y = true
      · rw [ite_eq_left hzy]
        exact altExt_ok (hI (by rw [htA]; exact htx') (by rw [← hte, htA]; exact htx')
          (zeroP_of hC hf hi hpo hzx) (zeroP_of hC hf hi hpo hzy))
      · rw [ite_eq_right hzy]
        exact zEmpty_ok hC hf hi hpi hpo hzx (by simpa using hzy)
    · rw [ite_eq_right hzx]
      exact kerOut_ok hfr hC hf hi hpi hpo (by rw [← hin]; exact hox) htx'
        (by simpa using hzx)

end GroupIso.W18Bal
