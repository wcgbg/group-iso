import GroupIso.ThreeTensor.TTI2.Deep.G2.PadPres
import GroupIso.ThreeTensor.TTI2.Deep.G2.Center
import GroupIso.ThreeTensor.TTI2.Deep.G2.AltPoly
import GroupIso.ThreeTensor.TTI2.Deep.G2.AltMat
import GroupIso.ThreeTensor.TTI2.Deep.G2.AltPres

/-!
# Step G2 for an argument with an alternating component

Step G2 of Algorithm `tensor:algorithm` (`tensor:G2`) with the case of an alternating
component of `tensor:degree-two-exit`: if the quasisimple component `S_k`
of the image `G_k` of `H` on an argument is alternating, `thm:alternating-dominant-actions`(2)
(through `app:matrix-alternating-realization`) presents `A_k` as an equivariant subquotient of
`R_k = F_p^{s} ⊗ F_p^{m}`, one catalogue module with the `s` summands `F_p e_ν ⊗ F_p^m` permuted
by `H`; the summand stabilizers act through `μ`, of order at most `p^{5 dim A_k}`, the action on
`R_k` is alternating-dominant, `dim R_k ≤ 4 dim A_k / 3`, and the presentation uses `R_k` as an
evaluation argument in place of `A_k`.

* `altTest`: the argument has no permuted decomposition, its local component under
  `thm:large-component` (`W6Deep.locK`) exists and is not classical, and the image has order
  greater than `p^{18 dim V_k}`;
* `outK`: the output of `app:matrix-alternating-realization` (`rzA`) for the image of `H` on
  `V_k` and the lifts of the local component (`realK`, valid by `realK_valid`);
* `altK f k`: the presentation `altInst` of `TTI2/Deep/G2/AltDefs.lean` when the test passes;
  `altp`: the same with `k` as input; `altp_polyTime`: polynomial time (`altInst_polyTime`);
* `altTest_of`: on an irreducible argument without permuted decomposition whose local component
  exists and is not classical, with an image of order greater than `p^{18 dim V_k}`, the test
  passes, so `altK` returns a presentation;
* `alt_sound`: the presentation is a degree-2 presentation with evaluation arguments (from
  `altInst_pres`, `TTI2/Deep/G2/AltPres.lean`);
* `alt_pres`: the combination used by `TTI2/Deep/G2/Final.lean`.
-/

namespace GroupIso.W11DeepG2

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2 (TInv ZeroN IrredArg PrimArg G2Pres)
open GroupIso.MatrixGroup (IsClassicalLocal AltRealOut encAltRealOut HomogInst MatGrpInst)
open GroupIso.MatrixGroup.W3Coords (permOf permOf_polyTime genL)
open GroupIso.W5Deep (matK flagA blocksK)
open GroupIso.W6Deep (locK clsK ordA)
open GroupIso.W10DeepG2 (genMats)

/-- The output of `app:matrix-alternating-realization` for the image of `H` on `V_k`. -/
noncomputable def outK (I : QTMTInst) (k : ℕ) : AltRealOut := rzA (realK I k)

/-- **The test of an alternating argument**: no permuted decomposition, a local component that is
not classical, and an image of order greater than `p^{18 dim V_k}`. -/
noncomputable def altTest (I : QTMTInst) (k : ℕ) : Bool :=
  decide ((blocksK I k).length < 2) && (locK I k).isSome && !(clsK I k) &&
    decide (I.field.p ^ (18 * I.d k) < ordA (permOf I.field.p (I.d k) I.budget (genMats I k)))

/-- **The presentation of Step G2 for an alternating argument `k`**, if the test passes. -/
noncomputable def altK (f : CallSt) (k : ℕ) : Option EvalQTMTInst :=
  if altTest f.1 k then some (altInst f.1 k (outK f.1 k)) else none

/-- The presentation with the argument as input. -/
noncomputable def altp (x : CallSt × ℕ) : Option EvalQTMTInst :=
  if x.2 = 0 then altK x.1 0 else if x.2 = 1 then altK x.1 1 else if x.2 = 2 then altK x.1 2
  else none

/-! ### Polynomial time -/

theorem sgK_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => sgK I k) QTMTInst.enc
    (encList QTMTInst.encFMat) := by
  unfold sgK
  exact optionElimWithInput (body := fun (_ : QTMTInst) (sw : List FMat × List (List FVec)) =>
    sw.1) (GroupIso.W6Deep.locK_polyTime k) (const []) ((fst _ _).comp (snd _ _))

theorem realK_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => realK I k)
    QTMTInst.enc HomogInst.enc := by
  have hs : ComputableInPolyTime HomogInst.equivTuple.symm
      (encPair MatGrpInst.enc (encList QTMTInst.encFMat)) HomogInst.enc :=
    of_eq fun t => by simp only [HomogInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact hs.comp (g := fun I : QTMTInst => (matK I k, sgK I k))
    ((GroupIso.W5Deep.matK_polyTime k).prod (sgK_polyTime k))

theorem outK_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => outK I k)
    QTMTInst.enc encAltRealOut :=
  rzA_polyTime.comp (realK_polyTime k)

theorem altTest_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => altTest I k)
    QTMTInst.enc encBool := by
  have hb := GroupIso.W5Deep.blocksK_polyTime k
  have hl := optionIsSome (GroupIso.W6Deep.locK_polyTime k)
  have hc := GroupIso.W6Deep.clsK_polyTime k
  have hp := GroupIso.W9Deep.qp_polyTime
  have hdk := GroupIso.W9Deep.qdk_polyTime k
  have hbud := GroupIso.W9Deep.qbudget_polyTime
  have hg := GroupIso.W10DeepG2.genMats_polyTime k
  have hperm := permOf_polyTime.comp (g := fun I : QTMTInst =>
    (I.field.p, I.d k, I.budget, genMats I k)) (hp.prod (hdk.prod (hbud.prod hg)))
  have ho : ComputableInPolyTime (fun I : QTMTInst => ordA (permOf I.field.p (I.d k) I.budget
      (genMats I k))) QTMTInst.enc encNat := GroupIso.W6Deep.ordA_polyTime.comp hperm
  have hr : ComputableInPolyTime (fun I : QTMTInst => I.field.p ^ (18 * I.d k)) QTMTInst.enc
      encNat := binary_pow' (unary_to_binary.comp hp) (unary_mul' (const 18) hdk)
  have hcmp : ComputableInPolyTime (fun I : QTMTInst => decide (I.field.p ^ (18 * I.d k) <
      ordA (permOf I.field.p (I.d k) I.budget (genMats I k)))) QTMTInst.enc encBool :=
    binary_lt' hr ho
  have hlen : ComputableInPolyTime (fun I : QTMTInst => decide ((blocksK I k).length < 2))
      QTMTInst.enc encBool := by polytime
  unfold altTest
  polytime

theorem altK_polyTime (k : ℕ) : ComputableInPolyTime (fun f : CallSt => altK f k) encCallSt
    (encOption EvalQTMTInst.enc) := by
  have h1 : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have ht := (altTest_polyTime k).comp h1
  have hi : ComputableInPolyTime (fun f : CallSt => some (altInst f.1 k (outK f.1 k))) encCallSt
      (encOption EvalQTMTInst.enc) :=
    (optionSome _).comp ((altInst_polyTime k).comp (g := fun f : CallSt => (f.1, outK f.1 k))
      (h1.prod ((outK_polyTime k).comp h1)))
  unfold altK
  exact ite' ht hi (const none)

/-- **The presentation of an alternating argument is computed in polynomial time.** -/
theorem altp_polyTime : ComputableInPolyTime altp (encPair encCallSt encUnary)
    (encOption EvalQTMTInst.enc) := by
  have h1 : ComputableInPolyTime (fun x : CallSt × ℕ => x.1) (encPair encCallSt encUnary)
      encCallSt := fst _ _
  have hk : ∀ k, ComputableInPolyTime (fun x : CallSt × ℕ => altK x.1 k)
      (encPair encCallSt encUnary) (encOption EvalQTMTInst.enc) :=
    fun k => (altK_polyTime k).comp h1
  have he : ∀ k, ComputableInPolyTime (fun x : CallSt × ℕ => decide (x.2 = k))
      (encPair encCallSt encUnary) encBool := fun k => unary_eq' (snd _ _) (const k)
  have e : altp = fun x => if decide (x.2 = 0) then altK x.1 0 else if decide (x.2 = 1) then
      altK x.1 1 else if decide (x.2 = 2) then altK x.1 2 else none := by
    funext x; simp [altp]
  rw [e]
  exact ite' (he 0) (hk 0) (ite' (he 1) (hk 1) (ite' (he 2) (hk 2) (const none)))

/-! ### Completeness -/

/-- **The test passes on an alternating argument with a large image.** -/
theorem altTest_of {R : TRoot} {f : CallSt} (hf : TInv R f) (hz : ¬ ZeroN f) {k : ℕ}
    (hk : k < 3) (hirr : IrredArg f k) (hprim : PrimArg f k) (hne : locK f.1 k ≠ none)
    (hcl : ¬ IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0)
    (hbig : pOf f ^ (18 * f.1.d k) < Nat.card (matK f.1 k).H) : altTest f.1 k = true := by
  have hs := GroupIso.W10DeepG2.dims_ge_three hf
  obtain ⟨hp, hF, hV⟩ := hf.ok.1
  have : Fact f.1.field.p.Prime := ⟨hp⟩
  have hdeg : f.1.field.deg = 1 := by rw [hF]; rfl
  have hb := (GroupIso.W5Deep.primArg_iff hf hk hz hirr).1 hprim
  have hc : clsK f.1 k = false := by
    cases h : clsK f.1 k with
    | false => rfl
    | true => exact absurd ((GroupIso.W6Deep.clsK_iff hf hz hk hirr hprim).1 h) hcl
  have ho := GroupIso.W10DeepG2.ord_eq_card (Classical.choose_spec GroupIso.Cited.sims71_order).2
    hV hdeg (k := k) (by omega)
  rw [genL_eq_matK] at ho
  unfold altTest
  simp only [hb, decide_true, Bool.true_and, hc, Bool.not_false, Bool.and_true]
  refine Bool.and_eq_true_iff.2 ⟨Option.isSome_iff_ne_none.2 hne, ?_⟩
  rw [decide_eq_true_iff]
  show f.1.field.p ^ (18 * f.1.d k) < ordA _
  unfold ordA
  rw [ho]
  exact hbig

/-! ### Soundness -/

/-- **The presentation of an alternating argument is a degree-2 presentation with evaluation
arguments** (`tensor:degree-two-exit`, the alternating case of `tensor:degree-two-exit` with its
presentation `N ≅ q^{-1}(N)/ker q`; the construction is `altInst`, `TTI2/Deep/G2/AltDefs.lean`).
For `κ ≥ 2`, `β ≥ 5`, `C ≥ 5`, on every call satisfying the invariant with `N ≠ 0` and an
irreducible argument `k < 3` passing `altTest`, the presentation `altInst f.1 k (outK f.1 k)`
satisfies `G2Pres κ β C`.

Proof: the test gives the hypotheses of `app:matrix-alternating-realization` (`realK_valid`),
whose specification provides `π`, `μ` with the listed values (trivial on `S`, so
`|μ(P)| ≤ [P : S] ≤ p^{5 dim V_k}`, `card_mrange_le_relIndex`), `3 a m ≤ 4 dim V_k` and a deleted
presentation `ε`; then `altInst_pres` (`TTI2/Deep/G2/AltPres.lean`): validity
(`altBase_valid`, through the subquotient conditions `subqOK_alt`), at most two active factors,
the catalogue conditions (`catA_ok`) and the transporter (`tr_altBase`). -/
theorem alt_sound : ∀ κ β C, 2 ≤ κ → 5 ≤ β → 5 ≤ C → ∀ (R : TRoot) (f : CallSt) (k : ℕ),
    TInv R f → ¬ ZeroN f → k < 3 → IrredArg f k → altTest f.1 k = true →
      G2Pres κ β C f (altInst f.1 k (outK f.1 k)) := by
  intro κ β C hκ hβ hC R f k hf hz hk hirr ht
  have hs := GroupIso.W10DeepG2.dims_ge_three hf
  obtain ⟨hp, hF, hV⟩ := hf.ok.1
  have : Fact f.1.field.p.Prime := ⟨hp⟩
  have : Fact (matK f.1 k).p.Prime := ⟨hp⟩
  have hdeg : f.1.field.deg = 1 := by rw [hF]; rfl
  unfold altTest at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at ht
  obtain ⟨⟨⟨hb, hl⟩, hc⟩, hord⟩ := ht
  have hprim : PrimArg f k := (GroupIso.W5Deep.primArg_iff hf hk hz hirr).2 hb
  have hne : locK f.1 k ≠ none := Option.isSome_iff_ne_none.1 hl
  obtain ⟨⟨sg, w⟩, hsw⟩ := Option.ne_none_iff_exists'.1 hne
  have hcl : ¬ IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0 := by
    intro h
    have := (GroupIso.W6Deep.clsK_iff hf hz hk hirr hprim).2 h
    rw [hc] at this
    exact absurd this (by simp)
  have ho := GroupIso.W10DeepG2.ord_eq_card
    (Classical.choose_spec GroupIso.Cited.sims71_order).2 hV hdeg (k := k) (by omega)
  rw [genL_eq_matK] at ho
  have hbig : pOf f ^ (18 * f.1.d k) < Nat.card (matK f.1 k).H := by
    have h := hord
    unfold ordA at h
    rw [ho] at h
    exact h
  have hvalid := realK_valid hf hz hk hirr hprim hsw hcl hbig
  obtain ⟨⟨lt, -, -, -, hSP, π, μ, hπ, hμ, hSμ, hD⟩, hdim⟩ := rzA_spec _ hvalid
  have hμc : Nat.card (MonoidHom.mrange μ) ≤ f.1.field.p ^ (5 * f.1.d k) := by
    have : Fact (realK f.1 k).base.p.Prime := ⟨hp⟩
    refine (card_mrange_le_relIndex hvalid.2.2.1 μ fun x hx => ?_).trans hvalid.2.2.2.2.2
    have e := (hSμ ⟨x, hx⟩).1
    exact e
  exact altInst_pres hκ hβ hC hf hz hk ⟨hπ, hμ, hD⟩ hdim hμc

/-! ### The combination -/

/-- **Step G2 for an argument with an alternating component** (`tensor:G2` (Step G2) and
`tensor:degree-two-exit` (the alternating case), with
`thm:alternating-dominant-actions`(2), `thm:alternating-dominant-actions`, and
`app:matrix-alternating-realization`). There are catalogue constants `κa`,
`βa`, a threshold constant `Ca` and a polynomial-time algorithm `altp` such that:

* (soundness) for all `κ ≥ κa`, `β ≥ βa`, `C ≥ Ca`, on every call satisfying the invariant with
  `N ≠ 0` and an irreducible argument `k < 3`, a presentation returned by `altp (f, k)` is a
  degree-2 presentation with evaluation arguments of the call (`G2Pres κ β C`);
* (completeness) if the argument `k` is moreover without permuted decomposition, its local
  component under `thm:large-component` (`W6Deep.locK`) exists and is not classical (hence
  alternating), and the image of `H` on `V_k` has order greater than `p^{18 dim V_k}` (so that
  the alternating group has degree at least `8`), then `altp (f, k)` returns a presentation.

Proved from the construction `altp` (`altp_polyTime`, `altTest_of`) and the sub-step
`alt_sound`. -/
theorem alt_pres : ∃ κa βa Ca : ℕ, ∃ altp : CallSt × ℕ → Option EvalQTMTInst,
    ComputableInPolyTime altp (encPair encCallSt encUnary) (encOption EvalQTMTInst.enc) ∧
    (∀ κ β C, κa ≤ κ → βa ≤ β → Ca ≤ C → ∀ (R : TRoot) (f : CallSt) (k : ℕ)
      (J : EvalQTMTInst), TInv R f → ¬ ZeroN f → k < 3 → IrredArg f k →
        altp (f, k) = some J → G2Pres κ β C f J) ∧
    (∀ (R : TRoot) (f : CallSt) (k : ℕ), TInv R f → ¬ ZeroN f → k < 3 → IrredArg f k →
      PrimArg f k → locK f.1 k ≠ none →
      ¬ IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0 →
      pOf f ^ (18 * f.1.d k) < Nat.card (matK f.1 k).H → (altp (f, k)).isSome) := by
  have hpk : ∀ (f : CallSt) (k : ℕ), k < 3 → altp (f, k) = altK f k := by
    intro f k hk
    interval_cases k <;> simp [altp]
  refine ⟨2, 5, 5, altp, altp_polyTime, ?_, ?_⟩
  · intro κ β C hκ hβ hC R f k J hf hz hk hirr hJ
    rw [hpk f k hk] at hJ
    unfold altK at hJ
    split_ifs at hJ with ht
    cases hJ
    exact alt_sound κ β C hκ hβ hC R f k hf hz hk hirr ht
  · intro R f k hf hz hk hirr hprim hne hcl hbig
    rw [hpk f k hk]
    unfold altK
    rw [ite_eq_left (altTest_of hf hz hk hirr hprim hne hcl hbig)]
    rfl

end GroupIso.W11DeepG2
