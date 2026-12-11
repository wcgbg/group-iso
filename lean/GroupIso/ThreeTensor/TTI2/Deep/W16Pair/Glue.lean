import GroupIso.ThreeTensor.TTI2.Deep.W16Pair.Pieces
import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Valid
import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Solve
import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.PolyTime

/-!
# Step G7: the pairing alternatives from their pattern sub-steps

The pairing alternatives of `tensor:affine-reduction` from the sub-steps
of the three pairing patterns (`TTI2/Deep/W16Pair/Pieces.lean`):

* `noPairB_false`: the pattern without pairing does not occur once the direct test (ii) of
  `tensor:affine-direct-exits` has failed (`tensor:affine-reduction`: "If there is no pairing,
  `J(Z) = 0` and the normalized cocycle vanishes, so the input is ordinary"): with `J(Z) = 0`
  every translation lift vanishes, so `b = 0` solves the system of the direct test (ii);
* `empty_of_dom`, `extFin_ok`: the target test (`tensor:affine-reduction`: "The domain is preserved by
  the whole `H`-action and by all `J(Z)`-translations, so failure of the target test proves
  emptiness. Otherwise compute `s(x)` and `s(y)`"): if a set preserved by every `ρ_h` and by
  addition of `J(Z)` contains the source but not the target, the transporter is empty, since the
  translations lie in `J(Z)`;
* `pairOf_spec`: the dispatch on the computed pattern (`tensor:affine-reduction`) meets the
  specification of `W15Alt.pairing_alternatives`;
* `pairOf_polyTime`: it is computed in polynomial time;
* `pairing_from_pieces`: the statement of `W15Alt.pairing_alternatives`, from `unbalanced_alt`,
  `balanced_alt` and `paired_alt`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W16Pair

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr pOf)
open GroupIso.ThreeTensor.TTI (TRoot PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (bSp othJ othL jPart jBasis tCall zeroC tinv_tCall lcC1 qdk_polyTime
  bSp_polyTime)
open GroupIso.W10Deep (jSpan)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12G7 (G7Hyp exitC solC)
open GroupIso.W14G7P (AltOut encAlt AltOK G7Charge)
open GroupIso.W15Alt (PairOut encPairOut ParamOK emptyOut exitIB mem_tr_iff solC_ne_none)

/-! ### The pattern without pairing -/

theorem bSp_nil_of_pairB {C : ℕ} {I : QTMTInst} {i : ℕ} (h : pairB C I i = false) :
    bSp C I (othJ i) (othL i) = [] := by
  unfold pairB at h
  exact List.eq_nil_of_length_eq_zero (by simpa using h)

/-- Without pairing, the spanning list of `J(Z)` is empty. -/
theorem jBasis_nil_of_noPairB {C : ℕ} {I : QTMTInst} (h : noPairB C I = true) :
    jBasis C I = [] := by
  unfold noPairB at h
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  simp [jBasis, jPart, bSp_nil_of_pairB h0, bSp_nil_of_pairB h1, bSp_nil_of_pairB h2]

/-- **The pattern without pairing does not occur after the direct test (ii)** (`tensor:affine-reduction`, `tensor:what-failed-scalar-test-returns`): if every `B_i` is zero, then `J(Z) = 0`, every translation lift of
the comparison produced by Step G6 vanishes, and `b = 0` solves the system
`(ρ_s - I) b = c_s` of the direct test (ii), so that test does not fail. -/
theorem noPairB_false {R : TRoot} {C : ℕ} {f : CallSt} (hf : G7Hyp R C f)
    (hx : exitC (tCall C f) = none) : noPairB C (tCall C f).1 = false := by
  by_contra hn
  have hn' : noPairB C (tCall C f).1 = true := by simpa using hn
  have hg : TInv R (tCall C f) := tinv_tCall hf.inv C
  have : Fact (pOf (tCall C f)).Prime := ⟨hg.ok.1.1⟩
  have hJ : jSpan C f = ⊥ := by
    show spanVecs (decFp (pOf f)) f.1.D (jBasis C (tCall C f).1) = ⊥
    rw [jBasis_nil_of_noPairB hn']
    exact le_bot_iff.1 (Submodule.span_le.2 fun _ ⟨v, hv, _⟩ => absurd hv List.not_mem_nil)
  obtain ⟨ρ, hρ⟩ := hg.ok.1.2.2.rep
  obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
  have hz : ∀ v, v ∈ jSpan C f → v = 0 := by
    rw [hJ]; intro v hv; exact (Submodule.mem_bot _).1 hv
  have h0 : ∀ h, ch h = 0 := fun h => hz _ (hf.input.2 ρ hρ ch hch h)
  have hs := solC_ne_none (p := pOf (tCall C f)) hg.ok.1.2.2 rfl hg.P_nil hρ hch 0
    (fun h => by rw [h0, mulVec_zero, sub_zero])
  apply hs
  unfold exitC at hx
  exact Option.map_eq_none_iff.1 hx

/-! ### The target test -/

/-- **A set preserved by the action and by `J(Z)` separates the source from the target**: if it
contains the source but not the target, the transporter of `tCall C f` is empty (`tensor:affine-reduction`). -/
theorem empty_of_dom {R : TRoot} {C : ℕ} {f : CallSt} (hf : G7Hyp R C f)
    {Ω : Set (Fin f.1.D → ZMod (pOf f))}
    (hL : ∀ ρ, f.1.RepOK (decFp (pOf f)) ρ → ∀ h, ∀ t ∈ Ω, (f.1.L ρ h) *ᵥ t ∈ Ω)
    (hJ : ∀ j ∈ jSpan C f, ∀ t ∈ Ω, t + j ∈ Ω)
    (hxΩ : decVec (decFp (pOf f)) f.1.D (tCall C f).1.x ∈ Ω)
    (hyΩ : decVec (decFp (pOf f)) f.1.D (tCall C f).1.y ∉ Ω) :
    PostT R (tCall C f) none := by
  have hg : TInv R (tCall C f) := tinv_tCall hf.inv C
  have hm : (tCall C f).1.m = R.m := hg.ok.2
  refine ⟨fun σ _ hσ => ?_, fun w gs h => by simp at h⟩
  obtain ⟨ρ, hρ⟩ := hg.ok.1.2.2.rep
  obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  obtain ⟨h, -, he⟩ := (mem_tr_iff hg hρ hch σ).1 hσ
  apply hyΩ
  exact Eq.mp (congrArg (· ∈ Ω) he) (hJ _ (hf.input.2 ρ hρ ch hch h) _ (hL ρ hρ h _ hxΩ))

/-- Emptiness is a correct outcome without a plan. -/
theorem emptyOut_ok {R : TRoot} {C : ℕ} {g : CallSt} (h : PostT R g none) :
    AltOK R g emptyOut ∧ (emptyOut.1 = none → G7Charge C g (locOf g emptyOut.2)) :=
  ⟨⟨fun g' h' => by simp [emptyOut] at h', fun _ => ⟨fun a' ha => by
    simp only [emptyOut, Option.some.injEq] at ha; exact ha ▸ h,
    fun h' => by simp [emptyOut] at h', fun h' => by simp [emptyOut] at h'⟩⟩,
    fun _ pl hpl => by simp [emptyOut, locOf] at hpl⟩

/-- **The target test is correct** (`tensor:affine-reduction`): from a correct outcome before the
target test, `extFin` returns a correct outcome with its charge, or the scalar pairing parameters
(`W15Alt.ParamOK`). -/
theorem extFin_ok {R : TRoot} {C : ℕ} {f : CallSt} (hf : G7Hyp R C f) {e : ExtOut}
    (he : ExtOK R C f e) :
    (∀ o, (extFin e).1 = some o →
        AltOK R (tCall C f) o ∧ (o.1 = none → G7Charge C (tCall C f) (locOf (tCall C f) o.2))) ∧
      ((extFin e).1 = none → ParamOK C f (extFin e).2.1 (extFin e).2.2) := by
  obtain ⟨e1, t, a, b⟩ := e
  rcases e1 with _ | o
  · obtain ⟨Ω, π, ⟨hL, hJ, hπ⟩, hxΩ, ht, hab⟩ := he.2 rfl
    cases t with
    | true =>
      have hyΩ := ht.1 rfl
      obtain ⟨ha, hb⟩ := hab rfl
      refine ⟨fun o ho => by simp [extFin] at ho, fun _ => ?_⟩
      exact ⟨Ω, π, hxΩ, hyΩ, hL, hJ, hπ, ha, hb⟩
    | false =>
      have hyΩ : decVec (decFp (pOf f)) f.1.D (tCall C f).1.y ∉ Ω := fun hy => by
        simpa using ht.2 hy
      have hE := empty_of_dom hf (fun ρ hρ h t ht => (hL ρ hρ h t ht).1)
        (fun j hj t ht => (hJ j hj t ht).1) hxΩ hyΩ
      refine ⟨fun o' ho' => ?_, fun h => by simp [extFin] at h⟩
      simp only [extFin, Option.elim_none, Bool.false_eq_true, ite_false,
        Option.some.injEq] at ho'
      subst ho'
      exact emptyOut_ok hE
  · refine ⟨fun o' ho' => ?_, fun h => by simp [extFin] at h⟩
    simp only [extFin, Option.elim_some, Option.some.injEq] at ho'
    subst ho'
    exact he.1 o rfl

/-! ### The dispatch on the pattern -/

/-- The patterns that are not unbalanced, not balanced and not without pairing have at least two
pairs. -/
theorem manyB_of {C : ℕ} {I : QTMTInst} (hu : unbalB C I = false) (hb : balB C I = false)
    (hn : noPairB C I = false) : manyB C I = true := by
  unfold balB at hb
  unfold manyB
  rw [hu, hn] at *
  simpa using hb

/-- **The pairing alternatives meet the specification of `W15Alt.pairing_alternatives`** when the
algorithms of the three patterns meet theirs. -/
theorem pairOf_spec {C : ℕ} {algU : CallSt → AltOut} {algB algM : CallSt → ExtOut}
    {R : TRoot} {f : CallSt} (hf : G7Hyp R C f) (hx : exitC (tCall C f) = none)
    (hU : unbalB C (tCall C f).1 = true →
      AltOK R (tCall C f) (algU (tCall C f)) ∧
        ((algU (tCall C f)).1 = none →
          G7Charge C (tCall C f) (locOf (tCall C f) (algU (tCall C f)).2)))
    (hB : balB C (tCall C f).1 = true → ExtOK R C f (algB (tCall C f)))
    (hM : manyB C (tCall C f).1 = true → ExtOK R C f (algM (tCall C f))) :
    (∀ o, (pairOf C algU algB algM (tCall C f)).1 = some o →
        AltOK R (tCall C f) o ∧ (o.1 = none → G7Charge C (tCall C f) (locOf (tCall C f) o.2))) ∧
      ((pairOf C algU algB algM (tCall C f)).1 = none →
        ParamOK C f (pairOf C algU algB algM (tCall C f)).2.1
          (pairOf C algU algB algM (tCall C f)).2.2) := by
  unfold pairOf
  by_cases hu : unbalB C (tCall C f).1 = true
  · rw [ite_eq_left hu]
    refine ⟨fun o ho => ?_, fun h => by simp at h⟩
    simp only [Option.some.injEq] at ho
    subst ho
    exact hU hu
  · rw [ite_eq_right hu]
    by_cases hb : balB C (tCall C f).1 = true
    · rw [ite_eq_left hb]
      exact extFin_ok hf (hB hb)
    · rw [ite_eq_right hb]
      exact extFin_ok hf (hM (manyB_of (by simpa using hu) (by simpa using hb)
        (noPairB_false hf hx)))

/-! ### Polynomial time -/

theorem pairB_polyTime {C : ℕ} (hC : lcC1 ≤ C) (i : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => pairB C I i) QTMTInst.enc encBool := by
  have hb := bSp_polyTime hC (othJ i) (othL i)
  unfold pairB
  polytime

theorem unbalAt_polyTime {C : ℕ} (hC : lcC1 ≤ C) (i : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => unbalAt C I i) QTMTInst.enc encBool := by
  have hb := pairB_polyTime hC i
  have hi := qdk_polyTime i
  have hj := qdk_polyTime (othJ i)
  have hl := qdk_polyTime (othL i)
  unfold unbalAt
  polytime

theorem one3_polyTime : ComputableInPolyTime
    (fun b : Bool × Bool × Bool => (b.1 && !b.2.1 && !b.2.2) || (!b.1 && b.2.1 && !b.2.2) ||
      (!b.1 && !b.2.1 && b.2.2)) (encPair encBool (encPair encBool encBool)) encBool := by
  polytime

theorem onePairB_polyTime {C : ℕ} (hC : lcC1 ≤ C) :
    ComputableInPolyTime (onePairB C) QTMTInst.enc encBool :=
  one3_polyTime.comp (g := fun I : QTMTInst => (pairB C I 0, pairB C I 1, pairB C I 2))
    ((pairB_polyTime hC 0).prod ((pairB_polyTime hC 1).prod (pairB_polyTime hC 2)))

theorem unbalB_polyTime {C : ℕ} (hC : lcC1 ≤ C) :
    ComputableInPolyTime (unbalB C) QTMTInst.enc encBool := by
  have h := onePairB_polyTime hC
  have h0 := unbalAt_polyTime hC 0
  have h1 := unbalAt_polyTime hC 1
  have h2 := unbalAt_polyTime hC 2
  unfold unbalB
  polytime

theorem balB_polyTime {C : ℕ} (hC : lcC1 ≤ C) :
    ComputableInPolyTime (balB C) QTMTInst.enc encBool := by
  have h := onePairB_polyTime hC
  have hu := unbalB_polyTime hC
  unfold balB
  polytime

theorem extFin_polyTime : ComputableInPolyTime extFin encExtOut encPairOut := by
  unfold extFin emptyOut
  polytime

/-- **The pairing alternatives are computed in polynomial time** when the algorithms of the three
patterns are. -/
theorem pairOf_polyTime {C : ℕ} (hC : lcC1 ≤ C) {algU : CallSt → AltOut}
    {algB algM : CallSt → ExtOut} (hU : ComputableInPolyTime algU encCallSt encAlt)
    (hB : ComputableInPolyTime algB encCallSt encExtOut)
    (hM : ComputableInPolyTime algM encCallSt encExtOut) :
    ComputableInPolyTime (pairOf C algU algB algM) encCallSt encPairOut := by
  have h1 : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hu : ComputableInPolyTime (fun g : CallSt => unbalB C g.1) encCallSt encBool :=
    (unbalB_polyTime hC).comp h1
  have hb : ComputableInPolyTime (fun g : CallSt => balB C g.1) encCallSt encBool :=
    (balB_polyTime hC).comp h1
  have hU' : ComputableInPolyTime (fun g : CallSt => ((some (algU g), [], []) : PairOut))
      encCallSt encPairOut :=
    (show ComputableInPolyTime (fun o : AltOut => ((some o, [], []) : PairOut)) encAlt encPairOut
      by polytime).comp hU
  have hB' := extFin_polyTime.comp hB
  have hM' := extFin_polyTime.comp hM
  unfold pairOf
  exact ComputableInPolyTime.ite hu hU' (ComputableInPolyTime.ite hb hB' hM')

/-! ### The statement of `W15Alt.pairing_alternatives` -/

/-- **The pairing alternatives from the sub-steps of the three patterns**: the statement of
`W15Alt.pairing_alternatives` (`tensor:affine-reduction`), from `unbalanced_alt`, `balanced_alt` and
`paired_alt`, by the dispatch `pairOf` on the computed pattern, with the pattern without pairing
excluded (`noPairB_false`) and the target test (`extFin_ok`). -/
theorem pairing_from_pieces : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ alg2 : CallSt → PairOut,
    ComputableInPolyTime alg2 encCallSt encPairOut ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false →
      (∀ o, (alg2 (tCall C f)).1 = some o →
        AltOK R (tCall C f) o ∧
        (o.1 = none → G7Charge C (tCall C f) (locOf (tCall C f) o.2))) ∧
      ((alg2 (tCall C f)).1 = none →
        ParamOK C f (alg2 (tCall C f)).2.1 (alg2 (tCall C f)).2.2) := by
  obtain ⟨CU, hU⟩ := unbalanced_alt
  obtain ⟨CB, hB⟩ := balanced_alt
  obtain ⟨CM, hM⟩ := paired_alt
  refine ⟨max lcC1 (max CU (max CB CM)), fun C hC => ?_⟩
  have hC0 : lcC1 ≤ C := le_trans (le_max_left _ _) hC
  have hCU : CU ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hCB : CB ≤ C := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hC
  have hCM : CM ≤ C := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hC
  obtain ⟨algU, hUp, hUs⟩ := hU C hCU
  obtain ⟨algB, hBp, hBs⟩ := hB C hCB
  obtain ⟨algM, hMp, hMs⟩ := hM C hCM
  refine ⟨pairOf C algU algB algM, pairOf_polyTime hC0 hUp hBp hMp,
    fun R f hf hz hx h1 => ?_⟩
  exact pairOf_spec hf hx (hUs R f hf hz hx h1) (hBs R f hf hz hx h1)
    (hMs R f hf hz hx h1)

end GroupIso.W16Pair
