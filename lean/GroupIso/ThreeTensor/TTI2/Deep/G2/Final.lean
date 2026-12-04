import GroupIso.ThreeTensor.TTI2.Deep.G2.AltStep

/-!
# Step G2: the presentation part with the exit property of `tensor:degree-two-exit`

Step G2 of Algorithm `tensor:algorithm` (`tensor:G2`) with the construction and the exit
property of `tensor:degree-two-exit` (proof of `tensor:degree-two-exit`).

**The presentation** (`g2pC`). For each argument `k = 0, 1, 2` in turn:

* if the image `G_k` of `H` on `V_k` has order at most `p^{β 2^j d}`, `d = Σ_i dim V_i`
  (`bndP`), the presentation with catalogue `R_0 = V_k` (one summand) and every module of the call
  listed `2^j` times (`presP`, `TTI2/Deep/G2/PadPres.lean`): the bounded case (`tensor:degree-two-exit`) and the case of a classical component with `|S_k/Z(S_k)| ≤ T_cl`
  (`tensor:degree-two-exit`);
* otherwise, for each `k`, the presentation of an alternating component (`alt_pres`,
  `tensor:degree-two-exit`), if any.

**The exit property** (`exit_arg`, `tensor:degree-two-exit`: "If Step G2 does not obtain such a
presentation, all three primitive arguments have a large classical component"). If `g2pC`
returns `none` on a call with irreducible arguments, every argument without permuted
decomposition has a large classical component (`G2Large C f k`: the local component of
`thm:large-component` for the image of `H` on `V_k` is classical with `|S/Z(S)| > T_cl =
p^{C d₀}`, `d₀` the stored original dimension; the condition `W7Deep.G5Paper` of Step G5 without
the multiplicity). The proof follows the case distinction of the paper on the local component
(`W6Deep.locK_spec`): a bounded block is caught by the order test (`card_le_of_bounded`); an
alternating component by `alt_pres`, or by the order test when `|G_k| ≤ p^{18 dim V_k}`; and a
classical component with `|S/Z(S)| ≤ T_cl` has `|G_k| ≤ p^{5 dim V_k} p^{dim V_k} T_cl`
(`card_le_of_classical`: the index bound of item 1 of `thm:large-component` and the centre acting
by scalars), which is at most `p^{β 2^j d}` for `β 2^j ≥ 2C + 6`.

**The original spaces.** The bound `T_cl = p^{C d₀}` is in the stored original dimension `d₀`,
while the order test is in the dimension `d` of the listed modules. The exit property needs
`d₀ ≤ 2d` (`OrigListed`): the call lists its original spaces, either as its arguments (three
listed modules, `d₀ = 2d` at an initial call) or as the modules `3, 4, 5` (`tensor:state`, `tensor:G1-proof`, `TTI2.CarriesOrig`); in the paper the evaluation instance carries "the original
group representation needed for lifts" (`tensor:degree-two-exit`), of dimension `O(d₀)`. Without it
the statement fails: a call satisfying `TInv` with small argument dimensions and a large stored
`d₀` can have a classical component with `|S/Z(S)| ≤ T_cl` and `|G_k|` larger than any
polynomial in the length of the call.

* `step_G2_pres` (the final theorem of this wave): there are catalogue constants `κ`, `β` and a
  constant `C₁` such that for every `C ≥ C₁` there is a polynomial-time `g2p` with the field `g2p`
  of `W3Deep.DeepOK9` (and `DeepOK8`) for every dispatcher whose presentation step is `g2p`, and
  the exit property on the calls with `OrigListed`.
-/

namespace GroupIso.W11DeepG2

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt pOf origDim)
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2 (TInv ZeroN IrredArg PrimArg G2Pres Algs Reach Initialized)
open GroupIso.MatrixGroup (IsClassicalLocal localS blockKer centralQuotCard FlagOut matGroup
  LocalSpec)
open GroupIso.MatrixGroup.W3Coords (genL permOf)
open GroupIso.W5Deep (matK flagA)
open GroupIso.W6Deep (locK c0)
open GroupIso.W10DeepG2 (genMats dims_ge_three d_pos d_le_sum ord_eq_card)

/-! ### The predicates of the exit -/

/-- **The call lists its original spaces** (`tensor:state`, `tensor:G1-proof`, `tensor:degree-two-exit`): the
stored original dimension `d₀ = 2 Σ_i dim U_i` is at most twice the total dimension of the
listed modules. In the paper this holds on the calls of a run: the arguments are the original
spaces until one is replaced by a subquotient, and from then on the call lists the original
spaces as the modules `3, 4, 5` (`TTI2.CarriesOrig`). It is not proved here that the calls
reaching Step G2 satisfy it: that is an obligation of the dispatcher-level invariant (see the
module docstring), and the exit property of `step_G2_pres` takes it as a hypothesis. -/
def OrigListed (f : CallSt) : Prop := origDim f ≤ 2 * f.1.dims.sum

/-- **The argument `k` has a large classical component** (`tensor:degree-two-exit`, with the large
classical components of `tensor:the-group-reductions`), for the threshold constant `C`, read on the local
data of `thm:large-component` for the image of `H` on `V_k` (as in `W7Deep.G5Paper`, without the
multiplicity): the local component is classical and `|S/Z(S)| > T_cl = p^{C d₀}`, `d₀` the
stored original dimension. -/
def G2Large (C : ℕ) (f : CallSt) (k : ℕ) : Prop :=
  ∃ sg w, locK f.1 k = some (sg, w) ∧
    IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0 ∧
    pOf f ^ (C * origDim f) <
      centralQuotCard (localS (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0)
        (blockKer (matK f.1 k).H
          (FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)
          (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0))

/-! ### The order test -/

section Test

variable {R : TRoot} {f : CallSt}

/-- The matrix group of an argument is the group of its generator matrices. -/
theorem matK_H_eq (k : ℕ) : (matK f.1 k).H = genL (pOf f) (f.1.d k) (genMats f.1 k) := by
  unfold GroupIso.MatrixGroup.MatGrpInst.H matGroup genL
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, GroupIso.MatrixGroup.LCLinks.IsLift]
  constructor
  · rintro ⟨M, hM, h⟩; exact ⟨M, hM, h.symm⟩
  · rintro ⟨M, hM, h⟩; exact ⟨M, hM, h.symm⟩

/-- **The test `bndP` reads the order of the image**: it fails exactly when
`|G_k| > p^{β 2^j d}`. -/
theorem lt_card_of_bndP {ord : PermGrp → ℕ}
    (hord : ∀ G : PermGrp, G.Valid → ord G = Nat.card G.G) {β j : ℕ} (hf : TInv R f) {k : ℕ}
    (hk : k < 3) (hb : bndP ord β j f.1 k = false) :
    pOf f ^ (β * 2 ^ j * f.1.dims.sum) < Nat.card (matK f.1 k).H := by
  have hs := dims_ge_three hf
  obtain ⟨hp, hF, hV⟩ := hf.ok.1
  have : Fact f.1.field.p.Prime := ⟨hp⟩
  have hdeg : f.1.field.deg = 1 := by rw [hF]; rfl
  have hlt : f.1.field.p ^ (β * 2 ^ j * f.1.dims.sum) <
      ord (permOf f.1.field.p (f.1.d k) f.1.budget (genMats f.1 k)) := by
    simpa [bndP] using hb
  rw [ord_eq_card hord hV hdeg (by omega)] at hlt
  rw [matK_H_eq]
  exact hlt

theorem card_le_of_bndP {ord : PermGrp → ℕ}
    (hord : ∀ G : PermGrp, G.Valid → ord G = Nat.card G.G) {β j : ℕ} (hf : TInv R f) {k : ℕ}
    (hk : k < 3) (hb : bndP ord β j f.1 k = true) :
    Nat.card (genL f.1.field.p (f.1.d k) (genMats f.1 k)) ≤
      f.1.field.p ^ (β * 2 ^ j * f.1.dims.sum) := by
  have hs := dims_ge_three hf
  obtain ⟨hp, hF, hV⟩ := hf.ok.1
  have : Fact f.1.field.p.Prime := ⟨hp⟩
  have hdeg : f.1.field.deg = 1 := by rw [hF]; rfl
  rw [← ord_eq_card hord hV hdeg (by omega)]
  simpa [bndP] using hb

end Test

/-! ### The exit for one argument -/

section Exit

variable {R : TRoot} {f : CallSt}

/-- **The exit of Step G2 for one argument** (`tensor:degree-two-exit`): on an
irreducible argument without permuted decomposition of a call listing its original spaces, if
the image of `H` has order greater than `p^{β 2^j d}` (with `c₀ ≤ β`, `18 ≤ β` and
`β 2^j ≥ 2C + 6`) and the alternating presentation is not available when the local component is
alternating and the image has order greater than `p^{18 dim V_k}`, then the argument has a large
classical component. -/
theorem exit_arg {β j C : ℕ} (hcb : c0 ≤ β) (h17 : 18 ≤ β) (hj : 2 * C + 6 ≤ β * 2 ^ j)
    (hf : TInv R f) (hz : ¬ ZeroN f) {k : ℕ} (hk : k < 3) (hirr : IrredArg f k)
    (hprim : PrimArg f k) (horig : OrigListed f)
    (hcard : pOf f ^ (β * 2 ^ j * f.1.dims.sum) < Nat.card (matK f.1 k).H)
    (halt : locK f.1 k ≠ none →
      ¬ IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0 →
      pOf f ^ (18 * f.1.d k) < Nat.card (matK f.1 k).H → False) :
    G2Large C f k := by
  have hp : (pOf f).Prime := hf.ok.1.1
  have : Fact (pOf f).Prime := ⟨hp⟩
  have hp1 : 1 ≤ pOf f := hp.one_lt.le
  have : Fact (matK f.1 k).p.Prime := ⟨hp⟩
  have hs := dims_ge_three hf
  have hdk : f.1.d k ≤ f.1.dims.sum := d_le_sum (by omega)
  have hdpos : 0 < f.1.d k := d_pos hf hz hk
  have hj1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hloc := GroupIso.W6Deep.locK_spec hf hz hk hirr hprim
  have hL := GroupIso.W6Deep.L_zero hf hz hk hirr hprim
  have hU := GroupIso.W6Deep.U_zero hf hz hk hirr hprim
  have hD := GroupIso.W6Deep.dim_zero hf hz hk hirr hprim
  -- `p^{e d_k} ≤ p^{β 2^j d}` for `e ≤ β`
  have hmono : ∀ e, e ≤ β → pOf f ^ (e * f.1.d k) ≤ pOf f ^ (β * 2 ^ j * f.1.dims.sum) := by
    intro e he
    refine Nat.pow_le_pow_right hp.pos ?_
    calc e * f.1.d k ≤ β * f.1.dims.sum := Nat.mul_le_mul he hdk
      _ ≤ β * 2 ^ j * f.1.dims.sum := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hj1)
  cases hl : locK f.1 k with
  | none =>
    exfalso
    rw [hl] at hloc
    have hb := card_le_of_bounded (matK f.1 k).H hL hU hD hloc
    exact absurd (hcard.trans_le hb) (not_lt.2 (hmono c0 hcb))
  | some sw =>
    obtain ⟨sg, w⟩ := sw
    by_cases hcl : IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0
    · refine ⟨sg, w, hl, hcl, ?_⟩
      by_contra hle
      push Not at hle
      have hsw : [locK f.1 k].getD 0 none = some (sg, w) := by simp [hl]
      have hloc' : LocalSpec (matK f.1 k).H (flagA (matK f.1 k)) c0 0 (some (sg, w)) := by
        rw [← hl]; exact hloc
      -- the natural coordinates of item 4
      have hcs := (Classical.choose_spec (Classical.choose_spec
        GroupIso.MatrixGroup.LC.classical_coords c0 GroupIso.W6Deep.c0_ge_coords)).2
        (GroupIso.W6Deep.jK f.1 k) (GroupIso.W6Deep.jK_valid hf hk) [locK f.1 k] 0
        (GroupIso.W6Deep.t_pos hf hz hk hirr hprim) (GroupIso.W6Deep.locK_spec hf hz hk hirr hprim)
      have hspec := hcs.1 hcl
      have hb := card_le_of_classical (H := (matK f.1 k).H) (o := flagA (matK f.1 k))
        (loc := [locK f.1 k]) hdpos hL hU hD hsw hloc' hcl hspec
      have hb' : Nat.card (matK f.1 k).H ≤ pOf f ^ (β * 2 ^ j * f.1.dims.sum) := by
        refine hb.trans ?_
        calc pOf f ^ (5 * f.1.d k) * (pOf f ^ f.1.d k * _)
            ≤ pOf f ^ (5 * f.1.d k) * (pOf f ^ f.1.d k * pOf f ^ (C * origDim f)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
          _ = pOf f ^ (5 * f.1.d k + f.1.d k + C * origDim f) := by
              rw [pow_add, pow_add, mul_assoc]
          _ ≤ pOf f ^ (β * 2 ^ j * f.1.dims.sum) := by
              refine Nat.pow_le_pow_right hp.pos ?_
              have h1 : C * origDim f ≤ 2 * C * f.1.dims.sum := by
                have := Nat.mul_le_mul_left C horig
                calc C * origDim f ≤ C * (2 * f.1.dims.sum) := this
                  _ = 2 * C * f.1.dims.sum := by ring
              have h2 : (2 * C + 6) * f.1.dims.sum ≤ β * 2 ^ j * f.1.dims.sum :=
                Nat.mul_le_mul_right _ hj
              nlinarith
      exact absurd hcard (not_lt.2 hb')
    · exfalso
      refine halt (by rw [hl]; simp) hcl (lt_of_le_of_lt (hmono 18 h17) hcard)

end Exit

/-! ### The presentation part of Step G2 -/

/-- **The presentation part of Step G2** (`tensor:G2`, `tensor:degree-two-exit`): the presentation of
the first argument with an image of order at most `p^{β 2^j d}` (`presP`), otherwise of the first
argument with an alternating presentation (`altp`), otherwise `none`. -/
noncomputable def g2pC (ord : PermGrp → ℕ) (β j : ℕ) (altp : CallSt × ℕ → Option EvalQTMTInst)
    (f : CallSt) : Option EvalQTMTInst :=
  if bndP ord β j f.1 0 then some (presP j f.1 0)
  else if bndP ord β j f.1 1 then some (presP j f.1 1)
  else if bndP ord β j f.1 2 then some (presP j f.1 2)
  else if (altp (f, 0)).isSome then altp (f, 0)
  else if (altp (f, 1)).isSome then altp (f, 1)
  else altp (f, 2)

theorem g2pC_polyTime {ord : PermGrp → ℕ} (hord : ComputableInPolyTime ord PermGrp.enc encNat)
    (β j : ℕ) {altp : CallSt × ℕ → Option EvalQTMTInst}
    (haltp : ComputableInPolyTime altp (encPair encCallSt encUnary)
      (encOption EvalQTMTInst.enc)) :
    ComputableInPolyTime (g2pC ord β j altp) encCallSt (encOption EvalQTMTInst.enc) := by
  have h1 : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hb : ∀ k, ComputableInPolyTime (fun f : CallSt => bndP ord β j f.1 k) encCallSt encBool :=
    fun k => (bndP_polyTime hord β j k).comp h1
  have hp : ∀ k, ComputableInPolyTime (fun f : CallSt => some (presP j f.1 k)) encCallSt
      (encOption EvalQTMTInst.enc) :=
    fun k => (optionSome _).comp ((presP_polyTime j k).comp h1)
  have ha : ∀ k, ComputableInPolyTime (fun f : CallSt => altp (f, k)) encCallSt
      (encOption EvalQTMTInst.enc) :=
    fun k => haltp.comp (g := fun f : CallSt => (f, k)) (id'.prod (const k))
  unfold g2pC
  exact ite' (hb 0) (hp 0) (ite' (hb 1) (hp 1) (ite' (hb 2) (hp 2)
    (ite' (optionIsSome (ha 0)) (ha 0) (ite' (optionIsSome (ha 1)) (ha 1) (ha 2)))))

theorem two_pow_ge (C : ℕ) : 2 * C + 6 ≤ 2 ^ (C + 3) := by
  have h := Nat.lt_two_pow_self (n := C)
  rw [pow_add]
  norm_num
  omega

/-- **Step G2, the presentation part, with the exit property of `tensor:degree-two-exit`**
(`tensor:G2` (Step G2) and `tensor:degree-two-exit`, proof of `tensor:degree-two-exit`; the standalone form of the
field `g2p` of `W3Deep.DeepOK9` and `DeepOK8`, and of the exit property used by Step G6). There
are catalogue constants `κ`, `β` and a constant `C₁` such that for every threshold constant
`C ≥ C₁` there is a polynomial-time algorithm `g2p` such that:

* for every root parameter `R` and every dispatcher `A` whose presentation step is `g2p`, on every
  call of a run after Step G1 (satisfying the invariant, initialized, with `N ≠ 0` and irreducible
  arguments), a presentation returned by `g2p` is a degree-2 presentation with evaluation
  arguments (`G2Pres κ β C`; the field `g2p` of `W3Deep.DeepOK9`);
* (the exit property, `tensor:degree-two-exit`) on every call satisfying the invariant with `N ≠ 0`,
  irreducible arguments and listing its original spaces (`OrigListed`), if `g2p` returns `none`,
  then every argument without permuted decomposition has a large classical component
  (`G2Large C f k`, `|S/Z(S)| > T_cl = p^{C d₀}`). With Step G5 not applying
  (`¬ W7Deep.G5Paper C f k`), each such argument is a single copy of its natural module (up to
  duality and Frobenius twist, `IsClassicalLocal`).

Cited input (all already among the axioms of `GroupIso.headline`): `Cited.sims71_order`
(no CFSG) for the order test; through `W6Deep.locK` (`thm:large-component`) and `alt_pres`
(`app:matrix-alternating-realization`) also `Cited.sims71_membership`, `sims71_normalClosure`,
`sims71_pointwiseStabilizer`, `sims71_transporter`, `Cited.kl90_compositionSeries`,
`Cited.kl90_centralizer` and `Cited.jzp11_largePrimitive` (the last three depend on CFSG), and,
for the section bound of the alternating catalogue (`AltDom.sectionBound_permProd`),
`Cited.gmp17_simpleSection_bound` (depends on CFSG). No `sorry`: the alternating case is
`alt_pres`, proved from `alt_sound`. -/
theorem step_G2_pres : ∃ κ β C₁ : ℕ, ∀ C ≥ C₁, ∃ g2p : CallSt → Option EvalQTMTInst,
    ComputableInPolyTime g2p encCallSt (encOption EvalQTMTInst.enc) ∧
    (∀ (R : TRoot) (A : Algs), A.g2p = g2p →
      ∀ f J, TInv R f → Reach R A.loc A.fib f → Initialized f → ¬ ZeroN f →
        (∀ k < 3, IrredArg f k) → A.g2p f = some J → G2Pres κ β C f J) ∧
    (∀ (R : TRoot) (f : CallSt), TInv R f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) →
      OrigListed f → g2p f = none → ∀ k < 3, PrimArg f k → G2Large C f k) := by
  obtain ⟨κa, βa, Ca, altp, haltP, hsound, hcomp⟩ := alt_pres
  obtain ⟨ord, hordP, hord⟩ := GroupIso.Cited.sims71_order
  refine ⟨max 1 κa, max (max c0 18) βa, max (max (max c0 18) βa) Ca, fun C hC => ?_⟩
  set β := max (max c0 18) βa with hβ
  have hβC : β ≤ C := le_trans (le_max_left _ _) hC
  have hCa : Ca ≤ C := le_trans (le_max_right _ _) hC
  have hcb : c0 ≤ β := le_trans (le_max_left _ _) (le_max_left _ _)
  have h17 : 18 ≤ β := le_trans (le_max_right _ _) (le_max_left _ _)
  have hβa : βa ≤ β := le_max_right _ _
  have hj : 2 * C + 6 ≤ β * 2 ^ (C + 3) :=
    (two_pow_ge C).trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨g2pC ord β (C + 3) altp, g2pC_polyTime hordP β (C + 3) haltP, ?_, ?_⟩
  · intro R A hA f J hf _ _ hz hirr hJ
    rw [hA] at hJ
    unfold g2pC at hJ
    have hκ : 1 ≤ max 1 κa := le_max_left _ _
    have hsnd := hsound (max 1 κa) β C (le_max_right _ _) hβa hCa R f
    split_ifs at hJ with h0 h1 h2 ha0 ha1
    · cases hJ
      exact presP_spec hκ hβC hf hz (by norm_num) _ (card_le_of_bndP hord hf (by norm_num) h0)
    · cases hJ
      exact presP_spec hκ hβC hf hz (by norm_num) _ (card_le_of_bndP hord hf (by norm_num) h1)
    · cases hJ
      exact presP_spec hκ hβC hf hz (by norm_num) _ (card_le_of_bndP hord hf (by norm_num) h2)
    · exact hsnd 0 J hf hz (by norm_num) (hirr 0 (by norm_num)) hJ
    · exact hsnd 1 J hf hz (by norm_num) (hirr 1 (by norm_num)) hJ
    · exact hsnd 2 J hf hz (by norm_num) (hirr 2 (by norm_num)) hJ
  · intro R f hf hz hirr horig hn k hk hprim
    unfold g2pC at hn
    have hb : ∀ k < 3, bndP ord β (C + 3) f.1 k = false := by
      intro k hk
      cases h0 : bndP ord β (C + 3) f.1 0 <;> cases h1 : bndP ord β (C + 3) f.1 1 <;>
        cases h2 : bndP ord β (C + 3) f.1 2 <;> simp [h0, h1, h2] at hn
      interval_cases k <;> assumption
    have ha : ∀ k < 3, altp (f, k) = none := by
      intro k hk
      rw [hb 0 (by norm_num), hb 1 (by norm_num), hb 2 (by norm_num)] at hn
      simp only [Bool.false_eq_true, ↓reduceIte] at hn
      split_ifs at hn with ha0 ha1
      · rw [hn] at ha0; simp at ha0
      · rw [hn] at ha1; simp at ha1
      · have e0 := Option.not_isSome_iff_eq_none.1 ha0
        have e1 := Option.not_isSome_iff_eq_none.1 ha1
        interval_cases k <;> assumption
    refine exit_arg hcb h17 hj hf hz hk (hirr k hk) hprim horig
      (lt_card_of_bndP hord hf hk (hb k hk)) fun hne hcl hbig => ?_
    have := hcomp R f k hf hz hk (hirr k hk) hprim hne hcl hbig
    rw [ha k hk] at this
    exact absurd this (by simp)

end GroupIso.W11DeepG2
