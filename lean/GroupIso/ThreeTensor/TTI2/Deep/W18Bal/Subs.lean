import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadGlue
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.InjGlue
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.FSys
import GroupIso.Deg2.Ctrl.Main

/-!
# The balanced one-pair pattern: the bad-tuple family and the injective field-value maps

The two cases of the balanced one-pair pattern of `tensor:affine-reduction`
that the proof of `W17Bal.bal_vals` (`TTI2/Deep/W17Bal/Vals.lean`) treats separately:

* `bal_bad`: the bad-tuple family, when both tensors have a failing triple of marks (`tensor:affine-reduction`); proved (`W18Bal.badWith`, `W18Bal.badI_ok`, `TTI2/Deep/W18Bal/Bad*.lean`, with
  `transport:degree-two-evaluation`) from the elementary sub-step `W18Bal.bad_natSmall` (the
  progress of the children, `tensor:g7-centralizer-progress` with
  `tensor:field-quotient-alternative`(ii));
* `bal_inj`: the injective field-value maps (zero kernel), when no triple fails and every nonzero
  mark of the source and of the target has a quotient value outside `𝕂` (`tensor:affine-reduction`,
  the second case of `tensor:g7-field-value-exits`); proved
  (`W18Bal.injWith`, `W18Bal.injI_ok`, `TTI2/Deep/W18Bal/Inj*.lean`) from `W18Bal.inj_cands`
  (the candidate actions on the marks of `V_i`): for each candidate, the coset of the elements
  with this action (a comparison of degree one), the trivial evaluation presentation of `V_i`
  under its group and Step G2 on the restricted comparison, and `transport:union`;
* `inj_cands`: the candidate actions on the marks of `V_i` from the pairs `(θ, κ)` (`tensor:g7-field-value-exits`); proved (`TTI2/Deep/W18Bal/FCov.lean`, `FCands.lean`, `FSys.lean`) from the
  algorithmic sub-step `W18Bal.g7_field_sys` (the construction of the compatible field-value maps
  of `tensor:compatible-field-quotients`, `tensor:putting-field-values-one-field`): the covariance
  `λ_y ∘ h = κ θ λ_x` modulo `𝕂` (`W18Bal.cov_abs`, `W18Bal.op_rel`), the injectivity of `λ_y`
  modulo `𝕂` (`W18Bal.good_of_lam`), and one linear system per pair (`W18Bal.candsG_spec`).

The other cases of the field-value maps are proved in `TTI2/Deep/W18Bal/ZCall.lean`: the kernel of
the field-value map modulo `𝕂` is the set `W18Bal.zSet` of marks with a scalar, a proper nonzero
kernel gives one coset of a proper subgroup (`W18Bal.kerOut_ok`), and a kernel that is zero for
exactly one tensor gives emptiness (`W18Bal.zEmpty_ok`).

Both statements keep all the hypotheses of `W17Bal.bal_vals` (the call reaches Step G7, the direct
tests have failed, the pattern is the balanced one-pair pattern, the source and the target lie
outside the explicitly tested domain, have the same result of the tuple tests and have a mark with a
nonzero quotient-value map) and add the hypotheses of their case.
-/

namespace GroupIso.W18Bal

open Matrix Turing.MultiTapeTM
open GroupIso.W17Bal
open GroupIso.Deg2.Alg (CallSt encCallSt tr pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL tCall zeroC lcC1)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W14G7P (AltOut encAlt AltOK G7Charge)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (pairB balB)
open GroupIso.W16Jz (commSub)
open GroupIso.W16T3b (lamM)

/-- **Every mark of the tensor `t` with a scalar is zero** at the call `g`: for the paired
arguments `j`, `l` other than the unpaired argument `i` (`B_i ≠ 0`), every representation `ρ` of
the call and the setting of `W17Bal.Bridge` (`D̂ = W12Cubic.Dh`, `N₀` the first listed basis vector
of `B_i`), the only mark `ξ` of `V_i` with a scalar `c ∈ 𝕂`, `3 rank(T(ξ) - c N₀) < d_j`
(`W18Bal.zSet`), is `ξ = 0`. When no triple fails, `zSet` is the kernel of the field-value map
modulo `𝕂` (`W18Bal.zSub`, `tensor:compatible-field-quotients`), so this says that the field-value map modulo `𝕂`
is injective. -/
def zeroP (C : ℕ) (g : CallSt) (t : FVec) : Prop :=
  ∀ i < 3, pairB C g.1 i = true → ∀ (_ : Fact g.1.field.p.Prime)
    (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)),
    g.1.RepOK (decFp g.1.field.p) ρ →
    ∀ ξ ∈ zSet (Dh C g ρ) (ρ (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)), ξ = 0

/-- **The bad-tuple family of the balanced one-pair pattern** (`tensor:affine-reduction` for one pair
with a smaller or equal unpaired argument, with `tensor:balanced-pairing-contractions`, `tensor:field-quotient-alternative` and
`tensor:g7-centralizer-progress`; the charge, `tensor:affine-reduction`, `tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algB` such that, for every root parameter `R` and every call `f` on which Step G7 runs,
at the comparison `g = W9Deep.tCall C f`, in the balanced one-pair pattern (`balB`) after the
direct tests, with the source and the target outside the explicitly tested domain (`inOmA`), each
with a mark with a nonzero quotient-value map (`nzA`), if both the source and the target have a
triple of marks failing the test (`tupA`: the tuple algebra `⟨𝕂, T(ξ) N₀^{-1} : ξ ∈ S⟩` has no
field quotient whose annihilator has dimension at least `f (a - ⌊a/32⌋)`), then `algB g` is a
correct outcome (`W14G7P.AltOK`) with the charge of the paper (`W14G7P.G7Charge`).

In the paper (`tensor:affine-reduction`): fix a failing source triple `S`; by
`tensor:field-quotient-alternative`(ii) every natural module of the centralizer of its operators
on `V_j` has prime-field dimension at most `f (a - ⌊a/32⌋) ≤ (63/64) f a`. Compute its mark
transporter `r H₀` in `H`, and for each of the at most `p^{3 d_i}` target triples the degree-`2`
comparison of the observations `ε(x)` and `ε(α_{r^{-1}}(y))` (the operators modulo `𝕂`, `tensor:affine-reduction`) under `H₀`; the nonempty answers `u K` give the candidate cosets `r u K` of the
stabilizer `K ≤ H₀ < H` (the marks include a nonzero vector of the irreducible `V_i`), with the
whole tensor equation retained (`(tensor:restricted-call)`): at most `p^{6 c}` cosets, `c` the least
current dimension (`d_i` here), and by `tensor:g7-centralizer-progress` every new large natural
constituent of `V_j` in each child has dimension at most `63/64` of `dim V_j`
(`W14G7P.TupleCharge`, with `W14G7P.NatSmall` on the argument `j`).

Proved: the algorithm is `W18Bal.badWith` (the first listed failing source triple, and for each
listed candidate image one degree-2 comparison of the marks and of the contractions modulo the
invariant pairings, `W18Bal.cosB`, by `transport:degree-two-evaluation`); its correctness and the
count are `W18Bal.badI_ok`, and the progress of the children is the elementary sub-step
`W18Bal.bad_natSmall`. Deviation (equivalent): instead of the mark transporter `r H₀` followed by
the comparison under `H₀`, one degree-2 comparison of the marks together with the observations is
made for each candidate image triple (as in Step T2); the nonempty answers are the same cosets.
The count proved is at most `p^{3 d_i}` cosets (one per target triple of `V_i`), which is within
the bound `p^{6c}` of `W14G7P.TupleCharge` since `c = d_i` here. -/
theorem bal_bad : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algB : CallSt → AltOut,
    ComputableInPolyTime algB encCallSt encAlt ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → balB C (tCall C f).1 = true →
      inOmA C (tCall C f).1 (tCall C f).1.x = false →
      inOmA C (tCall C f).1 (tCall C f).1.y = false →
      nzA C (tCall C f) (tCall C f).1.x → nzA C (tCall C f) (tCall C f).1.y →
      tupA C (tCall C f).1 (tCall C f).1.x = true →
      tupA C (tCall C f).1 (tCall C f).1.y = true →
      AltOK R (tCall C f) (algB (tCall C f)) ∧
        ((algB (tCall C f)).1 = none →
          G7Charge C (tCall C f) (locOf (tCall C f) (algB (tCall C f)).2)) := by
  obtain ⟨CN, hN⟩ := bad_natSmall
  obtain ⟨C₀, h2⟩ := GroupIso.Deg2.transport_degree_two_evaluation 2 0 0
  obtain ⟨alg2, h2p, h2s⟩ := h2 C₀ le_rfl
  refine ⟨max GroupIso.W9Deep.lcC1 CN, fun C hC => ?_⟩
  have hC1 : GroupIso.W9Deep.lcC1 ≤ C := le_trans (le_max_left _ _) hC
  have hCN : CN ≤ C := le_trans (le_max_right _ _) hC
  refine ⟨badWith alg2 C, badWith_polyTime hC1 h2p,
    fun R f hf hz hx h1 hb hox hoy hnx hny htx _ => ?_⟩
  obtain ⟨i, hi, hpi, hpo, -, -⟩ := balB_unique hb
  rw [badWith_eq hi hpi hpo]
  exact badI_ok h2s hC1 hf hb hi hpi hpo (by rw [← tupA_eq hi hpi hpo]; exact htx)
    (fun hF ρ hρ S hS gs hgs hgrp u σ hσ hσH =>
      hN C hCN R f hf hz hx h1 hb hox hoy hnx hny i hi hpi hF ρ hρ S hS gs hgs hgrp u σ hσ hσH)

/-- **The candidate actions on the marks of the unpaired argument** (the first part of the
injective case of `tensor:g7-field-value-exits`, with
`tensor:compatible-field-quotients`, and `tensor:balanced-pairing-contractions`, as used in `tensor:affine-reduction`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `cands` listing lists of vectors such that, for every root parameter `R` and every call
`f` on which Step G7 runs, at the comparison `g = W9Deep.tCall C f`, under the hypotheses of
`W18Bal.bal_inj` (the balanced one-pair pattern after the direct tests, the source and the target
outside the explicitly tested domain, with nonzero quotient-value maps, no failing triple, and
field-value maps modulo `𝕂` that are injective, `zeroP`), for the unpaired argument `i`
(`B_i ≠ 0`), every representation `ρ` of the call and every solution `h` of the comparison (an
element of the transporter `tr g`), some listed candidate `c ∈ cands g` lists the action of `h` on
the marks of `V_i`: its `t`-th vector is `ρ_i(h)^{-T} e_t` for each unit vector `e_t`.

In the paper: construct the compatible field-value maps `λ_x`, `λ_y : V_i → 𝕃/𝕂` into one field
`𝕃` (`tensor:compatible-field-quotients` with `tensor:balanced-pairing-contractions`; the same
deterministically constructed prime-power extensions for the two tensors; reject unequal common
field degrees); every solution satisfies `λ_y ∘ h = κ θ λ_x` for one Frobenius automorphism `θ`
of `𝕃` and one pairing multiplier `κ ∈ 𝕂^×` (the field quotients are carried by the conjugation by
`h_j`, and modulo `𝕂` the maps are unchanged by the pairing translations, `tensor:affine-reduction`).
Since `λ_y` is injective, each of the at most `[𝕃 : F_p] (|𝕂| - 1) ≤ p^{O(d)}` pairs `(θ, κ)`
determines at most one action on the marks, found by linear algebra over `F_p`
(`λ_y(M e_t) = κ θ λ_x(e_t)`).

Proved from the algorithmic sub-step `W18Bal.g7_field_sys` (the field `𝕃 ≤ Mat_L(F_p)`, the list
of the embedded elements of `𝕂`, and the compatible systems `λ_x`, `λ_y`): the candidates are
`W18Bal.injCands` (for each listed `κ` and each `j < L²`, one linear system per unit vector in the
additive quotient by the embedded `𝕂`, `W18Bal.candsG`); the covariance
`λ_y(h ξ) = ε(β') λ_x(ξ)^{p^j} + ε(s_ξ)` follows from the conjugation of the tuple algebras by
`A(h)` with the pairing translations (`W18Bal.op_rel`, `W18Bal.compSys_pull`) and the uniqueness
of compatible systems up to one Frobenius power (`W17FMaps.compSys_unique`, in `W18Bal.cov_abs`);
`zeroP` makes `λ_y` injective modulo the embedded `𝕂` (`W18Bal.good_of_lam`); and
`W18Bal.candsG_spec` concludes. -/
theorem inj_cands : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ cands : CallSt → List (List FVec),
    ComputableInPolyTime cands encCallSt (encList (encList QTMTInst.encFVec)) ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → balB C (tCall C f).1 = true →
      inOmA C (tCall C f).1 (tCall C f).1.x = false →
      inOmA C (tCall C f).1 (tCall C f).1.y = false →
      nzA C (tCall C f) (tCall C f).1.x → nzA C (tCall C f) (tCall C f).1.y →
      tupA C (tCall C f).1 (tCall C f).1.x = false →
      tupA C (tCall C f).1 (tCall C f).1.y = false →
      zeroP C (tCall C f) (tCall C f).1.x → zeroP C (tCall C f) (tCall C f).1.y →
      ∀ i < 3, pairB C (tCall C f).1 i = true →
      ∀ (_ : Fact (pOf (tCall C f)).Prime)
        (ρ : (i : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d i))
          (Fin ((tCall C f).1.d i)) (ZMod (pOf (tCall C f)))),
        (tCall C f).1.RepOK (decFp (pOf (tCall C f))) ρ →
        ∀ σ ∈ tr (tCall C f) (tCall C f).1.m, ∀ h : (tCall C f).1.H, h.1 = σ →
          ∃ c ∈ cands (tCall C f), ∀ t : Fin ((tCall C f).1.d i),
            (ρ i h)⁻¹ᵀ *ᵥ Pi.single t 1 =
              decVec (decFp (pOf (tCall C f))) ((tCall C f).1.d i) (c.getD t []) := by
  obtain ⟨CF, hF⟩ := g7_field_sys
  refine ⟨max lcC1 CF, fun C hC => ?_⟩
  have hC1 : lcC1 ≤ C := le_trans (le_max_left _ _) hC
  obtain ⟨fs, hfp, hfs⟩ := hF C (le_trans (le_max_right _ _) hC)
  refine ⟨injCands fs C, injCands_polyTime hC1 hfp,
    fun R f hf hz hx h1 hb _ _ _ _ htx hty _ hzy i hi hpi _ ρ hρ σ0 hσ0 h0 hh0 => ?_⟩
  obtain ⟨i', -, -, hpo'', -, -⟩ := balB_unique hb
  have hii : i = i' := by
    by_contra hne
    have := hpo'' i hi hne
    rw [hpi] at this
    exact Bool.noConfusion this
  have hpo' : ∀ k < 3, k ≠ i → pairB C (tCall C f).1 k = false := fun k hk hki =>
    hpo'' k hk (hii ▸ hki)
  rw [injCands_eq hi hpi hpo']
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have hirr : ∀ k < 3, IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  have hS := setting_g hg hC1 hρ hirr (irrOn_g hC1 hf hρ) hpi
  have hneed := three_sub_needT_lt hg hC1 hρ hirr hS
  obtain ⟨N', hN, hN'⟩ := exists_inv hS
  obtain ⟨K, hK, ε, hes1, hes2, hsys⟩ := hfs R f hf hz hx h1 hb htx hty i hi hpi ρ hρ
  obtain ⟨sysx, sysy⟩ := hsys N' hN hN'
  -- the solution `h`: `ρ_h x + c(h) = y` with `c(h) ∈ J(Z)`
  obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
  obtain ⟨h', hh', hT⟩ := (GroupIso.W15Alt.mem_tr_iff hg hρ hch σ0).1 hσ0
  have hhh : h0 = h' := Subtype.ext (hh0.trans hh'.symm)
  have hJ := (mem_jSpan_iff hg hC1 hρ hirr hi hpo' (ch h')).1 (hf.input.2 ρ hρ ch hch h')
  set Tx := slcN (tCall C f).1.d i (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D (tCall C f).1.x) with hTx
  set Ty := slcN (tCall C f).1.d i (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D (tCall C f).1.y) with hTy
  have hTy' : Ty = act (ρ i) (ρ (othJ i)) (ρ (othL i)) h' Tx + slcN (tCall C f).1.d i (ch h') := by
    rw [hTy, ← hT, slcN_add, slcN_L hg.shape hi ρ h']
  obtain ⟨β, hβ, ht, hrel⟩ := op_rel (Cm := ρ i) hS hN hN' h' Tx (slcN (tCall C f).1.d i (ch h')) hJ
  rw [← hTy'] at hrel
  -- the covariance `λ_y(h ξ) = ε(β') λ_x(ξ)^{p^j} + ε(s_ξ)`
  have ha : ∀ w, (ρ i h'⁻¹)ᵀ *ᵥ ((ρ i h')ᵀ *ᵥ w) = w := fun w => mark_surj (ρ i) h' w
  have ha' : ∀ v, (ρ i h')ᵀ *ᵥ ((ρ i h'⁻¹)ᵀ *ᵥ v) = v := fun v => by
    simpa using mark_surj (ρ i) h'⁻¹ v
  obtain ⟨β', j, hj, hcov⟩ := cov_abs (O := fun ξ => con Tx ξ * N')
    (O' := fun ξ => con Ty ξ * N') (a := fun ξ => (ρ i h'⁻¹)ᵀ *ᵥ ξ)
    (ainv := fun w => (ρ i h')ᵀ *ᵥ w) (by omega) hK
    (GroupIso.W16Jz.mul_inv_hom (ρ (othJ i)) h') (GroupIso.W16Jz.inv_mul_hom (ρ (othJ i)) h')
    (fun x hx => by simpa using conj_mem_comm hS h'⁻¹ hx) hβ ht hrel ha ha'
    (fun w hw e => hw (by rw [← ha w]; exact (congrArg _ e).trans (Matrix.mulVec_zero _)))
    (fun v hv e => hv (by rw [← ha' v]; exact (congrArg _ e).trans (Matrix.mulVec_zero _)))
    sysx sysy
  -- injectivity of `λ_y` modulo `ε(𝕂)` and the candidates
  have hinj : ∀ (u : Fin ((tCall C f).1.d i) → ZMod (tCall C f).1.field.p) (c : commSub (Dh C (tCall C f) ρ) (ρ (othJ i))),
      lamM (tCall C f).1.field.p (fs (tCall C f)).1 ((tCall C f).1.d i) (fs (tCall C f)).2.2.2 u =
        ((ε c : K) : Matrix (Fin (fs (tCall C f)).1) (Fin (fs (tCall C f)).1) (ZMod (tCall C f).1.field.p)) → u = 0 := by
    intro u c he
    by_contra hu
    exact hu (hzy i hi hpi inferInstance ρ hρ u ⟨c, c.2, good_of_lam hN' hneed sysy hu c he⟩)
  obtain ⟨c, hcm, hcv⟩ := candsG_spec hes1 hes2 hinj
    (fun t => (ρ i h'⁻¹)ᵀ *ᵥ Pi.single t 1) β' hj (fun t => by
      obtain ⟨s, hs⟩ := hcov (Pi.single t 1) (by simp)
      exact ⟨s, by rw [← GroupIso.W16T3b.lamM_single]; exact hs⟩)
  refine ⟨c, hcm, fun t => ?_⟩
  rw [hcv t, hhh, Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one] :
    ρ i h'⁻¹ * ρ i h' = 1)]

/-- **The injective field-value maps of the balanced one-pair pattern** (`tensor:affine-reduction` for
one pair with a smaller or equal unpaired argument, with `tensor:compatible-field-quotients`,
`tensor:balanced-pairing-contractions`, and the second case of
`tensor:g7-field-value-exits`, proof of `tensor:g7-field-value-exits`, with `transport:degree-two-evaluation`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algI` such that, for every root parameter `R` and every call `f` on which Step G7 runs,
at the comparison `g = W9Deep.tCall C f`, in the balanced one-pair pattern (`balB`) after the
direct tests, with the source and the target outside the explicitly tested domain (`inOmA`), each
with a mark with a nonzero quotient-value map (`nzA`), if neither the source nor the target has a
failing triple (`tupA = false`) and every nonzero mark of the source and of the target has a
quotient value outside `𝕂` (`zeroP`: the field-value maps modulo `𝕂` are injective), then
`algI g` is a correct outcome (`W14G7P.AltOK`) with the charge of the paper (`W14G7P.G7Charge`).

In the paper (`tensor:affine-reduction`, `tensor:g7-field-value-exits`): construct the compatible field-value maps
`λ_x`, `λ_y : V_i → 𝕃/𝕂` into one field `𝕃` (`tensor:compatible-field-quotients`, the same
deterministically constructed extensions for both tensors); reject unequal common field degrees;
every solution satisfies `λ_y ∘ h = κ θ λ_x` for one Frobenius automorphism `θ` of `𝕃` and one
pairing multiplier `κ ∈ 𝕂^×`. For each of the at most `[𝕃 : F_p] (|𝕂| - 1)` pairs `(θ, κ)`, the
degree-`2` algorithm computes the transporter `u_{θ,κ} K_{θ,κ}` of this linear condition; by
injectivity `K_{θ,κ}` fixes `V_i` pointwise, so under it the tensor has at most two active factors
and `transport:degree-two-evaluation` solves the full affine comparison in the coset. The union of
these complete answers (`(tensor:union-return)`) is a complete answer: emptiness or a complete
degree-`2` answer, with no candidate coset.

Proved from `W18Bal.inj_cands` (the candidate actions on the marks of `V_i`, itself proved from
the algorithmic sub-step `W18Bal.g7_field_sys`): the algorithm is `W18Bal.injWith` (`TTI2/Deep/W18Bal/InjGlue.lean`). For each candidate it
computes the coset of the elements of `H` with this action (`W18Bal.evalInstF`, a comparison of
degree one, by `transport:degree-two-evaluation`); its group fixes `V_i` pointwise, so the
restricted comparison (`W5Deep.rCall`) has the presentation of Step G2 with the catalogue
`R_0 = V_i` of trivial image (`W18Bal.trivPres`), solved by Step G2 (`step_G2_solve`, from
`transport:degree-two-evaluation` and the cited `sims71_succinctGens`); the answers are combined
by `transport:union` (`W18Bal.injOut_post`, `W18Bal.injI_ok`). Deviation (equivalent): the paper
computes the coset `u_{θ,κ} K_{θ,κ}` of the linear condition `λ_y ∘ h = κ θ λ_x`; here the coset of
the action on `V_i` it determines is computed, which is the same coset. -/
theorem bal_inj : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algI : CallSt → AltOut,
    ComputableInPolyTime algI encCallSt encAlt ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → balB C (tCall C f).1 = true →
      inOmA C (tCall C f).1 (tCall C f).1.x = false →
      inOmA C (tCall C f).1 (tCall C f).1.y = false →
      nzA C (tCall C f) (tCall C f).1.x → nzA C (tCall C f) (tCall C f).1.y →
      tupA C (tCall C f).1 (tCall C f).1.x = false →
      tupA C (tCall C f).1 (tCall C f).1.y = false →
      zeroP C (tCall C f) (tCall C f).1.x → zeroP C (tCall C f) (tCall C f).1.y →
      AltOK R (tCall C f) (algI (tCall C f)) ∧
        ((algI (tCall C f)).1 = none →
          G7Charge C (tCall C f) (locOf (tCall C f) (algI (tCall C f)).2)) := by
  obtain ⟨CI, hI⟩ := inj_cands
  obtain ⟨C₀, h2⟩ := GroupIso.Deg2.transport_degree_two_evaluation 2 0 0
  obtain ⟨alg2, h2p, h2s⟩ := h2 C₀ le_rfl
  obtain ⟨CG, hG⟩ := GroupIso.ThreeTensor.TTI2.step_G2_solve 1 0
  refine ⟨max GroupIso.W9Deep.lcC1 (max CI CG), fun C hC => ?_⟩
  have hC1 : GroupIso.W9Deep.lcC1 ≤ C := le_trans (le_max_left _ _) hC
  obtain ⟨cands, hcp, hcs⟩ := hI C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  obtain ⟨g2s, hg2p, hg2s⟩ := hG C (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC)
  refine ⟨injWith alg2 g2s cands C, injWith_polyTime hC1 h2p hg2p hcp,
    fun R f hf hz hx h1 hb hox hoy hnx hny htx hty hzx hzy => ?_⟩
  obtain ⟨i, hi, hpi, hpo, -, -⟩ := balB_unique hb
  rw [injWith_eq hi hpi hpo]
  exact injI_ok h2s hg2s (GroupIso.W9Deep.tinv_tCall hf.inv C) hi
    (GroupIso.W13G7.pos_of_not_zeroN hf.inv hf.nz hi)
    (hcs R f hf hz hx h1 hb hox hoy hnx hny htx hty hzx hzy i hi hpi)

end GroupIso.W18Bal
