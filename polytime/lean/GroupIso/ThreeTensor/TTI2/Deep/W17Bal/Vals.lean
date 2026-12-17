import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.ZeroCall
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.Glue

/-!
# The balanced one-pair pattern: the bad-tuple family and the field-value maps

The last part of the balanced one-pair pattern of `tensor:affine-reduction`
(`tensor:affine-reduction`): the inputs whose source and target both lie outside the explicitly
tested domain of `TTI2/Deep/W17Bal/Main.lean`, have the same result of the tuple tests
(`W17Bal.tupA`, `TTI2/Deep/W17Bal/TupAlg.lean`) and, as is proved for such inputs, each have a
mark with a nonzero quotient-value map (`W17Bal.nzA`, `TTI2/Deep/W17Bal/ZeroCall.lean`).

* `bal_vals`: the bad-tuple family when both tensors have a failing triple
  (`tensor:field-quotient-alternative`(ii), `tensor:g7-centralizer-progress`), and the field-value
  maps when neither has one (`tensor:compatible-field-quotients`, `tensor:g7-field-value-exits`).
  Reduced (`TTI2/Deep/W18Bal/`) to the algorithmic sub-step `W18Bal.g7_field_sys` (the
  construction of the compatible field-value maps of `tensor:compatible-field-quotients`) and the
  elementary sub-step `W18Bal.bad_natSmall` (the progress of the children of the bad-tuple
  family). The bad-tuple family is `W18Bal.bal_bad` (proved from `W18Bal.bad_natSmall`), the
  injective field-value maps are `W18Bal.bal_inj` (proved from `W18Bal.inj_cands`, the candidate
  actions on the marks of the unpaired argument, itself proved from `W18Bal.g7_field_sys`); the
  kernel of
  the field-value map modulo `𝕂` is the set of marks with a scalar (`W18Bal.zSet`), and a proper
  nonzero kernel (one coset, `W18Bal.kerOut_ok`) and a kernel zero for exactly one tensor
  (emptiness, `W18Bal.zEmpty_ok`) are proved.
-/

namespace GroupIso.W17Bal

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.W9Deep (tCall zeroC)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (ExtOut encExtOut ExtOK balB)

/-- **The bad-tuple family and the field-value maps of the balanced one-pair pattern**
(`tensor:affine-reduction` for one pair with a smaller or equal unpaired
argument, with `tensor:balanced-pairing-contractions`, `tensor:field-quotient-alternative`, `tensor:g7-centralizer-progress`, `tensor:compatible-field-quotients` and
`tensor:g7-field-value-exits`; the charges `tensor:affine-reduction` and `tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algR` such that, for every root parameter `R` and every call `f` on which Step G7 runs,
at the comparison `g = W9Deep.tCall C f`, in the balanced one-pair pattern (`balB`) after the
direct tests, if

* neither the source nor the target lies in the explicitly tested domain (`inOmA = false`: some
  mark `ξ` of the unpaired argument has no scalar `c ∈ 𝕂 = End_D(V_j)` with
  `3 rank(T(ξ) - c N₀) < d_j`),
* the tuple tests of the source and the target agree (`tupA` tests whether some triple of marks
  `S` has a tuple algebra `⟨𝕂, T(ξ) N₀^{-1} : ξ ∈ S⟩` without a field quotient whose annihilator
  has dimension at least `f (a - ⌊a/32⌋)`; so either both tensors have such a failing triple or
  neither has one), and
* the source and the target each have a mark with a nonzero quotient-value map (`nzA`: some mark
  `ξ` such that every field quotient `φ` of `⟨𝕂, T(ξ) N₀^{-1}⟩` with such an annihilator maps
  `T(ξ) N₀^{-1}` outside `φ(𝕂)`),

then `algR g` meets `W16Pair.ExtOK`. Here `f = dim_{F_p} 𝕂`, `a = d_j / f` is the
`𝔽`-dimension of `V_j`, and `d_j = f a`.

This is the statement of `W16Pair.balanced_alt` restricted to these inputs: the rest is proved in
`TTI2/Deep/W17Bal/` (unequal tuple tests give emptiness, `W17Bal.tupEmpty_ok`, and the last
hypothesis holds on every input outside the explicitly tested domain, `W17Bal.nzA_of`). In the
paper the two remaining cases are:

* both tensors have a failing triple (`tensor:affine-reduction`): fix a failing source triple, compute
  its mark transporter `r H₀` and, for each of the at most `p^{6s}` target triples, the degree-`2`
  comparison of the observations `ε(x)`, `ε(α_{r^{-1}}(y))`; the nonempty answers are the bad-tuple
  family, with the charge `W14G7P.TupleCharge` (`tensor:field-quotient-alternative`(ii) and
  `tensor:g7-centralizer-progress`: every new large natural constituent of `V_j` has dimension at
  most `f (a - ⌊a/32⌋) ≤ (63/64) f a`);
* no tensor has a failing triple (`tensor:affine-reduction`): the compatible field-value maps (into a
  field of degree `lcm` of the singleton degrees over `𝔽`); unequal common field degrees give
  emptiness, and otherwise `tensor:g7-field-value-exits` gives one proper-subgroup coset or a
  complete degree-`2` answer. By `nzA` the field-value maps of the source and the target are
  nonzero: the case of zero quotient-value maps (`tensor:affine-reduction`) does not occur here.

Reduced to `W18Bal.bal_bad` (the bad-tuple family, proved from the elementary sub-step
`W18Bal.bad_natSmall`) and `W18Bal.bal_inj` (the field-value maps modulo `𝕂` of the source and
the target are injective; proved from `W18Bal.inj_cands`, the candidate actions on the marks of
`V_i`, which is proved from the algorithmic sub-step `W18Bal.g7_field_sys` (the compatible
field-value maps), by one comparison of degree one per candidate, the trivial
evaluation presentation of `V_i` under the group of the coset, Step G2 and `transport:union`)
through the dispatch `W18Bal.valsWith`
(`W18Bal.valsWith_ok`). When no triple fails, the kernel of the field-value map
modulo `𝕂` is the set `W18Bal.zSet` of marks with a scalar `c ∈ 𝕂`, `3 rank(T(ξ) - c N₀) < d_j`
(`W18Bal.zSub`), computed without the common field and carried by every solution to that of the
target; it is not everything since the source lies outside the domain. If it is zero for exactly
one tensor the transporter is empty (`W18Bal.zEmpty_ok`); if it is nonzero for the source, the
subspace transporter of `transport:frames` gives emptiness or one coset of a proper subgroup
(`W18Bal.kerOut_ok`, `tensor:g7-field-value-exits`). -/
theorem bal_vals : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algR : CallSt → ExtOut,
    ComputableInPolyTime algR encCallSt encExtOut ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → balB C (tCall C f).1 = true →
      inOmA C (tCall C f).1 (tCall C f).1.x = false →
      inOmA C (tCall C f).1 (tCall C f).1.y = false →
      tupA C (tCall C f).1 (tCall C f).1.x = tupA C (tCall C f).1 (tCall C f).1.y →
      nzA C (tCall C f) (tCall C f).1.x → nzA C (tCall C f) (tCall C f).1.y →
      ExtOK R C f (algR (tCall C f)) := by
  obtain ⟨CB, hB⟩ := GroupIso.W18Bal.bal_bad
  obtain ⟨CI, hI⟩ := GroupIso.W18Bal.bal_inj
  obtain ⟨C₀, hfr⟩ := GroupIso.Deg2.transport_frames 2 0 0 1
  obtain ⟨fr, hfrp, hfrs⟩ := hfr C₀ le_rfl
  refine ⟨max GroupIso.W9Deep.lcC1 (max CB CI), fun C hC => ?_⟩
  have hC1 : GroupIso.W9Deep.lcC1 ≤ C := le_trans (le_max_left _ _) hC
  obtain ⟨algB, hBp, hBs⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  obtain ⟨algI, hIp, hIs⟩ := hI C (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC)
  refine ⟨GroupIso.W18Bal.valsWith algB algI fr C,
    GroupIso.W18Bal.valsWith_polyTime hC1 hBp hIp hfrp,
    fun R f hf hz hx h1 hb hox hoy he hnx hny => ?_⟩
  exact GroupIso.W18Bal.valsWith_ok hC1 hfrs hf hb hox he
    (fun htx hty => hBs R f hf hz hx h1 hb hox hoy hnx hny htx hty)
    (fun htx hty hzx hzy => hIs R f hf hz hx h1 hb hox hoy hnx hny htx hty hzx hzy)

end GroupIso.W17Bal
