import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GExit
import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GBadPoly
import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.Steps

/-!
# The mixed general-linear pattern: the bad-tuple family

The bad-tuple family of the mixed general-linear pattern of
`tensor:affine-reduction`, when the source and the target both have a
failing triple of the marks `(x, φ)` of `tensor:mixed-general-linear-pattern` (`W21PGL.tupMG`,
`TTI2/Deep/W21PGL/GAlg.lean`).

* `gl_bad`: the bad-tuple family with the charge of the paper; proved (`W21PGL.badMG`,
  `W21PGL.badIG_ok`, `W21PGL.badMG_polyTime`, `TTI2/Deep/W21PGL/GBad.lean` and the files it
  imports).
-/

namespace GroupIso.W21PGL

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.W9Deep (tCall zeroC lcC1)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W14G7P (AltOut encAlt AltOK G7Charge)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (manyB)
open GroupIso.W20PNoFail (allPB)

/-- **The bad-tuple family of the mixed general-linear pattern** (`tensor:affine-reduction` for the mixed general-linear pattern of `tensor:pairing-coordinate-formulas`(ii), with the marks `(x, φ)` and projections `P_{x,φ} = I - x ⊗ φ` of `tensor:mixed-general-linear-pattern`, `tensor:field-quotient-alternative`(ii) and `tensor:g7-centralizer-progress`; the charge, `tensor:affine-reduction`, `tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algB` such that, for every root parameter `R` and every call `f` on which Step G7 runs
(`W12G7.G7Hyp R C f`), at the comparison `g = W9Deep.tCall C f`, if the listed translations are not
all zero, both direct tests of `tensor:affine-direct-exits` fail, exactly two pairs of arguments are
paired (`manyB`, `allPB = false`), and both the source and the target have a failing triple of
admissible marks `(x, φ)` of the shape of some orientation `i` with `B_i ≠ 0`
(`W21PGL.tupMG = true`), then `algB g` is a correct outcome (`W14G7P.AltOK`) with the charge of the
paper (`W14G7P.G7Charge`).

In the paper (`tensor:affine-reduction`): fix a failing source tuple; compute its mark transporter
`r H_0`; for each of the at most `p^{6s}` target tuples (`s` the least argument dimension; here
all three arguments have the same dimension, and a mark `(x, φ)` is determined by `2 dim A`
coordinates over `F_p`) compare the observations `ε(x) = (D_{v} + 𝕂 P_v)_v` and
`ε(α_{r^{-1}}(y))` under `H_0` by the degree-2 algorithm; the nonempty answers `u K` give the
candidate cosets `r u K`, and by `tensor:field-quotient-alternative` and
`tensor:g7-centralizer-progress` every new large natural constituent of the operator argument
`V_j` in a child has dimension at most `(63/64) dim V_j`.

Proved, as `W19Paired.paired_bad` for the marks `(x, φ)` in place of the marks of
`W18Paired.Adm`: the algorithm is `W21PGL.badMG` (the first orientation `i` with `B_i ≠ 0` and a
failing source triple of its shape, the first listed failing triple `W21PGL.failG`, and for each
listed candidate image triple of the same shape the union over the scalar triples `cs ∈ 𝕂³` of
the exact degree-2 comparisons `W21PGL.evalG` of the marks `(ξ, u, ψ)` and of the shifted projected
observations, on the module of three copies of `V_i^* ⊕ (V_j ⊗ V_l)` and three copies of
`V_j ⊕ V_j^*`, `TTI2/Deep/W21PGL/BCoord.lean`), its polynomial time is `W21PGL.badMG_polyTime`,
its correctness and the count are `W21PGL.badIG_ok` (with `W21PGL.cosG_spec`; a mark of the shape
has `d_i + d_j = 2 d_i` prime-field coordinates, so there are at most `p^{6 d_i}` candidate
images), and the progress of the children is `W21PGL.natSmall_ofG`. The hypotheses `zeroC`,
`exitC`, `exitIB`, `allPB` and the test of the target are not used. Deviation (equivalent), as in
`W19Paired.paired_bad`: one exact comparison in `H` per scalar triple, combined by
`transport:union`, in place of the mark transporter followed by the comparison modulo `𝕂 P_v`
under `H_0`. -/
theorem gl_bad : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algB : CallSt → AltOut,
    ComputableInPolyTime algB encCallSt encAlt ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → manyB C (tCall C f).1 = true →
      allPB C (tCall C f).1 = false →
      tupMG C (tCall C f).1 (tCall C f).1.x = true →
      tupMG C (tCall C f).1 (tCall C f).1.y = true →
      AltOK R (tCall C f) (algB (tCall C f)) ∧
        ((algB (tCall C f)).1 = none →
          G7Charge C (tCall C f) (locOf (tCall C f) (algB (tCall C f)).2)) := by
  obtain ⟨C₀, h2⟩ := GroupIso.Deg2.transport_degree_two_evaluation 2 0 0
  obtain ⟨alg2, h2p, h2s⟩ := h2 C₀ le_rfl
  refine ⟨lcC1, fun C hC => ⟨badMG alg2 C, badMG_polyTime hC h2p,
    fun R f hf _ _ _ hm _ htx _ => ?_⟩⟩
  obtain ⟨i, hi, hpi, htp, he⟩ := badMG_eq (alg2 := alg2) htx
  rw [he]
  exact badIG_ok h2s hC hf hm hi hpi htp

end GroupIso.W21PGL
