import GroupIso.Deg2.R2.ConvSubstMain

/-!
# The conversion: substituting the auxiliary presentations

`rewrite:conversion` (Appendix `rewrite:conversion`, paragraphs "Transport the quotient and its
affine equation" and "Charge the conversion to the dimension it removes"), step R2(e) of
`rewrite:common-algorithm` (`rewrite:step-evaluate`), the substitution map of `transport:section`
(`transport:substituting-an-auxiliary-presentation`) and `transport:preimage-quotient`.

Every converted active factor `B = U_i` is replaced by the auxiliary module `R` of its
presentation, as a new auxiliary module selected with all its summands in each position where
`B` occurs. With `η : Ẑ₀ ↠ Z` the direct sum, over the tensor summands, of the tensor products of
the maps `q : Y ↠ B` (and `K^⊥ ↠ B^*` for dual occurrences) with identities, `N` and `P` are
pulled back to `η⁻¹(N)` and `η⁻¹(P)`, and the translations and points are lifted.

* `convDim f pres`: the total dimension of the converted factors.
* `SubstHyp`: the hypotheses: a call, `κ ≥ 3`, every converted module is an active factor that
  occurs in some tensor summand, with a presentation satisfying `PresOK` for the stabilizer bound
  `p^{c d}` of the call, and `JointOK` for `T_cl`.
* `SubstOK`: the specification: the invariants, the same group, transporter and `m`, the same
  modules except that the converted ones become auxiliary, `v' = v - c` and `b' ≤ b + 3 r c` for
  the converted dimension `c` (`transport:charge-conversion-dimension-it-removes`).
* `conv_subst` (proved): the substitution is computable in polynomial time. The algorithm is `substCall` (`Deg2/R2/ConvSubstDef.lean`), with its
  certificate `substCall_polyTime` (`Deg2/R2/ConvSubstPT.lean`) and its correctness `substOK`.
  The tensor products of the factor maps are `shapeMatR` (`Deg2/R2/ConvTensor.lean`, on lists
  `tensorMatR`, `Deg2/R2/ConvTensorL.lean`), and the transporter is preserved by the pullback
  lemma of `Deg2/R2/ConvPull.lean`.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Turing.MultiTapeTM Matrix

-- `convDim`, `SubstHyp` and `SubstOK` are in `Deg2/R2/ConvSubstDef.lean`.

/-- **The substitution of the auxiliary presentations** (proved from `substOK`,
`Deg2/R2/ConvSubstMain.lean`; Appendix `rewrite:conversion`, with `transport:section`, `transport:substituting-an-auxiliary-presentation`, and `transport:preimage-quotient`), for `r` positions. The new
call has the generators, tensor shape, positions, `m`-data and original dimension of `f`; each
converted module `i` gets the dimension, generator matrices and summands of its auxiliary module
`R`, kind `1` and a fresh parent; `N`, `P` become bases of `η⁻¹(N) = σ(N) + ker η|_{Ẑ₀}` and
`η⁻¹(P)`, where `σ` is the tensor product of the sections `S` (and `Qᵀ` on dual occurrences),
and `c`, `x`, `y` are mapped by `σ`; `b` is recomputed.

Why it is true. `η σ = 1`, `σ` maps into `Ẑ₀`, `Ẑ₀` is invariant and `η` is equivariant on it,
so `η⁻¹(N)/η⁻¹(P) ≅ N/P` equivariantly and the transporter and `m` are unchanged
(`transport:preimage-quotient`). The converted modules occur in at most `r` positions with at
most `n ≤ 3 dim B` summands each, and no fixed symbol `⊥_j` is added, so `b' ≤ b + 3 r c`; the
dimension budget holds since `n ≤ 3 dim B ≤ κ dim B`; the stabilizer images and
`transport:hereditary` come from `PresOK` and `JointOK` (a simple section of a subgroup of a
product is a section of a factor). -/
theorem conv_subst (r : ℕ) : ∃ subst : CallSt × List (Option AuxPres) → CallSt,
    ComputableInPolyTime subst (encPair encCallSt (encList (encOption encAuxPres))) encCallSt ∧
      ∀ R : RootPar, R.r = r → ∀ f pres, SubstHyp R f pres → SubstOK R f pres (subst (f, pres)) := by
  refine ⟨fun x => substCall x.1 x.2 r, substCall_polyTime r, fun R hRr f pres hs => ?_⟩
  subst hRr
  exact substOK hs

end GroupIso.Deg2.W3Convert
