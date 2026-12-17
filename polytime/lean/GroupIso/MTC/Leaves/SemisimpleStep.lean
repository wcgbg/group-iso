import GroupIso.MTC.Leaves.RestrictPolyTime
import GroupIso.MTC.Leaves.SSQAssemble

/-!
# `lem:semisimple-quotient` from the quotient map of `F`

`linear:computing-semisimple-quotient-solutions`. The proof of `lem:semisimple-quotient` has two parts:

1. **Restriction of scalars** (`lem:semisimple-quotient`): embed `F` block-diagonally in `M(2n, q)`,
   restrict scalars to `F_2`, and apply `struct:algebra` with `p = 2`. This gives the matrix
   factors of `F/J` and the quotient map `π`. Proved: `toAlgInst`, `toAlgInst_valid`,
   `toAlgInst_polyTime` and `quotOK_of_quotSpec` (`MTC/Leaves/Restrict*.lean`), with the cited
   `GroupIso.Cited.ron90_quotient`.
2. **The semisimple step** (`lem:semisimple-quotient`), `ssq_semisimple_step`: the induced involution
   in the coordinates of `π` and the lift of the answers to `F` are proved
   (`MTC/Leaves/SSQGlue*.lean`, `SSQAssemble.lean`); the computation in
   `∏_j Mat(a_j, K_j)` itself (the orbits of the involution on the simple factors, the exchanged
   pairs, the forms on the fixed factors and their isometry groups) is `starq_semisimple`
   (`MTC/Leaves/StarQ.lean`), proved from its fixed-factor case `W7MTC.starq_fixed`, itself
   proved from the form isometry problem `W8MTC.form_isom` (`lem:semisimple-quotient`), proved from
   `W8MTC.form_normal` and `W8MTC.normal_gens` (`lem:semisimple-quotient`). All proved.

`lem_semisimple_quotient_of_step` composes the two parts.
-/

namespace GroupIso.MTC.Leaves

open Turing.MultiTapeTM

/-- **The semisimple step of `lem:semisimple-quotient`**. Given an instance
`x` (`F`, an `F_q`-basis of `F`, `q = 2^f`, and `h ∈ F^×` with `h^* = h`) and the quotient map
`π : F → ∏_j Mat(a_j, K_j)` with kernel `J = rad F` in the coordinates of `struct:algebra`
(`QuotOK x Q`), one can in polynomial time find `x̄₀ ∈ (F/J)^×` with `x̄₀^* x̄₀ = h + J` or
determine that none exists, and compute generators of `U(F/J)`, all represented by lifts in `F`
(the specification `SSQInst.SpecFq`).

Reduced: the involution in the coordinates of `π` (`toStarQ`) and the lift of the answers to `F`
(`liftT`) are proved (`ssqStep_polyTime`, `ssqStep_spec`); the computation in coordinates is
`starq_semisimple`. -/
theorem ssq_semisimple_step : ∃ alg : SSQInst × AlgInst.QuotOut → SSQOut,
    ComputableInPolyTime alg (encPair SSQInst.enc AlgInst.encQuotOut) SSQInst.encOut ∧
      ∀ x Q, x.ValidFq → QuotOK x Q → x.SpecFq (alg (x, Q)) := by
  obtain ⟨core, hcoreP, hcore⟩ := starq_semisimple
  exact ⟨ssqStep core, ssqStep_polyTime hcoreP, fun x Q hx hQ => ssqStep_spec hcore x Q hx hQ⟩

/-- **`lem:semisimple-quotient`** from the semisimple step: restrict scalars
(`toAlgInst`), compute the quotient map with `struct:algebra` (`GroupIso.Cited.ron90_quotient`),
and run the semisimple step. -/
theorem lem_semisimple_quotient_of_step : ∃ alg : SSQInst → SSQOut,
    ComputableInPolyTime alg SSQInst.enc SSQInst.encOut ∧
      ∀ x : SSQInst, x.ValidFq → x.SpecFq (alg x) := by
  obtain ⟨quot, hquotP, hquot⟩ := GroupIso.Cited.ron90_quotient
  obtain ⟨step, hstepP, hstep⟩ := ssq_semisimple_step
  refine ⟨fun x => step (x, quot (toAlgInst x)), ?_, fun x hx => ?_⟩
  · exact hstepP.comp (g := fun x => (x, quot (toAlgInst x)))
      (ComputableInPolyTime.id'.prod (hquotP.comp toAlgInst_polyTime))
  · exact hstep x _ hx
      (quotOK_of_quotSpec hx.1 hx.2.2 (hquot _ (toAlgInst_valid hx.1 hx.2.2)))

end GroupIso.MTC.Leaves
