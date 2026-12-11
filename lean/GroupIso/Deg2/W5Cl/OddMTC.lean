import GroupIso.MTC.Alg.W6.Glue
import GroupIso.Deg2.W5Cl.OddMTC.Transfer
import GroupIso.Deg2.W5Cl.OddMTC.Norm

/-!
# Matrix tuple congruence over `F_p`, `p` odd, as a coset

The paper's own odd-characteristic matrix tuple congruence algorithm, as used by the classical
solver in odd characteristic (`transport:two-reductions-before-solving-matrices`: "For odd characteristic use the same
matrix-pair reduction and the represented-algebra norm solver of
Subsection~`linear:unitary-norm-construction`"; `family:projected-equation-construction`: "In odd characteristic, apply the
augmented-equivalence reduction of Subsection~`linear:framework-reduction`, whose paired-algebra
identities are characteristic-independent, and then the represented-algebra norm and
unitary-generator construction of Subsection~`linear:unitary-norm-construction` … Thus the matrix
transporter is exactly `aS`"). The construction:

* the reduction to the `*`-algebra `F` and the norm equation `x^* x = h` (Subsection
  `linear:framework-reduction`; the paired-algebra identities and the
  equivalence step by `struct:corner-isomorphism` do not depend on the characteristic), with the
  solution set `U(F) x₀` (`linear:framework-reduction`);
* the odd-characteristic semisimple step and lifting (`linear:represented-algebra-outputs`): the same matrix factors
  and matrix-unit construction, the normal forms of symmetric, alternating and Hermitian forms by
  enumeration (`linear:represented-algebra-outputs`), generators of the full isometry group by recursion on a nondegenerate
  line or hyperbolic pair (`linear:represented-algebra-outputs`), and the lifting through the radical with
  `y + J^{i+1} = δ(x)/2` (`linear:represented-algebra-outputs`), in total time `p^{O(m)} poly(insize, log p)`.

This is a result of the paper (not a citation; the paper follows the reductions of [IQ19,
Sections 3.3–3.5], `linear:framework-reduction`, but proves the steps), the odd-characteristic
sibling of `MTC.Alg.matrix_tuple_coset` (characteristic `2`, `MTC/Alg/FormReduce.lean`). Only the
prime field is stated, since the classical solver encodes its equations on prime-field spaces
(`transport:two-reductions-before-solving-matrices`, `family:projected-equation-construction`). Lean consumer: the fixed-shift branch `W5Cl.odd_fixed`.

**Proved** (waves 7–8), with the odd-characteristic semisimple step `W7ClOdd.ssq_odd` (`linear:represented-algebra-outputs`, `OddMTC/Defs.lean`, proved in `MTC/Leaves/W8ClOdd/`, its fixed-factor case
`W8ClOdd.starq_fixed_odd` by enumeration and Witt's theorem):

* `W7ClOdd.oddAlg`: the composite of §4.2 (`W6MTC.mtcAlg`) on the instance over the presented
  prime field `F_p[X]/(X)` (`W7ClOdd.toFormP`), with the augmented equivalence step in every
  characteristic (`W7ClOdd.frame_step_any`, from `W6MTC.frameAlg_spec_of`) and the passage from the
  norm equation to the coset (`W6MTC.mtcAlg_spec_of`); the answer is read over `ZMod p` along
  `F_p ≅ F_p[X]/(X)` (`W7ClOdd.specOver_of_ringEquiv`, `OddMTC/Transfer.lean`);
* `W7ClOdd.norm_coset_odd` (`OddMTC/Norm.lean`): the norm equation with all its solutions, by the
  lifting through the radical of `linear:represented-algebra-outputs` (`OddMTC/Math.lean`, `Alg.lean`, `Spans.lean`,
  `NormSpec.lean`, `PolyTime.lean`), from `ssq_odd` and `GroupIso.Cited.ron90_radical`.
-/

namespace GroupIso.W5Cl

open Turing.MultiTapeTM

/-- **Validity over an odd prime field**: `p = field.p` is an odd prime, the tuples are well-formed
`n × n` matrices over `F_p` (one coefficient below `p` per entry) of the same length, and
`p ^ n ≤ budget`. The defining polynomial of the field is ignored: entries are decoded by
`decFp`. -/
def ValidFpOdd (x : MTC.MTCInst) : Prop :=
  x.field.p.Prime ∧ x.field.p ≠ 2 ∧ x.WF x.field.p 1 ∧ x.field.p ^ x.n ≤ x.budget

end GroupIso.W5Cl

namespace GroupIso.W7ClOdd

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg GroupIso.W6MTC ComputableInPolyTime

/-- **The augmented equivalence step in every characteristic** (`linear:framework-reduction`, used in odd
characteristic at `family:projected-equation-construction`), from `struct:algebra` (`GroupIso.Cited.ron90_quotient`) and
`struct:corner-isomorphism` (`GroupIso.struct_corner_isomorphism_alg`), as `W6MTC.frame_step`. -/
theorem frame_step_any : ∃ alg : FormInst → Option (FMat × FMat),
    ComputableInPolyTime alg FormInst.enc (encOption (encPair encFMat encFMat)) ∧
      ∀ x : FormInst, x.field.Valid → x.WF x.field.p x.field.deg → FrameSpec x (alg x) := by
  obtain ⟨quotA, hqPT, hqS⟩ := GroupIso.Cited.ron90_quotient
  obtain ⟨cornerA, hcPT, hcS⟩ := GroupIso.struct_corner_isomorphism_alg
  exact ⟨frameAlg quotA cornerA, frameAlg_polyTime hqPT hcPT,
    fun x hF hwf => frameAlg_spec_of hqS hcS ⟨hF, hwf⟩⟩

/-- The instance of §4.2 over the presented prime field `F_p[X]/(X)`. -/
def toFormP (x : MTCInst) : FormInst :=
  ⟨FieldPres.prime x.field.p, x.n, x.A, x.B, [], [], x.budget⟩

/-- **The odd-characteristic algorithm**: the composite of §4.2 (`W6MTC.mtcAlg`) on the instance
over the presented prime field. -/
def oddAlg (frameA : FormInst → Option (FMat × FMat))
    (normA : NormInst → Option FPair × List FPair) (x : MTCInst) : MatCosetOut :=
  mtcAlg frameA normA (toFormP x)

theorem toFormP_polyTime : ComputableInPolyTime toFormP MTCInst.enc FormInst.enc := by
  have ht : ComputableInPolyTime (fun t : MTCInst.Tuple =>
      (((t.1.1, [0, 1]), t.2.1, t.2.2.1, t.2.2.2.1, ([] : List FMat), ([] : List FMat),
        t.2.2.2.2) : FormInst.Tuple)) MTCInst.encTuple FormInst.encTuple := by
    fun_prop
  have e : toFormP = fun x => FormInst.equivTuple.symm
      (((MTCInst.equivTuple x).1.1, [0, 1]), (MTCInst.equivTuple x).2.1,
        (MTCInst.equivTuple x).2.2.1, (MTCInst.equivTuple x).2.2.2.1, ([] : List FMat),
        ([] : List FMat), (MTCInst.equivTuple x).2.2.2.2) := funext fun _ => rfl
  rw [e]
  exact FormInst.equivTuple_symm_polyTime.comp (ht.comp MTCInst.equivTuple_polyTime)

theorem oddAlg_polyTime {frameA : FormInst → Option (FMat × FMat)}
    {normA : NormInst → Option FPair × List FPair}
    (hf : ComputableInPolyTime frameA FormInst.enc (encOption (encPair encFMat encFMat)))
    (hn : ComputableInPolyTime normA NormInst.enc SSQInst.encOut) :
    ComputableInPolyTime (oddAlg frameA normA) MTCInst.enc encMatCosetOut :=
  (mtcAlg_polyTime hf hn).comp toFormP_polyTime

theorem oddAlg_spec {frameA : FormInst → Option (FMat × FMat)}
    {normA : NormInst → Option FPair × List FPair}
    (hfS : ∀ x : FormInst, x.field.Valid → x.WF x.field.p x.field.deg → FrameSpec x (frameA x))
    (hnS : ∀ x : NormInst, ValidOdd x → x.Spec (normA x)) {x : MTCInst}
    (hx : W5Cl.ValidFpOdd x) :
    x.toForm.SpecOver (K := ZMod x.field.p) (decFp x.field.p) (oddAlg frameA normA x) := by
  obtain ⟨hp, hp2, ⟨hAB, hwf⟩, hb⟩ := hx
  have hF : (toFormP x).field.Valid := primePres_valid hp
  have hdeg : (toFormP x).field.deg = 1 := rfl
  have hWF : (toFormP x).WF (toFormP x).field.p (toFormP x).field.deg := by
    refine ⟨hAB, rfl, fun M hM => ?_⟩
    simp only [toFormP, List.append_nil] at hM
    exact hwf M hM
  have hfr := hfS _ hF hWF
  have h := mtcAlg_spec_of (normA := normA) ⟨hF, hWF⟩ hfr (fun LR hLR =>
    hnS _ ⟨hF, hp2, hdeg, normInstOf_validOver ⟨hF, hWF⟩ hLR, hb⟩) rfl
  exact specOver_of_ringEquiv (e := primeEquiv x.field.p) (primeEquiv_dec x.field.p) rfl h

end GroupIso.W7ClOdd

namespace GroupIso.W5Cl

open Turing.MultiTapeTM

/-- **Matrix tuple congruence over `F_p`, `p` odd, as a coset** (`linear:framework-reduction` (the reduction
to the norm equation `x^* x = h` in the `*`-algebra `F`, with solution set `U(F) x₀`) and `linear:represented-algebra-outputs`
(the odd-characteristic semisimple step, form normal forms, isometry-group generators and lifting
through the radical by `δ(x)/2`), used with coset output at `family:projected-equation-construction`). For an odd prime `p` and
tuples `A, B` of `n × n` matrices over `F_p`, with a unary budget `≥ p^n`, the set
`{L ∈ GL(n, p) : A_i = L B_i Lᵗ}` is computable as empty or as `L₀ ⟨U_1, …, U_k⟩` with
`⟨U_1, …, U_k⟩ = {U : U B_i Uᵗ = B_i}` (`FormInst.SpecOver` of the instance with no quadratic
forms), in time polynomial in the input length and `p^n` (the paper's bound is
`p^{O(n)} poly(insize, log p)`, `linear:represented-algebra-outputs`).

Proved: the reduction of §4.2 over `F_p[X]/(X)`, the transfer to `ZMod p`, the semisimple step
(`W7ClOdd.ssq_odd`: matrix factors, exchanged pairs, orbits, factor bound, and the fixed factors
`W8ClOdd.starq_fixed_odd`, `linear:represented-algebra-outputs`) and the lifting through the radical (`linear:represented-algebra-outputs`), from the cited `struct:algebra` (`GroupIso.Cited.ron90_quotient`,
`GroupIso.Cited.ron90_radical`, `GroupIso.Cited.ron90_unitGenerators`) and Witt's theorem
(`GroupIso.Cited.taylor92_witt_extension`, [Taylor92, Thm 7.4]). -/
theorem matrix_tuple_coset_odd : ∃ alg : MTC.MTCInst → MTC.MatCosetOut,
    ComputableInPolyTime alg MTC.MTCInst.enc MTC.encMatCosetOut ∧
      ∀ x : MTC.MTCInst, ValidFpOdd x →
        x.toForm.SpecOver (K := ZMod x.field.p) (decFp x.field.p) (alg x) := by
  obtain ⟨frameA, hfPT, hfS⟩ := W7ClOdd.frame_step_any
  obtain ⟨normA, hnPT, hnS⟩ := W7ClOdd.norm_coset_odd
  exact ⟨W7ClOdd.oddAlg frameA normA, W7ClOdd.oddAlg_polyTime hfPT hnPT,
    fun x hx => W7ClOdd.oddAlg_spec hfS hnS hx⟩

end GroupIso.W5Cl
