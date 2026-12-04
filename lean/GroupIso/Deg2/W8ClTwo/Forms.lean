import GroupIso.Deg2.W8ClTwo.FormsDefs
import GroupIso.Deg2.W9Forms.SpecF
import GroupIso.Deg2.W9Forms.PolyTime
import GroupIso.Deg2.W10Shifts.FormsA
import GroupIso.Deg2.W10Shifts.UPolyTime
import GroupIso.MTC.Congruence

/-!
# One branch in characteristic two: the form equations and the additive data

The first part of one fixed-shift branch of Steps C3–C4 of the classical solver in characteristic
`2` (Subsubsection `family:projected-equation-construction`), the
statement `two_forms`: the complete solution coset `aS` of the matrix, polar-form and
quadratic-form equations (`family:projected-equation-construction`), together with the additive data of the `I_0`
coordinates: the values on the generators of `S` of the additive map
`δ(s) = ℓ(sY - Y)` and the target `ℓ(Y' - aY)`, both mapped by a matrix `P` whose kernel is the
`F_p`-subspace of `ℓ`-values allowed by the correlated relations `C` (through `Psi`, which also
involves the corners of the second copies of the even `I_0` coordinates; the scalar shifts `b`
themselves are fixed by the branch). The additive-kernel computation is proved in `W8ClTwo/ResidualAlg.lean` and `W8ClTwo/ResidualSpec.lean`.

**Proved** (wave 9 for the branch condition `locDen`; restated and proved in wave 10 for the
branch condition `brDen`), from `cor:form-tuples-char2` (`MTC.cor_form_tuples_char2`) and the files
`Deg2/W9Forms/` and `Deg2/W10Shifts/` (algorithm `W10Shifts.formsA`, polynomial time
`W10Shifts.formsA_polyTime`, correctness `W10Shifts.formsA_spec`). The answer format `FormsOut`,
`encFormsOut` and the specification `FormsSpec` are in `W8ClTwo/FormsDefs.lean`.
-/

namespace GroupIso.W8ClTwo

open Matrix Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2 GroupIso.Deg2.Cl
  GroupIso.Deg2.W3Cl GroupIso.W5Cl GroupIso.W7ClTwo

/-- **The form equations of one branch, with the additive data of the `I_0` coordinates**
(`family:projected-equation-construction`). For `p = 2`, given the answer `o` of `family:representation-reduction`, a
point `x` of the numerator of its target model and a point `z` (in flattened coordinates), compute
the complete solution coset `aS` in the ambient group `qInv` of the equations of the branch other
than the `ℓ`-equations of the `I_0` coordinates, and the additive data of these: the elements
`g ∈ D` with `g·x - z` in the branch denominator `brDen = (⊕_j den_j + C) ∩ locDenA` are exactly
the `a h`, `h ∈ ⟨S⟩`, with `δ(h) = t` (`FormsSpec`). One call to `cor:form-tuples-char2` matches the matrix and quadratic tuples (`family:projected-equation-construction`). For the extra `I_0` coordinates, `δ(s) = ℓ(sY - Y)` records the residual additive condition. In the Lean branch the scalar shift `b` of an even `I_0`
coordinate is fixed by the listed shift (`locDenA` vanishes on the second copies), but the
`ℓ`-values of the `I_0` coordinates (the relations of `C` along the `ℓ`-lines) are not fixed by
`two_shifts`; the tuple of `ℓ`-values must lie in the `F_p`-subspace `Psi (C ∩ condDen)`
(`W10Shifts.den_iff_psi`; `Psi` subtracts the corners of the second copies), and the
data `δ` and `t` are listed after applying a matrix `P` with that kernel (`W10Shifts.pL_spec`), in
`F_p`-coordinates of the defining fields. The time is polynomial in the input length and the
budget `≥ p^{Σ d_i}`.

Proved by the algorithm `W10Shifts.formsA`: the form step `W9Forms.formsCore` (one instance of
`cor:form-tuples-char2` on `W⁺ = W ⊕ F_p` whose matrix tuples are the `D`-invariant forms and,
for the exactly matched coordinates, the images of `x` and `z` under a basis of the
`D`-equivariant maps to the matrices on `W⁺`, and whose quadratic tuples are the `D`-invariant
quadratic forms and, for `T/A` and `I_0`, the images under a basis of the
transposition-compatible equivariant maps; the coset is projected to `∏_i GL(V_i)` and lies in
`qInv`; the quadratic tuple is solved together with the matrix tuple by `cor:form-tuples-char2`
(`cor:form-tuples-char2`, `family:projected-equation-construction`)), followed by the matrix
`P` (`W10Shifts.pL`: a spanning list of `C ∩ condDen` by a kernel computation on the listed
relations, its images under the `F_p`-matrix of `Psi`, and a basis of the vectors orthogonal to
them). -/
theorem two_forms : ∃ fm : ClassicalQTMTInst × ReprRedOut × FVec × FVec → FormsOut,
    ComputableInPolyTime fm encProjIn encFormsOut ∧
      ∀ (I : ClassicalQTMTInst) (o : ReprRedOut) (x z : FVec), I.Valid →
        (I.factorOf.map Prod.fst).Nodup → ∀ hG : Good I.qtmt, I.qtmt.field.p = 2 →
        (haveI : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩; (toRR I.qtmt).Spec o) →
        ∀ [∀ j, Fact (o.model.S j).field.p.Prime]
          [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)],
        o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x) ∈ o.model.num →
        ∀ ρ₁ ρ₂, ModelActs (toRR I.qtmt) o ρ₁ ρ₂ →
        FormsSpec (toRR I.qtmt) (fun g =>
          o.model.rep ρ₁ ρ₂ g (o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x)) -
            o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim z) ∈
              brDen o.model I.qtmt.field.p)
          (fm (I, o, x, z)) := by
  obtain ⟨alg, halg, salg⟩ := MTC.cor_form_tuples_char2
  have hq : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec =>
      z.1.qtmt) encProjIn QTMTInst.enc := by
    have h1 : ComputableInPolyTime ClassicalQTMTInst.equivTuple ClassicalQTMTInst.enc
        (encPair QTMTInst.enc (encPair CentralProductPres.enc (encPair
          (encList (encPair encUnary encBool)) (encList (encPair encUnary QTMTInst.encFMat))))) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact (ComputableInPolyTime.fst _ _).comp (h1.comp (ComputableInPolyTime.fst _ _))
  have hrest : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec =>
      z.2) encProjIn (encPair ReprRedOut.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) :=
    ComputableInPolyTime.snd _ _
  refine ⟨fun q => W10Shifts.formsA alg (q.1.qtmt, q.2.1, q.2.2.1, q.2.2.2),
    (W10Shifts.formsA_polyTime halg).comp
      (g := fun q : ClassicalQTMTInst × ReprRedOut × FVec × FVec => (q.1.qtmt, q.2)) (hq.prod hrest),
    ?_⟩
  intro I o x z _ _ hG hp2 hSpec _ _ _ ρ₁ ρ₂ hacts
  have : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩
  exact W10Shifts.formsA_spec salg o x z hG hp2 hSpec ρ₁ ρ₂ hacts

end GroupIso.W8ClTwo
