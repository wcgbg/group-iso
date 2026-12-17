import GroupIso.Deg2.W7ClTwo.QInv
import GroupIso.Deg2.W4Cl.AmbDefs
import GroupIso.Deg2.W8ClTwo.Glue

/-!
# The characteristic-two ambient step in the coordinates of the target model

The ambient step of Steps C3–C4 of the classical solver in characteristic `2`, on the coordinates
of the target model (`family:projected-equation-construction`): the equations are
solved "on the target coordinates constructed by Theorem `family:representation-reduction`"
(`family:projected-equation-construction`), in the ambient group `qInv` (`W7ClTwo/QInv.lean`), whose index over `D` is
bounded by the budget (`qInv_index_of_valid`). The reduction of `W5Cl.cl_ambient_two` to this
sub-step is `W7ClTwo/Glue.lean`.

`two_model_ambient` is proved (`W8ClTwo.two_model_ambient_of_steps`, `W8ClTwo/Glue.lean`) from the
scalar-shift tuples (`W8ClTwo.two_shifts`, `family:projected-equation-construction`; proved in wave 10 with the
algorithm `W10Shifts.shiftAlg2`) and one
fixed-shift branch (`W8ClTwo.two_branch`, `family:projected-equation-construction`), which is proved from the form
equations of a branch with the additive data of the `I_0` coordinates (`W8ClTwo.two_forms`,
proved in wave 10 for the branch denominator `W8ClTwo.brDen`, `family:projected-equation-construction`) and the
additive residual step (`W8ClTwo.resAlg`, (with `struct:additive-kernel`).
-/

namespace GroupIso.W7ClTwo

open Matrix Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2 GroupIso.Deg2.Cl
  GroupIso.Deg2.W3Cl GroupIso.W5Cl

/-- **The characteristic-two ambient step on the target coordinates** (algorithmic sub-step:
`family:projected-equation-construction` for `p = 2`). For `p = 2`, given the answer `o` of
`family:representation-reduction` and two points `x, y` in the flattened coordinates of its
characteristic-two target model `num / (⊕_j den_j + C)` (Definition `family:binary-target-models`), both in the numerator, compute a list of cosets `a ⟨S⟩` of elements of the
ambient group `qInv` (the elements of `∏_i GL(V_i)` preserving every bilinear and every quadratic
form on `W⁺` preserved by `D`) whose union meets `D` exactly in the transporter
`{g ∈ D : g·x - y ∈ ⊕_j den_j + C}`. The paper's construction: the actions of the containing full
classical groups on the target coordinates, with the polar symplectic group of each orthogonal
factor and the additional equation `g Q_V = Q_V` (`family:projected-equation-construction`); the scalar-shift tuples by
`family:scalar-shifts`, selecting those in the correlated scalar subspace `C` (`family:projected-equation-construction`); for
each fixed shift, the matrix and polar-form equations encoded on
`W = ⊕_i (V_i ⊕ V_i^*)` (`family:projected-equation-construction`) and solved together with the quadratic tuple by `cor:form-tuples-char2` (`family:projected-equation-construction`). The symplectic coordinates use `T/Kω` and `T/A` (`family:projected-equation-construction`). For the additional Lean target `I_0` the solver imposes the remaining additive conditions by `struct:additive-kernel`.
Including every `D`-invariant bilinear and quadratic form on `W⁺` among the fixed forms (all are
preserved by `D`) places the cosets in `qInv` without changing their intersection with `D`. The
time is polynomial in the input length and the budget `≥ p^{Σ d_i}` (the paper's bound
`p^{O(d)} poly(insize, log p)`). Proved (`W8ClTwo.two_model_ambient_of_steps`) from the scalar
shifts `W8ClTwo.two_shifts` and the branches `W8ClTwo.two_branch` (itself proved from
`W8ClTwo.two_forms` and `struct:additive-kernel`): the answer is the list of the cosets of the
branches `z = y + c` of all listed shifts `c`. -/
theorem two_model_ambient : ∃ am : ClassicalQTMTInst × ReprRedOut × FVec × FVec → AmbOut,
    ComputableInPolyTime am encProjIn encAmbOut ∧
      ∀ (I : ClassicalQTMTInst) (o : ReprRedOut) (x y : FVec), I.Valid →
        (I.factorOf.map Prod.fst).Nodup → ∀ hG : Good I.qtmt, I.qtmt.field.p = 2 →
        (haveI : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩; (toRR I.qtmt).Spec o) →
        ∀ [∀ j, Fact (o.model.S j).field.p.Prime]
          [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)],
        o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x) ∈ o.model.num →
        o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y) ∈ o.model.num →
        ∀ ρ₁ ρ₂, ModelActs (toRR I.qtmt) o ρ₁ ρ₂ →
        ∃ cs : List ((toRR I.qtmt).Amb × List (toRR I.qtmt).Amb),
          List.Forall₂ (fun o c => TupRep (toRR I.qtmt) o.1 c.1 ∧
            List.Forall₂ (TupRep (toRR I.qtmt)) o.2 c.2) (am (I, o, x, y)) cs ∧
          (∀ c ∈ cs, c.1 ∈ qInv (toRR I.qtmt) ∧ ∀ g ∈ c.2, g ∈ qInv (toRR I.qtmt)) ∧
          ∀ g : (toRR I.qtmt).grp,
            o.model.rep ρ₁ ρ₂ g (o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x)) -
                o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y) ∈
              o.model.den I.qtmt.field.p ↔
            ∃ c ∈ cs, c.1⁻¹ * (g : (toRR I.qtmt).Amb) ∈ Subgroup.closure {h | h ∈ c.2} :=
  W8ClTwo.two_model_ambient_of_steps

end GroupIso.W7ClTwo
