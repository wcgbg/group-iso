import GroupIso.Deg2.Cl2.LiftSpec
import GroupIso.Deg2.Cl2.LiftPolyTime
import GroupIso.Deg2.Cl.Access
import GroupIso.Deg2.W4Cl.PolyTime
import GroupIso.Deg2.W5Cl.Glue

/-!
# Steps C3–C4 of the classical solver, in three parts

The reduction of `Cl.cl_projected` (`transport:two-reductions-before-solving-matrices`, `app:classical-transporter`) to the paper's parts:

* `cl_ambient` (reduced, `W5Cl/Glue.lean`): Subsubsection `family:projected-equation-construction`
  (`family:projected-equation-construction`): the complete ambient solution cosets of the matrix and form equations in
  the ambient group `W5Cl.gInv`, one for each scalar-shift branch (`AmbSpec`,
  `W4Cl/AmbDefs.lean`). In odd characteristic the fixed-shift branch (`W5Cl.odd_fixed`) is
  proved from the matrix tuple congruence coset over `F_p` (`W5Cl.matrix_tuple_coset_odd`) and the
  index of `D` in `gInv` is proved (`W5Cl.gInv_index`); that sub-step, the scalar shifts
  (`W5Cl.odd_shifts`) and characteristic `2` (`W5Cl.cl_ambient_two`) are the remaining sub-steps;
* `cl_projected_mat` (proved from `cl_ambient`): Subsubsection `family:derived-filter-construction`
  (`family:derived-filter-construction`): each ambient coset is restricted to the group `D` by an orbit and kernel
  computation on the right cosets of `D`, with constructive membership in `D` in its action on the
  vectors of the argument spaces (`Cited.sims71_membership`), and the branches are reunited by
  `transport:union`; the result is the complete linear transporter in `E` inside `D`, as tuples of
  matrices (`ProjMatSpec`, `Cl2/ProjDefs.lean`; the algorithm is `W4Cl.projOf`);
* `cl_lift` (proved): constructive membership in `D` (`family:derived-filter-construction`) and the generators of
  the kernel of `κ : H → D` (`family:derived-filter-construction`) give the answer in `H` with one straight-line
  program in the generators of `H`; from `Cited.sims71_membership` and
  `Cited.sims71_pointwiseStabilizer` (`Cl2/LiftAlg.lean`, `LiftSpec.lean`, `LiftPolyTime.lean`).

`Cl.cl_projected` is composed from `cl_projected_mat` and `cl_lift` in `Cl/Steps.lean`.
-/

namespace GroupIso.Deg2.W3Cl

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.Deg2.Cl

/-- **Steps C3–C4, the ambient matrix step** (`transport:two-reductions-before-solving-matrices` and Subsubsection `family:projected-equation-construction`, with `family:scalar-shifts`,
`cor:form-tuples-char2`, the reduction of `linear:framework-reduction`, the represented-algebra norm
and unitary-generator construction of `linear:unitary-norm-construction`, the zero-polar
correction by `prop:affine-transporter-flag` and `struct:additive-kernel`). For a classical
instance `I` after the setup step and two points `X, Y` of the module `E` returned by
`family:representation-reduction` on `toRR I.qtmt`, compute "the complete ambient solution cosets
for all scalar-shift tuples satisfying the specified correlated constraints" (`family:projected-equation-construction`): solve the matrix and form equations in the containing full classical groups for
every scalar-shift branch. In characteristic two, the matrix and quadratic tuples are solved
together (`family:projected-equation-construction`). The Lean solver also handles additive residual equations for
its additional symplectic target `I_0`.

The answer (`ProjAmbSpec`, `W4Cl/AmbDefs.lean`) is a list of cosets `c_k ⟨S_k⟩` of a subgroup `𝒢`
of `∏_i GL(V_i)` containing `D` (the product of the containing full classical groups), in which
`D` has index at most the budget (the character image has size `p^{O(d)}`, `family:derived-filter-construction`), such that
the linear transporter `{g ∈ D : L^E_g X - Y ∈ den E}` is the union of the sets `c_k ⟨S_k⟩ ∩ D`.
The hypotheses are those of `Cl.cl_projected`; the data the matrix step works with are supplied as
described for `Cl.cl_projected`.

Reduced in `W5Cl/Glue.lean` (`W5Cl.cl_ambient_of_steps`): for `p = 2` to `W5Cl.cl_ambient_two`;
for odd `p`, the points are carried to the target model, the shifts realized by `D` are listed by
`W5Cl.odd_shifts`, each branch is solved by `W5Cl.odd_fixed` (matrix tuple congruence on
`W⁺ = ⊕_i (V_i ⊕ V_i^*) ⊕ F_p`, `family:projected-equation-construction`, proved from the sub-step
`W5Cl.matrix_tuple_coset_odd`), and the
ambient group is `W5Cl.gInv`, in which `D` has index at most the budget (`W5Cl.gInv_index`,
proved). -/
theorem cl_ambient : ∃ am : ClassicalQTMTInst × ReprRedOut × FVec × FVec → AmbOut,
    ComputableInPolyTime am encProjIn encAmbOut ∧
      ∀ (I : ClassicalQTMTInst) (o : ReprRedOut) (X Y : FVec), I.Valid →
        (I.factorOf.map Prod.fst).Nodup → ∀ hG : Good I.qtmt,
        (haveI : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩; (toRR I.qtmt).Spec o) →
        decVec (decFp I.qtmt.field.p) o.modE.dim X ∈ (toRR I.qtmt).numOf o.modE →
        decVec (decFp I.qtmt.field.p) o.modE.dim Y ∈ (toRR I.qtmt).numOf o.modE →
        ProjAmbSpec I.qtmt o X Y (am (I, o, X, Y)) :=
  W5Cl.cl_ambient_of_steps

/-- **Steps C3–C4, the matrix part** (`transport:two-reductions-before-solving-matrices`, Subsubsections
`family:projected-equation-construction` and `family:derived-filter-construction`, `app:classical-transporter`).
For a classical instance `I` after the setup step and two points `X, Y` of the module `E` returned
by `family:representation-reduction` on `toRR I.qtmt`, compute the complete linear transporter
`{g ∈ D : L^E_g X - Y ∈ den E}` inside the group `D = ⟨(ρ_i(g))_i⟩` of
`family:representation-reduction`, as a witness and stabilizer generators given by their tuples of
matrices on the argument spaces (`ProjMatSpec`).

Reduced to the ambient matrix step `cl_ambient`: each ambient coset `c ⟨S⟩` is restricted to `D`
by an orbit and kernel computation on the right cosets of `D` (`family:derived-filter-construction`), with
constructive membership in `D` in its action on the vectors of the argument spaces
(`Cited.sims71_membership`, `family:derived-filter-construction`) as the coset test, and the branches are reunited
by `transport:union` (`prelim:transporter-unions`, `family:derived-filter-construction`). The algorithm is `W4Cl.projOf`
(`W4Cl/Correct.lean`, `W4Cl/PolyTime.lean`). The paper identifies the cosets of `D` in the
ambient group by the determinant, spinor-norm and Dickson characters (`family:derived-filter-construction`); comparing the
cosets by membership in `D` is equivalent, and the characters enter only through the index bound
of `cl_ambient`. -/
theorem cl_projected_mat : ∃ pm : ClassicalQTMTInst × ReprRedOut × FVec × FVec → MatOut,
    ComputableInPolyTime pm encProjIn encMatOut ∧
      ∀ (I : ClassicalQTMTInst) (o : ReprRedOut) (X Y : FVec), I.Valid →
        (I.factorOf.map Prod.fst).Nodup → ∀ hG : Good I.qtmt,
        (haveI : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩; (toRR I.qtmt).Spec o) →
        decVec (decFp I.qtmt.field.p) o.modE.dim X ∈ (toRR I.qtmt).numOf o.modE →
        decVec (decFp I.qtmt.field.p) o.modE.dim Y ∈ (toRR I.qtmt).numOf o.modE →
        ProjMatSpec I.qtmt o X Y (pm (I, o, X, Y)) := by
  obtain ⟨am, ham, sam⟩ := cl_ambient
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  have hq : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => z.1.qtmt)
      encProjIn QTMTInst.enc := by
    have h1 : ComputableInPolyTime ClassicalQTMTInst.equivTuple ClassicalQTMTInst.enc
        (encPair QTMTInst.enc (encPair CentralProductPres.enc (encPair
          (encList (encPair encUnary encBool)) (encList (encPair encUnary QTMTInst.encFMat))))) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact (ComputableInPolyTime.fst _ _).comp (h1.comp (ComputableInPolyTime.fst _ _))
  refine ⟨fun z => W4Cl.projOf memb z.1.qtmt (am z),
    (W4Cl.projOf_polyTime hmembPT).comp
      (g := fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => (z.1.qtmt, am z))
      (hq.prod ham), ?_⟩
  intro I o X Y hI hd hG ho hX hY
  exact W4Cl.projOf_spec hmemb hG ho (sam I o X Y hI hd hG ho hX hY)

/-- **The lift from `D` to `H`** (`family:derived-filter-construction`): from an answer describing `T ∩ D` for a
set `T` of tuples, compute the answer describing `{h ∈ H : κ(h) ∈ T}`, with one straight-line
program in the generators of `H` computing the witness and the generators. Constructive
membership of the action on the vectors of `V_0 ⊕ ⋯ ⊕ V_{t-1}` (`Cited.sims71_membership`) lifts
the witness and the stabilizer generators, and the pointwise stabilizer of the vectors in the
joint action (`Cited.sims71_pointwiseStabilizer`, `R4b.kerGens`) gives generators of the kernel
of `κ`. The algorithm is `liftAlg`. -/
theorem cl_lift : ∃ lf : QTMTInst × MatOut → TransOut × SLP,
    ComputableInPolyTime lf (encPair QTMTInst.enc encMatOut) encProjOut ∧
      ∀ (J : QTMTInst) (mo : MatOut), Good J → ∀ (ρ : Reps J)
        (hρ : J.RepOK (decFp J.field.p) ρ) (T : Set (toRR J).Amb), MatOutSpec (toRR J) T mo →
        TransOutSpec J.H
            {σ | ∃ h : J.H, h.1 = σ ∧ ((kap J hρ h : (toRR J).grp) : (toRR J).Amb) ∈ T}
            (lf (J, mo)).1 ∧
          ∀ w gs, (lf (J, mo)).1 = some (w, gs) → PermSLP J.m J.gens (lf (J, mo)).2 (w :: gs) := by
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  obtain ⟨pws, hpwsPT, hpws⟩ := Cited.sims71_pointwiseStabilizer
  refine ⟨liftAlg memb pws, liftAlg_polyTime hmembPT hpwsPT, fun J mo hG ρ hρ T hmo => ?_⟩
  have : Fact J.field.p.Prime := ⟨hG.rr.prime⟩
  exact liftAlg_spec hmemb hpws hG hρ hmo

end GroupIso.Deg2.W3Cl
