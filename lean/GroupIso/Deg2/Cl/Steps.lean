import GroupIso.Deg2.Cl.Access
import GroupIso.Deg2.Cl2.Good
import GroupIso.Deg2.Cl2.Merge
import GroupIso.Deg2.Cl2.ProjMat

/-!
# The classical degree-2 solver: the steps that are stated here

`app:classical-transporter`. The steps of the proof of `prop:deg2-classical` that are stated here, as
algorithmic sub-steps in the standard form or as elementary statements:

* `cl_merge` (setup, `sec:deg2-classical`, `app:classical-transporter`): one argument space per factor (proved in
  `Cl2/Merge.lean` from `Cl2.merge_data` and `Cl2.merge_rewrite`).
* `cl_good` (setup, elementary): the promises `Good` of the instance after the merge (proved in
  `Cl2/Good.lean`).
* `cl_projected` (Steps C3–C4, `transport:two-reductions-before-solving-matrices`, `app:classical-transporter`): the complete linear
  transporter in the module `E` of `family:representation-reduction`; reduced in
  `Cl2/ProjMat.lean` to its matrix part `W3Cl.cl_projected_mat` (the transporter inside the group
  `D`, as tuples of matrices; proved from the ambient matrix step `W3Cl.cl_ambient`) and the lift
  to `H` `W3Cl.cl_lift` (proved: constructive membership in `D` and the kernel of `κ`).

The change of origin (Step C2) is `cl_origin` (`Cl/Origin.lean`) and the residual degree-one
transporter with the projection to `H` (Step C5) is `cl_residual` (`Cl/Residual.lean`).
-/

namespace GroupIso.Deg2.Cl

open Turing.MultiTapeTM GroupIso.Classical

/-- **Setup: one argument space per factor** (algorithmic sub-step: `sec:deg2-classical`, `app:classical-transporter`). From a valid instance, compute a valid instance with the same group, generators
and complete transporter, in which distinct argument spaces belong to distinct factors of the
product cover. When the natural module of a factor and its dual are both argument spaces `V_i`
and `V_k`, the space `V_k` is replaced by the dual of `V_i` over `F_p` through an explicit
`F_p H`-isomorphism `V_k ≅ V_i^*`, and the tensor module, `N`, `P`, the translations and the
points are rewritten in the new coordinates.

As in the paper (`sec:deg2-classical`: "with all changes of coordinates and twist data
supplied"), the coordinates of every argument space in the natural module of its factor are part
of the input (`ClassicalQTMTInst.ActionOK`), so the isomorphism `V_k ≅ V_i^*` is read off from them
(the Gram matrix of a trace-form pairing) and the merge is a rewriting of coordinates.

Proved in `Cl2/Merge.lean` (`Cl2.cl_merge_of_steps`) from the computation of the isomorphisms
(`Cl2.merge_data`) and the paper's rewriting (`Cl2.merge_rewrite`). -/
theorem cl_merge : ∃ mg : ClassicalQTMTInst → ClassicalQTMTInst,
    ComputableInPolyTime mg ClassicalQTMTInst.enc ClassicalQTMTInst.enc ∧
      ∀ I : ClassicalQTMTInst, I.Valid →
        (mg I).Valid ∧ ((mg I).factorOf.map Prod.fst).Nodup ∧
          ∀ out, (mg I).qtmt.SpecFp out → I.qtmt.SpecFp out :=
  Cl2.cl_merge_of_steps

/-- **The setup promises** (elementary: `app:classical-transporter`, `transport:two-reductions-before-solving-matrices`, with the
conventions of `quadratic:classical-conventions`). For a valid instance in which distinct argument spaces belong
to distinct factors:

1. the instance of `family:representation-reduction` on the same data (`toRR`) is valid. Its
   group `D = ⟨(ρ_i(g))_i⟩` is the image of the product cover `∏_j G_j`; the kernel is the product
   of the factors that act on no argument space (the covering group `C` acts trivially on every
   `V_i`, which is an `H`-module). So `D ≅ ∏_{used j} G_j`, with `V_i` the natural module of
   `G_j`, or of the classical group `{g^{-t} : g ∈ G_j}` of the same type for the dual form;
2. the cocycle vanishes modulo `P` on the kernel of `H → D`: that kernel is the image of the
   unused factors, which are perfect (`Cited.kleidmanLiebeck90_classical_quasisimple`), and on it
   the cocycle is a homomorphism to `Q = N/P`.

Proved in `Cl2/Good.lean` (`Cl2.good_of_valid`). -/
theorem cl_good (I : ClassicalQTMTInst) (hI : I.Valid) (hd : (I.factorOf.map Prod.fst).Nodup) :
    Good I.qtmt :=
  Cl2.good_of_valid I hI hd

/-- **Steps C3–C4: the projected linear transporter** (`transport:two-reductions-before-solving-matrices`, Subsubsections
`family:projected-equation-construction` and `family:derived-filter-construction`, `app:classical-transporter`,
with `family:scalar-shifts`, `family:classical-characters`, `cor:form-tuples-char2`, the reduction
of `linear:framework-reduction` and `struct:additive-kernel`). For a classical instance `I` after
the setup step and two points `X, Y` of the module `E` returned by
`family:representation-reduction` on `toRR I.qtmt`, compute the complete linear transporter
`{h ∈ H : L^E_{κ(h)} X - Y ∈ den E}`: solve the matrix and form equations in the containing full
classical groups for every scalar-shift branch, impose the determinant, spinor-norm and Dickson
characters defining `D`, reunite the branches, express the witness and the stabilizer generators
as straight-line programs in the generators of `D` (constructive membership, `family:derived-filter-construction`), and lift them to `H`, together with generators of the kernel of `κ`
(`family:derived-filter-construction`).

The data the paper's matrix step works with are supplied: the factors of the central product with
their fields and forms (`I.cp`), the coordinates of every argument space in the natural module of
its factor (`I.coords`, `ClassicalQTMTInst.ActionOK`, `sec:deg2-classical`), and the target model of
`E` in explicit coordinates with the explicit isomorphism onto it (`ReprRedOut.model`,
`ReprRedOut.toModel`, `ReprRedInst.ModelOK`; `family:representation-reduction`, `family:projected-equation-construction`). So the
containing full classical groups and their actions on the target coordinates are read off from
the input; nothing has to be recovered.

Reduced (`Cl2/ProjMat.lean`) to the matrix part `W3Cl.cl_projected_mat` (the transporter inside
`D`, as tuples of matrices; proved from the ambient matrix step `W3Cl.cl_ambient`, which is
reduced in `W5Cl/` to sub-steps, by the derived-group filter and the reunion) and the lift
`W3Cl.cl_lift` (proved from `Cited.sims71_membership` and `Cited.sims71_pointwiseStabilizer`):
the transporter of `H` is the preimage under `κ` of the transporter in `D` (`W3Cl.transE_eq`). -/
theorem cl_projected : ∃ pj : ClassicalQTMTInst × ReprRedOut × FVec × FVec → TransOut × SLP,
    ComputableInPolyTime pj encProjIn encProjOut ∧
      ∀ (I : ClassicalQTMTInst) (o : ReprRedOut) (X Y : FVec), I.Valid →
        (I.factorOf.map Prod.fst).Nodup → ∀ hG : Good I.qtmt,
        (haveI : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩; (toRR I.qtmt).Spec o) →
        decVec (decFp I.qtmt.field.p) o.modE.dim X ∈ (toRR I.qtmt).numOf o.modE →
        decVec (decFp I.qtmt.field.p) o.modE.dim Y ∈ (toRR I.qtmt).numOf o.modE →
        ProjSpec I.qtmt o X Y (pj (I, o, X, Y)) := by
  obtain ⟨pm, hpm, spm⟩ := W3Cl.cl_projected_mat
  obtain ⟨lf, hlf, slf⟩ := W3Cl.cl_lift
  have hq : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => z.1.qtmt)
      encProjIn QTMTInst.enc := by
    have h1 : ComputableInPolyTime ClassicalQTMTInst.equivTuple ClassicalQTMTInst.enc
        Cl2.encCQTup := ComputableInPolyTime.of_eq fun _ => rfl
    exact (ComputableInPolyTime.fst _ _).comp (h1.comp (ComputableInPolyTime.fst _ _))
  have hpt : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec =>
      lf (z.1.qtmt, pm z)) encProjIn encProjOut :=
    hlf.comp (g := fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => (z.1.qtmt, pm z))
      (hq.prod hpm)
  refine ⟨fun z => lf (z.1.qtmt, pm z), hpt, ?_⟩
  intro I o X Y hI hd hG ho hX hY
  have hmo := spm I o X Y hI hd hG ho hX hY
  intro ρ hρ ρE hρE
  have h1 := slf I.qtmt (pm (I, o, X, Y)) hG ρ hρ _ (hmo ρE hρE)
  rw [W3Cl.transE_eq]
  exact h1

end GroupIso.Deg2.Cl
