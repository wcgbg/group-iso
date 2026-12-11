import GroupIso.Deg2.Cl2.ProjDefs

/-!
# The ambient answer of the matrix step of the classical solver

The interface between the two Subsubsections of the matrix part of Steps C3–C4 (`app:classical-transporter`):

* `family:projected-equation-construction` solves the matrix and form
  equations in the containing full classical groups, one scalar-shift branch at a time, and
  returns "the complete ambient solution cosets for all scalar-shift tuples" (`family:projected-equation-construction`);
* `family:derived-filter-construction` restricts each ambient coset to the
  product `D` of the derived classical groups and reunites the branches.

* `AmbOut`, `encAmbOut`: a list of cosets `a ⟨S⟩`, each a witness tuple and generator tuples;
* `AmbSpec R T out`: there is a subgroup `𝒢 ≥ D` of `∏_i GL(V_i)` in which `D` has index at most
  the budget (the product of the containing full classical groups; `family:derived-filter-construction`: the
  character image has size `p^{O(d)}`), containing the listed cosets, such that `T` is the union of
  their intersections with `D`;
* `ProjAmbSpec J o X Y out`: `AmbSpec` for the linear transporter `transD` in `E`, for every
  action of `D` on `E` with the listed matrices on the generators.
-/

namespace GroupIso.Deg2.W3Cl

open Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2.Cl

noncomputable section

/-- Ambient answers: a list of cosets `a ⟨S⟩`, each given by a witness tuple and generator tuples
of matrices (one for each argument space). Empty branches are omitted. -/
abbrev AmbOut : Type := List (List FMat × List (List FMat))

/-- The encoding of ambient answers. -/
abbrev encAmbOut : AmbOut ↪ List Bool :=
  encList (encPair (encList QTMTInst.encFMat) (encList (encList QTMTInst.encFMat)))

/-- **The ambient answer describes `T`**: for some subgroup `𝒢` of `∏_i GL(V_i)` containing `D`,
in which `D` has index at most the budget, the listed tuples decode to elements `c_k` and lists
`S_k` of `𝒢`, and `T` consists of the elements of `D` lying in one of the cosets `c_k ⟨S_k⟩`. -/
def AmbSpec (R : ReprRedInst) (T : Set R.Amb) (out : AmbOut) : Prop :=
  ∃ 𝒢 : Subgroup R.Amb, R.grp ≤ 𝒢 ∧ 0 < (R.grp.subgroupOf 𝒢).index ∧
    (R.grp.subgroupOf 𝒢).index ≤ R.budget ∧
    ∃ cs : List (R.Amb × List R.Amb),
      List.Forall₂ (fun o c => TupRep R o.1 c.1 ∧ List.Forall₂ (TupRep R) o.2 c.2) out cs ∧
      (∀ c ∈ cs, c.1 ∈ 𝒢 ∧ ∀ g ∈ c.2, g ∈ 𝒢) ∧
      ∀ x, x ∈ T ↔ x ∈ R.grp ∧ ∃ c ∈ cs, c.1⁻¹ * x ∈ Subgroup.closure {g | g ∈ c.2}

/-- **The answer of the ambient matrix step**: the linear transporter from `X` to `Y` in `E`
inside `D` is the union of the intersections with `D` of the listed ambient cosets, for every
action of `D` on `E` with the listed matrices on the generators. -/
def ProjAmbSpec (J : QTMTInst) (o : ReprRedOut) (X Y : FVec) (out : AmbOut) : Prop :=
  ∀ ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p), (toRR J).PresRep o.modE ρE →
    AmbSpec (toRR J) (transD J o ρE X Y) out

end

end GroupIso.Deg2.W3Cl
