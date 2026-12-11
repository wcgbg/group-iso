import GroupIso.Deg2.Cl.Defs

/-!
# Steps C3–C4 of the classical solver: the answer in the group `D`

The interface between the two parts of Steps C3–C4 (`Cl.cl_projected`, `transport:two-reductions-before-solving-matrices`, `app:classical-transporter`):

* the matrix part (Subsubsections `family:projected-equation-construction` and
  `family:derived-filter-construction`, `app:classical-transporter`) computes the complete linear
  transporter inside the group `D = ⟨(ρ_i(g))_i⟩ ≤ ∏_i GL(V_i)` of `family:representation-reduction`,
  as a witness and stabilizer generators given by their tuples of matrices (`MatOut`,
  `MatOutSpec`, `ProjMatSpec`);
* the lift (`family:derived-filter-construction`: "Constructive membership in `D` expresses these elements as
  words in its input generators") expresses them as straight-line programs in the generators of
  `H`, and adds generators of the kernel of `κ : H → D` (`family:derived-filter-construction`: "Store the quotient
  map and generators of the full central kernel").

* `MatOut`, `encMatOut`: `none`, or a witness tuple and generator tuples of matrices;
* `TupRep R l g`: the listed tuple `l` decodes to the element `g` of `∏_i GL(V_i)`;
* `MatOutSpec R T out`: `out` describes `T ∩ D` (the analogue of `TransOutSpec` for `D`);
* `transD J o ρE X Y`: the linear transporter `{g ∈ D : L^E_g X - Y ∈ den E}`;
* `ProjMatSpec J o X Y out`: `out` describes `transD` for every action `ρE` of `D` on `E` with the
  listed matrices on the generators.
-/

namespace GroupIso.Deg2.W3Cl

open Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2.Cl

noncomputable section

/-- Answers in `D`: `none`, or a witness tuple and generator tuples, each a list of matrices (one
for each argument space). -/
abbrev MatOut : Type := Option (List FMat × List (List FMat))

/-- The encoding of answers in `D`. -/
abbrev encMatOut : MatOut ↪ List Bool :=
  encOption (encPair (encList QTMTInst.encFMat) (encList (encList QTMTInst.encFMat)))

/-- The listed tuple `l` decodes to the element `g` of `∏_i GL(V_i)`. -/
def TupRep (R : ReprRedInst) (l : List FMat) (g : R.Amb) : Prop :=
  ∀ i : Fin R.t, ((g i : GL _ _) : Matrix _ _ (ZMod R.p)) = decMat (decFp R.p) (R.d i) (R.d i)
    (l.getD i [])

/-- **`out` describes `T ∩ D`**: it is `none` and `T` meets `D` nowhere, or the witness `w` lies in
`D ∩ T` and the generators, which lie in `D`, generate `{g ∈ D | w g ∈ T}` (the source stabilizer
when `T` is a transporter). The analogue of `TransOutSpec` for the group `D` of `R`. -/
def MatOutSpec (R : ReprRedInst) (T : Set R.Amb) : MatOut → Prop
  | none => ∀ g ∈ R.grp, g ∉ T
  | some (w, gs) =>
    ∃ w' : R.Amb, TupRep R w w' ∧ w' ∈ R.grp ∧ w' ∈ T ∧
      ∃ gs' : List R.Amb, List.Forall₂ (TupRep R) gs gs' ∧ (∀ g ∈ gs', g ∈ R.grp) ∧
        ∀ g, g ∈ Subgroup.closure {g | g ∈ gs'} ↔ g ∈ R.grp ∧ w' * g ∈ T

variable (J : QTMTInst)

/-- **The linear transporter in `E` inside `D`**: `{g ∈ D : L^E_g X - Y ∈ den E}`. -/
def transD (o : ReprRedOut) (ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p))
    (X Y : FVec) : Set (toRR J).Amb :=
  {g | ∃ hg : g ∈ (toRR J).grp,
    ((ρE ⟨g, hg⟩ : GL (Fin o.modE.dim) (ZMod J.field.p)) : Matrix _ _ _).mulVec
        (decVec (decFp J.field.p) o.modE.dim X) - decVec (decFp J.field.p) o.modE.dim Y ∈
      (toRR J).denOf o.modE}

/-- **The answer of the matrix part of Steps C3–C4**: the complete linear transporter from `X` to
`Y` in `E` inside `D`, for every action of `D` on `E` with the listed matrices on the generators. -/
def ProjMatSpec (o : ReprRedOut) (X Y : FVec) (out : MatOut) : Prop :=
  ∀ ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p), (toRR J).PresRep o.modE ρE →
    MatOutSpec (toRR J) (transD J o ρE X Y) out

/-- The transporter `transE` of `H` (through `κ`) is the preimage of the transporter in `D`. -/
theorem transE_eq {ρ : Reps J} (hρ : J.RepOK (decFp J.field.p) ρ) (o : ReprRedOut)
    (ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p)) (X Y : FVec) :
    transE J hρ o ρE X Y =
      {σ | ∃ h : J.H, h.1 = σ ∧ ((kap J hρ h : (toRR J).grp) : (toRR J).Amb) ∈ transD J o ρE X Y} := by
  ext σ
  constructor
  · intro hσ
    obtain ⟨h, h1, h2⟩ := hσ
    exact ⟨h, h1, (kap J hρ h).2, h2⟩
  · intro hσ
    obtain ⟨h, h1, _, h2⟩ := hσ
    exact ⟨h, h1, h2⟩

end

end GroupIso.Deg2.W3Cl
