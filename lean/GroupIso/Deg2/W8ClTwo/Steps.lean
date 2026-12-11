import GroupIso.Deg2.W8ClTwo.ResidualSpec
import GroupIso.Deg2.W8ClTwo.ResidualPolyTime
import GroupIso.GroupIsoSec.AddKer.Spec
import GroupIso.Deg2.W10Shifts.ShSpec
import GroupIso.Deg2.W10Shifts.ShPolyTime

/-!
# The characteristic-two ambient step: the scalar shifts and one branch

The two parts of Steps C3–C4 of the classical solver in characteristic `2` (Subsubsection
`family:projected-equation-construction`) into which
`W7ClTwo.two_model_ambient` is reduced (`W8ClTwo/Glue.lean`), following the paper: "Collect all
scalar shifts at once using Lemma `family:scalar-shifts`, and select exactly the complete tuples
belonging to the specified correlated scalar subspace. For each fixed scalar-shift tuple, …"
(`family:projected-equation-construction`).

* `two_shifts` (proved in wave 10): the scalar-shift tuples (`family:projected-equation-construction`), as vectors
  `c` of the denominator `⊕_j den_j + C` such that every element `g ∈ D` of the transporter has
  `g·x - y - c` in `locDenA` (the scalar-shift coordinates are matched; the `ℓ`-values of the
  `I_0` coordinates are left to the branch) for a listed `c`; computed by `W10Shifts.shiftAlg2`
  (`Deg2/W10Shifts/Sh*.lean`);
* `two_branch` (proved): one fixed-shift branch (`family:projected-equation-construction`), the elements `g ∈ D` with
  `g·x - z` in the branch denominator `brDen = (⊕_j den_j + C) ∩ locDenA`, as cosets of the
  ambient group `W7ClTwo.qInv`; proved from the form step `two_forms` (proved,
  `W8ClTwo/Forms.lean`: the form equations of the branch with the additive data of the `I_0`
  coordinates and the affine target of their `ℓ`-values, `family:projected-equation-construction`) and the additive
  residual step (`resAlg`, (with `struct:additive-kernel`,
  `W8ClTwo/Residual*.lean`).

Inputs: the classical instance `I`, the answer `o` of `family:representation-reduction`, and points
in the flattened coordinates of its characteristic-two target model (`ModelPres.unflat`), as in
`W7ClTwo.two_model_ambient`.

**Restated in wave 10.** In wave 8, `two_shifts` listed the shifts modulo `locDen`, which matches
the `ℓ`-values of the `I_0` coordinates. The correlated relations `C` of
`ReprRedInst.ModelOK` may contain the `ℓ`-line of an `I_0` coordinate (for odd `m`, `ω ∈ A` has
`ℓ(ω) = m ≠ 0`); then the `ℓ`-values realized by `D` are not scalar shifts of matrix equations
and are not bounded by `family:scalar-shifts` (example: `m = 3`, `Sp_6(2)`, `Y = E₀₃ + E₃₃`,
`g = I + E₀₃`); the implementation handles them by `struct:additive-kernel`. Now `two_shifts` lists the shifts
modulo `locDenA` only, and the branch imposes the `ℓ`-values in the `F_p`-subspace allowed by `C`
(`W10Shifts.den_iff_psi`).
-/
namespace GroupIso.W8ClTwo

open Matrix Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2 GroupIso.Deg2.Cl
  GroupIso.Deg2.W3Cl GroupIso.W5Cl GroupIso.W7ClTwo

/-- **The scalar-shift tuples in characteristic `2`** (`family:projected-equation-construction`,
"For a tensor square modulo its invariant pairing line, or an adjoint module modulo scalars,
equality after applying `g` is a matrix equation modulo a scalar … Collect all scalar shifts at
once using Lemma `family:scalar-shifts`, and select exactly the complete tuples belonging to the
specified correlated scalar subspace", with `family:scalar-shifts`). For `p = 2`, given the answer `o` of
`family:representation-reduction` and two points `x, y` in the flattened coordinates of its target
model, both in the numerator, compute a list of vectors `c` lying in the denominator
`⊕_j den_j + C` such that every element `g ∈ D` of the transporter (`g·x - y ∈ ⊕_j den_j + C`)
satisfies `g·x - y - c ∈ locDenA` for a listed `c`. Modulo `locDenA` (`A ⊕ 0` in the `T/A` and
`I_0` coordinates, `0` elsewhere), the class of `g·x - y` consists of the scalar shifts: the
multiples of `ω` in the `T/Kω` coordinates and in the second copies of the even `I_0`
coordinates (matrix equations modulo a scalar, `family:projected-equation-construction`), and the classes of the
`D`-fixed relations of `C`; the `ℓ`-values of the `I_0` coordinates are not part of it (they are
imposed in the branch, `two_branch`). At most `∏_i n_i² ≤ 4^d` shift tuples are realized (the
count of `family:scalar-shifts`), and each summand has at most
`|L_j| ≤ p^{d_i}` candidate shifts. The time is polynomial in the input length and the budget
`≥ p^{Σ d_i}`.

Proved in wave 10: the algorithm is `W10Shifts.shiftAlg2` (the characteristic-two analogue of
`W6Cl.shiftAlg`: candidate spans of the tracked copies, a factor search over the matrix equations
modulo the scalars `c c₀⁻¹`, the forced shifts, the combinations, and representatives in
`⊕_j den_j + C`), with its polynomial time (`W10Shifts.shiftAlg2_polyTime`), the listed vectors
in the denominator (`W10Shifts.shiftAlg2_listed`) and every realized difference listed modulo
`locDenA` (`W10Shifts.shiftAlg2_realized`, from `W10Shifts.combineL2_tracked`: the combinations
contain the tracked part of every realized difference; it uses `W10Shifts.natural_scalar_span`,
the scalars lie in the `F_p`-span of a stable classical group). -/
theorem two_shifts : ∃ sh : ClassicalQTMTInst × ReprRedOut × FVec × FVec → List FVec,
    ComputableInPolyTime sh encProjIn (encList QTMTInst.encFVec) ∧
      ∀ (I : ClassicalQTMTInst) (o : ReprRedOut) (x y : FVec), I.Valid →
        (I.factorOf.map Prod.fst).Nodup → ∀ hG : Good I.qtmt, I.qtmt.field.p = 2 →
        (haveI : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩; (toRR I.qtmt).Spec o) →
        ∀ [∀ j, Fact (o.model.S j).field.p.Prime]
          [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)],
        o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x) ∈ o.model.num →
        o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y) ∈ o.model.num →
        (∀ c ∈ sh (I, o, x, y), o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim c) ∈
          o.model.den I.qtmt.field.p) ∧
        ∀ ρ₁ ρ₂, ModelActs (toRR I.qtmt) o ρ₁ ρ₂ → ∀ g : (toRR I.qtmt).grp,
          o.model.rep ρ₁ ρ₂ g (o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x)) -
              o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y) ∈
            o.model.den I.qtmt.field.p →
          ∃ c ∈ sh (I, o, x, y),
            o.model.rep ρ₁ ρ₂ g (o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x)) -
                o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y) -
                o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim c) ∈
              locDenA o.model := by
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
  refine ⟨fun q => W10Shifts.shiftAlg2 (q.1.qtmt, q.2),
    W10Shifts.shiftAlg2_polyTime.comp
      (g := fun q : ClassicalQTMTInst × ReprRedOut × FVec × FVec => (q.1.qtmt, q.2)) (hq.prod hrest),
    ?_⟩
  intro I o x y hI _ hG hp2 hSpec _ _ _ _
  have : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩
  have : Fact I.qtmt.field.p.Prime := ⟨hG.rr.prime⟩
  have hSpec' := hSpec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hMod⟩, _⟩ := hSpec'
  obtain ⟨hfield, hM⟩ := hMod
  have hfield' : ∀ j, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = I.qtmt.field.p :=
    fun j => hfield _ (List.getElem_mem _)
  obtain ⟨ρ₁', ρ₂', -, -, hK, -⟩ := @hM _ _
  have hk : ∀ j, (o.model.S j).kind ≤ 5 := fun j => (hK j).1
  have hab : ∀ j, 2 ≤ (o.model.S j).kind → (o.model.S j).a = (o.model.S j).b :=
    fun j h => ((hK j).2.2.1 h).1
  have hJ : ∀ j, W10Shifts.FormOK (o.model.S j) := fun j h => by
    obtain ⟨h1, h2, h3, -⟩ := (hK j).2.2.2 h
    exact ⟨h1, h2, h3⟩
  exact ⟨W10Shifts.shiftAlg2_listed o x y hfield' hp2 hk hab hJ, fun ρ₁ ρ₂ hacts g hv =>
    W10Shifts.shiftAlg2_realized I o x y hI hG hp2 hSpec ρ₁ ρ₂ hacts g hv⟩

/-- **One fixed-shift branch in characteristic `2`** (`family:projected-equation-construction`). For `p = 2`, given the
answer `o` of `family:representation-reduction`, a point `x` of the numerator of its target model
and a point `z` (in flattened coordinates), compute a list of cosets `a ⟨S⟩` of elements of the
ambient group `qInv` (the elements of `∏_i GL(V_i)` preserving every bilinear and every quadratic
form on `W⁺` preserved by `D`) whose union meets `D` exactly in
`{g ∈ D : g·x - z ∈ brDen}`, `brDen = (⊕_j den_j + C) ∩ locDenA`: the full and Hermitian matrix
coordinates and the coordinates `T`, `T/Kω` (with the scalar shift fixed) and the second copies
are matched exactly, the `T/A` and `I_0` coordinates modulo `A`, and the `ℓ`-values of the `I_0`
coordinates lie in the affine subspace allowed by the correlated relations `C` and the scalars of
the even `I_0` coordinates. The branch solves the matrix and quadratic tuples together (`family:projected-equation-construction`), with additional additive equations for `I_0`. Reduced to the form step `two_forms` (everything up to the additive data on the
generators of `S` and its target): the answer is `resAlg` of the answer of `two_forms`
(`resAlg_spec`, `resAlg_polyTime`), with the algorithm of `struct:additive-kernel`
(`GroupIsoSec.AddKer.addKerAlg` with `Cited.sims71_normalClosure`). The time is polynomial in the
input length and the budget `≥ p^{Σ d_i}`. Proved (wave 10, for the branch condition `brDen`). -/
theorem two_branch : ∃ br : ClassicalQTMTInst × ReprRedOut × FVec × FVec → AmbOut,
    ComputableInPolyTime br encProjIn encAmbOut ∧
      ∀ (I : ClassicalQTMTInst) (o : ReprRedOut) (x z : FVec), I.Valid →
        (I.factorOf.map Prod.fst).Nodup → ∀ hG : Good I.qtmt, I.qtmt.field.p = 2 →
        (haveI : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩; (toRR I.qtmt).Spec o) →
        ∀ [∀ j, Fact (o.model.S j).field.p.Prime]
          [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)],
        o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x) ∈ o.model.num →
        ∀ ρ₁ ρ₂, ModelActs (toRR I.qtmt) o ρ₁ ρ₂ →
        ∃ cs : List ((toRR I.qtmt).Amb × List (toRR I.qtmt).Amb),
          List.Forall₂ (fun o c => TupRep (toRR I.qtmt) o.1 c.1 ∧
            List.Forall₂ (TupRep (toRR I.qtmt)) o.2 c.2) (br (I, o, x, z)) cs ∧
          (∀ c ∈ cs, c.1 ∈ qInv (toRR I.qtmt) ∧ ∀ g ∈ c.2, g ∈ qInv (toRR I.qtmt)) ∧
          ∀ g : (toRR I.qtmt).grp,
            o.model.rep ρ₁ ρ₂ g (o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x)) -
                o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim z) ∈
              brDen o.model I.qtmt.field.p ↔
            ∃ c ∈ cs, c.1⁻¹ * (g : (toRR I.qtmt).Amb) ∈ Subgroup.closure {h | h ∈ c.2} := by
  obtain ⟨fm, hfm, sfm⟩ := two_forms
  obtain ⟨nc, hncP, hnc⟩ := GroupIso.Cited.sims71_normalClosure
  have hak : ∀ A : GroupIsoSec.AddKerInst, A.Valid → A.Spec (GroupIsoSec.AddKer.addKerAlg nc A) :=
    fun A hA => GroupIsoSec.AddKer.addKerAlg_spec hnc A hA
  have hq : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec =>
      z.1.qtmt) encProjIn QTMTInst.enc := by
    have h1 : ComputableInPolyTime ClassicalQTMTInst.equivTuple ClassicalQTMTInst.enc
        (encPair QTMTInst.enc (encPair CentralProductPres.enc (encPair
          (encList (encPair encUnary encBool)) (encList (encPair encUnary QTMTInst.encFMat))))) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact (ComputableInPolyTime.fst _ _).comp (h1.comp (ComputableInPolyTime.fst _ _))
  refine ⟨fun z => resAlg (GroupIsoSec.AddKer.addKerAlg nc) (z.1.qtmt, fm z),
    (resAlg_polyTime (GroupIsoSec.AddKer.addKerAlg_polyTime hncP)).comp
      (g := fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => (z.1.qtmt, fm z))
      (hq.prod hfm), ?_⟩
  intro I o x z hI hd hG hp2 hSpec _ _ hx ρ₁ ρ₂ hacts
  exact resAlg_spec hak hG.rr (sfm I o x z hI hd hG hp2 hSpec hx ρ₁ ρ₂ hacts)

end GroupIso.W8ClTwo
