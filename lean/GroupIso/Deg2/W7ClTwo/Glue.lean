import GroupIso.Deg2.W7ClTwo.Model
import GroupIso.Deg2.W5Cl.ModelRead
import GroupIso.Deg2.W4Cl.Correct

/-!
# The characteristic-two ambient step from the target coordinates

`cl_ambient_two_of_model` proves the statement of `W5Cl.cl_ambient_two` (Steps C3–C4 of the
classical solver for `p = 2`, Subsubsection `family:projected-equation-construction`) from the sub-step `two_model_ambient` (`W7ClTwo/Model.lean`):

* the points `X, Y` of `E` are carried to the target model by the explicit isomorphism of
  `family:representation-reduction` (`W5Cl.modelVec`, `family:representation-reduction`, `family:projected-equation-construction`); they lie
  in its numerator, and the transporter in `E` is the transporter modulo `⊕_j den_j + C` in the
  model (`W5Cl.isoVia_iff`);
* the cosets returned by `two_model_ambient` lie in the ambient group `qInv`, in which `D` has
  index at most the budget (`qInv_index_of_valid`, `family:derived-filter-construction`), as `AmbSpec` requires.
-/

namespace GroupIso.W7ClTwo

open Matrix Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2 GroupIso.Deg2.Cl
  GroupIso.Deg2.W3Cl GroupIso.W5Cl

/-- The characteristic-two ambient step, from the sub-step on the target coordinates. -/
noncomputable def twoAm (sub : ClassicalQTMTInst × ReprRedOut × FVec × FVec → AmbOut)
    (z : ClassicalQTMTInst × ReprRedOut × FVec × FVec) : AmbOut :=
  sub (z.1, z.2.1, modelVec z.1.qtmt.field.p z.2.1 z.2.2.1, modelVec z.1.qtmt.field.p z.2.1 z.2.2.2)

theorem twoAm_polyTime {sub : ClassicalQTMTInst × ReprRedOut × FVec × FVec → AmbOut}
    (hsub : ComputableInPolyTime sub encProjIn encAmbOut) :
    ComputableInPolyTime (twoAm sub) encProjIn encAmbOut := by
  unfold twoAm
  have hI : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => z.1)
      encProjIn ClassicalQTMTInst.enc := ComputableInPolyTime.fst _ _
  have hq : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => z.1.qtmt)
      encProjIn QTMTInst.enc := by
    have h1 : ComputableInPolyTime ClassicalQTMTInst.equivTuple ClassicalQTMTInst.enc
        (encPair QTMTInst.enc (encPair CentralProductPres.enc (encPair
          (encList (encPair encUnary encBool)) (encList (encPair encUnary QTMTInst.encFMat))))) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact (ComputableInPolyTime.fst _ _).comp (h1.comp (ComputableInPolyTime.fst _ _))
  have ho : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => z.2.1)
      encProjIn ReprRedOut.enc := by polytime
  have hX : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => z.2.2.1)
      encProjIn QTMTInst.encFVec := by polytime
  have hY : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => z.2.2.2)
      encProjIn QTMTInst.encFVec := by polytime
  have hp := q_p' hq
  have hm : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec =>
      mdimL z.2.1) encProjIn encUnary := mdimL_polyTime.comp ho
  have hmv : ∀ {V : ClassicalQTMTInst × ReprRedOut × FVec × FVec → FVec},
      ComputableInPolyTime V encProjIn QTMTInst.encFVec →
      ComputableInPolyTime (fun z => modelVec z.1.qtmt.field.p z.2.1 (V z)) encProjIn
        QTMTInst.encFVec := fun hV =>
    GroupIsoSec.CohomAlg3.matVecR_polyTime' hp hm (o_dimE' ho) (o_toModel.comp ho) hV
  have hg : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec =>
      (z.1, z.2.1, modelVec z.1.qtmt.field.p z.2.1 z.2.2.1,
        modelVec z.1.qtmt.field.p z.2.1 z.2.2.2)) encProjIn encProjIn :=
    hI.prod (ho.prod ((hmv hX).prod (hmv hY)))
  exact hsub.comp hg

/-- **Steps C3–C4 in characteristic `2`, from the target coordinates** (`family:projected-equation-construction`, `family:derived-filter-construction`): the statement of `W5Cl.cl_ambient_two`, from `two_model_ambient` and
`qInv_index_of_valid`. -/
theorem cl_ambient_two_of_model : ∃ am : ClassicalQTMTInst × ReprRedOut × FVec × FVec → AmbOut,
    ComputableInPolyTime am encProjIn encAmbOut ∧
      ∀ (I : ClassicalQTMTInst) (o : ReprRedOut) (X Y : FVec), I.Valid →
        (I.factorOf.map Prod.fst).Nodup → ∀ hG : Good I.qtmt, I.qtmt.field.p = 2 →
        (haveI : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩; (toRR I.qtmt).Spec o) →
        decVec (decFp I.qtmt.field.p) o.modE.dim X ∈ (toRR I.qtmt).numOf o.modE →
        decVec (decFp I.qtmt.field.p) o.modE.dim Y ∈ (toRR I.qtmt).numOf o.modE →
        ProjAmbSpec I.qtmt o X Y (am (I, o, X, Y)) := by
  obtain ⟨sub, hsub, ssub⟩ := two_model_ambient
  refine ⟨twoAm sub, twoAm_polyTime hsub, ?_⟩
  intro I o X Y hI hd hG hp2 hSpec hX hY
  set J := I.qtmt with hJ
  have : Fact (toRR J).p.Prime := ⟨hG.rr.prime⟩
  have : Fact J.field.p.Prime := ⟨hG.rr.prime⟩
  intro ρE hρE
  obtain ⟨ρI, ρE₀, -, hPE, -, -, hInvN, -, -, -, -, -, -, -, ⟨-, hMod⟩, -⟩ := id hSpec
  have hE : ρE₀ = ρE := W4Cl.presRep_unique hPE hρE
  subst hE
  obtain ⟨hfield, hMod⟩ := hMod
  have : ∀ j, Fact (o.model.S j).field.p.Prime := fun j =>
    ⟨(hfield _ (List.getElem_mem _)).1.prime⟩
  have : ∀ j, Fact (Irreducible (o.model.S j).field.toPoly) := fun j =>
    ⟨(hfield _ (List.getElem_mem _)).1.irreducible⟩
  obtain ⟨ρ₁, ρ₂, hB₁, hB₂, -, -, -, hiso, -⟩ := hMod
  have hacts : ModelActs (toRR J) o ρ₁ ρ₂ := fun j => ⟨hB₁ j, hB₂ j⟩
  -- the points in the model
  set p := J.field.p
  have hmd : mdimL o = o.model.dim := mdimL_eq o
  set f : (Fin o.modE.dim → ZMod (toRR J).p) → o.model.Amb := fun v =>
    o.model.unflat ((toRR J).matMap o.model.dim o.modE.dim o.toModel v) with hf
  have hfx' : ∀ V : FVec, o.model.unflat (decVec (decFp p) o.model.dim (modelVec p o V)) =
      f (decVec (decFp p) o.modE.dim V) := by
    intro V
    simp only [modelVec, hmd, f]
    rw [GroupIsoSec.CohomAlg3.decVec_matVecR]
    rfl
  have hxn : o.model.unflat (decVec (decFp p) o.model.dim (modelVec p o X)) ∈ o.model.num := by
    rw [hfx' X]
    exact hiso.2.1 _ hX
  have hyn : o.model.unflat (decVec (decFp p) o.model.dim (modelVec p o Y)) ∈ o.model.num := by
    rw [hfx' Y]
    exact hiso.2.1 _ hY
  obtain ⟨cs, hF, hM, he⟩ := ssub I o (modelVec p o X) (modelVec p o Y) hI hd hG hp2 hSpec hxn hyn
    ρ₁ ρ₂ hacts
  have hidx : 0 < ((toRR J).grp.subgroupOf (qInv (toRR J))).index :=
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine ⟨qInv (toRR J), grp_le_qInv _, hidx, qInv_index_of_valid _ hG.rr, cs, hF, hM,
    fun g => ?_⟩
  have key : ∀ (hg : g ∈ (toRR J).grp),
      ((ρE₀ ⟨g, hg⟩ : GL (Fin o.modE.dim) (ZMod J.field.p)) : Matrix _ _ _).mulVec
          (decVec (decFp J.field.p) o.modE.dim X) - decVec (decFp J.field.p) o.modE.dim Y ∈
        (toRR J).denOf o.modE ↔
      ∃ c ∈ cs, c.1⁻¹ * g ∈ Subgroup.closure {h | h ∈ c.2} := by
    intro hg
    have h1 := isoVia_iff hiso hInvN ⟨g, hg⟩ hX hY
    rw [← hfx' X, ← hfx' Y] at h1
    exact h1.trans (he ⟨g, hg⟩)
  constructor
  · rintro ⟨hg, hm⟩
    exact ⟨hg, (key hg).1 hm⟩
  · rintro ⟨hg, hm⟩
    exact ⟨hg, (key hg).2 hm⟩

end GroupIso.W7ClTwo
