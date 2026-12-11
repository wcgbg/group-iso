import GroupIso.Deg2.W8ClTwo.Steps
import GroupIso.Deg2.W5Cl.ModelRead
import GroupIso.Deg2.Cl.Access
import GroupIso.Deg2.Alg2.FpArithPolyTime

/-!
# The characteristic-two ambient step from the scalar shifts and the branches

`two_model_ambient_of_steps` proves the statement of `W7ClTwo.two_model_ambient` (Steps C3–C4 of
the classical solver for `p = 2` on the coordinates of the target model, `family:projected-equation-construction`)
from `two_shifts` and `two_branch` (`W8ClTwo/Steps.lean`): the answer is the list of the cosets
of all branches `z = y + c`, for the listed scalar shifts `c` ("the complete ambient solution
cosets for all scalar-shift tuples", `family:projected-equation-construction`). An element `g ∈ D` lies in the
transporter exactly when `g·x - (y + c)` lies in the branch denominator
`brDen = (⊕_j den_j + C) ∩ locDenA` for a listed `c`: the shifts lie in `⊕_j den_j + C`, which
contains `brDen` (`brDen_le_den`), and every element of the transporter has its shift listed
modulo `locDenA`.
-/

namespace GroupIso.W8ClTwo

open Matrix Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2 GroupIso.Deg2.Cl
  GroupIso.Deg2.W3Cl GroupIso.W5Cl GroupIso.W7ClTwo

/-- **The characteristic-two ambient step from its parts**: the branches `z = y + c` of the
listed shifts `c`, concatenated. -/
noncomputable def twoAmb (sh : ClassicalQTMTInst × ReprRedOut × FVec × FVec → List FVec)
    (br : ClassicalQTMTInst × ReprRedOut × FVec × FVec → AmbOut)
    (z : ClassicalQTMTInst × ReprRedOut × FVec × FVec) : AmbOut :=
  (sh z).flatMap fun c =>
    br (z.1, z.2.1, z.2.2.1, Deg2.Alg2.FpA.vecAddP z.1.qtmt.field.p (mdimL z.2.1) z.2.2.2 c)

theorem twoAmb_polyTime {sh : ClassicalQTMTInst × ReprRedOut × FVec × FVec → List FVec}
    {br : ClassicalQTMTInst × ReprRedOut × FVec × FVec → AmbOut}
    (hsh : ComputableInPolyTime sh encProjIn (encList QTMTInst.encFVec))
    (hbr : ComputableInPolyTime br encProjIn encAmbOut) :
    ComputableInPolyTime (twoAmb sh br) encProjIn encAmbOut := by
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
  refine ComputableInPolyTime.flatMapWithInput hsh ?_
  have hz : ComputableInPolyTime
      (fun q : (ClassicalQTMTInst × ReprRedOut × FVec × FVec) × FVec => q.1)
      (encPair encProjIn QTMTInst.encFVec) encProjIn := ComputableInPolyTime.fst _ _
  have hc : ComputableInPolyTime
      (fun q : (ClassicalQTMTInst × ReprRedOut × FVec × FVec) × FVec => q.2)
      (encPair encProjIn QTMTInst.encFVec) QTMTInst.encFVec := ComputableInPolyTime.snd _ _
  exact hbr.comp ((hI.comp hz).prod ((ho.comp hz).prod ((hX.comp hz).prod
    (Deg2.Alg2.FpA.vecAddP_polyTime' (hp.comp hz) (hm.comp hz) (hY.comp hz) hc))))

/-- **Steps C3–C4 in characteristic `2` on the target coordinates, from the scalar shifts and the
branches** (`family:projected-equation-construction`): the statement of `W7ClTwo.two_model_ambient`, from
`two_shifts` and `two_branch`. -/
theorem two_model_ambient_of_steps :
    ∃ am : ClassicalQTMTInst × ReprRedOut × FVec × FVec → AmbOut,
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
            ∃ c ∈ cs, c.1⁻¹ * (g : (toRR I.qtmt).Amb) ∈ Subgroup.closure {h | h ∈ c.2} := by
  obtain ⟨sh, hsh, ssh⟩ := two_shifts
  obtain ⟨br, hbr, sbr⟩ := two_branch
  refine ⟨twoAmb sh br, twoAmb_polyTime hsh hbr, ?_⟩
  intro I o x y hI hd hG hp2 hSpec _ _ hx hy ρ₁ ρ₂ hacts
  have : Fact I.qtmt.field.p.Prime := ⟨hG.rr.prime⟩
  have hfp : ∀ j, (o.model.S j).field.p = I.qtmt.field.p := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hMod⟩, _⟩ := hSpec
    exact fun j => (hMod.1 _ (List.getElem_mem _)).2
  have hz : ∀ c, o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim
        (Deg2.Alg2.FpA.vecAddP I.qtmt.field.p (mdimL o) y c)) =
      o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y) +
        o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim c) := by
    intro c
    rw [mdimL_eq, Deg2.Alg2.FpA.decVec_vecAddP, unflat_add' o.model hfp]
  obtain ⟨hshC, hshR⟩ := ssh I o x y hI hd hG hp2 hSpec hx hy
  obtain ⟨cs, hF, hM, he⟩ := branches_union' (qInv (toRR I.qtmt))
    (fun c => br (I, o, x, Deg2.Alg2.FpA.vecAddP I.qtmt.field.p (mdimL o) y c))
    (fun c g => o.model.rep ρ₁ ρ₂ g
        (o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x)) -
      o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim
        (Deg2.Alg2.FpA.vecAddP I.qtmt.field.p (mdimL o) y c)) ∈
          brDen o.model I.qtmt.field.p)
    (sh (I, o, x, y)) (fun c _ => sbr I o x _ hI hd hG hp2 hSpec hx ρ₁ ρ₂ hacts)
  refine ⟨cs, hF, hM, fun g => ?_⟩
  rw [← he g]
  constructor
  · intro h
    obtain ⟨c, hc, hc'⟩ := hshR ρ₁ ρ₂ hacts g h
    refine ⟨c, hc, ?_⟩
    simp only [hz c, ← sub_sub]
    exact AddSubgroup.mem_inf.2 ⟨AddSubgroup.sub_mem _ h (hshC c hc), hc'⟩
  · rintro ⟨c, hc, h⟩
    rw [hz c, ← sub_sub] at h
    have h2 := add_mem (brDen_le_den o.model I.qtmt.field.p h) (hshC c hc)
    rwa [sub_add_cancel] at h2

end GroupIso.W8ClTwo
