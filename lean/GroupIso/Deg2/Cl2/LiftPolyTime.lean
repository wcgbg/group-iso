import GroupIso.Deg2.Cl2.LiftAlg
import GroupIso.Deg2.R4b.KerPolyTime

/-!
# The lift from `D` to `H` in polynomial time

The polynomial-time certificate of `W3Cl.liftAlg` (`Cl2/LiftAlg.lean`), for polynomial-time
membership and pointwise-stabilizer algorithms (`Cited.sims71_membership`,
`Cited.sims71_pointwiseStabilizer`): the vector group has `p^a ≤ budget` points, its generators and
the block-diagonal matrices are computed by `R4b.vecPermK`, `R4b.bdGen` and `tensorMatP`, the
programs are evaluated by `permOps.evalL` and concatenated by `catN`.
-/

namespace GroupIso.Deg2.W3Cl

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.Deg2.Cl
  GroupIso.Deg2.R4b GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.ModAlg

theorem sumShapeT_polyTime : ComputableInPolyTime sumShapeT encUnary encShapeT := by
  unfold sumShapeT
  polytime

theorem invsOfL_polyTime : ComputableInPolyTime
    (fun z : ℕ × List ℕ × List FMat => invsOfL z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList QTMTInst.encFMat)))
    (encList QTMTInst.encFMat) := by
  unfold invsOfL
  polytime

theorem invsOf_polyTime : ComputableInPolyTime (fun z : QTMTInst × List FMat => invsOf z.1 z.2)
    (encPair QTMTInst.enc (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat) := by
  have hp := qp_polyTime.comp (fst QTMTInst.enc (encList QTMTInst.encFMat))
  have hd := qdims_polyTime.comp (fst QTMTInst.enc (encList QTMTInst.encFMat))
  exact invsOfL_polyTime.comp (g := fun z : QTMTInst × List FMat => (z.1.field.p, z.1.dims, z.2))
    (hp.prod (hd.prod (snd _ _)))

theorem bdT_polyTime : ComputableInPolyTime (fun z : QTMTInst × List FMat => bdT z.1 z.2)
    (encPair QTMTInst.enc (encList QTMTInst.encFMat)) QTMTInst.encFMat := by
  unfold bdT
  have hp := qp_polyTime.comp (fst QTMTInst.enc (encList QTMTInst.encFMat))
  have hd := qdims_polyTime.comp (fst QTMTInst.enc (encList QTMTInst.encFMat))
  exact tensorMatP_polyTime' hp (dimSum_polyTime.comp hd) hd (snd _ _) invsOf_polyTime
    (sumShapeT_polyTime.comp ((by polytime : ComputableInPolyTime (fun l : List ℕ => l.length)
      (encList encUnary) encUnary).comp hd))

theorem gensV_polyTime : ComputableInPolyTime gensV QTMTInst.enc encPermLs := by
  have hbody : ComputableInPolyTime (fun q : QTMTInst × ℕ =>
      vecPermK q.1.field.p (dimSum q.1.dims) q.1.budget (bdGen q.1 q.2))
      (encPair QTMTInst.enc encUnary) (encList encUnary) := by
    have hI : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1) (encPair QTMTInst.enc encUnary)
      QTMTInst.enc := fst _ _
    exact vecPermK_polyTime.comp (g := fun q : QTMTInst × ℕ =>
      (q.1.field.p, dimSum q.1.dims, q.1.budget, bdGen q.1 q.2))
      ((qp_polyTime.comp hI).prod ((dimSum_polyTime.comp (qdims_polyTime.comp hI)).prod
        ((qbud_polyTime.comp hI).prod bdGen_polyTime)))
  unfold gensV
  have hr : ComputableInPolyTime (fun I : QTMTInst => List.range I.gens.length) QTMTInst.enc
      (encList encUnary) :=
    (by polytime : ComputableInPolyTime (fun l : List (List ℕ) => List.range l.length) encPermLs
      (encList encUnary)).comp qgens_polyTime
  exact mapWith (f := fun q : QTMTInst × ℕ => vecPermK q.1.field.p (dimSum q.1.dims) q.1.budget
    (bdGen q.1 q.2)) hbody id' hr

theorem grpV_polyTime : ComputableInPolyTime grpV QTMTInst.enc PermGrp.enc := by
  have h2 : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
      PermGrp.enc :=
    of_eq fun t => by simp only [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact h2.comp (g := fun J : QTMTInst => (nVec J, gensV J)) (nVec_polyTime.prod gensV_polyTime)

section Algs

variable {memb : PermGrp × List ℕ → Option SLP} {pws : PermGrp × List ℕ → ElemsOut}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
  (hpwsPT : ComputableInPolyTime pws (encPair PermGrp.enc (encList encUnary)) encElemsOut)

include hmembPT in
theorem liftP_polyTime : ComputableInPolyTime (fun z : QTMTInst × List FMat =>
    (memb (grpV z.1, vecPermK z.1.field.p (dimSum z.1.dims) z.1.budget (bdT z.1 z.2))).getD
      (⟨[], []⟩ : SLP)) (encPair QTMTInst.enc (encList QTMTInst.encFMat)) SLP.enc := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × List FMat => z.1)
      (encPair QTMTInst.enc (encList QTMTInst.encFMat)) QTMTInst.enc := fst _ _
  have hπ : ComputableInPolyTime (fun z : QTMTInst × List FMat =>
      vecPermK z.1.field.p (dimSum z.1.dims) z.1.budget (bdT z.1 z.2))
      (encPair QTMTInst.enc (encList QTMTInst.encFMat)) (encList encUnary) :=
    vecPermK_polyTime.comp (g := fun z : QTMTInst × List FMat =>
      (z.1.field.p, dimSum z.1.dims, z.1.budget, bdT z.1 z.2))
      ((qp_polyTime.comp hI).prod ((dimSum_polyTime.comp (qdims_polyTime.comp hI)).prod
        ((qbud_polyTime.comp hI).prod bdT_polyTime)))
  have hG : ComputableInPolyTime (fun z : QTMTInst × List FMat => grpV z.1)
      (encPair QTMTInst.enc (encList QTMTInst.encFMat)) PermGrp.enc :=
    grpV_polyTime.comp (g := fun z : QTMTInst × List FMat => z.1) hI
  have h1 : ComputableInPolyTime (fun z : QTMTInst × List FMat =>
      memb (grpV z.1, vecPermK z.1.field.p (dimSum z.1.dims) z.1.budget (bdT z.1 z.2)))
      (encPair QTMTInst.enc (encList QTMTInst.encFMat)) (encOption SLP.enc) :=
    hmembPT.comp (g := fun z : QTMTInst × List FMat =>
      (grpV z.1, vecPermK z.1.field.p (dimSum z.1.dims) z.1.budget (bdT z.1 z.2))) (hG.prod hπ)
  exact optionGetDWithInput (value := fun z : QTMTInst × List FMat =>
      memb (grpV z.1, vecPermK z.1.field.p (dimSum z.1.dims) z.1.budget (bdT z.1 z.2)))
    (fallback := fun _ => (⟨[], []⟩ : SLP)) h1 (const _)

include hmembPT in
theorem liftE_polyTime : ComputableInPolyTime (fun z : QTMTInst × List FMat => liftE memb z.1 z.2)
    (encPair QTMTInst.enc (encList QTMTInst.encFMat)) encPermL := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × List FMat => z.1)
      (encPair QTMTInst.enc (encList QTMTInst.encFMat)) QTMTInst.enc := fst _ _
  have he : ComputableInPolyTime (fun z : QTMTInst × List FMat => permOps.evalL z.1.m z.1.gens
      ((memb (grpV z.1, vecPermK z.1.field.p (dimSum z.1.dims) z.1.budget
        (bdT z.1 z.2))).getD ⟨[], []⟩))
      (encPair QTMTInst.enc (encList QTMTInst.encFMat)) (encList encPermL) :=
    permOps_evalL_polyTime.comp (g := fun z : QTMTInst × List FMat => ((z.1.m, z.1.gens),
      (memb (grpV z.1, vecPermK z.1.field.p (dimSum z.1.dims) z.1.budget
        (bdT z.1 z.2))).getD ⟨[], []⟩))
      (((qm_polyTime.comp hI).prod (qgens_polyTime.comp hI)).prod (liftP_polyTime hmembPT))
  have hh := listHeadDWithInput (list := fun z : QTMTInst × List FMat =>
    permOps.evalL z.1.m z.1.gens ((memb (grpV z.1, vecPermK z.1.field.p (dimSum z.1.dims)
      z.1.budget (bdT z.1 z.2))).getD ⟨[], []⟩)) (fallback := fun _ => ([] : List ℕ)) he (const _)
  exact hh

include hmembPT in
theorem slpH_polyTime : ComputableInPolyTime (fun z : QTMTInst × List ℕ => slpH memb z.1 z.2)
    (encPair QTMTInst.enc encPermL) SLP.enc := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × List ℕ => z.1)
      (encPair QTMTInst.enc encPermL) QTMTInst.enc := fst _ _
  have hG : ComputableInPolyTime (fun z : QTMTInst × List ℕ => (⟨z.1.m, z.1.gens⟩ : PermGrp))
      (encPair QTMTInst.enc encPermL) PermGrp.enc :=
    ((qm_polyTime.comp hI).prod (qgens_polyTime.comp hI)).of_enc_eq fun _ => rfl
  unfold slpH
  exact optionGetDWithInput
    (hmembPT.comp (g := fun z : QTMTInst × List ℕ => ((⟨z.1.m, z.1.gens⟩ : PermGrp), z.2))
      (hG.prod (snd _ _))) (const (⟨[], []⟩ : SLP))

include hmembPT hpwsPT in
/-- **The lift runs in polynomial time.** -/
theorem liftAlg_polyTime : ComputableInPolyTime (liftAlg memb pws)
    (encPair QTMTInst.enc encMatOut) encProjOut := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × MatOut => z.1)
      (encPair QTMTInst.enc encMatOut) QTMTInst.enc := fst _ _
  have hk : ComputableInPolyTime (fun z : QTMTInst × MatOut => kerGens pws z.1)
      (encPair QTMTInst.enc encMatOut) encPermLs := (kerGens_polyTime hpwsPT).comp hI
  have hlo : ComputableInPolyTime (fun q : (QTMTInst × List (List ℕ)) ×
      (List FMat × List (List FMat)) =>
      (liftE memb q.1.1 q.2.1, q.2.2.map (liftE memb q.1.1) ++ q.1.2))
      (encPair (encPair QTMTInst.enc encPermLs)
        (encPair (encList QTMTInst.encFMat) (encList (encList QTMTInst.encFMat))))
      (encPair encPermL encPermLs) := by
    have hle := liftE_polyTime hmembPT
    have hq1 : ComputableInPolyTime (fun q : (QTMTInst × List (List ℕ)) ×
        (List FMat × List (List FMat)) => q.1.1) (encPair (encPair QTMTInst.enc encPermLs)
        (encPair (encList QTMTInst.encFMat) (encList (encList QTMTInst.encFMat))))
        QTMTInst.enc := (fst _ _).comp (fst _ _)
    have hq2 : ComputableInPolyTime (fun q : (QTMTInst × List (List ℕ)) ×
        (List FMat × List (List FMat)) => q.1.2) (encPair (encPair QTMTInst.enc encPermLs)
        (encPair (encList QTMTInst.encFMat) (encList (encList QTMTInst.encFMat))))
        encPermLs := (snd _ _).comp (fst _ _)
    have hq3 : ComputableInPolyTime (fun q : (QTMTInst × List (List ℕ)) ×
        (List FMat × List (List FMat)) => q.2.1) (encPair (encPair QTMTInst.enc encPermLs)
        (encPair (encList QTMTInst.encFMat) (encList (encList QTMTInst.encFMat))))
        (encList QTMTInst.encFMat) := (fst _ _).comp (snd _ _)
    have hq4 : ComputableInPolyTime (fun q : (QTMTInst × List (List ℕ)) ×
        (List FMat × List (List FMat)) => q.2.2) (encPair (encPair QTMTInst.enc encPermLs)
        (encPair (encList QTMTInst.encFMat) (encList (encList QTMTInst.encFMat))))
        (encList (encList QTMTInst.encFMat)) := (snd _ _).comp (snd _ _)
    have h1 := hle.comp (g := fun q : (QTMTInst × List (List ℕ)) ×
        (List FMat × List (List FMat)) => (q.1.1, q.2.1)) (hq1.prod hq3)
    have h2 : ComputableInPolyTime (fun q : (QTMTInst × List (List ℕ)) ×
        (List FMat × List (List FMat)) => q.2.2.map (liftE memb q.1.1))
        (encPair (encPair QTMTInst.enc encPermLs)
          (encPair (encList QTMTInst.encFMat) (encList (encList QTMTInst.encFMat))))
        encPermLs :=
      mapWith (f := fun r : QTMTInst × List FMat => liftE memb r.1 r.2) hle hq1 hq4
    have happ : ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) => p.1 ++ p.2)
        (encPair encPermLs encPermLs) encPermLs := listAppend encPermL
    exact h1.prod (happ.comp (g := fun q : (QTMTInst × List (List ℕ)) ×
        (List FMat × List (List FMat)) => (q.2.2.map (liftE memb q.1.1), q.1.2)) (h2.prod hq2))
  have hf : ComputableInPolyTime (fun p : (QTMTInst × MatOut) × (List FMat × List (List FMat)) =>
      liftOut memb pws p.1.1 p.2)
      (encPair (encPair QTMTInst.enc encMatOut)
        (encPair (encList QTMTInst.encFMat) (encList (encList QTMTInst.encFMat))))
      (encPair encPermL encPermLs) := by
    have e : (fun p : (QTMTInst × MatOut) × (List FMat × List (List FMat)) =>
        liftOut memb pws p.1.1 p.2) = (fun q : (QTMTInst × List (List ℕ)) ×
          (List FMat × List (List FMat)) =>
          (liftE memb q.1.1 q.2.1, q.2.2.map (liftE memb q.1.1) ++ q.1.2)) ∘
        (fun p : (QTMTInst × MatOut) × (List FMat × List (List FMat)) =>
          ((p.1.1, kerGens pws p.1.1), p.2)) := by
      funext p
      rfl
    rw [e]
    have hp1 : ComputableInPolyTime (fun p : (QTMTInst × MatOut) × (List FMat × List (List FMat)) =>
        p.1.1) (encPair (encPair QTMTInst.enc encMatOut)
          (encPair (encList QTMTInst.encFMat) (encList (encList QTMTInst.encFMat))))
        QTMTInst.enc := (fst _ _).comp (fst _ _)
    exact hlo.comp ((hp1.prod ((kerGens_polyTime hpwsPT).comp hp1)).prod (snd _ _))
  have hout : ComputableInPolyTime (fun z : QTMTInst × MatOut =>
      z.2.map (liftOut memb pws z.1)) (encPair QTMTInst.enc encMatOut) QTMTInst.encOut :=
    optionMapWithInput (value := fun z : QTMTInst × MatOut => z.2)
      (f := fun z wg => liftOut memb pws z.1 wg) (snd _ _) hf
  have hcons : ComputableInPolyTime (fun z : QTMTInst × MatOut =>
      (z.2.map (liftOut memb pws z.1)).map fun o => o.1 :: o.2)
      (encPair QTMTInst.enc encMatOut) (encOption encPermLs) :=
    optionMapWithInput (value := fun z : QTMTInst × MatOut => z.2.map (liftOut memb pws z.1))
      (f := fun _ o => o.1 :: o.2) hout
      ((cons encPermL).comp (g := fun q : (QTMTInst × MatOut) × (List ℕ × List (List ℕ)) =>
        (q.2.1, q.2.2)) (((fst _ _).comp (snd _ _)).prod ((snd _ _).comp (snd _ _))))
  have hls : ComputableInPolyTime (fun z : QTMTInst × MatOut =>
      ((z.2.map (liftOut memb pws z.1)).map fun o => o.1 :: o.2).getD [])
      (encPair QTMTInst.enc encMatOut) encPermLs :=
    optionGetDWithInput (value := fun z : QTMTInst × MatOut =>
      (z.2.map (liftOut memb pws z.1)).map fun o => o.1 :: o.2)
      (fallback := fun _ => ([] : List (List ℕ))) hcons (const _)
  have hslps : ComputableInPolyTime (fun z : QTMTInst × MatOut =>
      (((z.2.map (liftOut memb pws z.1)).map fun o => o.1 :: o.2).getD []).map (slpH memb z.1))
      (encPair QTMTInst.enc encMatOut) (encList SLP.enc) :=
    mapWith (f := fun r : QTMTInst × List ℕ => slpH memb r.1 r.2) (slpH_polyTime hmembPT) hI hls
  have hcat := catN_polyTime.comp hslps
  have e : liftAlg memb pws = fun z : QTMTInst × MatOut => (z.2.map (liftOut memb pws z.1),
      catN ((((z.2.map (liftOut memb pws z.1)).map fun o => o.1 :: o.2).getD []).map
        (slpH memb z.1))) := by
    funext z
    rfl
  rw [e]
  exact hout.prod hcat

end Algs

end GroupIso.Deg2.W3Cl
