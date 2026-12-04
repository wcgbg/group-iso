import GroupIso.Deg2.Cl.Residual

/-!
# `prop:deg2-classical`: the classical degree-2 solver, assembled

`prop:deg2-classical` (statement, restated `prop:deg2-classical` and `prop:deg2-classical`), proof of `app:classical-transporter`. The definitions of the
instance (`ClassicalQTMTInst`, `CentralProductPres`, `ClassicalFactor`) are in
`Deg2/Classical.lean`. The theorem is proved here and not in that file: its proof uses
`family:representation-reduction` (`Classical.family_representation_reduction`), whose module
imports, through the list arithmetic of `GroupIsoSec/CohomTransport/`, the modules of §7 and §8
that import `Deg2/Classical.lean`.

The algorithm, for a valid instance `I`:

1. `cl_merge`: one argument space per factor of the product cover; then the instance `J` satisfies
   the setup promises `Good` (`cl_good`).
2. `family:representation-reduction` on `toRR J`: `Q ↪ I → E` with `H^1(D, E) = 0` and a
   degree-one presentation of `ker π` (Step C1).
3. `cl_origin`: the change of origin `b ∈ E` (Step C2).
4. `cl_projected`: the complete linear transporter from `X = πι x + b` to `Y = πι y + b` in `E`
   (Steps C3–C4), with the factors and supplied coordinates of the merged instance and the
   explicit target model of `E`.
5. `cl_residual`: the residual degree-one transporter in `ker π`, and the answer in `H`
   (Step C5).
-/

namespace GroupIso.Deg2.Cl

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical

/-- `πι(v) + b` lies in the numerator of `E` when `v ∈ N` and `b` is a change of origin. -/
theorem ptE_mem (J : QTMTInst) (o : ReprRedOut) (b : FVec) (hG : Good J)
    (ho : haveI : Fact (toRR J).p.Prime := ⟨hG.rr.prime⟩; (toRR J).Spec o) (hb : OriginOK J o b)
    {v : FVec} (hlen : v.length = J.D)
    (hv : decVec (decFp J.field.p) J.D v ∈ J.Nsp (decFp J.field.p)) :
    decVec (decFp J.field.p) o.modE.dim (ptE J o b v) ∈ (toRR J).numOf o.modE := by
  have : Fact J.field.p.Prime := ⟨hG.rr.prime⟩
  obtain ⟨ρI, ρE, -, -, -, -, -, -, -, -, hι, -, hπ, -⟩ := ho
  rw [ptE, GroupIsoSec.CohomAlg2.decVec_vecAddP, GroupIsoSec.CohomAlg3.decVec_matVecR,
    GroupIsoSec.CohomAlg3.decVec_matVecR, hlen]
  exact add_mem (hπ.1 _ (hι.1 _ hv)) hb.1

/-- The degree-2 instance of a classical instance, in polynomial time. -/
theorem qtmt_polyTime : ComputableInPolyTime (fun I : ClassicalQTMTInst => I.qtmt)
    ClassicalQTMTInst.enc QTMTInst.enc :=
  (fst _ _).comp (of_eq fun _ => rfl : ComputableInPolyTime ClassicalQTMTInst.equivTuple
    ClassicalQTMTInst.enc (encPair QTMTInst.enc (encPair CentralProductPres.enc
      (encPair (encList (encPair encUnary encBool)) (encList (encPair encUnary QTMTInst.encFMat))))))

end GroupIso.Deg2.Cl

namespace GroupIso.Deg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical Cl

/-- **`prop:deg2-classical`** (restated `prop:deg2-classical` and `prop:deg2-classical`; proof of `app:classical-transporter`): the
degree-2 quotient tensor module transporter over `F_p` can be solved in time `p^{O(d)} poly(ℓ)`
when the acting group is an explicit central product of classical groups in the stable range,
acting on natural, dual or Frobenius-twisted modules of its factors.

Proved from the steps of the classical solver (`Cl/`): `cl_merge` and `cl_good` (setup),
`family_representation_reduction` (Step C1), `cl_origin` (C2), `cl_projected` (C3–C4) and
`cl_residual` (C5). -/
theorem prop_deg2_classical : ∃ alg : ClassicalQTMTInst → TransOut,
    ComputableInPolyTime alg ClassicalQTMTInst.enc QTMTInst.encOut ∧
      ∀ I : ClassicalQTMTInst, I.Valid → I.qtmt.SpecFp (alg I) := by
  obtain ⟨mg, hmg, smg⟩ := cl_merge
  obtain ⟨rr, hrr, srr⟩ := family_representation_reduction
  obtain ⟨og, hog, sog⟩ := cl_origin
  obtain ⟨pj, hpj, spj⟩ := cl_projected
  obtain ⟨rs, hrs, srs⟩ := cl_residual
  let F : ClassicalQTMTInst → TransOut := fun K =>
    rs (K.qtmt, rr (toRR K.qtmt), pj (K, rr (toRR K.qtmt),
      ptE K.qtmt (rr (toRR K.qtmt)) (og (K.qtmt, rr (toRR K.qtmt))) K.qtmt.x,
      ptE K.qtmt (rr (toRR K.qtmt)) (og (K.qtmt, rr (toRR K.qtmt))) K.qtmt.y))
  have hF : ComputableInPolyTime F ClassicalQTMTInst.enc QTMTInst.encOut := by
    have hK : ComputableInPolyTime (fun K : ClassicalQTMTInst => K) ClassicalQTMTInst.enc
        ClassicalQTMTInst.enc := id'
    have hJ : ComputableInPolyTime (fun K : ClassicalQTMTInst => K.qtmt) ClassicalQTMTInst.enc
        QTMTInst.enc := qtmt_polyTime
    have ho : ComputableInPolyTime (fun K : ClassicalQTMTInst => rr (toRR K.qtmt))
        ClassicalQTMTInst.enc ReprRedOut.enc :=
      hrr.comp (toRR_polyTime.comp hJ)
    have hb : ComputableInPolyTime (fun K : ClassicalQTMTInst => og (K.qtmt, rr (toRR K.qtmt)))
        ClassicalQTMTInst.enc QTMTInst.encFVec := hog.comp (hJ.prod ho)
    have hxJ : ComputableInPolyTime (fun K : ClassicalQTMTInst => K.qtmt.x) ClassicalQTMTInst.enc
        QTMTInst.encFVec := q_x.comp hJ
    have hyJ : ComputableInPolyTime (fun K : ClassicalQTMTInst => K.qtmt.y) ClassicalQTMTInst.enc
        QTMTInst.encFVec := q_y.comp hJ
    have hX : ComputableInPolyTime (fun K : ClassicalQTMTInst =>
        ptE K.qtmt (rr (toRR K.qtmt)) (og (K.qtmt, rr (toRR K.qtmt))) K.qtmt.x)
        ClassicalQTMTInst.enc QTMTInst.encFVec := ptE_polyTime' hJ ho hb hxJ
    have hY : ComputableInPolyTime (fun K : ClassicalQTMTInst =>
        ptE K.qtmt (rr (toRR K.qtmt)) (og (K.qtmt, rr (toRR K.qtmt))) K.qtmt.y)
        ClassicalQTMTInst.enc QTMTInst.encFVec := ptE_polyTime' hJ ho hb hyJ
    have hIn : ComputableInPolyTime (fun K : ClassicalQTMTInst => (K, rr (toRR K.qtmt),
        ptE K.qtmt (rr (toRR K.qtmt)) (og (K.qtmt, rr (toRR K.qtmt))) K.qtmt.x,
        ptE K.qtmt (rr (toRR K.qtmt)) (og (K.qtmt, rr (toRR K.qtmt))) K.qtmt.y))
        ClassicalQTMTInst.enc encProjIn := hK.prod (ho.prod (hX.prod hY))
    have hP : ComputableInPolyTime (fun K : ClassicalQTMTInst => pj (K, rr (toRR K.qtmt),
        ptE K.qtmt (rr (toRR K.qtmt)) (og (K.qtmt, rr (toRR K.qtmt))) K.qtmt.x,
        ptE K.qtmt (rr (toRR K.qtmt)) (og (K.qtmt, rr (toRR K.qtmt))) K.qtmt.y))
        ClassicalQTMTInst.enc encProjOut := hpj.comp hIn
    have hR : ComputableInPolyTime (fun K : ClassicalQTMTInst => (K.qtmt, rr (toRR K.qtmt),
        pj (K, rr (toRR K.qtmt),
          ptE K.qtmt (rr (toRR K.qtmt)) (og (K.qtmt, rr (toRR K.qtmt))) K.qtmt.x,
          ptE K.qtmt (rr (toRR K.qtmt)) (og (K.qtmt, rr (toRR K.qtmt))) K.qtmt.y)))
        ClassicalQTMTInst.enc encResIn := hJ.prod (ho.prod hP)
    exact hrs.comp hR
  refine ⟨fun I => F (mg I), hF.comp hmg, fun I hI => ?_⟩
  obtain ⟨hv, hd, htr⟩ := smg I hI
  apply htr
  have hG := cl_good _ hv hd
  have : Fact (toRR (mg I).qtmt).p.Prime := ⟨hG.rr.prime⟩
  have ho := srr (toRR (mg I).qtmt) hG.rr
  have hb := sog (mg I).qtmt _ hG ho
  have hV := hG.valid.2.2
  have hX := ptE_mem (mg I).qtmt _ _ hG ho hb (hV.vecs_wf (mg I).qtmt.x (by simp)).1 hV.x_mem
  have hY := ptE_mem (mg I).qtmt _ _ hG ho hb (hV.vecs_wf (mg I).qtmt.y (by simp)).1 hV.y_mem
  exact srs (mg I).qtmt _ _ _ hG ho hb (spj (mg I) _ _ _ hv hd hG ho hX hY)

end GroupIso.Deg2
