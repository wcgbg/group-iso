import GroupIso.Deg2.Cl.Defs
import GroupIso.MTC.Alg.Deg1PolyTime

/-!
# Polynomial-time access to the fields of the instances

Supporting lemmas for the classical solver (`Cl/`): the fields of a degree-2 instance
(`QTMTInst`), of an answer of `family:representation-reduction` (`ReprRedOut`) and of a
transporter answer with a straight-line program, read in polynomial time from their encodings;
`toRR` and the projected point `ptE` in polynomial time.
-/

namespace GroupIso.Deg2.Cl

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical

/-! ### Fields of an instance -/

theorem q_tup : ComputableInPolyTime QTMTInst.equivTuple QTMTInst.enc MTC.Alg.encQTup :=
  of_eq fun _ => rfl

theorem q_p : ComputableInPolyTime (fun J : QTMTInst => J.field.p) QTMTInst.enc encUnary :=
  (by polytime : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.1.1) MTC.Alg.encQTup
    encUnary).comp q_tup

theorem q_m : ComputableInPolyTime (fun J : QTMTInst => J.m) QTMTInst.enc encUnary :=
  (by polytime : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.1) MTC.Alg.encQTup
    encUnary).comp q_tup

theorem q_gens : ComputableInPolyTime (fun J : QTMTInst => J.gens) QTMTInst.enc encPermLs :=
  (by polytime : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.1) MTC.Alg.encQTup
    encPermLs).comp q_tup

theorem q_dims : ComputableInPolyTime (fun J : QTMTInst => J.dims) QTMTInst.enc
    (encList encUnary) :=
  (by polytime : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.1) MTC.Alg.encQTup
    (encList encUnary)).comp q_tup

theorem q_reps : ComputableInPolyTime (fun J : QTMTInst => J.reps) QTMTInst.enc
    (encList (encList QTMTInst.encFMat)) :=
  (by polytime : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.1) MTC.Alg.encQTup
    (encList (encList QTMTInst.encFMat))).comp q_tup

theorem q_shape : ComputableInPolyTime (fun J : QTMTInst => MTC.Alg.shapeT J.shape) QTMTInst.enc
    (encList (encList (encPair encUnary (encPair encBool encUnary)))) :=
  (by polytime : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.1) MTC.Alg.encQTup
    (encList (encList (encPair encUnary (encPair encBool encUnary))))).comp q_tup

theorem q_P : ComputableInPolyTime (fun J : QTMTInst => J.P) QTMTInst.enc
    (encList QTMTInst.encFVec) :=
  (by polytime : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.1)
    MTC.Alg.encQTup (encList QTMTInst.encFVec)).comp q_tup

theorem q_N : ComputableInPolyTime (fun J : QTMTInst => J.N) QTMTInst.enc
    (encList QTMTInst.encFVec) :=
  (by polytime : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.1)
    MTC.Alg.encQTup (encList QTMTInst.encFVec)).comp q_tup

theorem q_c : ComputableInPolyTime (fun J : QTMTInst => J.c) QTMTInst.enc
    (encList QTMTInst.encFVec) :=
  (by polytime : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.2.1)
    MTC.Alg.encQTup (encList QTMTInst.encFVec)).comp q_tup

theorem q_x : ComputableInPolyTime (fun J : QTMTInst => J.x) QTMTInst.enc QTMTInst.encFVec :=
  (by polytime : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.2.2.1)
    MTC.Alg.encQTup QTMTInst.encFVec).comp q_tup

theorem q_y : ComputableInPolyTime (fun J : QTMTInst => J.y) QTMTInst.enc QTMTInst.encFVec :=
  (by polytime : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.2.2.2.1)
    MTC.Alg.encQTup QTMTInst.encFVec).comp q_tup

theorem q_budget : ComputableInPolyTime (fun J : QTMTInst => J.budget) QTMTInst.enc encUnary :=
  (by polytime : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.2.2.2.2)
    MTC.Alg.encQTup encUnary).comp q_tup

/-! ### Fields of an answer of `family:representation-reduction` -/

/-- The encoding of `ReprRedOut.Tuple`. -/
noncomputable abbrev encOTup : ReprRedOut.Tuple ↪ List Bool :=
  encPair (encPair (encPair encUnary (encPair (encList QTMTInst.encFMat)
    (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec))))
    (encPair encUnary (encPair (encList QTMTInst.encFMat)
      (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec)))))
    (encPair QTMTInst.encFMat (encPair QTMTInst.encFMat
      (encPair (encList (encPair (encOption (encPair encUnary encBool))
        (encPair encUnary QTMTInst.encFMat))) (encPair ModelPres.enc QTMTInst.encFMat))))

theorem o_tup : ComputableInPolyTime ReprRedOut.equivTuple ReprRedOut.enc encOTup :=
  of_eq fun _ => rfl

theorem o_dimI : ComputableInPolyTime (fun o : ReprRedOut => o.modI.dim) ReprRedOut.enc
    encUnary :=
  (by polytime : ComputableInPolyTime (fun t : ReprRedOut.Tuple => t.1.1.1) encOTup
    encUnary).comp o_tup

theorem o_actI : ComputableInPolyTime (fun o : ReprRedOut => o.modI.act) ReprRedOut.enc
    (encList QTMTInst.encFMat) :=
  (by polytime : ComputableInPolyTime (fun t : ReprRedOut.Tuple => t.1.1.2.1) encOTup
    (encList QTMTInst.encFMat)).comp o_tup

theorem o_AI : ComputableInPolyTime (fun o : ReprRedOut => o.modI.A) ReprRedOut.enc
    (encList QTMTInst.encFVec) :=
  (by polytime : ComputableInPolyTime (fun t : ReprRedOut.Tuple => t.1.1.2.2.1) encOTup
    (encList QTMTInst.encFVec)).comp o_tup

theorem o_BI : ComputableInPolyTime (fun o : ReprRedOut => o.modI.B) ReprRedOut.enc
    (encList QTMTInst.encFVec) :=
  (by polytime : ComputableInPolyTime (fun t : ReprRedOut.Tuple => t.1.1.2.2.2) encOTup
    (encList QTMTInst.encFVec)).comp o_tup

theorem o_dimE : ComputableInPolyTime (fun o : ReprRedOut => o.modE.dim) ReprRedOut.enc
    encUnary :=
  (by polytime : ComputableInPolyTime (fun t : ReprRedOut.Tuple => t.1.2.1) encOTup
    encUnary).comp o_tup

theorem o_actE : ComputableInPolyTime (fun o : ReprRedOut => o.modE.act) ReprRedOut.enc
    (encList QTMTInst.encFMat) :=
  (by polytime : ComputableInPolyTime (fun t : ReprRedOut.Tuple => t.1.2.2.1) encOTup
    (encList QTMTInst.encFMat)).comp o_tup

theorem o_AE : ComputableInPolyTime (fun o : ReprRedOut => o.modE.A) ReprRedOut.enc
    (encList QTMTInst.encFVec) :=
  (by polytime : ComputableInPolyTime (fun t : ReprRedOut.Tuple => t.1.2.2.2.1) encOTup
    (encList QTMTInst.encFVec)).comp o_tup

theorem o_BE : ComputableInPolyTime (fun o : ReprRedOut => o.modE.B) ReprRedOut.enc
    (encList QTMTInst.encFVec) :=
  (by polytime : ComputableInPolyTime (fun t : ReprRedOut.Tuple => t.1.2.2.2.2) encOTup
    (encList QTMTInst.encFVec)).comp o_tup

theorem o_iota : ComputableInPolyTime (fun o : ReprRedOut => o.iota) ReprRedOut.enc
    QTMTInst.encFMat :=
  (by polytime : ComputableInPolyTime (fun t : ReprRedOut.Tuple => t.2.1) encOTup
    QTMTInst.encFMat).comp o_tup

theorem o_pi : ComputableInPolyTime (fun o : ReprRedOut => o.pi) ReprRedOut.enc
    QTMTInst.encFMat :=
  (by polytime : ComputableInPolyTime (fun t : ReprRedOut.Tuple => t.2.2.1) encOTup
    QTMTInst.encFMat).comp o_tup

theorem o_ker : ComputableInPolyTime (fun o : ReprRedOut => o.ker) ReprRedOut.enc
    (encList (encPair (encOption (encPair encUnary encBool)) (encPair encUnary QTMTInst.encFMat))) :=
  (by polytime : ComputableInPolyTime (fun t : ReprRedOut.Tuple => t.2.2.2.1) encOTup
    (encList (encPair (encOption (encPair encUnary encBool))
      (encPair encUnary QTMTInst.encFMat)))).comp o_tup


/-! ### Compositional forms -/

section CompositionalFields

variable {γ : Type} {enc : γ ↪ List Bool} {J : γ → QTMTInst} {o : γ → ReprRedOut}

@[fun_prop] theorem q_p' (hJ : ComputableInPolyTime J enc QTMTInst.enc) :
    ComputableInPolyTime (fun a => (J a).field.p) enc encUnary := q_p.comp hJ
@[fun_prop] theorem q_m' (hJ : ComputableInPolyTime J enc QTMTInst.enc) :
    ComputableInPolyTime (fun a => (J a).m) enc encUnary := q_m.comp hJ
@[fun_prop] theorem q_gens' (hJ : ComputableInPolyTime J enc QTMTInst.enc) :
    ComputableInPolyTime (fun a => (J a).gens) enc encPermLs := q_gens.comp hJ
@[fun_prop] theorem q_dims' (hJ : ComputableInPolyTime J enc QTMTInst.enc) :
    ComputableInPolyTime (fun a => (J a).dims) enc (encList encUnary) := q_dims.comp hJ
@[fun_prop] theorem q_reps' (hJ : ComputableInPolyTime J enc QTMTInst.enc) :
    ComputableInPolyTime (fun a => (J a).reps) enc (encList (encList QTMTInst.encFMat)) :=
  q_reps.comp hJ
@[fun_prop] theorem q_shape' (hJ : ComputableInPolyTime J enc QTMTInst.enc) :
    ComputableInPolyTime (fun a => MTC.Alg.shapeT (J a).shape) enc
      (encList (encList (encPair encUnary (encPair encBool encUnary)))) := q_shape.comp hJ
@[fun_prop] theorem q_c' (hJ : ComputableInPolyTime J enc QTMTInst.enc) :
    ComputableInPolyTime (fun a => (J a).c) enc (encList QTMTInst.encFVec) := q_c.comp hJ
@[fun_prop] theorem q_x' (hJ : ComputableInPolyTime J enc QTMTInst.enc) :
    ComputableInPolyTime (fun a => (J a).x) enc QTMTInst.encFVec := q_x.comp hJ
@[fun_prop] theorem q_y' (hJ : ComputableInPolyTime J enc QTMTInst.enc) :
    ComputableInPolyTime (fun a => (J a).y) enc QTMTInst.encFVec := q_y.comp hJ
@[fun_prop] theorem q_budget' (hJ : ComputableInPolyTime J enc QTMTInst.enc) :
    ComputableInPolyTime (fun a => (J a).budget) enc encUnary := q_budget.comp hJ
@[fun_prop] theorem o_dimI' (ho : ComputableInPolyTime o enc ReprRedOut.enc) :
    ComputableInPolyTime (fun a => (o a).modI.dim) enc encUnary := o_dimI.comp ho
@[fun_prop] theorem o_BI' (ho : ComputableInPolyTime o enc ReprRedOut.enc) :
    ComputableInPolyTime (fun a => (o a).modI.B) enc (encList QTMTInst.encFVec) := o_BI.comp ho
@[fun_prop] theorem o_dimE' (ho : ComputableInPolyTime o enc ReprRedOut.enc) :
    ComputableInPolyTime (fun a => (o a).modE.dim) enc encUnary := o_dimE.comp ho
@[fun_prop] theorem o_actE' (ho : ComputableInPolyTime o enc ReprRedOut.enc) :
    ComputableInPolyTime (fun a => (o a).modE.act) enc (encList QTMTInst.encFMat) :=
  o_actE.comp ho
@[fun_prop] theorem o_AE' (ho : ComputableInPolyTime o enc ReprRedOut.enc) :
    ComputableInPolyTime (fun a => (o a).modE.A) enc (encList QTMTInst.encFVec) := o_AE.comp ho
@[fun_prop] theorem o_BE' (ho : ComputableInPolyTime o enc ReprRedOut.enc) :
    ComputableInPolyTime (fun a => (o a).modE.B) enc (encList QTMTInst.encFVec) := o_BE.comp ho
@[fun_prop] theorem o_iota' (ho : ComputableInPolyTime o enc ReprRedOut.enc) :
    ComputableInPolyTime (fun a => (o a).iota) enc QTMTInst.encFMat := o_iota.comp ho
@[fun_prop] theorem o_pi' (ho : ComputableInPolyTime o enc ReprRedOut.enc) :
    ComputableInPolyTime (fun a => (o a).pi) enc QTMTInst.encFMat := o_pi.comp ho
@[fun_prop] theorem o_ker' (ho : ComputableInPolyTime o enc ReprRedOut.enc) :
    ComputableInPolyTime (fun a => (o a).ker) enc
      (encList (encPair (encOption (encPair encUnary encBool))
        (encPair encUnary QTMTInst.encFMat))) := o_ker.comp ho

end CompositionalFields

/-! ### `toRR` and the projected point -/

/-- The encoding of `ReprRedInst.Tuple`. -/
abbrev encRTup : ReprRedInst.Tuple ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList (encList QTMTInst.encFMat))
    (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
      (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec) encUnary)))))

theorem toRR_polyTime : ComputableInPolyTime toRR QTMTInst.enc ReprRedInst.enc := by
  have hg : ComputableInPolyTime (fun J : QTMTInst => ReprRedInst.equivTuple (toRR J))
      QTMTInst.enc encRTup :=
    (by polytime : ComputableInPolyTime (fun t : QTMTInst.Tuple => (t.1.1, t.2.2.2.1,
        t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2))
      MTC.Alg.encQTup encRTup).comp q_tup
  have hs : ComputableInPolyTime ReprRedInst.equivTuple.symm encRTup ReprRedInst.enc :=
    of_eq fun t => by rw [ReprRedInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have h := hs.comp hg
  convert h using 1
  funext J
  exact (ReprRedInst.equivTuple.symm_apply_apply (toRR J)).symm

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

theorem ptE_polyTime' {J : γ → QTMTInst} {o : γ → ReprRedOut} {b v : γ → FVec}
    (hJ : ComputableInPolyTime J enc QTMTInst.enc) (ho : ComputableInPolyTime o enc ReprRedOut.enc)
    (hb : ComputableInPolyTime b enc QTMTInst.encFVec)
    (hv : ComputableInPolyTime v enc QTMTInst.encFVec) :
    ComputableInPolyTime (fun a => ptE (J a) (o a) (b a) (v a)) enc QTMTInst.encFVec := by
  unfold ptE
  have hp := q_p.comp hJ
  have hE := o_dimE.comp ho
  have hI := o_dimI.comp ho
  have hpi := o_pi.comp ho
  have hio := o_iota.comp ho
  have hl : ComputableInPolyTime (fun a => (v a).length) enc encUnary :=
    (by polytime : ComputableInPolyTime (fun w : FVec => w.length) QTMTInst.encFVec
      encUnary).comp hv
  exact GroupIsoSec.CohomAlg2.vecAddP_polyTime' hp hE
    (GroupIsoSec.CohomAlg3.matVecR_polyTime' hp hE hI hpi
      (GroupIsoSec.CohomAlg3.matVecR_polyTime' hp hI hl hio hv)) hb

end Compositional

end GroupIso.Deg2.Cl
