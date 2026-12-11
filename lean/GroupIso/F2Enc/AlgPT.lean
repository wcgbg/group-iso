import GroupIso.F2Enc.Alg
import GroupIso.Deg2.Enc.PT
import GroupIso.Deg2.R4b.KerPolyTime
import GroupIso.W4DMisc.LocalSizePT
import GroupIso.Deg2.Alg2.FibPolyTime

/-!
# Transporters in the original encoding with an additive kernel: polynomial time

Certificates for the algorithm `symAlg` of `GroupIso/F2Enc/Alg.lean`, from those of the scheme's
operations (`GrpEncScheme`), of the cited permutation-group algorithms (`memb`, `pres`), of the
algorithm `A` for the permutation-group form, of the carried elements (`CarPT.lean`) and of the
span closure (`Span.lean`).
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg GroupIso.W4DMisc GroupIso.F1Deg2 GroupIso.GroupIsoSec.CohomAlg2
  Turing.MultiTapeTM ComputableInPolyTime

variable {S : GrpEncScheme}

local notation "E" => QTMTSymInst.encI S

/-! ### Fields of an instance -/

/-- The encoding of the tuple form. -/
noncomputable abbrev encST (S : GrpEncScheme) :
    QTMTEncInst × S.Dsc × List S.El × ℕ ↪ List Bool :=
  encPair QTMTEncInst.enc (encPair S.encDsc (encPair (encList S.encEl) encUnary))

theorem sT_polyTime : ComputableInPolyTime (QTMTSymInst.equivTuple (S := S)) E (encST S) :=
  of_eq fun _ => rfl

theorem s_enc : ComputableInPolyTime (fun I : QTMTSymInst S => I.enc) E QTMTEncInst.enc :=
  (fst _ _).comp sT_polyTime

theorem s_dsc : ComputableInPolyTime (fun I : QTMTSymInst S => I.dsc) E S.encDsc :=
  (snd _ _).fst'.comp sT_polyTime

theorem s_gensE : ComputableInPolyTime (fun I : QTMTSymInst S => I.gensE) E (encList S.encEl) :=
  (snd _ _).snd'.fst'.comp sT_polyTime

theorem s_a : ComputableInPolyTime (fun I : QTMTSymInst S => I.a) E encUnary :=
  (snd _ _).snd'.snd'.comp sT_polyTime

theorem s_B : ComputableInPolyTime (fun I : QTMTSymInst S => I.B) E QTMTInst.enc :=
  e_base.comp s_enc

theorem s_tup : ComputableInPolyTime (fun I : QTMTSymInst S => QTMTInst.equivTuple I.B) E
    Alg.encQT :=
  Alg.tuple_polyTime.comp s_B

theorem s_p : ComputableInPolyTime (fun I : QTMTSymInst S => I.B.field.p) E encUnary := by
  have h := s_tup (S := S)
  exact (show ComputableInPolyTime (fun I : QTMTSymInst S => (QTMTInst.equivTuple I.B).1.1) E
    encUnary by polytime)

theorem s_dims : ComputableInPolyTime (fun I : QTMTSymInst S => I.B.dims) E (encList encUnary) := by
  have h := s_tup (S := S)
  exact (show ComputableInPolyTime (fun I : QTMTSymInst S => (QTMTInst.equivTuple I.B).2.2.2.1) E
    (encList encUnary) by polytime)

theorem s_shapeT : ComputableInPolyTime (fun I : QTMTSymInst S => shapeT I.B.shape) E encShapeT := by
  have h := s_tup (S := S)
  exact (show ComputableInPolyTime (fun I : QTMTSymInst S =>
    (QTMTInst.equivTuple I.B).2.2.2.2.2.1) E encShapeT by polytime)

theorem s_P : ComputableInPolyTime (fun I : QTMTSymInst S => I.B.P) E (encList QTMTInst.encFVec) := by
  have h := s_tup (S := S)
  exact (show ComputableInPolyTime (fun I : QTMTSymInst S =>
    (QTMTInst.equivTuple I.B).2.2.2.2.2.2.1) E (encList QTMTInst.encFVec) by polytime)

theorem s_x : ComputableInPolyTime (fun I : QTMTSymInst S => I.B.x) E QTMTInst.encFVec := by
  have h := s_tup (S := S)
  exact (show ComputableInPolyTime (fun I : QTMTSymInst S =>
    (QTMTInst.equivTuple I.B).2.2.2.2.2.2.2.2.2.1) E QTMTInst.encFVec by polytime)

theorem s_y : ComputableInPolyTime (fun I : QTMTSymInst S => I.B.y) E QTMTInst.encFVec := by
  have h := s_tup (S := S)
  exact (show ComputableInPolyTime (fun I : QTMTSymInst S =>
    (QTMTInst.equivTuple I.B).2.2.2.2.2.2.2.2.2.2.1) E QTMTInst.encFVec by polytime)

theorem s_D : ComputableInPolyTime (fun I : QTMTSymInst S => dimD I) E encUnary := by
  have h := s_x (S := S)
  unfold dimD
  polytime

theorem par_polyTime : ComputableInPolyTime (par (S := S)) E (encCPar S) :=
  s_dsc.prod (parQ_polyTime.comp s_B)

theorem carGens_polyTime : ComputableInPolyTime (carGens (S := S)) E (encList (encCar S)) := by
  unfold carGens
  have hlen : ComputableInPolyTime (fun I : QTMTSymInst S => I.gensE.length) E encUnary :=
    (ComputableInPolyTime.length_list _).comp s_gensE
  have h1 : ComputableInPolyTime (fun z : QTMTSymInst S × ℕ =>
      z.1.gensE.getD z.2 (S.one z.1.dsc)) (encPair E encUnary) S.encEl := by
    have := getOr_polyTime (encB := S.encEl) (s_gensE.comp (fst _ _)) (snd _ _)
      (S.one_polyTime.comp (s_dsc.comp (fst _ _)))
    convert this using 1
    funext z
    exact (getOr_eq _ _ _).symm
  have h2 : ComputableInPolyTime (fun z : QTMTSymInst S × ℕ =>
      (qGenData z.1.B).getD z.2 ([], [], [])) (encPair E encUnary) encQData :=
    listGetDWithInput (qGenData_polyTime.comp (s_B.comp (fst _ _))) (snd _ _) _
  exact mapWithInput (f := fun (I : QTMTSymInst S) j =>
      (I.gensE.getD j (S.one I.dsc), (qGenData I.B).getD j ([], [], [])))
    (range.comp' hlen) (h1.prod h2)

/-! ### The visible action -/

/-- The tuple form of the base of `Iaux`. -/
def auxTup (I : QTMTSymInst S) : QTMTInst.Tuple :=
  ((QTMTInst.equivTuple I.B).1, nVec I.B + I.B.m, jointGens I.B,
    (QTMTInst.equivTuple I.B).2.2.2)

theorem Iaux_eq (I : QTMTSymInst S) :
    Iaux I = QTMTEncInst.equivTuple.symm (QTMTInst.equivTuple.symm (auxTup I),
      (I.enc.ef.p, I.enc.ef.poly), I.enc.c, I.enc.mats) := by
  rw [Equiv.eq_symm_apply]
  simp only [QTMTEncInst.equivTuple, Equiv.coe_fn_mk, Iaux]
  congr 1
  rw [Equiv.eq_symm_apply]
  rfl

theorem Iaux_polyTime : ComputableInPolyTime (Iaux (S := S)) E QTMTEncInst.enc := by
  have ho : ComputableInPolyTime QTMTInst.equivTuple.symm Alg.encQT QTMTInst.enc :=
    of_eq fun t => by simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hoE : ComputableInPolyTime QTMTEncInst.equivTuple.symm encET QTMTEncInst.enc :=
    of_eq fun t => by simp only [QTMTEncInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hT : ComputableInPolyTime (auxTup (S := S)) E Alg.encQT := by
    have h1 := s_tup (S := S)
    have h2 : ComputableInPolyTime (fun I : QTMTSymInst S => nVec I.B) E encUnary :=
      nVec_polyTime.comp s_B
    have h3 : ComputableInPolyTime (fun I : QTMTSymInst S => I.B.m) E encUnary :=
      e_m.comp s_enc
    have h4 : ComputableInPolyTime (fun I : QTMTSymInst S => jointGens I.B) E encPermLs :=
      jointGens_polyTime.comp s_B
    unfold auxTup
    polytime
  rw [show Iaux (S := S) = fun I => _ from funext Iaux_eq]
  exact hoE.comp ((ho.comp hT).prod (((e_efp.comp s_enc).prod (e_efpoly.comp s_enc)).prod
    ((e_c.comp s_enc).prod (e_mats.comp s_enc))))

theorem lamGens_polyTime : ComputableInPolyTime (lamGens (S := S)) E encPermLs :=
  gensE_polyTime.comp Iaux_polyTime

theorem mX_polyTime : ComputableInPolyTime (mX (S := S)) E encUnary := by
  have h1 : ComputableInPolyTime (fun I : QTMTSymInst S => nV (Iaux I)) E encUnary :=
    e_nV.comp Iaux_polyTime
  have h2 : ComputableInPolyTime (fun I : QTMTSymInst S => nVec I.B) E encUnary :=
    nVec_polyTime.comp s_B
  have h3 : ComputableInPolyTime (fun I : QTMTSymInst S => I.B.m) E encUnary :=
    e_m.comp s_enc
  unfold mX
  polytime

theorem jGrp_polyTime : ComputableInPolyTime (jGrp (S := S)) E PermGrp.enc :=
  permGrp_mk_polyTime'.comp (g := fun I : QTMTSymInst S => (mX I, lamGens I))
    (mX_polyTime.prod lamGens_polyTime)

/-! ### The kernel basis -/

section Steps

variable {memb : PermGrp × List ℕ → Option SLP} {pres : QuotGrp → ElemsOut × List QuotGrp.Word}
  (hmemb : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
  (hpres : ComputableInPolyTime pres QuotGrp.enc
    (encPair encElemsOut (encList (encList (encPair encUnary encBool)))))

include hpres in
theorem presO_polyTime : ComputableInPolyTime (presO pres (S := S)) E
    (encPair encElemsOut (encList (encList (encPair encUnary encBool)))) :=
  hpres.comp (quotGrp_mk_polyTime.comp (g := fun I : QTMTSymInst S => (mX I, lamGens I))
    (mX_polyTime.prod lamGens_polyTime))

include hpres in
theorem lifts_polyTime : ComputableInPolyTime (lifts pres (S := S)) E (encList (encCar S)) :=
  cEval_polyTime.comp (g := fun I : QTMTSymInst S => ((par I, carGens I), (presO pres I).1.2))
    ((par_polyTime.prod carGens_polyTime).prod ((presO_polyTime hpres).fst'.snd'))

include hpres in
theorem relC_polyTime : ComputableInPolyTime (relC pres (S := S)) E (encList (encCar S)) := by
  unfold relC
  exact mapWithInput (f := fun (I : QTMTSymInst S) w => cWord (par I) (lifts pres I) w)
    (presO_polyTime hpres).snd'
    (cWord_polyTime.comp (g := fun z : QTMTSymInst S × List (ℕ × Bool) =>
      ((par z.1, lifts pres z.1), z.2))
      (((par_polyTime.comp (fst _ _)).prod ((lifts_polyTime hpres).comp (fst _ _))).prod
        (snd _ _)))

include hmemb hpres in
theorem overE_polyTime : ComputableInPolyTime (fun z : QTMTSymInst S × List ℕ =>
    overE memb pres z.1 z.2) (encPair E encPermL) (encCar S) := by
  unfold overE
  have hG : ComputableInPolyTime (fun z : QTMTSymInst S × List ℕ =>
      (⟨mX z.1, (presO pres z.1).1.1⟩ : PermGrp)) (encPair E encPermL) PermGrp.enc :=
    permGrp_mk_polyTime'.comp (g := fun z : QTMTSymInst S × List ℕ =>
      (mX z.1, (presO pres z.1).1.1))
      ((mX_polyTime.comp (fst _ _)).prod ((presO_polyTime hpres).fst'.fst'.comp (fst _ _)))
  have hS := slpOf_polyTime' hmemb hG (snd _ _)
  have hEv := cEval_polyTime.comp (g := fun z : QTMTSymInst S × List ℕ =>
      ((par z.1, lifts pres z.1), slpOf memb ⟨mX z.1, (presO pres z.1).1.1⟩ z.2))
    (((par_polyTime.comp (fst _ _)).prod ((lifts_polyTime hpres).comp (fst _ _))).prod hS)
  exact listHeadDWithInput hEv (cOne_polyTime.comp (par_polyTime.comp (fst _ _)))

include hmemb hpres in
theorem corrC_polyTime : ComputableInPolyTime (corrC memb pres (S := S)) E (encList (encCar S)) := by
  unfold corrC
  have hlen : ComputableInPolyTime (fun I : QTMTSymInst S => I.gensE.length) E encUnary :=
    (ComputableInPolyTime.length_list _).comp s_gensE
  have hpar : ComputableInPolyTime (fun z : QTMTSymInst S × ℕ => par z.1) (encPair E encUnary)
      (encCPar S) := par_polyTime.comp (fst _ _)
  have hg : ComputableInPolyTime (fun z : QTMTSymInst S × ℕ =>
      (carGens z.1).getD z.2 (cOne (par z.1))) (encPair E encUnary) (encCar S) := by
    have := getOr_polyTime (encB := encCar S) (carGens_polyTime.comp (fst _ _)) (snd _ _)
      (cOne_polyTime.comp hpar)
    convert this using 1
    funext z
    exact (getOr_eq _ _ _).symm
  have hl : ComputableInPolyTime (fun z : QTMTSymInst S × ℕ => (lamGens z.1).getD z.2 [])
      (encPair E encUnary) encPermL := listGetDWithInput (lamGens_polyTime.comp (fst _ _)) (snd _ _) _
  have ho := (overE_polyTime hmemb hpres).comp (g := fun z : QTMTSymInst S × ℕ =>
    (z.1, (lamGens z.1).getD z.2 [])) ((fst _ _).prod hl)
  have hi := cInv_polyTime.comp (g := fun z : QTMTSymInst S × ℕ =>
    (par z.1, overE memb pres z.1 ((lamGens z.1).getD z.2 []))) (hpar.prod ho)
  exact mapWithInput (f := fun (I : QTMTSymInst S) j =>
      cMul (par I) ((carGens I).getD j (cOne (par I)))
        (cInv (par I) (overE memb pres I ((lamGens I).getD j []))))
    (range.comp' hlen) (cMul_polyTime.comp (g := fun z : QTMTSymInst S × ℕ =>
      (par z.1, (carGens z.1).getD z.2 (cOne (par z.1)),
        cInv (par z.1) (overE memb pres z.1 ((lamGens z.1).getD z.2 []))))
      (hpar.prod (hg.prod hi)))

theorem gsPM_polyTime : ComputableInPolyTime (gsPM (S := S)) E (encList (encCar S)) := by
  unfold gsPM
  have h1 := carGens_polyTime (S := S)
  have h2 : ComputableInPolyTime (fun I : QTMTSymInst S => (carGens I).map (cInv (par I))) E
      (encList (encCar S)) :=
    mapWithInput (f := fun (I : QTMTSymInst S) c => cInv (par I) c) carGens_polyTime
      (cInv_polyTime.comp (g := fun z : QTMTSymInst S × Car S => (par z.1, z.2))
        ((par_polyTime.comp (fst _ _)).prod (snd _ _)))
  exact listAppend' h1 h2

include hmemb hpres in
theorem basis_polyTime : ComputableInPolyTime (basis memb pres (S := S)) E (encList (encCar S)) :=
  kerB_polyTime.comp (g := fun I : QTMTSymInst S =>
      (((par I, I.a), gsPM I), relC pres I ++ corrC memb pres I))
    (((par_polyTime.prod s_a).prod gsPM_polyTime).prod
      (listAppend' (relC_polyTime hpres) (corrC_polyTime hmemb hpres)))

include hmemb hpres in
theorem vB_polyTime : ComputableInPolyTime (vB memb pres (S := S)) E (encList QTMTInst.encFVec) := by
  unfold vB
  have h := basis_polyTime hmemb hpres (S := S)
  exact mapWithInput (f := fun (_ : QTMTSymInst S) (b : Car S) => b.2.2.2) h
    (snd _ _).snd'.snd'.snd'

/-- The tuple form of `Jinst`. -/
def jTup (memb : PermGrp × List ℕ → Option SLP) (pres : QuotGrp → ElemsOut × List QuotGrp.Word)
    (I : QTMTSymInst S) : QTMTInst.Tuple :=
  ((QTMTInst.equivTuple I.B).1, mX I, lamGens I, (QTMTInst.equivTuple I.B).2.2.2.1,
    (QTMTInst.equivTuple I.B).2.2.2.2.1, (QTMTInst.equivTuple I.B).2.2.2.2.2.1,
    I.B.P ++ vB memb pres I, (QTMTInst.equivTuple I.B).2.2.2.2.2.2.2)

theorem Jinst_eq (I : QTMTSymInst S) :
    Jinst memb pres I = QTMTInst.equivTuple.symm (jTup memb pres I) := by
  rw [Equiv.eq_symm_apply]
  rfl

include hmemb hpres in
theorem Jinst_polyTime : ComputableInPolyTime (Jinst memb pres (S := S)) E QTMTInst.enc := by
  have ho : ComputableInPolyTime QTMTInst.equivTuple.symm Alg.encQT QTMTInst.enc :=
    of_eq fun t => by simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hT : ComputableInPolyTime (jTup memb pres (S := S)) E Alg.encQT := by
    have h1 := s_tup (S := S)
    have h2 := mX_polyTime (S := S)
    have h3 := lamGens_polyTime (S := S)
    have h4 := s_P (S := S)
    have h5 := vB_polyTime hmemb hpres (S := S)
    unfold jTup
    polytime
  rw [show Jinst memb pres (S := S) = fun I => _ from funext Jinst_eq]
  exact ho.comp hT

include hmemb in
theorem liftE_polyTime : ComputableInPolyTime (fun z : QTMTSymInst S × List ℕ => liftE memb z.1 z.2)
    (encPair E encPermL) (encCar S) := by
  unfold liftE
  have hS := slpOf_polyTime' hmemb ((jGrp_polyTime (S := S)).comp (fst E encPermL))
    (snd E encPermL)
  have hEv := cEval_polyTime.comp (g := fun z : QTMTSymInst S × List ℕ =>
      ((par z.1, carGens z.1), slpOf memb (jGrp z.1) z.2))
    (((par_polyTime.comp (fst _ _)).prod (carGens_polyTime.comp (fst _ _))).prod hS)
  exact listHeadDWithInput hEv (cOne_polyTime.comp (par_polyTime.comp (fst _ _)))

/-- The input of `resid` and `fixE`. -/
noncomputable abbrev encRes (S : GrpEncScheme) : (QTMTSymInst S × Car S) × FVec × FVec ↪ List Bool :=
  encPair (encPair (QTMTSymInst.encI S) (encCar S)) (encPair QTMTInst.encFVec QTMTInst.encFVec)

theorem resid_polyTime : ComputableInPolyTime
    (fun q : (QTMTSymInst S × Car S) × FVec × FVec => resid q.1.1 q.1.2 q.2.1 q.2.2)
    (encRes S) QTMTInst.encFVec := by
  unfold resid
  have hI : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec => q.1.1)
      (encRes S) E := (fst _ _).fst'
  have hp := s_p.comp hI
  have hD := s_D.comp hI
  have hdims := s_dims.comp hI
  have hsh := s_shapeT.comp hI
  have hh : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec => q.1.2)
      (encRes S) (encCar S) := (fst _ _).snd'
  have has : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec => q.1.2.2.1)
      (encRes S) (encList QTMTInst.encFMat) := hh.snd'.fst'
  have hais : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec => q.1.2.2.2.1)
      (encRes S) (encList QTMTInst.encFMat) := hh.snd'.snd'.fst'
  have hc : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec => q.1.2.2.2.2)
      (encRes S) QTMTInst.encFVec := hh.snd'.snd'.snd'
  have hz : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec => q.2.1)
      (encRes S) QTMTInst.encFVec := (snd _ _).fst'
  have hw : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec => q.2.2)
      (encRes S) QTMTInst.encFVec := (snd _ _).snd'
  have hT := tensorMatP_polyTime' hp hD hdims has hais hsh
  polytime

theorem colsMat_polyTime : ComputableInPolyTime (fun z : ℕ × List FVec => colsMat z.1 z.2)
    (encPair encUnary (encList QTMTInst.encFVec)) QTMTInst.encFMat := by
  unfold colsMat
  polytime

include hmemb hpres in
theorem corrM_polyTime : ComputableInPolyTime (corrM memb pres (S := S)) E QTMTInst.encFMat := by
  unfold corrM
  exact colsMat_polyTime.comp (g := fun I : QTMTSymInst S => (dimD I, vB memb pres I ++ I.B.P))
    (s_D.prod (listAppend' (vB_polyTime hmemb hpres) s_P))

include hmemb hpres in
theorem corrN_polyTime : ComputableInPolyTime (corrN memb pres (S := S)) E encUnary := by
  unfold corrN
  exact (ComputableInPolyTime.length_list _).comp (listAppend' (vB_polyTime hmemb hpres) s_P)

theorem fixE_eq (I : QTMTSymInst S) (h : Car S) (z w : FVec) :
    fixE memb pres I h z w =
      (FpLA.solve I.B.field.p (dimD I) (corrN memb pres I) (corrM memb pres I)
        (vecNegP I.B.field.p (dimD I) (resid I h z w))).elim h
        (fun γ => cMul (par I) (cComb (par I) (basis memb pres I) γ) h) := by
  unfold fixE
  cases FpLA.solve I.B.field.p (dimD I) (corrN memb pres I) (corrM memb pres I)
    (vecNegP I.B.field.p (dimD I) (resid I h z w)) <;> rfl

include hmemb hpres in
theorem fixE_polyTime : ComputableInPolyTime
    (fun q : (QTMTSymInst S × Car S) × FVec × FVec => fixE memb pres q.1.1 q.1.2 q.2.1 q.2.2)
    (encRes S) (encCar S) := by
  have hI : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec => q.1.1)
      (encRes S) E := (fst _ _).fst'
  have hh : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec => q.1.2)
      (encRes S) (encCar S) := (fst _ _).snd'
  have hp : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec =>
      q.1.1.B.field.p) (encRes S) encUnary := s_p.comp hI
  have hD : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec =>
      dimD q.1.1) (encRes S) encUnary := s_D.comp hI
  have hN : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec =>
      corrN memb pres q.1.1) (encRes S) encUnary := (corrN_polyTime hmemb hpres).comp hI
  have hM : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec =>
      corrM memb pres q.1.1) (encRes S) QTMTInst.encFMat := (corrM_polyTime hmemb hpres).comp hI
  have hneg : ComputableInPolyTime (fun q : (QTMTSymInst S × Car S) × FVec × FVec =>
      vecNegP q.1.1.B.field.p (dimD q.1.1) (resid q.1.1 q.1.2 q.2.1 q.2.2)) (encRes S)
      QTMTInst.encFVec := by
    have hr := resid_polyTime (S := S)
    polytime
  have hsol := solveW_polyTime hp hD hN hM hneg
  have hbody : ComputableInPolyTime (fun r : ((QTMTSymInst S × Car S) × FVec × FVec) × FVec =>
      cMul (par r.1.1.1) (cComb (par r.1.1.1) (basis memb pres r.1.1.1) r.2) r.1.1.2)
      (encPair (encRes S) QTMTInst.encFVec) (encCar S) := by
    have hpar : ComputableInPolyTime (fun r : ((QTMTSymInst S × Car S) × FVec × FVec) × FVec =>
        par r.1.1.1) (encPair (encRes S) QTMTInst.encFVec) (encCPar S) :=
      par_polyTime.comp (hI.comp (fst (encRes S) QTMTInst.encFVec))
    have hcomb := cComb_polyTime.comp (g := fun r : ((QTMTSymInst S × Car S) × FVec × FVec) ×
        FVec => ((par r.1.1.1, basis memb pres r.1.1.1), r.2))
      ((hpar.prod ((basis_polyTime hmemb hpres).comp (hI.comp (fst _ _)))).prod (snd _ _))
    exact cMul_polyTime.comp (g := fun r : ((QTMTSymInst S × Car S) × FVec × FVec) × FVec =>
      (par r.1.1.1, cComb (par r.1.1.1) (basis memb pres r.1.1.1) r.2, r.1.1.2))
      (hpar.prod (hcomb.prod (hh.comp (fst _ _))))
  have := optionElimWithInput (body := fun (q : (QTMTSymInst S × Car S) × FVec × FVec) γ =>
    cMul (par q.1.1) (cComb (par q.1.1) (basis memb pres q.1.1) γ) q.1.2) hsol hh hbody
  convert this using 1
  funext q
  exact fixE_eq _ _ _ _

include hmemb hpres in
theorem kerGensC_polyTime : ComputableInPolyTime (kerGensC memb pres (S := S)) E
    (encList (encCar S)) := by
  unfold kerGensC
  have hker : ComputableInPolyTime (fun I : QTMTSymInst S =>
      FpLA.kernel I.B.field.p (dimD I) (corrN memb pres I) (corrM memb pres I)) E
      (encList QTMTInst.encFVec) :=
    FpLA.kernel_polyTime.comp (g := fun I : QTMTSymInst S =>
      (I.B.field.p, dimD I, corrN memb pres I, corrM memb pres I))
      (s_p.prod (s_D.prod ((corrN_polyTime hmemb hpres).prod (corrM_polyTime hmemb hpres))))
  exact mapWithInput (f := fun (I : QTMTSymInst S) γ => cComb (par I) (basis memb pres I) γ) hker
    (cComb_polyTime.comp (g := fun z : QTMTSymInst S × FVec => ((par z.1, basis memb pres z.1), z.2))
      (((par_polyTime.comp (fst _ _)).prod ((basis_polyTime hmemb hpres).comp (fst _ _))).prod
        (snd _ _)))

end Steps

/-- **The algorithm is polynomial-time.** -/
theorem symAlg_polyTime {memb : PermGrp × List ℕ → Option SLP}
    {pres : QuotGrp → ElemsOut × List QuotGrp.Word} {A : QTMTInst → TransOut}
    (hmemb : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
    (hpres : ComputableInPolyTime pres QuotGrp.enc
      (encPair encElemsOut (encList (encList (encPair encUnary encBool)))))
    (hA : ComputableInPolyTime A QTMTInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (symAlg memb pres A (S := S)) E (QTMTSymInst.encOut S) := by
  unfold symAlg
  have hJ := hA.comp (Jinst_polyTime hmemb hpres (S := S))
  have hI : ComputableInPolyTime (fun r : QTMTSymInst S × (List ℕ × List (List ℕ)) => r.1)
      (encPair E (encPair (encList encUnary) (encList (encList encUnary)))) E := fst _ _
  have hfx : ∀ {γ : Type} {enc : γ ↪ List Bool} {I : γ → QTMTSymInst S} {σ : γ → List ℕ}
      {z w : γ → FVec}, ComputableInPolyTime I enc E → ComputableInPolyTime σ enc encPermL →
      ComputableInPolyTime z enc QTMTInst.encFVec → ComputableInPolyTime w enc QTMTInst.encFVec →
      ComputableInPolyTime (fun c => (fixE memb pres (I c) (liftE memb (I c) (σ c)) (z c)
        (w c)).1) enc S.encEl := by
    intro γ enc I σ z w hI' hσ hz hw
    exact (fst _ _).comp ((fixE_polyTime hmemb hpres).comp (g := fun c =>
      ((I c, liftE memb (I c) (σ c)), z c, w c))
      ((hI'.prod ((liftE_polyTime hmemb).comp (g := fun c => (I c, σ c)) (hI'.prod hσ))).prod
        (hz.prod hw)))
  have hw := hfx hI (snd _ _).fst' (s_x.comp hI) (s_y.comp hI)
  have hgs : ComputableInPolyTime (fun r : QTMTSymInst S × (List ℕ × List (List ℕ)) =>
      r.2.2.map (fun σ => (fixE memb pres r.1 (liftE memb r.1 σ) r.1.B.x r.1.B.x).1))
      (encPair E (encPair (encList encUnary) (encList (encList encUnary)))) (encList S.encEl) :=
    mapWithInput (f := fun (r : QTMTSymInst S × (List ℕ × List (List ℕ))) σ =>
        (fixE memb pres r.1 (liftE memb r.1 σ) r.1.B.x r.1.B.x).1) (snd _ _).snd'
      (hfx (hI.comp (fst _ _)) (snd _ _) (s_x.comp (hI.comp (fst _ _)))
        (s_x.comp (hI.comp (fst _ _))))
  have hk : ComputableInPolyTime (fun r : QTMTSymInst S × (List ℕ × List (List ℕ)) =>
      (kerGensC memb pres r.1).map Prod.fst)
      (encPair E (encPair (encList encUnary) (encList (encList encUnary)))) (encList S.encEl) :=
    mapWithInput (f := fun (_ : QTMTSymInst S × (List ℕ × List (List ℕ))) (c : Car S) => c.1)
      ((kerGensC_polyTime hmemb hpres).comp hI) (snd _ _).fst'
  exact optionMapWithInput hJ (hw.prod (listAppend' hgs hk))

end GroupIso.F2Enc
