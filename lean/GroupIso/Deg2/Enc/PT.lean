import GroupIso.Deg2.Enc.Reduce
import GroupIso.W4DMisc.InterPT
import GroupIso.Deg2.Alg.PolyTime

/-!
# From the original encoding to permutation groups: polynomial time

Certificates for `GroupIso/Deg2/Enc/Reduce.lean`: the permutation form `redInst` and the reading
back `outE` are polynomial-time; the number of vectors `q'^c` is at most the unary budget.
-/

namespace GroupIso.F1Deg2

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg GroupIso.W4DMisc Turing.MultiTapeTM ComputableInPolyTime

local notation "E" => QTMTEncInst.enc

/-- The encoding of the tuple form of an instance. -/
noncomputable abbrev encET : QTMTInst × (ℕ × List ℕ) × ℕ × List FMat ↪ List Bool :=
  encPair QTMTInst.enc (encPair (encPair encUnary (encList encUnary))
    (encPair encUnary (encList QTMTInst.encFMat)))

theorem eT_polyTime : ComputableInPolyTime QTMTEncInst.equivTuple E encET := of_eq fun _ => rfl

theorem e_base : ComputableInPolyTime (fun I : QTMTEncInst => I.base) E QTMTInst.enc := by
  have h := eT_polyTime
  exact (show ComputableInPolyTime (fun I : QTMTEncInst => (QTMTEncInst.equivTuple I).1) E
    QTMTInst.enc by polytime)

theorem e_efp : ComputableInPolyTime (fun I : QTMTEncInst => I.ef.p) E encUnary := by
  have h := eT_polyTime
  exact (show ComputableInPolyTime (fun I : QTMTEncInst => (QTMTEncInst.equivTuple I).2.1.1) E
    encUnary by polytime)

theorem e_efpoly : ComputableInPolyTime (fun I : QTMTEncInst => I.ef.poly) E
    (encList encUnary) := by
  have h := eT_polyTime
  exact (show ComputableInPolyTime (fun I : QTMTEncInst => (QTMTEncInst.equivTuple I).2.1.2) E
    (encList encUnary) by polytime)

theorem e_c : ComputableInPolyTime (fun I : QTMTEncInst => I.c) E encUnary := by
  have h := eT_polyTime
  exact (show ComputableInPolyTime (fun I : QTMTEncInst => (QTMTEncInst.equivTuple I).2.2.1) E
    encUnary by polytime)

theorem e_mats : ComputableInPolyTime (fun I : QTMTEncInst => I.mats) E
    (encList QTMTInst.encFMat) := by
  have h := eT_polyTime
  exact (show ComputableInPolyTime (fun I : QTMTEncInst => (QTMTEncInst.equivTuple I).2.2.2) E
    (encList QTMTInst.encFMat) by polytime)

theorem e_tup : ComputableInPolyTime (fun I : QTMTEncInst => QTMTInst.equivTuple I.base) E
    Alg.encQT :=
  Alg.tuple_polyTime.comp e_base

theorem e_m : ComputableInPolyTime (fun I : QTMTEncInst => I.base.m) E encUnary := by
  have h := e_tup
  exact (show ComputableInPolyTime (fun I : QTMTEncInst => (QTMTInst.equivTuple I.base).2.1) E
    encUnary by polytime)

theorem e_gens : ComputableInPolyTime (fun I : QTMTEncInst => I.base.gens) E
    (encList (encList encUnary)) := by
  have h := e_tup
  exact (show ComputableInPolyTime (fun I : QTMTEncInst => (QTMTInst.equivTuple I.base).2.2.1) E
    (encList (encList encUnary)) by polytime)

theorem e_budget : ComputableInPolyTime (fun I : QTMTEncInst => I.base.budget) E encUnary := by
  have h := e_tup
  exact (show ComputableInPolyTime (fun I : QTMTEncInst =>
    (QTMTInst.equivTuple I.base).2.2.2.2.2.2.2.2.2.2.2) E encUnary by polytime)

theorem e_deg : ComputableInPolyTime (fun I : QTMTEncInst => I.ef.deg) E encUnary := by
  have h := e_efpoly
  unfold FieldPres.deg
  polytime

theorem e_a : ComputableInPolyTime (fun I : QTMTEncInst => eA I) E encUnary := by
  have h1 := e_c
  have h2 := e_deg
  unfold eA
  polytime

theorem e_vecs : ComputableInPolyTime (fun I : QTMTEncInst => vecsE I) E
    (encList QTMTInst.encFVec) :=
  allVecs_polyTime' e_efp e_a e_budget

theorem e_nV : ComputableInPolyTime (fun I : QTMTEncInst => nV I) E encUnary := by
  have h := e_vecs
  unfold nV
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool} {J : γ → QTMTEncInst}
  (hJ : ComputableInPolyTime J enc E)
include hJ

theorem eMatE_polyTime {A : γ → FMat} (hA : ComputableInPolyTime A enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => eMatE (J x) (A x)) enc QTMTInst.encFMat :=
  FqLA.expandMat_polyTime (e_efp.comp hJ) (e_efpoly.comp hJ) (e_c.comp hJ) (e_c.comp hJ) hA

end Compositional

theorem gensE_polyTime : ComputableInPolyTime gensE E (encList (encList encUnary)) := by
  let E2 := encPair E encUnary
  have h1 := fst E encUnary
  have hj := snd E encUnary
  have hpar : ComputableInPolyTime (fun z : QTMTEncInst × ℕ =>
      (z.1.ef.p, eA z.1, z.1.base.budget, z.1.base.m)) E2
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) :=
    (e_efp.comp h1).prod ((e_a.comp h1).prod ((e_budget.comp h1).prod (e_m.comp h1)))
  have hA : ComputableInPolyTime (fun z : QTMTEncInst × ℕ => z.1.mats.getD z.2 []) E2
      QTMTInst.encFMat := listGetDWithInput (e_mats.comp h1) hj []
  have hg : ComputableInPolyTime (fun z : QTMTEncInst × ℕ => z.1.base.gens.getD z.2 []) E2
      (encList encUnary) := listGetDWithInput (e_gens.comp h1) hj []
  have hbody : ComputableInPolyTime (fun z : QTMTEncInst × ℕ =>
      pairPermK z.1.ef.p (eA z.1) z.1.base.budget z.1.base.m
        (eMatE z.1 (z.1.mats.getD z.2 []), z.1.base.gens.getD z.2 [])) E2 (encList encUnary) :=
    pairPermK_polyTime.comp (g := fun z : QTMTEncInst × ℕ =>
      ((z.1.ef.p, eA z.1, z.1.base.budget, z.1.base.m),
        (eMatE z.1 (z.1.mats.getD z.2 []), z.1.base.gens.getD z.2 [])))
      (hpar.prod ((eMatE_polyTime h1 hA).prod hg))
  have hlen : ComputableInPolyTime (fun I : QTMTEncInst => I.base.gens.length) E encUnary :=
    (ComputableInPolyTime.length_list _).comp e_gens
  unfold gensE
  exact mapWithInput (f := fun (I : QTMTEncInst) j =>
      pairPermK I.ef.p (eA I) I.base.budget I.base.m
        (eMatE I (I.mats.getD j []), I.base.gens.getD j []))
    (range.comp' hlen) hbody

/-- The tuple form of `redInst`. -/
def redTup (I : QTMTEncInst) : QTMTInst.Tuple :=
  ((QTMTInst.equivTuple I.base).1, nV I + I.base.m, gensE I,
    (QTMTInst.equivTuple I.base).2.2.2)

theorem redInst_eq (I : QTMTEncInst) : redInst I = QTMTInst.equivTuple.symm (redTup I) := by
  rw [Equiv.eq_symm_apply]
  rfl

theorem redInst_polyTime : ComputableInPolyTime redInst E QTMTInst.enc := by
  have ho : ComputableInPolyTime QTMTInst.equivTuple.symm Alg.encQT QTMTInst.enc :=
    of_eq fun t => by simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hT : ComputableInPolyTime redTup E Alg.encQT := by
    have h1 := e_tup
    have h2 := e_nV
    have h3 := e_m
    have h4 := gensE_polyTime
    unfold redTup
    polytime
  rw [show redInst = fun I => QTMTInst.equivTuple.symm (redTup I) from funext redInst_eq]
  exact ho.comp hT

theorem colsE_polyTime : ComputableInPolyTime (fun z : QTMTEncInst × List ℕ => colsE z.1 z.2)
    (encPair E (encList encUnary)) (encList QTMTInst.encFVec) := by
  have h1 := fst E (encList encUnary)
  have g1 := fst (encPair E (encList encUnary)) encUnary
  have hj := snd (encPair E (encList encUnary)) encUnary
  have hall' := e_vecs.comp (h1.comp g1)
  have hidx : ComputableInPolyTime (fun q : (QTMTEncInst × List ℕ) × ℕ =>
      @List.idxOf _ instBEqOfDecidableEq (unitV (eA q.1.1) q.2) (vecsE q.1.1))
      (encPair (encPair E (encList encUnary)) encUnary) encUnary :=
    (ComputableInPolyTime.idxOf QTMTInst.encFVec).comp (hall'.prod
      (unitV_polyTime' (e_a.comp (h1.comp g1)) hj))
  have hperm := (snd E (encList encUnary)).comp g1
  have hbody : ComputableInPolyTime (fun q : (QTMTEncInst × List ℕ) × ℕ =>
      (vecsE q.1.1).getD (q.1.2.getD
        (@List.idxOf _ instBEqOfDecidableEq (unitV (eA q.1.1) q.2) (vecsE q.1.1)) 0) [])
      (encPair (encPair E (encList encUnary)) encUnary) QTMTInst.encFVec :=
    listGetDWithInput hall' (listGetDWithInput hperm hidx 0) []
  unfold colsE
  exact mapWithInput (f := fun (z : QTMTEncInst × List ℕ) j =>
    (vecsE z.1).getD (z.2.getD
      (@List.idxOf _ instBEqOfDecidableEq (unitV (eA z.1) j) (vecsE z.1)) 0) [])
    (range.comp' (e_a.comp h1)) hbody

theorem readE_polyTime : ComputableInPolyTime
    (fun z : QTMTEncInst × List FVec => readE z.1 z.2)
    (encPair E (encList QTMTInst.encFVec)) QTMTInst.encFMat := by
  let E2 := encPair E (encList QTMTInst.encFVec)
  have h1 := fst E (encList QTMTInst.encFVec)
  have g1 := fst E2 encUnary
  have g2 := fst (encPair E2 encUnary) encUnary
  have hj := snd (encPair E2 encUnary) encUnary
  have hi := (snd E2 encUnary).comp g2
  have hz := g1.comp g2
  have hI := h1.comp hz
  have hcs := (snd E (encList QTMTInst.encFVec)).comp hz
  have hcol : ComputableInPolyTime (fun q : ((QTMTEncInst × List FVec) × ℕ) × ℕ =>
      q.1.1.2.getD (q.2 * q.1.1.1.ef.deg) []) (encPair (encPair E2 encUnary) encUnary)
      QTMTInst.encFVec := listGetDWithInput hcs (unary_mul' hj (e_deg.comp hI)) []
  have hinner : ComputableInPolyTime (fun q : ((QTMTEncInst × List FVec) × ℕ) × ℕ =>
      (FqLA.collapse q.1.1.1.ef q.1.1.1.c (q.1.1.2.getD (q.2 * q.1.1.1.ef.deg) [])).getD
        q.1.2 []) (encPair (encPair E2 encUnary) encUnary) (encList encUnary) :=
    listGetDWithInput (FqLA.collapse_polyTime (e_efp.comp hI) (e_efpoly.comp hI) (e_c.comp hI)
      hcol) hi []
  unfold readE
  exact mapWithInput (f := fun (z : QTMTEncInst × List FVec) i =>
      (List.range z.1.c).map fun j =>
        (FqLA.collapse z.1.ef z.1.c (z.2.getD (j * z.1.ef.deg) [])).getD i [])
    (range.comp' (e_c.comp h1))
    (mapWithInput (f := fun (q : (QTMTEncInst × List FVec) × ℕ) j =>
        (FqLA.collapse q.1.1.ef q.1.1.c (q.1.2.getD (j * q.1.1.ef.deg) [])).getD q.2 [])
      (range.comp' (e_c.comp (h1.comp g1))) hinner)

theorem eltE_polyTime : ComputableInPolyTime (fun z : QTMTEncInst × List ℕ => eltE z.1 z.2)
    (encPair E (encList encUnary)) QTMTEncInst.encElt := by
  have h1 := fst E (encList encUnary)
  have h2 := snd E (encList encUnary)
  have hR : ComputableInPolyTime (fun z : QTMTEncInst × List ℕ => readE z.1 (colsE z.1 z.2))
      (encPair E (encList encUnary)) QTMTInst.encFMat :=
    readE_polyTime.comp (g := fun z : QTMTEncInst × List ℕ => (z.1, colsE z.1 z.2))
      (h1.prod colsE_polyTime)
  have hP : ComputableInPolyTime (fun z : QTMTEncInst × List ℕ => projL (nV z.1) z.2)
      (encPair E (encList encUnary)) (encList encUnary) :=
    projL_polyTime.comp (g := fun z : QTMTEncInst × List ℕ => (nV z.1, z.2))
      ((e_nV.comp h1).prod h2)
  unfold eltE
  exact hR.prod hP

theorem outE_polyTime : ComputableInPolyTime (fun z : QTMTEncInst × TransOut => outE z.1 z.2)
    (encPair E QTMTInst.encOut) QTMTEncInst.encOut := by
  have h1 := fst E QTMTInst.encOut
  have g1 := fst (encPair E QTMTInst.encOut) encWG
  have hI : ComputableInPolyTime (fun q : (QTMTEncInst × TransOut) × (List ℕ × List (List ℕ)) =>
      q.1.1) (encPair (encPair E QTMTInst.encOut) encWG) E := h1.comp g1
  have hw : ComputableInPolyTime (fun q : (QTMTEncInst × TransOut) × (List ℕ × List (List ℕ)) =>
      q.2.1) (encPair (encPair E QTMTInst.encOut) encWG) (encList encUnary) :=
    (fst (encList encUnary) (encList (encList encUnary))).comp (snd _ _)
  have hgs : ComputableInPolyTime (fun q : (QTMTEncInst × TransOut) × (List ℕ × List (List ℕ)) =>
      q.2.2) (encPair (encPair E QTMTInst.encOut) encWG) (encList (encList encUnary)) :=
    (snd (encList encUnary) (encList (encList encUnary))).comp (snd _ _)
  have hW : ComputableInPolyTime (fun q : (QTMTEncInst × TransOut) × (List ℕ × List (List ℕ)) =>
      eltE q.1.1 q.2.1) (encPair (encPair E QTMTInst.encOut) encWG) QTMTEncInst.encElt :=
    eltE_polyTime.comp (g := fun q : (QTMTEncInst × TransOut) × (List ℕ × List (List ℕ)) =>
      (q.1.1, q.2.1)) (hI.prod hw)
  have hG : ComputableInPolyTime (fun q : ((QTMTEncInst × TransOut) × (List ℕ × List (List ℕ))) ×
      List ℕ => eltE q.1.1.1 q.2)
      (encPair (encPair (encPair E QTMTInst.encOut) encWG) (encList encUnary))
      QTMTEncInst.encElt :=
    eltE_polyTime.comp (g := fun q : ((QTMTEncInst × TransOut) × (List ℕ × List (List ℕ))) ×
      List ℕ => (q.1.1.1, q.2)) ((hI.comp (fst _ _)).prod (snd _ _))
  have hGs := mapWithInput (f := fun (q : (QTMTEncInst × TransOut) × (List ℕ × List (List ℕ)))
    g => eltE q.1.1 g) hgs hG
  have hbody : ComputableInPolyTime (fun q : (QTMTEncInst × TransOut) × (List ℕ × List (List ℕ)) =>
      (eltE q.1.1 q.2.1, q.2.2.map (eltE q.1.1)))
      (encPair (encPair E QTMTInst.encOut) encWG)
      (encPair QTMTEncInst.encElt (encList QTMTEncInst.encElt)) := hW.prod hGs
  exact optionMapWithInput (encB := encWG) (f := fun (z : QTMTEncInst × TransOut) wg =>
      (eltE z.1 wg.1, wg.2.map (eltE z.1)))
    (snd E QTMTInst.encOut) hbody

end GroupIso.F1Deg2
