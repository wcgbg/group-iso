import GroupIso.F3Enc.ResDefs
import GroupIso.MTC.Alg.Deg1PolyTime
import GroupIso.F2Enc.AlgPT

/-!
# Restriction of scalars of a degree-one instance: polynomial time

Certificates for the list-level construction of `ResDefs.lean` (supporting `thm:deg1`,
`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`, over `F_q` in the original encoding): `phiL`, `resVec`, `resSpan`, `kindsT`,
`resShapeT`, `resReps` and the instance maps `resB`, `resI`. All loops are maps over ranges or
lists; the only iteration is the Frobenius power in `phiL` (`MTC.Alg.frobE`, `(f-1) t` successive
`p`-th powers, polynomial since `p`, `f` and the twist `t` are unary).
-/

namespace GroupIso.F3Enc

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.FqLA GroupIso.MTC.Alg

/-- The encoding of a factor in tuple form. -/
abbrev encFT : FT ↪ List Bool := encPair encUnary (encPair encBool encUnary)

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}
  {p : α → ℕ} {poly : α → List ℕ} (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

theorem phiL_polyTime' {t : α → FT} {e : α → FElt} {k : α → ℕ}
    (ht : ComputableInPolyTime t encIn encFT) (he : ComputableInPolyTime e encIn (encList encUnary))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => phiL ⟨p x, poly x⟩ (t x) (e x) (k x)) encIn encUnary := by
  have hdeg := deg_polyTime hpoly
  have htw : ComputableInPolyTime (fun x => (t x).2.2) encIn encUnary := ht.snd'.snd'
  have hdu : ComputableInPolyTime (fun x => (t x).2.1) encIn encBool := ht.snd'.fst'
  have hm : ComputableInPolyTime (fun x => ((poly x).length - 1 - 1) * (t x).2.2) encIn encUnary :=
    unary_mul' (unary_sub' hdeg (const 1)) htw
  have hfr : ComputableInPolyTime
      (fun x => frobE ⟨p x, poly x⟩ (e x) (((poly x).length - 1 - 1) * (t x).2.2)) encIn
      (encList encUnary) := frobE_polyTime' hp hpoly he hm
  have h1 := listHeadDWithInput (red_polyTime hp hpoly (listAppend' (replicate hk (const 0)) hfr))
    (const 0)
  have h2 := listGetDWithInput (red_polyTime hp hpoly hfr) hk 0
  exact (ComputableInPolyTime.ite hdu h1 h2).of_enc_eq fun x => by
    simp only [phiL, FieldPres.deg]

theorem resVec_polyTime' {ks : α → List FT} {v : α → FVec}
    (hks : ComputableInPolyTime ks encIn (encList encFT))
    (hv : ComputableInPolyTime v encIn QTMTInst.encFVec) :
    ComputableInPolyTime (fun x => resVec ⟨p x, poly x⟩ (ks x) (v x)) encIn QTMTInst.encFVec := by
  have h1 := fst encIn encUnary
  have hs := snd encIn encUnary
  have hdeg := deg_polyTime (hpoly.comp' h1)
  have hdiv := unary_div' hs hdeg
  exact mapWithInput (f := fun x u => [phiL ⟨p x, poly x⟩ ((ks x).getD (u / ((poly x).length - 1)) ft0)
      ((v x).getD (u / ((poly x).length - 1)) []) (u % ((poly x).length - 1))])
    (range.comp' (unary_mul' ((length_list _).comp' hv) (deg_polyTime hpoly)))
    (cons' (phiL_polyTime' (hp.comp' h1) (hpoly.comp' h1)
      (listGetDWithInput (hks.comp' h1) hdiv ft0) (listGetDWithInput (hv.comp' h1) hdiv [])
      (unary_mod' hs hdeg)) (const []))

theorem resSpan_polyTime' {ks : α → List FT} {vs : α → List FVec}
    (hks : ComputableInPolyTime ks encIn (encList encFT))
    (hvs : ComputableInPolyTime vs encIn (encList QTMTInst.encFVec)) :
    ComputableInPolyTime (fun x => resSpan ⟨p x, poly x⟩ (ks x) (vs x)) encIn
      (encList QTMTInst.encFVec) := by
  have h1 : ComputableInPolyTime (fun z : α × FVec => z.1) (encPair encIn QTMTInst.encFVec) encIn :=
    fst _ _
  have g1 : ComputableInPolyTime (fun z : (α × FVec) × ℕ => z.1)
      (encPair (encPair encIn QTMTInst.encFVec) encUnary) (encPair encIn QTMTInst.encFVec) :=
    fst _ _
  have hk : ComputableInPolyTime (fun z : (α × FVec) × ℕ => z.2)
      (encPair (encPair encIn QTMTInst.encFVec) encUnary) encUnary := snd _ _
  have hx : ComputableInPolyTime (fun z : (α × FVec) × ℕ => z.1.1)
      (encPair (encPair encIn QTMTInst.encFVec) encUnary) encIn := h1.comp' g1
  have hv : ComputableInPolyTime (fun z : (α × FVec) × ℕ => z.1.2)
      (encPair (encPair encIn QTMTInst.encFVec) encUnary) QTMTInst.encFVec :=
    (snd encIn QTMTInst.encFVec).comp' g1
  have hsh : ComputableInPolyTime (fun z : (α × FVec) × ℕ => shiftVec z.2 z.1.2)
      (encPair (encPair encIn QTMTInst.encFVec) encUnary) QTMTInst.encFVec :=
    shiftVec_polyTime hk hv
  have hres : ComputableInPolyTime (fun z : (α × FVec) × ℕ =>
      resVec ⟨p z.1.1, poly z.1.1⟩ (ks z.1.1) (shiftVec z.2 z.1.2))
      (encPair (encPair encIn QTMTInst.encFVec) encUnary) QTMTInst.encFVec :=
    resVec_polyTime' (hp.comp' hx) (hpoly.comp' hx) (hks.comp' hx) hsh
  have hrange : ComputableInPolyTime (fun z : α × FVec => List.range ((poly z.1).length - 1))
      (encPair encIn QTMTInst.encFVec) (encList encUnary) :=
    range.comp' (deg_polyTime (hpoly.comp' h1))
  have hinner : ComputableInPolyTime (fun z : α × FVec =>
      (List.range ((poly z.1).length - 1)).map fun k =>
        resVec ⟨p z.1, poly z.1⟩ (ks z.1) (shiftVec k z.2))
      (encPair encIn QTMTInst.encFVec) (encList QTMTInst.encFVec) :=
    mapWithInput (f := fun (z : α × FVec) k => resVec ⟨p z.1, poly z.1⟩ (ks z.1) (shiftVec k z.2))
      hrange hres
  exact flatMapWithInput (f := fun x v => (List.range ((poly x).length - 1)).map fun k =>
      resVec ⟨p x, poly x⟩ (ks x) (shiftVec k v)) hvs hinner

theorem resReps_polyTime' {dims : α → List ℕ} {reps : α → List (List FMat)}
    (hdims : ComputableInPolyTime dims encIn (encList encUnary))
    (hreps : ComputableInPolyTime reps encIn (encList (encList QTMTInst.encFMat))) :
    ComputableInPolyTime (fun x => resReps ⟨p x, poly x⟩ (dims x) (reps x)) encIn
      (encList (encList QTMTInst.encFMat)) := by
  have h1 : ComputableInPolyTime (fun z : α × List FMat => z.1)
      (encPair encIn (encList QTMTInst.encFMat)) encIn := fst _ _
  have g1 : ComputableInPolyTime (fun z : (α × List FMat) × ℕ => z.1)
      (encPair (encPair encIn (encList QTMTInst.encFMat)) encUnary)
      (encPair encIn (encList QTMTInst.encFMat)) := fst _ _
  have hi : ComputableInPolyTime (fun z : (α × List FMat) × ℕ => z.2)
      (encPair (encPair encIn (encList QTMTInst.encFMat)) encUnary) encUnary := snd _ _
  have hx : ComputableInPolyTime (fun z : (α × List FMat) × ℕ => z.1.1)
      (encPair (encPair encIn (encList QTMTInst.encFMat)) encUnary) encIn := h1.comp' g1
  have hr : ComputableInPolyTime (fun z : (α × List FMat) × ℕ => z.1.2)
      (encPair (encPair encIn (encList QTMTInst.encFMat)) encUnary) (encList QTMTInst.encFMat) :=
    (snd encIn (encList QTMTInst.encFMat)).comp' g1
  have hd : ComputableInPolyTime (fun z : (α × List FMat) × ℕ => (dims z.1.1).getD z.2 0)
      (encPair (encPair encIn (encList QTMTInst.encFMat)) encUnary) encUnary :=
    listGetDWithInput (hdims.comp' hx) hi 0
  have hA : ComputableInPolyTime (fun z : (α × List FMat) × ℕ => z.1.2.getD z.2 [])
      (encPair (encPair encIn (encList QTMTInst.encFMat)) encUnary) QTMTInst.encFMat :=
    listGetDWithInput hr hi []
  have hE : ComputableInPolyTime (fun z : (α × List FMat) × ℕ =>
      expandMat ⟨p z.1.1, poly z.1.1⟩ ((dims z.1.1).getD z.2 0) ((dims z.1.1).getD z.2 0)
        (z.1.2.getD z.2 []))
      (encPair (encPair encIn (encList QTMTInst.encFMat)) encUnary) QTMTInst.encFMat :=
    expandMat_polyTime (hp.comp' hx) (hpoly.comp' hx) hd hd hA
  have hrange : ComputableInPolyTime (fun z : α × List FMat => List.range (dims z.1).length)
      (encPair encIn (encList QTMTInst.encFMat)) (encList encUnary) :=
    range.comp' ((length_list _).comp' (hdims.comp' h1))
  have hinner : ComputableInPolyTime (fun z : α × List FMat =>
      (List.range (dims z.1).length).map fun i =>
        expandMat ⟨p z.1, poly z.1⟩ ((dims z.1).getD i 0) ((dims z.1).getD i 0) (z.2.getD i []))
      (encPair encIn (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat) :=
    mapWithInput (f := fun (z : α × List FMat) i =>
      expandMat ⟨p z.1, poly z.1⟩ ((dims z.1).getD i 0) ((dims z.1).getD i 0) (z.2.getD i []))
      hrange hE
  have hres : ComputableInPolyTime (fun x => (reps x).map fun r =>
      (List.range (dims x).length).map fun i =>
        expandMat ⟨p x, poly x⟩ ((dims x).getD i 0) ((dims x).getD i 0) (r.getD i [])) encIn
      (encList (encList QTMTInst.encFMat)) :=
    mapWithInput (encA := encList QTMTInst.encFMat) (encB := encList QTMTInst.encFMat)
      (f := fun x r => (List.range (dims x).length).map fun i =>
      expandMat ⟨p x, poly x⟩ ((dims x).getD i 0) ((dims x).getD i 0) (r.getD i [])) hreps hinner
  exact hres

end Compositional

section Shapes

variable {α : Type} {encIn : α ↪ List Bool}

theorem cdimT_polyTime' {dims : α → List ℕ} {c : α → List FT}
    (hdims : ComputableInPolyTime dims encIn (encList encUnary))
    (hc : ComputableInPolyTime c encIn (encList encFT)) :
    ComputableInPolyTime (fun x => cdimT (dims x) (c x)) encIn encUnary := by
  have hlen := (length_list _).comp' hc
  have hhead : ComputableInPolyTime (fun x => ((c x).headD ft0).1) encIn encUnary :=
    (listHeadDWithInput hc (const ft0)).fst'
  exact (ComputableInPolyTime.ite (unary_lt' (const 0) hlen)
    (listGetDWithInput hdims hhead 0) (const 1)).of_enc_eq fun x => by
      simp only [cdimT, decide_eq_true_eq]

theorem kindsT_polyTime' {dims : α → List ℕ} {sh : α → List (List FT)}
    (hdims : ComputableInPolyTime dims encIn (encList encUnary))
    (hsh : ComputableInPolyTime sh encIn (encList (encList encFT))) :
    ComputableInPolyTime (fun x => kindsT (dims x) (sh x)) encIn (encList encFT) := by
  have h1 := fst encIn (encList encFT)
  have hc := snd encIn (encList encFT)
  exact flatMapWithInput (f := fun x c => List.replicate (cdimT (dims x) c) (c.headD ft0)) hsh
    (replicate (cdimT_polyTime' (hdims.comp' h1) hc) (listHeadDWithInput hc (const ft0)))

theorem resShapeT_polyTime' {f : α → ℕ} {sh : α → List (List FT)}
    (hf : ComputableInPolyTime f encIn encUnary)
    (hsh : ComputableInPolyTime sh encIn (encList (encList encFT))) :
    ComputableInPolyTime (fun x => resShapeT (f x) (sh x)) encIn (encList (encList encFT)) := by
  have h1 := fst encIn (encList encFT)
  have hc := snd encIn (encList encFT)
  have hhead := listHeadDWithInput hc (const ft0)
  have hT : ComputableInPolyTime (fun z : α × List FT =>
      ((z.2.headD ft0).1, (z.2.headD ft0).2.1, (0 : ℕ))) (encPair encIn (encList encFT)) encFT :=
    hhead.fst'.prod (hhead.snd'.fst'.prod (const 0))
  have hA1 : ComputableInPolyTime (fun z : α × List FT =>
      [((z.2.headD ft0).1, (z.2.headD ft0).2.1, (0 : ℕ))]) (encPair encIn (encList encFT))
      (encList encFT) := cons' hT (const [])
  have hA : ComputableInPolyTime (fun z : α × List FT =>
      [[((z.2.headD ft0).1, (z.2.headD ft0).2.1, 0)]]) (encPair encIn (encList encFT))
      (encList (encList encFT)) := cons' hA1 (const [])
  exact flatMapWithInput (f := fun x c =>
      if 0 < c.length then [[((c.headD ft0).1, (c.headD ft0).2.1, 0)]] else
        List.replicate (f x) []) hsh
    ((ComputableInPolyTime.ite (unary_lt' (const 0) ((length_list _).comp' hc)) hA
      (replicate (hf.comp' h1) (const []))).of_enc_eq (encD := encList (encList encFT))
        fun z => by simp only [decide_eq_true_eq])

end Shapes

/-! ### The instance maps -/

/-- The tuple form of `resB`. -/
def resT (t : QTMTInst.Tuple) : QTMTInst.Tuple :=
  let F : FieldPres := ⟨t.1.1, t.1.2⟩
  let ks := kindsT t.2.2.2.1 t.2.2.2.2.2.1
  ((t.1.1, [0, 1]), t.2.1, t.2.2.1, t.2.2.2.1.map (· * F.deg),
    resReps F t.2.2.2.1 t.2.2.2.2.1, resShapeT F.deg t.2.2.2.2.2.1,
    resSpan F ks t.2.2.2.2.2.2.1, resSpan F ks t.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.1.map (resVec F ks), resVec F ks t.2.2.2.2.2.2.2.2.2.1,
    resVec F ks t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2)

theorem toShT_ofShT (sh : List (List FT)) :
    (ofShT sh).map (List.map fun f => (f.idx, f.dual, f.twist)) = sh := by
  simp [ofShT, ofT, Function.comp_def]

theorem resB_eq (B : QTMTInst) : resB B = QTMTInst.equivTuple.symm (resT (QTMTInst.equivTuple B)) := by
  rw [Equiv.eq_symm_apply]
  simp only [QTMTInst.equivTuple, Equiv.coe_fn_mk, resB, resT, toShT_ofShT]
  rfl

theorem resT_polyTime : ComputableInPolyTime resT Deg2.Alg.encQT Deg2.Alg.encQT := by
  have hp : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.1.1) Deg2.Alg.encQT encUnary := by
    polytime
  have hpoly : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.1.2) Deg2.Alg.encQT
      (encList encUnary) := by polytime
  have hm : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.1) Deg2.Alg.encQT encUnary := by
    polytime
  have hgens : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.1) Deg2.Alg.encQT
      (encList (encList encUnary)) := by polytime
  have hdims : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.1) Deg2.Alg.encQT
      (encList encUnary) := by polytime
  have hreps0 : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.1) Deg2.Alg.encQT
      (encList (encList QTMTInst.encFMat)) := by polytime
  have hsh : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.1) Deg2.Alg.encQT
      (encList (encList encFT)) := by polytime
  have hP0 : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.1) Deg2.Alg.encQT
      (encList QTMTInst.encFVec) := by polytime
  have hN0 : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.1) Deg2.Alg.encQT
      (encList QTMTInst.encFVec) := by polytime
  have hc0 : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.2.1) Deg2.Alg.encQT
      (encList QTMTInst.encFVec) := by polytime
  have hx0 : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.2.2.1)
      Deg2.Alg.encQT QTMTInst.encFVec := by polytime
  have hy0 : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.2.2.2.1)
      Deg2.Alg.encQT QTMTInst.encFVec := by polytime
  have hb : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.2.2.2.2)
      Deg2.Alg.encQT encUnary := by polytime
  have hks : ComputableInPolyTime (fun t : QTMTInst.Tuple => kindsT t.2.2.2.1 t.2.2.2.2.2.1)
      Deg2.Alg.encQT (encList encFT) := kindsT_polyTime' hdims hsh
  have hdeg : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.1.2.length - 1) Deg2.Alg.encQT
      encUnary := deg_polyTime hpoly
  have hreps := resReps_polyTime' hp hpoly hdims hreps0
  have hshape := resShapeT_polyTime' hdeg hsh
  have hP := resSpan_polyTime' hp hpoly hks hP0
  have hN := resSpan_polyTime' hp hpoly hks hN0
  have hc : ComputableInPolyTime (fun t : QTMTInst.Tuple =>
      t.2.2.2.2.2.2.2.2.1.map (resVec ⟨t.1.1, t.1.2⟩ (kindsT t.2.2.2.1 t.2.2.2.2.2.1)))
      Deg2.Alg.encQT (encList QTMTInst.encFVec) :=
    mapWithInput (f := fun (t : QTMTInst.Tuple) v =>
      resVec ⟨t.1.1, t.1.2⟩ (kindsT t.2.2.2.1 t.2.2.2.2.2.1) v) hc0
      (resVec_polyTime' (hp.comp' (fst _ _)) (hpoly.comp' (fst _ _)) (hks.comp' (fst _ _))
        (snd _ _))
  have hx := resVec_polyTime' hp hpoly hks hx0
  have hy := resVec_polyTime' hp hpoly hks hy0
  have hdm : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.1.map (· * (t.1.2.length - 1)))
      Deg2.Alg.encQT (encList encUnary) :=
    mapWithInput (f := fun (t : QTMTInst.Tuple) (a : ℕ) => a * (t.1.2.length - 1))
      hdims (unary_mul' (snd _ _) (hdeg.comp' (fst _ _)))
  have hf : ComputableInPolyTime (fun t : QTMTInst.Tuple => (t.1.1, ([0, 1] : List ℕ)))
      Deg2.Alg.encQT (encPair encUnary (encList encUnary)) := hp.prod (const [0, 1])
  exact (hf.prod (hm.prod (hgens.prod (hdm.prod (hreps.prod (hshape.prod (hP.prod (hN.prod
    (hc.prod (hx.prod (hy.prod hb))))))))))).of_enc_eq fun t => rfl

theorem resB_polyTime : ComputableInPolyTime resB QTMTInst.enc QTMTInst.enc := by
  have ho : ComputableInPolyTime QTMTInst.equivTuple.symm Deg2.Alg.encQT QTMTInst.enc :=
    of_eq fun t => by simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  rw [show resB = fun B => _ from funext resB_eq]
  exact ho.comp (resT_polyTime.comp Deg2.Alg.tuple_polyTime)

theorem resI_polyTime (S : GrpEncScheme) :
    ComputableInPolyTime (resI (S := S)) (QTMTSymInst.encI S) (QTMTSymInst.encI S) := by
  have hoE : ComputableInPolyTime QTMTEncInst.equivTuple.symm F1Deg2.encET QTMTEncInst.enc :=
    of_eq fun t => by simp only [QTMTEncInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hoS : ComputableInPolyTime QTMTSymInst.equivTuple.symm (F2Enc.encST S)
      (QTMTSymInst.encI S) :=
    of_eq fun t => by simp only [QTMTSymInst.encI, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hB : ComputableInPolyTime (fun I : QTMTSymInst S => resB I.B) (QTMTSymInst.encI S)
      QTMTInst.enc := resB_polyTime.comp F2Enc.s_B
  have hT : ComputableInPolyTime (fun I : QTMTSymInst S =>
      (resB I.B, (I.enc.ef.p, I.enc.ef.poly), I.enc.c, I.enc.mats)) (QTMTSymInst.encI S)
      F1Deg2.encET :=
    hB.prod (((F1Deg2.e_efp.comp F2Enc.s_enc).prod (F1Deg2.e_efpoly.comp F2Enc.s_enc)).prod
      ((F1Deg2.e_c.comp F2Enc.s_enc).prod (F1Deg2.e_mats.comp F2Enc.s_enc)))
  have henc : ComputableInPolyTime (fun I : QTMTSymInst S =>
      QTMTEncInst.equivTuple.symm (resB I.B, (I.enc.ef.p, I.enc.ef.poly), I.enc.c, I.enc.mats))
      (QTMTSymInst.encI S) QTMTEncInst.enc := hoE.comp hT
  have hall : ComputableInPolyTime (fun I : QTMTSymInst S => QTMTSymInst.equivTuple.symm
      (QTMTEncInst.equivTuple.symm (resB I.B, (I.enc.ef.p, I.enc.ef.poly), I.enc.c, I.enc.mats),
        I.dsc, I.gensE, I.a)) (QTMTSymInst.encI S) (QTMTSymInst.encI S) :=
    hoS.comp (henc.prod (F2Enc.s_dsc.prod (F2Enc.s_gensE.prod F2Enc.s_a)))
  exact hall.of_enc_eq fun I => rfl

end GroupIso.F3Enc
