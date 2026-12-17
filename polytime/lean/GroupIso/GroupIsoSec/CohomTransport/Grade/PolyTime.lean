import GroupIso.GroupIsoSec.CohomTransport.Grade.Two

/-!
# The grade instances: polynomial time

Certificates for the list computations of `Grade/Alg.lean`, `Grade/One.lean` and
`Grade/Two.lean`: flattened cochains, listed coboundaries, the levels of the filtration (a fold
whose state is in normal form, `nbiList_polyTime`), the spans `Z_i ∩ N`, `Z_i ∩ P`, the
representatives, the coordinates in a grade, and the construction of the instances.
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable

section Basic

variable {γ : Type} {enc : γ ↪ List Bool}

theorem flatC_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec => flatC x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) encFVec := by
  unfold flatC
  polytime

@[fun_prop]
theorem flatC_polyTime' {D L : γ → ℕ} {f : γ → List FVec}
    (hD : ComputableInPolyTime D enc encUnary) (hL : ComputableInPolyTime L enc encUnary)
    (hf : ComputableInPolyTime f enc (encList encFVec)) :
    ComputableInPolyTime (fun a => flatC (D a) (L a) (f a)) enc encFVec :=
  flatC_polyTime.comp (g := fun a => (D a, L a, f a)) (hD.prod (hL.prod hf))

theorem unflatC_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FVec => unflatC x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFVec))) (encList encFVec) := by
  unfold unflatC
  polytime

theorem indC_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec => indC x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFVec)) (encList encFVec) := by
  unfold indC
  polytime

@[fun_prop]
theorem indC_polyTime' {L s : γ → ℕ} {v : γ → FVec}
    (hL : ComputableInPolyTime L enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun a => indC (L a) (s a) (v a)) enc (encList encFVec) :=
  indC_polyTime.comp (g := fun a => (L a, s a, v a)) (hL.prod (hs.prod hv))

theorem indGens_polyTime : ComputableInPolyTime
    (fun x : ℕ × List FVec => indGens x.1 x.2)
    (encPair encUnary (encList encFVec)) (encList (encList encFVec)) := by
  unfold indGens
  polytime

@[fun_prop]
theorem indGens_polyTime' {L : γ → ℕ} {vs : γ → List FVec}
    (hL : ComputableInPolyTime L enc encUnary) (hvs : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun a => indGens (L a) (vs a)) enc (encList (encList encFVec)) :=
  indGens_polyTime.comp (g := fun a => (L a, vs a)) (hL.prod hvs)

theorem subF_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec × FVec => subF x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFVec encFVec))) encFVec := by
  unfold subF
  polytime

@[fun_prop]
theorem subF_polyTime' {p M : γ → ℕ} {u v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hu : ComputableInPolyTime u enc encFVec) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun a => subF (p a) (M a) (u a) (v a)) enc encFVec :=
  subF_polyTime.comp (g := fun a => (p a, M a, u a, v a)) (hp.prod (hM.prod (hu.prod hv)))

theorem deltaL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × CayleyTable × List FMat × List FVec =>
      deltaL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encTable (encPair (encList encFMat) (encList encFVec))))))))
    (encList encFVec) := by
  unfold deltaL
  polytime

@[fun_prop]
theorem deltaL_polyTime' {p n D j L : γ → ℕ} {T : γ → CayleyTable} {lq : γ → List FMat}
    {u : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hT : ComputableInPolyTime T enc encTable)
    (hlq : ComputableInPolyTime lq enc (encList encFMat))
    (hu : ComputableInPolyTime u enc (encList encFVec)) :
    ComputableInPolyTime (fun a => deltaL (p a) (n a) (D a) (j a) (L a) (T a) (lq a) (u a)) enc
      (encList encFVec) :=
  deltaL_polyTime.comp (g := fun a => (p a, n a, D a, j a, L a, T a, lq a, u a))
    (hp.prod (hn.prod (hD.prod (hj.prod (hL.prod (hT.prod (hlq.prod hu)))))))

theorem trivGens_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × CayleyTable × List FMat × List FVec × List FVec =>
      trivGens x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encTable (encPair (encList encFMat) (encPair (encList encFVec)
        (encList encFVec)))))))))
    (encList (encList encFVec)) := by
  unfold trivGens
  polytime

theorem nbiA_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat => nbiA x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))) encFMat := by
  unfold nbiA
  polytime

@[fun_prop]
theorem nbiA_polyTime' {p n D : γ → ℕ} {lq : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary) (hlq : ComputableInPolyTime lq enc (encList encFMat)) :
    ComputableInPolyTime (fun a => nbiA (p a) (n a) (D a) (lq a)) enc encFMat :=
  nbiA_polyTime.comp (g := fun a => (p a, n a, D a, lq a)) (hp.prod (hn.prod (hD.prod hlq)))

/-- The encoding of the parameters `(p, n, D, lq, NB)` of a level step. -/
abbrev encNbiPar : ℕ × ℕ × ℕ × List FMat × List FVec ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
    (encList encFVec))))

theorem nbiStep_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat × List FVec) × List FVec =>
      nbiStep x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encNbiPar (encList encFVec)) (encList encFVec) := by
  unfold nbiStep
  polytime

theorem size_nbiStep (x : ℕ × ℕ × ℕ × List FMat × List FVec) (B : List FVec) :
    (encList encFVec (nbiStep x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 B)).length ≤
      15 * ((encNbiPar x).length + 1) ^ 4 := by
  set N := (encNbiPar x).length
  have hp : x.1 ≤ N := by
    simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hD : x.2.2.1 ≤ N := by
    simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hN : 1 ≤ N := by simp only [N, length_encPair]; omega
  refine size_BC ⟨?_, fun v hv => ?_⟩
  · simp only [nbiStep, List.length_map]
    exact (List.length_take_le _ _).trans hD
  · simp only [nbiStep] at hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
    exact BV_singletons hN hD fun i _ => (md_le _ _).trans hp

theorem nbiList_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat × List FVec) × List FVec × ℕ =>
      nbiList x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2)
    (encPair encNbiPar (encPair (encList encFVec) encUnary)) (encList encFVec) := by
  let E := encPair encNbiPar (encPair (encList encFVec) encUnary)
  have hpar : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × List FMat × List FVec) × List FVec × ℕ =>
      x.1) E encNbiPar := fst _ _
  have hfold := foldlWith_of_bounded_growth (encIn := E) (encP := encNbiPar)
    (encB := encList encFVec) (encA := encUnary) (encL := encList encUnary)
    (par := fun x => x.1) (list := fun x => List.range x.2.2)
    (init := fun x => FpLA.spanBasis x.1.1 x.1.2.2.1 x.2.1)
    (step := fun par B (_ : ℕ) => nbiStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 B)
    hpar (by polytime) (by polytime)
    (nbiStep_polyTime.comp (g := fun q : ((ℕ × ℕ × ℕ × List FMat × List FVec) × List FVec) × ℕ =>
      (q.1.1, q.1.2)) (fst _ _))
    (growth := fun x => 15 * ((encNbiPar x.1).length + 1) ^ 4)
    (by
      have h := hpar.polyBounded_length
      exact (PolyBounded.const 15).mul ((h.add (PolyBounded.const 1)).pow 4))
    (fun x B _ _ => (size_nbiStep x.1 B).trans (Nat.le_add_left _ _))
  exact hfold

end Basic

/-! ### Fields of an instance -/

section Fields

variable {γ : Type} {enc : γ ↪ List Bool} {I : γ → CohomTransInst}
  (hI : ComputableInPolyTime I enc CohomTransInst.enc)
include hI

theorem tup_polyTime : ComputableInPolyTime (fun a => CohomTransInst.equivTuple (I a)) enc
    encCohomT := cohomTuple_polyTime.comp hI

theorem fp_polyTime : ComputableInPolyTime (fun a => (I a).base.p) enc encUnary :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.1.1) encCohomT
    encUnary).comp (tup_polyTime hI)

theorem fQ_polyTime : ComputableInPolyTime (fun a => (I a).base.Q) enc encTable :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.1.2.1) encCohomT
    encTable).comp (tup_polyTime hI)

theorem fn_polyTime : ComputableInPolyTime (fun a => (I a).base.Q.length) enc encUnary :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.1.2.1.length) encCohomT
    encUnary).comp (tup_polyTime hI)

theorem fqgens_polyTime : ComputableInPolyTime (fun a => (I a).base.qgens) enc
    (encList encUnary) :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.1.2.2.1) encCohomT
    (encList encUnary)).comp (tup_polyTime hI)

theorem fj_polyTime : ComputableInPolyTime (fun a => (I a).j) enc encUnary :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.2.1) encCohomT
    encUnary).comp (tup_polyTime hI)

theorem fdims_polyTime : ComputableInPolyTime (fun a => (I a).dims) enc (encList encUnary) :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.2.2.1) encCohomT
    (encList encUnary)).comp (tup_polyTime hI)

theorem frhoQ_polyTime : ComputableInPolyTime (fun a => (I a).rhoQ) enc
    (encList (encList encFMat)) :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.2.2.2.1) encCohomT
    (encList (encList encFMat))).comp (tup_polyTime hI)

theorem fshape_polyTime : ComputableInPolyTime (fun a => shapeT (I a).shape) enc encShapeT :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.2.2.2.2.2.1) encCohomT
    encShapeT).comp (tup_polyTime hI)

theorem fPB_polyTime : ComputableInPolyTime (fun a => (I a).PB) enc (encList encFVec) :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.2.2.2.2.2.2.1)
    encCohomT (encList encFVec)).comp (tup_polyTime hI)

theorem fNB_polyTime : ComputableInPolyTime (fun a => (I a).NB) enc (encList encFVec) :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.2.2.2.2.2.2.2.1)
    encCohomT (encList encFVec)).comp (tup_polyTime hI)

theorem fN_polyTime : ComputableInPolyTime (fun a => (I a).N) enc (encList (encList encFVec)) :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.2.2.2.2.2.2.2.2.1)
    encCohomT (encList (encList encFVec))).comp (tup_polyTime hI)

theorem fP_polyTime : ComputableInPolyTime (fun a => (I a).P) enc (encList (encList encFVec)) :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.2.2.2.2.2.2.2.2.2.1)
    encCohomT (encList (encList encFVec))).comp (tup_polyTime hI)

theorem fx_polyTime : ComputableInPolyTime (fun a => (I a).x) enc (encList encFVec) :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple =>
    t.2.2.2.2.2.2.2.2.2.2.2.1) encCohomT (encList encFVec)).comp (tup_polyTime hI)

theorem fy_polyTime : ComputableInPolyTime (fun a => (I a).y) enc (encList encFVec) :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple =>
    t.2.2.2.2.2.2.2.2.2.2.2.2.1) encCohomT (encList encFVec)).comp (tup_polyTime hI)

theorem fD_polyTime : ComputableInPolyTime (fun a => gD (I a)) enc encUnary :=
  dimZ_polyTime.comp (fx_polyTime hI)

theorem fL_polyTime : ComputableInPolyTime (fun a => gL (I a)) enc encUnary := by
  have := fx_polyTime hI
  polytime

theorem fpar_polyTime : ComputableInPolyTime (fun a => parOf (I a)) enc encEPar :=
  (fst _ _).comp (parGen_polyTime.comp hI)

end Fields

/-! ### The listed data of a grade -/

section Grade

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
include hmembPT

/-- The encoding of an instance with a level. -/
noncomputable abbrev encIL : CohomTransInst × ℕ ↪ List Bool := encPair CohomTransInst.enc encUnary

theorem gBi_polyTime : ComputableInPolyTime (fun x : CohomTransInst × ℕ => gBi memb x.1 x.2)
    encIL (encList encFVec) := by
  have hI : ComputableInPolyTime (fun x : CohomTransInst × ℕ => x.1) encIL CohomTransInst.enc :=
    fst _ _
  have hpar : ComputableInPolyTime (fun x : CohomTransInst × ℕ =>
      (x.1.base.p, x.1.base.Q.length, gD x.1, lqAll memb x.1, x.1.NB)) encIL encNbiPar :=
    (fp_polyTime hI).prod ((fn_polyTime hI).prod ((fD_polyTime hI).prod
      (((lqAll_polyTime hmembPT).comp hI).prod (fNB_polyTime hI))))
  exact nbiList_polyTime.comp (g := fun x : CohomTransInst × ℕ =>
    ((x.1.base.p, x.1.base.Q.length, gD x.1, lqAll memb x.1, x.1.NB), x.1.PB, x.2))
    (hpar.prod ((fPB_polyTime hI).prod (snd _ _)))

theorem gTriv_polyTime : ComputableInPolyTime (gTriv memb) CohomTransInst.enc
    (encList (encList encFVec)) := by
  have hI : ComputableInPolyTime (fun I : CohomTransInst => I) CohomTransInst.enc
      CohomTransInst.enc := ComputableInPolyTime.id'
  exact trivGens_polyTime.comp (g := fun I : CohomTransInst => (I.base.p, I.base.Q.length, gD I,
    I.j, gL I, I.base.Q, lqAll memb I, I.NB, I.PB))
    ((fp_polyTime hI).prod ((fn_polyTime hI).prod ((fD_polyTime hI).prod ((fj_polyTime hI).prod
      ((fL_polyTime hI).prod ((fQ_polyTime hI).prod ((lqAll_polyTime hmembPT).prod
        ((fNB_polyTime hI).prod (fPB_polyTime hI)))))))))

theorem gNG_polyTime : ComputableInPolyTime (gNG memb) CohomTransInst.enc (encList encFVec) := by
  have hI : ComputableInPolyTime (fun I : CohomTransInst => I) CohomTransInst.enc
      CohomTransInst.enc := ComputableInPolyTime.id'
  have hl : ComputableInPolyTime (fun I : CohomTransInst => I.N ++ gTriv memb I)
      CohomTransInst.enc (encList (encList encFVec)) :=
    listAppend' (fN_polyTime hI) (gTriv_polyTime hmembPT)
  have hf : ComputableInPolyTime (fun x : CohomTransInst × List FVec => flatC (gD x.1) (gL x.1) x.2)
      (encPair CohomTransInst.enc (encList encFVec)) encFVec :=
    flatC_polyTime' (fD_polyTime (fst _ _)) (fL_polyTime (fst _ _)) (snd _ _)
  exact mapWithInput (f := fun I g => flatC (gD I) (gL I) g) hl hf

theorem gPG_polyTime : ComputableInPolyTime (gPG memb) CohomTransInst.enc (encList encFVec) := by
  have hI : ComputableInPolyTime (fun I : CohomTransInst => I) CohomTransInst.enc
      CohomTransInst.enc := ComputableInPolyTime.id'
  have hl : ComputableInPolyTime (fun I : CohomTransInst => I.P ++ gTriv memb I)
      CohomTransInst.enc (encList (encList encFVec)) :=
    listAppend' (fP_polyTime hI) (gTriv_polyTime hmembPT)
  have hf : ComputableInPolyTime (fun x : CohomTransInst × List FVec => flatC (gD x.1) (gL x.1) x.2)
      (encPair CohomTransInst.enc (encList encFVec)) encFVec :=
    flatC_polyTime' (fD_polyTime (fst _ _)) (fL_polyTime (fst _ _)) (snd _ _)
  exact mapWithInput (f := fun I g => flatC (gD I) (gL I) g) hl hf

theorem gVG_polyTime : ComputableInPolyTime (fun x : CohomTransInst × ℕ => gVG memb x.1 x.2)
    encIL (encList encFVec) := by
  have hI : ComputableInPolyTime (fun x : CohomTransInst × ℕ => x.1) encIL CohomTransInst.enc :=
    fst _ _
  have hB := gBi_polyTime hmembPT
  have hl : ComputableInPolyTime (fun x : CohomTransInst × ℕ => indGens (gL x.1) (gBi memb x.1 x.2))
      encIL (encList (encList encFVec)) :=
    indGens_polyTime.comp (g := fun x : CohomTransInst × ℕ => (gL x.1, gBi memb x.1 x.2))
      ((fL_polyTime hI).prod hB)
  have hf : ComputableInPolyTime (fun y : (CohomTransInst × ℕ) × List FVec =>
      flatC (gD y.1.1) (gL y.1.1) y.2) (encPair encIL (encList encFVec)) encFVec :=
    flatC_polyTime.comp (g := fun y : (CohomTransInst × ℕ) × List FVec =>
      (gD y.1.1, gL y.1.1, y.2))
      ((fD_polyTime ((fst _ _).fst')).prod ((fL_polyTime ((fst _ _).fst')).prod (snd _ _)))
  have h := mapWithInput (f := fun (x : CohomTransInst × ℕ) (g : List FVec) =>
    flatC (gD x.1) (gL x.1) g) hl hf
  exact h

theorem gZN_polyTime : ComputableInPolyTime (fun x : CohomTransInst × ℕ => gZN memb x.1 x.2)
    encIL (encList encFVec) := by
  have hI : ComputableInPolyTime (fun x : CohomTransInst × ℕ => x.1) encIL CohomTransInst.enc :=
    fst _ _
  have hM : ComputableInPolyTime (fun x : CohomTransInst × ℕ => gL x.1 * gD x.1) encIL encUnary := by
    have := fL_polyTime hI
    have := fD_polyTime hI
    polytime
  exact interSpan_polyTime' (fp_polyTime hI) hM ((gNG_polyTime hmembPT).comp hI)
    (gVG_polyTime hmembPT)

theorem gZP_polyTime : ComputableInPolyTime (fun x : CohomTransInst × ℕ => gZP memb x.1 x.2)
    encIL (encList encFVec) := by
  have hI : ComputableInPolyTime (fun x : CohomTransInst × ℕ => x.1) encIL CohomTransInst.enc :=
    fst _ _
  have hM : ComputableInPolyTime (fun x : CohomTransInst × ℕ => gL x.1 * gD x.1) encIL encUnary := by
    have := fL_polyTime hI
    have := fD_polyTime hI
    polytime
  exact interSpan_polyTime' (fp_polyTime hI) hM ((gPG_polyTime hmembPT).comp hI)
    (gVG_polyTime hmembPT)

/-- The encoding of the arguments `(I, i, e, f)` of `gTr`. -/
noncomputable abbrev encTrIn : (CohomTransInst × ℕ) × EData × List FVec ↪ List Bool :=
  encPair encIL (encPair encEData (encList encFVec))

theorem gTr_polyTime : ComputableInPolyTime
    (fun x : (CohomTransInst × ℕ) × EData × List FVec => gTr memb x.1.1 x.1.2 x.2.1 x.2.2)
    encTrIn encFVec := by
  have hIi : ComputableInPolyTime (fun x : (CohomTransInst × ℕ) × EData × List FVec => x.1)
      encTrIn encIL := fst _ _
  have hI : ComputableInPolyTime (fun x : (CohomTransInst × ℕ) × EData × List FVec => x.1.1)
      encTrIn CohomTransInst.enc := (fst _ _).fst'
  have hp := fp_polyTime hI
  have hD := fD_polyTime hI
  have hL := fL_polyTime hI
  have hM : ComputableInPolyTime (fun x : (CohomTransInst × ℕ) × EData × List FVec =>
      gL x.1.1 * gD x.1.1) encTrIn encUnary := by polytime
  have hZ := (gZN_polyTime hmembPT).comp hIi
  have hP := (gPG_polyTime hmembPT).comp hI
  have hpsi := psiC_polyTime.comp (g := fun x : (CohomTransInst × ℕ) × EData × List FVec =>
    (parOf x.1.1, x.2.1, x.2.2)) ((fpar_polyTime hI).prod ((snd _ _).fst'.prod (snd _ _).snd'))
  have hu := flatC_polyTime.comp (g := fun x : (CohomTransInst × ℕ) × EData × List FVec =>
    (gD x.1.1, gL x.1.1, psiC (parOf x.1.1) x.2.1 x.2.2)) (hD.prod (hL.prod hpsi))
  have hv := flatC_polyTime.comp (g := fun x : (CohomTransInst × ℕ) × EData × List FVec =>
    (gD x.1.1, gL x.1.1, x.1.1.x)) (hD.prod (hL.prod (fx_polyTime hI)))
  have hw := subF_polyTime.comp (g := fun x : (CohomTransInst × ℕ) × EData × List FVec =>
    (x.1.1.base.p, gL x.1.1 * gD x.1.1, flatC (gD x.1.1) (gL x.1.1) (psiC (parOf x.1.1) x.2.1 x.2.2),
      flatC (gD x.1.1) (gL x.1.1) x.1.1.x)) (hp.prod (hM.prod (hu.prod hv)))
  exact repIn_polyTime.comp (g := fun x : (CohomTransInst × ℕ) × EData × List FVec =>
    (x.1.1.base.p, gL x.1.1 * gD x.1.1, gZN memb x.1.1 x.1.2, gPG memb x.1.1,
      subF x.1.1.base.p (gL x.1.1 * gD x.1.1)
        (flatC (gD x.1.1) (gL x.1.1) (psiC (parOf x.1.1) x.2.1 x.2.2))
        (flatC (gD x.1.1) (gL x.1.1) x.1.1.x))) (hp.prod (hM.prod (hZ.prod (hP.prod hw))))

theorem elemD_polyTime : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => elemD memb x.1 x.2)
    (encPair CohomTransInst.enc encPermL) encEData := by
  have hd := (dataOf_polyTime hmembPT).comp
    (g := fun x : CohomTransInst × List ℕ => (x.1, [x.2])) ((fst _ _).prod (by polytime))
  have hone := edOne_polyTime.comp ((fst _ _).comp (parGen_polyTime.comp
    (fst CohomTransInst.enc encPermL)))
  have h := getOr_polyTime hd (const 0) hone
  convert h using 1
  funext x
  simp only [elemD, headD_eq_getOr, Function.comp_def]

end Grade

/-! ### The construction of the instance -/

/-- `mkJ` with the shape of `I`, on the tuple form of instances. -/
def mkJT (t : CohomTransInst.Tuple) (es : List EData) (dims : List ℕ)
    (rhoQ alphaΓ : List (List FMat)) (PB NB : List FVec) (N P c : List (List FVec))
    (x y : List FVec) : CohomTransInst.Tuple :=
  ((t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, es.map (·.1), es.map (·.2.1)), t.2.1, dims, rhoQ,
    alphaΓ, t.2.2.2.2.2.1, PB, NB, N, P, c, x, y, t.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem mkJ_eq_mkJT (I : CohomTransInst) (es : List EData) (dims : List ℕ)
    (rhoQ alphaΓ : List (List FMat)) (PB NB : List FVec) (N P c : List (List FVec))
    (x y : List FVec) :
    mkJ I es dims rhoQ alphaΓ I.shape PB NB N P c x y = CohomTransInst.equivTuple.symm
      (mkJT (CohomTransInst.equivTuple I) es dims rhoQ alphaΓ PB NB N P c x y) := by
  rcases I with ⟨⟨⟩, j, dims', rhoQ', alphaΓ', shape, PB', NB', N', P', c', x', y', budget⟩
  simp [mkJ, mkJT, CohomTransInst.equivTuple, Function.comp_def]

/-- The encoding of the arguments of `mkJT`. -/
noncomputable abbrev encMkJIn : CohomTransInst.Tuple × List EData × List ℕ × List (List FMat) ×
    List (List FMat) × List FVec × List FVec × List (List FVec) × List (List FVec) ×
    List (List FVec) × List FVec × List FVec ↪ List Bool :=
  encPair encCohomT (encPair (encList encEData) (encPair (encList encUnary) (encPair
    (encList (encList encFMat)) (encPair (encList (encList encFMat)) (encPair (encList encFVec)
      (encPair (encList encFVec) (encPair (encList (encList encFVec)) (encPair
        (encList (encList encFVec)) (encPair (encList (encList encFVec)) (encPair (encList encFVec)
          (encList encFVec)))))))))))

theorem mkJT_polyTime : ComputableInPolyTime
    (fun z : CohomTransInst.Tuple × List EData × List ℕ × List (List FMat) ×
      List (List FMat) × List FVec × List FVec × List (List FVec) × List (List FVec) ×
      List (List FVec) × List FVec × List FVec =>
      mkJT z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2.1
        z.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2.2.2.1
        z.2.2.2.2.2.2.2.2.2.2.2) encMkJIn encCohomT := by
  unfold mkJT
  polytime

/-- **Polynomial time of `mkJ`** with the shape of `I`, from polynomial-time arguments. -/
theorem mkJ_polyTime {γ : Type} {enc : γ ↪ List Bool} {I : γ → CohomTransInst}
    {es : γ → List EData} {dims : γ → List ℕ} {rhoQ alphaΓ : γ → List (List FMat)}
    {PB NB : γ → List FVec} {N P c : γ → List (List FVec)} {x y : γ → List FVec}
    (hI : ComputableInPolyTime I enc CohomTransInst.enc)
    (hes : ComputableInPolyTime es enc (encList encEData))
    (hdims : ComputableInPolyTime dims enc (encList encUnary))
    (hrhoQ : ComputableInPolyTime rhoQ enc (encList (encList encFMat)))
    (halpha : ComputableInPolyTime alphaΓ enc (encList (encList encFMat)))
    (hPB : ComputableInPolyTime PB enc (encList encFVec))
    (hNB : ComputableInPolyTime NB enc (encList encFVec))
    (hN : ComputableInPolyTime N enc (encList (encList encFVec)))
    (hP : ComputableInPolyTime P enc (encList (encList encFVec)))
    (hc : ComputableInPolyTime c enc (encList (encList encFVec)))
    (hx : ComputableInPolyTime x enc (encList encFVec))
    (hy : ComputableInPolyTime y enc (encList encFVec)) :
    ComputableInPolyTime (fun a => mkJ (I a) (es a) (dims a) (rhoQ a) (alphaΓ a) (I a).shape
      (PB a) (NB a) (N a) (P a) (c a) (x a) (y a)) enc CohomTransInst.enc := by
  have h := cohomOfTuple_polyTime.comp (mkJT_polyTime.comp (g := fun a =>
    (CohomTransInst.equivTuple (I a), es a, dims a, rhoQ a, alphaΓ a, PB a, NB a, N a, P a, c a,
      x a, y a)) ((tup_polyTime hI).prod (hes.prod (hdims.prod (hrhoQ.prod (halpha.prod
        (hPB.prod (hNB.prod (hN.prod (hP.prod (hc.prod (hx.prod hy))))))))))))
  convert h using 1
  funext a
  exact mkJ_eq_mkJT _ _ _ _ _ _ _ _ _ _ _ _

/-! ### The grade instances -/

/-- The type of the inputs `(I, i, a, hs)` of a grade. -/
abbrev GIn : Type := CohomTransInst × ℕ × List ℕ × List (List ℕ)

theorem gIn_I : ComputableInPolyTime (fun x : GIn => x.1) encGradeIn CohomTransInst.enc := fst _ _

theorem gIn_Ii : ComputableInPolyTime (fun x : GIn => (x.1, x.2.1)) encGradeIn encIL :=
  (fst _ _).prod (snd _ _).fst'

/-- Converted listed cochains, for a polynomial-time `conv`. -/
theorem conv_polyTime {γ : Type} {enc : γ ↪ List Bool} {X : γ → GIn}
    (hX : ComputableInPolyTime X enc encGradeIn) {conv : GIn → FVec → FVec}
    (hconv : ComputableInPolyTime (fun y : GIn × FVec => conv y.1 y.2)
      (encPair encGradeIn encFVec) encFVec) {v : γ → FVec}
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun a => convC (X a).1.base.p (gD (X a).1) (gL (X a).1) (conv (X a)) (v a))
      enc (encList encFVec) := by
  have hI := gIn_I.comp hX
  have hu := unflatC_polyTime.comp (g := fun a => ((X a).1.base.p, gD (X a).1, gL (X a).1, v a))
    ((fp_polyTime hI).prod ((fD_polyTime hI).prod ((fL_polyTime hI).prod hv)))
  exact mapWithInput (f := fun a w => conv (X a) w) hu
    (hconv.comp (g := fun z : γ × FVec => (X z.1, z.2)) ((hX.comp (fst _ _)).prod (snd _ _)))

section Inst

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
include hmembPT

theorem gIn_es : ComputableInPolyTime (fun x : GIn => dataOf memb x.1 x.2.2.2) encGradeIn
    (encList encEData) :=
  (dataOf_polyTime hmembPT).comp (g := fun x : GIn => (x.1, x.2.2.2)) ((fst _ _).prod
    (snd _ _).snd'.snd')

theorem gIn_ea : ComputableInPolyTime (fun x : GIn => edInv (parOf x.1) (elemD memb x.1 x.2.2.1))
    encGradeIn encEData :=
  edInv_polyTime.comp (g := fun x : GIn => (parOf x.1, elemD memb x.1 x.2.2.1))
    ((fpar_polyTime gIn_I).prod ((elemD_polyTime hmembPT).comp (g := fun x : GIn =>
      (x.1, x.2.2.1)) ((fst _ _).prod (snd _ _).snd'.fst')))

/-- **Polynomial time of a grade instance**, for a polynomial-time conversion `conv`. -/
theorem gradeJ_polyTime {dimsJ : GIn → List ℕ} {rhoQJ : GIn → List (List FMat)}
    {aJ : GIn → EData → List FMat} {PBJ NBJ : GIn → List FVec} {conv : GIn → FVec → FVec}
    {xJ : GIn → List FVec}
    (hdims : ComputableInPolyTime dimsJ encGradeIn (encList encUnary))
    (hrhoQ : ComputableInPolyTime rhoQJ encGradeIn (encList (encList encFMat)))
    (haJ : ComputableInPolyTime (fun y : GIn × EData => aJ y.1 y.2) (encPair encGradeIn encEData)
      (encList encFMat))
    (hPB : ComputableInPolyTime PBJ encGradeIn (encList encFVec))
    (hNB : ComputableInPolyTime NBJ encGradeIn (encList encFVec))
    (hconv : ComputableInPolyTime (fun y : GIn × FVec => conv y.1 y.2)
      (encPair encGradeIn encFVec) encFVec)
    (hxJ : ComputableInPolyTime xJ encGradeIn (encList encFVec)) :
    ComputableInPolyTime (fun x : GIn => gradeJ memb x.1 x.2.1 x.2.2.1 x.2.2.2 (dimsJ x) (rhoQJ x)
      (aJ x) (PBJ x) (NBJ x) (conv x) (xJ x)) encGradeIn CohomTransInst.enc := by
  have hes := gIn_es hmembPT
  have hconvF : ComputableInPolyTime (fun y : GIn × FVec =>
      convC y.1.1.base.p (gD y.1.1) (gL y.1.1) (conv y.1) y.2)
      (encPair encGradeIn encFVec) (encList encFVec) :=
    conv_polyTime (fst _ _) hconv (snd _ _)
  have hN := mapWithInput (f := fun (x : GIn) v => convC x.1.base.p (gD x.1) (gL x.1) (conv x) v)
    ((gZN_polyTime hmembPT).comp gIn_Ii) hconvF
  have hP := mapWithInput (f := fun (x : GIn) v => convC x.1.base.p (gD x.1) (gL x.1) (conv x) v)
    ((gZP_polyTime hmembPT).comp gIn_Ii) hconvF
  have hcE : ComputableInPolyTime (fun y : GIn × EData =>
      convC y.1.1.base.p (gD y.1.1) (gL y.1.1) (conv y.1) (gTr memb y.1.1 y.1.2.1 y.2 y.1.1.x))
      (encPair encGradeIn encEData) (encList encFVec) :=
    conv_polyTime (fst _ _) hconv ((gTr_polyTime hmembPT).comp (g := fun y : GIn × EData =>
      ((y.1.1, y.1.2.1), y.2, y.1.1.x)) ((gIn_Ii.comp (fst _ _)).prod ((snd _ _).prod
        (fx_polyTime (gIn_I.comp (fst _ _))))))
  have hc := mapWithInput (f := fun (x : GIn) e => convC x.1.base.p (gD x.1) (gL x.1) (conv x)
    (gTr memb x.1 x.2.1 e x.1.x)) hes hcE
  have hy := conv_polyTime ComputableInPolyTime.id' hconv ((gTr_polyTime hmembPT).comp
    (g := fun x : GIn => ((x.1, x.2.1), edInv (parOf x.1) (elemD memb x.1 x.2.2.1), x.1.y))
    (gIn_Ii.prod ((gIn_ea hmembPT).prod (fy_polyTime gIn_I))))
  have halpha := mapWithInput (f := fun (x : GIn) e => aJ x e) hes haJ
  exact mkJ_polyTime gIn_I hes hdims hrhoQ halpha hPB hNB hN hP hc hxJ hy

theorem gradeOne_polyTime : ComputableInPolyTime
    (fun x : GIn => gradeOne memb x.1 x.2.1 x.2.2.1 x.2.2.2) encGradeIn CohomTransInst.enc := by
  have hBi := gBi_polyTime hmembPT
  exact gradeJ_polyTime hmembPT (aJ := fun _ e => e.2.2.1) (conv := fun _ => id)
    (fdims_polyTime gIn_I) (frhoQ_polyTime gIn_I) (by polytime)
    (hBi.comp (g := fun x : GIn => (x.1, x.2.1 - 1)) ((fst _ _).prod (by polytime)))
    (hBi.comp gIn_Ii) (snd _ _)
    (cochZeroP_polyTime' (fp_polyTime gIn_I) (fD_polyTime gIn_I) (fL_polyTime gIn_I))

/-- The encoding of a level of an instance. -/
theorem gE_polyTime : ComputableInPolyTime (fun x : CohomTransInst × ℕ => gE memb x.1 x.2) encIL
    (encList encFVec) := by
  have hI : ComputableInPolyTime (fun x : CohomTransInst × ℕ => x.1) encIL CohomTransInst.enc :=
    fst _ _
  have hBi := gBi_polyTime hmembPT
  have h1 := hBi.comp (g := fun x : CohomTransInst × ℕ => (x.1, x.2 - 1)) ((fst _ _).prod
    (by polytime))
  exact spanBasis_polyTime' (fp_polyTime hI) (fD_polyTime hI) (listAppend' h1 hBi)

theorem gA0_polyTime : ComputableInPolyTime (fun x : CohomTransInst × ℕ => gA0 memb x.1 x.2)
    encIL encUnary := by
  have hI : ComputableInPolyTime (fun x : CohomTransInst × ℕ => x.1) encIL CohomTransInst.enc :=
    fst _ _
  have h1 := (gBi_polyTime hmembPT).comp (g := fun x : CohomTransInst × ℕ => (x.1, x.2 - 1))
    ((fst _ _).prod (by polytime))
  have h2 := spanBasis_polyTime' (fp_polyTime hI) (fD_polyTime hI) h1
  unfold gA0
  polytime

theorem gS_polyTime : ComputableInPolyTime (fun x : CohomTransInst × ℕ => gS memb x.1 x.2)
    encIL encUnary := by
  have h1 := gE_polyTime hmembPT
  have h2 := gA0_polyTime hmembPT
  unfold gS
  polytime

theorem gCoord_polyTime : ComputableInPolyTime
    (fun y : GIn × FVec => gCoord memb y.1.1 y.1.2.1 y.2) (encPair encGradeIn encFVec) encFVec := by
  have hIi : ComputableInPolyTime (fun y : GIn × FVec => (y.1.1, y.1.2.1))
      (encPair encGradeIn encFVec) encIL := gIn_Ii.comp (fst _ _)
  have hI : ComputableInPolyTime (fun y : GIn × FVec => y.1.1) (encPair encGradeIn encFVec)
      CohomTransInst.enc := gIn_I.comp (fst _ _)
  have hp := fp_polyTime hI
  have hD := fD_polyTime hI
  have hE := (gE_polyTime hmembPT).comp hIi
  have hA := (gA0_polyTime hmembPT).comp hIi
  have hS := (gS_polyTime hmembPT).comp hIi
  have hw : ComputableInPolyTime (fun y : GIn × FVec => y.2) (encPair encGradeIn encFVec)
      encFVec := snd _ _
  unfold gCoord coordV
  polytime

theorem αcols_polyTime : ComputableInPolyTime
    (fun y : GIn × EData => αcols memb y.1.1 y.1.2.1 y.2) (encPair encGradeIn encEData)
    (encList encFVec) := by
  have hIi : ComputableInPolyTime (fun y : GIn × EData => (y.1.1, y.1.2.1)) (encPair encGradeIn encEData) encIL :=
    gIn_Ii.comp (fst _ _)
  have hI : ComputableInPolyTime (fun y : GIn × EData => y.1.1) (encPair encGradeIn encEData) CohomTransInst.enc :=
    gIn_I.comp (fst _ _)
  have hS : ComputableInPolyTime (fun y : GIn × EData => gS memb y.1.1 y.1.2.1)
      (encPair encGradeIn encEData) encUnary :=
    (gS_polyTime hmembPT).comp (f := fun x : CohomTransInst × ℕ => gS memb x.1 x.2)
      (g := fun y : GIn × EData => (y.1.1, y.1.2.1)) hIi
  have hl : ComputableInPolyTime (fun y : GIn × EData => List.range (gS memb y.1.1 y.1.2.1)) (encPair encGradeIn encEData)
      (encList encUnary) := by polytime
  have hI2 : ComputableInPolyTime (fun z : (GIn × EData) × ℕ => z.1.1.1) (encPair (encPair encGradeIn encEData) encUnary) CohomTransInst.enc :=
    hI.comp (fst _ _)
  have hIi2 : ComputableInPolyTime (fun z : (GIn × EData) × ℕ => (z.1.1.1, z.1.1.2.1)) (encPair (encPair encGradeIn encEData) encUnary) encIL :=
    hIi.comp (fst _ _)
  have hp := fp_polyTime hI2
  have hD := fD_polyTime hI2
  have hdims := fdims_polyTime hI2
  have hsh := fshape_polyTime hI2
  have hE : ComputableInPolyTime (fun z : (GIn × EData) × ℕ => gE memb z.1.1.1 z.1.1.2.1) (encPair (encPair encGradeIn encEData) encUnary)
      (encList encFVec) := (gE_polyTime hmembPT).comp (f := fun x : CohomTransInst × ℕ =>
        gE memb x.1 x.2) (g := fun z : (GIn × EData) × ℕ => (z.1.1.1, z.1.1.2.1)) hIi2
  have hA : ComputableInPolyTime (fun z : (GIn × EData) × ℕ => gA0 memb z.1.1.1 z.1.1.2.1) (encPair (encPair encGradeIn encEData) encUnary)
      encUnary := (gA0_polyTime hmembPT).comp (f := fun x : CohomTransInst × ℕ =>
        gA0 memb x.1 x.2) (g := fun z : (GIn × EData) × ℕ => (z.1.1.1, z.1.1.2.1)) hIi2
  have he : ComputableInPolyTime (fun z : (GIn × EData) × ℕ => z.1.2) (encPair (encPair encGradeIn encEData) encUnary) encEData :=
    (snd _ _).comp (fst _ _)
  have hb : ComputableInPolyTime (fun z : (GIn × EData) × ℕ => z.2) (encPair (encPair encGradeIn encEData) encUnary) encUnary := snd _ _
  have hw : ComputableInPolyTime (fun z : (GIn × EData) × ℕ => matVecP z.1.1.1.base.p (gD z.1.1.1)
      (tensorMatP z.1.1.1.base.p (gD z.1.1.1) z.1.1.1.dims z.1.2.2.2.1 z.1.2.2.2.2.1
        (shapeT z.1.1.1.shape)) ((gE memb z.1.1.1 z.1.1.2.1).getD (gA0 memb z.1.1.1 z.1.1.2.1 + z.2)
          [])) (encPair (encPair encGradeIn encEData) encUnary) encFVec := by polytime
  have hC := (gCoord_polyTime hmembPT).comp (g := fun z : (GIn × EData) × ℕ => (z.1.1,
    matVecP z.1.1.1.base.p (gD z.1.1.1) (tensorMatP z.1.1.1.base.p (gD z.1.1.1) z.1.1.1.dims
      z.1.2.2.2.1 z.1.2.2.2.2.1 (shapeT z.1.1.1.shape))
      ((gE memb z.1.1.1 z.1.1.2.1).getD (gA0 memb z.1.1.1 z.1.1.2.1 + z.2) [])))
    ((fst _ _).fst'.prod hw)
  have h := mapWithInput (f := fun (y : GIn × EData) b => gCoord memb y.1.1 y.1.2.1
    (matVecP y.1.1.base.p (gD y.1.1) (tensorMatP y.1.1.base.p (gD y.1.1) y.1.1.dims y.2.2.2.1
      y.2.2.2.2.1 (shapeT y.1.1.shape)) ((gE memb y.1.1 y.1.2.1).getD
        (gA0 memb y.1.1 y.1.2.1 + b) []))) hl hC
  exact h

theorem αmat_polyTime : ComputableInPolyTime
    (fun y : GIn × EData => [αmat memb y.1.1 y.1.2.1 y.2]) (encPair encGradeIn encEData)
    (encList encFMat) := by
  have hIi : ComputableInPolyTime (fun y : GIn × EData => (y.1.1, y.1.2.1))
      (encPair encGradeIn encEData) encIL := gIn_Ii.comp (fst _ _)
  have hS : ComputableInPolyTime (fun y : GIn × EData => gS memb y.1.1 y.1.2.1)
      (encPair encGradeIn encEData) encUnary :=
    (gS_polyTime hmembPT).comp (f := fun x : CohomTransInst × ℕ => gS memb x.1 x.2)
      (g := fun y : GIn × EData => (y.1.1, y.1.2.1)) hIi
  have hT : ComputableInPolyTime (fun z : ℕ × List FVec =>
      (List.range z.1).map fun r => (List.range z.1).map fun b => [vel (z.2.getD b []) r])
      (encPair encUnary (encList encFVec)) encFMat := by polytime
  have h := hT.comp (g := fun y : GIn × EData => (gS memb y.1.1 y.1.2.1, αcols memb y.1.1 y.1.2.1 y.2))
    (hS.prod (αcols_polyTime hmembPT))
  exact cons' h (const [])

theorem gradeTwo_polyTime : ComputableInPolyTime
    (fun x : GIn => gradeTwo memb x.1 x.2.1 x.2.2.1 x.2.2.2) encGradeIn CohomTransInst.enc := by
  have hS : ComputableInPolyTime (fun x : GIn => gS memb x.1 x.2.1) encGradeIn encUnary :=
    (gS_polyTime hmembPT).comp (f := fun x : CohomTransInst × ℕ => gS memb x.1 x.2)
      (g := fun x : GIn => (x.1, x.2.1)) gIn_Ii
  have hp := fp_polyTime gIn_I
  have hq := fqgens_polyTime gIn_I
  have hdims : ComputableInPolyTime (fun x : GIn => [gS memb x.1 x.2.1]) encGradeIn
      (encList encUnary) := by polytime
  have hrho : ComputableInPolyTime (fun x : GIn =>
      (List.range x.1.base.qgens.length).map fun _ => [idMatP x.1.base.p (gS memb x.1 x.2.1)])
      encGradeIn (encList (encList encFMat)) := by polytime
  have hNB : ComputableInPolyTime (fun x : GIn =>
      (List.range (gS memb x.1 x.2.1)).map (unitV (gS memb x.1 x.2.1))) encGradeIn
      (encList encFVec) :=
    mapWithInput (f := fun (x : GIn) r => unitV (gS memb x.1 x.2.1) r) (by polytime)
      (unitV_polyTime.comp (g := fun z : GIn × ℕ => (gS memb z.1.1 z.1.2.1, z.2))
        ((hS.comp (fst _ _)).prod (snd _ _)))
  exact gradeJ_polyTime hmembPT (aJ := fun x e => [αmat memb x.1 x.2.1 e])
    (conv := fun x => gCoord memb x.1 x.2.1) hdims hrho (αmat_polyTime hmembPT)
    (fPB_polyTime gIn_I) hNB (gCoord_polyTime hmembPT)
    (cochZeroP_polyTime' hp hS (fL_polyTime gIn_I))

end Inst

end GroupIso.GroupIsoSec.CohomAlg3
