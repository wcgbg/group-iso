import GroupIso.F1Prelim.TKDefs

/-!
# Removing translations of a linear kernel: polynomial time

`transport:translation-kernel`. `tkAlg_polyTime`: the algorithm `tkAlg` is
polynomial-time for polynomial-time membership and normal closure algorithms. Every step is
linear algebra over `F_p` (`p` in unary), products of listed permutations, the evaluation of
straight-line programs on listed data, and one call of `struct:additive-kernel`.
-/

namespace GroupIso.F1Prelim

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.W4DMisc GroupIso.GroupIsoSec
  GroupIso.GroupIsoSec.AddKer GroupIso.GroupIsoSec.SmallSubsetAlg Turing.MultiTapeTM
  ComputableInPolyTime

/-! ### Field projections -/

theorem tk_tuple_polyTime : ComputableInPolyTime TKInst.equivTuple TKInst.enc TKInst.encT :=
  ComputableInPolyTime.of_eq fun _ => by rw [TKInst.enc, encOfEquiv_apply]

section Fields

theorem tk_m : ComputableInPolyTime (fun I : TKInst => I.m) TKInst.enc encUnary :=
  (fst _ _).comp tk_tuple_polyTime
theorem tk_gens : ComputableInPolyTime (fun I : TKInst => I.gens) TKInst.enc encPermLs :=
  (snd _ _).fst'.comp tk_tuple_polyTime
theorem tk_p : ComputableInPolyTime (fun I : TKInst => I.p) TKInst.enc encUnary :=
  (snd _ _).snd'.fst'.comp tk_tuple_polyTime
theorem tk_d : ComputableInPolyTime (fun I : TKInst => I.d) TKInst.enc encUnary :=
  (snd _ _).snd'.snd'.fst'.comp tk_tuple_polyTime
theorem tk_act : ComputableInPolyTime (fun I : TKInst => I.act) TKInst.enc (encList encAData) :=
  (snd _ _).snd'.snd'.snd'.fst'.comp tk_tuple_polyTime
theorem tk_mJ : ComputableInPolyTime (fun I : TKInst => I.mJ) TKInst.enc encUnary :=
  (snd _ _).snd'.snd'.snd'.snd'.fst'.comp tk_tuple_polyTime
theorem tk_jgens : ComputableInPolyTime (fun I : TKInst => I.jgens) TKInst.enc encPermLs :=
  (snd _ _).snd'.snd'.snd'.snd'.snd'.snd'.fst'.comp tk_tuple_polyTime
theorem tk_lifts : ComputableInPolyTime (fun I : TKInst => I.lifts) TKInst.enc encPermLs :=
  (snd _ _).snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'.comp tk_tuple_polyTime
theorem tk_kgens : ComputableInPolyTime (fun I : TKInst => I.kgens) TKInst.enc encPermLs :=
  (snd _ _).snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'.comp tk_tuple_polyTime
theorem tk_y : ComputableInPolyTime (fun I : TKInst => I.y) TKInst.enc encFVec :=
  (snd _ _).snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'.comp tk_tuple_polyTime
theorem tk_qout : ComputableInPolyTime (fun I : TKInst => I.qout) TKInst.enc QTMTInst.encOut :=
  (snd _ _).snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.comp tk_tuple_polyTime

end Fields

theorem gGrp_polyTime : ComputableInPolyTime gGrp TKInst.enc PermGrp.enc :=
  (tk_m.prod tk_gens).of_enc_eq fun _ => by rw [PermGrp.enc, encOfEquiv_apply]; rfl

theorem jGrp_polyTime : ComputableInPolyTime jGrp TKInst.enc PermGrp.enc :=
  (tk_mJ.prod tk_jgens).of_enc_eq fun _ => by rw [PermGrp.enc, encOfEquiv_apply]; rfl

/-! ### Permutations along straight-line programs -/

theorem permEval_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List (List ℕ)) × SLP => permEval x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encPermLs) SLP.enc) encPermLs := by
  have hone : ComputableInPolyTime (fun m : ℕ => List.range m) encUnary encPermL := by polytime
  have h := GroupIso.GroupIsoSec.CohomAlg2.slpEval_polyTime (encP := encUnary) (encB := encPermL)
    (one := fun m : ℕ => List.range m) (mul := mulN) (inv := invN) hone mulN_polyTime
    invN_polyTime (bound := fun m => m * (2 * m + 1)) ?_
    (fun m => length_encList_small (small_range m))
    (fun m a b => length_encList_small (small_normL m _))
    (fun m a => length_encList_small (small_normL m _))
  · exact h
  · have hle : ∀ m : ℕ, m ≤ (encUnary m).length := fun m => by simp
    have P := PolyBounded.mono PolyBounded.self hle
    exact P.mul (((PolyBounded.const 2).mul P).add (PolyBounded.const 1))

/-! ### The pieces -/

variable {memb : PermGrp × List ℕ → Option SLP} {nc : PermGrp × List (List ℕ) → ElemsOut}
  (hmembP : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
  (hncP : ComputableInPolyTime nc (encPair PermGrp.enc encPermLs) encElemsOut)

/-- The pair encoding of an instance and a listed permutation. -/
noncomputable abbrev encIL : TKInst × List ℕ ↪ List Bool := encPair TKInst.enc encPermL

include hmembP in
theorem memSLP_polyTime : ComputableInPolyTime (fun q : PermGrp × List ℕ => memSLP memb q.1 q.2)
    (encPair PermGrp.enc encPermL) SLP.enc :=
  optionGetDWithInput hmembP (const _)

include hmembP in
theorem elemData_polyTime : ComputableInPolyTime
    (fun q : TKInst × List ℕ => elemData memb q.1 q.2) encIL encAData := by
  have hI : ComputableInPolyTime (fun q : TKInst × List ℕ => q.1) encIL TKInst.enc := fst _ _
  have hpd : ComputableInPolyTime (fun q : TKInst × List ℕ => ((q.1.p, q.1.d) : APar)) encIL
      encAPar := (tk_p.comp hI).prod (tk_d.comp hI)
  have hslp : ComputableInPolyTime (fun q : TKInst × List ℕ => memSLP memb (gGrp q.1) q.2)
      encIL SLP.enc :=
    (memSLP_polyTime hmembP).comp (g := fun q : TKInst × List ℕ => (gGrp q.1, q.2))
      ((gGrp_polyTime.comp hI).prod (snd _ _))
  have haff : ComputableInPolyTime (fun q : TKInst × List ℕ =>
      affEval (q.1.p, q.1.d) q.1.act (memSLP memb (gGrp q.1) q.2)) encIL (encList encAData) :=
    affEval_polyTime.comp (g := fun q : TKInst × List ℕ =>
      ((((q.1.p, q.1.d) : APar), q.1.act), memSLP memb (gGrp q.1) q.2))
      ((hpd.prod (tk_act.comp hI)).prod hslp)
  exact listHeadDWithInput haff (affOne_polyTime.comp hpd)

include hmembP in
theorem cOf_polyTime : ComputableInPolyTime (fun q : TKInst × List ℕ => cOf memb q.1 q.2) encIL
    encFVec := by
  have hI : ComputableInPolyTime (fun q : TKInst × List ℕ => q.1) encIL TKInst.enc := fst _ _
  exact FpA.normVecP_polyTime' (tk_p.comp hI) (tk_d.comp hI)
    ((fst _ _).comp (elemData_polyTime hmembP))

include hmembP in
theorem kerInst_polyTime : ComputableInPolyTime (kerInst memb) TKInst.enc AddKerInst.enc := by
  have hmap : ComputableInPolyTime (fun I : TKInst => I.kgens.map fun σ => cOf memb I σ)
      TKInst.enc (encList encFVec) :=
    mapWith (f := fun q : TKInst × List ℕ => cOf memb q.1 q.2) (cOf_polyTime hmembP) id' tk_kgens
  exact (tk_m.prod (tk_kgens.prod (tk_p.prod (tk_d.prod hmap)))).of_enc_eq fun _ => by
    rw [AddKerInst.enc, encOfEquiv_apply]; rfl

include hmembP in
theorem liftJ_polyTime : ComputableInPolyTime (fun q : TKInst × List ℕ => liftJ memb q.1 q.2)
    encIL encPermL := by
  have hI : ComputableInPolyTime (fun q : TKInst × List ℕ => q.1) encIL TKInst.enc := fst _ _
  have hslp : ComputableInPolyTime (fun q : TKInst × List ℕ => memSLP memb (jGrp q.1) q.2)
      encIL SLP.enc :=
    (memSLP_polyTime hmembP).comp (g := fun q : TKInst × List ℕ => (jGrp q.1, q.2))
      ((jGrp_polyTime.comp hI).prod (snd _ _))
  have hev : ComputableInPolyTime (fun q : TKInst × List ℕ =>
      permEval q.1.m q.1.lifts (memSLP memb (jGrp q.1) q.2)) encIL encPermLs :=
    permEval_polyTime.comp (g := fun q : TKInst × List ℕ =>
      ((q.1.m, q.1.lifts), memSLP memb (jGrp q.1) q.2))
      (((tk_m.comp hI).prod (tk_lifts.comp hI)).prod hslp)
  have hr : ComputableInPolyTime (fun q : TKInst × List ℕ => List.range q.1.m) encIL encPermL :=
    range.comp' (tk_m.comp hI)
  exact listHeadDWithInput hev hr

/-- The parameters `(ao, I)` of the corrections. -/
noncomputable abbrev encAI : AddKerInst.Out × TKInst ↪ List Bool := encPair AddKerInst.encOut TKInst.enc

theorem corr_polyTime : ComputableInPolyTime
    (fun q : (AddKerInst.Out × TKInst) × FVec => corr q.1.1 q.1.2 q.2)
    (encPair encAI encFVec) encPermL := by
  have hI : ComputableInPolyTime (fun q : (AddKerInst.Out × TKInst) × FVec => q.1.2)
      (encPair encAI encFVec) TKInst.enc := (fst _ _).snd'
  have hao : ComputableInPolyTime (fun q : (AddKerInst.Out × TKInst) × FVec => q.1.1)
      (encPair encAI encFVec) AddKerInst.encOut := (fst _ _).fst'
  exact wordN_polyTime' (tk_m.comp hI) (hao.snd'.fst')
    (coefK_polyTime' (tk_p.comp hI) (tk_d.comp hI) hao.fst' (snd _ _))

include hmembP in
theorem fixS_polyTime : ComputableInPolyTime
    (fun q : (AddKerInst.Out × TKInst) × List ℕ => fixS memb q.1.1 q.1.2 q.2)
    (encPair encAI encPermL) encPermL := by
  have hI : ComputableInPolyTime (fun q : (AddKerInst.Out × TKInst) × List ℕ => q.1.2)
      (encPair encAI encPermL) TKInst.enc := (fst _ _).snd'
  have hl : ComputableInPolyTime (fun q : (AddKerInst.Out × TKInst) × List ℕ =>
      liftJ memb q.1.2 q.2) (encPair encAI encPermL) encPermL :=
    (liftJ_polyTime hmembP).comp (g := fun q : (AddKerInst.Out × TKInst) × List ℕ => (q.1.2, q.2))
      (hI.prod (snd _ _))
  have hc : ComputableInPolyTime (fun q : (AddKerInst.Out × TKInst) × List ℕ =>
      cOf memb q.1.2 (liftJ memb q.1.2 q.2)) (encPair encAI encPermL) encFVec :=
    (cOf_polyTime hmembP).comp (g := fun q : (AddKerInst.Out × TKInst) × List ℕ =>
      (q.1.2, liftJ memb q.1.2 q.2)) (hI.prod hl)
  have hz : ComputableInPolyTime (fun q : (AddKerInst.Out × TKInst) × List ℕ =>
      FpA.vecNegP q.1.2.p q.1.2.d (cOf memb q.1.2 (liftJ memb q.1.2 q.2)))
      (encPair encAI encPermL) encFVec :=
    FpA.vecNegP_polyTime' (tk_p.comp hI) (tk_d.comp hI) hc
  have hcorr : ComputableInPolyTime (fun q : (AddKerInst.Out × TKInst) × List ℕ =>
      corr q.1.1 q.1.2 (FpA.vecNegP q.1.2.p q.1.2.d (cOf memb q.1.2 (liftJ memb q.1.2 q.2))))
      (encPair encAI encPermL) encPermL :=
    corr_polyTime.comp (g := fun q : (AddKerInst.Out × TKInst) × List ℕ =>
      (q.1, FpA.vecNegP q.1.2.p q.1.2.d (cOf memb q.1.2 (liftJ memb q.1.2 q.2))))
      ((fst _ _).prod hz)
  exact mulN_polyTime' (tk_m.comp hI) hcorr hl

include hmembP in
theorem fixW_polyTime : ComputableInPolyTime
    (fun q : (AddKerInst.Out × TKInst) × List ℕ => fixW memb q.1.1 q.1.2 q.2)
    (encPair encAI encPermL) encPermL := by
  have hI : ComputableInPolyTime (fun q : (AddKerInst.Out × TKInst) × List ℕ => q.1.2)
      (encPair encAI encPermL) TKInst.enc := (fst _ _).snd'
  have hl : ComputableInPolyTime (fun q : (AddKerInst.Out × TKInst) × List ℕ =>
      liftJ memb q.1.2 q.2) (encPair encAI encPermL) encPermL :=
    (liftJ_polyTime hmembP).comp (g := fun q : (AddKerInst.Out × TKInst) × List ℕ => (q.1.2, q.2))
      (hI.prod (snd _ _))
  have hc : ComputableInPolyTime (fun q : (AddKerInst.Out × TKInst) × List ℕ =>
      cOf memb q.1.2 (liftJ memb q.1.2 q.2)) (encPair encAI encPermL) encFVec :=
    (cOf_polyTime hmembP).comp (g := fun q : (AddKerInst.Out × TKInst) × List ℕ =>
      (q.1.2, liftJ memb q.1.2 q.2)) (hI.prod hl)
  have hz : ComputableInPolyTime (fun q : (AddKerInst.Out × TKInst) × List ℕ =>
      FpA.vecAddP q.1.2.p q.1.2.d q.1.2.y
        (FpA.vecNegP q.1.2.p q.1.2.d (cOf memb q.1.2 (liftJ memb q.1.2 q.2))))
      (encPair encAI encPermL) encFVec :=
    FpA.vecAddP_polyTime' (tk_p.comp hI) (tk_d.comp hI) (tk_y.comp hI)
      (FpA.vecNegP_polyTime' (tk_p.comp hI) (tk_d.comp hI) hc)
  have hcorr := corr_polyTime.comp (g := fun q : (AddKerInst.Out × TKInst) × List ℕ =>
      (q.1, FpA.vecAddP q.1.2.p q.1.2.d q.1.2.y
        (FpA.vecNegP q.1.2.p q.1.2.d (cOf memb q.1.2 (liftJ memb q.1.2 q.2)))))
      ((fst _ _).prod hz)
  exact mulN_polyTime' (tk_m.comp hI) hcorr hl

include hmembP hncP in
/-- **The algorithm of `transport:translation-kernel` is polynomial-time.** -/
theorem tkAlg_polyTime : ComputableInPolyTime (tkAlg memb nc) TKInst.enc QTMTInst.encOut := by
  have hao : ComputableInPolyTime (fun I : TKInst => addKerAlg nc (kerInst memb I)) TKInst.enc
      AddKerInst.encOut := (addKerAlg_polyTime hncP).comp (kerInst_polyTime hmembP)
  let encIA := encPair TKInst.enc (encPair encPermL encPermLs)
  have hI : ComputableInPolyTime (fun p : TKInst × (List ℕ × List (List ℕ)) => p.1) encIA
      TKInst.enc := fst _ _
  have hpar : ComputableInPolyTime (fun p : TKInst × (List ℕ × List (List ℕ)) =>
      (addKerAlg nc (kerInst memb p.1), p.1)) encIA encAI := (hao.comp hI).prod hI
  have hw : ComputableInPolyTime (fun p : TKInst × (List ℕ × List (List ℕ)) =>
      fixW memb (addKerAlg nc (kerInst memb p.1)) p.1 p.2.1) encIA encPermL :=
    (fixW_polyTime hmembP).comp (g := fun p : TKInst × (List ℕ × List (List ℕ)) =>
      ((addKerAlg nc (kerInst memb p.1), p.1), p.2.1)) (hpar.prod (snd _ _).fst')
  have hs := mapWith (encP := encAI) (encA := encPermL) (encB := encPermL)
    (f := fun q : (AddKerInst.Out × TKInst) × List ℕ => fixS memb q.1.1 q.1.2 q.2)
    (par := fun p : TKInst × (List ℕ × List (List ℕ)) => (addKerAlg nc (kerInst memb p.1), p.1))
    (list := fun p : TKInst × (List ℕ × List (List ℕ)) => p.2.2)
    (fixS_polyTime hmembP) hpar (snd _ _).snd'
  have hk : ComputableInPolyTime (fun p : TKInst × (List ℕ × List (List ℕ)) =>
      (addKerAlg nc (kerInst memb p.1)).2.2) encIA encPermLs := (hao.comp hI).snd'.snd'
  have hf := hw.prod (listAppend' hs hk)
  exact optionMapWithInput tk_qout hf


end GroupIso.F1Prelim
