import GroupIso.Deg2.W10Shifts.UAlg
import GroupIso.Deg2.W9Forms.PolyTime
import GroupIso.Deg2.W6Cl.ShiftPolyTime

/-!
# The affine target of the `ℓ`-values in a characteristic-two branch: polynomial time

Certificates for the list algorithm of `W10Shifts/UAlg.lean`: every constructed matrix has
polynomially many entries in the unary dimensions `a b f` of the summands, the number of
summands, the length `dim` of the flattened model and the number of listed relations.
-/

namespace GroupIso.W10Shifts

open Turing.MultiTapeTM ComputableInPolyTime Deg2.Alg2.FpA GroupIso.Classical GroupIso.W5Cl
  GroupIso.W9Forms GroupIso.W6Cl GroupIso.GroupIsoSec.ModAlg

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

theorem condEnt_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × ℕ × ℕ => condEnt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat (encPair encUnary encUnary))))
    encFElt := by
  unfold condEnt
  polytime

theorem condMatL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat => condMatL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encFMat := by
  have := condEnt_polyTime
  unfold condMatL
  polytime

@[fun_prop]
theorem condF_polyTime' {S : γ → SumPres} {code : γ → ℕ}
    (hS : ComputableInPolyTime S enc SumPres.enc) (hc : ComputableInPolyTime code enc encUnary) :
    ComputableInPolyTime (fun x => condF (S x) (code x)) enc encFMat := by
  have ha := sp_a' hS
  have hb := sp_b' hS
  have hf := sp_form' hS
  have hab : ComputableInPolyTime (fun x => (S x).a * (S x).b) enc encUnary := unary_mul' ha hb
  have hM : ComputableInPolyTime (fun x => condMatL (S x).a (S x).b (code x) (S x).form) enc
      encFMat :=
    condMatL_polyTime.comp (g := fun x => ((S x).a, (S x).b, code x, (S x).form))
      (ha.prod (hb.prod (hc.prod hf)))
  exact FqLA.expandMat_polyTime (W9Forms.sp_fp' hS) (sp_poly' hS) hab hab hM

@[fun_prop]
theorem code1_polyTime' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => code1 (S x)) enc encUnary := by
  have := sp_a' hS
  have := sp_b' hS
  have := sp_kind' hS
  unfold code1
  polytime

@[fun_prop]
theorem code2_polyTime' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => code2 (S x)) enc encUnary := by
  have := sp_a' hS
  have := sp_b' hS
  have := sp_kind' hS
  unfold code2
  polytime

theorem padRow_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FVec => padRow x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFVec))) encFVec := by
  unfold padRow
  polytime

@[fun_prop]
theorem padRow_polyTime' {n off m : γ → ℕ} {row : γ → FVec}
    (hn : ComputableInPolyTime n enc encUnary) (ho : ComputableInPolyTime off enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hr : ComputableInPolyTime row enc encFVec) :
    ComputableInPolyTime (fun x => padRow (n x) (off x) (m x) (row x)) enc encFVec :=
  padRow_polyTime.comp (g := fun x => (n x, off x, m x, row x)) (hn.prod (ho.prod (hm.prod hr)))

theorem phiS_polyTime : ComputableInPolyTime (fun x : List SumPres × ℕ => phiS x.1 x.2)
    (encPair (encList SumPres.enc) encUnary) encFMat := by
  have hS : ComputableInPolyTime (fun x : List SumPres × ℕ => x.1.getD x.2 defS)
      (encPair (encList SumPres.enc) encUnary) SumPres.enc := by polytime
  have hsm : ComputableInPolyTime (fun x : List SumPres × ℕ => x.1)
      (encPair (encList SumPres.enc) encUnary) (encList SumPres.enc) := fst _ _
  have hj : ComputableInPolyTime (fun x : List SumPres × ℕ => x.2)
      (encPair (encList SumPres.enc) encUnary) encUnary := snd _ _
  have hdim := mdimS_polyTime' hsm
  have hoff := offM_polyTime' hsm hj
  have hm := mS_polyTime' hS
  have h1 := condF_polyTime' hS (code1_polyTime' hS)
  have h2 := condF_polyTime' hS (code2_polyTime' hS)
  have hf1 : ComputableInPolyTime (fun q : (List SumPres × ℕ) × FVec =>
      padRow (mdimS q.1.1) (offM q.1.1 q.1.2) (mS (q.1.1.getD q.1.2 defS)) q.2)
      (encPair (encPair (encList SumPres.enc) encUnary) encFVec) encFVec :=
    padRow_polyTime' (hdim.comp (fst _ _)) (hoff.comp (fst _ _)) (hm.comp (fst _ _)) (snd _ _)
  have hf2 : ComputableInPolyTime (fun q : (List SumPres × ℕ) × FVec =>
      padRow (mdimS q.1.1) (offM q.1.1 q.1.2 + mS (q.1.1.getD q.1.2 defS))
        (mS (q.1.1.getD q.1.2 defS)) q.2)
      (encPair (encPair (encList SumPres.enc) encUnary) encFVec) encFVec :=
    padRow_polyTime' (hdim.comp (fst _ _)) ((unary_add' hoff hm).comp (fst _ _))
      (hm.comp (fst _ _)) (snd _ _)
  have hA := mapWithInput (f := fun (x : List SumPres × ℕ) (row : FVec) =>
    padRow (mdimS x.1) (offM x.1 x.2) (mS (x.1.getD x.2 defS)) row) h1 hf1
  have hB := mapWithInput (f := fun (x : List SumPres × ℕ) (row : FVec) =>
    padRow (mdimS x.1) (offM x.1 x.2 + mS (x.1.getD x.2 defS)) (mS (x.1.getD x.2 defS)) row)
    h2 hf2
  unfold phiS
  exact (listAppend encFVec).comp (g := fun x : List SumPres × ℕ =>
    ((condF (x.1.getD x.2 defS) (code1 (x.1.getD x.2 defS))).map
        (fun row => padRow (mdimS x.1) (offM x.1 x.2) (mS (x.1.getD x.2 defS)) row),
      (condF (x.1.getD x.2 defS) (code2 (x.1.getD x.2 defS))).map
        (fun row => padRow (mdimS x.1) (offM x.1 x.2 + mS (x.1.getD x.2 defS))
          (mS (x.1.getD x.2 defS)) row))) (hA.prod hB)

theorem phiRows_polyTime : ComputableInPolyTime phiRows (encList SumPres.enc) encFMat := by
  unfold phiRows
  exact flatMapWithInput (by polytime) (phiS_polyTime.comp (g := fun x : List SumPres × ℕ =>
    (x.1, x.2)) (by polytime))

/-- The parameters `(p, summands, relations)`. -/
abbrev encPSR : ℕ × List SumPres × List FVec ↪ List Bool :=
  encPair encUnary (encPair (encList SumPres.enc) (encList encFVec))

theorem sysL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List SumPres × List FVec => sysL x.1 x.2.1 x.2.2) encPSR encFMat := by
  have hsm : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec => x.2.1) encPSR
      (encList SumPres.enc) := by polytime
  have hph := phiRows_polyTime.comp hsm
  have hdim := mdimS_polyTime' hsm
  unfold sysL
  polytime

theorem csL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List SumPres × List FVec => csL x.1 x.2.1 x.2.2) encPSR (encList encFVec) := by
  have hsm : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec => x.2.1) encPSR
      (encList SumPres.enc) := by polytime
  have hsys := sysL_polyTime
  have hdim := mdimS_polyTime' hsm
  have hp : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec => x.1) encPSR encUnary :=
    fst _ _
  have hrel : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec => x.2.2) encPSR
      (encList encFVec) := by polytime
  have hker : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec =>
      FpLA.kernel x.1 (sysL x.1 x.2.1 x.2.2).length x.2.2.length (sysL x.1 x.2.1 x.2.2)) encPSR
      (encList encFVec) :=
    W5Cl.kernel_polyTime' hp (by polytime) (by polytime) hsys
  unfold csL
  exact mapWithInput hker (combo_polyTime' (hp.comp (fst _ _)) (hdim.comp (fst _ _)) (snd _ _)
    (hrel.comp (fst _ _)))

theorem j00Row_polyTime' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => j00Row (S x)) enc encFVec := by
  have := sp_a' hS
  have := sp_b' hS
  have := sp_form' hS
  unfold j00Row
  polytime

@[fun_prop]
theorem j00L_polyTime' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => j00L (S x)) enc encFMat := by
  have h := j00Row_polyTime' hS
  exact FqLA.expandMat_polyTime (W9Forms.sp_fp' hS) (sp_poly' hS) (const 1)
    (unary_mul' (sp_a' hS) (sp_b' hS)) (by polytime :
      ComputableInPolyTime (fun x => [j00Row (S x)]) enc encFMat)

theorem psiS'_polyTime : ComputableInPolyTime
    (fun x : ℕ × List SumPres × ℕ => psiS' x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList SumPres.enc) encUnary)) encFMat := by
  have hS : ComputableInPolyTime (fun x : ℕ × List SumPres × ℕ => x.2.1.getD x.2.2 defS)
      (encPair encUnary (encPair (encList SumPres.enc) encUnary)) SumPres.enc := by polytime
  have hsm : ComputableInPolyTime (fun x : ℕ × List SumPres × ℕ => x.2.1)
      (encPair encUnary (encPair (encList SumPres.enc) encUnary)) (encList SumPres.enc) := by
    polytime
  have hj : ComputableInPolyTime (fun x : ℕ × List SumPres × ℕ => x.2.2)
      (encPair encUnary (encPair (encList SumPres.enc) encUnary)) encUnary := by polytime
  have hp : ComputableInPolyTime (fun x : ℕ × List SumPres × ℕ => x.1)
      (encPair encUnary (encPair (encList SumPres.enc) encUnary)) encUnary := fst _ _
  have hdim := mdimS_polyTime' hsm
  have hoff := offM_polyTime' hsm hj
  have hm := mS_polyTime' hS
  have hl := ellL_polyTime' hS
  have hj0 := j00L_polyTime' hS
  have hd := sp_deg' hS
  have h1 : ComputableInPolyTime (fun x : (ℕ × List SumPres × ℕ) × ℕ =>
      padRow (mdimS x.1.2.1) (offM x.1.2.1 x.1.2.2) (mS (x.1.2.1.getD x.1.2.2 defS))
        ((ellL (x.1.2.1.getD x.1.2.2 defS)).getD x.2 []))
      (encPair (encPair encUnary (encPair (encList SumPres.enc) encUnary)) encUnary) encFVec := by
    exact padRow_polyTime' (hdim.comp (fst _ _)) (hoff.comp (fst _ _)) (hm.comp (fst _ _))
      (listGetDWithInput (hl.comp (fst _ _)) (snd _ _) [])
  have h2 : ComputableInPolyTime (fun x : (ℕ × List SumPres × ℕ) × ℕ =>
      padRow (mdimS x.1.2.1) (offM x.1.2.1 x.1.2.2 + mS (x.1.2.1.getD x.1.2.2 defS))
        (mS (x.1.2.1.getD x.1.2.2 defS))
        ((j00L (x.1.2.1.getD x.1.2.2 defS)).getD x.2 []))
      (encPair (encPair encUnary (encPair (encList SumPres.enc) encUnary)) encUnary) encFVec := by
    exact padRow_polyTime' (hdim.comp (fst _ _)) ((unary_add' hoff hm).comp (fst _ _))
      (hm.comp (fst _ _)) (listGetDWithInput (hj0.comp (fst _ _)) (snd _ _) [])
  unfold psiS'
  exact mapWithInput (range.comp hd)
    (vecAddP_polyTime' (hp.comp (fst _ _)) (hdim.comp (fst _ _)) h1 h2)

theorem psiRows_polyTime : ComputableInPolyTime
    (fun x : ℕ × List SumPres => psiRows x.1 x.2)
    (encPair encUnary (encList SumPres.enc)) encFMat := by
  unfold psiRows
  exact flatMapWithInput (idx5_polyTime.comp (snd _ _))
    (psiS'_polyTime.comp (g := fun x : (ℕ × List SumPres) × ℕ => (x.1.1, x.1.2, x.2))
      (by polytime))

theorem usL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List SumPres × List FVec => usL x.1 x.2.1 x.2.2) encPSR (encList encFVec) := by
  have hsm : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec => x.2.1) encPSR
      (encList SumPres.enc) := by polytime
  have hp : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec => x.1) encPSR encUnary :=
    fst _ _
  have hdim := mdimS_polyTime' hsm
  have hps : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec => psiRows x.1 x.2.1)
      encPSR encFMat :=
    psiRows_polyTime.comp (g := fun x : ℕ × List SumPres × List FVec => (x.1, x.2.1))
      (hp.prod hsm)
  have hc := csL_polyTime
  unfold usL
  exact mapWithInput hc (mapWithInput (f := fun (x : (ℕ × List SumPres × List FVec) × FVec) row =>
      [dotP x.1.1 (mdimS x.1.2.1) row x.2]) (hps.comp (fst _ _))
    (by
      have := dotP_polyTime' (((fst _ _).comp (fst _ _)).comp (fst _ _))
        ((hdim.comp (fst _ _)).comp (fst _ _)) (snd _ _) ((snd _ _).comp (fst _ _))
        (enc := encPair (encPair encPSR encFVec) encFVec)
      polytime))

theorem pL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List SumPres × List FVec => pL x.1 x.2.1 x.2.2) encPSR (encList encFVec) := by
  have hsm : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec => x.2.1) encPSR
      (encList SumPres.enc) := by polytime
  have hp : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec => x.1) encPSR encUnary :=
    fst _ _
  have hu := usL_polyTime
  unfold pL
  exact W5Cl.kernel_polyTime' hp (by polytime) (mBL_polyTime.comp hsm) hu

end Compositional

/-- The answers of the form step. -/
abbrev encAnsF : (List FMat × List (List FMat) × ℕ × List FVec × FVec) ↪ List Bool :=
  encPair (encList encFMat) (encPair (encList (encList encFMat))
    (encPair encUnary (encPair (encList encFVec) encFVec)))

theorem projAns_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List FVec) × (List FMat × List (List FMat) × ℕ × List FVec × FVec) =>
      projAns x.1.1 x.1.2 x.2) (encPair (encPair encUnary (encList encFVec)) encAnsF)
    encAnsF := by
  unfold projAns
  have hp : ComputableInPolyTime (fun x : (ℕ × List FVec) ×
      (List FMat × List (List FMat) × ℕ × List FVec × FVec) => x.1.1)
      (encPair (encPair encUnary (encList encFVec)) encAnsF) encUnary := by polytime
  have hP : ComputableInPolyTime (fun x : (ℕ × List FVec) ×
      (List FMat × List (List FMat) × ℕ × List FVec × FVec) => x.1.2)
      (encPair (encPair encUnary (encList encFVec)) encAnsF) (encList encFVec) := by polytime
  have hmB : ComputableInPolyTime (fun x : (ℕ × List FVec) ×
      (List FMat × List (List FMat) × ℕ × List FVec × FVec) => x.2.2.2.1)
      (encPair (encPair encUnary (encList encFVec)) encAnsF) encUnary := by polytime
  have hes : ComputableInPolyTime (fun x : (ℕ × List FVec) ×
      (List FMat × List (List FMat) × ℕ × List FVec × FVec) => x.2.2.2.2.1)
      (encPair (encPair encUnary (encList encFVec)) encAnsF) (encList encFVec) := by polytime
  have ht : ComputableInPolyTime (fun x : (ℕ × List FVec) ×
      (List FMat × List (List FMat) × ℕ × List FVec × FVec) => x.2.2.2.2.2)
      (encPair (encPair encUnary (encList encFVec)) encAnsF) encFVec := by polytime
  have hlen : ComputableInPolyTime (fun x : (ℕ × List FVec) ×
      (List FMat × List (List FMat) × ℕ × List FVec × FVec) => x.1.2.length)
      (encPair (encPair encUnary (encList encFVec)) encAnsF) encUnary := by polytime
  refine (by polytime : ComputableInPolyTime (fun x : (ℕ × List FVec) ×
      (List FMat × List (List FMat) × ℕ × List FVec × FVec) => x.2.1) _ (encList encFMat)).prod
    ((by polytime : ComputableInPolyTime (fun x : (ℕ × List FVec) ×
      (List FMat × List (List FMat) × ℕ × List FVec × FVec) => x.2.2.1) _
        (encList (encList encFMat))).prod ((hlen).prod ?_))
  refine (mapWithInput hes (rectVecP_polyTime' (hp.comp (fst _ _))
    ((hlen).comp (fst _ _)) (hmB.comp (fst _ _)) (hP.comp (fst _ _))
    (snd _ _))).prod ?_
  exact rectVecP_polyTime' hp (hlen) hmB hP ht

theorem formsA_polyTime {alg : MTC.FormInst → MTC.MatCosetOut}
    (halg : ComputableInPolyTime alg MTC.FormInst.enc MTC.encMatCosetOut) :
    ComputableInPolyTime (formsA alg) encStepIn (encOption encAnsF) := by
  have hJ : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.1) encStepIn
      QTMTInst.enc := fst _ _
  have ho : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.2.1)
      encStepIn ReprRedOut.enc := by polytime
  have hp := Deg2.Cl.q_p' hJ
  have hsm := m_summands.comp (o_model.comp ho)
  have hrel : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec =>
      q.2.1.model.rel) encStepIn (encList encFVec) :=
    ((by polytime : ComputableInPolyTime (fun t : List SumPres × List FVec => t.2)
      (encPair (encList SumPres.enc) (encList QTMTInst.encFVec)) (encList encFVec)).comp
      (of_eq (f := fun M : ModelPres => (M.summands, M.rel)) fun _ => rfl)).comp (o_model.comp ho)
  have hpL : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec =>
      pL q.1.field.p q.2.1.model.summands q.2.1.model.rel) encStepIn (encList encFVec) :=
    pL_polyTime.comp (g := fun q : QTMTInst × ReprRedOut × FVec × FVec =>
      (q.1.field.p, q.2.1.model.summands, q.2.1.model.rel)) (hp.prod (hsm.prod hrel))
  unfold formsA
  exact optionMapWithInput (formsCore_polyTime halg)
    (projAns_polyTime.comp (g := fun x : (QTMTInst × ReprRedOut × FVec × FVec) ×
      (List FMat × List (List FMat) × ℕ × List FVec × FVec) =>
      ((x.1.1.field.p, pL x.1.1.field.p x.1.2.1.model.summands x.1.2.1.model.rel), x.2))
      (((hp.comp (fst _ _)).prod (hpL.comp (fst _ _))).prod (snd _ _)))

end GroupIso.W10Shifts
