import GroupIso.Deg2.W9Forms.Alg
import GroupIso.Deg2.W5Cl.FixedPolyTime
import GroupIso.Algo.FqLinAlg.PolyTime

/-!
# The form equations of one characteristic-two branch: polynomial time

Certificates for the list algorithm of `W9Forms/Alg.lean`, following `W5Cl/FixedPolyTime.lean`:
every constructed matrix has polynomially many entries in the dimensions `w = 2 Σ_i d_i + 1` and
`a b f`, which are unary in the input.
-/

namespace GroupIso.W9Forms

open Turing.MultiTapeTM ComputableInPolyTime Deg2.Alg2.FpA GroupIso.Classical GroupIso.W5Cl

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

/-! ### Summands -/

@[fun_prop] theorem sp_kind' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => (S x).kind) enc encUnary :=
  ((by polytime : ComputableInPolyTime (fun t : SumPres.Tuple => t.2.2.2.2.2.2.2.1)
    SumPres.encTup encUnary).comp sumPres_tup).comp hS
@[fun_prop] theorem sp_form' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => (S x).form) enc encFMat :=
  ((by polytime : ComputableInPolyTime (fun t : SumPres.Tuple => t.2.2.2.2.2.2.2.2)
    SumPres.encTup encFMat).comp sumPres_tup).comp hS
@[fun_prop] theorem sp_fp' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => (S x).field.p) enc encUnary :=
  ((by polytime : ComputableInPolyTime (fun t : SumPres.Tuple => t.1.1)
    SumPres.encTup encUnary).comp sumPres_tup).comp hS
@[fun_prop] theorem sp_poly' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => (S x).field.poly) enc (encList encUnary) :=
  ((by polytime : ComputableInPolyTime (fun t : SumPres.Tuple => t.1.2)
    SumPres.encTup (encList encUnary)).comp sumPres_tup).comp hS

/-! ### Small helpers -/

theorem eqInd_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => eqInd x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  unfold eqInd; polytime

@[fun_prop]
theorem eqInd_polyTime' {c d v : γ → ℕ} (hc : ComputableInPolyTime c enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a => eqInd (c a) (d a) (v a)) enc encUnary :=
  eqInd_polyTime.comp (g := fun a => (c a, d a, v a)) (hc.prod (hd.prod hv))

theorem neqInd_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => neqInd x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  unfold neqInd; polytime

@[fun_prop]
theorem neqInd_polyTime' {c d v : γ → ℕ} (hc : ComputableInPolyTime c enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a => neqInd (c a) (d a) (v a)) enc encUnary :=
  neqInd_polyTime.comp (g := fun a => (c a, d a, v a)) (hc.prod (hd.prod hv))

theorem qSwap_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => qSwap x.1 x.2)
    (encPair encUnary encUnary) encUnary := by
  unfold qSwap; polytime

@[fun_prop]
theorem qSwap_polyTime' {w r : γ → ℕ} (hw : ComputableInPolyTime w enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => qSwap (w a) (r a)) enc encUnary :=
  qSwap_polyTime.comp (g := fun a => (w a, r a)) (hw.prod hr)

theorem trI_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => trI x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  unfold trI; polytime

@[fun_prop]
theorem trI_polyTime' {b f m : γ → ℕ} (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun a => trI (b a) (f a) (m a)) enc encUnary :=
  trI_polyTime.comp (g := fun a => (b a, f a, m a)) (hb.prod (hf.prod hm))

theorem colTr_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => colTr x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  unfold colTr; polytime

@[fun_prop]
theorem colTr_polyTime' {w m r : γ → ℕ} (hw : ComputableInPolyTime w enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => colTr (w a) (m a) (r a)) enc encUnary :=
  colTr_polyTime.comp (g := fun a => (w a, m a, r a)) (hw.prod (hm.prod hr))

theorem colSrc_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ => colSrc x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by
  unfold colSrc; polytime

@[fun_prop]
theorem colSrc_polyTime' {m b f r : γ → ℕ} (hm : ComputableInPolyTime m enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hf : ComputableInPolyTime f enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => colSrc (m a) (b a) (f a) (r a)) enc encUnary :=
  colSrc_polyTime.comp (g := fun a => (m a, b a, f a, r a)) (hm.prod (hb.prod (hf.prod hr)))

/-! ### The quadratic forms preserved by the generators -/

theorem sysQEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat) × ℕ × ℕ => sysQEnt x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encList encFMat))) (encPair encUnary encUnary))
    encUnary := by
  unfold sysQEnt; polytime

@[fun_prop]
theorem sysQEnt_polyTime' {p w : γ → ℕ} {gams : γ → List FMat} {r c : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hg : ComputableInPolyTime gams enc (encList encFMat))
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => sysQEnt (p a) (w a) (gams a) (r a) (c a)) enc encUnary :=
  sysQEnt_polyTime.comp (g := fun a => ((p a, w a, gams a), r a, c a))
    ((hp.prod (hw.prod hg)).prod (hr.prod hc))

theorem invQuad_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat => invQuad x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFMat))) (encList encFMat) := by
  unfold invQuad sysQ; polytime

/-! ### Transposition-compatible equivariant maps -/

theorem sysTrEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ => sysTrEnt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1
      x.1.2.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      (encPair encUnary encUnary)) encUnary := by
  unfold sysTrEnt; polytime

@[fun_prop]
theorem sysTrEnt_polyTime' {p w m b f r c : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => sysTrEnt (p a) (w a) (m a) (b a) (f a) (r a) (c a)) enc
      encUnary :=
  sysTrEnt_polyTime.comp (g := fun a => ((p a, w a, m a, b a, f a), r a, c a))
    ((hp.prod (hw.prod (hm.prod (hb.prod hf)))).prod (hr.prod hc))

theorem homKerT_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × List FMat × List FMat =>
      homKerT x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      (encPair (encList encFMat) (encList encFMat))) (encList encFVec) := by
  have h1 : ComputableInPolyTime
      (fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × List FMat × List FMat =>
        sysHom x.1.1 x.1.2.1 x.1.2.2.1 x.2.1 x.2.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
        (encPair (encList encFMat) (encList encFMat))) encFMat := by
    unfold sysHom; polytime
  have h2 : ComputableInPolyTime
      (fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × List FMat × List FMat =>
        sysTr x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
        (encPair (encList encFMat) (encList encFMat))) encFMat := by
    unfold sysTr; polytime
  unfold homKerT
  polytime

@[fun_prop]
theorem homKerT_polyTime' {p w m b f : γ → ℕ} {gams racts : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime gams enc (encList encFMat))
    (hR : ComputableInPolyTime racts enc (encList encFMat)) :
    ComputableInPolyTime (fun a => homKerT (p a) (w a) (m a) (b a) (f a) (gams a) (racts a)) enc
      (encList encFVec) :=
  homKerT_polyTime.comp (g := fun a => ((p a, w a, m a, b a, f a), gams a, racts a))
    ((hp.prod (hw.prod (hm.prod (hb.prod hf)))).prod (hg.prod hR))

/-! ### The data -/

theorem isQ_polyTime' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun a => isQ (S a)) enc encBool := by
  have := sp_kind' hS
  unfold isQ; polytime

theorem mS_polyTime' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun a => mS (S a)) enc encUnary := by
  have := sp_a' hS
  have := sp_b' hS
  have := sp_deg' hS
  unfold mS; polytime

theorem exactS_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
      exactS x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1.1 x.2.1.2 x.2.2)
    encDataIn (encList (encPair encFMat encFMat)) := by
  have hS : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
        x.1.2.2.2.getD x.2.2 defS) encDataIn SumPres.enc := by polytime
  have hp : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.1.1)
      encDataIn encUnary := by polytime
  have hd : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.1.2.1)
      encDataIn (encList encUnary) := by polytime
  have hr : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.1.2.2.1)
      encDataIn (encList (encList encFMat)) := by polytime
  have hsm : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.1.2.2.2)
      encDataIn (encList SumPres.enc) := by polytime
  have hj : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.2.2)
      encDataIn encUnary := by polytime
  have hx : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.2.1.1)
      encDataIn encFVec := by polytime
  have hz : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.2.1.2)
      encDataIn encFVec := by polytime
  have hm := mS_polyTime' hS
  have hw := wN_polyTime' hd
  have hgam : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
        x.1.2.2.1.map (gamL x.1.1 x.1.2.1)) encDataIn (encList encFMat) :=
    mapWithInput hr (gamL_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _)) (snd _ _))
  have hract : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
        x.1.2.2.1.map (ractL x.1.1 (x.1.2.2.2.getD x.2.2 defS))) encDataIn (encList encFMat) :=
    mapWithInput hr (ractL_polyTime' (hp.comp (fst _ _)) (hS.comp (fst _ _)) (snd _ _))
  have hker := homKer_polyTime' hp hw hm hgam hract
  have ho := offM_polyTime' hsm hj
  have hq := isQ_polyTime' hS
  have h1 : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
        (homKer x.1.1 (wN x.1.2.1) (mS (x.1.2.2.2.getD x.2.2 defS)) (x.1.2.2.1.map (gamL x.1.1
            x.1.2.1))
          (x.1.2.2.1.map (ractL x.1.1 (x.1.2.2.2.getD x.2.2 defS)))).map
          (dataPair x.1.1 (wN x.1.2.1) (mS (x.1.2.2.2.getD x.2.2 defS)) (offM x.1.2.2.2 x.2.2)
            x.2.1.1 x.2.1.2)) encDataIn (encList (encPair encFMat encFMat)) :=
    mapWithInput hker (dataPair_polyTime' (hp.comp (fst _ _)) (hw.comp (fst _ _))
      (hm.comp (fst _ _)) (ho.comp (fst _ _)) (hx.comp (fst _ _)) (hz.comp (fst _ _)) (snd _ _))
  have h2 : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
        (homKer x.1.1 (wN x.1.2.1) (mS (x.1.2.2.2.getD x.2.2 defS)) (x.1.2.2.1.map (gamL x.1.1
            x.1.2.1))
          (x.1.2.2.1.map (ractL x.1.1 (x.1.2.2.2.getD x.2.2 defS)))).map
          (dataPair x.1.1 (wN x.1.2.1) (mS (x.1.2.2.2.getD x.2.2 defS))
            (offM x.1.2.2.2 x.2.2 + mS (x.1.2.2.2.getD x.2.2 defS)) x.2.1.1 x.2.1.2)) encDataIn
        (encList (encPair encFMat encFMat)) :=
    mapWithInput hker (dataPair_polyTime' (hp.comp (fst _ _)) (hw.comp (fst _ _))
      (hm.comp (fst _ _)) ((unary_add' ho hm).comp (fst _ _)) (hx.comp (fst _ _))
      (hz.comp (fst _ _)) (snd _ _))
  unfold exactS
  polytime

theorem quadS_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
      quadS x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1.1 x.2.1.2 x.2.2)
    encDataIn (encList (encPair encFMat encFMat)) := by
  have hS : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
        x.1.2.2.2.getD x.2.2 defS) encDataIn SumPres.enc := by polytime
  have hp : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.1.1)
      encDataIn encUnary := by polytime
  have hd : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.1.2.1)
      encDataIn (encList encUnary) := by polytime
  have hr : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.1.2.2.1)
      encDataIn (encList (encList encFMat)) := by polytime
  have hsm : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.1.2.2.2)
      encDataIn (encList SumPres.enc) := by polytime
  have hj : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.2.2)
      encDataIn encUnary := by polytime
  have hx : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.2.1.1)
      encDataIn encFVec := by polytime
  have hz : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.2.1.2)
      encDataIn encFVec := by polytime
  have hm := mS_polyTime' hS
  have hw := wN_polyTime' hd
  have hgam : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
        x.1.2.2.1.map (gamL x.1.1 x.1.2.1)) encDataIn (encList encFMat) :=
    mapWithInput hr (gamL_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _)) (snd _ _))
  have hract : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
        x.1.2.2.1.map (ractL x.1.1 (x.1.2.2.2.getD x.2.2 defS))) encDataIn (encList encFMat) :=
    mapWithInput hr (ractL_polyTime' (hp.comp (fst _ _)) (hS.comp (fst _ _)) (snd _ _))
  have hker := homKerT_polyTime' hp hw hm (sp_b' hS) (sp_deg' hS) hgam hract
  have ho := offM_polyTime' hsm hj
  have hq := isQ_polyTime' hS
  have h1 : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
        (homKerT x.1.1 (wN x.1.2.1) (mS (x.1.2.2.2.getD x.2.2 defS)) (x.1.2.2.2.getD x.2.2 defS).b
          (degL (x.1.2.2.2.getD x.2.2 defS)) (x.1.2.2.1.map (gamL x.1.1 x.1.2.1))
          (x.1.2.2.1.map (ractL x.1.1 (x.1.2.2.2.getD x.2.2 defS)))).map
          (dataPair x.1.1 (wN x.1.2.1) (mS (x.1.2.2.2.getD x.2.2 defS)) (offM x.1.2.2.2 x.2.2)
            x.2.1.1 x.2.1.2)) encDataIn (encList (encPair encFMat encFMat)) :=
    mapWithInput hker (dataPair_polyTime' (hp.comp (fst _ _)) (hw.comp (fst _ _))
      (hm.comp (fst _ _)) (ho.comp (fst _ _)) (hx.comp (fst _ _)) (hz.comp (fst _ _)) (snd _ _))
  unfold quadS
  polytime

/-! ### The additive data -/

theorem rectVecP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × FVec => rectVecP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat encFVec))))
    encFVec := by
  unfold rectVecP; polytime

@[fun_prop]
theorem rectVecP_polyTime' {p r c : γ → ℕ} {A : γ → FMat} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun a => rectVecP (p a) (r a) (c a) (A a) (v a)) enc encFVec :=
  rectVecP_polyTime.comp (g := fun a => (p a, r a, c a, A a, v a))
    (hp.prod (hr.prod (hc.prod (hA.prod hv))))

theorem ellRow_polyTime' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun a => ellRow (S a)) enc encFVec := by
  have := sp_a' hS
  have := sp_form' hS
  unfold ellRow; polytime

theorem ellL_polyTime' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun a => ellL (S a)) enc encFMat := by
  have h := FqLA.expandMat_polyTime (sp_fp' hS) (sp_poly' hS) (const 1)
    (unary_mul' (sp_a' hS) (sp_a' hS)) (by
      have := ellRow_polyTime' hS
      polytime : ComputableInPolyTime (fun a => [ellRow (S a)]) enc encFMat)
  exact h

theorem idx5_polyTime : ComputableInPolyTime idx5 (encList SumPres.enc) (encList encUnary) := by
  have hS : ComputableInPolyTime (fun x : List SumPres × ℕ => x.1.getD x.2 defS)
      (encPair (encList SumPres.enc) encUnary) SumPres.enc := by polytime
  have := sp_kind' hS
  unfold idx5
  exact filterWithInput (by polytime) (by polytime)

theorem mBL_polyTime : ComputableInPolyTime mBL (encList SumPres.enc) encUnary := by
  have hS : ComputableInPolyTime (fun x : List SumPres × ℕ => x.1.getD x.2 defS)
      (encPair (encList SumPres.enc) encUnary) SumPres.enc := by polytime
  have := sp_deg' hS
  have := idx5_polyTime
  unfold mBL
  exact sumN_polyTime' (mapWithInput this (by polytime))

end Compositional

/-! ### The answer -/

/-- The parameters of `deltaJ` and `tJ`. -/
abbrev encDJ : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ ↪ List Bool :=
  encPair (encPair (encPair encUnary (encPair (encList SumPres.enc) (encPair encFVec encFVec)))
    (encList encFMat)) encUnary

theorem deltaJ_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ =>
      deltaJ q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.2 q.2) encDJ encFVec := by
  have hS : ComputableInPolyTime (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ =>
      q.1.1.2.1.getD q.2 defS) encDJ SumPres.enc := by polytime
  have hm := mS_polyTime' hS
  have hl := ellL_polyTime' hS
  have hd := sp_deg' hS
  have hsm : ComputableInPolyTime (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ =>
      q.1.1.2.1) encDJ (encList SumPres.enc) := by polytime
  have ho := offM_polyTime' hsm (by polytime : ComputableInPolyTime
    (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ => q.2) encDJ encUnary)
  have hp : ComputableInPolyTime (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ =>
      q.1.1.1) encDJ encUnary := by polytime
  have hr := ractL_polyTime' hp hS (by polytime : ComputableInPolyTime
    (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ => q.1.2) encDJ (encList encFMat))
  have hx : ComputableInPolyTime (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ =>
      q.1.1.2.2.1) encDJ encFVec := by polytime
  unfold deltaJ
  polytime

theorem tJ_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ =>
      tJ q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 q.2) encDJ encFVec := by
  have hS : ComputableInPolyTime (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ =>
      q.1.1.2.1.getD q.2 defS) encDJ SumPres.enc := by polytime
  have hm := mS_polyTime' hS
  have hl := ellL_polyTime' hS
  have hd := sp_deg' hS
  have hsm : ComputableInPolyTime (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ =>
      q.1.1.2.1) encDJ (encList SumPres.enc) := by polytime
  have ho := offM_polyTime' hsm (by polytime : ComputableInPolyTime
    (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ => q.2) encDJ encUnary)
  have hp : ComputableInPolyTime (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ =>
      q.1.1.1) encDJ encUnary := by polytime
  have hr := ractL_polyTime' hp hS (by polytime : ComputableInPolyTime
    (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ => q.1.2) encDJ (encList encFMat))
  have hx : ComputableInPolyTime (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ =>
      q.1.1.2.2.1) encDJ encFVec := by polytime
  have hz : ComputableInPolyTime (fun q : ((ℕ × List SumPres × FVec × FVec) × List FMat) × ℕ =>
      q.1.1.2.2.2) encDJ encFVec := by polytime
  unfold tJ
  polytime

/-- The parameters of `answer`. -/
noncomputable abbrev encAns : (QTMTInst × ReprRedOut × FVec × FVec) × (FMat × List
    FMat) ↪ List Bool :=
  encPair encStepIn (encPair encFMat (encList encFMat))

theorem answer_polyTime : ComputableInPolyTime
    (fun q : (QTMTInst × ReprRedOut × FVec × FVec) × (FMat × List FMat) =>
      answer q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) encAns
    (encPair (encList encFMat) (encPair (encList (encList encFMat))
      (encPair encUnary (encPair (encList encFVec) encFVec)))) := by
  have hJ : ComputableInPolyTime (fun q : (QTMTInst × ReprRedOut × FVec × FVec) ×
      (FMat × List FMat) => q.1.1) encAns QTMTInst.enc := by polytime
  have ho : ComputableInPolyTime (fun q : (QTMTInst × ReprRedOut × FVec × FVec) ×
      (FMat × List FMat) => q.1.2.1) encAns ReprRedOut.enc := by polytime
  have hx : ComputableInPolyTime (fun q : (QTMTInst × ReprRedOut × FVec × FVec) ×
      (FMat × List FMat) => q.1.2.2.1) encAns encFVec := by polytime
  have hz : ComputableInPolyTime (fun q : (QTMTInst × ReprRedOut × FVec × FVec) ×
      (FMat × List FMat) => q.1.2.2.2) encAns encFVec := by polytime
  have hr1 : ComputableInPolyTime (fun q : (QTMTInst × ReprRedOut × FVec × FVec) ×
      (FMat × List FMat) => q.2.1) encAns encFMat := by polytime
  have hr2 : ComputableInPolyTime (fun q : (QTMTInst × ReprRedOut × FVec × FVec) ×
      (FMat × List FMat) => q.2.2) encAns (encList encFMat) := by polytime
  have hp := Deg2.Cl.q_p' hJ
  have hd := Deg2.Cl.q_dims' hJ
  have hsm := m_summands.comp (o_model.comp ho)
  have hpr := prL_polyTime
  have hprA : ComputableInPolyTime (fun q : (QTMTInst × ReprRedOut × FVec × FVec) ×
      (FMat × List FMat) => prL q.1.1.field.p q.1.1.dims q.2.1) encAns (encList encFMat) :=
    hpr.comp (g := fun q : (QTMTInst × ReprRedOut × FVec × FVec) × (FMat × List FMat) =>
      (q.1.1.field.p, q.1.1.dims, q.2.1)) (hp.prod (hd.prod hr1))
  have hprS : ComputableInPolyTime (fun q : (QTMTInst × ReprRedOut × FVec × FVec) ×
      (FMat × List FMat) => q.2.2.map (prL q.1.1.field.p q.1.1.dims)) encAns
      (encList (encList encFMat)) :=
    mapWithInput hr2 (hpr.comp (g := fun q : ((QTMTInst × ReprRedOut × FVec × FVec) ×
      (FMat × List FMat)) × FMat => (q.1.1.1.field.p, q.1.1.1.dims, q.2))
      (((hp.comp (fst _ _))).prod ((hd.comp (fst _ _)).prod (snd _ _))))
  have hdel : ComputableInPolyTime (fun q : (QTMTInst × ReprRedOut × FVec × FVec) ×
      (FMat × List FMat) => (q.2.2.map (prL q.1.1.field.p q.1.1.dims)).map
        (deltaL q.1.1.field.p q.1.2.1.model.summands q.1.2.2.1)) encAns (encList encFVec) := by
    refine mapWithInput hprS ?_
    unfold deltaL
    refine flatMapWithInput (idx5_polyTime.comp (hsm.comp (fst _ _))) ?_
    exact deltaJ_polyTime.comp (g := fun q : (((QTMTInst × ReprRedOut × FVec × FVec) ×
      (FMat × List FMat)) × List FMat) × ℕ => (((q.1.1.1.1.field.p, q.1.1.1.2.1.model.summands,
      q.1.1.1.2.2.1, q.1.1.1.2.2.2), q.1.2), q.2))
      (((((hp.comp (fst _ _)).comp (fst _ _)).prod (((hsm.comp (fst _ _)).comp (fst _ _)).prod
        (((hx.comp (fst _ _)).comp (fst _ _)).prod ((hz.comp (fst _ _)).comp (fst _ _))))).prod
        ((snd _ _).comp (fst _ _))).prod (snd _ _))
  have ht : ComputableInPolyTime (fun q : (QTMTInst × ReprRedOut × FVec × FVec) ×
      (FMat × List FMat) => tL q.1.1.field.p q.1.2.1.model.summands q.1.2.2.1 q.1.2.2.2
        (prL q.1.1.field.p q.1.1.dims q.2.1)) encAns encFVec := by
    unfold tL
    refine flatMapWithInput (idx5_polyTime.comp hsm) ?_
    exact tJ_polyTime.comp (g := fun q : ((QTMTInst × ReprRedOut × FVec × FVec) ×
      (FMat × List FMat)) × ℕ => (((q.1.1.1.field.p, q.1.1.2.1.model.summands,
      q.1.1.2.2.1, q.1.1.2.2.2), prL q.1.1.1.field.p q.1.1.1.dims q.1.2.1), q.2))
      ((((hp.comp (fst _ _)).prod ((hsm.comp (fst _ _)).prod
        ((hx.comp (fst _ _)).prod (hz.comp (fst _ _))))).prod (hprA.comp (fst _ _))).prod
        (snd _ _))
  unfold answer
  exact hprA.prod (hprS.prod ((mBL_polyTime.comp hsm).prod (hdel.prod ht)))

theorem formInst_polyTime : ComputableInPolyTime
    (fun q : QTMTInst × ReprRedOut × FVec × FVec => formInst q.1 q.2.1 q.2.2.1 q.2.2.2)
    encStepIn MTC.FormInst.enc := by
  have hJ : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.1)
      encStepIn QTMTInst.enc := by polytime
  have ho : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.2.1)
      encStepIn ReprRedOut.enc := by polytime
  have hx : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.2.2.1)
      encStepIn encFVec := by polytime
  have hz : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.2.2.2)
      encStepIn encFVec := by polytime
  have hp := Deg2.Cl.q_p' hJ
  have hd := Deg2.Cl.q_dims' hJ
  have hr := Deg2.Cl.q_reps' hJ
  have hb := Deg2.Cl.q_budget' hJ
  have hsm := m_summands.comp (o_model.comp ho)
  have hw := wN_polyTime' hd
  have hgam : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec =>
      q.1.reps.map (gamL q.1.field.p q.1.dims)) encStepIn (encList encFMat) :=
    mapWithInput hr (gamL_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _)) (snd _ _))
  have hF := invForms_polyTime.comp (g := fun q : QTMTInst × ReprRedOut × FVec × FVec =>
    (q.1.field.p, wN q.1.dims, q.1.reps.map (gamL q.1.field.p q.1.dims))) (hp.prod (hw.prod hgam))
  have hQ := invQuad_polyTime.comp (g := fun q : QTMTInst × ReprRedOut × FVec × FVec =>
    (q.1.field.p, wN q.1.dims, q.1.reps.map (gamL q.1.field.p q.1.dims))) (hp.prod (hw.prod hgam))
  have hin : ComputableInPolyTime (fun q : (QTMTInst × ReprRedOut × FVec × FVec) × ℕ =>
      ((q.1.1.field.p, q.1.1.dims, q.1.1.reps, q.1.2.1.model.summands), (q.1.2.2.1, q.1.2.2.2),
        q.2)) (encPair encStepIn encUnary) encDataIn :=
    ((((hp.comp (fst _ _)).prod ((hd.comp (fst _ _)).prod
      ((hr.comp (fst _ _)).prod (hsm.comp (fst _ _))))).prod (((hx.comp (fst _ _)).prod
        (hz.comp (fst _ _))).prod (snd _ _))))
  have hex : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec =>
      exactL q.1 q.2.1 q.2.2.1 q.2.2.2) encStepIn (encList (encPair encFMat encFMat)) := by
    unfold exactL
    exact flatMapWithInput (by polytime) (exactS_polyTime.comp
      (g := fun q : (QTMTInst × ReprRedOut × FVec × FVec) × ℕ =>
      ((q.1.1.field.p, q.1.1.dims, q.1.1.reps, q.1.2.1.model.summands), (q.1.2.2.1, q.1.2.2.2),
        q.2)) hin)
  have hqd : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec =>
      quadL q.1 q.2.1 q.2.2.1 q.2.2.2) encStepIn (encList (encPair encFMat encFMat)) := by
    unfold quadL
    exact flatMapWithInput (by polytime) (quadS_polyTime.comp
      (g := fun q : (QTMTInst × ReprRedOut × FVec × FVec) × ℕ =>
      ((q.1.1.field.p, q.1.1.dims, q.1.1.reps, q.1.2.1.model.summands), (q.1.2.2.1, q.1.2.2.2),
        q.2)) hin)
  have htup : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec =>
      MTC.FormInst.equivTuple (formInst q.1 q.2.1 q.2.2.1 q.2.2.2)) encStepIn
      MTC.FormInst.encTuple := by
    have e : (fun q : QTMTInst × ReprRedOut × FVec × FVec =>
        MTC.FormInst.equivTuple (formInst q.1 q.2.1 q.2.2.1 q.2.2.2)) = fun q =>
        ((q.1.field.p, [0, 1]), wN q.1.dims,
          invForms q.1.field.p (wN q.1.dims) (q.1.reps.map (gamL q.1.field.p q.1.dims)) ++
            (exactL q.1 q.2.1 q.2.2.1 q.2.2.2).map Prod.fst,
          invForms q.1.field.p (wN q.1.dims) (q.1.reps.map (gamL q.1.field.p q.1.dims)) ++
            (exactL q.1 q.2.1 q.2.2.1 q.2.2.2).map Prod.snd,
          invQuad q.1.field.p (wN q.1.dims) (q.1.reps.map (gamL q.1.field.p q.1.dims)) ++
            (quadL q.1 q.2.1 q.2.2.1 q.2.2.2).map Prod.fst,
          invQuad q.1.field.p (wN q.1.dims) (q.1.reps.map (gamL q.1.field.p q.1.dims)) ++
            (quadL q.1 q.2.1 q.2.2.1 q.2.2.2).map Prod.snd,
          q.1.field.p * q.1.budget * q.1.budget) := rfl
    rw [e]
    polytime
  have hs : ComputableInPolyTime MTC.FormInst.equivTuple.symm MTC.FormInst.encTuple
      MTC.FormInst.enc := MTC.FormInst.equivTuple_symm_polyTime
  convert hs.comp htup using 1
  funext q
  exact (MTC.FormInst.equivTuple.symm_apply_apply _).symm

/-- **The form step runs in polynomial time**, given a polynomial-time algorithm for
`cor:form-tuples-char2`. -/
theorem formsCore_polyTime {alg : MTC.FormInst → MTC.MatCosetOut}
    (halg : ComputableInPolyTime alg MTC.FormInst.enc MTC.encMatCosetOut) :
    ComputableInPolyTime (formsCore alg) encStepIn
      (encOption (encPair (encList encFMat) (encPair (encList (encList encFMat))
        (encPair encUnary (encPair (encList encFVec) encFVec))))) := by
  unfold formsCore
  exact optionMapWithInput (halg.comp formInst_polyTime) answer_polyTime

end GroupIso.W9Forms
