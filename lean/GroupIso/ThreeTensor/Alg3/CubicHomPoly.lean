import GroupIso.ThreeTensor.Alg3.CubicHomDefs
import GroupIso.ThreeTensor.Alg3.CubicSucc

/-!
# The detected equations: polynomial time

Certificates for the list-level construction of `Alg3/CubicHomDefs.lean`: each list operation
comes with a composed `@[fun_prop]` form, and `detAlg_polyTime` composes them with a
polynomial-time algorithm for the targets.
-/

namespace GroupIso.ThreeTensor.W3Cubic

open Turing.MultiTapeTM ComputableInPolyTime GroupIso GroupIso.GroupIsoSec.CohomAlg2
open GroupIso.ThreeTensor.Alg3 (HeadInst headBase_polyTime)
open GroupIso.ThreeTensor.Alg2 (encQT qtup_polyTime qtupSymm_polyTime qp_polyTime qx_polyTime qy_polyTime)

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

/-! ### Linear algebra over `F_p` -/

@[fun_prop]
theorem kernel_polyTime₄ {p n m : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => FpLA.kernel (p x) (n x) (m x) (A x)) enc (encList encFVec) :=
  FpLA.kernel_polyTime.comp (g := fun x => (p x, n x, m x, A x)) (hp.prod (hn.prod (hm.prod hA)))

@[fun_prop]
theorem spanBasis_polyTime₄ {p n : γ → ℕ} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun x => FpLA.spanBasis (p x) (n x) (vs x)) enc (encList encFVec) :=
  FpLA.spanBasis_polyTime.comp (g := fun x => (p x, n x, vs x)) (hp.prod (hn.prod hvs))

/-! ### List arithmetic -/

theorem outerV_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FVec × FVec => outerV x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFVec encFVec)))) encFVec := by
  unfold outerV; polytime

@[fun_prop]
theorem outerV_polyTime' {p n m : γ → ℕ} {u v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hu : ComputableInPolyTime u enc encFVec)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => outerV (p x) (n x) (m x) (u x) (v x)) enc encFVec :=
  outerV_polyTime.comp (g := fun x => (p x, n x, m x, u x, v x))
    (hp.prod (hn.prod (hm.prod (hu.prod hv))))

theorem vecSubP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec × FVec => vecSubP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFVec encFVec))) encFVec := by
  unfold vecSubP; polytime

@[fun_prop]
theorem vecSubP_polyTime' {p D : γ → ℕ} {u v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hu : ComputableInPolyTime u enc encFVec) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => vecSubP (p x) (D x) (u x) (v x)) enc encFVec :=
  vecSubP_polyTime.comp (g := fun x => (p x, D x, u x, v x)) (hp.prod (hD.prod (hu.prod hv)))

theorem tmatVecP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × FVec => tmatVecP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encFVec))) encFVec := by
  unfold tmatVecP; polytime

@[fun_prop]
theorem tmatVecP_polyTime' {p D : γ → ℕ} {A : γ → FMat} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => tmatVecP (p x) (D x) (A x) (v x)) enc encFVec :=
  tmatVecP_polyTime.comp (g := fun x => (p x, D x, A x, v x)) (hp.prod (hD.prod (hA.prod hv)))

theorem rowF_polyTime : ComputableInPolyTime (fun x : ℕ × FVec × ℕ => rowF x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encFVec encUnary)) encFVec := by
  unfold rowF; polytime

@[fun_prop]
theorem rowF_polyTime' {m a : γ → ℕ} {f : γ → FVec} (hm : ComputableInPolyTime m enc encUnary)
    (hf : ComputableInPolyTime f enc encFVec) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => rowF (m x) (f x) (a x)) enc encFVec :=
  rowF_polyTime.comp (g := fun x => (m x, f x, a x)) (hm.prod (hf.prod ha))

theorem colF_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec × ℕ => colF x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFVec encUnary))) encFVec := by
  unfold colF; polytime

@[fun_prop]
theorem colF_polyTime' {n m b : γ → ℕ} {f : γ → FVec} (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hf : ComputableInPolyTime f enc encFVec)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => colF (n x) (m x) (f x) (b x)) enc encFVec :=
  colF_polyTime.comp (g := fun x => (n x, m x, f x, b x)) (hn.prod (hm.prod (hf.prod hb)))

theorem fMV_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FVec × FVec => fMV x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFVec encFVec)))) encFVec := by
  unfold fMV; polytime

@[fun_prop]
theorem fMV_polyTime' {p n m : γ → ℕ} {f v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hf : ComputableInPolyTime f enc encFVec)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => fMV (p x) (n x) (m x) (f x) (v x)) enc encFVec :=
  fMV_polyTime.comp (g := fun x => (p x, n x, m x, f x, v x))
    (hp.prod (hn.prod (hm.prod (hf.prod hv))))

theorem fTV_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FVec × FVec => fTV x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFVec encFVec)))) encFVec := by
  unfold fTV; polytime

@[fun_prop]
theorem fTV_polyTime' {p n m : γ → ℕ} {f v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hf : ComputableInPolyTime f enc encFVec)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => fTV (p x) (n x) (m x) (f x) (v x)) enc encFVec :=
  fTV_polyTime.comp (g := fun x => (p x, n x, m x, f x, v x))
    (hp.prod (hn.prod (hm.prod (hf.prod hv))))

end Compositional

/-! ### The linear systems -/

/-- The encoding of the inputs of `homRowsP`. -/
abbrev encHomIn : (ℕ × ℕ × ℕ × ℕ × List FVec × List FVec × List FVec × List FMat × List FMat) ↪
    List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFVec)
    (encPair (encList encFVec) (encPair (encList encFVec) (encPair (encList encFMat)
      (encList encFMat))))))))

theorem homRowsP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × List FVec × List FVec × List FVec × List FMat × List FMat =>
      homRowsP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2) encHomIn (encList encFVec) := by
  unfold homRowsP; polytime

theorem bPairsP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × List FVec × List FVec × List FMat × FVec =>
      bPairsP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair
      (encList encFVec) (encPair (encList encFVec) (encPair (encList encFMat) encFVec)))))))
    (encList (encPair encFVec (encList encUnary))) := by
  unfold bPairsP; polytime

theorem bOfP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × List FVec × List FVec × List FMat × FVec =>
      bOfP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair
      (encList encFVec) (encPair (encList encFVec) (encPair (encList encFMat) encFVec)))))))
    encFVec := by
  have h := bPairsP_polyTime
  unfold bOfP
  polytime

theorem funcsP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FVec × List FVec => funcsP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFVec)
      (encList encFVec))))) (encList encFVec) := by
  unfold funcsP; polytime

theorem coefRowsP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × List FVec => coefRowsP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) (encList encFVec)))) encFMat := by
  unfold coefRowsP; polytime

theorem n2P_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × List FVec => n2P x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) (encList encFVec))))
    (encList encFVec) := by
  have hc := coefRowsP_polyTime
  have hb := comboP_polyTime
  unfold n2P; polytime

/-! ### Accessors -/

section Access

theorem qgens_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.gens) QTMTInst.enc
    encPermLs := by
  have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.1) encQT encPermLs := by
    polytime
  exact h.comp qtup_polyTime

theorem qdims_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.dims) QTMTInst.enc
    (encList encUnary) := by
  have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.1) encQT (encList encUnary) := by
    polytime
  exact h.comp qtup_polyTime

theorem qreps_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.reps) QTMTInst.enc
    (encList (encList encFMat)) := by
  have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.1) encQT
      (encList (encList encFMat)) := by
    polytime
  exact h.comp qtup_polyTime

theorem qP_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.P) QTMTInst.enc
    (encList encFVec) := by
  have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.1) encQT
      (encList encFVec) := by
    polytime
  exact h.comp qtup_polyTime

theorem qN_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.N) QTMTInst.enc
    (encList encFVec) := by
  have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.1) encQT
      (encList encFVec) := by
    polytime
  exact h.comp qtup_polyTime

theorem qc_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.c) QTMTInst.enc
    (encList encFVec) := by
  have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.2.1) encQT
      (encList encFVec) := by
    polytime
  exact h.comp qtup_polyTime

end Access

/-! ### The construction -/

section Construction

/-- The encoding of a head instance with a target. -/
noncomputable abbrev encYT : HeadInst × PairingInst ↪ List Bool :=
  encPair HeadInst.enc PairingInst.enc

/-- The matrices of the generators on a tensor module with parameters `par`. -/
def lmsP (p : ℕ) (par : Alg2.APar) (dims : List ℕ) (reps : List (List FMat)) (ng : ℕ) :
    List FMat :=
  (List.range ng).map fun j => Alg2.lMat par (Alg2.rdGen p dims reps j)

theorem lmsP_polyTime : ComputableInPolyTime
    (fun x : ℕ × Alg2.APar × List ℕ × List (List FMat) × ℕ =>
      lmsP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair Alg2.encAPar (encPair (encList encUnary)
      (encPair (encList (encList encFMat)) encUnary)))) (encList encFMat) := by
  unfold lmsP Alg2.lMat Alg2.rdGen Alg2.genMatQ
  polytime

theorem lzs_polyTime : ComputableInPolyTime lzs HeadInst.enc (encList encFMat) := by
  have hpar := Alg2.aparOf_polyTime.comp headBase_polyTime
  have hp := qp_polyTime.comp headBase_polyTime
  have hd := qdims_polyTime.comp headBase_polyTime
  have hr := qreps_polyTime.comp headBase_polyTime
  have hg := qgens_polyTime.comp headBase_polyTime
  have e : lzs = fun y : HeadInst =>
      lmsP y.p (Alg2.aparOf y.base) y.base.dims y.base.reps y.base.gens.length := rfl
  rw [e]
  exact lmsP_polyTime.comp (g := fun y : HeadInst =>
    (y.p, Alg2.aparOf y.base, y.base.dims, y.base.reps, y.base.gens.length)) (by polytime)

theorem ybase_polyTime : ComputableInPolyTime (fun q : HeadInst × PairingInst => q.1.base) encYT
    QTMTInst.enc := headBase_polyTime.comp (fst _ _)

theorem tbase_polyTime : ComputableInPolyTime (fun q : HeadInst × PairingInst => q.2.base) encYT
    QTMTInst.enc := pbase_polyTime.comp (snd _ _)

theorem lts_polyTime : ComputableInPolyTime (fun q : HeadInst × PairingInst => lts q.1 q.2) encYT
    (encList encFMat) := by
  have hp := qp_polyTime.comp ybase_polyTime
  have hg := qgens_polyTime.comp ybase_polyTime
  have hpar := Alg2.aparOf_polyTime.comp tbase_polyTime
  have hd := qdims_polyTime.comp tbase_polyTime
  have hr := qreps_polyTime.comp tbase_polyTime
  have hpar' : ComputableInPolyTime (fun q : HeadInst × PairingInst =>
      ((q.1.p, (Alg2.aparOf q.2.base).2.1, (Alg2.aparOf q.2.base).2.2.1,
        (Alg2.aparOf q.2.base).2.2.2) : Alg2.APar)) encYT Alg2.encAPar := by
    polytime
  have e : (fun q : HeadInst × PairingInst => lts q.1 q.2) = fun q =>
      lmsP q.1.p ((q.1.p, (Alg2.aparOf q.2.base).2.1, (Alg2.aparOf q.2.base).2.2.1,
        (Alg2.aparOf q.2.base).2.2.2) : Alg2.APar) q.2.base.dims q.2.base.reps
        q.1.base.gens.length := rfl
  rw [e]
  exact lmsP_polyTime.comp (g := fun q : HeadInst × PairingInst =>
    (q.1.p, ((q.1.p, (Alg2.aparOf q.2.base).2.1, (Alg2.aparOf q.2.base).2.2.1,
        (Alg2.aparOf q.2.base).2.2.2) : Alg2.APar), q.2.base.dims, q.2.base.reps,
      q.1.base.gens.length)) (by polytime)

theorem piT_polyTime : ComputableInPolyTime (fun q : HeadInst × PairingInst => piT q.1 q.2) encYT
    (encList encFVec) := by
  have hp := qp_polyTime.comp ybase_polyTime
  have hx := qx_polyTime.comp tbase_polyTime
  have hP := qP_polyTime.comp tbase_polyTime
  unfold piT
  polytime

theorem homFs_polyTime : ComputableInPolyTime (fun q : HeadInst × PairingInst => homFs q.1 q.2)
    encYT (encList encFVec) := by
  have hp := qp_polyTime.comp ybase_polyTime
  have hD := qx_polyTime.comp ybase_polyTime
  have hDT := qx_polyTime.comp tbase_polyTime
  have hg := qgens_polyTime.comp ybase_polyTime
  have hPi := piT_polyTime
  have hP := qP_polyTime.comp ybase_polyTime
  have hN := qN_polyTime.comp ybase_polyTime
  have hLZ := lzs_polyTime.comp (fst HeadInst.enc PairingInst.enc)
  have hLT := lts_polyTime
  have hrows : ComputableInPolyTime (fun q : HeadInst × PairingInst =>
      homRowsP q.1.p q.1.base.x.length q.2.base.x.length q.1.base.gens.length (piT q.1 q.2)
        q.1.base.P q.1.base.N (lzs q.1) (lts q.1 q.2)) encYT (encList encFVec) :=
    homRowsP_polyTime.comp (g := fun q : HeadInst × PairingInst =>
      (q.1.p, q.1.base.x.length, q.2.base.x.length, q.1.base.gens.length, piT q.1 q.2,
        q.1.base.P, q.1.base.N, lzs q.1, lts q.1 q.2)) (by polytime)
  unfold homFs
  polytime

theorem bOf_polyTime : ComputableInPolyTime
    (fun r : (HeadInst × PairingInst) × FVec => bOf r.1.1 r.1.2 r.2)
    (encPair encYT encFVec) encFVec := by
  have hp := (qp_polyTime.comp ybase_polyTime).comp (fst encYT encFVec)
  have hD := (qx_polyTime.comp ybase_polyTime).comp (fst encYT encFVec)
  have hDT := (qx_polyTime.comp tbase_polyTime).comp (fst encYT encFVec)
  have hg := (qgens_polyTime.comp ybase_polyTime).comp (fst encYT encFVec)
  have hPi := piT_polyTime.comp (fst encYT encFVec)
  have hc := (qc_polyTime.comp ybase_polyTime).comp (fst encYT encFVec)
  have hLT := lts_polyTime.comp (fst encYT encFVec)
  unfold bOf
  exact bOfP_polyTime.comp (g := fun r : (HeadInst × PairingInst) × FVec =>
    (r.1.1.p, r.1.1.base.x.length, r.1.2.base.x.length, r.1.1.base.gens.length, piT r.1.1 r.1.2,
      r.1.1.base.c, lts r.1.1 r.1.2, r.2)) (by polytime)

/-- `eqPI` in tuple form. -/
def eqT (y : HeadInst) (T : PairingInst) (f : FVec) : QTMTInst.Tuple :=
  ((QTMTInst.equivTuple y.base).1, (QTMTInst.equivTuple T.base).2.1,
    (QTMTInst.equivTuple T.base).2.2.1, (QTMTInst.equivTuple T.base).2.2.2.1,
    (QTMTInst.equivTuple T.base).2.2.2.2.1, (QTMTInst.equivTuple T.base).2.2.2.2.2.1,
    (QTMTInst.equivTuple T.base).2.2.2.2.2.2.1, (QTMTInst.equivTuple T.base).2.2.2.2.2.2.2.1,
    (QTMTInst.equivTuple T.base).2.2.2.2.2.2.2.2.1,
    vecAddP y.p T.base.x.length (fMV y.p T.base.x.length y.base.x.length f y.base.x) (bOf y T f),
    vecAddP y.p T.base.x.length (fMV y.p T.base.x.length y.base.x.length f y.base.y) (bOf y T f),
    (QTMTInst.equivTuple T.base).2.2.2.2.2.2.2.2.2.2.2)

theorem eqPI_eq (y : HeadInst) (T : PairingInst) (f : FVec) :
    eqPI y T f = PairingInst.equivPair.symm (QTMTInst.equivTuple.symm (eqT y T f), T.forms) := by
  show _ = PairingInst.mk (QTMTInst.equivTuple.symm (eqT y T f)) T.forms
  rw [eqPI]
  congr 1
  rw [← Equiv.symm_apply_apply QTMTInst.equivTuple { T.base with
    field := y.base.field
    x := vecAddP y.p T.base.x.length (fMV y.p T.base.x.length y.base.x.length f y.base.x)
      (bOf y T f)
    y := vecAddP y.p T.base.x.length (fMV y.p T.base.x.length y.base.x.length f y.base.y)
      (bOf y T f) }]
  rfl

theorem eqPI_polyTime : ComputableInPolyTime
    (fun r : (HeadInst × PairingInst) × FVec => eqPI r.1.1 r.1.2 r.2)
    (encPair encYT encFVec) PairingInst.enc := by
  let E := encPair encYT encFVec
  have hty : ComputableInPolyTime (fun r : (HeadInst × PairingInst) × FVec =>
      QTMTInst.equivTuple r.1.1.base) E encQT := qtup_polyTime.comp (ybase_polyTime.comp (fst _ _))
  have htt : ComputableInPolyTime (fun r : (HeadInst × PairingInst) × FVec =>
      QTMTInst.equivTuple r.1.2.base) E encQT := qtup_polyTime.comp (tbase_polyTime.comp (fst _ _))
  have hp := (qp_polyTime.comp ybase_polyTime).comp (fst encYT encFVec)
  have hD := (qx_polyTime.comp ybase_polyTime).comp (fst encYT encFVec)
  have hDT := (qx_polyTime.comp tbase_polyTime).comp (fst encYT encFVec)
  have hx := (qx_polyTime.comp ybase_polyTime).comp (fst encYT encFVec)
  have hy := (qy_polyTime.comp ybase_polyTime).comp (fst encYT encFVec)
  have hb := bOf_polyTime
  have hT : ComputableInPolyTime (fun r : (HeadInst × PairingInst) × FVec => eqT r.1.1 r.1.2 r.2) E
      encQT := by
    unfold eqT
    polytime
  have hf : ComputableInPolyTime (fun r : (HeadInst × PairingInst) × FVec => r.1.2.forms) E
      (encList (encList QTMTInst.encFMat)) := pforms_polyTime.comp ((snd _ _).comp (fst _ _))
  have h := ptupSymm_polyTime.comp (g := fun r : (HeadInst × PairingInst) × FVec =>
    (QTMTInst.equivTuple.symm (eqT r.1.1 r.1.2 r.2), r.1.2.forms))
    ((qtupSymm_polyTime.comp hT).prod hf)
  convert h using 1
  funext r
  exact eqPI_eq r.1.1 r.1.2 r.2

theorem tgtEqs_polyTime : ComputableInPolyTime (fun q : HeadInst × PairingInst => tgtEqs q.1 q.2)
    encYT (encList PairingInst.enc) := by
  unfold tgtEqs
  exact mapWithInput (f := fun (q : HeadInst × PairingInst) f => eqPI q.1 q.2 f) homFs_polyTime
    eqPI_polyTime

theorem tgtFuncs_polyTime : ComputableInPolyTime
    (fun q : HeadInst × PairingInst => tgtFuncs q.1 q.2) encYT (encList encFVec) := by
  have hp := qp_polyTime.comp ybase_polyTime
  have hD := qx_polyTime.comp ybase_polyTime
  have hDT := qx_polyTime.comp tbase_polyTime
  have hfs := homFs_polyTime
  have hPi := piT_polyTime
  unfold tgtFuncs
  exact funcsP_polyTime.comp (g := fun q : HeadInst × PairingInst =>
    (q.1.p, q.1.base.x.length, q.2.base.x.length, homFs q.1 q.2, piT q.1 q.2)) (by polytime)

/-- **The detected equations are computed in polynomial time** from a polynomial-time
algorithm for the targets. -/
theorem detAlg_polyTime {targ : HeadInst → List PairingInst}
    (htarg : ComputableInPolyTime targ HeadInst.enc (encList PairingInst.enc)) :
    ComputableInPolyTime (detAlg targ) HeadInst.enc
      (encPair (encList QTMTInst.encFVec) (encList PairingInst.enc)) := by
  have hp := qp_polyTime.comp headBase_polyTime
  have hD := qx_polyTime.comp headBase_polyTime
  have hN := qN_polyTime.comp headBase_polyTime
  have hz : ComputableInPolyTime (fun y : HeadInst => (targ y).flatMap (tgtFuncs y)) HeadInst.enc
      (encList encFVec) :=
    flatMapWithInput (f := fun y T => tgtFuncs y T) htarg tgtFuncs_polyTime
  have he : ComputableInPolyTime (fun y : HeadInst => (targ y).flatMap (tgtEqs y)) HeadInst.enc
      (encList PairingInst.enc) :=
    flatMapWithInput (f := fun y T => tgtEqs y T) htarg tgtEqs_polyTime
  have hn : ComputableInPolyTime (fun y : HeadInst =>
      n2P y.p y.base.x.length y.base.N ((targ y).flatMap (tgtFuncs y))) HeadInst.enc
      (encList encFVec) :=
    n2P_polyTime.comp (g := fun y : HeadInst =>
      (y.p, y.base.x.length, y.base.N, (targ y).flatMap (tgtFuncs y))) (by polytime)
  unfold detAlg
  exact hn.prod he

end Construction

end GroupIso.ThreeTensor.W3Cubic
