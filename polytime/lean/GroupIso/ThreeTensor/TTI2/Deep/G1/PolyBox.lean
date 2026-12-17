import GroupIso.ThreeTensor.TTI2.Deep.G1.Child
import GroupIso.Deg2.Alg.PolyTime
import GroupIso.MatrixGroup.Alg.PolyTime

/-!
# Step G1: polynomial time of the layer comparisons

Not a section of the paper: the layer comparisons `childInst` of `TTI2/Deep/G1/Child.lean` are
computed in polynomial time (`childInst_polyTime'`).
-/

namespace GroupIso.W4Deep

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (encQT tuple_polyTime)
open GroupIso.GroupIsoSec.ModAlg (matMulF idMatL velt dotRow matMulF_polyTime' idMatL_polyTime'
  dotRow_polyTime' velt_polyTime')
open GroupIso.ThreeTensor.TTI (rootShape)

variable {γ : Type} {enc : γ ↪ List Bool}

/-! ### Field accesses -/

theorem qP_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.field.p) QTMTInst.enc encUnary := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).1.1) _ _ by polytime)

theorem qDims_polyTime :
    ComputableInPolyTime (fun J : QTMTInst => J.dims) QTMTInst.enc (encList encUnary) := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.1) _ _ by
    polytime)

theorem qReps_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.reps) QTMTInst.enc
    (encList (encList QTMTInst.encFMat)) := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.1) _ _ by
    polytime)

/-! ### Boxes -/

/-- The encoding of triples of naturals. -/
abbrev encT3 : ℕ × ℕ × ℕ ↪ List Bool := encPair encUnary (encPair encUnary encUnary)

/-- The encoding of triples of matrices. -/
abbrev encE3 : FMat × FMat × FMat ↪ List Bool := encPair encFMat (encPair encFMat encFMat)

/-- The parameters of a box. -/
abbrev BoxPar : Type := ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (FMat × FMat × FMat)

/-- The encoding of the parameters of a box. -/
abbrev encBoxPar : BoxPar ↪ List Bool :=
  encPair encUnary (encPair encT3 (encPair encT3 (encPair encT3 encE3)))

abbrev encBoxIn : BoxPar × ℕ × ℕ ↪ List Bool := encPair encBoxPar (encPair encUnary encUnary)

theorem boxEnt_polyTime : ComputableInPolyTime
    (fun x : BoxPar × ℕ × ℕ => boxEnt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2)
    encBoxIn encUnary := by
  unfold boxEnt
  have hp : ComputableInPolyTime (fun x : BoxPar × ℕ × ℕ => x.1.1) encBoxIn encUnary := by polytime
  have e0 : ComputableInPolyTime (fun x : BoxPar × ℕ × ℕ => x.1.2.2.2.2.1) encBoxIn encFMat := by
    polytime
  have e1 : ComputableInPolyTime (fun x : BoxPar × ℕ × ℕ => x.1.2.2.2.2.2.1) encBoxIn encFMat := by
    polytime
  have e2 : ComputableInPolyTime (fun x : BoxPar × ℕ × ℕ => x.1.2.2.2.2.2.2) encBoxIn encFMat := by
    polytime
  have i0 : ComputableInPolyTime (fun x : BoxPar × ℕ × ℕ =>
      x.2.1 / (x.1.2.2.1.2.1 * x.1.2.2.1.2.2) + x.1.2.2.2.1.1) encBoxIn encUnary := by polytime
  have i1 : ComputableInPolyTime (fun x : BoxPar × ℕ × ℕ =>
      x.2.1 / x.1.2.2.1.2.2 % x.1.2.2.1.2.1 + x.1.2.2.2.1.2.1) encBoxIn encUnary := by polytime
  have i2 : ComputableInPolyTime (fun x : BoxPar × ℕ × ℕ =>
      x.2.1 % x.1.2.2.1.2.2 + x.1.2.2.2.1.2.2) encBoxIn encUnary := by polytime
  have j0 : ComputableInPolyTime (fun x : BoxPar × ℕ × ℕ =>
      x.2.2 / (x.1.2.1.2.1 * x.1.2.1.2.2)) encBoxIn encUnary := by polytime
  have j1 : ComputableInPolyTime (fun x : BoxPar × ℕ × ℕ =>
      x.2.2 / x.1.2.1.2.2 % x.1.2.1.2.1) encBoxIn encUnary := by polytime
  have j2 : ComputableInPolyTime (fun x : BoxPar × ℕ × ℕ => x.2.2 % x.1.2.1.2.2) encBoxIn
      encUnary := by polytime
  exact ComputableInPolyTime.unary_mul' (FpLA.entry_polyTime' hp e0 i0 j0)
    (ComputableInPolyTime.unary_mul' (FpLA.entry_polyTime' hp e1 i1 j1)
      (FpLA.entry_polyTime' hp e2 i2 j2))

@[fun_prop]
theorem boxEnt_polyTime' {q : γ → BoxPar} {t j : γ → ℕ}
    (hq : ComputableInPolyTime q enc encBoxPar) (ht : ComputableInPolyTime t enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => boxEnt (q x).1 (q x).2.1 (q x).2.2.1 (q x).2.2.2.1 (q x).2.2.2.2
      (t x) (j x)) enc encUnary :=
  boxEnt_polyTime.comp (g := fun x => (q x, t x, j x)) (hq.prod (ht.prod hj))

theorem boxMat_polyTime : ComputableInPolyTime
    (fun q : BoxPar => boxMat q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) encBoxPar encFMat := by
  unfold boxMat
  polytime

@[fun_prop]
theorem boxMat_polyTime' {q : γ → BoxPar} (hq : ComputableInPolyTime q enc encBoxPar) :
    ComputableInPolyTime (fun x => boxMat (q x).1 (q x).2.1 (q x).2.2.1 (q x).2.2.2.1 (q x).2.2.2.2)
      enc encFMat :=
  boxMat_polyTime.comp hq

theorem boxVec_polyTime : ComputableInPolyTime
    (fun x : BoxPar × FVec => boxVec x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encBoxPar encFVec) encFVec := by
  unfold boxVec
  have hM := boxMat_polyTime' (enc := encPair encBoxPar encFVec)
    (q := fun x : BoxPar × FVec => x.1) (ComputableInPolyTime.fst _ _)
  polytime

@[fun_prop]
theorem boxVec_polyTime' {q : γ → BoxPar} {v : γ → FVec}
    (hq : ComputableInPolyTime q enc encBoxPar) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => boxVec (q x).1 (q x).2.1 (q x).2.2.1 (q x).2.2.2.1 (q x).2.2.2.2
      (v x)) enc encFVec :=
  boxVec_polyTime.comp (g := fun x => (q x, v x)) (hq.prod hv)

/-! ### The layer comparisons -/

/-- The parameters of a layer comparison: the parent, the offset, the size, the basis and its
inverse. -/
abbrev CPar : Type := QTMTInst × ℕ × ℕ × FMat × FMat

/-- The encoding of the parameters of a layer comparison. -/
noncomputable abbrev encCPar : CPar ↪ List Bool :=
  encPair QTMTInst.enc (encPair encUnary (encPair encUnary (encPair encFMat encFMat)))

theorem qd_polyTime (i : ℕ) : ComputableInPolyTime (fun J : QTMTInst => J.d i) QTMTInst.enc
    encUnary := by
  have h := qDims_polyTime
  unfold QTMTInst.d
  polytime

theorem cJ_polyTime : ComputableInPolyTime (fun c : CPar => c.1) encCPar QTMTInst.enc :=
  ComputableInPolyTime.fst _ _

theorem cdims_eq (J : QTMTInst) (k mk : ℕ) : cdims J k mk =
    [cdim J k mk 0, cdim J k mk 1, cdim J k mk 2, J.d (oi J 0), J.d (oi J 1), J.d (oi J 2)] := by
  simp [cdims, List.range_succ]

theorem cdim_polyTime (k i : ℕ) : ComputableInPolyTime (fun c : CPar => cdim c.1 k c.2.2.1 i)
    encCPar encUnary := by
  have h := (qd_polyTime i).comp cJ_polyTime
  unfold cdim
  by_cases hik : i = k
  · simp only [hik, ↓reduceIte]; polytime
  · simp only [hik, ↓reduceIte]; exact h

theorem coff_polyTime (k i : ℕ) : ComputableInPolyTime (fun c : CPar => coff k c.2.1 i)
    encCPar encUnary := by
  unfold coff
  by_cases hik : i = k
  · simp only [hik, ↓reduceIte]; polytime
  · simp only [hik, ↓reduceIte]; polytime

theorem esMat_polyTime (k i : ℕ) : ComputableInPolyTime (fun c : CPar => esMat c.1 k c.2.2.2.2 i)
    encCPar encFMat := by
  have h := (qd_polyTime i).comp cJ_polyTime
  unfold esMat
  by_cases hik : i = k
  · simp only [hik, ↓reduceIte]; polytime
  · simp only [hik, ↓reduceIte]; exact idMatL_polyTime' h

theorem qp_polyTime : ComputableInPolyTime (fun c : CPar => c.1.field.p) encCPar encUnary :=
  qP_polyTime.comp cJ_polyTime

/-- The box parameters of a layer comparison. -/
def boxParOf (k : ℕ) (c : CPar) : BoxPar :=
  (c.1.field.p, (c.1.d 0, c.1.d 1, c.1.d 2),
    (cdim c.1 k c.2.2.1 0, cdim c.1 k c.2.2.1 1, cdim c.1 k c.2.2.1 2),
    (coff k c.2.1 0, coff k c.2.1 1, coff k c.2.1 2),
    (esMat c.1 k c.2.2.2.2 0, esMat c.1 k c.2.2.2.2 1, esMat c.1 k c.2.2.2.2 2))

theorem boxParOf_polyTime (k : ℕ) : ComputableInPolyTime (boxParOf k) encCPar encBoxPar := by
  have d0 := (qd_polyTime 0).comp cJ_polyTime
  have d1 := (qd_polyTime 1).comp cJ_polyTime
  have d2 := (qd_polyTime 2).comp cJ_polyTime
  have := qp_polyTime
  exact this.prod ((d0.prod (d1.prod d2)).prod
    (((cdim_polyTime k 0).prod ((cdim_polyTime k 1).prod (cdim_polyTime k 2))).prod
    (((coff_polyTime k 0).prod ((coff_polyTime k 1).prod (coff_polyTime k 2))).prod
      ((esMat_polyTime k 0).prod ((esMat_polyTime k 1).prod (esMat_polyTime k 2))))))

theorem cvec_eq (k : ℕ) (c : CPar) (v : FVec) :
    cvec c.1 k c.2.1 c.2.2.1 c.2.2.2.2 v =
      boxVec (boxParOf k c).1 (boxParOf k c).2.1 (boxParOf k c).2.2.1 (boxParOf k c).2.2.2.1
        (boxParOf k c).2.2.2.2 v := rfl

theorem cvec_polyTime (k : ℕ) : ComputableInPolyTime
    (fun x : CPar × FVec => cvec x.1.1 k x.1.2.1 x.1.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encCPar encFVec) encFVec := by
  have h := (boxParOf_polyTime k).comp (ComputableInPolyTime.fst encCPar encFVec)
  simp only [cvec_eq]
  exact boxVec_polyTime' h (ComputableInPolyTime.snd _ _)

theorem oi_polyTime (i : ℕ) : ComputableInPolyTime (fun J : QTMTInst => oi J i) QTMTInst.enc
    encUnary := by
  have h := qDims_polyTime
  unfold oi
  polytime

theorem selMatL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat => selMatL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encFMat := by
  unfold selMatL
  polytime

theorem crep_eq (J : QTMTInst) (k off mk : ℕ) (B Bi : FMat) (r : List FMat) :
    crep J k off mk B Bi r = [cmat J k off mk B Bi r 0, cmat J k off mk B Bi r 1,
      cmat J k off mk B Bi r 2, r.getD (oi J 0) [], r.getD (oi J 1) [], r.getD (oi J 2) []] := by
  simp [crep, cmat, List.range_succ]

theorem cmat_polyTime (k i : ℕ) (hi : i < 3) : ComputableInPolyTime
    (fun x : CPar × List FMat => cmat x.1.1 k x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2 i)
    (encPair encCPar (encList encFMat)) encFMat := by
  have hJ : ComputableInPolyTime (fun x : CPar × List FMat => x.1.1) (encPair encCPar (encList encFMat))
      QTMTInst.enc := cJ_polyTime.comp (ComputableInPolyTime.fst _ _)
  have hp := qP_polyTime.comp hJ
  have hd := (qd_polyTime k).comp hJ
  unfold cmat
  simp only [hi, ↓reduceIte]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    have hm := matMulF_polyTime' hp hd
      (matMulF_polyTime' hp hd (show ComputableInPolyTime (fun x : CPar × List FMat => x.1.2.2.2.2)
        (encPair encCPar (encList encFMat)) encFMat by polytime)
        (show ComputableInPolyTime (fun x : CPar × List FMat => x.2.getD i [])
          (encPair encCPar (encList encFMat)) encFMat by polytime))
      (show ComputableInPolyTime (fun x : CPar × List FMat => x.1.2.2.2.1)
        (encPair encCPar (encList encFMat)) encFMat by polytime)
    exact selMatL_polyTime.comp (g := fun x : CPar × List FMat => (x.1.1.field.p, x.1.2.2.1,
      x.1.2.1, _)) (hp.prod ((show ComputableInPolyTime (fun x : CPar × List FMat => x.1.2.2.1)
        (encPair encCPar (encList encFMat)) encUnary by polytime).prod
        ((show ComputableInPolyTime (fun x : CPar × List FMat => x.1.2.1)
          (encPair encCPar (encList encFMat)) encUnary by polytime).prod hm)))
  · simp only [hik, ↓reduceIte]
    polytime

theorem crep_polyTime (k : ℕ) : ComputableInPolyTime
    (fun x : CPar × List FMat => crep x.1.1 k x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encCPar (encList encFMat)) (encList encFMat) := by
  have hJ : ComputableInPolyTime (fun x : CPar × List FMat => x.1.1) (encPair encCPar (encList encFMat))
      QTMTInst.enc := cJ_polyTime.comp (ComputableInPolyTime.fst _ _)
  have o0 := (oi_polyTime 0).comp hJ
  have o1 := (oi_polyTime 1).comp hJ
  have o2 := (oi_polyTime 2).comp hJ
  have c0 := cmat_polyTime k 0 (by norm_num)
  have c1 := cmat_polyTime k 1 (by norm_num)
  have c2 := cmat_polyTime k 2 (by norm_num)
  simp only [crep_eq]
  polytime

/-- The tuple form of a layer comparison. -/
def childT (k : ℕ) (c : CPar) : QTMTInst.Tuple :=
  ((c.1.field.p, c.1.field.poly), c.1.m, c.1.gens, cdims c.1 k c.2.2.1,
    c.1.reps.map (crep c.1 k c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2),
    [[(0, false, 0), (1, false, 0), (2, false, 0)]], [],
    FpLA.spanBasis c.1.field.p (cdim c.1 k c.2.2.1 0 * cdim c.1 k c.2.2.1 1 * cdim c.1 k c.2.2.1 2)
      (c.1.N.map (cvec c.1 k c.2.1 c.2.2.1 c.2.2.2.2)),
    c.1.c.map (cvec c.1 k c.2.1 c.2.2.1 c.2.2.2.2), cvec c.1 k c.2.1 c.2.2.1 c.2.2.2.2 c.1.x,
    cvec c.1 k c.2.1 c.2.2.1 c.2.2.2.2 c.1.y,
    if c.1.dims.length = 6 then c.1.budget else c.1.budget * c.1.budget)

theorem childInst_eq (k : ℕ) (c : CPar) :
    childInst c.1 k c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 = QTMTInst.equivTuple.symm (childT k c) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, cc, x, y, bud⟩, off, mk, B, Bi⟩ := c
  rfl

theorem childT_polyTime (k : ℕ) : ComputableInPolyTime (childT k) encCPar encQT := by
  have ht := tuple_polyTime.comp cJ_polyTime
  have hJ := cJ_polyTime
  have hp := qp_polyTime
  have hf : ComputableInPolyTime (fun c : CPar => (c.1.field.p, c.1.field.poly)) encCPar
      (encPair encUnary (encList encUnary)) :=
    (show ComputableInPolyTime (fun c : CPar => (QTMTInst.equivTuple c.1).1) _ _ by polytime)
  have hm : ComputableInPolyTime (fun c : CPar => c.1.m) encCPar encUnary :=
    (show ComputableInPolyTime (fun c : CPar => (QTMTInst.equivTuple c.1).2.1) _ _ by polytime)
  have hg : ComputableInPolyTime (fun c : CPar => c.1.gens) encCPar (encList (encList encUnary)) :=
    (show ComputableInPolyTime (fun c : CPar => (QTMTInst.equivTuple c.1).2.2.1) _ _ by polytime)
  have hreps : ComputableInPolyTime (fun c : CPar => c.1.reps) encCPar
      (encList (encList QTMTInst.encFMat)) :=
    (show ComputableInPolyTime (fun c : CPar => (QTMTInst.equivTuple c.1).2.2.2.2.1) _ _ by
      polytime)
  have hN : ComputableInPolyTime (fun c : CPar => c.1.N) encCPar (encList QTMTInst.encFVec) :=
    (show ComputableInPolyTime (fun c : CPar => (QTMTInst.equivTuple c.1).2.2.2.2.2.2.2.1) _ _ by
      polytime)
  have hc : ComputableInPolyTime (fun c : CPar => c.1.c) encCPar (encList QTMTInst.encFVec) :=
    (show ComputableInPolyTime (fun c : CPar => (QTMTInst.equivTuple c.1).2.2.2.2.2.2.2.2.1) _ _ by
      polytime)
  have hx : ComputableInPolyTime (fun c : CPar => c.1.x) encCPar QTMTInst.encFVec :=
    (show ComputableInPolyTime (fun c : CPar => (QTMTInst.equivTuple c.1).2.2.2.2.2.2.2.2.2.1) _ _
      by polytime)
  have hy : ComputableInPolyTime (fun c : CPar => c.1.y) encCPar QTMTInst.encFVec :=
    (show ComputableInPolyTime (fun c : CPar => (QTMTInst.equivTuple c.1).2.2.2.2.2.2.2.2.2.2.1) _ _
      by polytime)
  have hb : ComputableInPolyTime (fun c : CPar => c.1.budget) encCPar encUnary :=
    (show ComputableInPolyTime (fun c : CPar => (QTMTInst.equivTuple c.1).2.2.2.2.2.2.2.2.2.2.2) _ _
      by polytime)
  have hdl : ComputableInPolyTime (fun c : CPar => c.1.dims.length) encCPar encUnary := by
    have := qDims_polyTime.comp hJ
    exact (show ComputableInPolyTime (fun c : CPar => (c.1.dims).length) _ _ by polytime)
  have hcv := cvec_polyTime k
  have hcr := crep_polyTime k
  have c0 := cdim_polyTime k 0
  have c1 := cdim_polyTime k 1
  have c2 := cdim_polyTime k 2
  have o0 := (oi_polyTime 0).comp hJ
  have o1 := (oi_polyTime 1).comp hJ
  have o2 := (oi_polyTime 2).comp hJ
  have hdims := qDims_polyTime.comp hJ
  have hcd : ComputableInPolyTime (fun c : CPar => cdims c.1 k c.2.2.1) encCPar
      (encList encUnary) := by
    simp only [cdims_eq, QTMTInst.d]
    polytime
  have hR : ComputableInPolyTime (fun c : CPar => c.1.reps.map
      (crep c.1 k c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)) encCPar (encList (encList encFMat)) :=
    ComputableInPolyTime.mapWith (f := fun x : CPar × List FMat =>
      crep x.1.1 k x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) hcr
      ComputableInPolyTime.id' hreps
  have hNv : ComputableInPolyTime (fun c : CPar => c.1.N.map (cvec c.1 k c.2.1 c.2.2.1 c.2.2.2.2))
      encCPar (encList encFVec) :=
    ComputableInPolyTime.mapWith (f := fun x : CPar × FVec =>
      cvec x.1.1 k x.1.2.1 x.1.2.2.1 x.1.2.2.2.2 x.2) hcv ComputableInPolyTime.id' hN
  have hCv : ComputableInPolyTime (fun c : CPar => c.1.c.map (cvec c.1 k c.2.1 c.2.2.1 c.2.2.2.2))
      encCPar (encList encFVec) :=
    ComputableInPolyTime.mapWith (f := fun x : CPar × FVec =>
      cvec x.1.1 k x.1.2.1 x.1.2.2.1 x.1.2.2.2.2 x.2) hcv ComputableInPolyTime.id' hc
  have hXv : ComputableInPolyTime (fun c : CPar => cvec c.1 k c.2.1 c.2.2.1 c.2.2.2.2 c.1.x)
      encCPar encFVec :=
    hcv.comp (g := fun c : CPar => (c, c.1.x)) (ComputableInPolyTime.id'.prod hx)
  have hYv : ComputableInPolyTime (fun c : CPar => cvec c.1 k c.2.1 c.2.2.1 c.2.2.2.2 c.1.y)
      encCPar encFVec :=
    hcv.comp (g := fun c : CPar => (c, c.1.y)) (ComputableInPolyTime.id'.prod hy)
  have hSB : ComputableInPolyTime (fun c : CPar => FpLA.spanBasis c.1.field.p
      (cdim c.1 k c.2.2.1 0 * cdim c.1 k c.2.2.1 1 * cdim c.1 k c.2.2.1 2)
      (c.1.N.map (cvec c.1 k c.2.1 c.2.2.1 c.2.2.2.2))) encCPar (encList encFVec) :=
    GroupIso.GroupIsoSec.ModAlg.spanBasis_polyTime' hp (by polytime) hNv
  have hB : ComputableInPolyTime (fun c : CPar =>
      if c.1.dims.length = 6 then c.1.budget else c.1.budget * c.1.budget) encCPar encUnary := by
    polytime
  unfold childT
  exact hf.prod (hm.prod (hg.prod (hcd.prod (hR.prod ((ComputableInPolyTime.const _).prod
    ((ComputableInPolyTime.const _).prod (hSB.prod (hCv.prod (hXv.prod (hYv.prod hB))))))))))

theorem childInst_polyTime (k : ℕ) : ComputableInPolyTime
    (fun c : CPar => childInst c.1 k c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) encCPar QTMTInst.enc := by
  simp only [childInst_eq]
  have hs : ComputableInPolyTime QTMTInst.equivTuple.symm encQT QTMTInst.enc :=
    ComputableInPolyTime.of_eq fun t => by
      simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact hs.comp (childT_polyTime k)

end GroupIso.W4Deep
