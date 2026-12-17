import GroupIso.Deg2.R4b.W5Inst
import GroupIso.Deg2.Alg2.FpArithPolyTime

/-!
# Step L2: the classical instance from the recognition in polynomial time

`buildOut_polyTime`: the instance, the matrices and the coordinate change of `buildOut`
(`Deg2/R4b/W5Inst.lean`) are computable in polynomial time from the call and the output of the
recognition. The computable forms of `Deg2/R4b/W5Comp.lean` are certified first.
-/

namespace GroupIso.W5R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.W3R4 Turing.MultiTapeTM ComputableInPolyTime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem dimSum_polyTime' {l : γ → List ℕ} (hl : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun a => dimSum (l a)) enc encUnary :=
  dimSum_polyTime.comp hl

end Compositional

theorem offsL_polyTime : ComputableInPolyTime (fun q : List ℕ × ℕ => offsL q.1 q.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold offsL; polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem offsL_polyTime' {l : γ → List ℕ} {t : γ → ℕ}
    (hl : ComputableInPolyTime l enc (encList encUnary)) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => offsL (l a) (t a)) enc encUnary :=
  offsL_polyTime.comp (g := fun a => (l a, t a)) (hl.prod ht)

end Compositional

theorem pieceL_polyTime : ComputableInPolyTime (fun q : List ℕ × ℕ => pieceL q.1 q.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold pieceL; polytime

/-- The encoding of the flat data. -/
abbrev encPar : Par ↪ List Bool :=
  encPair (encList encUnary) (encPair (encList encUnary) (encPair (encList (encList encUnary))
    (encList encUnary)))

/-- The encoding of factors as triples. -/
abbrev encTri : Tri ↪ List Bool := encPair encUnary (encPair encBool encUnary)

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem pieceL_polyTime' {l : γ → List ℕ} {t : γ → ℕ}
    (hl : ComputableInPolyTime l enc (encList encUnary)) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => pieceL (l a) (t a)) enc encUnary :=
  pieceL_polyTime.comp (g := fun a => (l a, t a)) (hl.prod ht)

end Compositional

theorem mapLd_polyTime : ComputableInPolyTime (fun q : List ℕ × List ℕ => mapLd q.1 q.2)
    (encPair (encList encUnary) (encList encUnary)) (encList encUnary) := by
  unfold mapLd; polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem mapLd_polyTime' {ld l : γ → List ℕ}
    (h1 : ComputableInPolyTime ld enc (encList encUnary))
    (h2 : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun a => mapLd (ld a) (l a)) enc (encList encUnary) :=
  mapLd_polyTime.comp (g := fun a => (ld a, l a)) (h1.prod h2)

end Compositional

theorem szF_polyTime : ComputableInPolyTime (fun q : Par × ℕ => szF q.1 q.2)
    (encPair encPar encUnary) (encList encUnary) := by
  unfold szF; polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem szF_polyTime' {par : γ → Par} {i : γ → ℕ}
    (hp : ComputableInPolyTime par enc encPar) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => szF (par a) (i a)) enc (encList encUnary) :=
  szF_polyTime.comp (g := fun a => (par a, i a)) (hp.prod hi)

end Compositional

theorem labAt_polyTime : ComputableInPolyTime
    (fun q : List (List ℕ) × ℕ × ℕ => labAt q.1 q.2.1 q.2.2)
    (encPair (encList (encList encUnary)) (encPair encUnary encUnary)) encUnary := by
  have h1 : ComputableInPolyTime (fun x : List ℕ × ℕ => x.1.getD x.2 0)
      (encPair (encList encUnary) encUnary) encUnary := by polytime
  have h2 : ComputableInPolyTime (fun q : List (List ℕ) × ℕ × ℕ => (q.1.getD q.2.1 [], q.2.2))
      (encPair (encList (encList encUnary)) (encPair encUnary encUnary))
      (encPair (encList encUnary) encUnary) := by polytime
  exact h1.comp h2

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem labAt_polyTime' {bl : γ → List (List ℕ)} {i t : γ → ℕ}
    (h1 : ComputableInPolyTime bl enc (encList (encList encUnary)))
    (h2 : ComputableInPolyTime i enc encUnary) (h3 : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => labAt (bl a) (i a) (t a)) enc encUnary :=
  labAt_polyTime.comp (g := fun a => (bl a, i a, t a)) (h1.prod (h2.prod h3))

end Compositional

theorem pcT_polyTime : ComputableInPolyTime (fun q : (Par × Tri) × ℕ => pcT q.1.1 q.1.2 q.2)
    (encPair (encPair encPar encTri) encUnary) (encList encTri) := by
  unfold pcT; polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem pcT_polyTime' {par : γ → Par} {f : γ → Tri} {t : γ → ℕ}
    (hp : ComputableInPolyTime par enc encPar) (hf : ComputableInPolyTime f enc encTri)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => pcT (par a) (f a) (t a)) enc (encList encTri) :=
  pcT_polyTime.comp (g := fun a => ((par a, f a), t a)) ((hp.prod hf).prod ht)

end Compositional

theorem exp1_polyTime : ComputableInPolyTime (fun q : Par × Tri => exp1 q.1 q.2)
    (encPair encPar encTri) (encList (encList encTri)) := by
  unfold exp1
  exact mapWithInput (f := fun (q : Par × Tri) (t : ℕ) => pcT q.1 q.2 t) (by polytime)
    (by polytime)

theorem exp2r_polyTime : ComputableInPolyTime
    (fun q : (Par × Tri × Tri) × ℕ => exp2r q.1.1 q.1.2.1 q.1.2.2 q.2)
    (encPair (encPair encPar (encPair encTri encTri)) encUnary) (encList (encList encTri)) := by
  unfold exp2r
  exact mapWithInput (f := fun (q : (Par × Tri × Tri) × ℕ) (s : ℕ) =>
    pcT q.1.1 q.1.2.1 q.2 ++ pcT q.1.1 q.1.2.2 s) (by polytime) (by polytime)

theorem exp2_polyTime : ComputableInPolyTime (fun q : Par × Tri × Tri => exp2 q.1 q.2.1 q.2.2)
    (encPair encPar (encPair encTri encTri)) (encList (encList encTri)) := by
  unfold exp2
  exact flatMapWithInput (f := fun (q : Par × Tri × Tri) (t : ℕ) => exp2r q.1 q.2.1 q.2.2 t)
    (by polytime) exp2r_polyTime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem exp1_polyTime' {par : γ → Par} {f : γ → Tri}
    (hp : ComputableInPolyTime par enc encPar) (hf : ComputableInPolyTime f enc encTri) :
    ComputableInPolyTime (fun a => exp1 (par a) (f a)) enc (encList (encList encTri)) :=
  exp1_polyTime.comp (g := fun a => (par a, f a)) (hp.prod hf)

@[fun_prop]
theorem exp2_polyTime' {par : γ → Par} {f g : γ → Tri}
    (hp : ComputableInPolyTime par enc encPar) (hf : ComputableInPolyTime f enc encTri)
    (hg : ComputableInPolyTime g enc encTri) :
    ComputableInPolyTime (fun a => exp2 (par a) (f a) (g a)) enc (encList (encList encTri)) :=
  exp2_polyTime.comp (g := fun a => (par a, f a, g a)) (hp.prod (hf.prod hg))

end Compositional

theorem expCT_polyTime : ComputableInPolyTime (fun q : Par × List Tri => expCT q.1 q.2)
    (encPair encPar (encList encTri)) (encList (encList encTri)) := by
  unfold expCT; polytime

theorem expST_polyTime : ComputableInPolyTime (fun q : Par × List (List Tri) => expST q.1 q.2)
    (encPair encPar (encList (encList encTri))) (encList (encList encTri)) := by
  unfold expST
  exact flatMapWithInput (f := fun (q : Par × List (List Tri)) (c : List Tri) => expCT q.1 c)
    (by polytime) (expCT_polyTime.comp (g := fun q : (Par × List (List Tri)) × List Tri =>
      (q.1.1, q.2)) (by polytime))

theorem facIdx_polyTime : ComputableInPolyTime (fun q : List Tri × ℕ => facIdx q.1 q.2)
    (encPair (encList encTri) encUnary) encUnary := by
  have h1 : ComputableInPolyTime (fun x : Tri => x.1) encTri encUnary := by polytime
  have h2 : ComputableInPolyTime (fun q : List Tri × ℕ => q.1.getD q.2 (0, false, 0))
      (encPair (encList encTri) encUnary) encTri := by polytime
  exact h1.comp h2

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem facIdx_polyTime' {c : γ → List Tri} {j : γ → ℕ}
    (h1 : ComputableInPolyTime c enc (encList encTri)) (h2 : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => facIdx (c a) (j a)) enc encUnary :=
  facIdx_polyTime.comp (g := fun a => (c a, j a)) (h1.prod h2)

end Compositional

theorem dimAt_polyTime : ComputableInPolyTime
    (fun q : (List ℕ × List Tri) × ℕ => dimAt q.1.1 q.1.2 q.2)
    (encPair (encPair (encList encUnary) (encList encTri)) encUnary) encUnary := by
  have h1 : ComputableInPolyTime (fun x : List ℕ × ℕ => x.1.getD x.2 0)
      (encPair (encList encUnary) encUnary) encUnary := by polytime
  have h2 : ComputableInPolyTime (fun q : (List ℕ × List Tri) × ℕ => (q.1.1, facIdx q.1.2 q.2))
      (encPair (encPair (encList encUnary) (encList encTri)) encUnary)
      (encPair (encList encUnary) encUnary) := by polytime
  exact h1.comp h2

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem dimAt_polyTime' {dims : γ → List ℕ} {c : γ → List Tri} {j : γ → ℕ}
    (h1 : ComputableInPolyTime dims enc (encList encUnary))
    (h2 : ComputableInPolyTime c enc (encList encTri)) (h3 : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => dimAt (dims a) (c a) (j a)) enc encUnary :=
  dimAt_polyTime.comp (g := fun a => ((dims a, c a), j a)) ((h1.prod h2).prod h3)

end Compositional

theorem cdT_polyTime : ComputableInPolyTime (fun q : List ℕ × List Tri => cdT q.1 q.2)
    (encPair (encList encUnary) (encList encTri)) encUnary := by
  unfold cdT; polytime

theorem cdL_polyTime : ComputableInPolyTime (fun q : List ℕ × List (List Tri) => cdL q.1 q.2)
    (encPair (encList encUnary) (encList (encList encTri))) (encList encUnary) := by
  unfold cdL
  exact mapWithInput (f := fun (q : List ℕ × List (List Tri)) (c : List Tri) => cdT q.1 c)
    (by polytime) (cdT_polyTime.comp (g := fun q : (List ℕ × List (List Tri)) × List Tri =>
      (q.1.1, q.2)) (by polytime))

/-- The encoding of the arguments of `src2`. -/
abbrev encS2 : S2 ↪ List Bool :=
  encPair (encPair (encList encUnary) (encList encUnary)) (encPair encUnary encUnary)

theorem s2t_polyTime : ComputableInPolyTime s2t encS2 encUnary := by unfold s2t; polytime

section Compositional
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem s2t_polyTime' {q : γ → S2} (h : ComputableInPolyTime q enc encS2) :
    ComputableInPolyTime (fun a => s2t (q a)) enc encUnary := s2t_polyTime.comp h
end Compositional

theorem s2k1_polyTime : ComputableInPolyTime s2k1 encS2 encUnary := by unfold s2k1; polytime

section Compositional
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem s2k1_polyTime' {q : γ → S2} (h : ComputableInPolyTime q enc encS2) :
    ComputableInPolyTime (fun a => s2k1 (q a)) enc encUnary := s2k1_polyTime.comp h
end Compositional

theorem s2st_polyTime : ComputableInPolyTime s2st encS2 encUnary := by unfold s2st; polytime

section Compositional
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem s2st_polyTime' {q : γ → S2} (h : ComputableInPolyTime q enc encS2) :
    ComputableInPolyTime (fun a => s2st (q a)) enc encUnary := s2st_polyTime.comp h
end Compositional

theorem s2s_polyTime : ComputableInPolyTime s2s encS2 encUnary := by unfold s2s; polytime

section Compositional
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem s2s_polyTime' {q : γ → S2} (h : ComputableInPolyTime q enc encS2) :
    ComputableInPolyTime (fun a => s2s (q a)) enc encUnary := s2s_polyTime.comp h
end Compositional

theorem s2r_polyTime : ComputableInPolyTime s2r encS2 encUnary := by unfold s2r; polytime

section Compositional
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem s2r_polyTime' {q : γ → S2} (h : ComputableInPolyTime q enc encS2) :
    ComputableInPolyTime (fun a => s2r (q a)) enc encUnary := s2r_polyTime.comp h
end Compositional

theorem s2k2_polyTime : ComputableInPolyTime s2k2 encS2 encUnary := by unfold s2k2; polytime

section Compositional
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem s2k2_polyTime' {q : γ → S2} (h : ComputableInPolyTime q enc encS2) :
    ComputableInPolyTime (fun a => s2k2 (q a)) enc encUnary := s2k2_polyTime.comp h
end Compositional

theorem src2_polyTime : ComputableInPolyTime src2 encS2 encUnary := by unfold src2; polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem src2_polyTime' {q : γ → S2} (h : ComputableInPolyTime q enc encS2) :
    ComputableInPolyTime (fun a => src2 (q a)) enc encUnary :=
  src2_polyTime.comp h

@[fun_prop]
theorem cdL_polyTime' {dims : γ → List ℕ} {sh : γ → List (List Tri)}
    (h1 : ComputableInPolyTime dims enc (encList encUnary))
    (h2 : ComputableInPolyTime sh enc (encList (encList encTri))) :
    ComputableInPolyTime (fun a => cdL (dims a) (sh a)) enc (encList encUnary) :=
  cdL_polyTime.comp (g := fun a => (dims a, sh a)) (h1.prod h2)

end Compositional

theorem srcCT_polyTime : ComputableInPolyTime (fun q : (Par × List Tri) × ℕ => srcCT q.1.1 q.1.2 q.2)
    (encPair (encPair encPar (encList encTri)) encUnary) encUnary := by
  unfold srcCT; polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem srcCT_polyTime' {par : γ → Par} {c : γ → List Tri} {k : γ → ℕ}
    (h1 : ComputableInPolyTime par enc encPar)
    (h2 : ComputableInPolyTime c enc (encList encTri)) (h3 : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => srcCT (par a) (c a) (k a)) enc encUnary :=
  srcCT_polyTime.comp (g := fun a => ((par a, c a), k a)) ((h1.prod h2).prod h3)

end Compositional

theorem srcSF_polyTime : ComputableInPolyTime
    (fun q : (Par × List (List Tri)) × ℕ => srcSF q.1.1 q.1.2 q.2)
    (encPair (encPair encPar (encList (encList encTri))) encUnary) encUnary := by
  unfold srcSF; polytime

/-! ### The recognition output and the call -/

theorem recTuple_polyTime : ComputableInPolyTime RecOut.equivTuple RecOut.enc RecOut.encT :=
  of_eq fun _ => rfl

theorem rcp_polyTime : ComputableInPolyTime (fun o : RecOut => o.cp) RecOut.enc
    CentralProductPres.enc := by
  have h := recTuple_polyTime
  exact (show ComputableInPolyTime (fun o : RecOut => (RecOut.equivTuple o).1) _ _ by polytime)

theorem rlabs_polyTime : ComputableInPolyTime (fun o : RecOut => o.labs) RecOut.enc
    (encList (encPair encUnary encBool)) := by
  have h := recTuple_polyTime
  exact (show ComputableInPolyTime (fun o : RecOut => (RecOut.equivTuple o).2.1) _ _ by polytime)

theorem rldims_polyTime : ComputableInPolyTime (fun o : RecOut => o.ldims) RecOut.enc
    (encList encUnary) := by
  have h := recTuple_polyTime
  exact (show ComputableInPolyTime (fun o : RecOut => (RecOut.equivTuple o).2.2.1) _ _ by polytime)

theorem rlcoords_polyTime : ComputableInPolyTime (fun o : RecOut => o.lcoords) RecOut.enc
    (encList QTMTInst.encFMat) := by
  have h := recTuple_polyTime
  exact (show ComputableInPolyTime (fun o : RecOut => (RecOut.equivTuple o).2.2.2.1) _ _ by
    polytime)

theorem rbl_polyTime : ComputableInPolyTime (fun o : RecOut => o.bl) RecOut.enc
    (encList (encList encUnary)) := by
  have h := recTuple_polyTime
  exact (show ComputableInPolyTime (fun o : RecOut => (RecOut.equivTuple o).2.2.2.2.1) _ _ by
    polytime)

theorem rE_polyTime : ComputableInPolyTime (fun o : RecOut => o.E) RecOut.enc
    (encList QTMTInst.encFMat) := by
  have h := recTuple_polyTime
  exact (show ComputableInPolyTime (fun o : RecOut => (RecOut.equivTuple o).2.2.2.2.2.1) _ _ by
    polytime)

theorem rEinv_polyTime : ComputableInPolyTime (fun o : RecOut => o.Einv) RecOut.enc
    (encList QTMTInst.encFMat) := by
  have h := recTuple_polyTime
  exact (show ComputableInPolyTime (fun o : RecOut => (RecOut.equivTuple o).2.2.2.2.2.2.1) _ _ by
    polytime)

theorem rRg_polyTime : ComputableInPolyTime (fun o : RecOut => o.Rg) RecOut.enc
    (encList (encList QTMTInst.encFMat)) := by
  have h := recTuple_polyTime
  exact (show ComputableInPolyTime (fun o : RecOut => (RecOut.equivTuple o).2.2.2.2.2.2.2.1) _ _
    by polytime)

theorem rXs_polyTime : ComputableInPolyTime (fun o : RecOut => o.Xs) RecOut.enc
    (encList QTMTInst.encFMat) := by
  have h := recTuple_polyTime
  exact (show ComputableInPolyTime (fun o : RecOut => (RecOut.equivTuple o).2.2.2.2.2.2.2.2) _ _
    by polytime)

/-- The encoding of the inputs of `buildOut`. -/
noncomputable abbrev encIn : CallSt × RecOut ↪ List Bool := encPair encCallSt RecOut.enc

theorem qtup_polyTime : ComputableInPolyTime (fun q : CallSt × RecOut => QTMTInst.equivTuple q.1.1)
    encIn encQT :=
  tupleC_polyTime.comp (fst _ _)

theorem q1_polyTime : ComputableInPolyTime (fun q : CallSt × RecOut => q.1.1) encIn
    QTMTInst.enc :=
  (fst _ _).comp (fst _ _)

theorem q2_polyTime : ComputableInPolyTime (fun q : CallSt × RecOut => q.2) encIn RecOut.enc :=
  snd _ _

theorem kinds_polyTime : ComputableInPolyTime (fun q : CallSt × RecOut => q.1.2.1) encIn
    (encList encUnary) := by
  polytime

theorem parOf_polyTime : ComputableInPolyTime (fun q : CallSt × RecOut => parOf q.1 q.2) encIn
    encPar :=
  (qdims_polyTime.comp q1_polyTime).prod (kinds_polyTime.prod
    ((rbl_polyTime.comp q2_polyTime).prod (rldims_polyTime.comp q2_polyTime)))

/-! ### The change of basis and the coordinate change -/

/-- One basis matrix of the change of basis: `E_i` (or `E_i⁻¹`) for an active module, the
identity for an auxiliary one. -/
def eSel (p : ℕ) (dims kinds : List ℕ) (Es : List FMat) (i : ℕ) : FMat :=
  if 0 < kinds.getD i 0 then FpA.idMatP p (dims.getD i 0) else Es.getD i []

/-- The basis matrices of all modules. -/
def eList (p : ℕ) (dims kinds : List ℕ) (Es : List FMat) : List FMat :=
  (List.range dims.length).map (eSel p dims kinds Es)

theorem eSel_polyTime : ComputableInPolyTime
    (fun q : (ℕ × List ℕ × List ℕ × List FMat) × ℕ => eSel q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (encPair (encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary)
      (encList QTMTInst.encFMat)))) encUnary) QTMTInst.encFMat := by
  unfold eSel; polytime

theorem eList_polyTime : ComputableInPolyTime
    (fun q : ℕ × List ℕ × List ℕ × List FMat => eList q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary)
      (encList QTMTInst.encFMat)))) (encList QTMTInst.encFMat) := by
  unfold eList
  exact mapWithInput (f := fun (q : ℕ × List ℕ × List ℕ × List FMat) (i : ℕ) =>
    eSel q.1 q.2.1 q.2.2.1 q.2.2.2 i) (by polytime) eSel_polyTime

theorem T0_eq (φ : CallSt) (o : RecOut) : T0 φ o = FpA.tensorMatP φ.1.field.p φ.1.x.length φ.1.dims
    (eList φ.1.field.p φ.1.dims φ.2.1 o.E) (eList φ.1.field.p φ.1.dims φ.2.1 o.Einv)
    (FpA.shapeT φ.1.shape) := by
  unfold T0 R1.tInvOf adOf eList eSel
  simp only [List.map_map]
  congr 1 <;> refine List.map_congr_left fun i _ => ?_ <;>
    simp only [Function.comp_apply] <;>
    by_cases hk : kindOf φ i = 0
  · have hk' : ¬ (0 < φ.2.1.getD i 0) := by unfold kindOf at hk; omega
    rw [ite_eq_left hk, ite_eq_right hk']
  · have hk' : 0 < φ.2.1.getD i 0 := by unfold kindOf at hk; omega
    rw [ite_eq_right hk, ite_eq_left hk']; rfl
  · have hk' : ¬ (0 < φ.2.1.getD i 0) := by unfold kindOf at hk; omega
    rw [ite_eq_left hk, ite_eq_right hk']
  · have hk' : 0 < φ.2.1.getD i 0 := by unfold kindOf at hk; omega
    rw [ite_eq_right hk, ite_eq_left hk']; rfl

theorem T0_polyTime : ComputableInPolyTime (fun q : CallSt × RecOut => T0 q.1 q.2) encIn
    QTMTInst.encFMat := by
  have hp := qp_polyTime.comp q1_polyTime
  have hx : ComputableInPolyTime (fun q : CallSt × RecOut => q.1.1.x.length) encIn encUnary :=
    (show ComputableInPolyTime (fun I : QTMTInst => I.x.length) QTMTInst.enc encUnary by
      have := qx_polyTime; polytime).comp q1_polyTime
  have hd := qdims_polyTime.comp q1_polyTime
  have hk := kinds_polyTime
  have hE : ComputableInPolyTime (fun q : CallSt × RecOut =>
      eList q.1.1.field.p q.1.1.dims q.1.2.1 q.2.E) encIn (encList QTMTInst.encFMat) :=
    eList_polyTime.comp (g := fun q : CallSt × RecOut => (q.1.1.field.p, q.1.1.dims, q.1.2.1, q.2.E))
      (hp.prod (hd.prod (hk.prod (rE_polyTime.comp q2_polyTime))))
  have hEi : ComputableInPolyTime (fun q : CallSt × RecOut =>
      eList q.1.1.field.p q.1.1.dims q.1.2.1 q.2.Einv) encIn (encList QTMTInst.encFMat) :=
    eList_polyTime.comp (g := fun q : CallSt × RecOut =>
      (q.1.1.field.p, q.1.1.dims, q.1.2.1, q.2.Einv))
      (hp.prod (hd.prod (hk.prod (rEinv_polyTime.comp q2_polyTime))))
  have hsh : ComputableInPolyTime (fun q : CallSt × RecOut => FpA.shapeT q.1.1.shape) encIn
      FpA.encShapeT := by
    have ht := qtup_polyTime
    exact (show ComputableInPolyTime (fun q : CallSt × RecOut =>
      (QTMTInst.equivTuple q.1.1).2.2.2.2.2.1) encIn FpA.encShapeT by polytime)
  have e : (fun q : CallSt × RecOut => T0 q.1 q.2) = fun q => FpA.tensorMatP q.1.1.field.p
      q.1.1.x.length q.1.1.dims (eList q.1.1.field.p q.1.1.dims q.1.2.1 q.2.E)
        (eList q.1.1.field.p q.1.1.dims q.1.2.1 q.2.Einv) (FpA.shapeT q.1.1.shape) :=
    funext fun q => T0_eq q.1 q.2
  rw [e]
  exact FpA.tensorMatP_polyTime' hp hx hd hE hEi hsh

theorem xlen_polyTime : ComputableInPolyTime (fun q : CallSt × RecOut => q.1.1.x.length) encIn
    encUnary :=
  (show ComputableInPolyTime (fun I : QTMTInst => I.x.length) QTMTInst.enc encUnary by
    have := qx_polyTime; polytime).comp q1_polyTime

theorem shT_polyTime : ComputableInPolyTime (fun q : CallSt × RecOut =>
    q.1.1.shape.map (List.map toTri)) encIn (encList (encList encTri)) := by
  have ht := qtup_polyTime
  exact (show ComputableInPolyTime (fun q : CallSt × RecOut =>
    (QTMTInst.equivTuple q.1.1).2.2.2.2.2.1) encIn _ by polytime)

theorem srcL_polyTime : ComputableInPolyTime (fun q : CallSt × RecOut => srcL q.1 q.2) encIn
    (encList encUnary) := by
  unfold srcL
  refine mapWithInput (encA := encUnary) (f := fun (q : CallSt × RecOut) (k : ℕ) =>
    srcSF (parOf q.1 q.2) (q.1.1.shape.map (List.map toTri)) k) ?_ ?_
  · exact (show ComputableInPolyTime (fun n : ℕ => List.range n) encUnary (encList encUnary) by
      polytime).comp xlen_polyTime
  · exact srcSF_polyTime.comp (g := fun r : (CallSt × RecOut) × ℕ =>
      ((parOf r.1.1 r.1.2, r.1.1.1.shape.map (List.map toTri)), r.2))
      (((parOf_polyTime.comp (fst _ _)).prod (shT_polyTime.comp (fst _ _))).prod (snd _ _))

theorem Tm_polyTime : ComputableInPolyTime (fun q : CallSt × RecOut => Tm q.1 q.2) encIn
    QTMTInst.encFMat := by
  unfold Tm
  refine mapWithInput (f := fun (q : CallSt × RecOut) (k : ℕ) => (T0 q.1 q.2).getD k [])
    srcL_polyTime ?_
  exact (show ComputableInPolyTime (fun r : FMat × ℕ => r.1.getD r.2 []) (encPair QTMTInst.encFMat
    encUnary) QTMTInst.encFVec by polytime).comp (g := fun r : (CallSt × RecOut) × ℕ =>
      (T0 r.1.1 r.1.2, r.2)) ((T0_polyTime.comp (fst _ _)).prod (snd _ _))

theorem mvT_polyTime : ComputableInPolyTime (fun r : (CallSt × RecOut) × FVec =>
    mvT r.1.1 r.1.2 r.2) (encPair encIn QTMTInst.encFVec) QTMTInst.encFVec := by
  unfold mvT
  exact FpA.matVecP_polyTime' ((qp_polyTime.comp q1_polyTime).comp (fst _ _))
    (xlen_polyTime.comp (fst _ _)) (Tm_polyTime.comp (fst _ _)) (snd _ _)

/-! ### The instance -/

/-- The tuple form of `instQ`. -/
def instQT (q : CallSt × RecOut) : QTMTInst.Tuple :=
  ((q.1.1.field.p, q.1.1.field.poly), nVec q.1.1 + 0, q.2.Xs.map (vecPerm q.1.1), q.2.ldims, q.2.Rg,
    expST (parOf q.1 q.2) (q.1.1.shape.map (List.map toTri)), q.1.1.P.map (mvT q.1 q.2),
    q.1.1.N.map (mvT q.1 q.2), [], mvT q.1 q.2 q.1.1.x, mvT q.1 q.2 q.1.1.y, q.1.1.budget)

theorem instQ_tuple (q : CallSt × RecOut) : QTMTInst.equivTuple (instQ q.1 q.2) = instQT q := by
  have e := expST_eq (φ := q.1) (o := q.2) q.1.1.shape
  unfold instQT
  rw [← e]
  rfl

theorem instQT_polyTime : ComputableInPolyTime instQT encIn encQT := by
  have ht := qtup_polyTime
  have h1 : ComputableInPolyTime (fun q : CallSt × RecOut => (q.1.1.field.p, q.1.1.field.poly))
      encIn (encPair encUnary (encList encUnary)) :=
    (show ComputableInPolyTime (fun q : CallSt × RecOut => (QTMTInst.equivTuple q.1.1).1) encIn _
      by polytime)
  have h2 : ComputableInPolyTime (fun q : CallSt × RecOut => nVec q.1.1 + 0) encIn encUnary :=
    (show ComputableInPolyTime (fun n : ℕ => n + 0) encUnary encUnary by polytime).comp
      (nVec_polyTime.comp q1_polyTime)
  have h3 : ComputableInPolyTime (fun q : CallSt × RecOut => q.2.Xs.map (vecPerm q.1.1)) encIn
      encPermLs :=
    mapWithInput (f := fun (q : CallSt × RecOut) (X : FMat) => vecPerm q.1.1 X)
      (rXs_polyTime.comp q2_polyTime) (vecPerm_polyTime.comp
        (g := fun r : (CallSt × RecOut) × FMat => (r.1.1.1, r.2))
        ((q1_polyTime.comp (fst _ _)).prod (snd _ _)))
  have h6 : ComputableInPolyTime (fun q : CallSt × RecOut =>
      expST (parOf q.1 q.2) (q.1.1.shape.map (List.map toTri))) encIn (encList (encList encTri)) :=
    expST_polyTime.comp (g := fun q : CallSt × RecOut =>
      (parOf q.1 q.2, q.1.1.shape.map (List.map toTri))) (parOf_polyTime.prod shT_polyTime)
  have hP : ComputableInPolyTime (fun q : CallSt × RecOut => q.1.1.P) encIn
      (encList QTMTInst.encFVec) := qP_polyTime.comp q1_polyTime
  have hN : ComputableInPolyTime (fun q : CallSt × RecOut => q.1.1.N) encIn
      (encList QTMTInst.encFVec) :=
    (show ComputableInPolyTime (fun q : CallSt × RecOut =>
      (QTMTInst.equivTuple q.1.1).2.2.2.2.2.2.2.1) encIn _ by polytime)
  have h7 : ComputableInPolyTime (fun q : CallSt × RecOut => q.1.1.P.map (mvT q.1 q.2)) encIn
      (encList QTMTInst.encFVec) :=
    mapWithInput (f := fun (q : CallSt × RecOut) (v : FVec) => mvT q.1 q.2 v) hP mvT_polyTime
  have h8 : ComputableInPolyTime (fun q : CallSt × RecOut => q.1.1.N.map (mvT q.1 q.2)) encIn
      (encList QTMTInst.encFVec) :=
    mapWithInput (f := fun (q : CallSt × RecOut) (v : FVec) => mvT q.1 q.2 v) hN mvT_polyTime
  have h9 : ComputableInPolyTime (fun q : CallSt × RecOut => mvT q.1 q.2 q.1.1.x) encIn
      QTMTInst.encFVec :=
    mvT_polyTime.comp (g := fun q : CallSt × RecOut => (q, q.1.1.x)) (id'.prod
      (qx_polyTime.comp q1_polyTime))
  have h10 : ComputableInPolyTime (fun q : CallSt × RecOut => mvT q.1 q.2 q.1.1.y) encIn
      QTMTInst.encFVec :=
    mvT_polyTime.comp (g := fun q : CallSt × RecOut => (q, q.1.1.y)) (id'.prod
      (qy_polyTime.comp q1_polyTime))
  exact h1.prod (h2.prod (h3.prod ((rldims_polyTime.comp q2_polyTime).prod
    ((rRg_polyTime.comp q2_polyTime).prod (h6.prod (h7.prod (h8.prod ((const _).prod
      (h9.prod (h10.prod (qbud_polyTime.comp q1_polyTime)))))))))))

theorem instQ_polyTime : ComputableInPolyTime (fun q : CallSt × RecOut => instQ q.1 q.2) encIn
    QTMTInst.enc := by
  have hS : ComputableInPolyTime QTMTInst.equivTuple.symm encQT QTMTInst.enc :=
    of_eq fun t => by simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have e : (fun q : CallSt × RecOut => instQ q.1 q.2) =
      fun q => QTMTInst.equivTuple.symm (instQT q) := by
    funext q; rw [← instQ_tuple, Equiv.symm_apply_apply]
  rw [e]
  exact hS.comp instQT_polyTime

/-- The encoding of the tuple form of classical instances. -/
noncomputable abbrev encCT : QTMTInst × CentralProductPres × List (ℕ × Bool) × List (ℕ × FMat) ↪
    List Bool :=
  encPair QTMTInst.enc (encPair CentralProductPres.enc (encPair
    (encList (encPair encUnary encBool)) (encList (encPair encUnary QTMTInst.encFMat))))

theorem instC_polyTime : ComputableInPolyTime (fun q : CallSt × RecOut => instC q.1 q.2) encIn
    ClassicalQTMTInst.enc := by
  have hS : ComputableInPolyTime ClassicalQTMTInst.equivTuple.symm encCT ClassicalQTMTInst.enc :=
    of_eq fun t => by
      simp only [ClassicalQTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hc : ComputableInPolyTime (fun q : CallSt × RecOut => q.2.lcoords.map fun C => ((0 : ℕ), C))
      encIn (encList (encPair encUnary QTMTInst.encFMat)) :=
    (show ComputableInPolyTime (fun l : List FMat => l.map fun C => ((0 : ℕ), C))
      (encList QTMTInst.encFMat) (encList (encPair encUnary QTMTInst.encFMat)) by polytime).comp
      (rlcoords_polyTime.comp q2_polyTime)
  exact hS.comp (g := fun q : CallSt × RecOut => (instQ q.1 q.2, q.2.cp, q.2.labs,
    q.2.lcoords.map fun C => ((0 : ℕ), C))) (instQ_polyTime.prod
      ((rcp_polyTime.comp q2_polyTime).prod ((rlabs_polyTime.comp q2_polyTime).prod hc)))

/-- **Step L2 from the recognition is computable in polynomial time.** -/
theorem buildOut_polyTime : ComputableInPolyTime (fun q : CallSt × RecOut => buildOut q.1 q.2)
    encIn (encPair ClassicalQTMTInst.enc (encPair (encList QTMTInst.encFMat) QTMTInst.encFMat)) :=
  instC_polyTime.prod ((rXs_polyTime.comp q2_polyTime).prod Tm_polyTime)

end GroupIso.W5R4
