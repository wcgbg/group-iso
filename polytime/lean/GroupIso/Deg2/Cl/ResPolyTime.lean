import GroupIso.Deg2.Cl.ResDefs

/-!
# Step C5: polynomial time of the residual instance

`resAT` (`Cl/ResDefs.lean`) is computed in time polynomial in the encoded instance, reduction and
projected answer: it composes list arithmetic over `F_p`, the evaluation of one straight-line
program on permutations and matrices (`ModAlg.matOps_evalL_polyTime`) and one linear system per
generator. `resAlg_polyTime` adds the algorithm of `prop:affine-transporter-flag`.
-/

namespace GroupIso.Deg2.Cl

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.GroupIsoSec.CohomAlg3 GroupIso.GroupIsoSec.ModAlg GroupIso.Classical

/-- The encoding of kernel summands. -/
abbrev encKS : Option (ℕ × Bool) × ℕ × FMat ↪ List Bool :=
  encPair (encOption (encPair encUnary encBool)) (encPair encUnary QTMTInst.encFMat)

theorem getKS_polyTime : ComputableInPolyTime
    (fun x : List (Option (ℕ × Bool) × ℕ × FMat) × ℕ => x.1.getD x.2 ks0)
    (encPair (encList encKS) encUnary) encKS := by
  polytime

theorem kTy_polyTime : ComputableInPolyTime
    (fun x : List (Option (ℕ × Bool) × ℕ × FMat) × ℕ => kTy x.1 x.2)
    (encPair (encList encKS) encUnary) (encOption (encPair encUnary encBool)) :=
  (fst _ _).comp getKS_polyTime

theorem kMu_polyTime : ComputableInPolyTime
    (fun x : List (Option (ℕ × Bool) × ℕ × FMat) × ℕ => kMu x.1 x.2)
    (encPair (encList encKS) encUnary) encUnary :=
  (fst _ _).comp ((snd _ _).comp getKS_polyTime)

theorem kEmb_polyTime : ComputableInPolyTime
    (fun x : List (Option (ℕ × Bool) × ℕ × FMat) × ℕ => kEmb x.1 x.2)
    (encPair (encList encKS) encUnary) QTMTInst.encFMat :=
  (snd _ _).comp ((snd _ _).comp getKS_polyTime)

theorem kU_polyTime : ComputableInPolyTime (fun x : List ℕ × Option (ℕ × Bool) => kU x.1 x.2)
    (encPair (encList encUnary) (encOption (encPair encUnary encBool))) encUnary := by
  simp only [kU_eq_elim]
  polytime

theorem trP_polyTime : ComputableInPolyTime (fun x : ℕ × FMat => trP x.1 x.2)
    (encPair encUnary QTMTInst.encFMat) QTMTInst.encFMat := by
  unfold trP
  polytime

theorem tyMat_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List FMat × Option (ℕ × Bool) => tyMat x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList QTMTInst.encFMat)
      (encOption (encPair encUnary encBool))))) QTMTInst.encFMat := by
  have := trP_polyTime
  unfold tyMat
  polytime

theorem kN_polyTime : ComputableInPolyTime
    (fun x : List ℕ × (Option (ℕ × Bool) × ℕ × FMat) => kN x.1 x.2)
    (encPair (encList encUnary) encKS) encUnary := by
  unfold kN
  have h := kU_polyTime.comp (g := fun x : List ℕ × (Option (ℕ × Bool) × ℕ × FMat) => (x.1, x.2.1))
    ((fst (encList encUnary) encKS).prod ((fst _ _).comp (snd (encList encUnary) encKS)))
  exact unary_mul' ((fst _ _).comp ((snd _ _).comp (snd (encList encUnary) encKS))) h

theorem kOff_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (Option (ℕ × Bool) × ℕ × FMat) × ℕ => kOff x.1 x.2.1 x.2.2)
    (encPair (encList encUnary) (encPair (encList encKS) encUnary)) encUnary := by
  have := kN_polyTime
  unfold kOff
  polytime

theorem kDim_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (Option (ℕ × Bool) × ℕ × FMat) => kDim x.1 x.2)
    (encPair (encList encUnary) (encList encKS)) encUnary := by
  have := kN_polyTime
  unfold kDim
  polytime

theorem copyEnt_polyTime : ComputableInPolyTime
    (fun x : ℕ × FMat × ℕ × ℕ => copyEnt x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair QTMTInst.encFMat (encPair encUnary encUnary))) encUnary := by
  unfold copyEnt
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem getKS_polyTime' {ker : γ → List (Option (ℕ × Bool) × ℕ × FMat)} {e : γ → ℕ}
    (hk : ComputableInPolyTime ker enc (encList encKS)) (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun a => (ker a).getD (e a) ks0) enc encKS :=
  getKS_polyTime.comp (g := fun a => (ker a, e a)) (hk.prod he)

@[fun_prop]
theorem kTy_polyTime' {ker : γ → List (Option (ℕ × Bool) × ℕ × FMat)} {e : γ → ℕ}
    (hk : ComputableInPolyTime ker enc (encList encKS)) (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun a => kTy (ker a) (e a)) enc (encOption (encPair encUnary encBool)) :=
  kTy_polyTime.comp (g := fun a => (ker a, e a)) (hk.prod he)

@[fun_prop]
theorem kMu_polyTime' {ker : γ → List (Option (ℕ × Bool) × ℕ × FMat)} {e : γ → ℕ}
    (hk : ComputableInPolyTime ker enc (encList encKS)) (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun a => kMu (ker a) (e a)) enc encUnary :=
  kMu_polyTime.comp (g := fun a => (ker a, e a)) (hk.prod he)

@[fun_prop]
theorem kEmb_polyTime' {ker : γ → List (Option (ℕ × Bool) × ℕ × FMat)} {e : γ → ℕ}
    (hk : ComputableInPolyTime ker enc (encList encKS)) (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun a => kEmb (ker a) (e a)) enc QTMTInst.encFMat :=
  kEmb_polyTime.comp (g := fun a => (ker a, e a)) (hk.prod he)

@[fun_prop]
theorem kU_polyTime' {dims : γ → List ℕ} {u : γ → Option (ℕ × Bool)}
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hu : ComputableInPolyTime u enc (encOption (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a => kU (dims a) (u a)) enc encUnary :=
  kU_polyTime.comp (g := fun a => (dims a, u a)) (hd.prod hu)

@[fun_prop]
theorem tyMat_polyTime' {p : γ → ℕ} {dims : γ → List ℕ} {Ms : γ → List FMat}
    {u : γ → Option (ℕ × Bool)} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hM : ComputableInPolyTime Ms enc (encList QTMTInst.encFMat))
    (hu : ComputableInPolyTime u enc (encOption (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a => tyMat (p a) (dims a) (Ms a) (u a)) enc QTMTInst.encFMat :=
  tyMat_polyTime.comp (g := fun a => (p a, dims a, Ms a, u a)) (hp.prod (hd.prod (hM.prod hu)))

@[fun_prop]
theorem kN_polyTime' {dims : γ → List ℕ} {e : γ → Option (ℕ × Bool) × ℕ × FMat}
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (he : ComputableInPolyTime e enc encKS) :
    ComputableInPolyTime (fun a => kN (dims a) (e a)) enc encUnary :=
  kN_polyTime.comp (g := fun a => (dims a, e a)) (hd.prod he)

@[fun_prop]
theorem kOff_polyTime' {dims : γ → List ℕ} {ker : γ → List (Option (ℕ × Bool) × ℕ × FMat)}
    {e : γ → ℕ} (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hk : ComputableInPolyTime ker enc (encList encKS))
    (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun a => kOff (dims a) (ker a) (e a)) enc encUnary :=
  kOff_polyTime.comp (g := fun a => (dims a, ker a, e a)) (hd.prod (hk.prod he))

@[fun_prop]
theorem kDim_polyTime' {dims : γ → List ℕ} {ker : γ → List (Option (ℕ × Bool) × ℕ × FMat)}
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hk : ComputableInPolyTime ker enc (encList encKS)) :
    ComputableInPolyTime (fun a => kDim (dims a) (ker a)) enc encUnary :=
  kDim_polyTime.comp (g := fun a => (dims a, ker a)) (hd.prod hk)

@[fun_prop]
theorem copyEnt_polyTime' {u : γ → ℕ} {A : γ → FMat} {j j' : γ → ℕ}
    (hu : ComputableInPolyTime u enc encUnary) (hA : ComputableInPolyTime A enc QTMTInst.encFMat)
    (hj : ComputableInPolyTime j enc encUnary) (hj' : ComputableInPolyTime j' enc encUnary) :
    ComputableInPolyTime (fun a => copyEnt (u a) (A a) (j a) (j' a)) enc encUnary :=
  copyEnt_polyTime.comp (g := fun a => (u a, A a, j a, j' a)) (hu.prod (hA.prod (hj.prod hj')))

end Compositional

/-- The encoding of the arguments of `resRow`. -/
abbrev encRow : (ℕ × List ℕ × List (Option (ℕ × Bool) × ℕ × FMat) × List FMat) × ℕ × ℕ ↪
    List Bool :=
  encPair (encPair encUnary (encPair (encList encUnary) (encPair (encList encKS)
    (encList QTMTInst.encFMat)))) (encPair encUnary encUnary)

theorem resRow_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List (Option (ℕ × Bool) × ℕ × FMat) × List FMat) × ℕ × ℕ =>
      resRow x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2) encRow QTMTInst.encFVec := by
  unfold resRow
  polytime

theorem resBlock_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List (Option (ℕ × Bool) × ℕ × FMat) × List FMat) × ℕ =>
      resBlock x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair (encList encUnary) (encPair (encList encKS)
      (encList QTMTInst.encFMat)))) encUnary) QTMTInst.encFMat := by
  unfold resBlock
  refine mapWithInput (by polytime) ?_
  exact resRow_polyTime.comp
    (g := fun q : ((ℕ × List ℕ × List (Option (ℕ × Bool) × ℕ × FMat) × List FMat) × ℕ) × ℕ =>
      (q.1.1, q.1.2, q.2)) (by polytime)

theorem resL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (Option (ℕ × Bool) × ℕ × FMat) × List FMat =>
      resL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList encKS)
      (encList QTMTInst.encFMat)))) QTMTInst.encFMat := by
  unfold resL
  exact flatMapWithInput (by polytime) resBlock_polyTime

theorem kcCol_polyTime : ComputableInPolyTime
    (fun x : (List ℕ × List (Option (ℕ × Bool) × ℕ × FMat) × ℕ) × ℕ × ℕ =>
      kcCol x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair (encList encUnary) (encPair (encList encKS) encUnary))
      (encPair encUnary encUnary)) QTMTInst.encFVec := by
  unfold kcCol
  polytime

theorem kcBlock_polyTime : ComputableInPolyTime
    (fun x : (List ℕ × List (Option (ℕ × Bool) × ℕ × FMat) × ℕ) × ℕ =>
      kcBlock x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair (encList encUnary) (encPair (encList encKS) encUnary)) encUnary)
    (encList QTMTInst.encFVec) := by
  unfold kcBlock
  refine mapWithInput (by polytime) ?_
  exact kcCol_polyTime.comp
    (g := fun q : ((List ℕ × List (Option (ℕ × Bool) × ℕ × FMat) × ℕ) × ℕ) × ℕ =>
      (q.1.1, q.1.2, q.2)) (by polytime)

theorem kerCols_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (Option (ℕ × Bool) × ℕ × FMat) × ℕ => kerCols x.1 x.2.1 x.2.2)
    (encPair (encList encUnary) (encPair (encList encKS) encUnary)) (encList QTMTInst.encFVec) := by
  unfold kerCols
  exact flatMapWithInput (by polytime) kcBlock_polyTime

theorem crdL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FVec × List FVec × FVec =>
      crdL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFVec)
      (encPair (encList QTMTInst.encFVec) QTMTInst.encFVec))))) QTMTInst.encFVec := by
  unfold crdL
  polytime

theorem affP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × FVec => affP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat QTMTInst.encFVec)))
    QTMTInst.encFMat := by
  unfold affP
  polytime

theorem extP_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FVec => extP x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary QTMTInst.encFVec)) QTMTInst.encFVec := by
  unfold extP
  polytime

theorem iotaDiff_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × FVec × FVec =>
      iotaDiff x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat
      (encPair QTMTInst.encFVec QTMTInst.encFVec))))) QTMTInst.encFVec := by
  unfold iotaDiff headP
  polytime

theorem bBlock_polyTime : ComputableInPolyTime
    (fun x : (List ℕ × List (Option (ℕ × Bool) × ℕ × FMat)) × ℕ => bBlock x.1.1 x.1.2 x.2)
    (encPair (encPair (encList encUnary) (encList encKS)) encUnary) (encList encUnary) := by
  unfold bBlock
  polytime

theorem boundsL_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (Option (ℕ × Bool) × ℕ × FMat) => boundsL x.1 x.2)
    (encPair (encList encUnary) (encList encKS)) (encList encUnary) := by
  unfold boundsL
  exact flatMapWithInput (by polytime) bBlock_polyTime

theorem flagL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => flagL x.1 x.2)
    (encPair encUnary (encList encUnary)) (encList (encList QTMTInst.encFVec)) := by
  unfold flagL
  polytime

section Compositional2

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem affP_polyTime' {p D : γ → ℕ} {L : γ → FMat} {c : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hL : ComputableInPolyTime L enc QTMTInst.encFMat)
    (hc : ComputableInPolyTime c enc QTMTInst.encFVec) :
    ComputableInPolyTime (fun a => affP (p a) (D a) (L a) (c a)) enc QTMTInst.encFMat :=
  affP_polyTime.comp (g := fun a => (p a, D a, L a, c a)) (hp.prod (hD.prod (hL.prod hc)))

@[fun_prop]
theorem extP_polyTime' {p D : γ → ℕ} {x : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hx : ComputableInPolyTime x enc QTMTInst.encFVec) :
    ComputableInPolyTime (fun a => extP (p a) (D a) (x a)) enc QTMTInst.encFVec :=
  extP_polyTime.comp (g := fun a => (p a, D a, x a)) (hp.prod (hD.prod hx))

@[fun_prop]
theorem iotaDiff_polyTime' {p D dI : γ → ℕ} {iota : γ → FMat} {z x : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hdI : ComputableInPolyTime dI enc encUnary)
    (hi : ComputableInPolyTime iota enc QTMTInst.encFMat)
    (hz : ComputableInPolyTime z enc QTMTInst.encFVec)
    (hx : ComputableInPolyTime x enc QTMTInst.encFVec) :
    ComputableInPolyTime (fun a => iotaDiff (p a) (D a) (dI a) (iota a) (z a) (x a)) enc
      QTMTInst.encFVec :=
  iotaDiff_polyTime.comp (g := fun a => (p a, D a, dI a, iota a, z a, x a))
    (hp.prod (hD.prod (hdI.prod (hi.prod (hz.prod hx)))))

@[fun_prop]
theorem crdL_polyTime' {p dI D1 : γ → ℕ} {Zc B : γ → List FVec} {y : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hdI : ComputableInPolyTime dI enc encUnary)
    (hD : ComputableInPolyTime D1 enc encUnary)
    (hZ : ComputableInPolyTime Zc enc (encList QTMTInst.encFVec))
    (hB : ComputableInPolyTime B enc (encList QTMTInst.encFVec))
    (hy : ComputableInPolyTime y enc QTMTInst.encFVec) :
    ComputableInPolyTime (fun a => crdL (p a) (dI a) (D1 a) (Zc a) (B a) (y a)) enc
      QTMTInst.encFVec :=
  crdL_polyTime.comp (g := fun a => (p a, dI a, D1 a, Zc a, B a, y a))
    (hp.prod (hdI.prod (hD.prod (hZ.prod (hB.prod hy)))))

@[fun_prop]
theorem resL_polyTime' {p : γ → ℕ} {dims : γ → List ℕ}
    {ker : γ → List (Option (ℕ × Bool) × ℕ × FMat)} {Ms : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hk : ComputableInPolyTime ker enc (encList encKS))
    (hM : ComputableInPolyTime Ms enc (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun a => resL (p a) (dims a) (ker a) (Ms a)) enc QTMTInst.encFMat :=
  resL_polyTime.comp (g := fun a => (p a, dims a, ker a, Ms a)) (hp.prod (hd.prod (hk.prod hM)))

@[fun_prop]
theorem kerCols_polyTime' {dims : γ → List ℕ} {ker : γ → List (Option (ℕ × Bool) × ℕ × FMat)}
    {dI : γ → ℕ} (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hk : ComputableInPolyTime ker enc (encList encKS))
    (hdI : ComputableInPolyTime dI enc encUnary) :
    ComputableInPolyTime (fun a => kerCols (dims a) (ker a) (dI a)) enc
      (encList QTMTInst.encFVec) :=
  kerCols_polyTime.comp (g := fun a => (dims a, ker a, dI a)) (hd.prod (hk.prod hdI))

@[fun_prop]
theorem boundsL_polyTime' {dims : γ → List ℕ} {ker : γ → List (Option (ℕ × Bool) × ℕ × FMat)}
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hk : ComputableInPolyTime ker enc (encList encKS)) :
    ComputableInPolyTime (fun a => boundsL (dims a) (ker a)) enc (encList encUnary) :=
  boundsL_polyTime.comp (g := fun a => (dims a, ker a)) (hd.prod hk)

@[fun_prop]
theorem flagL_polyTime' {D1 : γ → ℕ} {bs : γ → List ℕ}
    (hD : ComputableInPolyTime D1 enc encUnary) (hb : ComputableInPolyTime bs enc (encList encUnary)) :
    ComputableInPolyTime (fun a => flagL (D1 a) (bs a)) enc (encList (encList QTMTInst.encFVec)) :=
  flagL_polyTime.comp (g := fun a => (D1 a, bs a)) (hD.prod hb)

@[fun_prop]
theorem matOps_evalL_polyTime' {p a : γ → ℕ} {gens : γ → List FMat} {P : γ → SLP}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hg : ComputableInPolyTime gens enc (encList QTMTInst.encFMat))
    (hP : ComputableInPolyTime P enc SLP.enc) :
    ComputableInPolyTime (fun x => matOps.evalL (p x, a x) (gens x) (P x)) enc
      (encList QTMTInst.encFMat) :=
  matOps_evalL_polyTime.comp (g := fun x => (((p x, a x), gens x), P x))
    (((hp.prod ha).prod hg).prod hP)

end Compositional2

/-- The encoding of the arguments of `resAT`. -/
noncomputable abbrev encResAT : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP ↪ List Bool :=
  encPair (encPair encJO encPermLs) SLP.enc

theorem affJ_polyTime : ComputableInPolyTime affJ QTMTInst.enc (encList QTMTInst.encFMat) := by
  unfold affJ
  refine mapWithInput (by polytime) ?_
  have hJ : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1) (encPair QTMTInst.enc encUnary)
      QTMTInst.enc := fst _ _
  have hl := (by polytime : ComputableInPolyTime (fun w : FVec => w.length) QTMTInst.encFVec
    encUnary)
  polytime

theorem repsE_polyTime : ComputableInPolyTime (fun x : (QTMTInst × SLP) × ℕ => repsE x.1.1 x.1.2 x.2)
    (encPair (encPair QTMTInst.enc SLP.enc) encUnary) (encList QTMTInst.encFMat) := by
  unfold repsE
  have hJ : ComputableInPolyTime (fun x : (QTMTInst × SLP) × ℕ => x.1.1)
      (encPair (encPair QTMTInst.enc SLP.enc) encUnary) QTMTInst.enc := (fst _ _).comp (fst _ _)
  polytime

theorem msOf_polyTime : ComputableInPolyTime (fun x : (QTMTInst × SLP) × ℕ => msOf x.1.1 x.1.2 x.2)
    (encPair (encPair QTMTInst.enc SLP.enc) encUnary) (encList QTMTInst.encFMat) := by
  unfold msOf
  have hJ : ComputableInPolyTime (fun x : (QTMTInst × SLP) × ℕ => x.1.1)
      (encPair (encPair QTMTInst.enc SLP.enc) encUnary) QTMTInst.enc := (fst _ _).comp (fst _ _)
  refine mapWithInput (by polytime) ?_
  exact listGetDWithInput (repsE_polyTime.comp
    (g := fun q : ((QTMTInst × SLP) × ℕ) × ℕ => ((q.1.1.1, q.1.1.2), q.2)) (by polytime))
    (by polytime) []

theorem affE_polyTime : ComputableInPolyTime (fun x : QTMTInst × SLP => affE x.1 x.2)
    (encPair QTMTInst.enc SLP.enc) (encList QTMTInst.encFMat) := by
  unfold affE
  have hJ : ComputableInPolyTime (fun x : QTMTInst × SLP => x.1) (encPair QTMTInst.enc SLP.enc)
      QTMTInst.enc := fst _ _
  have hl := (by polytime : ComputableInPolyTime (fun w : FVec => w.length) QTMTInst.encFVec
    encUnary)
  exact matOps_evalL_polyTime' (q_p' hJ) (unary_add' (hl.comp (q_x' hJ)) (const 1))
    (affJ_polyTime.comp hJ) (snd _ _)

theorem targetL_polyTime : ComputableInPolyTime (fun x : (QTMTInst × ReprRedOut) × FMat =>
    targetL x.1.1 x.1.2 x.2) (encPair encJO QTMTInst.encFMat) QTMTInst.encFVec := by
  unfold targetL
  have hJ : ComputableInPolyTime (fun x : (QTMTInst × ReprRedOut) × FMat => x.1.1)
      (encPair encJO QTMTInst.encFMat) QTMTInst.enc := (fst _ _).comp (fst _ _)
  have ho : ComputableInPolyTime (fun x : (QTMTInst × ReprRedOut) × FMat => x.1.2)
      (encPair encJO QTMTInst.encFMat) ReprRedOut.enc := (snd _ _).comp (fst _ _)
  have hl := (by polytime : ComputableInPolyTime (fun w : FVec => w.length) QTMTInst.encFVec
    encUnary)
  have hD := hl.comp (q_x' hJ)
  have hD1 := unary_add' hD (const 1)
  exact iotaDiff_polyTime' (q_p' hJ) hD (o_dimI' ho) (o_iota' ho)
    (matVecP_polyTime' (q_p' hJ) hD1 (matInvP_polyTime' (q_p' hJ) hD1 (snd _ _))
      (extP_polyTime' (q_p' hJ) hD (q_y' hJ))) (q_x' hJ)

theorem resAT_tuple_polyTime : ComputableInPolyTime
    (fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
      MTC.ATInst.equivTuple (resAT x.1.1.1 x.1.1.2 x.1.2 x.2)) encResAT MTC.Alg.encATTup := by
  have hJ : ComputableInPolyTime (fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
      x.1.1.1) encResAT QTMTInst.enc := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have ho : ComputableInPolyTime (fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
      x.1.1.2) encResAT ReprRedOut.enc := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hgs : ComputableInPolyTime (fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
      x.1.2) encResAT encPermLs := (snd _ _).comp (fst _ _)
  have hP : ComputableInPolyTime (fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
      x.2) encResAT SLP.enc := snd _ _
  have hl := (by polytime : ComputableInPolyTime (fun w : FVec => w.length) QTMTInst.encFVec
    encUnary)
  have hD := hl.comp (q_x' hJ)
  have hp := q_p' hJ
  have hdims := q_dims' hJ
  have hker := o_ker' ho
  have hD1 := kDim_polyTime' hdims hker
  have hZc := kerCols_polyTime' hdims hker (o_dimI' ho)
  have hE := affE_polyTime.comp (g := fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
    (x.1.1.1, x.2)) (hJ.prod hP)
  -- the matrices
  have hL : ComputableInPolyTime (fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
      (List.range x.1.2.length).map fun k =>
        resL x.1.1.1.field.p x.1.1.1.dims x.1.1.2.ker (msOf x.1.1.1 x.2 (k + 1)))
      encResAT (encList QTMTInst.encFMat) := by
    refine mapWithInput (by polytime) ?_
    exact resL_polyTime' (hp.comp (fst _ _)) (hdims.comp (fst _ _)) (hker.comp (fst _ _))
      (msOf_polyTime.comp (g := fun q : (((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP) × ℕ =>
        ((q.1.1.1.1, q.1.2), q.2 + 1)) ((((hJ.comp (fst _ _)).prod (hP.comp (fst _ _)))).prod
          (unary_add' (snd _ _) (const 1))))
  -- the translations
  have hc : ComputableInPolyTime (fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
      (List.range x.1.2.length).map fun k =>
        crdL x.1.1.1.field.p x.1.1.2.modI.dim (kDim x.1.1.1.dims x.1.1.2.ker)
          (kerCols x.1.1.1.dims x.1.1.2.ker x.1.1.2.modI.dim) x.1.1.2.modI.B
          (iotaDiff x.1.1.1.field.p x.1.1.1.x.length x.1.1.2.modI.dim x.1.1.2.iota
            (GroupIsoSec.CohomAlg2.matVecP x.1.1.1.field.p (x.1.1.1.x.length + 1)
              ((affE x.1.1.1 x.2).getD (k + 1) [])
              (extP x.1.1.1.field.p x.1.1.1.x.length x.1.1.1.x)) x.1.1.1.x))
      encResAT (encList QTMTInst.encFVec) := by
    refine mapWithInput (by polytime) ?_
    have f := fst encResAT encUnary
    exact crdL_polyTime' (hp.comp f) ((o_dimI' ho).comp f) (hD1.comp f) (hZc.comp f)
      ((o_BI' ho).comp f)
      (iotaDiff_polyTime' (hp.comp f) (hD.comp f) ((o_dimI' ho).comp f) ((o_iota' ho).comp f)
        (matVecP_polyTime' (hp.comp f) (unary_add' (hD.comp f) (const 1))
          (listGetDWithInput (hE.comp f) (unary_add' (snd _ _) (const 1)) [])
          (extP_polyTime' (hp.comp f) (hD.comp f) ((q_x' hJ).comp f))) ((q_x' hJ).comp f))
  have hv : ComputableInPolyTime (fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
      crdL x.1.1.1.field.p x.1.1.2.modI.dim (kDim x.1.1.1.dims x.1.1.2.ker)
        (kerCols x.1.1.1.dims x.1.1.2.ker x.1.1.2.modI.dim) x.1.1.2.modI.B
        (targetL x.1.1.1 x.1.1.2 ((affE x.1.1.1 x.2).getD 0 []))) encResAT QTMTInst.encFVec :=
    crdL_polyTime' hp (o_dimI' ho) hD1 hZc (o_BI' ho)
      (targetL_polyTime.comp (g := fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
        ((x.1.1.1, x.1.1.2), (affE x.1.1.1 x.2).getD 0 [])) ((hJ.prod ho).prod
          (listGetDWithInput hE (const 0) [])))
  have hflag := flagL_polyTime' hD1 (boundsL_polyTime' hdims hker)
  have hu : ComputableInPolyTime (fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
      (List.range (kDim x.1.1.1.dims x.1.1.2.ker)).map fun _ => ([0] : FElt)) encResAT
      QTMTInst.encFVec := by
    refine mapWithInput (range.comp hD1) ?_
    polytime
  have hd : ComputableInPolyTime (fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
      MTC.Alg.sumL x.1.1.1.dims + 1) encResAT encUnary :=
    unary_add' (MTC.Alg.sumL_polyTime' hdims) (const 1)
  have hb : ComputableInPolyTime (fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
      x.1.1.1.field.p * x.1.1.1.budget) encResAT encUnary := unary_mul' hp (q_budget' hJ)
  have hpoly : ComputableInPolyTime (fun _ : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP =>
      ([0, 1] : List ℕ)) encResAT (encList encUnary) := const _
  exact ((hp.prod hpoly).prod ((q_m' hJ).prod (hgs.prod (hD1.prod (hL.prod (hc.prod
    (hflag.prod (hu.prod (hv.prod (hd.prod hb))))))))))

theorem resAT_polyTime : ComputableInPolyTime
    (fun x : ((QTMTInst × ReprRedOut) × List (List ℕ)) × SLP => resAT x.1.1.1 x.1.1.2 x.1.2 x.2)
    encResAT MTC.ATInst.enc := by
  have hs : ComputableInPolyTime MTC.ATInst.equivTuple.symm MTC.Alg.encATTup MTC.ATInst.enc :=
    of_eq fun t => by rw [MTC.ATInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have h := hs.comp resAT_tuple_polyTime
  convert h using 1
  funext x
  exact (MTC.ATInst.equivTuple.symm_apply_apply _).symm

/-- **The residual step in polynomial time**, given a polynomial-time algorithm for
`prop:affine-transporter-flag`. -/
theorem resAlg_polyTime {atA : MTC.ATInst → TransOut}
    (hat : ComputableInPolyTime atA MTC.ATInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (resAlg atA) encResIn QTMTInst.encOut := by
  unfold resAlg
  have hJ : ComputableInPolyTime (fun x : QTMTInst × ReprRedOut × (TransOut × SLP) => x.1)
      encResIn QTMTInst.enc := fst _ _
  have hpr : ComputableInPolyTime (fun x : QTMTInst × ReprRedOut × (TransOut × SLP) => x.2.2.1)
      encResIn QTMTInst.encOut := (fst _ _).comp ((snd _ _).comp (snd _ _))
  refine optionElimWithInput hpr (const none) ?_
  -- the body, on `(x, (w, gs))`
  let E := encPair encResIn (encPair encPermL encPermLs)
  have h1 : ComputableInPolyTime (fun q : (QTMTInst × ReprRedOut × (TransOut × SLP)) ×
      (List ℕ × List (List ℕ)) => q.1) E encResIn := fst _ _
  have hat' : ComputableInPolyTime (fun q : (QTMTInst × ReprRedOut × (TransOut × SLP)) ×
      (List ℕ × List (List ℕ)) => atA (resAT q.1.1 q.1.2.1 q.2.2 q.1.2.2.2)) E
      QTMTInst.encOut :=
    hat.comp (resAT_polyTime.comp
      (g := fun q : (QTMTInst × ReprRedOut × (TransOut × SLP)) × (List ℕ × List (List ℕ)) =>
        (((q.1.1, q.1.2.1), q.2.2), q.1.2.2.2))
      ((((hJ.comp h1).prod ((fst _ _).comp ((snd _ _).comp h1))).prod ((snd _ _).comp (snd _ _))).prod
        ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp h1)))))
  refine optionElimWithInput hat' (const none) ?_
  have hm : ComputableInPolyTime (fun z : ((QTMTInst × ReprRedOut × (TransOut × SLP)) ×
      (List ℕ × List (List ℕ))) × (List ℕ × List (List ℕ)) => z.1.1.1.m)
      (encPair E (encPair encPermL encPermLs)) encUnary := q_m' (hJ.comp (h1.comp (fst _ _)))
  exact (optionSome _).comp ((pmul_polyTime' hm ((fst _ _).comp ((snd _ _).comp (fst _ _)))
    ((fst _ _).comp (snd _ _))).prod ((snd _ _).comp (snd _ _)))

end GroupIso.Deg2.Cl
