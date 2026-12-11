import GroupIso.MTC.Leaves.W8.GenAlg
import GroupIso.MTC.Leaves.W8.NFPolyTime2
import GroupIso.MTC.Leaves.W7.SQPairPolyTime

/-!
# Generators of the isometry groups of the normal forms: polynomial time

For `GroupIso.W8MTC.normal_gens` (`lem:semisimple-quotient`): the list routines of `GenList.lean`,
`GenKGens.lean` and `GenAlg.lean` run in polynomial time; `ngAlg_polyTime`.
-/

namespace GroupIso.W8MTC

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.FqLA

/-! ### The entries -/

theorem sigE_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × FVec × FElt => sigE ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair (encPair encUnary (encList encUnary)) (encPair QTMTInst.encFVec encFElt)) encFElt := by
  unfold sigE FieldPres.deg
  polytime

theorem hTNb_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ => hTNb z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encBool := by
  unfold hTNb
  polytime

section Lift

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem sigE_polyTime' {p : γ → ℕ} {poly : γ → List ℕ} {sig : γ → FVec} {e : γ → FElt}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hs : ComputableInPolyTime sig enc QTMTInst.encFVec) (he : ComputableInPolyTime e enc encFElt) :
    ComputableInPolyTime (fun c => sigE ⟨p c, poly c⟩ (sig c) (e c)) enc encFElt :=
  sigE_polyTime.comp (g := fun c => ((p c, poly c), sig c, e c)) ((hp.prod hpoly).prod (hs.prod he))

@[fun_prop]
theorem hTNb_polyTime' {r j i : γ → ℕ} (hr : ComputableInPolyTime r enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun c => hTNb (r c) (j c) (i c)) enc encBool :=
  hTNb_polyTime.comp (g := fun c => (r c, j c, i c)) (hr.prod (hj.prod hi))

end Lift

/-! ### The generators -/

theorem swL2_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ => swL2 z.1 z.2)
    (encPair encUnary encUnary) QTMTInst.encFMat := by
  unfold swL2
  polytime

theorem dgL2_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × FVec) × (ℕ × ℕ) × FElt × FElt =>
      dgL2 ⟨z.1.1.1, z.1.1.2⟩ z.1.2 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2)
    (encPair (encPair (encPair encUnary (encList encUnary)) QTMTInst.encFVec)
      (encPair (encPair encUnary encUnary) (encPair encFElt encFElt))) QTMTInst.encFMat := by
  unfold dgL2
  polytime

theorem uL2_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × FVec) × (ℕ × ℕ × ℕ) × FElt × FElt =>
      uL2 ⟨z.1.1.1, z.1.1.2⟩ z.1.2 z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2.1 z.2.2.2)
    (encPair (encPair (encPair encUnary (encList encUnary)) QTMTInst.encFVec)
      (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encFElt encFElt)))
    QTMTInst.encFMat := by
  unfold uL2
  polytime

theorem bsL2_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × FVec) × ℕ × FElt × FElt =>
      bsL2 ⟨z.1.1.1, z.1.1.2⟩ z.1.2 z.2.1 z.2.2.1 z.2.2.2)
    (encPair (encPair (encPair encUnary (encList encUnary)) QTMTInst.encFVec)
      (encPair encUnary (encPair encFElt encFElt))) QTMTInst.encFMat := by
  unfold bsL2
  polytime

theorem tfL_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × FVec) × FElt × (ℕ × ℕ) × FElt =>
      tfL ⟨z.1.1.1, z.1.1.2⟩ z.1.2 z.2.1 z.2.2.1.1 z.2.2.1.2 z.2.2.2)
    (encPair (encPair (encPair encUnary (encList encUnary)) QTMTInst.encFVec)
      (encPair encFElt (encPair (encPair encUnary encUnary) encFElt))) encFElt := by
  unfold tfL
  polytime

theorem hypTL_polyTime : ComputableInPolyTime hypTL encUnary QTMTInst.encFMat := by
  unfold hypTL
  polytime

theorem hypEL_polyTime : ComputableInPolyTime hypEL encUnary QTMTInst.encFMat := by
  unfold hypEL
  polytime

section Lift2

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem swL2_polyTime' {r k : γ → ℕ} (hr : ComputableInPolyTime r enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun c => swL2 (r c) (k c)) enc QTMTInst.encFMat :=
  swL2_polyTime.comp (g := fun c => (r c, k c)) (hr.prod hk)

@[fun_prop]
theorem dgL2_polyTime' {p r k : γ → ℕ} {poly : γ → List ℕ} {sig : γ → FVec} {G Gi : γ → FElt}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hs : ComputableInPolyTime sig enc QTMTInst.encFVec) (hr : ComputableInPolyTime r enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hG : ComputableInPolyTime G enc encFElt)
    (hGi : ComputableInPolyTime Gi enc encFElt) :
    ComputableInPolyTime (fun c => dgL2 ⟨p c, poly c⟩ (sig c) (r c) (k c) (G c) (Gi c)) enc
      QTMTInst.encFMat :=
  dgL2_polyTime.comp (g := fun c => (((p c, poly c), sig c), (r c, k c), G c, Gi c))
    (((hp.prod hpoly).prod hs).prod ((hr.prod hk).prod (hG.prod hGi)))

@[fun_prop]
theorem uL2_polyTime' {p r k j : γ → ℕ} {poly : γ → List ℕ} {sig : γ → FVec} {a t : γ → FElt}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hs : ComputableInPolyTime sig enc QTMTInst.encFVec) (hr : ComputableInPolyTime r enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (ha : ComputableInPolyTime a enc encFElt) (ht : ComputableInPolyTime t enc encFElt) :
    ComputableInPolyTime (fun c => uL2 ⟨p c, poly c⟩ (sig c) (r c) (k c) (j c) (a c) (t c)) enc
      QTMTInst.encFMat :=
  uL2_polyTime.comp (g := fun c => (((p c, poly c), sig c), (r c, k c, j c), a c, t c))
    (((hp.prod hpoly).prod hs).prod ((hr.prod (hk.prod hj)).prod (ha.prod ht)))

@[fun_prop]
theorem bsL2_polyTime' {p r : γ → ℕ} {poly : γ → List ℕ} {sig : γ → FVec} {G Gi : γ → FElt}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hs : ComputableInPolyTime sig enc QTMTInst.encFVec) (hr : ComputableInPolyTime r enc encUnary)
    (hG : ComputableInPolyTime G enc encFElt) (hGi : ComputableInPolyTime Gi enc encFElt) :
    ComputableInPolyTime (fun c => bsL2 ⟨p c, poly c⟩ (sig c) (r c) (G c) (Gi c)) enc
      QTMTInst.encFMat :=
  bsL2_polyTime.comp (g := fun c => (((p c, poly c), sig c), r c, G c, Gi c))
    (((hp.prod hpoly).prod hs).prod (hr.prod (hG.prod hGi)))

@[fun_prop]
theorem tfL_polyTime' {p r j : γ → ℕ} {poly : γ → List ℕ} {sig : γ → FVec} {t0 a : γ → FElt}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hs : ComputableInPolyTime sig enc QTMTInst.encFVec) (ht0 : ComputableInPolyTime t0 enc encFElt)
    (hr : ComputableInPolyTime r enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (ha : ComputableInPolyTime a enc encFElt) :
    ComputableInPolyTime (fun c => tfL ⟨p c, poly c⟩ (sig c) (t0 c) (r c) (j c) (a c)) enc encFElt :=
  tfL_polyTime.comp (g := fun c => (((p c, poly c), sig c), t0 c, (r c, j c), a c))
    (((hp.prod hpoly).prod hs).prod (ht0.prod ((hr.prod hj).prod ha)))

end Lift2

/-! ### The lists -/

/-- `levL` with a boolean condition. -/
def levLB (F : FieldPres) (sig : FVec) (kg : List (FElt × FElt)) (t0 : FElt) (ex : Bool)
    (r k : ℕ) : List FMat :=
  [swL2 r k] ++ kg.map (fun p => dgL2 F sig r k p.1 p.2) ++ [uL2 F sig r k (2 * k + 2) [] [1]] ++
    (List.range r).flatMap fun j => (List.range (F.poly.length - 1)).flatMap fun l =>
      if 2 * k + 2 ≤ j ∧ (!(ex && j + 1 == r && r % 2 == 1)) = true then
        [uL2 F sig r k j (thetaL l) (tfL F sig t0 r j (thetaL l))] else []

theorem levL_eq (F : FieldPres) (sig : FVec) (kg : List (FElt × FElt)) (t0 : FElt) (ex : Bool)
    (r k : ℕ) : levL F sig kg t0 ex r k = levLB F sig kg t0 ex r k := by
  unfold levL levLB FieldPres.deg
  congr 1
  refine List.flatMap_congr fun j _ => List.flatMap_congr fun l _ => ?_
  refine if_congr ?_ rfl rfl
  cases ex <;> simp
  omega

abbrev encLev := (encPair (encPair (encPair encUnary (encList encUnary)) QTMTInst.encFVec)
      (encPair (encPair (encList (encPair encFElt encFElt)) (encPair encFElt encBool))
        (encPair encUnary encUnary)))

theorem levLB_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × FVec) × (List (FElt × FElt) × FElt × Bool) × ℕ × ℕ =>
      levLB ⟨z.1.1.1, z.1.1.2⟩ z.1.2 z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2.1 z.2.2.2)
    encLev (encList QTMTInst.encFMat) := by
  unfold levLB
  polytime

theorem levL_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × FVec) × (List (FElt × FElt) × FElt × Bool) × ℕ × ℕ =>
      levL ⟨z.1.1.1, z.1.1.2⟩ z.1.2 z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2.1 z.2.2.2)
    encLev (encList QTMTInst.encFMat) := by
  simp only [levL_eq]
  exact levLB_polyTime

section Lift3

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem levL_polyTime' {p r k : γ → ℕ} {poly : γ → List ℕ} {sig : γ → FVec}
    {kg : γ → List (FElt × FElt)} {t0 : γ → FElt} {ex : γ → Bool}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hs : ComputableInPolyTime sig enc QTMTInst.encFVec)
    (hkg : ComputableInPolyTime kg enc (encList (encPair encFElt encFElt)))
    (ht0 : ComputableInPolyTime t0 enc encFElt) (hex : ComputableInPolyTime ex enc encBool)
    (hr : ComputableInPolyTime r enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun c => levL ⟨p c, poly c⟩ (sig c) (kg c) (t0 c) (ex c) (r c) (k c)) enc
      (encList QTMTInst.encFMat) :=
  levL_polyTime.comp (g := fun c => (((p c, poly c), sig c), (kg c, t0 c, ex c), r c, k c))
    (((hp.prod hpoly).prod hs).prod ((hkg.prod (ht0.prod hex)).prod (hr.prod hk)))

end Lift3

theorem gensL_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × FVec) × (List (FElt × FElt) × FElt × Bool) × ℕ × ℕ =>
      gensL ⟨z.1.1.1, z.1.1.2⟩ z.1.2 z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2.1 z.2.2.2)
    encLev (encList QTMTInst.encFMat) := by
  unfold gensL
  polytime

theorem gsEL_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × FVec) × (List (FElt × FElt) × FElt) × ℕ =>
      gsEL ⟨z.1.1.1, z.1.1.2⟩ z.1.2 z.2.1.1 z.2.1.2 z.2.2)
    (encPair (encPair (encPair encUnary (encList encUnary)) QTMTInst.encFVec)
      (encPair (encPair (encList (encPair encFElt encFElt)) encFElt) encUnary))
    (encList QTMTInst.encFMat) := by
  unfold gsEL gensL FieldPres.deg
  polytime

/-! ### The algorithm -/

section Alg

/-- `kgL` runs in polynomial time when `ronU` does. -/
theorem kgL_polyTime {ronU : AlgInst → List FMat}
    (hronP : ComputableInPolyTime ronU AlgInst.enc AlgInst.encMats) :
    ComputableInPolyTime (fun z : ℕ × List ℕ => kgL ronU z.1 z.2)
      (encPair encUnary (encList encUnary)) (encList (encPair encFElt encFElt)) := by
  unfold kgL
  have hg : ComputableInPolyTime (fun z : ℕ × List ℕ => (z.1, z.2, (1 : ℕ)))
      (encPair encUnary (encList encUnary)) (encPair encUnary (encPair (encList encUnary) encUnary)) := by
    fun_prop
  have hI := W7MTC.algI_polyTime.comp hg
  have hR := hronP.comp hI
  refine ComputableInPolyTime.mapWithInput hR ?_
  have hz : ComputableInPolyTime (fun w : (ℕ × List ℕ) × FMat => w.1)
      (encPair (encPair encUnary (encList encUnary)) encFMat) (encPair encUnary (encList encUnary)) :=
    ComputableInPolyTime.fst _ _
  have hA : ComputableInPolyTime (fun w : (ℕ × List ℕ) × FMat => w.2)
      (encPair (encPair encUnary (encList encUnary)) encFMat) encFMat := ComputableInPolyTime.snd _ _
  have hp : ComputableInPolyTime (fun w : (ℕ × List ℕ) × FMat => w.1.1)
      (encPair (encPair encUnary (encList encUnary)) encFMat) encUnary := by fun_prop
  have hpoly : ComputableInPolyTime (fun w : (ℕ × List ℕ) × FMat => w.1.2)
      (encPair (encPair encUnary (encList encUnary)) encFMat) (encList encUnary) := by fun_prop
  have h1 : ComputableInPolyTime (fun _ : (ℕ × List ℕ) × FMat => (1 : ℕ))
      (encPair (encPair encUnary (encList encUnary)) encFMat) encUnary := by fun_prop
  have hG := W7MTC.gL_polyTime' hp hpoly h1 hA
  have hGi := W7MTC.giL_polyTime' hp hpoly h1 hA
  exact (entry_polyTime' hG (by fun_prop) (by fun_prop)).prod
    (entry_polyTime' hGi (by fun_prop) (by fun_prop))

theorem t0L_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × FVec => t0L ⟨z.1.1, z.1.2⟩ z.2)
    (encPair (encPair encUnary (encList encUnary)) QTMTInst.encFVec) encFElt := by
  have hl : ComputableInPolyTime (fun z : (ℕ × List ℕ) × FVec => l0L ⟨z.1.1, z.1.2⟩ z.2)
      (encPair (encPair encUnary (encList encUnary)) QTMTInst.encFVec) encUnary := by
    unfold l0L
    refine firstT_polyTime' (by unfold FieldPres.deg; fun_prop) (by fun_prop) ?_
    polytime
  unfold t0L
  polytime

end Alg

section Main

theorem withB_polyTime {γ : Type} {enc : γ ↪ List Bool} {X : γ → HermInst} {N : γ → FMat}
    (hX : ComputableInPolyTime X enc HermInst.enc)
    (hN : ComputableInPolyTime N enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun c => withB (X c) (N c)) enc HermInst.enc := by
  have e : (fun c => withB (X c) (N c)) = fun c => HermInst.equivTuple.symm
      ((X c).p, (X c).poly, (X c).r, (X c).sig, N c, (X c).B') := rfl
  rw [e]
  exact HermInst.equivTuple_symm_polyTime.comp ((hp_polyTime hX).prod ((hpoly_polyTime hX).prod
    ((hr_polyTime hX).prod ((hsig_polyTime hX).prod (hN.prod (hB'_polyTime hX))))))

/-- **`ngAlg` runs in polynomial time** when `ronU` does. -/
theorem ngAlg_polyTime {ronU : AlgInst → List FMat}
    (hronP : ComputableInPolyTime ronU AlgInst.enc AlgInst.encMats) :
    ComputableInPolyTime (ngAlg ronU) HermInst.enc (encList QTMTInst.encFMat) := by
  have hX : ComputableInPolyTime (fun x : HermInst => x) HermInst.enc HermInst.enc :=
    ComputableInPolyTime.id'
  have hp := hp_polyTime hX
  have hpoly := hpoly_polyTime hX
  have hr := hr_polyTime hX
  have hsig := hsig_polyTime hX
  have hsigN := sigN_polyTime hX
  have hsid : ComputableInPolyTime (fun x : HermInst => sigIdL x.F x.sig) HermInst.enc encBool := by
    unfold HermInst.F
    exact sigIdL_polyTime.comp (g := fun x : HermInst => ((x.p, x.poly), x.sig))
      ((hp.prod hpoly).prod hsig)
  have halt := altL_polyTime hX (hB_polyTime hX)
  have hoe : ComputableInPolyTime oeB HermInst.enc encBool := by
    unfold oeB
    have hpar : ComputableInPolyTime (fun x : HermInst => x.r % 2 == 0) HermInst.enc encBool := by
      polytime
    exact ComputableInPolyTime.bool_and.comp (g := fun x : HermInst =>
      (sigIdL x.F x.sig && !(altL x x.B), x.r % 2 == 0))
      ((ComputableInPolyTime.bool_and.comp (g := fun x : HermInst => (sigIdL x.F x.sig, !(altL x x.B)))
        (hsid.prod (ComputableInPolyTime.bool_not.comp halt))).prod hpar)
  have hform : ComputableInPolyTime formNL HermInst.enc QTMTInst.encFMat := by
    unfold formNL
    exact ComputableInPolyTime.ite hoe (hypEL_polyTime.comp hr) (hypTL_polyTime.comp hr)
  have hP := nfAlg_polyTime.comp (withB_polyTime hX hform)
  have hkg := (kgL_polyTime hronP).comp (g := fun x : HermInst => (x.p, x.poly)) (hp.prod hpoly)
  have ht0 : ComputableInPolyTime (fun x : HermInst => t0L x.F (sigN x)) HermInst.enc encFElt := by
    unfold HermInst.F
    exact t0L_polyTime.comp (g := fun x : HermInst => ((x.p, x.poly), sigN x))
      ((hp.prod hpoly).prod hsigN)
  have hgens : ComputableInPolyTime (gensNL ronU) HermInst.enc (encList QTMTInst.encFMat) := by
    unfold gensNL
    refine ComputableInPolyTime.ite hoe ?_ ?_
    · unfold HermInst.F
      exact gsEL_polyTime.comp (g := fun x : HermInst =>
        (((x.p, x.poly), sigN x), (kgL ronU x.p x.poly, t0L ⟨x.p, x.poly⟩ (sigN x)), x.r))
        (((hp.prod hpoly).prod hsigN).prod ((hkg.prod ht0).prod hr))
    · unfold HermInst.F
      exact gensL_polyTime.comp (g := fun x : HermInst =>
        (((x.p, x.poly), sigN x), (kgL ronU x.p x.poly, t0L ⟨x.p, x.poly⟩ (sigN x),
          sigIdL ⟨x.p, x.poly⟩ x.sig), x.r, (0 : ℕ)))
        (((hp.prod hpoly).prod hsigN).prod ((hkg.prod (ht0.prod hsid)).prod (hr.prod (by fun_prop))))
  unfold ngAlg
  refine ComputableInPolyTime.mapWithInput hgens ?_
  have hz : ComputableInPolyTime (fun w : HermInst × FMat => w.1)
      (encPair HermInst.enc QTMTInst.encFMat) HermInst.enc := ComputableInPolyTime.fst _ _
  have hA : ComputableInPolyTime (fun w : HermInst × FMat => w.2)
      (encPair HermInst.enc QTMTInst.encFMat) QTMTInst.encFMat := ComputableInPolyTime.snd _ _
  unfold conjIL HermInst.F
  have hp' := hp.comp hz
  have hpoly' := hpoly.comp hz
  have hr' := hr.comp hz
  have hP' := hP.comp hz
  exact matMul_polyTime' hp' hpoly' hr' (matMul_polyTime' hp' hpoly' hr'
    (invMat_polyTime' hp' hpoly' hr' hP') hA) hP'

end Main

end GroupIso.W8MTC
