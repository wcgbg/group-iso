import GroupIso.GroupIsoSec.Layer.LiftDefs
import GroupIso.GroupIsoSec.Layer.Shears
import GroupIso.Repr.PermSLP

/-!
# The lifting step: polynomial time

Polynomial-time certificates for the computations of `Layer/LiftDefs.lean` (`group:main`:
"All cochain systems have polynomial size in `m`"; the number `p^a ≤ |G|` of vectors of `A` is
polynomial because the tables are listed).

## Main results

* `modInst_polyTime`, `cohInst_polyTime`: the two instances are computed in polynomial time.
* `liftIsoAlg_polyTime`, `liftImageAlg_polyTime`: the two sub-steps run in polynomial time,
  given polynomial-time algorithms for `group:module-transport` and `group:h2-transport`.
-/

namespace GroupIso.Layer

open CayleyTable GroupIsoSec Turing.MultiTapeTM GroupIsoSec.ModAlg

variable {γ : Type} {enc : γ ↪ List Bool}

/-! ### Vectors -/

theorem natV_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ => natV x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encL)) encFVec := by
  unfold natV; polytime

@[fun_prop] theorem natV_polyTime' {p a : γ → ℕ} {v : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hv : ComputableInPolyTime v enc encL) :
    ComputableInPolyTime (fun x => natV (p x) (a x) (v x)) enc encFVec :=
  natV_polyTime.comp (g := fun x => (p x, a x, v x)) (hp.prod (ha.prod hv))

theorem fixV_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FVec => fixV x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFVec)) encFVec := by
  unfold fixV; polytime

@[fun_prop] theorem fixV_polyTime' {p a : γ → ℕ} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => fixV (p x) (a x) (v x)) enc encFVec :=
  fixV_polyTime.comp (g := fun x => (p x, a x, v x)) (hp.prod (ha.prod hv))

theorem unitL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => unitL x.1 x.2)
    (encPair encUnary encUnary) encL := by
  unfold unitL; polytime

@[fun_prop] theorem unitL_polyTime' {a j : γ → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => unitL (a x) (j x)) enc encL :=
  unitL_polyTime.comp (g := fun x => (a x, j x)) (ha.prod hj)

theorem idMatL_polyTime : ComputableInPolyTime idMatL encUnary encFMat := by
  unfold idMatL; polytime

@[fun_prop] theorem idMatL_polyTime' {a : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => idMatL (a x)) enc encFMat := idMatL_polyTime.comp ha

theorem chunkV_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × FVec) × ℕ => chunkV x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encFVec)) encUnary) encFVec := by
  unfold chunkV; polytime

@[fun_prop] theorem chunkV_polyTime' {p a t : γ → ℕ} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hv : ComputableInPolyTime v enc encFVec) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => chunkV (p x) (a x) (v x) (t x)) enc encFVec :=
  chunkV_polyTime.comp (g := fun x => ((p x, a x, v x), t x)) ((hp.prod (ha.prod hv)).prod ht)

/-! ### Coordinates -/

theorem idLbl_polyTime : ComputableInPolyTime idLbl encTable encUnary := by
  unfold idLbl; polytime

@[fun_prop] theorem idLbl_polyTime' {T : γ → CayleyTable}
    (hT : ComputableInPolyTime T enc encTable) :
    ComputableInPolyTime (fun x => idLbl (T x)) enc encUnary := idLbl_polyTime.comp hT

theorem secL_polyTime : ComputableInPolyTime (fun x : CayleyTable × ℕ => secL x.1 x.2)
    (encPair encTable encUnary) encUnary := by
  unfold secL
  have h : ComputableInPolyTime (fun x : CayleyTable × ℕ => (reps x.1 (eacharL x.1)).getD x.2 0)
      (encPair encTable encUnary) encUnary :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
  polytime

@[fun_prop] theorem secL_polyTime' {T : γ → CayleyTable} {i : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => secL (T x) (i x)) enc encUnary :=
  secL_polyTime.comp (g := fun x => (T x, i x)) (hT.prod hi)

theorem bElt_polyTime : ComputableInPolyTime (fun x : CayleyTable × ℕ => bElt x.1 x.2)
    (encPair encTable encUnary) encUnary := by
  have := basisL_polyTime
  unfold bElt; polytime

@[fun_prop] theorem bElt_polyTime' {T : γ → CayleyTable} {j : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => bElt (T x) (j x)) enc encUnary :=
  bElt_polyTime.comp (g := fun x => (T x, j x)) (hT.prod hj)

theorem crdV_polyTime : ComputableInPolyTime (fun x : CayleyTable × ℕ => crdV x.1 x.2)
    (encPair encTable encUnary) encFVec := by
  have := basisL_polyTime
  have := primeL_polyTime
  unfold crdV; polytime

@[fun_prop] theorem crdV_polyTime' {T : γ → CayleyTable} {u : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x => crdV (T x) (u x)) enc encFVec :=
  crdV_polyTime.comp (g := fun x => (T x, u x)) (hT.prod hu)

theorem eltV_polyTime : ComputableInPolyTime (fun x : CayleyTable × FVec => eltV x.1 x.2)
    (encPair encTable encFVec) encUnary := by
  have := basisL_polyTime
  have := primeL_polyTime
  unfold eltV; polytime

@[fun_prop] theorem eltV_polyTime' {T : γ → CayleyTable} {v : γ → FVec}
    (hT : ComputableInPolyTime T enc encTable) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => eltV (T x) (v x)) enc encUnary :=
  eltV_polyTime.comp (g := fun x => (T x, v x)) (hT.prod hv)

theorem conjL_polyTime : ComputableInPolyTime (fun x : CayleyTable × ℕ × ℕ => conjL x.1 x.2.1 x.2.2)
    (encPair encTable (encPair encUnary encUnary)) encUnary := by
  unfold conjL; polytime

@[fun_prop] theorem conjL_polyTime' {T : γ → CayleyTable} {a u : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (ha : ComputableInPolyTime a enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x => conjL (T x) (a x) (u x)) enc encUnary :=
  conjL_polyTime.comp (g := fun x => (T x, a x, u x)) (hT.prod (ha.prod hu))

theorem thE_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × ℕ × ℕ × ℕ => thE x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encTable (encPair encUnary (encPair encUnary encUnary))) encUnary := by
  unfold thE; polytime

@[fun_prop] theorem thE_polyTime' {T : γ → CayleyTable} {q i j : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hq : ComputableInPolyTime q enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => thE (T x) (q x) (i x) (j x)) enc encUnary :=
  thE_polyTime.comp (g := fun x => (T x, q x, i x, j x)) (hT.prod (hq.prod (hi.prod hj)))

theorem thetaL_polyTime : ComputableInPolyTime (fun x : CayleyTable × ℕ => thetaL x.1 x.2)
    (encPair encTable encUnary) encFMat := by
  have := basisL_polyTime
  unfold thetaL; polytime

@[fun_prop] theorem thetaL_polyTime' {T : γ → CayleyTable} {q : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => thetaL (T x) (q x)) enc encFMat :=
  thetaL_polyTime.comp (g := fun x => (T x, q x)) (hT.prod hq)

theorem fV_polyTime : ComputableInPolyTime (fun x : CayleyTable × ℕ × ℕ => fV x.1 x.2.1 x.2.2)
    (encPair encTable (encPair encUnary encUnary)) encFVec := by
  have := desc_polyTime
  unfold fV; polytime

@[fun_prop] theorem fV_polyTime' {T : γ → CayleyTable} {q r : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hq : ComputableInPolyTime q enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => fV (T x) (q x) (r x)) enc encFVec :=
  fV_polyTime.comp (g := fun x => (T x, q x, r x)) (hT.prod (hq.prod hr))

theorem xL_polyTime : ComputableInPolyTime xL encTable (encList encFVec) := by
  have := desc_polyTime
  unfold xL; polytime

end GroupIso.Layer

namespace GroupIso.Layer

open CayleyTable GroupIsoSec Turing.MultiTapeTM GroupIsoSec.ModAlg

variable {γ : Type} {enc : γ ↪ List Bool}

/-! ### The instances -/

/-- The encoding of the tuple form of `ModuleCompatInst`. -/
abbrev encModT : ModuleCompatInst.Tuple ↪ List Bool :=
  encPair (encPair encUnary (encPair encTable (encPair (encList encUnary) (encPair encUnary
      (encPair (encList (encList encUnary)) (encList (encList encUnary)))))))
    (encPair encUnary (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
      encUnary)))

/-- The encoding of the tuple form of `CohomTransInst`. -/
abbrev encCohT : CohomTransInst.Tuple ↪ List Bool :=
  encPair (encPair encUnary (encPair encTable (encPair (encList encUnary) (encPair encUnary
      (encPair (encList (encList encUnary)) (encList (encList encUnary)))))))
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList QTMTInst.encFMat))
      (encPair (encList (encList QTMTInst.encFMat))
        (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
          (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec)
            (encPair (encList (encList QTMTInst.encFVec))
              (encPair (encList (encList QTMTInst.encFVec))
                (encPair (encList (encList QTMTInst.encFVec))
                  (encPair (encList QTMTInst.encFVec)
                    (encPair (encList QTMTInst.encFVec) encUnary))))))))))))

theorem modOfTuple_polyTime :
    ComputableInPolyTime ModuleCompatInst.equivTuple.symm encModT ModuleCompatInst.enc :=
  ComputableInPolyTime.of_eq fun t => by
    simp only [ModuleCompatInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem cohOfTuple_polyTime :
    ComputableInPolyTime CohomTransInst.equivTuple.symm encCohT CohomTransInst.enc :=
  ComputableInPolyTime.of_eq fun t => by
    simp only [CohomTransInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

/-- The encoding of the inputs `(T, S, ψL, gens)`. -/
abbrev encModIn : CayleyTable × CayleyTable × List ℕ × List (List ℕ) ↪ List Bool :=
  encPair encTable (encPair encTable (encPair encL encPermLs))

theorem modInst_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × CayleyTable × List ℕ × List (List ℕ) =>
      modInst x.1 x.2.1 x.2.2.1 x.2.2.2) encModIn ModuleCompatInst.enc := by
  have := desc_polyTime
  have := basisL_polyTime
  have := primeL_polyTime
  have h : ComputableInPolyTime
      (fun x : CayleyTable × CayleyTable × List ℕ × List (List ℕ) =>
        (((primeL x.1, desc x.1, List.range (desc x.1).length, (desc x.1).length, x.2.2.2,
            x.2.2.2), (basisL x.1).length, (List.range (desc x.1).length).map (thetaL x.1),
          (List.range (desc x.1).length).map (fun q => thetaL x.2.1 (x.2.2.1.getD q 0)),
          x.1.length) : ModuleCompatInst.Tuple)) encModIn encModT := by
    polytime
  exact modOfTuple_polyTime.comp h

theorem iotaL_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × FMat × List ℕ => iotaL x.1 x.2) (encPair encTable (encPair encFMat encL))
    encL := by
  have := desc_polyTime
  have := basisL_polyTime
  have := primeL_polyTime
  unfold iotaL; polytime

@[fun_prop] theorem iotaL_polyTime' {T : γ → CayleyTable} {k : γ → FMat × List ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hk : ComputableInPolyTime k enc (encPair encFMat encL)) :
    ComputableInPolyTime (fun x => iotaL (T x) (k x)) enc encL :=
  iotaL_polyTime.comp (g := fun x => (T x, k x)) (hT.prod hk)

theorem decA_polyTime : ComputableInPolyTime (fun x : CayleyTable × List ℕ => decA x.1 x.2)
    (encPair encTable encL) encFMat := by
  have := basisL_polyTime
  have h : ComputableInPolyTime (fun x : (CayleyTable × List ℕ) × ℕ => x.1.2.getD (bElt x.1.1 x.2) 0)
      (encPair (encPair encTable encL) encUnary) encUnary :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
  unfold decA; polytime

@[fun_prop] theorem decA_polyTime' {T : γ → CayleyTable} {w : γ → List ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hw : ComputableInPolyTime w enc encL) :
    ComputableInPolyTime (fun x => decA (T x) (w x)) enc encFMat :=
  decA_polyTime.comp (g := fun x => (T x, w x)) (hT.prod hw)

theorem decG_polyTime : ComputableInPolyTime (fun x : CayleyTable × List ℕ => decG x.1 x.2)
    (encPair encTable encL) encL := by
  have := desc_polyTime
  have h : ComputableInPolyTime (fun x : (CayleyTable × List ℕ) × ℕ => x.1.2.getD (x.1.1.length + x.2) 0)
      (encPair (encPair encTable encL) encUnary) encUnary :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
  unfold decG; polytime

@[fun_prop] theorem decG_polyTime' {T : γ → CayleyTable} {w : γ → List ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hw : ComputableInPolyTime w enc encL) :
    ComputableInPolyTime (fun x => decG (T x) (w x)) enc encL :=
  decG_polyTime.comp (g := fun x => (T x, w x)) (hT.prod hw)

end GroupIso.Layer

namespace GroupIso.Layer

open CayleyTable GroupIsoSec Turing.MultiTapeTM GroupIsoSec.ModAlg

variable {γ : Type} {enc : γ ↪ List Bool}

theorem indE_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => indE x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  unfold indE; polytime

@[fun_prop] theorem indE_polyTime' {c idx v : γ → ℕ}
    (hc : ComputableInPolyTime c enc encUnary) (hi : ComputableInPolyTime idx enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => indE (c x) (idx x) (v x)) enc encUnary :=
  indE_polyTime.comp (g := fun x => (c x, idx x, v x)) (hc.prod (hi.prod hv))

/-- The encoding of a table and five naturals. -/
abbrev encT5 : CayleyTable × ℕ × ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encTable (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    encUnary))))

theorem thBlk_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × ℕ × ℕ × ℕ × ℕ × ℕ => thBlk x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2) encT5 encUnary := by
  unfold thBlk; polytime

@[fun_prop] theorem thBlk_polyTime' {T : γ → CayleyTable} {a c s q i : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (ha : ComputableInPolyTime a enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => thBlk (T x) (a x) (c x) (s x) (q x) (i x)) enc encUnary :=
  thBlk_polyTime.comp (g := fun x => (T x, a x, c x, s x, q x, i x))
    (hT.prod (ha.prod (hc.prod (hs.prod (hq.prod hi)))))

set_option maxHeartbeats 400000 in
theorem z2Core_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × ℕ × ℕ × ℕ × ℕ × ℕ => z2Core x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2) encT5 encUnary := by
  have := desc_polyTime
  have := basisL_polyTime
  have := primeL_polyTime
  have hA : ComputableInPolyTime (fun x : CayleyTable × ℕ × ℕ × ℕ × ℕ × ℕ =>
      indE x.2.2.2.2.2 (((desc x.1).mulD x.2.2.1 x.2.2.2.1 * (desc x.1).length + x.2.2.2.2.1) *
        (basisL x.1).length + x.2.1) (primeL x.1 - 1)) encT5 encUnary := by polytime
  have hB : ComputableInPolyTime (fun x : CayleyTable × ℕ × ℕ × ℕ × ℕ × ℕ =>
      indE x.2.2.2.2.2 ((x.2.2.1 * (desc x.1).length + (desc x.1).mulD x.2.2.2.1 x.2.2.2.2.1) *
        (basisL x.1).length + x.2.1) 1) encT5 encUnary := by polytime
  have hC : ComputableInPolyTime (fun x : CayleyTable × ℕ × ℕ × ℕ × ℕ × ℕ =>
      indE x.2.2.2.2.2 ((x.2.2.1 * (desc x.1).length + x.2.2.2.1) * (basisL x.1).length + x.2.1)
        (primeL x.1 - 1)) encT5 encUnary := by polytime
  have hD : ComputableInPolyTime (fun x : CayleyTable × ℕ × ℕ × ℕ × ℕ × ℕ =>
      thBlk x.1 (basisL x.1).length x.2.2.2.2.2 (x.2.2.2.1 * (desc x.1).length + x.2.2.2.2.1)
        x.2.2.1 x.2.1) encT5 encUnary := by polytime
  have hp : ComputableInPolyTime (fun x : CayleyTable × ℕ × ℕ × ℕ × ℕ × ℕ => primeL x.1) encT5
      encUnary := by polytime
  exact (((hD.unary_add' hA).unary_add' hB).unary_add' hC).unary_mod' hp

@[fun_prop] theorem z2Core_polyTime' {T : γ → CayleyTable} {i q₁ q₂ q₃ c : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hi : ComputableInPolyTime i enc encUnary)
    (h1 : ComputableInPolyTime q₁ enc encUnary) (h2 : ComputableInPolyTime q₂ enc encUnary)
    (h3 : ComputableInPolyTime q₃ enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => z2Core (T x) (i x) (q₁ x) (q₂ x) (q₃ x) (c x)) enc encUnary :=
  z2Core_polyTime.comp (g := fun x => (T x, i x, q₁ x, q₂ x, q₃ x, c x))
    (hT.prod (hi.prod (h1.prod (h2.prod (h3.prod hc)))))

theorem z2Entry_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × ℕ × ℕ => z2Entry x.1 x.2.1 x.2.2)
    (encPair encTable (encPair encUnary encUnary)) encUnary := by
  have := desc_polyTime
  have := basisL_polyTime
  unfold z2Entry; polytime

@[fun_prop] theorem z2Entry_polyTime' {T : γ → CayleyTable} {r c : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => z2Entry (T x) (r x) (c x)) enc encUnary :=
  z2Entry_polyTime.comp (g := fun x => (T x, r x, c x)) (hT.prod (hr.prod hc))

theorem z2Mat_polyTime : ComputableInPolyTime z2Mat encTable encFMat := by
  have := desc_polyTime
  have := basisL_polyTime
  unfold z2Mat; polytime

theorem z2Basis_polyTime : ComputableInPolyTime z2Basis encTable (encList (encList encFVec)) := by
  have := desc_polyTime
  have := basisL_polyTime
  have := primeL_polyTime
  have hk : ComputableInPolyTime (fun T : CayleyTable => FpLA.kernel (primeL T)
      ((desc T).length * (desc T).length * (desc T).length * (basisL T).length)
      ((desc T).length * (desc T).length * (basisL T).length) (z2Mat T)) encTable
      (encList encFVec) :=
    FpLA.kernel_polyTime.comp (g := fun T : CayleyTable => (primeL T,
      (desc T).length * (desc T).length * (desc T).length * (basisL T).length,
      (desc T).length * (desc T).length * (basisL T).length, z2Mat T))
      (by have := z2Mat_polyTime; polytime)
  unfold z2Basis; polytime

theorem zeroCoch_polyTime : ComputableInPolyTime zeroCoch encTable (encList encFVec) := by
  have := desc_polyTime
  have := basisL_polyTime
  unfold zeroCoch; polytime

theorem solveSq_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × FMat) × FVec => FpLA.solve x.1.1 x.1.2.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encFMat)) encFVec) (encOption encFVec) :=
  FpLA.solve_polyTime.comp (g := fun x : (ℕ × ℕ × FMat) × FVec =>
    ((x.1.1, x.1.2.1, x.1.2.1, x.1.2.2), x.2)) (by polytime)

/-- The encoding of the inputs `(T, S, ψL, k₀)` of `yL`. -/
abbrev encYIn : CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) ↪ List Bool :=
  encPair encTable (encPair encTable (encPair encL (encPair encFMat encL)))

theorem yL_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) =>
      yL x.1 x.2.1 x.2.2.1 x.2.2.2) encYIn (encList encFVec) := by
  have := desc_polyTime
  have := basisL_polyTime
  have := primeL_polyTime
  have hg : ComputableInPolyTime
      (fun q : (CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ)) × ℕ =>
        (q.1.2.2.1.getD (q.1.2.2.2.2.getD (q.2 / (desc q.1.1).length) 0) 0,
          q.1.2.2.1.getD (q.1.2.2.2.2.getD (q.2 % (desc q.1.1).length) 0) 0))
      (encPair encYIn encUnary) (encPair encUnary encUnary) := by
    have h1 : ComputableInPolyTime
        (fun q : (CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ)) × ℕ =>
          q.1.2.2.2.2.getD (q.2 / (desc q.1.1).length) 0) (encPair encYIn encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
    have h2 : ComputableInPolyTime
        (fun q : (CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ)) × ℕ =>
          q.1.2.2.2.2.getD (q.2 % (desc q.1.1).length) 0) (encPair encYIn encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
    have h3 : ComputableInPolyTime
        (fun q : (CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ)) × ℕ =>
          q.1.2.2.1.getD (q.1.2.2.2.2.getD (q.2 / (desc q.1.1).length) 0) 0)
        (encPair encYIn encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput (by polytime) h1 0
    have h4 : ComputableInPolyTime
        (fun q : (CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ)) × ℕ =>
          q.1.2.2.1.getD (q.1.2.2.2.2.getD (q.2 % (desc q.1.1).length) 0) 0)
        (encPair encYIn encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput (by polytime) h2 0
    exact h3.prod h4
  have hf : ComputableInPolyTime
      (fun q : (CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ)) × ℕ =>
        fV q.1.2.1 (q.1.2.2.1.getD (q.1.2.2.2.2.getD (q.2 / (desc q.1.1).length) 0) 0)
          (q.1.2.2.1.getD (q.1.2.2.2.2.getD (q.2 % (desc q.1.1).length) 0) 0))
      (encPair encYIn encUnary) encFVec :=
    fV_polyTime.comp (g := fun q : (CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ)) × ℕ =>
      (q.1.2.1, q.1.2.2.1.getD (q.1.2.2.2.2.getD (q.2 / (desc q.1.1).length) 0) 0,
        q.1.2.2.1.getD (q.1.2.2.2.2.getD (q.2 % (desc q.1.1).length) 0) 0))
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _) |>.comp
        (ComputableInPolyTime.fst _ _) |>.prod hg)
  have hs : ComputableInPolyTime
      (fun q : (CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ)) × ℕ =>
        FpLA.solve (primeL q.1.1) (basisL q.1.1).length (basisL q.1.1).length q.1.2.2.2.1
          (fV q.1.2.1 (q.1.2.2.1.getD (q.1.2.2.2.2.getD (q.2 / (desc q.1.1).length) 0) 0)
            (q.1.2.2.1.getD (q.1.2.2.2.2.getD (q.2 % (desc q.1.1).length) 0) 0)))
      (encPair encYIn encUnary) (encOption encFVec) :=
    solveSq_polyTime.comp (g := fun q : (CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ)) × ℕ =>
      ((primeL q.1.1, (basisL q.1.1).length, q.1.2.2.2.1),
        fV q.1.2.1 (q.1.2.2.1.getD (q.1.2.2.2.2.getD (q.2 / (desc q.1.1).length) 0) 0)
          (q.1.2.2.1.getD (q.1.2.2.2.2.getD (q.2 % (desc q.1.1).length) 0) 0)))
      (((by polytime : ComputableInPolyTime
        (fun q : (CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ)) × ℕ =>
          (primeL q.1.1, (basisL q.1.1).length, q.1.2.2.2.1)) (encPair encYIn encUnary)
          (encPair encUnary (encPair encUnary encFMat)))).prod hf)
  unfold yL; polytime

end GroupIso.Layer

namespace GroupIso.Layer

open CayleyTable GroupIsoSec Turing.MultiTapeTM GroupIsoSec.ModAlg

variable {γ : Type} {enc : γ ↪ List Bool}

/-- The encoding of the inputs `(T, S, ψL, k₀, Kgens)` of `cohInst`. -/
abbrev encCohIn : CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) × List (FMat × List ℕ) ↪
    List Bool :=
  encPair encTable (encPair encTable (encPair encL (encPair (encPair encFMat encL)
    (encList (encPair encFMat encL)))))

theorem cohInst_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) × List (FMat × List ℕ) =>
      cohInst x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encCohIn CohomTransInst.enc := by
  have := desc_polyTime
  have := basisL_polyTime
  have := primeL_polyTime
  have := z2Basis_polyTime
  have := zeroCoch_polyTime
  have := xL_polyTime
  have hy : ComputableInPolyTime
      (fun x : CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) × List (FMat × List ℕ) =>
        yL x.1 x.2.1 x.2.2.1 x.2.2.2.1) encCohIn (encList encFVec) :=
    yL_polyTime.comp (g := fun x : CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) ×
      List (FMat × List ℕ) => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)) (by polytime)
  have hk : ComputableInPolyTime
      (fun x : CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) × List (FMat × List ℕ) =>
        FpLA.kernel (primeL x.1) 0 (basisL x.1).length []) encCohIn (encList encFVec) :=
    FpLA.kernel_polyTime.comp (g := fun x : CayleyTable × CayleyTable × List ℕ ×
      (FMat × List ℕ) × List (FMat × List ℕ) => (primeL x.1, 0, (basisL x.1).length, []))
      (by polytime)
  have h : ComputableInPolyTime
      (fun x : CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) × List (FMat × List ℕ) =>
        (((primeL x.1, desc x.1, List.range (desc x.1).length, x.1.length + (desc x.1).length,
            x.2.2.2.2.map (iotaL x.1), x.2.2.2.2.map Prod.snd),
          2, [(basisL x.1).length], (List.range (desc x.1).length).map (fun q => [thetaL x.1 q]),
          x.2.2.2.2.map (fun k => [k.1]), [[(0, false, 0)]], [],
          FpLA.kernel (primeL x.1) 0 (basisL x.1).length [], z2Basis x.1, [],
          x.2.2.2.2.map (fun _ => zeroCoch x.1), xL x.1, yL x.1 x.2.1 x.2.2.1 x.2.2.2.1,
          x.1.length) : CohomTransInst.Tuple)) encCohIn encCohT := by
    polytime
  exact cohOfTuple_polyTime.comp h

theorem liftCore_polyTime : ComputableInPolyTime
    (fun x : (CayleyTable × List ℕ) × ℕ × ℕ × ℕ × ℕ => liftCore x.1.1 x.1.2 x.2.1 x.2.2.1
      x.2.2.2.1 x.2.2.2.2)
    (encPair (encPair encTable encL) (encPair encUnary (encPair encUnary (encPair encUnary
      encUnary)))) encUnary := by
  have := desc_polyTime
  have := basisL_polyTime
  have := primeL_polyTime
  have hg : ComputableInPolyTime (fun x : (CayleyTable × List ℕ) × ℕ × ℕ × ℕ × ℕ =>
      x.1.2.getD x.2.2.1 0)
      (encPair (encPair encTable encL) (encPair encUnary (encPair encUnary (encPair encUnary
        encUnary)))) encUnary :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
  have hA : ComputableInPolyTime (fun x : (CayleyTable × List ℕ) × ℕ × ℕ × ℕ × ℕ =>
      indE x.2.2.2.2 (x.2.2.1 * (basisL x.1.1).length + x.2.1) 1)
      (encPair (encPair encTable encL) (encPair encUnary (encPair encUnary (encPair encUnary
        encUnary)))) encUnary := by polytime
  have hB : ComputableInPolyTime (fun x : (CayleyTable × List ℕ) × ℕ × ℕ × ℕ × ℕ =>
      thBlk x.1.1 (basisL x.1.1).length x.2.2.2.2 x.2.2.2.1 (x.1.2.getD x.2.2.1 0) x.2.1)
      (encPair (encPair encTable encL) (encPair encUnary (encPair encUnary (encPair encUnary
        encUnary)))) encUnary := by polytime
  have hC : ComputableInPolyTime (fun x : (CayleyTable × List ℕ) × ℕ × ℕ × ℕ × ℕ =>
      indE x.2.2.2.2 ((desc x.1.1).mulD x.2.2.1 x.2.2.2.1 * (basisL x.1.1).length + x.2.1)
        (primeL x.1.1 - 1))
      (encPair (encPair encTable encL) (encPair encUnary (encPair encUnary (encPair encUnary
        encUnary)))) encUnary := by polytime
  have hp : ComputableInPolyTime (fun x : (CayleyTable × List ℕ) × ℕ × ℕ × ℕ × ℕ =>
      primeL x.1.1)
      (encPair (encPair encTable encL) (encPair encUnary (encPair encUnary (encPair encUnary
        encUnary)))) encUnary := by polytime
  exact ((hA.unary_add' hB).unary_add' hC).unary_mod' hp

@[fun_prop] theorem liftCore_polyTime' {T : γ → CayleyTable} {g : γ → List ℕ} {i q s c : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hg : ComputableInPolyTime g enc encL)
    (hi : ComputableInPolyTime i enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => liftCore (T x) (g x) (i x) (q x) (s x) (c x)) enc encUnary :=
  liftCore_polyTime.comp (g := fun x => ((T x, g x), i x, q x, s x, c x))
    ((hT.prod hg).prod (hi.prod (hq.prod (hs.prod hc))))

theorem liftMat_polyTime : ComputableInPolyTime (fun x : CayleyTable × List ℕ => liftMat x.1 x.2)
    (encPair encTable encL) encFMat := by
  have := desc_polyTime
  have := basisL_polyTime
  unfold liftMat liftEntry; polytime

/-- The encoding of the inputs `(T, A, g, f')` of `liftRhs`. -/
abbrev encRhsIn : CayleyTable × FMat × List ℕ × List FVec ↪ List Bool :=
  encPair encTable (encPair encFMat (encPair encL (encList encFVec)))

theorem liftRhs_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × FMat × List ℕ × List FVec => liftRhs x.1 x.2.1 x.2.2.1 x.2.2.2)
    encRhsIn encFVec := by
  have := desc_polyTime
  have := basisL_polyTime
  have := primeL_polyTime
  have h1 : ComputableInPolyTime (fun q : (CayleyTable × FMat × List ℕ × List FVec) × ℕ =>
      q.1.2.2.1.getD (q.2 / (basisL q.1.1).length / (desc q.1.1).length) 0)
      (encPair encRhsIn encUnary) encUnary :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
  have h2 : ComputableInPolyTime (fun q : (CayleyTable × FMat × List ℕ × List FVec) × ℕ =>
      q.1.2.2.1.getD (q.2 / (basisL q.1.1).length % (desc q.1.1).length) 0)
      (encPair encRhsIn encUnary) encUnary :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
  have h3 : ComputableInPolyTime (fun q : (CayleyTable × FMat × List ℕ × List FVec) × ℕ =>
      q.1.2.2.2.getD (q.1.2.2.1.getD (q.2 / (basisL q.1.1).length / (desc q.1.1).length) 0 *
        (desc q.1.1).length + q.1.2.2.1.getD (q.2 / (basisL q.1.1).length % (desc q.1.1).length) 0)
        []) (encPair encRhsIn encUnary) encFVec :=
    ComputableInPolyTime.listGetDWithInput (by polytime)
      ((h1.unary_mul' (by polytime)).unary_add' h2) []
  have hV1 : ComputableInPolyTime (fun q : (CayleyTable × FMat × List ℕ × List FVec) × ℕ =>
      velt (mulVecF (primeL q.1.1) (basisL q.1.1).length q.1.2.1
        (fV q.1.1 (q.2 / (basisL q.1.1).length / (desc q.1.1).length)
          (q.2 / (basisL q.1.1).length % (desc q.1.1).length))) (q.2 % (basisL q.1.1).length))
      (encPair encRhsIn encUnary) encUnary := by polytime
  have hV2 : ComputableInPolyTime (fun q : (CayleyTable × FMat × List ℕ × List FVec) × ℕ =>
      velt (q.1.2.2.2.getD (q.1.2.2.1.getD (q.2 / (basisL q.1.1).length / (desc q.1.1).length) 0 *
        (desc q.1.1).length + q.1.2.2.1.getD (q.2 / (basisL q.1.1).length % (desc q.1.1).length) 0)
        []) (q.2 % (basisL q.1.1).length)) (encPair encRhsIn encUnary) encUnary :=
    velt_polyTime' h3 (by polytime)
  have hp : ComputableInPolyTime (fun q : (CayleyTable × FMat × List ℕ × List FVec) × ℕ =>
      primeL q.1.1) (encPair encRhsIn encUnary) encUnary := by polytime
  have hE := (hV1.unary_add' (hp.unary_sub' hV2)).unary_mod' hp
  have hB : ComputableInPolyTime (fun q : (CayleyTable × FMat × List ℕ × List FVec) × ℕ =>
      [(velt (mulVecF (primeL q.1.1) (basisL q.1.1).length q.1.2.1
        (fV q.1.1 (q.2 / (basisL q.1.1).length / (desc q.1.1).length)
          (q.2 / (basisL q.1.1).length % (desc q.1.1).length))) (q.2 % (basisL q.1.1).length) +
        (primeL q.1.1 - velt (q.1.2.2.2.getD (q.1.2.2.1.getD (q.2 / (basisL q.1.1).length /
          (desc q.1.1).length) 0 * (desc q.1.1).length + q.1.2.2.1.getD (q.2 /
            (basisL q.1.1).length % (desc q.1.1).length) 0) []) (q.2 % (basisL q.1.1).length))) %
        primeL q.1.1]) (encPair encRhsIn encUnary) encL := by
    clear hV1 hV2 h1 h2 h3
    polytime
  exact ComputableInPolyTime.mapWith (par := fun x => x) hB ComputableInPolyTime.id'
    (by polytime)

theorem liftSol_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × FMat × List ℕ × List FVec => liftSol x.1 x.2.1 x.2.2.1 x.2.2.2)
    encRhsIn encFVec := by
  have := desc_polyTime
  have := basisL_polyTime
  have := primeL_polyTime
  have hm : ComputableInPolyTime (fun x : CayleyTable × FMat × List ℕ × List FVec =>
      liftMat x.1 x.2.2.1) encRhsIn encFMat :=
    liftMat_polyTime.comp (g := fun x : CayleyTable × FMat × List ℕ × List FVec => (x.1, x.2.2.1))
      (by polytime)
  have hr := liftRhs_polyTime
  have hs : ComputableInPolyTime (fun x : CayleyTable × FMat × List ℕ × List FVec =>
      FpLA.solve (primeL x.1) ((desc x.1).length * (desc x.1).length * (basisL x.1).length)
        ((desc x.1).length * (basisL x.1).length) (liftMat x.1 x.2.2.1)
        (liftRhs x.1 x.2.1 x.2.2.1 x.2.2.2)) encRhsIn (encOption encFVec) :=
    FpLA.solve_polyTime.comp (g := fun x : CayleyTable × FMat × List ℕ × List FVec =>
      ((primeL x.1, (desc x.1).length * (desc x.1).length * (basisL x.1).length,
        (desc x.1).length * (basisL x.1).length, liftMat x.1 x.2.2.1),
        liftRhs x.1 x.2.1 x.2.2.1 x.2.2.2)) (by polytime)
  unfold liftSol; polytime

@[fun_prop] theorem liftSol_polyTime' {T : γ → CayleyTable} {A : γ → FMat} {g : γ → List ℕ}
    {f : γ → List FVec}
    (hT : ComputableInPolyTime T enc encTable) (hA : ComputableInPolyTime A enc encFMat)
    (hg : ComputableInPolyTime g enc encL) (hf : ComputableInPolyTime f enc (encList encFVec)) :
    ComputableInPolyTime (fun x => liftSol (T x) (A x) (g x) (f x)) enc encFVec :=
  liftSol_polyTime.comp (g := fun x => (T x, A x, g x, f x)) (hT.prod (hA.prod (hg.prod hf)))

end GroupIso.Layer

namespace GroupIso.Layer

open CayleyTable GroupIsoSec Turing.MultiTapeTM GroupIsoSec.ModAlg

variable {γ : Type} {enc : γ ↪ List Bool}

/-- The encoding of the parameters `(T, S, α_o, α_i, b, σ)` of `liftL`. -/
abbrev encLiftIn : CayleyTable × CayleyTable × FMat × FMat × FVec × List ℕ ↪ List Bool :=
  encPair encTable (encPair encTable (encPair encFMat (encPair encFMat (encPair encFVec encL))))

theorem liftElt_polyTime : ComputableInPolyTime
    (fun x : (CayleyTable × CayleyTable × FMat × FMat × FVec × List ℕ) × ℕ =>
      liftElt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2)
    (encPair encLiftIn encUnary) encUnary := by
  have := desc_polyTime
  have := basisL_polyTime
  have := primeL_polyTime
  have hσ : ComputableInPolyTime
      (fun x : (CayleyTable × CayleyTable × FMat × FMat × FVec × List ℕ) × ℕ =>
        x.1.2.2.2.2.2.getD (qIdx x.1.1 (eacharL x.1.1) x.2) 0) (encPair encLiftIn encUnary)
        encUnary :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
  have hv : ComputableInPolyTime
      (fun x : (CayleyTable × CayleyTable × FMat × FMat × FVec × List ℕ) × ℕ =>
        (List.range (basisL x.1.1).length).map fun i =>
          [(velt (mulVecF (primeL x.1.1) (basisL x.1.1).length x.1.2.2.2.1
              (crdV x.1.1 (x.1.1.mulD x.2 (invElt x.1.1 (secL x.1.1
                (qIdx x.1.1 (eacharL x.1.1) x.2)))))) i +
            velt x.1.2.2.2.2.1 (qIdx x.1.1 (eacharL x.1.1) x.2 * (basisL x.1.1).length + i)) %
              primeL x.1.1]) (encPair encLiftIn encUnary) encFVec := by
    polytime
  unfold liftElt; polytime

theorem liftL_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × CayleyTable × FMat × FMat × FVec × List ℕ =>
      liftL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encLiftIn encL := by
  unfold liftL
  exact ComputableInPolyTime.mapWith (par := fun x => x) liftElt_polyTime
    ComputableInPolyTime.id' (by polytime)

@[fun_prop] theorem liftL_polyTime' {T S : γ → CayleyTable} {αo αi : γ → FMat} {b : γ → FVec}
    {σ : γ → List ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hS : ComputableInPolyTime S enc encTable)
    (ho : ComputableInPolyTime αo enc encFMat) (hi : ComputableInPolyTime αi enc encFMat)
    (hb : ComputableInPolyTime b enc encFVec) (hσ : ComputableInPolyTime σ enc encL) :
    ComputableInPolyTime (fun x => liftL (T x) (S x) (αo x) (αi x) (b x) (σ x)) enc encL :=
  liftL_polyTime.comp (g := fun x => (T x, S x, αo x, αi x, b x, σ x))
    (hT.prod (hS.prod (ho.prod (hi.prod (hb.prod hσ)))))

theorem dimsOK_polyTime : ComputableInPolyTime (fun x : CayleyTable × CayleyTable => dimsOK x.1 x.2)
    encTablePair encBool := by
  have := basisL_polyTime
  have := primeL_polyTime
  unfold dimsOK; polytime

/-- The encoding of the inputs `(T, S, ψL, k₀, w)` of `liftIsoOut`. -/
abbrev encIsoOutIn : CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) × List ℕ ↪ List Bool :=
  encPair encTable (encPair encTable (encPair encL (encPair (encPair encFMat encL) encL)))

theorem liftIsoOut_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) × List ℕ =>
      liftIsoOut x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encIsoOutIn encL := by
  have := desc_polyTime
  have hy : ComputableInPolyTime
      (fun x : CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) × List ℕ =>
        yL x.1 x.2.1 x.2.2.1 x.2.2.2.1) encIsoOutIn (encList encFVec) :=
    yL_polyTime.comp (g := fun x : CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) ×
      List ℕ => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)) (by polytime)
  have hg : ComputableInPolyTime
      (fun q : (CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) × List ℕ) × ℕ =>
        q.1.2.2.1.getD (q.1.2.2.2.1.2.getD ((decG q.1.1 q.1.2.2.2.2).getD q.2 0) 0) 0)
      (encPair encIsoOutIn encUnary) encUnary := by
    have h1 : ComputableInPolyTime
        (fun q : (CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) × List ℕ) × ℕ =>
          (decG q.1.1 q.1.2.2.2.2).getD q.2 0) (encPair encIsoOutIn encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
    have h2 : ComputableInPolyTime
        (fun q : (CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) × List ℕ) × ℕ =>
          q.1.2.2.2.1.2.getD ((decG q.1.1 q.1.2.2.2.2).getD q.2 0) 0)
        (encPair encIsoOutIn encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput (by polytime) h1 0
    exact ComputableInPolyTime.listGetDWithInput (by polytime) h2 0
  have hσ : ComputableInPolyTime
      (fun x : CayleyTable × CayleyTable × List ℕ × (FMat × List ℕ) × List ℕ =>
        (List.range (desc x.1).length).map fun q =>
          x.2.2.1.getD (x.2.2.2.1.2.getD ((decG x.1 x.2.2.2.2).getD q 0) 0) 0)
      encIsoOutIn encL :=
    ComputableInPolyTime.mapWith (par := fun x => x) hg ComputableInPolyTime.id' (by polytime)
  unfold liftIsoOut; polytime

theorem liftAutOut_polyTime : ComputableInPolyTime (fun x : CayleyTable × List ℕ => liftAutOut x.1 x.2)
    (encPair encTable encL) encL := by
  have := basisL_polyTime
  have := xL_polyTime
  unfold liftAutOut; polytime

end GroupIso.Layer

namespace GroupIso.Layer

open CayleyTable GroupIsoSec Turing.MultiTapeTM GroupIsoSec.ModAlg

/-! ### The two sub-steps -/

section Algs

variable {modA : ModuleCompatInst → ModuleCompatInst.Out} {h2A : CohomTransInst → TransOut}

/-- The encoding of the inputs of `liftIsoCore`. -/
abbrev encCoreIn : (CayleyTable × CayleyTable) × List ℕ × List (List ℕ) ↪ List Bool :=
  encPair encTablePair (encPair encL encPermLs)

/-- The encoding of a pair `(matrix, permutation)`. -/
abbrev encKPair : FMat × List ℕ ↪ List Bool := encPair encFMat encL

/-- The encoding of the answers of `group:module-transport`, in the form used here. -/
abbrev encModOut' : Option ((FMat × List ℕ) × List (FMat × List ℕ)) ↪ List Bool :=
  encOption (encPair encKPair (encList encKPair))

theorem modStage_polyTime (hmod : ComputableInPolyTime modA ModuleCompatInst.enc
    ModuleCompatInst.encOut) {α : Type} {encA : α ↪ List Bool}
    {T S : α → CayleyTable} {ψ : α → List ℕ} {gens : α → List (List ℕ)}
    (hT : ComputableInPolyTime T encA encTable) (hS : ComputableInPolyTime S encA encTable)
    (hψ : ComputableInPolyTime ψ encA encL) (hg : ComputableInPolyTime gens encA encPermLs) :
    ComputableInPolyTime (fun x => modA (modInst (T x) (S x) (ψ x) (gens x))) encA encModOut' :=
  hmod.comp (modInst_polyTime.comp (g := fun x => (T x, S x, ψ x, gens x))
    (hT.prod (hS.prod (hψ.prod hg))))

theorem h2Stage_polyTime (hh2 : ComputableInPolyTime h2A CohomTransInst.enc QTMTInst.encOut)
    {α : Type} {encA : α ↪ List Bool}
    {T S : α → CayleyTable} {ψ : α → List ℕ} {k₀ : α → FMat × List ℕ}
    {K : α → List (FMat × List ℕ)}
    (hT : ComputableInPolyTime T encA encTable) (hS : ComputableInPolyTime S encA encTable)
    (hψ : ComputableInPolyTime ψ encA encL) (hk : ComputableInPolyTime k₀ encA encKPair)
    (hK : ComputableInPolyTime K encA (encList encKPair)) :
    ComputableInPolyTime (fun x => h2A (cohInst (T x) (S x) (ψ x) (k₀ x) (K x))) encA
      QTMTInst.encOut :=
  hh2.comp (cohInst_polyTime.comp (g := fun x => (T x, S x, ψ x, k₀ x, K x))
    (hT.prod (hS.prod (hψ.prod (hk.prod hK)))))

theorem liftIsoCore_polyTime
    (hmod : ComputableInPolyTime modA ModuleCompatInst.enc ModuleCompatInst.encOut)
    (hh2 : ComputableInPolyTime h2A CohomTransInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (liftIsoCore modA h2A) encCoreIn (encOption encL) := by
  have hm := modStage_polyTime hmod (encA := encCoreIn) (T := fun x : (CayleyTable × CayleyTable) × List ℕ ×
      List (List ℕ) => x.1.1) (S := fun x => x.1.2) (ψ := fun x => x.2.1) (gens := fun x => x.2.2)
    (by polytime) (by polytime) (by polytime) (by polytime)
  have hh := h2Stage_polyTime hh2 (encA := encPair encCoreIn (encPair encKPair (encList encKPair)))
    (T := fun y : ((CayleyTable × CayleyTable) × List ℕ × List (List ℕ)) ×
      ((FMat × List ℕ) × List (FMat × List ℕ)) => y.1.1.1) (S := fun y => y.1.1.2)
    (ψ := fun y => y.1.2.1) (k₀ := fun y => y.2.1) (K := fun y => y.2.2)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  have hout : ComputableInPolyTime
      (fun z : (((CayleyTable × CayleyTable) × List ℕ × List (List ℕ)) ×
          ((FMat × List ℕ) × List (FMat × List ℕ))) × (List ℕ × List (List ℕ)) =>
        some (liftIsoOut z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.2.1 z.2.1))
      (encPair (encPair encCoreIn (encPair encKPair (encList encKPair)))
        (encPair (encList encUnary) (encList (encList encUnary)))) (encOption encL) := by
    have h : ComputableInPolyTime
        (fun z : (((CayleyTable × CayleyTable) × List ℕ × List (List ℕ)) ×
          ((FMat × List ℕ) × List (FMat × List ℕ))) × (List ℕ × List (List ℕ)) =>
          liftIsoOut z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.2.1 z.2.1)
        (encPair (encPair encCoreIn (encPair encKPair (encList encKPair)))
          (encPair (encList encUnary) (encList (encList encUnary)))) encL :=
      liftIsoOut_polyTime.comp (g := fun z : (((CayleyTable × CayleyTable) × List ℕ ×
        List (List ℕ)) × ((FMat × List ℕ) × List (FMat × List ℕ))) × (List ℕ × List (List ℕ)) =>
        (z.1.1.1.1, z.1.1.1.2, z.1.1.2.1, z.1.2.1, z.2.1)) (by polytime)
    exact (ComputableInPolyTime.optionSome encL).comp h
  have hinner : ComputableInPolyTime
      (fun y : ((CayleyTable × CayleyTable) × List ℕ × List (List ℕ)) ×
          ((FMat × List ℕ) × List (FMat × List ℕ)) =>
        (h2A (cohInst y.1.1.1 y.1.1.2 y.1.2.1 y.2.1 y.2.2)).elim none fun t =>
          some (liftIsoOut y.1.1.1 y.1.1.2 y.1.2.1 y.2.1 t.1))
      (encPair encCoreIn (encPair encKPair (encList encKPair))) (encOption encL) :=
    ComputableInPolyTime.optionElimWithInput
      (value := fun y : ((CayleyTable × CayleyTable) × List ℕ × List (List ℕ)) ×
          ((FMat × List ℕ) × List (FMat × List ℕ)) =>
        h2A (cohInst y.1.1.1 y.1.1.2 y.1.2.1 y.2.1 y.2.2))
      (fallback := fun _ => none)
      (body := fun y t => some (liftIsoOut y.1.1.1 y.1.1.2 y.1.2.1 y.2.1 t.1))
      hh (ComputableInPolyTime.const _) hout
  exact ComputableInPolyTime.optionElimWithInput
    (value := fun x : (CayleyTable × CayleyTable) × List ℕ × List (List ℕ) =>
      modA (modInst x.1.1 x.1.2 x.2.1 x.2.2))
    (fallback := fun _ => none)
    (body := fun x m => (h2A (cohInst x.1.1 x.1.2 x.2.1 m.1 m.2)).elim none fun t =>
      some (liftIsoOut x.1.1 x.1.2 x.2.1 m.1 t.1))
    hm (ComputableInPolyTime.const _) hinner

theorem liftIsoAlg_polyTime
    (hmod : ComputableInPolyTime modA ModuleCompatInst.enc ModuleCompatInst.encOut)
    (hh2 : ComputableInPolyTime h2A CohomTransInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (liftIsoAlg modA h2A) (encPair encTablePair encIsoCosetOut)
      (encOption (encList encUnary)) := by
  have hc := liftIsoCore_polyTime hmod hh2
  have hd := dimsOK_polyTime
  have hbody : ComputableInPolyTime
      (fun z : ((CayleyTable × CayleyTable) × IsoCosetOut) × (List ℕ × List (List ℕ)) =>
        if dimsOK z.1.1.1 z.1.1.2 then liftIsoCore modA h2A ((z.1.1.1, z.1.1.2), z.2) else none)
      (encPair (encPair encTablePair encIsoCosetOut) (encPair (encList encUnary)
        (encList (encList encUnary)))) (encOption encL) := by
    have h1 : ComputableInPolyTime
        (fun z : ((CayleyTable × CayleyTable) × IsoCosetOut) × (List ℕ × List (List ℕ)) =>
          dimsOK z.1.1.1 z.1.1.2) (encPair (encPair encTablePair encIsoCosetOut)
            (encPair (encList encUnary) (encList (encList encUnary)))) encBool :=
      hd.comp (g := fun z : ((CayleyTable × CayleyTable) × IsoCosetOut) ×
        (List ℕ × List (List ℕ)) => (z.1.1.1, z.1.1.2)) (by polytime)
    have h2 : ComputableInPolyTime
        (fun z : ((CayleyTable × CayleyTable) × IsoCosetOut) × (List ℕ × List (List ℕ)) =>
          liftIsoCore modA h2A ((z.1.1.1, z.1.1.2), z.2))
        (encPair (encPair encTablePair encIsoCosetOut) (encPair (encList encUnary)
          (encList (encList encUnary)))) (encOption encL) :=
      hc.comp (g := fun z : ((CayleyTable × CayleyTable) × IsoCosetOut) ×
        (List ℕ × List (List ℕ)) => ((z.1.1.1, z.1.1.2), z.2)) (by polytime)
    exact ComputableInPolyTime.ite h1 h2 (ComputableInPolyTime.const _)
  exact ComputableInPolyTime.optionElimWithInput
    (value := fun x : (CayleyTable × CayleyTable) × IsoCosetOut => x.2)
    (fallback := fun _ => none)
    (body := fun x c => if dimsOK x.1.1 x.1.2 then liftIsoCore modA h2A ((x.1.1, x.1.2), c) else none)
    (by polytime) (ComputableInPolyTime.const _) hbody

theorem liftImageAlg_polyTime
    (hmod : ComputableInPolyTime modA ModuleCompatInst.enc ModuleCompatInst.encOut)
    (hh2 : ComputableInPolyTime h2A CohomTransInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (liftImageAlg modA h2A) (encPair encTable encPermLs) encPermLs := by
  have := desc_polyTime
  have hm := modStage_polyTime hmod (encA := encPair encTable encPermLs)
    (T := fun x : CayleyTable × List (List ℕ) => x.1)
    (S := fun x => x.1) (ψ := fun x => List.range (desc x.1).length) (gens := fun x => x.2)
    (by polytime) (by polytime) (by polytime) (by polytime)
  have hh := h2Stage_polyTime hh2
    (encA := encPair (encPair encTable encPermLs) (encPair encKPair (encList encKPair)))
    (T := fun y : (CayleyTable × List (List ℕ)) × ((FMat × List ℕ) × List (FMat × List ℕ)) =>
      y.1.1) (S := fun y => y.1.1) (ψ := fun y => List.range (desc y.1.1).length)
    (k₀ := fun y => y.2.1) (K := fun y => y.2.2)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  have hout : ComputableInPolyTime
      (fun z : ((CayleyTable × List (List ℕ)) × ((FMat × List ℕ) × List (FMat × List ℕ))) ×
          (List ℕ × List (List ℕ)) => z.2.2.map (liftAutOut z.1.1.1))
      (encPair (encPair (encPair encTable encPermLs) (encPair encKPair (encList encKPair)))
        (encPair (encList encUnary) (encList (encList encUnary)))) encPermLs :=
    ComputableInPolyTime.mapWith (par := fun z : ((CayleyTable × List (List ℕ)) ×
      ((FMat × List ℕ) × List (FMat × List ℕ))) × (List ℕ × List (List ℕ)) => z.1.1.1)
      liftAutOut_polyTime (by polytime) (by polytime)
  have hinner : ComputableInPolyTime
      (fun y : (CayleyTable × List (List ℕ)) × ((FMat × List ℕ) × List (FMat × List ℕ)) =>
        (h2A (cohInst y.1.1 y.1.1 (List.range (desc y.1.1).length) y.2.1 y.2.2)).elim []
          fun t => t.2.map (liftAutOut y.1.1))
      (encPair (encPair encTable encPermLs) (encPair encKPair (encList encKPair))) encPermLs :=
    ComputableInPolyTime.optionElimWithInput
      (value := fun y : (CayleyTable × List (List ℕ)) × ((FMat × List ℕ) × List (FMat × List ℕ)) =>
        h2A (cohInst y.1.1 y.1.1 (List.range (desc y.1.1).length) y.2.1 y.2.2))
      (fallback := fun _ => [])
      (body := fun y t => t.2.map (liftAutOut y.1.1))
      hh (ComputableInPolyTime.const _) hout
  exact ComputableInPolyTime.optionElimWithInput
    (value := fun x : CayleyTable × List (List ℕ) =>
      modA (modInst x.1 x.1 (List.range (desc x.1).length) x.2))
    (fallback := fun _ => [])
    (body := fun x m => (h2A (cohInst x.1 x.1 (List.range (desc x.1).length) m.1 m.2)).elim []
      fun t => t.2.map (liftAutOut x.1))
    hm (ComputableInPolyTime.const _) hinner

end Algs

end GroupIso.Layer
