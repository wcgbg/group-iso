import GroupIso.Deg2.W8ClTwo.ResidualAlg
import GroupIso.Deg2.Alg.Size
import GroupIso.Deg2.Cl.Access

/-!
# The additive residual equations of one branch: polynomial time

Certificates for the list algorithm of `W8ClTwo/ResidualAlg.lean`. The numbered vectors of `W⁺`
number at most `p · budget²`, unary in the input; the folds store permutations of that many
points.
-/

namespace GroupIso.W8ClTwo

open Matrix Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.Deg2
  GroupIso.Deg2.W3Cl GroupIso.W5Cl GroupIso.Deg2.R4b GroupIso.GroupIsoSec
  GroupIso.GroupIsoSec.ModAlg Deg2.Alg Deg2.Alg2.FpA GroupIso.Deg2.Cl

variable {γ : Type} {enc : γ ↪ List Bool}

theorem nPts_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ => nPts x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) encUnary)) encUnary := by
  unfold nPts
  have hw : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ => wN x.2.1)
      (encPair encUnary (encPair (encList encUnary) encUnary)) encUnary :=
    wN_polyTime' (by polytime)
  have ha : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ => allVecs x.1 (wN x.2.1) x.2.2)
      (encPair encUnary (encPair (encList encUnary) encUnary)) (encList encFVec) :=
    allVecs_polyTime' (by polytime) hw (by polytime)
  polytime

theorem nPts_polyTime' {p B : γ → ℕ} {dims : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hB : ComputableInPolyTime B enc encUnary) :
    ComputableInPolyTime (fun a => nPts (p a) (dims a) (B a)) enc encUnary :=
  nPts_polyTime.comp (g := fun a => (p a, dims a, B a)) (hp.prod (hd.prod hB))

theorem permOfL_polyTime' {p B : γ → ℕ} {dims : γ → List ℕ} {gk : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hB : ComputableInPolyTime B enc encUnary)
    (hg : ComputableInPolyTime gk enc (encList encFMat)) :
    ComputableInPolyTime (fun a => permOfL (p a) (dims a) (B a) (gk a)) enc (encList encUnary) :=
  permOfL_polyTime.comp (g := fun a => (p a, dims a, B a, gk a)) (hp.prod (hd.prod (hB.prod hg)))

/-- The input format of `akIn`. -/
abbrev encAkIn : ℕ × List ℕ × ℕ × List (List FMat) × ℕ × List FVec ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair encUnary (encPair
    (encList (encList encFMat)) (encPair encUnary (encList encFVec)))))

theorem akIn_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × ℕ × List (List FMat) × ℕ × List FVec =>
      akIn x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encAkIn AddKerInst.enc := by
  have hn : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ × List (List FMat) × ℕ × List FVec =>
      nPts x.1 x.2.1 x.2.2.1) encAkIn encUnary :=
    nPts_polyTime' (by polytime) (by polytime) (by polytime)
  have hl : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ × List (List FMat) × ℕ × List FVec =>
      x.2.2.2.1.map (permOfL x.1 x.2.1 x.2.2.1)) encAkIn (encList (encList encUnary)) := by
    refine mapWithInput (f := fun (x : ℕ × List ℕ × ℕ × List (List FMat) × ℕ × List FVec)
      (gk : List FMat) => permOfL x.1 x.2.1 x.2.2.1 gk) (by polytime) ?_
    exact permOfL_polyTime' (by polytime) (by polytime) (by polytime) (by polytime)
  have hp : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ × List (List FMat) × ℕ × List FVec =>
      x.1) encAkIn encUnary := by polytime
  have hm : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ × List (List FMat) × ℕ × List FVec =>
      x.2.2.2.2.1) encAkIn encUnary := by polytime
  have he : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ × List (List FMat) × ℕ × List FVec =>
      x.2.2.2.2.2) encAkIn (encList QTMTInst.encFVec) := by polytime
  have h1 : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ × List (List FMat) × ℕ × List FVec =>
      AddKerInst.equivTuple (akIn x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)) encAkIn
      (encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
        (encPair encUnary (encList QTMTInst.encFVec))))) :=
    hn.prod (hl.prod (hp.prod (hm.prod he)))
  have h2 : ComputableInPolyTime AddKerInst.equivTuple.symm
      (encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
        (encPair encUnary (encList QTMTInst.encFVec))))) AddKerInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [AddKerInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  convert h2.comp h1 using 1
  funext x
  exact (Equiv.symm_apply_apply _ _).symm

/-! ### Permutations -/

theorem length_mulM_le (m : ℕ) (σ τ : List ℕ) : (encList encUnary (mulM m σ τ)).length ≤
    m * (2 * m + 1) := by
  refine len_list (by simp [mulM, permMulL]) fun e he => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  rw [len_unary]
  by_cases hm : m = 0
  · subst hm; simp [permMulL] at hx
  · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hm)).le

theorem mulM_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => mulM x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
  unfold mulM
  have h := permMulL_polyTime' (enc := encPair encUnary (encPair (encList encUnary)
    (encList encUnary))) (m := fun x => x.1) (σ := fun x => x.2.1) (τ := fun x => x.2.2)
    (by polytime) (by polytime) (by polytime)
  polytime

theorem mulM_polyTime' {m : γ → ℕ} {σ τ : γ → List ℕ} (hm : ComputableInPolyTime m enc encUnary)
    (hσ : ComputableInPolyTime σ enc (encList encUnary))
    (hτ : ComputableInPolyTime τ enc (encList encUnary)) :
    ComputableInPolyTime (fun a => mulM (m a) (σ a) (τ a)) enc (encList encUnary) :=
  mulM_polyTime.comp (g := fun a => (m a, σ a, τ a)) (hm.prod (hσ.prod hτ))

theorem powPermL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × ℕ => powPermL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) encUnary)) (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => powStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      (encList encUnary) := by
    unfold powStep
    exact mulM_polyTime' (by polytime) (by polytime) (by polytime)
  have hgrowth : PolyBounded
      (fun x : ℕ × List ℕ × ℕ => (encPair encUnary (encPair (encList encUnary) encUnary) x).length)
      (fun x => x.1 * (2 * x.1 + 1)) := by
    have h1 : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ => x.1 * (2 * x.1 + 1))
        (encPair encUnary (encPair (encList encUnary) encUnary)) encUnary := by polytime
    exact h1.polyBounded
  have h := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encList encUnary) (encP := encPair encUnary (encList encUnary))
    (par := fun x : ℕ × List ℕ × ℕ => (x.1, x.2.1)) (list := fun x => List.range x.2.2)
    (init := fun x => List.range x.1) (step := fun par => powStep par.1 par.2)
    (by polytime) (by polytime) (by polytime) hstep hgrowth
    (fun x st _ _ => (length_mulM_le _ _ _).trans (Nat.le_add_left _ _))
  exact h

theorem powPermL_polyTime' {m k : γ → ℕ} {σ : γ → List ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hσ : ComputableInPolyTime σ enc (encList encUnary))
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => powPermL (m a) (σ a) (k a)) enc (encList encUnary) :=
  powPermL_polyTime.comp (g := fun a => (m a, σ a, k a)) (hm.prod (hσ.prod hk))

theorem prodLiftsL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List (List ℕ) × FVec => prodLiftsL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList (encList encUnary)) encFVec)) (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℕ) × FVec) × List ℕ) × ℕ =>
        liftStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (encPair (encList (encList encUnary)) encFVec))
        (encList encUnary)) encUnary) (encList encUnary) := by
    unfold liftStep
    refine mulM_polyTime' (by polytime) (by polytime) ?_
    exact powPermL_polyTime' (by polytime) (by polytime)
      (vel_polyTime' (by polytime) (by polytime))
  have hgrowth : PolyBounded (fun x : ℕ × List (List ℕ) × FVec =>
      (encPair encUnary (encPair (encList (encList encUnary)) encFVec) x).length)
      (fun x => x.1 * (2 * x.1 + 1)) := by
    have h1 : ComputableInPolyTime (fun x : ℕ × List (List ℕ) × FVec => x.1 * (2 * x.1 + 1))
        (encPair encUnary (encPair (encList (encList encUnary)) encFVec)) encUnary := by polytime
    exact h1.polyBounded
  have h := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encList encUnary) (encP := encPair encUnary (encPair (encList (encList encUnary))
      encFVec))
    (par := fun x : ℕ × List (List ℕ) × FVec => x) (list := fun x => List.range x.2.1.length)
    (init := fun x => List.range x.1) (step := fun par => liftStep par.1 par.2.1 par.2.2)
    id' (by polytime) (by polytime) hstep hgrowth
    (fun x st _ _ => (length_mulM_le _ _ _).trans (Nat.le_add_left _ _))
  exact h

/-! ### Matrices and tuples -/

theorem colsL_polyTime : ComputableInPolyTime (fun x : ℕ × List FVec => colsL x.1 x.2)
    (encPair encUnary (encList encFVec)) encFMat := by
  unfold colsL
  polytime

theorem unitIdx_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ =>
    unitIdx x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by
  unfold unitIdx
  have hu : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ => unitL x.2.1 x.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encFVec := by
    unfold unitL
    polytime
  have ha : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ => allVecs x.1 x.2.1 x.2.2.1)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) (encList encFVec) :=
    allVecs_polyTime' (by polytime) (by polytime) (by polytime)
  exact (ComputableInPolyTime.idxOf encFVec).comp (ha.prod hu)

/-- The input format of the entries of `matOfPermK`. -/
abbrev encMP : ((ℕ × ℕ × ℕ × List ℕ) × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encList encUnary))))
    encUnary) encUnary

theorem matOfPermK_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List ℕ =>
    matOfPermK x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encUnary)))) encFMat := by
  unfold matOfPermK
  have ha : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ × List ℕ) × ℕ) × ℕ =>
      allVecs q.1.1.1 q.1.1.2.1 q.1.1.2.2.1) encMP (encList encFVec) :=
    allVecs_polyTime' (by polytime) (by polytime) (by polytime)
  have hu : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ × List ℕ) × ℕ) × ℕ =>
      unitIdx q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.2) encMP encUnary :=
    unitIdx_polyTime.comp (g := fun q : ((ℕ × ℕ × ℕ × List ℕ) × ℕ) × ℕ =>
      (q.1.1.1, q.1.1.2.1, q.1.1.2.2.1, q.2)) (by polytime)
  have h1 : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ × List ℕ) × ℕ) × ℕ =>
      q.1.1.2.2.2.getD (unitIdx q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.2) 0) encMP encUnary := by
    polytime
  have h2 : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ × List ℕ) × ℕ) × ℕ =>
      (allVecs q.1.1.1 q.1.1.2.1 q.1.1.2.2.1).getD
        (q.1.1.2.2.2.getD (unitIdx q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.2) 0) []) encMP encFVec := by
    polytime
  have h3 := vel_polyTime' h2 (by polytime : ComputableInPolyTime
    (fun q : ((ℕ × ℕ × ℕ × List ℕ) × ℕ) × ℕ => q.1.2) encMP encUnary)
  have hbody : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ × List ℕ) × ℕ) × ℕ =>
      [vel ((allVecs q.1.1.1 q.1.1.2.1 q.1.1.2.2.1).getD
        (q.1.1.2.2.2.getD (unitIdx q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.2) 0) []) q.1.2])
      encMP QTMTInst.encElt := by
    polytime
  have hrow : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × List ℕ) × ℕ =>
      (List.range q.1.2.1).map fun c => [vel ((allVecs q.1.1 q.1.2.1 q.1.2.2.1).getD
        (q.1.2.2.2.getD (unitIdx q.1.1 q.1.2.1 q.1.2.2.1 c) 0) []) q.2])
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encList encUnary))))
        encUnary) encFVec :=
    mapWithInput (f := fun (q : (ℕ × ℕ × ℕ × List ℕ) × ℕ) (c : ℕ) =>
      [vel ((allVecs q.1.1 q.1.2.1 q.1.2.2.1).getD
        (q.1.2.2.2.getD (unitIdx q.1.1 q.1.2.1 q.1.2.2.1 c) 0) []) q.2])
      (by polytime) hbody
  exact mapWithInput (f := fun (x : ℕ × ℕ × ℕ × List ℕ) (r : ℕ) =>
      (List.range x.2.1).map fun c => [vel ((allVecs x.1 x.2.1 x.2.2.1).getD
        (x.2.2.2.getD (unitIdx x.1 x.2.1 x.2.2.1 c) 0) []) r])
    (by polytime) hrow

theorem tupOfPermL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ × List ℕ =>
    tupOfPermL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair encUnary (encList encUnary))))
    (encList encFMat) := by
  unfold tupOfPermL
  have hw : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ × List ℕ => wN x.2.1)
      (encPair encUnary (encPair (encList encUnary) (encPair encUnary (encList encUnary))))
      encUnary := wN_polyTime' (by polytime)
  have hm := matOfPermK_polyTime.comp (g := fun x : ℕ × List ℕ × ℕ × List ℕ =>
    (x.1, wN x.2.1, x.2.2.1, x.2.2.2)) ((ComputableInPolyTime.fst _ _).prod (hw.prod (by polytime)))
  exact prL_polyTime.comp (g := fun x : ℕ × List ℕ × ℕ × List ℕ =>
    (x.1, x.2.1, matOfPermK x.1 (wN x.2.1) x.2.2.1 x.2.2.2))
    ((ComputableInPolyTime.fst _ _).prod ((by polytime :
      ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ × List ℕ => x.2.1) _
        (encList encUnary)).prod hm))

theorem tupOfPermL_polyTime' {p B : γ → ℕ} {dims : γ → List ℕ} {l : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hB : ComputableInPolyTime B enc encUnary)
    (hl : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun a => tupOfPermL (p a) (dims a) (B a) (l a)) enc (encList encFMat) :=
  tupOfPermL_polyTime.comp (g := fun a => (p a, dims a, B a, l a)) (hp.prod (hd.prod (hB.prod hl)))

theorem tupMulL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ × List FMat × List FMat =>
    tupMulL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList encFMat) (encList encFMat))))
    (encList encFMat) := by
  unfold tupMulL
  polytime

/-! ### The answer -/

/-- The input format of `resOut`. -/
abbrev encResIn : (ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) × AddKerInst.Out ↪ List Bool :=
  encPair (encPair encUnary (encPair (encList encUnary) (encPair encUnary (encPair
    (encList encFMat) (encPair encUnary encFVec))))) AddKerInst.encOut

theorem resOut_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) × AddKerInst.Out =>
      resOut x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2)
    encResIn encAmbOut := by
  unfold resOut
  have hsol : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) × AddKerInst.Out =>
        FpLA.solve x.1.1 x.1.2.2.2.2.1 x.2.1.length (colsL x.1.2.2.2.2.1 x.2.1) x.1.2.2.2.2.2)
      encResIn (encOption encFVec) := by
    have hc := colsL_polyTime.comp (g := fun x : (ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) ×
      AddKerInst.Out => (x.1.2.2.2.2.1, x.2.1)) (encIn := encResIn) (by polytime)
    exact FpLA.solve_polyTime.comp (g := fun x : (ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) ×
      AddKerInst.Out => ((x.1.1, x.1.2.2.2.2.1, x.2.1.length, colsL x.1.2.2.2.2.1 x.2.1),
        x.1.2.2.2.2.2)) (by polytime)
  refine ComputableInPolyTime.optionElimWithInput hsol (by polytime) ?_
  have hz : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) × AddKerInst.Out) × FVec => q.1)
      (encPair encResIn encFVec) encResIn := ComputableInPolyTime.fst _ _
  have hp : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) × AddKerInst.Out) × FVec => q.1.1.1)
      (encPair encResIn encFVec) encUnary := by polytime
  have hd : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) × AddKerInst.Out) × FVec => q.1.1.2.1)
      (encPair encResIn encFVec) (encList encUnary) := by polytime
  have hB : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) × AddKerInst.Out) × FVec =>
        q.1.1.2.2.1) (encPair encResIn encFVec) encUnary := by polytime
  have hn := nPts_polyTime' hp hd hB
  have hpl := prodLiftsL_polyTime.comp (g := fun q : ((ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) ×
      AddKerInst.Out) × FVec => (nPts q.1.1.1 q.1.1.2.1 q.1.1.2.2.1, q.1.2.2.1, q.2))
    (hn.prod ((by polytime : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) × AddKerInst.Out) × FVec => q.1.2.2.1)
      _ (encList (encList encUnary))).prod (by polytime)))
  have ht := tupOfPermL_polyTime' hp hd hB hpl
  have hw := tupMulL_polyTime.comp (g := fun q : ((ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) ×
      AddKerInst.Out) × FVec => (q.1.1.1, q.1.1.2.1, q.1.1.2.2.2.1,
        tupOfPermL q.1.1.1 q.1.1.2.1 q.1.1.2.2.1
          (prodLiftsL (nPts q.1.1.1 q.1.1.2.1 q.1.1.2.2.1) q.1.2.2.1 q.2)))
    (hp.prod (hd.prod ((by polytime : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) × AddKerInst.Out) × FVec => q.1.1.2.2.2.1)
      _ (encList encFMat)).prod ht)))
  have hk : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) × AddKerInst.Out) × FVec =>
        q.1.2.2.2.map (tupOfPermL q.1.1.1 q.1.1.2.1 q.1.1.2.2.1))
      (encPair encResIn encFVec) (encList (encList encFMat)) := by
    refine mapWithInput (f := fun (q : ((ℕ × List ℕ × ℕ × List FMat × ℕ × FVec) ×
      AddKerInst.Out) × FVec) (l : List ℕ) => tupOfPermL q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 l)
      (by polytime) ?_
    exact tupOfPermL_polyTime' (by polytime) (by polytime) (by polytime) (by polytime)
  polytime

/-- The input format of the residual step. -/
noncomputable abbrev encResAlgIn : QTMTInst × FormsOut ↪ List Bool :=
  encPair QTMTInst.enc encFormsOut

theorem resAlg_polyTime {ak : AddKerInst → AddKerInst.Out}
    (hak : ComputableInPolyTime ak AddKerInst.enc AddKerInst.encOut) :
    ComputableInPolyTime (resAlg ak) encResAlgIn encAmbOut := by
  unfold resAlg
  refine ComputableInPolyTime.optionElimWithInput (by polytime) (by polytime) ?_
  have hJ : ComputableInPolyTime
      (fun q : (QTMTInst × FormsOut) × (List FMat × List (List FMat) × ℕ × List FVec × FVec) =>
        q.1.1) (encPair encResAlgIn (encPair (encList encFMat) (encPair (encList (encList encFMat))
          (encPair encUnary (encPair (encList encFVec) encFVec))))) QTMTInst.enc := by polytime
  have hp := q_p' hJ
  have hd := q_dims' hJ
  have hb := q_budget' hJ
  have hB : ComputableInPolyTime
      (fun q : (QTMTInst × FormsOut) × (List FMat × List (List FMat) × ℕ × List FVec × FVec) =>
        wB q.1.1.field.p q.1.1.budget) (encPair encResAlgIn (encPair (encList encFMat)
          (encPair (encList (encList encFMat)) (encPair encUnary (encPair (encList encFVec)
            encFVec))))) encUnary := by
    unfold wB; polytime
  have hai := akIn_polyTime.comp (g := fun q : (QTMTInst × FormsOut) ×
      (List FMat × List (List FMat) × ℕ × List FVec × FVec) =>
      (q.1.1.field.p, q.1.1.dims, wB q.1.1.field.p q.1.1.budget, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1))
    (hp.prod (hd.prod (hB.prod (by polytime))))
  have hao := hak.comp hai
  exact resOut_polyTime.comp (g := fun q : (QTMTInst × FormsOut) ×
      (List FMat × List (List FMat) × ℕ × List FVec × FVec) =>
      ((q.1.1.field.p, q.1.1.dims, wB q.1.1.field.p q.1.1.budget, q.2.1, q.2.2.2.1, q.2.2.2.2.2),
        ak (akIn q.1.1.field.p q.1.1.dims (wB q.1.1.field.p q.1.1.budget) q.2.2.1 q.2.2.2.1
          q.2.2.2.2.1))) ((hp.prod (hd.prod (hB.prod (by polytime)))).prod hao)

end GroupIso.W8ClTwo
