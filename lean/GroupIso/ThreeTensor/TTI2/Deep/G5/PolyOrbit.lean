import GroupIso.ThreeTensor.TTI2.Deep.G5.PolyFind

/-!
# Step G5: polynomial time of the orbit and the stabilizer

Not a section of the paper: as for Step G4 (`TTI2/Deep/G4/PolyOrbit.lean`), with the listed
subspace as part of the input: the orbit search `orbL5` (at most `budget · |S|` pairs processed,
each step appending at most one listed permutation in normal form, `W5Deep.mulN`), the Schreier
generators `schL5`, and the succinct generating set `gensKL5`
(`GroupIso.Cited.sims71_succinctGens`) are polynomial-time.
-/

namespace GroupIso.W6Deep

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt permMulL permInvL permMulL_polyTime' permInvL_polyTime'
  idL compress compress_polyTime)
open GroupIso.W4Cl (orbit filt filtOf bStep img same repIdx schreierG pairsN)
open GroupIso.W5Deep (mulN mulN_polyTime' length_mulN_le qm_polyTime qgens_polyTime
  findIdxWithInput4 pairsN_polyTime4 sgT sgT_polyTime)

/-! ### The orbit -/

/-- One step of the search for the instance and subspace `z`. -/
noncomputable def bStep5 (k : ℕ) (z : QTMTInst × List FVec) (L : List (List ℕ)) (ir : ℕ × ℕ) :
    List (List ℕ) :=
  bStep (mulN z.1.m) (permInvL z.1.m) (inD5 z.1 k z.2) z.1.gens L ir

/-- The encoding of the search contexts. -/
noncomputable abbrev encCtx5 : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) ↪ List Bool :=
  encPair (encPair encX5 encPermLs) (encPair encUnary encUnary)

theorem img5_polyTime : ComputableInPolyTime
    (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      mulN x.1.1.1.m (x.1.2.getD x.2.1 []) (x.1.1.1.gens.getD x.2.2 [])) encCtx5 encPermL := by
  have hI : ComputableInPolyTime (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.1.1) encCtx5 QTMTInst.enc := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hL : ComputableInPolyTime (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.2) encCtx5 encPermLs := (snd _ _).comp (fst _ _)
  exact mulN_polyTime' (qm_polyTime.comp hI)
    (listGetDWithInput hL ((fst _ _).comp (snd _ _)) [])
    (listGetDWithInput (qgens_polyTime.comp hI) ((snd _ _).comp (snd _ _)) [])

theorem inD5_polyTime' (k : ℕ) {γ : Type} {enc : γ ↪ List Bool} {z : γ → QTMTInst × List FVec}
    {l : γ → List ℕ} (hz : ComputableInPolyTime z enc encX5)
    (hl : ComputableInPolyTime l enc encPermL) :
    ComputableInPolyTime (fun x => inD5 (z x).1 k (z x).2 (l x)) enc encBool :=
  (inD5_polyTime k).comp (g := fun x => (z x, l x)) (hz.prod hl)

/-- The test whether a representative is in the right coset of the image. -/
theorem same5_polyTime (k : ℕ) : ComputableInPolyTime
    (fun y : (((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ)) × List ℕ =>
      inD5 y.1.1.1.1 k y.1.1.1.2 (mulN y.1.1.1.1.m (mulN y.1.1.1.1.m (y.1.1.2.getD y.1.2.1 [])
        (y.1.1.1.1.gens.getD y.1.2.2 [])) (permInvL y.1.1.1.1.m y.2)))
    (encPair encCtx5 encPermL) encBool := by
  have hx : ComputableInPolyTime
      (fun y : (((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ)) × List ℕ => y.1)
      (encPair encCtx5 encPermL) encCtx5 := fst _ _
  have hz : ComputableInPolyTime
      (fun y : (((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ)) × List ℕ => y.1.1.1)
      (encPair encCtx5 encPermL) encX5 := (fst _ _).comp ((fst _ _).comp hx)
  have hI : ComputableInPolyTime
      (fun y : (((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ)) × List ℕ => y.1.1.1.1)
      (encPair encCtx5 encPermL) QTMTInst.enc := (fst _ _).comp hz
  have hm := qm_polyTime.comp hI
  have hmul := mulN_polyTime' hm (img5_polyTime.comp hx) (permInvL_polyTime' hm (snd _ _))
  exact inD5_polyTime' k hz hmul

theorem bStep5_polyTime (k : ℕ) : ComputableInPolyTime
    (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) => bStep5 k x.1.1 x.1.2 x.2)
    encCtx5 encPermLs := by
  have hL : ComputableInPolyTime (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.2) encCtx5 encPermLs := (snd _ _).comp (fst _ _)
  have hlt : ComputableInPolyTime (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      decide (x.2.1 < x.1.2.length)) encCtx5 encBool := by
    clear hL
    polytime
  have hany : ComputableInPolyTime (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.2.any (fun t => inD5 x.1.1.1 k x.1.1.2 (mulN x.1.1.1.m (mulN x.1.1.1.m
        (x.1.2.getD x.2.1 []) (x.1.1.1.gens.getD x.2.2 [])) (permInvL x.1.1.1.m t))))
      encCtx5 encBool :=
    anyWithInput (encA := encPermL) hL (same5_polyTime k)
  have happ : ComputableInPolyTime (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.2 ++ [mulN x.1.1.1.m (x.1.2.getD x.2.1 []) (x.1.1.1.gens.getD x.2.2 [])]) encCtx5
      encPermLs := by
    have h := img5_polyTime
    clear hany hlt
    polytime
  have h := ite' hlt (ite' hany hL happ) hL
  refine (show (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      bStep5 k x.1.1 x.1.2 x.2) =
    (fun x => if decide (x.2.1 < x.1.2.length) = true then
      (if x.1.2.any (fun t => inD5 x.1.1.1 k x.1.1.2 (mulN x.1.1.1.m (mulN x.1.1.1.m
        (x.1.2.getD x.2.1 []) (x.1.1.1.gens.getD x.2.2 [])) (permInvL x.1.1.1.m t))) = true
        then x.1.2 else
        x.1.2 ++ [mulN x.1.1.1.m (x.1.2.getD x.2.1 []) (x.1.1.1.gens.getD x.2.2 [])]) else x.1.2)
    from ?_) ▸ h
  funext x
  simp only [bStep5, bStep, img, decide_eq_true_eq]
  rfl

theorem size_bStep5 (k : ℕ) (z : QTMTInst × List FVec) (L : List (List ℕ)) (ir : ℕ × ℕ) :
    (encPermLs (bStep5 k z L ir)).length ≤
      (encPermLs L).length + (2 * (z.1.m * (2 * z.1.m + 1)) + 1) := by
  unfold bStep5 bStep
  split_ifs
  · omega
  · rw [length_encList, List.map_append, List.sum_append, ← length_encList]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have := length_mulN_le z.1.m (L.getD ir.1 default) (z.1.gens.getD ir.2 default)
    simp only [encPermLs, img] at *
    omega
  · omega

theorem orbL5_eq (z : QTMTInst × List FVec) (k : ℕ) :
    orbL5 z.1 k z.2 = (pairsN z.1.budget z.1.gens.length).foldl (bStep5 k z) [idL z.1.m] := rfl

theorem orbL5_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × List FVec => orbL5 z.1 k z.2) encX5 encPermLs := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × List FVec => z.1) encX5 QTMTInst.enc :=
    fst _ _
  have hlist : ComputableInPolyTime (fun z : QTMTInst × List FVec =>
      pairsN z.1.budget z.1.gens.length) encX5 (encList (encPair encUnary encUnary)) :=
    pairsN_polyTime4.comp (g := fun z : QTMTInst × List FVec => (z.1.budget, z.1.gens.length))
      ((GroupIso.W4Deep.qbud_polyTime.comp hI).prod ((by polytime : ComputableInPolyTime
        (fun l : List (List ℕ) => l.length) encPermLs encUnary).comp (qgens_polyTime.comp hI)))
  have hinit : ComputableInPolyTime (fun z : QTMTInst × List FVec => [idL z.1.m]) encX5
      encPermLs := by
    have h := qm_polyTime.comp hI
    unfold idL
    polytime
  have hgrowth : PolyBounded (fun z : QTMTInst × List FVec => (encX5 z).length)
      (fun z => 2 * (z.1.m * (2 * z.1.m + 1)) + 1) := by
    have h1 : ComputableInPolyTime (fun z : QTMTInst × List FVec =>
        2 * (z.1.m * (2 * z.1.m + 1)) + 1) encX5 encUnary := by
      have h := qm_polyTime.comp hI
      polytime
    exact h1.polyBounded
  have h := foldlWith_of_bounded_growth (encA := encPair encUnary encUnary)
    (encL := encList (encPair encUnary encUnary)) (encB := encPermLs) (encP := encX5)
    (par := fun z : QTMTInst × List FVec => z) (list := fun z => pairsN z.1.budget z.1.gens.length)
    (init := fun z => [idL z.1.m]) (step := bStep5 k)
    id' hlist hinit (bStep5_polyTime k) hgrowth fun z L ir _ => size_bStep5 k z L ir
  simpa only [orbL5_eq] using h

/-! ### The Schreier generators -/

/-- The Schreier generators from the orbit `L`. -/
noncomputable def schG5 (k : ℕ) (z : QTMTInst × List FVec) (L : List (List ℕ)) :
    List (List ℕ) :=
  if L.findIdx (inD5 z.1 k z.2) < L.length then
    (pairsN L.length z.1.gens.length).map (schreierG (mulN z.1.m) (permInvL z.1.m)
      (inD5 z.1 k z.2) z.1.gens L (L.getD (L.findIdx (inD5 z.1 k z.2)) []))
  else []

theorem schL5_eq (z : QTMTInst × List FVec) (k : ℕ) :
    schL5 z.1 k z.2 = schG5 k z (orbL5 z.1 k z.2) := by
  unfold schL5 filt filtOf schG5 orbL5
  split_ifs <;> rfl

theorem schreier5_polyTime (k : ℕ) : ComputableInPolyTime
    (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      schreierG (mulN x.1.1.1.m) (permInvL x.1.1.1.m) (inD5 x.1.1.1 k x.1.1.2) x.1.1.1.gens x.1.2
        (x.1.2.getD (x.1.2.findIdx (inD5 x.1.1.1 k x.1.1.2)) []) x.2) encCtx5 encPermL := by
  have hz : ComputableInPolyTime (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.1) encCtx5 encX5 := (fst _ _).comp (fst _ _)
  have hI : ComputableInPolyTime (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.1.1) encCtx5 QTMTInst.enc := (fst _ _).comp hz
  have hL : ComputableInPolyTime (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.2) encCtx5 encPermLs := (snd _ _).comp (fst _ _)
  have hm := qm_polyTime.comp hI
  have hp1 : ComputableInPolyTime
      (fun q : (((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ)) × List ℕ =>
        inD5 q.1.1.1.1 k q.1.1.1.2 q.2) (encPair encCtx5 encPermL) encBool :=
    inD5_polyTime' k (hz.comp (fst _ _)) (snd _ _)
  have hwi : ComputableInPolyTime (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.2.findIdx (fun t => inD5 x.1.1.1 k x.1.1.2 t)) encCtx5 encUnary :=
    findIdxWithInput4 (pred := fun (x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ))
      (t : List ℕ) => inD5 x.1.1.1 k x.1.1.2 t) hL hp1
  have hw := listGetDWithInput hL hwi []
  have hri : ComputableInPolyTime (fun x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.2.findIdx fun t => inD5 x.1.1.1 k x.1.1.2 (mulN x.1.1.1.m (mulN x.1.1.1.m
        (x.1.2.getD x.2.1 []) (x.1.1.1.gens.getD x.2.2 [])) (permInvL x.1.1.1.m t)))
      encCtx5 encUnary :=
    findIdxWithInput4 (pred := fun (x : ((QTMTInst × List FVec) × List (List ℕ)) × (ℕ × ℕ))
      (t : List ℕ) => inD5 x.1.1.1 k x.1.1.2 (mulN x.1.1.1.m (mulN x.1.1.1.m
      (x.1.2.getD x.2.1 []) (x.1.1.1.gens.getD x.2.2 [])) (permInvL x.1.1.1.m t))) hL
      (same5_polyTime k)
  have hrep := listGetDWithInput hL hri []
  exact mulN_polyTime' hm (mulN_polyTime' hm (mulN_polyTime' hm (permInvL_polyTime' hm hw)
    img5_polyTime) (permInvL_polyTime' hm hrep)) hw

theorem schG5_polyTime (k : ℕ) : ComputableInPolyTime
    (fun y : (QTMTInst × List FVec) × List (List ℕ) => schG5 k y.1 y.2)
    (encPair encX5 encPermLs) encPermLs := by
  have hz : ComputableInPolyTime (fun y : (QTMTInst × List FVec) × List (List ℕ) => y.1)
      (encPair encX5 encPermLs) encX5 := fst _ _
  have hI : ComputableInPolyTime (fun y : (QTMTInst × List FVec) × List (List ℕ) => y.1.1)
      (encPair encX5 encPermLs) QTMTInst.enc := (fst _ _).comp hz
  have hL : ComputableInPolyTime (fun y : (QTMTInst × List FVec) × List (List ℕ) => y.2)
      (encPair encX5 encPermLs) encPermLs := snd _ _
  have hp1 : ComputableInPolyTime (fun q : ((QTMTInst × List FVec) × List (List ℕ)) × List ℕ =>
      inD5 q.1.1.1 k q.1.1.2 q.2) (encPair (encPair encX5 encPermLs) encPermL) encBool :=
    inD5_polyTime' k (hz.comp (fst _ _)) (snd _ _)
  have hj : ComputableInPolyTime (fun y : (QTMTInst × List FVec) × List (List ℕ) =>
      y.2.findIdx (fun t => inD5 y.1.1 k y.1.2 t)) (encPair encX5 encPermLs) encUnary :=
    findIdxWithInput4 (pred := fun (y : (QTMTInst × List FVec) × List (List ℕ)) (t : List ℕ) =>
      inD5 y.1.1 k y.1.2 t) hL hp1
  have hlen : ComputableInPolyTime (fun y : (QTMTInst × List FVec) × List (List ℕ) => y.2.length)
      (encPair encX5 encPermLs) encUnary :=
    (by polytime : ComputableInPolyTime (fun l : List (List ℕ) => l.length) encPermLs
      encUnary).comp hL
  have hlt : ComputableInPolyTime (fun y : (QTMTInst × List FVec) × List (List ℕ) =>
      decide (y.2.findIdx (fun t => inD5 y.1.1 k y.1.2 t) < y.2.length))
      (encPair encX5 encPermLs) encBool :=
    (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 < q.2))
      (encPair encUnary encUnary) encBool).comp (hj.prod hlen)
  have hlist : ComputableInPolyTime (fun y : (QTMTInst × List FVec) × List (List ℕ) =>
      pairsN y.2.length y.1.1.gens.length) (encPair encX5 encPermLs)
      (encList (encPair encUnary encUnary)) :=
    pairsN_polyTime4.comp (g := fun y : (QTMTInst × List FVec) × List (List ℕ) =>
      (y.2.length, y.1.1.gens.length)) (hlen.prod ((by polytime : ComputableInPolyTime
        (fun l : List (List ℕ) => l.length) encPermLs encUnary).comp (qgens_polyTime.comp hI)))
  have hgens := mapWithInput (f := fun (y : (QTMTInst × List FVec) × List (List ℕ)) ir =>
      schreierG (mulN y.1.1.m) (permInvL y.1.1.m) (inD5 y.1.1 k y.1.2) y.1.1.gens y.2
        (y.2.getD (y.2.findIdx (inD5 y.1.1 k y.1.2)) []) ir) hlist (schreier5_polyTime k)
  have h := ite' hlt hgens (const ([] : List (List ℕ)))
  convert h using 2 with y
  simp only [schG5, decide_eq_true_eq]

theorem schL5_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × List FVec => schL5 z.1 k z.2) encX5 encPermLs := by
  have h : ComputableInPolyTime (fun z : QTMTInst × List FVec => schG5 k z (orbL5 z.1 k z.2))
      encX5 encPermLs :=
    (schG5_polyTime k).comp (g := fun z : QTMTInst × List FVec => (z, orbL5 z.1 k z.2))
      (id'.prod (orbL5_polyTime k))
  simpa only [schL5_eq] using h

theorem gensKL5_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × List FVec => gensKL5 z.1 k z.2) encX5 encPermLs :=
  (compress_polyTime sgT_polyTime).comp (g := fun z : QTMTInst × List FVec =>
    (z.1.m, schL5 z.1 k z.2)) ((qm_polyTime.comp (fst _ _)).prod (schL5_polyTime k))

end GroupIso.W6Deep
