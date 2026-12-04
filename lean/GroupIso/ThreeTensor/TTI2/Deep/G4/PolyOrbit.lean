import GroupIso.ThreeTensor.TTI2.Deep.G4.PolyFind

/-!
# Step G4: polynomial time of the orbit and the stabilizer

Not a section of the paper: the orbit search `orbL` (at most `budget · |S|` pairs processed, each
step appending at most one listed permutation in normal form, `mulN`), the Schreier generators
`schL`, and the succinct generating set `gensKL` (`GroupIso.Cited.sims71_succinctGens`) are
polynomial-time.
-/

namespace GroupIso.W5Deep

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt permMulL permInvL permMulL_polyTime' permInvL_polyTime'
  idL compress compress_polyTime length_encList_le_mul)
open GroupIso.W4Cl (orbit filt filtOf bStep img same repIdx schreierG pairsN)

/-! ### Products -/

theorem mulN_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => mulN x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encPermL encPermL)) encPermL := by
  have h := permMulL_polyTime' (fst _ _) ((fst _ _).comp (snd _ _)) ((snd _ _).comp (snd _ _))
    (enc := encPair encUnary (encPair encPermL encPermL))
  have hmod : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ => q.2 % q.1.1)
      (encPair (encPair encUnary (encPair encPermL encPermL)) encUnary) encUnary := by
    polytime
  exact mapWith (f := fun q : (ℕ × List ℕ × List ℕ) × ℕ => q.2 % q.1.1) hmod id' h

theorem mulN_polyTime' {γ : Type} {enc : γ ↪ List Bool} {m : γ → ℕ} {σ τ : γ → List ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hσ : ComputableInPolyTime σ enc encPermL)
    (hτ : ComputableInPolyTime τ enc encPermL) :
    ComputableInPolyTime (fun x => mulN (m x) (σ x) (τ x)) enc encPermL :=
  mulN_polyTime.comp (g := fun x => (m x, σ x, τ x)) (hm.prod (hσ.prod hτ))

theorem length_mulN_le (m : ℕ) (σ τ : List ℕ) : (encPermL (mulN m σ τ)).length ≤
    m * (2 * m + 1) := by
  refine (length_encList_le_mul (c := m) fun e he => ?_).trans ?_
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
    simp only [encUnary_apply, List.length_replicate]
    by_cases hm : m = 0
    · subst hm; simp [mulN, permMulL] at he
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hm)).le
  · simp [mulN, permMulL]

/-! ### The orbit -/

/-- One step of the search for the instance `I`. -/
noncomputable def bStep4 (k : ℕ) (I : QTMTInst) (L : List (List ℕ)) (ir : ℕ × ℕ) :
    List (List ℕ) :=
  bStep (mulN I.m) (permInvL I.m) (inD4 I k) I.gens L ir

/-- The encoding of the search contexts. -/
noncomputable abbrev encCtx4 : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) ↪ List Bool :=
  encPair (encPair QTMTInst.enc encPermLs) (encPair encUnary encUnary)

theorem img4_polyTime : ComputableInPolyTime
    (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) =>
      mulN x.1.1.m (x.1.2.getD x.2.1 []) (x.1.1.gens.getD x.2.2 [])) encCtx4 encPermL := by
  have hI : ComputableInPolyTime (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) => x.1.1)
      encCtx4 QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hL : ComputableInPolyTime (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) => x.1.2)
      encCtx4 encPermLs := (snd _ _).comp (fst _ _)
  exact mulN_polyTime' (qm_polyTime.comp hI)
    (listGetDWithInput hL ((fst _ _).comp (snd _ _)) [])
    (listGetDWithInput (qgens_polyTime.comp hI) ((snd _ _).comp (snd _ _)) [])

/-- The test whether a representative is in the right coset of the image. -/
theorem same4_polyTime (k : ℕ) : ComputableInPolyTime
    (fun y : ((QTMTInst × List (List ℕ)) × (ℕ × ℕ)) × List ℕ =>
      inD4 y.1.1.1 k (mulN y.1.1.1.m (mulN y.1.1.1.m (y.1.1.2.getD y.1.2.1 [])
        (y.1.1.1.gens.getD y.1.2.2 [])) (permInvL y.1.1.1.m y.2)))
    (encPair encCtx4 encPermL) encBool := by
  have hx : ComputableInPolyTime (fun y : ((QTMTInst × List (List ℕ)) × (ℕ × ℕ)) × List ℕ => y.1)
      (encPair encCtx4 encPermL) encCtx4 := fst _ _
  have hI : ComputableInPolyTime (fun y : ((QTMTInst × List (List ℕ)) × (ℕ × ℕ)) × List ℕ =>
      y.1.1.1) (encPair encCtx4 encPermL) QTMTInst.enc := (fst _ _).comp ((fst _ _).comp hx)
  have hm := qm_polyTime.comp hI
  have hmul := mulN_polyTime' hm (img4_polyTime.comp hx) (permInvL_polyTime' hm (snd _ _))
  exact (inD4_polyTime k).comp (g := fun y : ((QTMTInst × List (List ℕ)) × (ℕ × ℕ)) × List ℕ =>
    (y.1.1.1, mulN y.1.1.1.m (mulN y.1.1.1.m (y.1.1.2.getD y.1.2.1 [])
      (y.1.1.1.gens.getD y.1.2.2 [])) (permInvL y.1.1.1.m y.2))) (hI.prod hmul)

theorem bStep4_polyTime (k : ℕ) : ComputableInPolyTime
    (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) => bStep4 k x.1.1 x.1.2 x.2) encCtx4
      encPermLs := by
  have hL : ComputableInPolyTime (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) => x.1.2)
      encCtx4 encPermLs := (snd _ _).comp (fst _ _)
  have hlt : ComputableInPolyTime (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) =>
      decide (x.2.1 < x.1.2.length)) encCtx4 encBool := by
    clear hL
    polytime
  have hany : ComputableInPolyTime (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.2.any (fun t => inD4 x.1.1 k (mulN x.1.1.m (mulN x.1.1.m (x.1.2.getD x.2.1 [])
        (x.1.1.gens.getD x.2.2 [])) (permInvL x.1.1.m t)))) encCtx4 encBool :=
    anyWithInput (encA := encPermL) hL (same4_polyTime k)
  have happ : ComputableInPolyTime (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.2 ++ [mulN x.1.1.m (x.1.2.getD x.2.1 []) (x.1.1.gens.getD x.2.2 [])]) encCtx4
      encPermLs := by
    have h := img4_polyTime
    clear hany hlt
    polytime
  have h := ite' hlt (ite' hany hL happ) hL
  refine (show (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) => bStep4 k x.1.1 x.1.2 x.2) =
    (fun x => if decide (x.2.1 < x.1.2.length) = true then
      (if x.1.2.any (fun t => inD4 x.1.1 k (mulN x.1.1.m (mulN x.1.1.m (x.1.2.getD x.2.1 [])
        (x.1.1.gens.getD x.2.2 [])) (permInvL x.1.1.m t))) = true then x.1.2 else
        x.1.2 ++ [mulN x.1.1.m (x.1.2.getD x.2.1 []) (x.1.1.gens.getD x.2.2 [])]) else x.1.2)
    from ?_) ▸ h
  funext x
  simp only [bStep4, bStep, img, decide_eq_true_eq]
  rfl

theorem size_bStep4 (k : ℕ) (I : QTMTInst) (L : List (List ℕ)) (ir : ℕ × ℕ) :
    (encPermLs (bStep4 k I L ir)).length ≤
      (encPermLs L).length + (2 * (I.m * (2 * I.m + 1)) + 1) := by
  unfold bStep4 bStep
  split_ifs
  · omega
  · rw [length_encList, List.map_append, List.sum_append, ← length_encList]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have := length_mulN_le I.m (L.getD ir.1 default) (I.gens.getD ir.2 default)
    simp only [encPermLs, img] at *
    omega
  · omega

theorem orbL_eq (I : QTMTInst) (k : ℕ) :
    orbL I k = (pairsN I.budget I.gens.length).foldl (bStep4 k I) [idL I.m] := rfl

theorem orbL_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => orbL I k)
    QTMTInst.enc encPermLs := by
  have hlist : ComputableInPolyTime (fun I : QTMTInst => pairsN I.budget I.gens.length)
      QTMTInst.enc (encList (encPair encUnary encUnary)) :=
    pairsN_polyTime4.comp (g := fun I : QTMTInst => (I.budget, I.gens.length))
      (GroupIso.W4Deep.qbud_polyTime.prod ((by polytime : ComputableInPolyTime
        (fun l : List (List ℕ) => l.length) encPermLs encUnary).comp qgens_polyTime))
  have hinit : ComputableInPolyTime (fun I : QTMTInst => [idL I.m]) QTMTInst.enc encPermLs := by
    have h := qm_polyTime
    unfold idL
    polytime
  have hgrowth : PolyBounded (fun I : QTMTInst => (QTMTInst.enc I).length)
      (fun I => 2 * (I.m * (2 * I.m + 1)) + 1) := by
    have h1 : ComputableInPolyTime (fun I : QTMTInst => 2 * (I.m * (2 * I.m + 1)) + 1)
        QTMTInst.enc encUnary := by
      have h := qm_polyTime
      polytime
    exact h1.polyBounded
  have h := foldlWith_of_bounded_growth (encA := encPair encUnary encUnary)
    (encL := encList (encPair encUnary encUnary)) (encB := encPermLs) (encP := QTMTInst.enc)
    (par := fun I : QTMTInst => I) (list := fun I => pairsN I.budget I.gens.length)
    (init := fun I => [idL I.m]) (step := bStep4 k)
    id' hlist hinit (bStep4_polyTime k) hgrowth fun I L ir _ => size_bStep4 k I L ir
  simpa only [orbL_eq] using h

/-! ### The Schreier generators -/

theorem inD4_polyTime' (k : ℕ) {γ : Type} {enc : γ ↪ List Bool} {I : γ → QTMTInst}
    {l : γ → List ℕ} (hI : ComputableInPolyTime I enc QTMTInst.enc)
    (hl : ComputableInPolyTime l enc encPermL) :
    ComputableInPolyTime (fun x => inD4 (I x) k (l x)) enc encBool :=
  (inD4_polyTime k).comp (g := fun x => (I x, l x)) (hI.prod hl)

/-- The Schreier generators from the orbit `L`. -/
noncomputable def schG (k : ℕ) (I : QTMTInst) (L : List (List ℕ)) : List (List ℕ) :=
  if L.findIdx (inD4 I k) < L.length then
    (pairsN L.length I.gens.length).map (schreierG (mulN I.m) (permInvL I.m) (inD4 I k) I.gens L
      (L.getD (L.findIdx (inD4 I k)) []))
  else []

theorem schL_eq (I : QTMTInst) (k : ℕ) : schL I k = schG k I (orbL I k) := by
  unfold schL filt filtOf schG orbL
  split_ifs <;> rfl

theorem schreier4_polyTime (k : ℕ) : ComputableInPolyTime
    (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) =>
      schreierG (mulN x.1.1.m) (permInvL x.1.1.m) (inD4 x.1.1 k) x.1.1.gens x.1.2
        (x.1.2.getD (x.1.2.findIdx (inD4 x.1.1 k)) []) x.2) encCtx4 encPermL := by
  have hI : ComputableInPolyTime (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) => x.1.1)
      encCtx4 QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hL : ComputableInPolyTime (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) => x.1.2)
      encCtx4 encPermLs := (snd _ _).comp (fst _ _)
  have hm := qm_polyTime.comp hI
  have hp1 : ComputableInPolyTime (fun q : ((QTMTInst × List (List ℕ)) × (ℕ × ℕ)) × List ℕ =>
      inD4 q.1.1.1 k q.2) (encPair encCtx4 encPermL) encBool :=
    inD4_polyTime' k (hI.comp (fst _ _)) (snd _ _)
  have hwi : ComputableInPolyTime (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.2.findIdx (fun t => inD4 x.1.1 k t)) encCtx4 encUnary :=
    findIdxWithInput4 (pred := fun (x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ)) (t : List ℕ) =>
      inD4 x.1.1 k t) hL hp1
  have hw := listGetDWithInput hL hwi []
  have hri : ComputableInPolyTime (fun x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ) =>
      x.1.2.findIdx fun t => inD4 x.1.1 k (mulN x.1.1.m (mulN x.1.1.m (x.1.2.getD x.2.1 [])
        (x.1.1.gens.getD x.2.2 [])) (permInvL x.1.1.m t))) encCtx4 encUnary :=
    findIdxWithInput4 (pred := fun (x : (QTMTInst × List (List ℕ)) × (ℕ × ℕ)) (t : List ℕ) =>
      inD4 x.1.1 k (mulN x.1.1.m (mulN x.1.1.m
      (x.1.2.getD x.2.1 []) (x.1.1.gens.getD x.2.2 [])) (permInvL x.1.1.m t))) hL
      (same4_polyTime k)
  have hrep := listGetDWithInput hL hri []
  have h := mulN_polyTime' hm (mulN_polyTime' hm (mulN_polyTime' hm (permInvL_polyTime' hm hw)
    img4_polyTime) (permInvL_polyTime' hm hrep)) hw
  exact h

theorem schG_polyTime (k : ℕ) : ComputableInPolyTime
    (fun y : QTMTInst × List (List ℕ) => schG k y.1 y.2) (encPair QTMTInst.enc encPermLs)
      encPermLs := by
  have hI : ComputableInPolyTime (fun y : QTMTInst × List (List ℕ) => y.1)
      (encPair QTMTInst.enc encPermLs) QTMTInst.enc := fst _ _
  have hL : ComputableInPolyTime (fun y : QTMTInst × List (List ℕ) => y.2)
      (encPair QTMTInst.enc encPermLs) encPermLs := snd _ _
  have hp1 : ComputableInPolyTime (fun q : (QTMTInst × List (List ℕ)) × List ℕ =>
      inD4 q.1.1 k q.2) (encPair (encPair QTMTInst.enc encPermLs) encPermL) encBool :=
    inD4_polyTime' k (hI.comp (fst _ _)) (snd _ _)
  have hj : ComputableInPolyTime (fun y : QTMTInst × List (List ℕ) =>
      y.2.findIdx (fun t => inD4 y.1 k t)) (encPair QTMTInst.enc encPermLs) encUnary :=
    findIdxWithInput4 (pred := fun (y : QTMTInst × List (List ℕ)) (t : List ℕ) => inD4 y.1 k t)
      hL hp1
  have hlen : ComputableInPolyTime (fun y : QTMTInst × List (List ℕ) => y.2.length)
      (encPair QTMTInst.enc encPermLs) encUnary :=
    (by polytime : ComputableInPolyTime (fun l : List (List ℕ) => l.length) encPermLs
      encUnary).comp hL
  have hlt : ComputableInPolyTime (fun y : QTMTInst × List (List ℕ) =>
      decide (y.2.findIdx (fun t => inD4 y.1 k t) < y.2.length)) (encPair QTMTInst.enc encPermLs)
      encBool :=
    (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 < q.2))
      (encPair encUnary encUnary) encBool).comp (hj.prod hlen)
  have hlist : ComputableInPolyTime (fun y : QTMTInst × List (List ℕ) =>
      pairsN y.2.length y.1.gens.length) (encPair QTMTInst.enc encPermLs)
      (encList (encPair encUnary encUnary)) :=
    pairsN_polyTime4.comp (g := fun y : QTMTInst × List (List ℕ) =>
      (y.2.length, y.1.gens.length)) (hlen.prod ((by polytime : ComputableInPolyTime
        (fun l : List (List ℕ) => l.length) encPermLs encUnary).comp (qgens_polyTime.comp hI)))
  have hgens := mapWithInput (f := fun (y : QTMTInst × List (List ℕ)) ir =>
      schreierG (mulN y.1.m) (permInvL y.1.m) (inD4 y.1 k) y.1.gens y.2
        (y.2.getD (y.2.findIdx (inD4 y.1 k)) []) ir) hlist (schreier4_polyTime k)
  have h := ite' hlt hgens (const ([] : List (List ℕ)))
  convert h using 2 with y
  simp only [schG, decide_eq_true_eq]

theorem schL_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => schL I k)
    QTMTInst.enc encPermLs := by
  have h : ComputableInPolyTime (fun I : QTMTInst => schG k I (orbL I k)) QTMTInst.enc encPermLs :=
    (schG_polyTime k).comp (g := fun I : QTMTInst => (I, orbL I k)) (id'.prod (orbL_polyTime k))
  simpa only [schL_eq] using h

theorem sgT_polyTime : ComputableInPolyTime sgT (encPair encUnary encPermLs) (encList encUnary) :=
  (Classical.choose_spec GroupIso.Cited.sims71_succinctGens).1.comp
    (g := fun x : ℕ × List (List ℕ) => (⟨x.1, x.2⟩ : PermGrp)) (of_eq fun _ => rfl)

theorem gensKL_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => gensKL I k)
    QTMTInst.enc encPermLs :=
  (compress_polyTime sgT_polyTime).comp (g := fun I : QTMTInst => (I.m, schL I k))
    (qm_polyTime.prod (schL_polyTime k))

end GroupIso.W5Deep
