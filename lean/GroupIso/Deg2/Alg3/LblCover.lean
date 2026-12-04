import GroupIso.Deg2.Alg3.LblTr
import GroupIso.Deg2.Alg3.Cover

/-!
# Two label projections that cover the coordinates

`transport:selected-coordinates-splitting-parameter`, `transport:reset`: every coordinate of `Z` has exactly one index in position
`i`, so the coordinate blocks with label in `A` and those with label in `I_i \ A` cover `Z`, and
`ker pr_A ∩ ker pr_{I_i \ A} = 0` (`lbl_ker_inf`). This gives the presentation of the fibre
`ker q_A ≅ (N ∩ ker pr_A)/(P ∩ ker pr_A)` on the remaining coordinate blocks.
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.GroupIsoSec.CohomAlg

section ListLemmas

theorem allFull_of {l1 l2 : List (ℕ × List ℕ × ℕ)} (hlen : l1.length = l2.length)
    (h : ∀ t (h1 : t < l1.length) (h2 : t < l2.length), l1[t].2.2 = l2[t].2.2 ∧ Full l1[t] l2[t]) :
    AllFull l1 l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 with
    | nil => trivial
    | cons _ _ => simp at hlen
  | cons y1 m1 ih => cases l2 with
    | nil => simp at hlen
    | cons y2 m2 =>
      obtain ⟨h1, h2⟩ := h 0 (by simp) (by simp)
      exact ⟨h1, h2, ih (by simpa using hlen) fun t ht1 ht2 =>
        h (t + 1) (by simpa using ht1) (by simpa using ht2)⟩

theorem covL_of {l1 l2 : List (ℕ × List ℕ × ℕ)} (hlen : l1.length = l2.length)
    (hdim : ∀ t (h1 : t < l1.length) (h2 : t < l2.length), l1[t].2.2 = l2[t].2.2)
    (hpart : ∀ t (h1 : t < l1.length) (h2 : t < l2.length), Part l1[t] l2[t])
    (hone : ∀ t (h1 : t < l1.length) (h2 : t < l2.length) t' (h1' : t' < l1.length)
      (h2' : t' < l2.length), t ≠ t' → Full l1[t] l2[t] ∨ Full l1[t'] l2[t']) :
    CovL l1 l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 with
    | nil => trivial
    | cons _ _ => simp at hlen
  | cons y1 m1 ih => cases l2 with
    | nil => simp at hlen
    | cons y2 m2 =>
      have hlen' : m1.length = m2.length := by simpa using hlen
      refine ⟨hdim 0 (by simp) (by simp), ?_⟩
      by_cases hf : Full y1 y2
      · exact Or.inl ⟨hf, ih hlen' (fun t a b => hdim (t + 1) (by simpa using a) (by simpa using b))
          (fun t a b => hpart (t + 1) (by simpa using a) (by simpa using b))
          (fun t a b t' a' b' hne => hone (t + 1) (by simpa using a) (by simpa using b) (t' + 1)
            (by simpa using a') (by simpa using b') (by omega))⟩
      · refine Or.inr ⟨hpart 0 (by simp) (by simp), allFull_of hlen' fun t a b =>
          ⟨hdim (t + 1) (by simpa using a) (by simpa using b), ?_⟩⟩
        rcases hone 0 (by simp) (by simp) (t + 1) (by simpa using a) (by simpa using b) (by omega)
          with h | h
        · exact absurd h hf
        · exact h

end ListLemmas

section Plan

variable {R : RootPar} {f : CallSt} {i : ℕ} {S S1 S2 : List (ℕ × ℕ)}

theorem ysN_getElem (c t : ℕ) (h : t < (ysN f i S c).length) :
    (ysN f i S c)[t] = facD (lblData f) i S c t := by
  simp [ysN]

theorem ysN_length (c : ℕ) : (ysN f i S c).length = compLen f c := by simp [ysN]

/-- The record of a kept summand covers the old coordinates reached by `srcCL`. -/
theorem cov_of (hp : PlanOK f) {cap c : ℕ} (hc : c < f.1.shape.length)
    (hcap : compDim f.1.d (f.1.shape.getD c []) ≤ cap) (hcap1 : 1 ≤ cap)
    (hk : keepC (lblData f) i S c = true) {z : ℕ}
    (hz : ∃ k < pdn (ysN f i S c), srcCL (ysN f i S c) k = z) : Cov (recN f i S cap c) z := by
  obtain ⟨k, hk', hkz⟩ := hz
  have hpo : pdo (ysN f i S c) ≤ cap := by rwa [← compDim_eq_pdo (forall2_old c)]
  have hpn := (pdn_le_pdo (ysN_le hp hc)).trans hpo
  have hdata := dataOK_ysN hp hc hk
  refine ⟨hk, k, ?_, ?_⟩
  · show k < newDimC (lblData f) i S cap c
    rw [newDimC, lenT_eq, capFold_eq' cap (fun y => y.1) _ 1 hcap1, one_mul]
    exact lt_of_lt_of_le hk' (le_of_eq (min_eq_left hpn).symm)
  · show srcCF (lblData f) i S cap c k = z
    rw [srcCF, lenT_eq, show (List.range (compLen f c)).map (facD (lblData f) i S c) =
      ysN f i S c from rfl, srcFold_spec hdata (by omega), Nat.mod_eq_of_lt hk', hkz]
    simp

theorem dims_pos_of_lt {c z : ℕ} (hz : z < compDim f.1.d (f.1.shape.getD c [])) :
    ∀ t < compLen f c, 0 < f.1.d (facOf f c t).idx := by
  intro t ht
  rw [comp_eq_map_range c] at hz
  by_contra h0
  push Not at h0
  have : compDim f.1.d ((List.range (compLen f c)).map fun t => facOf f c t) = 0 := by
    unfold compDim
    rw [List.prod_eq_zero_iff]
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
    exact ⟨t, ht, by omega⟩
  omega

theorem reach_full {c t : ℕ} (hr : isRestr (lblData f) i c t = false) {q : ℕ}
    (hq : q < f.1.d (facOf f c t).idx) : Reach (facD (lblData f) i S c t) q := by
  refine ⟨q, ?_, ?_⟩
  · simp only [facD, hr, selCo, Bool.false_eq_true, ite_false, List.length_range, facT_eq]
    exact hq
  · simp only [facD, hr, selCo, Bool.false_eq_true, ite_false, facT_eq]
    have hq' : q < dimT (lblData f) (FpA.toT (facOf f c t)).1 := hq
    rw [List.getD_eq_getElem _ _ (by simpa using hq')]
    simp

theorem reach_restr {c t : ℕ} (hr : isRestr (lblData f) i c t = true) {q α : ℕ} (hα : inBlock (blocksOf f (facOf f c t).idx) α q)
    (hs : memL S ((facOf f c t).idx, α) = true) : Reach (facD (lblData f) i S c t) q := by
  have hmem : q ∈ selCo (lblData f) S ((facOf f c t).idx, true) :=
    mem_selCo_of_inBlock (lt_length_of_inBlock hα) hs hα
  obtain ⟨a, ha, hqa⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨a, ?_, ?_⟩
  · simp only [facD, hr, facT_eq]; exact ha
  · simp only [facD, hr, facT_eq]
    show (selCo (lblData f) S ((facOf f c t).idx, true)).getD a 0 = q
    rw [List.getD_eq_getElem _ _ ha]; exact hqa

theorem pos_of_pdn {ys : List (ℕ × List ℕ × ℕ)} (h : 0 < pdn ys) : ∀ y ∈ ys, 0 < y.1 := by
  intro y hy
  by_contra h0
  push Not at h0
  have : pdn ys = 0 := by
    unfold pdn
    exact List.prod_eq_zero (List.mem_map.2 ⟨y, hy, by omega⟩)
  omega

/-- **Two label projections cover each summand**, when every label of position `i` lies in one
of `S1`, `S2`. -/
theorem summand_cover (hf : Pre f R)
    (hcov : ∀ l ∈ lblSet f i, memL S1 l = true ∨ memL S2 l = true) {cap c : ℕ}
    (hc : c < f.1.shape.length) (hcap : compDim f.1.d (f.1.shape.getD c []) ≤ cap) (hcap1 : 1 ≤ cap)
    {z : ℕ} (hz : z < compDim f.1.d (f.1.shape.getD c [])) :
    Cov (recN f i S1 cap c) z ∨ Cov (recN f i S2 cap c) z := by
  have hp := planOK_of_pre hf
  have hdp := dims_pos_of_lt hz
  have hpo : ∀ S : List (ℕ × ℕ), pdo (ysN f i S c) = compDim f.1.d (f.1.shape.getD c []) := fun S =>
    (compDim_eq_pdo (forall2_old c)).symm
  have hallpos : (List.all ((f.1.shape.getD c []).map FpA.toT)
      fun y => decide (0 < dimT (lblData f) y.1)) = true := by
    simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq]
    rintro y ⟨g', hg', rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hg'
    have := hdp t ht
    rw [facOf, List.getD_eq_getElem _ _ ht] at this
    exact this
  have hkeep : ∀ S : List (ℕ × ℕ), keepC (lblData f) i S c =
      (auxAt (lblData f) i c).elim (memL S (nmod f, 0)) fun μ => !(selBl (lblData f) S μ).isEmpty := by
    intro S
    simp only [keepC]
    rw [show (lblData f).1.getD c [] = (f.1.shape.getD c []).map FpA.toT by
      show (FpA.shapeT f.1.shape).getD c [] = _
      rw [FpA.shapeT, show ([] : List (ℕ × Bool × ℕ)) = List.map FpA.toT [] from rfl,
        List.getD_map], hallpos, Bool.true_and]
    rfl
  rcases hau : auxAt (lblData f) i c with _ | μ
  · -- no auxiliary factor in position `i`
    have hnr : ∀ t < compLen f c, isRestr (lblData f) i c t = false := by
      intro t ht
      by_contra h
      rw [Bool.not_eq_false] at h
      rw [auxAt_of_restr hp hc ht h] at hau
      exact absurd hau (by simp)
    have hall : ∀ S : List (ℕ × ℕ), ∀ z < pdo (ysN f i S c), ∃ k < pdn (ysN f i S c), srcCL (ysN f i S c) k = z :=
      fun S => srcCL_cover1 fun y hy q hq => by
        simp only [ysN, List.mem_map, List.mem_range] at hy
        obtain ⟨t, ht, rfl⟩ := hy
        simp only [facD, facT_eq] at hq
        exact reach_full (hnr t ht) hq
    have hbot : botAt f i := by
      refine ⟨c, hc, ?_⟩
      by_cases hex : ∃ t < compLen f c, posOf f c t = i
      · obtain ⟨t, ht, hti⟩ := hex
        refine Or.inr ⟨t, ht, hti, ?_⟩
        have h1 := hnr t ht
        simp only [isRestr, Bool.and_eq_false_iff, beq_eq_false_iff_ne, posT_eq, facT_eq] at h1
        have hk := hf.book.kind_le _ (hp.fac c hc t ht)
        rcases h1 with h1 | h1
        · exact absurd hti h1
        · simp only [kindT_eq, FpA.toT] at h1; omega
      · push Not at hex
        exact Or.inl fun t ht => hex t ht
    have hmem : (nmod f, 0) ∈ lblSet f i := by
      simp only [lblSet, Finset.mem_union]
      exact Or.inr (by rw [ite_eq_left hbot]; exact Finset.mem_singleton_self _)
    rcases hcov _ hmem with h1 | h2
    · left
      refine cov_of hp hc hcap hcap1 ?_ (hall S1 z (by rw [hpo]; exact hz))
      rw [hkeep, hau]; exact h1
    · right
      refine cov_of hp hc hcap hcap1 ?_ (hall S2 z (by rw [hpo]; exact hz))
      rw [hkeep, hau]; exact h2
  · -- an auxiliary factor in position `i`
    obtain ⟨t0, ht0f, hμ⟩ := Option.map_eq_some_iff.1 hau
    have hr0 : isRestr (lblData f) i c t0 = true := List.find?_some ht0f
    have ht0 : t0 < compLen f c := by
      have := List.mem_of_find?_eq_some ht0f; rwa [List.mem_range, lenT_eq] at this
    rw [facT_eq] at hμ
    have hμ' : (facOf f c t0).idx = μ := hμ
    subst hμ'
    have hkind := kind_of_isRestr hr0
    have hμlt := hp.fac c hc t0 ht0
    have hused : usedAt f (facOf f c t0).idx i := by
      simp only [isRestr, Bool.and_eq_true, beq_iff_eq, posT_eq] at hr0
      exact ⟨c, hc, t0, ht0, rfl, hr0.1⟩
    have hsum := (hp.aux _ hμlt hkind).1
    have hlbl : ∀ α < (blocksOf f (facOf f c t0).idx).length,
        ((facOf f c t0).idx, α) ∈ lblSet f i := by
      intro α hα
      simp only [lblSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
        Finset.mem_image]
      exact Or.inl ⟨_, ⟨hμlt, hkind, hused⟩, α, hα, rfl⟩
    have hreach : ∀ S : List (ℕ × ℕ), ∀ t (ht : t < (ysN f i S c).length), ∀ q < (ysN f i S c)[t].2.2,
        isRestr (lblData f) i c t = false → Reach (ysN f i S c)[t] q := by
      intro S t ht q hq hr
      rw [ysN_getElem] at hq ⊢
      simp only [facD, facT_eq] at hq
      exact reach_full hr hq
    have hpart0 : ∀ q < f.1.d (facOf f c t0).idx,
        Reach (facD (lblData f) i S1 c t0) q ∨ Reach (facD (lblData f) i S2 c t0) q := by
      intro q hq
      have hqs : q < (blocksOf f (facOf f c t0).idx).sum := by rw [hsum]; exact hq
      have hα := Stab.inBlock_blkL _ hqs
      rcases hcov _ (hlbl _ (lt_length_of_inBlock hα)) with h1 | h2
      · exact Or.inl (reach_restr hr0 hα h1)
      · exact Or.inr (reach_restr hr0 hα h2)
    have hcovL : CovL (ysN f i S1 c) (ysN f i S2 c) := by
      refine covL_of (by simp [ysN]) (fun t a b => by rw [ysN_getElem, ysN_getElem]; rfl)
        (fun t a b q hq => ?_) (fun t a b t' a' b' hne => ?_)
      · by_cases hr : isRestr (lblData f) i c t = true
        · have ht : t < compLen f c := by rwa [ysN_length] at a
          obtain rfl := isRestr_unique hp hc ht ht0 hr hr0
          rw [ysN_getElem, ysN_getElem]
          rw [ysN_getElem] at hq
          simp only [facD, facT_eq] at hq
          exact hpart0 q hq
        · rw [Bool.not_eq_true] at hr
          exact Or.inl (hreach S1 t a q hq hr)
      · have ht : t < compLen f c := by rwa [ysN_length] at a
        have ht' : t' < compLen f c := by rwa [ysN_length] at a'
        by_cases hr : isRestr (lblData f) i c t = true
        · have hr' : isRestr (lblData f) i c t' = false := by
            by_contra h
            rw [Bool.not_eq_false] at h
            exact hne (isRestr_unique hp hc ht ht' hr h)
          refine Or.inr fun q hq => ⟨hreach S1 t' a' q hq hr', ?_⟩
          have hq' : q < (ysN f i S2 c)[t'].2.2 := by
            rw [ysN_getElem] at hq ⊢; exact hq
          exact hreach S2 t' b' q hq' hr'
        · rw [Bool.not_eq_true] at hr
          refine Or.inl fun q hq => ⟨hreach S1 t a q hq hr, ?_⟩
          have hq' : q < (ysN f i S2 c)[t].2.2 := by
            rw [ysN_getElem] at hq ⊢; exact hq
          exact hreach S2 t b q hq' hr
    have hkeepj : ∀ S : List (ℕ × ℕ), (∃ k < pdn (ysN f i S c), srcCL (ysN f i S c) k = z) →
        keepC (lblData f) i S c = true := by
      rintro S ⟨k, hk, -⟩
      have hpos := pos_of_pdn (lt_of_le_of_lt (Nat.zero_le _) hk) _
        (List.getElem_mem (show t0 < (ysN f i S c).length by rw [ysN_length]; exact ht0))
      rw [ysN_getElem] at hpos
      simp only [facD, hr0, facT_eq] at hpos
      obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos hpos
      obtain ⟨α, hα, -⟩ := mem_selCo_restr.1 hq
      rw [hkeep, hau]
      simp only [Option.elim_some, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      exact List.ne_nil_of_mem hα
    rcases srcCL_cover2 hcovL z (by rw [hpo]; exact hz) with hk | hk
    · exact Or.inl (cov_of hp hc hcap hcap1 (hkeepj S1 hk) hk)
    · exact Or.inr (cov_of hp hc hcap hcap1 (hkeepj S2 hk) hk)

/-- **Two label projections cover the coordinates**, when every label of position `i` lies in
one of `S1`, `S2`. -/
theorem lbl_cover (hf : Pre f R) (hcov : ∀ l ∈ lblSet f i, memL S1 l = true ∨ memL S2 l = true)
    {k : ℕ} (hk : k < f.1.D) :
    (∃ K < shapeDim (dN f i S1) (newShape f i S1),
      srcS f.1.d (dN f i S1) (selN f i S1) (newShape f i S1) f.1.shape (ksN f i S1) K = k) ∨
    (∃ K < shapeDim (dN f i S2) (newShape f i S2),
      srcS f.1.d (dN f i S2) (selN f i S2) (newShape f i S2) f.1.shape (ksN f i S2) K = k) := by
  have hp := planOK_of_pre hf
  have hD := D_lt_capOf hf
  have hcap : ∀ c < f.1.shape.length, compDim f.1.d (f.1.shape.getD c []) ≤ capOf f := fun c hc =>
    (FpA.compDim_le_shapeDim _ _ _ (getD_mem_of_lt hc [])).trans hD.le
  have hcap1 : 1 ≤ capOf f := by unfold capOf; omega
  have h1 := recRel_plan (i := i) (S := S1) hp hcap1 hcap
  have h2 := recRel_plan (i := i) (S := S2) hp hcap1 hcap
  refine srcS_cover2 h1 h2 ?_ k hk
  refine List.forall₂_iff_get.2 ⟨by simp, fun c a b => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  simp only [List.length_map, List.length_range] at a
  intro z hz
  have hold : (recN f i S1 (capOf f) c).2.1 ≤ compDim f.1.d (f.1.shape.getD c []) := by
    show oldDimC (lblData f) i S1 (capOf f) c ≤ _
    rw [oldDimC, lenT_eq, capFold_eq' _ (fun y => y.2.2) _ 1 hcap1, one_mul,
      show (List.range (compLen f c)).map (facD (lblData f) i S1 c) = ysN f i S1 c from rfl,
      compDim_eq_pdo (forall2_old c)]
    exact min_le_left _ _
  exact summand_cover hf hcov a (hcap c a) hcap1 (lt_of_lt_of_le hz hold)

/-- **`ker pr_{S1} ∩ ker pr_{S2} = 0`** when every label of position `i` lies in `S1` or `S2`
(`transport:reset`). -/
theorem lbl_ker_inf (hf : Pre f R) (hcov : ∀ l ∈ lblSet f i, memL S1 l = true ∨ memL S2 l = true)
    {z : Fin f.1.D → ZMod R.p} (h1 : prLbl R f i S1 z = 0) (h2 : prLbl R f i S2 z = 0) : z = 0 := by
  have hp := planOK_of_pre hf
  have hD := D_lt_capOf hf
  funext k
  have hval : ∀ S : List (ℕ × ℕ), prLbl R f i S z = 0 → ∀ K < shapeDim (dN f i S) (newShape f i S),
      ∀ hK : srcS f.1.d (dN f i S) (selN f i S) (newShape f i S) f.1.shape (ksN f i S) K = k,
        z k = 0 := by
    intro S h K hK hKk
    have := congrFun h ⟨K, hK⟩
    rw [prLbl, prL_apply, srcList_eq hp hD, List.getD_eq_getElem _ _ (by simpa using hK),
      List.getElem_map, List.getElem_range, hKk, vv, dite_eq_left k.2] at this
    exact this
  rcases lbl_cover hf hcov k.2 with ⟨K, hK, hKk⟩ | ⟨K, hK, hKk⟩
  · exact hval S1 h1 K hK hKk
  · exact hval S2 h2 K hK hKk

end Plan

end GroupIso.Deg2.Alg3
