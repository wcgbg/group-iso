import GroupIso.Deg2.Alg3.LblPreDict

/-!
# The label projection of a call: the bookkeeping of the child

`transport:factors-selected-summands-call` (one selection per position and auxiliary module) and `rewrite:step-evaluate`: the
bookkeeping of the child call state of a label projection is consistent (`lp_bookOK`). A
selected part of an auxiliary module in position `i` is a new module (a restricted key), so the
child still has one module per parent and position.
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

variable {R : RootPar} {g : CallSt} {i : ℕ} {S : List (ℕ × ℕ)}

/-- Every key of the child comes from a factor of a kept summand. -/
theorem lp_key_src {key : ℕ × Bool} (hm : key ∈ lpM g i S) :
    ∃ c0 ∈ lpK g i S, ∃ t < compLen g c0,
      ((facOf g c0 t).idx, isRestr (lblData g) i c0 t) = key := by
  obtain ⟨-, hu⟩ := mem_mods.1 hm
  simp only [usedK, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range] at hu
  obtain ⟨c0, hc0, t, ht, he, hr⟩ := hu
  rw [lenT_eq] at ht
  rw [facT_eq] at he
  exact ⟨c0, hc0, t, ht, Prod.ext he hr⟩

theorem lp_key_lt {key : ℕ × Bool} (hm : key ∈ lpM g i S) : key.1 < nmod g := (mem_mods.1 hm).1

theorem lp_isRestr_iff {c0 t : ℕ} :
    isRestr (lblData g) i c0 t = true ↔ posOf g c0 t = i ∧ kindOf g (facOf g c0 t).idx = 1 := by
  simp only [isRestr, Bool.and_eq_true, beq_iff_eq, posT_eq, kindT_eq, facT_eq]
  rfl

/-- **The bookkeeping of the child is consistent.** -/
theorem lp_bookOK (hf : Pre g R) : BookOK (lblCall R.r g i S) R := by
  have hp := planOK_of_pre hf
  have hb := hf.book
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((lpM g i S).map _).length = _
    rw [List.length_map, lp_nmod]
  · intro j hj
    rw [lp_nmod] at hj
    rw [lp_kind hj]
    exact hb.kind_le _ (lp_key_lt (getD_mods_mem hj))
  · show (newBlocks (lblData g) i S).length = _
    rw [newBlocks, List.length_map, lp_nmod]
  · intro j hj hk
    rw [lp_nmod] at hj
    rw [lp_kind hj] at hk
    have hm := getD_mods_mem hj (x := lblData g) (i := i) (S := S)
    rw [lp_blocks hj]
    cases hr : (lpKey g i S j).2
    · simp only [Bool.false_eq_true, ite_false]
      exact hb.active_blocks _ (lp_key_lt hm) hk
    · have hm' : ((lpKey g i S j).1, true) ∈ lpM g i S := by rw [← hr]; exact hm
      have := kind_of_restr hm'
      rw [kindT_eq] at this
      omega
  · show ((lpM g i S).map _).length = _
    rw [List.length_map, lp_nmod]
  · rw [lp_posList_length, lp_shape_length]
  · intro u hu
    rw [lp_shape_length] at hu
    have hc := lp_K_mem hu (g := g) (i := i) (S := S)
    obtain ⟨hc1, -⟩ := lp_mem_K.1 hc
    obtain ⟨h1, h2, h3⟩ := hb.pos_comp _ hc1
    rw [lp_posList hu, lp_compLen hu]
    exact ⟨h1, h2, fun t ht => by rw [lp_pos hu]; exact h3 t ht⟩
  · intro j hj hk
    rw [lp_nmod] at hj
    obtain ⟨c0, hc0, t, ht, he⟩ := lp_key_src (getD_mods_mem hj (x := lblData g) (i := i) (S := S))
    obtain ⟨hc1, -⟩ := lp_mem_K.1 hc0
    exact ⟨posOf g c0 t, (hb.pos_comp c0 hc1).2.2 t ht,
      (lp_usedAt hp hj).2 ⟨c0, hc0, t, ht, he, rfl⟩⟩
  · intro j hj j' hj' hk hk' hpar j0 hu hu'
    rw [lp_nmod] at hj hj'
    obtain ⟨c1, hc1, t1, ht1, he1, hp1⟩ := (lp_usedAt hp hj).1 hu
    obtain ⟨c2, hc2, t2, ht2, he2, hp2⟩ := (lp_usedAt hp hj').1 hu'
    rw [lp_kind hj] at hk
    rw [lp_kind hj'] at hk'
    rw [lp_parent hj, lp_parent hj'] at hpar
    have hk1 : kindOf g (facOf g c1 t1).idx = 1 := by rw [← he1] at hk; exact hk
    have hk2 : kindOf g (facOf g c2 t2).idx = 1 := by rw [← he2] at hk'; exact hk'
    have hpar' : parentOf g (facOf g c1 t1).idx = parentOf g (facOf g c2 t2).idx := by
      rw [← he1, ← he2] at hpar; exact hpar
    clear hk hk' hpar
    refine lp_key_inj hj hj' ?_
    rw [← he1, ← he2]
    have hr1 : isRestr (lblData g) i c1 t1 = decide (j0 = i) := by
      by_cases h : j0 = i
      · rw [decide_eq_true h]; exact lp_isRestr_iff.2 ⟨hp1.trans h, hk1⟩
      · rw [decide_eq_false h]
        cases hr : isRestr (lblData g) i c1 t1
        · rfl
        · exact absurd ((lp_isRestr_iff.1 hr).1.symm.trans hp1) (Ne.symm h)
    have hr2 : isRestr (lblData g) i c2 t2 = decide (j0 = i) := by
      by_cases h : j0 = i
      · rw [decide_eq_true h]; exact lp_isRestr_iff.2 ⟨hp2.trans h, hk2⟩
      · rw [decide_eq_false h]
        cases hr : isRestr (lblData g) i c2 t2
        · rfl
        · exact absurd ((lp_isRestr_iff.1 hr).1.symm.trans hp2) (Ne.symm h)
    obtain ⟨hc1', -⟩ := lp_mem_K.1 hc1
    obtain ⟨hc2', -⟩ := lp_mem_K.1 hc2
    have hμ := hb.uniq _ (hp.fac c1 hc1' t1 ht1) _ (hp.fac c2 hc2' t2 ht2) hk1 hk2 hpar' j0
      ⟨c1, hc1', t1, ht1, rfl, hp1⟩ ⟨c2, hc2', t2, ht2, rfl, hp2⟩
    rw [hr1, hr2, hμ]

end GroupIso.Deg2.Alg3
