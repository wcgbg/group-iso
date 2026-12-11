import GroupIso.Deg2.Alg3.LblCall

/-!
# The label projection of a call: the data of the child

`rewrite:step-evaluate`, `transport:reset`. The accessors of the child call state `lblCall r g i S` of a
label projection, read in terms of the parent `g` and the plan: the modules of the child are the
keys `mods`, its summands are the kept summands `keptL` of `g` with the factors relabelled by
`newIdx`, and its positions are those of the kept summands.
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

variable {r : ℕ} {g : CallSt} {i : ℕ} {S : List (ℕ × ℕ)}

/-- The kept summands of the parent. -/
abbrev lpK (g : CallSt) (i : ℕ) (S : List (ℕ × ℕ)) : List ℕ := keptL (lblData g) i S

/-- The keys (modules) of the child. -/
abbrev lpM (g : CallSt) (i : ℕ) (S : List (ℕ × ℕ)) : List (ℕ × Bool) := mods (lblData g) i S

/-- The key of the module `j` of the child. -/
abbrev lpKey (g : CallSt) (i : ℕ) (S : List (ℕ × ℕ)) (j : ℕ) : ℕ × Bool :=
  (lpM g i S).getD j (0, false)

theorem lp_mem_K {c0 : ℕ} : c0 ∈ lpK g i S ↔ c0 < g.1.shape.length ∧ keepC (lblData g) i S c0 = true := by
  simp [keptL, lenShape_eq]

theorem lp_shape : (lblCall r g i S).1.shape = (lpK g i S).map (newComp g i S) := by
  show newShape g i S = _
  rw [newShape_eq]
  unfold lpK keptL
  rw [lenShape_eq]

theorem lp_shape_length : (lblCall r g i S).1.shape.length = (lpK g i S).length := by
  rw [lp_shape, List.length_map]

theorem lp_nmod : nmod (lblCall r g i S) = (lpM g i S).length := by
  show (newDims (lblData g) i S).length = _
  rw [newDims, List.length_map]

theorem lp_kind {j : ℕ} (hj : j < (lpM g i S).length) :
    kindOf (lblCall r g i S) j = kindOf g (lpKey g i S j).1 := by
  show ((lpM g i S).map fun key => kindT (lblData g) key.1).getD j 0 = _
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    ← List.getD_eq_getElem _ (0, false) hj]
  rfl

theorem lp_blocks {j : ℕ} (hj : j < (lpM g i S).length) :
    blocksOf (lblCall r g i S) j = if (lpKey g i S j).2 then
      (selBl (lblData g) S (lpKey g i S j).1).map fun α => (blocksOf g (lpKey g i S j).1).getD α 0
    else blocksOf g (lpKey g i S j).1 := by
  show (newBlocks (lblData g) i S).getD j [] = _
  rw [newBlocks, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    ← List.getD_eq_getElem _ (0, false) hj]
  rfl

theorem lp_parent {j : ℕ} (hj : j < (lpM g i S).length) :
    parentOf (lblCall r g i S) j = parentOf g (lpKey g i S j).1 := by
  show ((lpM g i S).map fun key => g.2.2.2.1.getD key.1 0).getD j 0 = _
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    ← List.getD_eq_getElem _ (0, false) hj]
  rfl

theorem lp_compLen {u : ℕ} (hu : u < (lpK g i S).length) :
    compLen (lblCall r g i S) u = compLen g ((lpK g i S).getD u 0) := by
  unfold compLen
  rw [lp_shape, List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map, newComp,
    List.length_map, List.length_range, List.getD_eq_getElem _ _ hu]
  rfl

theorem lp_fac {u t : ℕ} (hu : u < (lpK g i S).length)
    (ht : t < compLen g ((lpK g i S).getD u 0)) :
    facOf (lblCall r g i S) u t =
      ⟨newIdx (lblData g) i S ((facOf g ((lpK g i S).getD u 0) t).idx,
          isRestr (lblData g) i ((lpK g i S).getD u 0) t),
        (facOf g ((lpK g i S).getD u 0) t).dual, (facOf g ((lpK g i S).getD u 0) t).twist⟩ := by
  unfold facOf
  rw [lp_shape]
  have e1 : ((lpK g i S).map (newComp g i S)).getD u [] =
      newComp g i S ((lpK g i S).getD u 0) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map,
      List.getD_eq_getElem _ _ hu]
  rw [e1, newComp, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact ht),
    List.getElem_map, List.getElem_range]
  rfl

theorem lp_pos {u : ℕ} (hu : u < (lpK g i S).length) (t : ℕ) :
    posOf (lblCall r g i S) u t = posOf g ((lpK g i S).getD u 0) t := by
  show (((lpK g i S).map fun c => g.2.2.2.2.1.getD c []).getD u []).getD t 0 = _
  have e1 : ((lpK g i S).map fun c => g.2.2.2.2.1.getD c []).getD u [] =
      g.2.2.2.2.1.getD ((lpK g i S).getD u 0) [] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map,
      List.getD_eq_getElem _ _ hu]
  rw [e1]
  rfl

theorem lp_posList {u : ℕ} (hu : u < (lpK g i S).length) :
    (lblCall r g i S).2.2.2.2.1.getD u [] = g.2.2.2.2.1.getD ((lpK g i S).getD u 0) [] := by
  show ((lpK g i S).map fun c => g.2.2.2.2.1.getD c []).getD u [] = _
  rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hu]

theorem lp_posList_length : (lblCall r g i S).2.2.2.2.1.length = (lpK g i S).length := by
  show ((lpK g i S).map fun c => g.2.2.2.2.1.getD c []).length = _
  rw [List.length_map]

theorem lp_mem_of_K {c0 : ℕ} (h : c0 ∈ lpK g i S) :
    ∃ u < (lpK g i S).length, (lpK g i S).getD u 0 = c0 := by
  obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨u, hu, List.getD_eq_getElem _ _ hu⟩

theorem lp_K_mem {u : ℕ} (hu : u < (lpK g i S).length) : (lpK g i S).getD u 0 ∈ lpK g i S :=
  getD_mem_of_lt hu 0

theorem lp_key_inj {j j' : ℕ} (hj : j < (lpM g i S).length) (hj' : j' < (lpM g i S).length)
    (h : lpKey g i S j = lpKey g i S j') : j = j' := by
  rw [lpKey, lpKey, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at h
  exact (List.Nodup.getElem_inj_iff mods_nodup).1 h

/-- **`usedAt` in the child**, through the kept summands of the parent. -/
theorem lp_usedAt (hp : PlanOK g) {j j' : ℕ} (hj : j < (lpM g i S).length) :
    usedAt (lblCall r g i S) j j' ↔ ∃ c0 ∈ lpK g i S, ∃ t < compLen g c0,
      ((facOf g c0 t).idx, isRestr (lblData g) i c0 t) = lpKey g i S j ∧ posOf g c0 t = j' := by
  constructor
  · rintro ⟨u, hu, t, ht, he, hpos⟩
    rw [lp_shape_length] at hu
    rw [lp_compLen hu] at ht
    rw [lp_fac hu ht] at he
    rw [lp_pos hu] at hpos
    have hc := lp_K_mem hu (g := g) (i := i) (S := S)
    obtain ⟨hc1, hk⟩ := lp_mem_K.1 hc
    refine ⟨_, hc, t, ht, ?_, hpos⟩
    simp only at he
    rw [← he, lpKey, newIdx_getD (key_mem hp hc1 hk ht)]
  · rintro ⟨c0, hc0, t, ht, he, hpos⟩
    obtain ⟨u, hu, rfl⟩ := lp_mem_of_K hc0
    refine ⟨u, by rw [lp_shape_length]; exact hu, t, by rw [lp_compLen hu]; exact ht, ?_, ?_⟩
    · rw [lp_fac hu ht]
      simp only
      rw [he, lpKey, newIdx_getD_self hj]
    · rw [lp_pos hu]; exact hpos

/-- **`botAt` in the child**, through the kept summands of the parent. -/
theorem lp_botAt (hp : PlanOK g) {j' : ℕ} :
    botAt (lblCall r g i S) j' ↔ ∃ c0 ∈ lpK g i S, (∀ t < compLen g c0, posOf g c0 t ≠ j') ∨
      ∃ t < compLen g c0, posOf g c0 t = j' ∧ kindOf g (facOf g c0 t).idx = 0 := by
  have hkf : ∀ {u t}, (hu : u < (lpK g i S).length) → t < compLen g ((lpK g i S).getD u 0) →
      kindOf (lblCall r g i S) (facOf (lblCall r g i S) u t).idx =
        kindOf g (facOf g ((lpK g i S).getD u 0) t).idx := by
    intro u t hu ht
    have hc := lp_K_mem hu (g := g) (i := i) (S := S)
    obtain ⟨hc1, hk⟩ := lp_mem_K.1 hc
    have hm := key_mem hp hc1 hk ht
    rw [lp_fac hu ht]
    simp only
    rw [lp_kind (newIdx_lt hm), lpKey, newIdx_getD hm]
  constructor
  · rintro ⟨u, hu, h⟩
    rw [lp_shape_length] at hu
    refine ⟨_, lp_K_mem hu, ?_⟩
    rcases h with h | ⟨t, ht, hpos, hkd⟩
    · left
      intro t ht
      have := h t (by rw [lp_compLen hu]; exact ht)
      rwa [lp_pos hu] at this
    · right
      rw [lp_compLen hu] at ht
      exact ⟨t, ht, by rw [← lp_pos hu]; exact hpos, by rw [← hkf hu ht]; exact hkd⟩
  · rintro ⟨c0, hc0, h⟩
    obtain ⟨u, hu, rfl⟩ := lp_mem_of_K hc0
    refine ⟨u, by rw [lp_shape_length]; exact hu, ?_⟩
    rcases h with h | ⟨t, ht, hpos, hkd⟩
    · left
      intro t ht
      rw [lp_pos hu]
      exact h t (by rw [lp_compLen hu] at ht; exact ht)
    · right
      exact ⟨t, by rw [lp_compLen hu]; exact ht, by rw [lp_pos hu]; exact hpos,
        by rw [hkf hu ht]; exact hkd⟩

end GroupIso.Deg2.Alg3
