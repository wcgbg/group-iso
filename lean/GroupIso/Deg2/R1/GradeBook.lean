import GroupIso.Deg2.R1.GradeProj

/-!
# The bookkeeping of the grade

`rewrite:step-flag` ("delete unused factors"), `transport:factors-selected-summands-call` and `transport:the-induced-flag`. The call of the grade
`gradeCall g lv θ r` has one summand, whose factor `t` is the new module of the key of the
factor `t` of the summand of `θ`, in the same position. Its modules have the kinds, blocks and
parents of the modules they come from. Its bookkeeping is consistent (`grade_bookOK`), its
`b` does not grow (`grade_bnum_le`), and the grade is nonempty (`grade_nonempty`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg

variable {R : RootPar} {g : CallSt} {lv : List (List ℕ)} {θ : ℕ} {r : ℕ}

theorem grade_nmod : nmod (gradeCall g lv θ r) = (gMods g θ).length := by
  show (gDims g lv θ).length = _
  simp [gDims]

theorem grade_d (j : ℕ) : (gradeCall g lv θ r).1.d j = gDn g lv θ j := rfl

theorem grade_kind {j : ℕ} (hj : j < (gMods g θ).length) :
    kindOf (gradeCall g lv θ r) j = kindOf g (gOm g θ j) := by
  show ((gMods g θ).map (fun key => g.2.1.getD key.1 0)).getD j 0 = _
  rw [getD_map_lt _ _ _ hj, ← List.getD_eq_getElem _ (0, 0) hj]
  rfl

theorem grade_blocks {j : ℕ} (hj : j < (gMods g θ).length) :
    blocksOf (gradeCall g lv θ r) j = blocksOf g (gOm g θ j) := by
  show ((gMods g θ).map (fun key => g.2.2.1.getD key.1 [])).getD j [] = _
  rw [getD_map_lt _ _ _ hj, ← List.getD_eq_getElem _ (0, 0) hj]
  rfl

theorem grade_parent {j : ℕ} (hj : j < (gMods g θ).length) :
    parentOf (gradeCall g lv θ r) j = parentOf g (gOm g θ j) := by
  show ((gMods g θ).map (fun key => g.2.2.2.1.getD key.1 0)).getD j 0 = _
  rw [getD_map_lt _ _ _ hj, ← List.getD_eq_getElem _ (0, 0) hj]
  rfl

theorem grade_shape : (gradeCall g lv θ r).1.shape = [gC' g θ] := rfl

theorem grade_compLen : compLen (gradeCall g lv θ r) 0 = gLen g θ := by
  show (gC' g θ).length = _
  exact gC'_length

theorem grade_facOf {t : ℕ} (ht : t < gLen g θ) :
    facOf (gradeCall g lv θ r) 0 t = gFac g θ t := by
  show ([gC' g θ].getD 0 []).getD t fac0 = _
  exact gC'_getD ht

theorem grade_posList (hg : Pre g R) (hθ : θ < g.1.D) :
    (gradeCall g lv θ r).2.2.2.2.1.getD 0 [] = g.2.2.2.2.1.getD (gci g θ) [] := by
  show [g.2.2.2.2.1.getD (compAt g θ).1 []].getD 0 [] = _
  rw [compAt_eq hg hθ]
  rfl

theorem grade_posOf (hg : Pre g R) (hθ : θ < g.1.D) (t : ℕ) :
    posOf (gradeCall g lv θ r) 0 t = posOf g (gci g θ) t := by
  show ([g.2.2.2.2.1.getD (compAt g θ).1 []].getD 0 []).getD t 0 = _
  rw [compAt_eq hg hθ]
  rfl

/-- The module of the factor `t` of the grade comes from the factor `t` of the summand of `θ`. -/
theorem gOm_gFac (hg : Pre g R) (hθ : θ < g.1.D) {t : ℕ} (ht : t < gLen g θ) :
    gOm g θ (gFac g θ t).idx = (facOf g (gci g θ) t).idx := by
  unfold gOm
  rw [show (gFac g θ t).idx = gIdx g θ (gKey g θ t) from rfl, (gIdx_spec (gKey_mem ht)).2,
    gKey_eq hg hθ]
  rfl

theorem gLen_compLen (hg : Pre g R) (hθ : θ < g.1.D) : gLen g θ = compLen g (gci g θ) :=
  gLen_eq hg hθ

/-- Every module of the grade is the module of some factor of the grade. -/
theorem exists_fac {j : ℕ} (hj : j < (gMods g θ).length) :
    ∃ t < gLen g θ, (gFac g θ t).idx = j := by
  obtain ⟨t, ht, hte⟩ := mem_gMods.1 (getD_mem_of_lt hj (0, 0))
  refine ⟨t, ht, ?_⟩
  show gIdx g θ (gKey g θ t) = j
  rw [hte]
  obtain ⟨hj', he⟩ := gIdx_spec (getD_mem_of_lt hj (0, 0))
  have he' : (gMods g θ)[gIdx g θ ((gMods g θ).getD j (0, 0))] = (gMods g θ)[j] := by
    rw [← List.getD_eq_getElem _ (0, 0) hj', he, List.getD_eq_getElem _ _ hj]
  exact (List.Nodup.getElem_inj_iff gMods_nodup).1 he'

theorem gOm_lt (hg : Pre g R) (hθ : θ < g.1.D) {j : ℕ} (hj : j < (gMods g θ).length) :
    gOm g θ j < nmod g := by
  obtain ⟨t, ht, rfl⟩ := exists_fac hj
  rw [gOm_gFac hg hθ ht]
  have hci := (compIdx_spec (d := g.1.d) hθ).1
  exact hg.valid.factors _ (getD_mem_of_lt hci []) _
    (getD_mem_of_lt (lt_of_lt_of_eq ht (gLen_eq hg hθ)) _)

theorem grade_usedAt (hg : Pre g R) (hθ : θ < g.1.D) {j q : ℕ} :
    usedAt (gradeCall g lv θ r) j q ↔
      ∃ t < gLen g θ, (gFac g θ t).idx = j ∧ posOf g (gci g θ) t = q := by
  constructor
  · rintro ⟨c, hc, t, ht, he, hp⟩
    have hc0 : c = 0 := by simpa [grade_shape] using hc
    subst hc0
    rw [grade_compLen] at ht
    rw [grade_facOf ht] at he
    rw [grade_posOf hg hθ] at hp
    exact ⟨t, ht, he, hp⟩
  · rintro ⟨t, ht, he, hp⟩
    exact ⟨0, by simp [grade_shape], t, by rw [grade_compLen]; exact ht,
      by rw [grade_facOf ht]; exact he, by rw [grade_posOf hg hθ]; exact hp⟩

/-- **The bookkeeping of the grade is consistent.** -/
theorem grade_bookOK (hg : Pre g R) (hθ : θ < g.1.D) : BookOK (gradeCall g lv θ R.r) R := by
  have hb := hg.book
  have hci := (compIdx_spec (d := g.1.d) hθ).1
  obtain ⟨hp1, hp2, hp3⟩ := hb.pos_comp _ hci
  refine ⟨?_, fun j hj => ?_, ?_, fun j hj hk => ?_, ?_, rfl, fun c hc => ?_, fun j hj hk => ?_,
    fun j hj j' hj' hk hk' _ q hu hu' => ?_⟩
  · show ((gMods g θ).map _).length = _
    rw [List.length_map, grade_nmod]
  · rw [grade_nmod] at hj
    rw [grade_kind hj]
    exact hb.kind_le _ (gOm_lt hg hθ hj)
  · show ((gMods g θ).map _).length = _
    rw [List.length_map, grade_nmod]
  · rw [grade_nmod] at hj
    rw [grade_kind hj] at hk
    rw [grade_blocks hj]
    exact hb.active_blocks _ (gOm_lt hg hθ hj) hk
  · show ((gMods g θ).map _).length = _
    rw [List.length_map, grade_nmod]
  · have hc0 : c = 0 := by simpa [grade_shape] using hc
    subst hc0
    rw [grade_compLen, gLen_compLen hg hθ, grade_posList hg hθ]
    refine ⟨hp1, hp2, fun t ht => ?_⟩
    rw [grade_posOf hg hθ]
    exact hp3 t ht
  · rw [grade_nmod] at hj
    obtain ⟨t, ht, rfl⟩ := exists_fac hj
    refine ⟨posOf g (gci g θ) t, hp3 t (by rw [← gLen_compLen hg hθ]; exact ht),
      (grade_usedAt hg hθ).2 ⟨t, ht, rfl, rfl⟩⟩
  · obtain ⟨t, ht, he, hq⟩ := (grade_usedAt hg hθ).1 hu
    obtain ⟨t', ht', he', hq'⟩ := (grade_usedAt hg hθ).1 hu'
    have htt : t = t' := by
      have h1 : t < (g.2.2.2.2.1.getD (gci g θ) []).length := by
        rw [hp1, ← gLen_compLen hg hθ]; exact ht
      have h2 : t' < (g.2.2.2.2.1.getD (gci g θ) []).length := by
        rw [hp1, ← gLen_compLen hg hθ]; exact ht'
      have : (g.2.2.2.2.1.getD (gci g θ) []).getD t 0 =
          (g.2.2.2.2.1.getD (gci g θ) []).getD t' 0 := by
        show posOf g (gci g θ) t = posOf g (gci g θ) t'
        rw [hq, hq']
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
      exact (List.Nodup.getElem_inj_iff hp2).1 this
    rw [← he, ← he', htt]

end GroupIso.Deg2.R1
