import GroupIso.Deg2.R1.GradeBook
import GroupIso.Deg2.Alg3.LblPreValid

/-!
# The dimensions of the grade

`rewrite:step-flag`, `quadratic:flow` (the parameters `b`, `v` and the dimension budget). The grade of
a single-grade call is nonempty (`grade_nonempty`), so its modules have positive dimensions, and
its auxiliary modules are the whole auxiliary modules they come from (`gAux`). The composition
factors of one active module are disjoint, so the active dimension does not grow
(`grade_vOf_le`); neither do the auxiliary dimension (`grade_auxDim_le`) and `b`
(`grade_bDef_le`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg

variable {R : RootPar} {g : CallSt} {lv : List (List ℕ)} {θ : ℕ} {r : ℕ}

/-- **The grade is nonempty** when `Q ≠ 0` lies in it. -/
theorem grade_nonempty (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ)
    (hm : 1 ≤ mOf g) : ∃ s < g.1.D, kapG g lv s = θ := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  by_contra hne
  push Not at hne
  have hZ : kerSub R.p g.1.D (outOf (kaps g lv) (θ + 1)) =
      kerSub R.p g.1.D (outOf (kaps g lv) θ) := by
    ext z
    rw [mem_Z hg ha, mem_Z hg ha]
    refine forall_congr' fun s => ?_
    have := hne s s.2
    constructor
    · intro h hs; exact h (by omega)
    · intro h hs; exact h (by omega)
  have hcov := hθ.cov
  rw [hZ] at hcov
  have hle : g.1.Nsp (decFp R.p) ≤ g.1.Psp (decFp R.p) := by
    intro n hn
    obtain ⟨z, hz, q, hq, rfl⟩ := Submodule.mem_sup.1 (hcov hn)
    have hzN : z ∈ g.1.Nsp (decFp R.p) := by
      have : z = (z + q) - q := by abel
      rw [this]; exact Submodule.sub_mem _ hn (hg.valid.P_le_N hq)
    exact Submodule.add_mem _ (hθ.low ⟨hzN, hz⟩) hq
  have := Submodule.finrank_mono hle
  have := mOf_eq hg
  omega

theorem gDim_pos (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ) (hm : 1 ≤ mOf g) :
    0 < compDim (gDn g lv θ) (gC' g θ) := by
  obtain ⟨s, hs, he⟩ := grade_nonempty hg ha hθ hm
  obtain ⟨k, hk, -⟩ := gsrc_surj hg ha hθ.lt hs he
  omega

theorem gDn_pos (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ) (hm : 1 ≤ mOf g)
    {j : ℕ} (hj : j < (gMods g θ).length) : 0 < gDn g lv θ j := by
  obtain ⟨t, ht, rfl⟩ := exists_fac hj
  have hpos := gDim_pos hg ha hθ hm
  by_contra h0
  have hmem : gFac g θ t ∈ gC' g θ := by
    rw [← gC'_getD ht]; exact getD_mem_of_lt (by rw [gC'_length]; exact ht) _
  have : compDim (gDn g lv θ) (gC' g θ) = 0 := by
    unfold compDim
    exact List.prod_eq_zero (List.mem_map.2 ⟨_, hmem, by omega⟩)
  omega

/-- **An auxiliary module of the grade is the whole auxiliary module**: one level, the identity
selection. -/
theorem gAux (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ) (hm : 1 ≤ mOf g)
    {j : ℕ} (hj : j < (gMods g θ).length) (hk : kindOf g (gOm g θ j) ≠ 0) :
    gDn g lv θ j = g.1.d (gOm g θ j) ∧ ∀ a < gDn g lv θ j, gSel g lv θ j a = a := by
  have hμ := gOm_lt hg hθ.lt hj
  have hlev := ha.aux _ hμ hk
  have hpos := gDn_pos hg ha hθ hm hj
  rw [gDn_eq hj] at hpos
  obtain ⟨a0, ha0⟩ := List.length_pos_iff_exists_mem.1 hpos
  have hℓ : ((gMods g θ).getD j (0, 0)).2 = 0 := by
    rw [← (mem_selLv.1 ha0).2]; exact hlev a0
  have hsel : selLv g lv ((gMods g θ).getD j (0, 0)) = List.range (g.1.d (gOm g θ j)) := by
    unfold selLv
    rw [hℓ]
    refine List.filter_eq_self.2 fun a _ => ?_
    simp only [beq_iff_eq]
    exact hlev a
  refine ⟨by rw [gDn_eq hj, hsel, List.length_range], fun a ha' => ?_⟩
  rw [gDn_eq hj, hsel, List.length_range] at ha'
  unfold gSel
  rw [hsel, List.getD_eq_getElem _ _ (by simpa using ha'), List.getElem_range]

/-! ### The active dimension -/

theorem selLv_card (key : ℕ × ℕ) : (selLv g lv key).length =
    ((Finset.range (g.1.d key.1)).filter fun a => levAt lv key.1 a = key.2).card := by
  rw [← List.toFinset_card_of_nodup (selLv_nodup key)]
  congr 1
  ext a
  rw [List.mem_toFinset, mem_selLv, Finset.mem_filter, Finset.mem_range]

open Classical in
/-- **The active dimension does not grow**: the composition factors of one active module are
disjoint. -/
theorem grade_vOf_le (hg : Pre g R) (hθ : θ < g.1.D) : vOf (gradeCall g lv θ r) ≤ vOf g := by
  unfold vOf
  set T := (Finset.range (nmod (gradeCall g lv θ r))).filter (kindOf (gradeCall g lv θ r) · = 0)
  have hT : ∀ j ∈ T, j < (gMods g θ).length ∧ kindOf g (gOm g θ j) = 0 := by
    intro j hj
    obtain ⟨hj1, hk⟩ := Finset.mem_filter.1 hj
    rw [Finset.mem_range, grade_nmod] at hj1
    rw [grade_kind hj1] at hk
    exact ⟨hj1, hk⟩
  set selF : ℕ → Finset ℕ := fun j => (Finset.range (g.1.d (gOm g θ j))).filter fun a =>
    levAt lv (gOm g θ j) a = ((gMods g θ).getD j (0, 0)).2
  set U := T.biUnion fun j => (selF j).image fun a => (gOm g θ j, a)
  set V := ((Finset.range (nmod g)).filter (kindOf g · = 0)).biUnion fun μ =>
    (Finset.range (g.1.d μ)).image fun a => (μ, a)
  have hdisjU : (T : Set ℕ).PairwiseDisjoint fun j => (selF j).image fun a => (gOm g θ j, a) := by
    intro j hj j' hj' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a', ha', he⟩ := Finset.mem_image.1 hx'
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1, rfl⟩ := he
    have h1 := (Finset.mem_filter.1 ha).2
    have h2 := (Finset.mem_filter.1 ha').2
    apply hne
    have hj1 := (hT j hj).1
    have hj1' := (hT j' hj').1
    have hkey : (gMods g θ).getD j (0, 0) = (gMods g θ).getD j' (0, 0) :=
      Prod.ext (by unfold gOm at he1; exact he1.symm) (by rw [← h1, ← h2, he1])
    rw [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj1'] at hkey
    exact (List.Nodup.getElem_inj_iff gMods_nodup).1 hkey
  have hdisjV : (((Finset.range (nmod g)).filter (kindOf g · = 0) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun μ => (Finset.range (g.1.d μ)).image fun a => (μ, a) := by
    intro μ _ μ' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a', -, he⟩ := Finset.mem_image.1 hx'
    exact hne (Prod.mk.inj he).1.symm
  have hU : U.card = ∑ j ∈ T, gDn g lv θ j := by
    rw [Finset.card_biUnion hdisjU]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), gDn_eq (hT j hj).1,
      selLv_card]
    rfl
  have hV : V.card = ∑ μ ∈ (Finset.range (nmod g)).filter (kindOf g · = 0), g.1.d μ := by
    rw [Finset.card_biUnion hdisjV]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range]
  have hUV : U ⊆ V := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_biUnion.2 ⟨gOm g θ j, Finset.mem_filter.2 ⟨Finset.mem_range.2
      (gOm_lt hg hθ (hT j hj).1), (hT j hj).2⟩, Finset.mem_image.2 ⟨a, ?_, rfl⟩⟩
    exact Finset.mem_range.2 (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)
  calc ∑ j ∈ T, (gradeCall g lv θ r).1.d j = ∑ j ∈ T, gDn g lv θ j := rfl
    _ = U.card := hU.symm
    _ ≤ V.card := Finset.card_le_card hUV
    _ = _ := hV

/-! ### The auxiliary dimension -/

open Classical in
/-- **The auxiliary dimension does not grow.** -/
theorem grade_auxDim_le (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ)
    (hm : 1 ≤ mOf g) : auxDim (gradeCall g lv θ r) ≤ auxDim g := by
  unfold auxDim
  set c := gradeCall g lv θ r
  set supg := fun ν => ((Finset.range (nmod g)).filter fun i' =>
      kindOf g i' = 1 ∧ parentOf g i' = ν).sup g.1.d
  have hle : ∀ ν, ((Finset.range (nmod c)).filter fun j => kindOf c j = 1 ∧ parentOf c j = ν).sup
      c.1.d ≤ supg ν := by
    intro ν
    refine Finset.sup_le fun j hj => ?_
    obtain ⟨hj1, hk, hpar⟩ := Finset.mem_filter.1 hj
    rw [Finset.mem_range, grade_nmod] at hj1
    rw [grade_kind hj1] at hk
    rw [grade_parent hj1] at hpar
    rw [grade_d, (gAux hg ha hθ hm hj1 (by omega)).1]
    exact Finset.le_sup (f := g.1.d) (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (gOm_lt hg hθ.lt hj1), hk, hpar⟩)
  calc _ ≤ ∑ ν ∈ (Finset.range (nmod c)).image (parentOf c), supg ν :=
        Finset.sum_le_sum fun ν _ => hle ν
    _ ≤ ∑ ν ∈ (Finset.range (nmod g)).image (parentOf g), supg ν := by
        refine Finset.sum_le_sum_of_subset fun ν hν => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hν
        rw [Finset.mem_range, grade_nmod] at hj
        rw [grade_parent hj]
        exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 (gOm_lt hg hθ.lt hj), rfl⟩

/-! ### The parameter `b` -/

open Classical in
theorem grade_bAt_le (hg : Pre g R) (hθ : θ < g.1.D) (q : ℕ) :
    bAt (gradeCall g lv θ r) q ≤ bAt g q := by
  unfold bAt
  have hci := (compIdx_spec (d := g.1.d) hθ).1
  obtain ⟨hp1, hp2, -⟩ := hg.book.pos_comp _ hci
  refine Nat.add_le_add ?_ ?_
  · set A1 := (Finset.range (nmod (gradeCall g lv θ r))).filter fun i =>
      kindOf (gradeCall g lv θ r) i = 1 ∧ usedAt (gradeCall g lv θ r) i q
    have hA1 : ∀ i ∈ A1, i < (gMods g θ).length ∧ kindOf g (gOm g θ i) = 1 ∧
        ∃ t < gLen g θ, (gFac g θ t).idx = i ∧ posOf g (gci g θ) t = q := by
      intro i hi
      obtain ⟨hi1, hk, hu⟩ := Finset.mem_filter.1 hi
      rw [Finset.mem_range, grade_nmod] at hi1
      rw [grade_kind hi1] at hk
      exact ⟨hi1, hk, (grade_usedAt hg hθ).1 hu⟩
    have hinj : Set.InjOn (gOm g θ) A1 := by
      intro i hi i' hi' _
      obtain ⟨-, -, t, ht, rfl, hq⟩ := hA1 i hi
      obtain ⟨-, -, t', ht', rfl, hq'⟩ := hA1 i' hi'
      have h1 : t < (g.2.2.2.2.1.getD (gci g θ) []).length := by
        rw [hp1, ← gLen_compLen hg hθ]; exact ht
      have h2 : t' < (g.2.2.2.2.1.getD (gci g θ) []).length := by
        rw [hp1, ← gLen_compLen hg hθ]; exact ht'
      have : (g.2.2.2.2.1.getD (gci g θ) []).getD t 0 =
          (g.2.2.2.2.1.getD (gci g θ) []).getD t' 0 := by
        show posOf g (gci g θ) t = posOf g (gci g θ) t'
        rw [hq, hq']
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
      rw [(List.Nodup.getElem_inj_iff hp2).1 this]
    have e1 : ∑ i ∈ A1, (blocksOf (gradeCall g lv θ r) i).length =
        ∑ i ∈ A1, (blocksOf g (gOm g θ i)).length :=
      Finset.sum_congr rfl fun i hi => by rw [grade_blocks (hA1 i hi).1]
    rw [e1, ← Finset.sum_image (f := fun μ => (blocksOf g μ).length) hinj]
    refine Finset.sum_le_sum_of_subset fun μ hμ => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hμ
    obtain ⟨hi1, hk, t, ht, rfl, hq⟩ := hA1 i hi
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (gOm_lt hg hθ hi1), hk,
      gci g θ, hci, t, by rw [← gLen_compLen hg hθ]; exact ht, ?_, hq⟩
    rw [gOm_gFac hg hθ ht]
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso
      apply h2
      obtain ⟨c, hc, hb⟩ := h1
      have hc0 : c = 0 := by simpa [grade_shape] using hc
      subst hc0
      refine ⟨gci g θ, hci, ?_⟩
      rcases hb with hb | ⟨t, ht, hp, hk⟩
      · left
        intro t ht
        rw [← gLen_compLen hg hθ] at ht
        have := hb t (by rw [grade_compLen]; exact ht)
        rwa [grade_posOf hg hθ] at this
      · right
        rw [grade_compLen] at ht
        refine ⟨t, by rw [← gLen_compLen hg hθ]; exact ht, by rwa [grade_posOf hg hθ] at hp, ?_⟩
        rw [grade_facOf ht] at hk
        have hj : (gFac g θ t).idx < (gMods g θ).length := (gIdx_spec (gKey_mem ht)).1
        rw [grade_kind hj, gOm_gFac hg hθ ht] at hk
        exact hk
    · exact Nat.zero_le _
    · exact le_rfl

/-- **`b` does not grow.** -/
theorem grade_bDef_le (hg : Pre g R) (hθ : θ < g.1.D) (r' : ℕ) :
    bDef (gradeCall g lv θ r) r' ≤ bDef g r' := by
  rw [bDef_eq_sum, bDef_eq_sum]
  exact Finset.sum_le_sum fun q _ => grade_bAt_le hg hθ q

end GroupIso.Deg2.R1
