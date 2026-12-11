import GroupIso.Deg2.Alg3.LblRel
import GroupIso.Deg2.Alg3.CompHom
import GroupIso.Deg2.Alg3.StabBlocks

/-!
# The label projection of a call: the projected instance

`transport:selected-coordinates-splitting-parameter`, `rewrite:step-evaluate`, `transport:reset` (the coordinate presentations of the children of
step R3). For a call `f`, a position `i` and labels `S` whose blocks are stable under the group of
`f` (`SelBlock` for every element), the instance `lblInst f i S` on the selected coordinates
satisfies `ProjHyp`: its matrices are the compressed representations (`compHom`), and the
coordinate selection is equivariant on all of `Z` (`lblInst_projHyp`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.GroupIsoSec.CohomAlg Matrix

/-- The cap of the source computation: `dim Z + 1`, read from the length of `x`. -/
def capOf (f : CallSt) : ℕ := f.1.x.length + 1

/-- **The instance of the label projection** of `f` for the position `i` and the labels `S`. -/
def lblInst (f : CallSt) (i : ℕ) (S : List (ℕ × ℕ)) : QTMTInst :=
  projInst f.1 (newDims (lblData f) i S) (newReps (lblData f) i S f.1.reps) (newShape f i S)
    (srcList (lblData f) i S (capOf f))

section Lemmas

variable {f : CallSt} {i : ℕ} {S : List (ℕ × ℕ)}

theorem selLt_plan (hp : PlanOK f) : SelLt f.1.d (dN f i S) (omN f i S) (selN f i S) := by
  intro j a ha
  by_cases hj : j < (mods (lblData f) i S).length
  · have hm := getD_mods_mem hj (x := lblData f) (i := i) (S := S)
    have hdN : dN f i S j = (selCo (lblData f) S ((mods (lblData f) i S).getD j (0, false))).length := by
      rw [dN, newDims, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj),
        List.getElem_map, List.getD_eq_getElem _ _ hj]
    rw [hdN] at ha
    have hmem := getD_mem_of_lt ha 0
    refine selCo_lt (fun hr => ?_) hmem
    have hm' : (((mods (lblData f) i S).getD j (0, false)).1, true) ∈ mods (lblData f) i S := by
      rw [← hr]; exact hm
    have hk := kind_of_restr hm'
    have hlt := (mem_mods.1 hm).1
    exact (hp.aux _ hlt hk).1
  · have : dN f i S j = 0 := by
      rw [dN, List.getD_eq_default _ _ (by rw [newDims, List.length_map]; omega)]
    omega

theorem selInj_plan : SelInj (dN f i S) (selN f i S) := by
  intro j a b ha hb he
  by_cases hj : j < (mods (lblData f) i S).length
  · have hdN : dN f i S j = (selCo (lblData f) S ((mods (lblData f) i S).getD j (0, false))).length := by
      rw [dN, newDims, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj),
        List.getElem_map, List.getD_eq_getElem _ _ hj]
    rw [hdN] at ha hb
    unfold selN at he
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at he
    exact (List.Nodup.getElem_inj_iff (selCo_nodup _)).1 he
  · have : dN f i S j = 0 := by
      rw [dN, List.getD_eq_default _ _ (by rw [newDims, List.length_map]; omega)]
    omega

/-- **The selected blocks are stable** under the group of `f`: every element maps each selected
block of an auxiliary module used in position `i` onto a selected block. -/
def BlkStab (R : RootPar) (f : CallSt) (i : ℕ) (S : List (ℕ × ℕ)) : Prop :=
  ∀ ρ, f.1.RepOK (decFp R.p) ρ → ∀ h : f.1.H, ∀ μ < nmod f, kindOf f μ = 1 → usedAt f μ i →
    ∀ α < (blocksOf f μ).length, memL S (μ, α) = true →
      ∃ β < (blocksOf f μ).length, memL S (μ, β) = true ∧
        (blockSub R.p (f.1.d μ) (blocksOf f μ) α).map (Matrix.toLin' (ρ μ h)) =
          blockSub R.p (f.1.d μ) (blocksOf f μ) β

theorem lt_length_of_inBlock {bs : List ℕ} {α k : ℕ} (h : inBlock bs α k) : α < bs.length := by
  by_contra hα
  push Not at hα
  obtain ⟨h1, h2⟩ := h
  rw [List.take_of_length_le hα, List.take_of_length_le (by omega)] at *
  omega

theorem inBlock_iff_blkStart {μ α k : ℕ} :
    inBlock (blocksT (lblData f) μ) α k ↔ blkStart (lblData f) μ α ≤ k ∧
      k < blkStart (lblData f) μ α + (blocksT (lblData f) μ).getD α 0 := by
  by_cases hα : α < (blocksT (lblData f) μ).length
  · rw [inBlock, ← blkStart_eq, ← blkStart_eq, blkStart_succ hα]
  · constructor
    · intro h; exact absurd (lt_length_of_inBlock h) hα
    · rintro ⟨h1, h2⟩
      rw [List.getD_eq_default _ _ (by omega)] at h2
      omega

/-- A matrix mapping the block `β` onto the block `γ` has its entries in the columns of `β`
inside the rows of `γ`. -/
theorem entry_of_map {p n : ℕ} {bs : List ℕ} {β γ : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod p)}
    (hmap : (blockSub p n bs β).map (Matrix.toLin' M) = blockSub p n bs γ) {k l : Fin n}
    (hl : inBlock bs β l) (hne : M k l ≠ 0) : inBlock bs γ k := by
  have he := Stab.single_mem_blockSub (p := p) hl
  have hv : M.mulVec (Pi.single l 1) ∈ blockSub p n bs γ := by
    rw [← hmap]; exact Submodule.mem_map_of_mem (f := Matrix.toLin' M) he
  refine Stab.inBlock_of_mem hv ?_
  rw [Matrix.mulVec_single_one]
  exact hne

/-- The inverse of a map of blocks maps the blocks back. -/
theorem map_inv_of_map {p n : ℕ} {X Y : Submodule (ZMod p) (Fin n → ZMod p)}
    {M M' : Matrix (Fin n) (Fin n) (ZMod p)} (hMM : M' * M = 1)
    (hmap : X.map (Matrix.toLin' M) = Y) : Y.map (Matrix.toLin' M') = X := by
  rw [← hmap, ← Submodule.map_comp, ← Matrix.toLin'_mul, hMM, Matrix.toLin'_one, Submodule.map_id]

theorem dN_eq {j : ℕ} (hj : j < (mods (lblData f) i S).length) :
    dN f i S j = (selCo (lblData f) S ((mods (lblData f) i S).getD j (0, false))).length := by
  rw [dN, newDims, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj),
    List.getElem_map, List.getD_eq_getElem _ _ hj]

theorem dN_eq_zero {j : ℕ} (hj : ¬ j < (mods (lblData f) i S).length) : dN f i S j = 0 := by
  rw [dN, List.getD_eq_default _ _ (by rw [newDims, List.length_map]; omega)]

theorem exists_selN {j b : ℕ} (hj : j < (mods (lblData f) i S).length)
    (hb : b ∈ selCo (lblData f) S ((mods (lblData f) i S).getD j (0, false))) :
    ∃ a < dN f i S j, b = selN f i S j a := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hb
  exact ⟨a, by rw [dN_eq hj]; exact ha, by rw [selN, List.getD_eq_getElem _ _ ha]⟩

/-- A restricted key names an auxiliary module used in position `i`. -/
theorem usedAt_of_restr {μ : ℕ} (h : (μ, true) ∈ mods (lblData f) i S) : usedAt f μ i := by
  obtain ⟨-, hu⟩ := mem_mods.1 h
  simp only [usedK, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range] at hu
  obtain ⟨c, hc, t, ht, he, hr⟩ := hu
  simp only [keptL, List.mem_filter, List.mem_range, lenShape_eq] at hc
  rw [lenT_eq] at ht
  simp only [isRestr, Bool.and_eq_true, beq_iff_eq, posT_eq] at hr
  rw [facT_eq] at he
  exact ⟨c, hc.1, t, ht, he, hr.1⟩

theorem mem_selCo_of_inBlock {μ β k : ℕ} (hβ : β < (blocksT (lblData f) μ).length)
    (hs : memL S (μ, β) = true) (hk : inBlock (blocksT (lblData f) μ) β k) :
    k ∈ selCo (lblData f) S (μ, true) :=
  mem_selCo_restr.2 ⟨β, by simp [selBl, hβ, hs], (inBlock_iff_blkStart.1 hk)⟩

/-- **The selected blocks give `SelBlock`** for every element of the group of `f`. -/
theorem selBlock_plan {R : RootPar} [Fact R.p.Prime] (hf : Pre f R) (hst : BlkStab R f i S)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) (h : f.1.H) :
    SelBlock f.1.d (dN f i S) (omN f i S) (selN f i S) (fun i => ρ i h) := by
  intro j q b hq hne
  by_cases hj : j < (mods (lblData f) i S).length
  swap
  · rw [dN_eq_zero hj] at hq; omega
  have hm := getD_mods_mem hj (x := lblData f) (i := i) (S := S)
  rw [dN_eq hj] at hq
  have hkmem := getD_mem_of_lt hq 0
  have hne' : mv (ρ ((mods (lblData f) i S).getD j (0, false)).1 h)
        ((selCo (lblData f) S ((mods (lblData f) i S).getD j (0, false))).getD q 0) b ≠ 0 ∨
      mv (ρ ((mods (lblData f) i S).getD j (0, false)).1 h)⁻¹ b
        ((selCo (lblData f) S ((mods (lblData f) i S).getD j (0, false))).getD q 0) ≠ 0 := hne
  clear hne
  have hsel : ∀ a < dN f i S j, selN f i S j a =
      (selCo (lblData f) S ((mods (lblData f) i S).getD j (0, false))).getD a 0 := fun _ _ => rfl
  generalize hkey : (mods (lblData f) i S).getD j (0, false) = key at hne' hkmem hm hq
  obtain ⟨μ, r⟩ := key
  set k := (selCo (lblData f) S (μ, r)).getD q 0
  simp only at hne'
  have hne := hne'
  clear hne'
  have hμ : μ < nmod f := (mem_mods.1 hm).1
  -- `b` is a coordinate of the module
  have hbd : b < f.1.d μ := by
    rcases hne with h1 | h1
    · by_contra hb; exact h1 (mv_of_le_right _ _ (Nat.le_of_not_lt hb))
    · by_contra hb; exact h1 (mv_of_le_left _ _ (Nat.le_of_not_lt hb))
  cases r
  · refine exists_selN hj ?_
    rw [hkey]
    simpa [selCo, dimT_eq] using hbd
  · refine exists_selN hj ?_
    rw [hkey]
    have hkind : kindOf f μ = 1 := kind_of_restr hm
    have hused := usedAt_of_restr hm
    obtain ⟨hsum, hpos, haux⟩ := hf.aux μ hμ hkind
    have hkd : k < f.1.d μ := selCo_lt (x := lblData f) (key := (μ, true)) (fun _ => hsum) hkmem
    obtain ⟨α', hα'sel, hk1, hk2⟩ := mem_selCo_restr.1 hkmem
    obtain ⟨hα', hα's⟩ := selBl_sub hα'sel
    have hinα : inBlock (blocksOf f μ) α' k := inBlock_iff_blkStart.2 ⟨hk1, hk2⟩
    obtain ⟨β', hβ', hβ's, hmapi⟩ := hst ρ hρ h⁻¹ μ hμ hkind hused α' hα' hα's
    have hinv : (ρ μ h)⁻¹ = ρ μ h⁻¹ := inv_of_hom _ _
    rcases hne with h1 | h1
    · -- a row in a selected block
      obtain ⟨β, hβ⟩ : ∃ β, inBlock (blocksOf f μ) β b :=
        ⟨_, Stab.inBlock_blkL _ (by rw [hsum]; exact hbd)⟩
      have hβl := lt_length_of_inBlock hβ
      obtain ⟨γ, -, hmap⟩ := ((haux ρ hρ).1 h β hβl)
      have h1' : ρ μ h ⟨k, hkd⟩ ⟨b, hbd⟩ ≠ 0 := by
        rwa [mv, dite_eq_left ⟨hkd, hbd⟩] at h1
      have hγ := entry_of_map hmap (k := ⟨k, hkd⟩) (l := ⟨b, hbd⟩) hβ h1'
      obtain rfl := Stab.inBlock_unique hγ hinα
      have hback := map_inv_of_map (M := ρ μ h) (M' := ρ μ h⁻¹)
        (by rw [← map_mul, inv_mul_cancel, map_one]) hmap
      rw [hmapi] at hback
      have := Stab.blockSub_inj (p := R.p) hsum hpos hβ' hback
      subst this
      exact mem_selCo_of_inBlock hβ' hβ's hβ
    · -- a column of the inverse in a selected block
      rw [hinv] at h1
      have h1' : ρ μ h⁻¹ ⟨b, hbd⟩ ⟨k, hkd⟩ ≠ 0 := by
        rwa [mv, dite_eq_left ⟨hbd, hkd⟩] at h1
      have hγ := entry_of_map hmapi (k := ⟨b, hbd⟩) (l := ⟨k, hkd⟩) hinα h1'
      exact mem_selCo_of_inBlock hβ' hβ's hγ

/-- The hypotheses of the plan hold for every call satisfying the invariants. -/
theorem planOK_of_pre {R : RootPar} (hf : Pre f R) : PlanOK f where
  fac c hc t ht := hf.valid.factors _ (getD_mem_of_lt hc []) _ (getD_mem_of_lt ht _)
  aux μ hμ hk := ⟨(hf.aux μ hμ hk).1, (hf.aux μ hμ hk).2.1⟩
  pos c hc t ht t' ht' he := by
    obtain ⟨hlen, hnd, -⟩ := hf.book.pos_comp c hc
    have h1 : t < (f.2.2.2.2.1.getD c []).length := hlen ▸ ht
    have h2 : t' < (f.2.2.2.2.1.getD c []).length := hlen ▸ ht'
    unfold posOf at he
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at he
    exact (List.Nodup.getElem_inj_iff hnd).1 he

theorem D_lt_capOf {R : RootPar} (hf : Pre f R) : f.1.D < capOf f := by
  have := (hf.valid.vecs_wf f.1.x (by simp)).1
  unfold capOf; omega

theorem decMat_compressM {p n : ℕ} (A : FMat) {sl : List ℕ} (hsl : ∀ a ∈ sl, a < n) :
    decMat (decFp p) sl.length sl.length (compressM A sl) =
      compF (decMat (decFp p) n n A) sl.length fun a => sl.getD a 0 := by
  ext a b
  have ha := hsl _ (getD_mem_of_lt a.2 0)
  have hb := hsl _ (getD_mem_of_lt b.2 0)
  have e1 : (compressM A sl).getD a [] = sl.map (fun c => (A.getD (sl.getD a 0) []).getD c []) := by
    rw [compressM, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
      List.getD_eq_getElem _ 0 a.2]
  have e2 : (sl.map (fun c => (A.getD (sl.getD a 0) []).getD c [])).getD b [] =
      (A.getD (sl.getD a 0) []).getD (sl.getD b 0) [] := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getD_eq_getElem _ 0 b.2]
  simp only [decMat, compF, Matrix.of_apply, mv, dite_eq_left (And.intro ha hb)]
  rw [e1, e2]

theorem getD_map_lt {α β : Type*} (l : List α) (g : α → β) (d : β) {s : ℕ} (hs : s < l.length) :
    (l.map g).getD s d = g l[s] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map]

theorem newDims_getD_mods {j : ℕ} (hj : j < (mods (lblData f) i S).length) :
    (newDims (lblData f) i S).getD j 0 =
      (selCo (lblData f) S ((mods (lblData f) i S).getD j (0, false))).length := dN_eq hj

theorem selCo_lt_d {R : RootPar} (hf : Pre f R) {key : ℕ × Bool} (hm : key ∈ mods (lblData f) i S)
    {a : ℕ} (ha : a ∈ selCo (lblData f) S key) : a < f.1.d key.1 := by
  refine selCo_lt (fun hr => ?_) ha
  have hm' : (key.1, true) ∈ mods (lblData f) i S := by rw [← hr]; exact hm
  exact (hf.aux _ (mem_mods.1 hm).1 (kind_of_restr hm')).1

/-- **The label projection satisfies `ProjHyp`**, when the selected blocks are stable under the
group and the new dimensions are within the budget. -/
theorem lblInst_projHyp {R : RootPar} [Fact R.p.Prime] (hf : Pre f R) (hst : BlkStab R f i S)
    (hbud : R.p ^ (newDims (lblData f) i S).sum ≤ f.1.budget) :
    ProjHyp f.1 R.p R.r (newDims (lblData f) i S) (newReps (lblData f) i S f.1.reps)
      (newShape f i S) (srcList (lblData f) i S (capOf f)) := by
  have hp := planOK_of_pre hf
  have hD := D_lt_capOf hf
  have hsrc := srcList_eq (i := i) (S := S) hp hD
  have hcap : ∀ c < f.1.shape.length, compDim f.1.d (f.1.shape.getD c []) ≤ capOf f := fun c hc =>
    (FpA.compDim_le_shapeDim _ _ _ (getD_mem_of_lt hc [])).trans hD.le
  have hrel := recRel_plan (i := i) (S := S) hp (by unfold capOf; omega) hcap
  have hsl := selLt_plan (i := i) (S := S) hp
  have hsi := selInj_plan (f := f) (i := i) (S := S)
  have hfp : f.1.field.p = R.p := by rw [hf.field]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hbud, ?_⟩
  · rw [hsrc, List.length_map, List.length_range]; rfl
  · intro s hs
    rw [hsrc] at hs
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
    exact srcS_lt hsl hrel.shapeRel (List.mem_range.1 hk)
  · rw [newReps, List.length_map]; exact hf.valid.reps_len
  · intro r hr
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hrl, hrw⟩ := hf.valid.reps_wf row hrow
    refine ⟨by rw [newDims, List.length_map, List.length_map], fun j hj => ?_⟩
    rw [newDims, List.length_map] at hj
    rw [newDims_getD_mods hj, getD_map_lt _ _ _ hj, ← List.getD_eq_getElem _ (0, false) hj]
    have hm := getD_mods_mem hj (x := lblData f) (i := i) (S := S)
    set key := (mods (lblData f) i S).getD j (0, false)
    have hμ : key.1 < f.1.dims.length := (mem_mods.1 hm).1
    have hA := hrw key.1 hμ
    rw [hf.field] at hA
    refine ⟨by simp [compressM], fun rr hrr => ?_⟩
    simp only [compressM, List.mem_map] at hrr
    obtain ⟨a, ha, rfl⟩ := hrr
    have had := selCo_lt_d hf hm ha
    have hrow' : (row.getD key.1 []).getD a [] ∈ row.getD key.1 [] :=
      getD_mem_of_lt (by rw [hA.1]; exact had) []
    obtain ⟨hl, he⟩ := hA.2 _ hrow'
    refine ⟨by simp, fun e he' => ?_⟩
    simp only [List.mem_map] at he'
    obtain ⟨b, hb, rfl⟩ := he'
    exact he _ (getD_mem_of_lt (by rw [hl]; exact selCo_lt_d hf hm hb) [])
  · intro c hc y hy
    rw [newShape_eq] at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hc1, hk⟩ := List.mem_filter.1 hc0
    rw [List.mem_range] at hc1
    simp only [newComp, List.mem_map, List.mem_range] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    rw [newDims, List.length_map]
    exact newIdx_lt (key_mem hp hc1 hk ht)
  · rw [degree_le_iff]
    intro c hc
    rw [newShape_eq] at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hc1, -⟩ := List.mem_filter.1 hc0
    rw [List.mem_range] at hc1
    simp only [newComp, List.length_map, List.length_range]
    exact (degree_le_iff _ _).1 hf.valid.degree _ (getD_mem_of_lt hc1 [])
  · intro ρ hρ
    have hrow : RowStable f.1.d (dN f i S) (omN f i S) (selN f i S) ρ := fun j g a ha l hl hne =>
      selBlock_plan hf hst hρ g j a l ha (Or.inl hne)
    refine ⟨compHom hsl hsi ρ hrow, ?_, fun h z _ => ?_⟩
    · intro j hj s hs σ hσ
      have hj' : j < (mods (lblData f) i S).length := by
        simpa [projInst, newDims] using hj
      have hm := getD_mods_mem hj' (x := lblData f) (i := i) (S := S)
      have hμ : omN f i S j < f.1.dims.length := (mem_mods.1 hm).1
      have h1 := hρ (omN f i S j) hμ s hs σ hσ
      have hs' : s < f.1.reps.length := by rw [hf.valid.reps_len]; exact hs
      have hs'' : s < (newReps (lblData f) i S f.1.reps).length := by
        rw [newReps, List.length_map]; exact hs'
      have h1' := h1.trans (getD_map_lt _ _ _ hs')
      refine (congrArg (fun M => compF M (dN f i S j) (selN f i S j)) h1').trans ?_
      have hval : ((newReps (lblData f) i S f.1.reps).map fun r =>
          decMat (decFp R.p) (dN f i S j) (dN f i S j) (r.getD j [])).getD s 1 =
          decMat (decFp R.p) (dN f i S j) (dN f i S j) (compressM (f.1.reps[s].getD (omN f i S j) [])
            (selCo (lblData f) S ((mods (lblData f) i S).getD j (0, false)))) := by
        rw [getD_map_lt _ _ _ hs'']
        simp only [newReps, List.getElem_map]
        rw [getD_map_lt _ _ _ hj', ← List.getD_eq_getElem _ (0, false) hj']
        rfl
      refine Eq.trans ?_ hval.symm
      unfold selN
      rw [dN_eq hj']
      exact (decMat_compressM _ fun a ha => selCo_lt_d hf hm ha).symm
    · show prL (shapeDim f.1.d f.1.shape) (shapeDim (dN f i S) (newShape f i S))
          (srcList (lblData f) i S (capOf f))
          ((shapeMat f.1.field.p f.1.d (fun i => ρ i h) f.1.shape).mulVec z) =
        (shapeMat f.1.field.p (dN f i S) (fun j => compHom hsl hsi ρ hrow j h)
          (newShape f i S)).mulVec (prL (shapeDim f.1.d f.1.shape)
            (shapeDim (dN f i S) (newShape f i S)) (srcList (lblData f) i S (capOf f)) z)
      rw [hsrc, hfp]
      have hsb := selBlock_plan hf hst hρ h
      exact prL_mulVec _ (fun k hk => srcS_lt hsl hrel.shapeRel hk)
        (fun k hk k' hk' he => srcS_inj hsl hsi hrel.shapeRel hk hk' he) _ _
        (fun k hk k' hk' => mv_shapeMat_srcS hsl (facComp_compHom hsl hsi ρ hrow h)
          hrel.shapeRel hk hk') z
        (fun k hk l _ hne => shapeMat_support hsl hsb hrel.shapeRel hk (left_ne_zero_of_mul hne))

end Lemmas

end GroupIso.Deg2.Alg3
