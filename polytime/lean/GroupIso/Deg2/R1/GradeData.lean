import GroupIso.Deg2.R1.GradeComp

/-!
# The grade of label `θ`: its summand, keys and modules

`transport:the-induced-flag`, `rewrite:step-flag`. For a grade label `θ` (a coordinate of `Z`, `θ < dim Z`), the
grade lies in the summand `gCs` of `θ` (offset `goff`), and its factor `t` selects the coordinates
of the module `μ_t` of the factor whose level is `ℓ_t`, read from the factor coordinates of
`θ - goff` (reversed back for a dual factor). The computed data of `Deg2/R1/Defs.lean`
(`gComp`, `gDigits`, `gKey`, `gMods`, `gIdx`, `selLv`) are identified here.
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3

variable {R : RootPar} {g : CallSt} {lv : List (List ℕ)} {θ : ℕ}

/-- The summand of the grade. -/
abbrev gCs (g : CallSt) (θ : ℕ) : Component := g.1.shape.getD (compIdx g.1.d g.1.shape θ) []

/-- The offset of the summand of the grade. -/
abbrev goff (g : CallSt) (θ : ℕ) : ℕ := compOff g.1.d g.1.shape θ

/-- The default factor. -/
abbrev fac0 : Factor := ⟨0, false, 0⟩

theorem gComp_eq (hg : Pre g R) (hθ : θ < g.1.D) : gComp g θ = (gCs g θ).map FpA.toT := by
  unfold gComp
  rw [compAt_eq hg hθ]
  dsimp only
  have hlt := (compIdx_spec (d := g.1.d) hθ).1
  unfold FpA.shapeT
  show _ = List.map FpA.toT (g.1.shape.getD _ [])
  rw [getD_map_lt _ _ _ hlt, List.getD_eq_getElem _ _ hlt]

theorem gLen_eq (hg : Pre g R) (hθ : θ < g.1.D) : gLen g θ = (gCs g θ).length := by
  unfold gLen
  rw [gComp_eq hg hθ, List.length_map]

theorem gDigits_eq (hg : Pre g R) (hθ : θ < g.1.D) :
    gDigits g θ = digitsC g.1.d (gCs g θ) (θ - goff g θ) := by
  obtain ⟨-, h2, h3⟩ := compIdx_spec (d := g.1.d) hθ
  unfold gDigits
  rw [gComp_eq hg hθ, compAt_eq hg hθ]
  dsimp only
  have hlt : θ - compOff g.1.d g.1.shape θ < compDim (fun i => g.1.dims.getD i 0) (gCs g θ) := by
    show θ - compOff g.1.d g.1.shape θ < compDim g.1.d (g.1.shape.getD _ [])
    omega
  rw [digitFold, List.append_nil, Nat.mod_eq_of_lt hlt]
  rfl

theorem gComp_getD (hg : Pre g R) (hθ : θ < g.1.D) (t : ℕ) :
    (gComp g θ).getD t (0, false, 0) = FpA.toT ((gCs g θ).getD t fac0) := by
  rw [gComp_eq hg hθ]
  by_cases ht : t < (gCs g θ).length
  · rw [getD_map_lt _ _ _ ht, List.getD_eq_getElem _ _ ht]
  · rw [List.getD_eq_default _ _ (by simpa using ht), List.getD_eq_default _ _ (by omega)]
    rfl

/-- The label of the factor `t` of the grade: the factor coordinate `t` of `θ - goff`. -/
abbrev gdig (g : CallSt) (θ t : ℕ) : ℕ := (digitsC g.1.d (gCs g θ) (θ - goff g θ)).getD t 0

theorem gKey_eq (hg : Pre g R) (hθ : θ < g.1.D) (t : ℕ) :
    gKey g θ t = (((gCs g θ).getD t fac0).idx,
      if ((gCs g θ).getD t fac0).dual then g.1.d ((gCs g θ).getD t fac0).idx - 1 - gdig g θ t
      else gdig g θ t) := by
  unfold gKey
  rw [gComp_getD hg hθ, gDigits_eq hg hθ]
  rfl

theorem gdig_lt (hθ : θ < g.1.D) {t : ℕ} (ht : t < (gCs g θ).length) :
    gdig g θ t < g.1.d ((gCs g θ).getD t fac0).idx := by
  obtain ⟨-, h2, h3⟩ := compIdx_spec (d := g.1.d) hθ
  have := digitsC_lt g.1.d (c := gCs g θ) (k := θ - goff g θ)
    (by show θ - compOff g.1.d g.1.shape θ < compDim g.1.d (g.1.shape.getD _ []); omega) t ht
  exact this

/-! ### The modules of the grade -/

theorem mem_gMods {key : ℕ × ℕ} : key ∈ gMods g θ ↔ ∃ t < gLen g θ, gKey g θ t = key := by
  unfold gMods
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact ⟨t, List.mem_range.1 (List.mem_filter.1 ht).1, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    -- the first factor with the same key
    classical
    let t0 := Nat.find (p := fun t' => t' < gLen g θ ∧ gKey g θ t' = gKey g θ t) ⟨t, ht, rfl⟩
    have h0 : t0 < gLen g θ ∧ gKey g θ t0 = gKey g θ t := Nat.find_spec (p := fun t' =>
      t' < gLen g θ ∧ gKey g θ t' = gKey g θ t) ⟨t, ht, rfl⟩
    have hmin : ∀ t' < t0, ¬ (t' < gLen g θ ∧ gKey g θ t' = gKey g θ t) := fun t' h =>
      Nat.find_min (p := fun t' => t' < gLen g θ ∧ gKey g θ t' = gKey g θ t) ⟨t, ht, rfl⟩ h
    refine List.mem_map.2 ⟨t0, List.mem_filter.2 ⟨List.mem_range.2 h0.1, ?_⟩, h0.2⟩
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, beq_iff_eq]
    intro t' ht' he
    exact hmin t' ht' ⟨by omega, he.trans h0.2⟩

theorem gMods_nodup : (gMods g θ).Nodup := by
  unfold gMods
  rw [List.nodup_map_iff_inj_on ((List.nodup_range).filter _)]
  intro a ha b hb he
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false,
    beq_iff_eq] at ha hb
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hb.2 a h he
  · exact ha.2 b h he.symm

theorem gIdx_spec {key : ℕ × ℕ} (hk : key ∈ gMods g θ) :
    gIdx g θ key < (gMods g θ).length ∧ (gMods g θ).getD (gIdx g θ key) (0, 0) = key := by
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hk
  have hfind : ((List.range (gMods g θ).length).find? fun j =>
      (gMods g θ).getD j (0, 0) == key).isSome := by
    rw [List.find?_isSome]
    exact ⟨j, List.mem_range.2 hj, by rw [List.getD_eq_getElem _ _ hj, hje]; exact beq_self_eq_true _⟩
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 hfind
  have h1 := List.find?_some hj'
  have h2 := List.mem_of_find?_eq_some hj'
  unfold gIdx
  rw [hj', Option.getD_some]
  exact ⟨List.mem_range.1 h2, beq_iff_eq.1 h1⟩

/-! ### The selections -/

theorem mem_selLv {key : ℕ × ℕ} {a : ℕ} :
    a ∈ selLv g lv key ↔ a < g.1.d key.1 ∧ levAt lv key.1 a = key.2 := by
  simp only [selLv, List.mem_filter, List.mem_range, beq_iff_eq]
  rfl

theorem selLv_nodup (key : ℕ × ℕ) : (selLv g lv key).Nodup := (List.nodup_range).filter _

theorem selLv_getD_mem {key : ℕ × ℕ} {a : ℕ} (ha : a < (selLv g lv key).length) :
    (selLv g lv key).getD a 0 ∈ selLv g lv key := getD_mem_of_lt ha 0

end GroupIso.Deg2.R1
