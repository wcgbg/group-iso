import GroupIso.Deg2.R1.GradeData

/-!
# The grade of label `θ` as a selection of coordinates

`transport:the-induced-flag`, `transport:from-factor-flags-filtration-z-q`. The summand of the grade (`gShape`) is related to the summand
`gCs` of `θ` in the sense of `Deg2/Alg3/Compress.lean` (`CompRel`): its factor `t` is the new
module `gIdx (gKey t)`, which selects (`gSel`) the coordinates of level `ℓ_t` of the module
`μ_t`. These selections are exactly the coordinates of the factor labels of `θ`
(`selGrade`), so the grade is the image of the source coordinates (`tgtC_eq`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3

variable {R : RootPar} {g : CallSt} {lv : List (List ℕ)} {θ : ℕ}

/-- The old module of the new module `j`. -/
def gOm (g : CallSt) (θ j : ℕ) : ℕ := ((gMods g θ).getD j (0, 0)).1

/-- The selected coordinates of the new module `j`. -/
def gSel (g : CallSt) (lv : List (List ℕ)) (θ j a : ℕ) : ℕ :=
  (selLv g lv ((gMods g θ).getD j (0, 0))).getD a 0

/-- The dimension of the new module `j`. -/
def gDn (g : CallSt) (lv : List (List ℕ)) (θ j : ℕ) : ℕ := (gDims g lv θ).getD j 0

/-- The summand of the grade. -/
def gC' (g : CallSt) (θ : ℕ) : Component := (List.range (gLen g θ)).map (gFac g θ)

theorem gShape_eq : gShape g θ = [gC' g θ] := rfl

theorem gDn_eq {j : ℕ} (hj : j < (gMods g θ).length) :
    gDn g lv θ j = (selLv g lv ((gMods g θ).getD j (0, 0))).length := by
  unfold gDn gDims
  rw [getD_map_lt _ _ _ hj, List.getD_eq_getElem _ _ hj]

theorem gDn_eq_zero {j : ℕ} (hj : ¬ j < (gMods g θ).length) : gDn g lv θ j = 0 := by
  unfold gDn gDims
  rw [List.getD_eq_default _ _ (by simpa using hj)]

theorem gSelLt : SelLt g.1.d (gDn g lv θ) (gOm g θ) (gSel g lv θ) := by
  intro j a ha
  by_cases hj : j < (gMods g θ).length
  · rw [gDn_eq hj] at ha
    exact (mem_selLv.1 (selLv_getD_mem ha)).1
  · rw [gDn_eq_zero hj] at ha
    omega

theorem gSelInj : SelInj (gDn g lv θ) (gSel g lv θ) := by
  intro j a b ha hb he
  by_cases hj : j < (gMods g θ).length
  · rw [gDn_eq hj] at ha hb
    unfold gSel at he
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at he
    exact (List.Nodup.getElem_inj_iff (selLv_nodup _)).1 he
  · rw [gDn_eq_zero hj] at ha
    omega

theorem gKey_mem {t : ℕ} (ht : t < gLen g θ) : gKey g θ t ∈ gMods g θ := mem_gMods.2 ⟨t, ht, rfl⟩

theorem gC'_length : (gC' g θ).length = gLen g θ := by simp [gC']

theorem gC'_getD {t : ℕ} (ht : t < gLen g θ) : (gC' g θ).getD t fac0 = gFac g θ t := by
  unfold gC'
  rw [getD_map_lt _ _ _ (by simpa using ht), List.getElem_range]

/-- **The summand of the grade is related to the summand of `θ`.** -/
theorem gCompRel (hg : Pre g R) (hθ : θ < g.1.D) : CompRel (gOm g θ) (gC' g θ) (gCs g θ) := by
  have hlen : (gC' g θ).length = (gCs g θ).length := by rw [gC'_length, gLen_eq hg hθ]
  refine List.forall₂_of_length_eq_of_get hlen fun t h1 h2 => ?_
  have ht : t < gLen g θ := by rw [gLen_eq hg hθ]; exact h2
  have e1 : (gC' g θ).get ⟨t, h1⟩ = gFac g θ t := by
    rw [List.get_eq_getElem, ← List.getD_eq_getElem _ fac0, gC'_getD ht]
  have e2 : (gCs g θ).get ⟨t, h2⟩ = (gCs g θ).getD t fac0 := by
    rw [List.get_eq_getElem, List.getD_eq_getElem _ _ h2]
  rw [e1, e2]
  obtain ⟨_, hk⟩ := gIdx_spec (gKey_mem ht)
  have hc := gComp_getD hg hθ t
  refine ⟨?_, ?_, ?_⟩
  · show _ = ((gMods g θ).getD (gIdx g θ (gKey g θ t)) (0, 0)).1
    rw [hk, gKey_eq hg hθ]
  · show _ = ((gComp g θ).getD t (0, false, 0)).2.1
    rw [hc]; rfl
  · show _ = ((gComp g θ).getD t (0, false, 0)).2.2
    rw [hc]; rfl

/-- The label selected by the new factor `f'` in the old factor `f`: the level of the new module,
reversed for a dual factor. -/
def gTau (g : CallSt) (θ : ℕ) (f' f : Factor) : ℕ :=
  if f.dual then g.1.d f.idx - 1 - ((gMods g θ).getD f'.idx (0, 0)).2
  else ((gMods g θ).getD f'.idx (0, 0)).2

/-- **The new factor `t` selects the coordinates of label `gdig t`** of the old factor `t`. -/
theorem gSelGrade (hg : Pre g R) (ha : Adapted R g lv) (hθ : θ < g.1.D) :
    List.Forall₂ (SelGrade g.1.d (gDn g lv θ) (gSel g lv θ) (lfOf g.1.dims lv) (gTau g θ))
      (gC' g θ) (gCs g θ) := by
  have hlen : (gC' g θ).length = (gCs g θ).length := by rw [gC'_length, gLen_eq hg hθ]
  refine List.forall₂_of_length_eq_of_get hlen fun t h1 h2 => ?_
  have ht : t < gLen g θ := by rw [gLen_eq hg hθ]; exact h2
  have e1 : (gC' g θ).get ⟨t, h1⟩ = gFac g θ t := by
    rw [List.get_eq_getElem, ← List.getD_eq_getElem _ fac0, gC'_getD ht]
  have e2 : (gCs g θ).get ⟨t, h2⟩ = (gCs g θ).getD t fac0 := by
    rw [List.get_eq_getElem, List.getD_eq_getElem _ _ h2]
  rw [e1, e2]
  obtain ⟨hj, hk⟩ := gIdx_spec (gKey_mem ht)
  set f := (gCs g θ).getD t fac0 with hf
  have hdig := gdig_lt hθ h2
  rw [← hf] at hdig
  have hkey := gKey_eq hg hθ t
  rw [← hf] at hkey
  -- the level of the new module
  have hidx : (gFac g θ t).idx = gIdx g θ (gKey g θ t) := rfl
  have hmod : (gMods g θ).getD (gFac g θ t).idx (0, 0) = gKey g θ t := by rw [hidx, hk]
  have hlev : ((gMods g θ).getD (gFac g θ t).idx (0, 0)).2 =
      if f.dual then g.1.d f.idx - 1 - gdig g θ t else gdig g θ t := by
    rw [hmod, hkey]
  have hμ : ((gMods g θ).getD (gFac g θ t).idx (0, 0)).1 = f.idx := by rw [hmod, hkey]
  have htau : gTau g θ (gFac g θ t) f = gdig g θ t := by
    unfold gTau
    rw [hlev]
    split_ifs with hd
    · omega
    · rfl
  have hlfeq : ∀ b < g.1.d f.idx, (lfOf g.1.dims lv f b = gdig g θ t ↔
      levAt lv f.idx b = ((gMods g θ).getD (gFac g θ t).idx (0, 0)).2) := by
    intro b hb
    have hlb := ha.lt f.idx b hb
    unfold lfOf lvF FpA.toT
    dsimp only
    rw [hlev]
    split_ifs with hd
    · show g.1.d f.idx - 1 - levAt lv f.idx b = _ ↔ _
      omega
    · rfl
  have hj' : (gFac g θ t).idx < (gMods g θ).length := by rw [hidx]; exact hj
  refine ⟨by rw [htau]; exact hdig, fun a hav => ?_, fun b hb hbl => ?_⟩
  · rw [gDn_eq hj'] at hav
    have hmem := mem_selLv.1 (selLv_getD_mem hav)
    rw [hμ] at hmem
    have := (hlfeq _ hmem.1).2 hmem.2
    rw [htau]
    exact this
  · rw [htau] at hbl
    have hl := (hlfeq b hb).1 hbl
    have hmem : b ∈ selLv g lv ((gMods g θ).getD (gFac g θ t).idx (0, 0)) :=
      mem_selLv.2 ⟨by rw [hμ]; exact hb, by rw [hμ]; exact hl⟩
    obtain ⟨a, ha', hae⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨a, by rw [gDn_eq hj']; exact ha', ?_⟩
    unfold gSel
    rw [List.getD_eq_getElem _ _ ha', hae]

/-- The grade label from the factor labels. -/
theorem tgtC_digits {τ : Factor → Factor → ℕ} {d : ℕ → ℕ} {c' c : Component} {k : ℕ}
    (hlen : c'.length = c.length) (hk : k < compDim d c)
    (hτ : ∀ t < c.length, τ (c'.getD t fac0) (c.getD t fac0) = (digitsC d c k).getD t 0) :
    tgtC d τ c' c = k := by
  induction c generalizing c' k with
  | nil => simp [compDim] at hk; subst hk; cases c' <;> rfl
  | cons f c ih =>
    cases c' with
    | nil => simp at hlen
    | cons f' c' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [compDim_cons] at hk
      have hB : 0 < compDim d c := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk; simp at hk
      have h0 := hτ 0 (by simp)
      simp only [List.getD_cons_zero, digitsC] at h0
      simp only [tgtC]
      rw [h0, ih hlen (Nat.mod_lt k hB) (fun t ht => by
        have := hτ (t + 1) (by simp; omega)
        simpa [digitsC] using this)]
      exact Nat.div_add_mod' k _

theorem gTgt_eq (hg : Pre g R) (hθ : θ < g.1.D) :
    tgtC g.1.d (gTau g θ) (gC' g θ) (gCs g θ) = θ - goff g θ := by
  obtain ⟨-, h2, h3⟩ := compIdx_spec (d := g.1.d) hθ
  refine tgtC_digits (by rw [gC'_length, gLen_eq hg hθ])
    (by show θ - compOff g.1.d g.1.shape θ < compDim g.1.d (g.1.shape.getD _ []); omega)
    fun t ht => ?_
  have ht' : t < gLen g θ := by rw [gLen_eq hg hθ]; exact ht
  rw [gC'_getD ht']
  obtain ⟨-, hk⟩ := gIdx_spec (gKey_mem ht')
  have hdig := gdig_lt hθ ht
  have hkey := gKey_eq hg hθ t
  unfold gTau
  rw [show (gFac g θ t).idx = gIdx g θ (gKey g θ t) from rfl, hk, hkey]
  dsimp only
  simp only [gdig] at hdig ⊢
  split_ifs with hd
  · omega
  · rfl

end GroupIso.Deg2.R1
