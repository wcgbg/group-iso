import GroupIso.Deg2.R1.GradeRel

/-!
# The source coordinates of the grade

`transport:the-induced-flag`, `transport:from-factor-flags-filtration-z-q`. The shape `gShape` of the grade is related to the shape of
the call by keeping only the summand of `θ` (`gShapeRel`), the computed source coordinates
`gSrc` are those of `Deg2/Alg3/Compress.lean` (`gSrc_eq`), and they enumerate the grade without
repetition: their labels are `θ` (`kap_gSrc`), and every coordinate of label `θ` is a source
(`gSrc_surj`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3

/-- The flags keeping only the summand `i`. -/
def ksOf : TensorShape → ℕ → List Bool
  | [], _ => []
  | _ :: Z, 0 => true :: Z.map fun _ => false
  | _ :: Z, i + 1 => false :: ksOf Z i

section Shape

variable {d d' : ℕ → ℕ} {om : ℕ → ℕ} {sel : ℕ → ℕ → ℕ}

theorem shapeRel_none (Z : TensorShape) : ShapeRel om [] Z (Z.map fun _ => false) := by
  induction Z with
  | nil => exact ShapeRel.nil
  | cons c Z ih => exact ShapeRel.drop ih

theorem shapeRel_one {c' : Component} : ∀ {Z : TensorShape} {i : ℕ}, i < Z.length →
    CompRel om c' (Z.getD i []) → ShapeRel om [c'] Z (ksOf Z i)
  | [], _, h, _ => by simp at h
  | c :: Z, 0, _, hc => ShapeRel.keep hc (shapeRel_none Z)
  | c :: Z, i + 1, h, hc => ShapeRel.drop (shapeRel_one (by simpa using h) hc)

theorem srcS_one {c' : Component} : ∀ {Z : TensorShape} {i : ℕ}, i < Z.length → ∀ {k : ℕ},
    k < compDim d' c' →
      srcS d d' sel [c'] Z (ksOf Z i) k = offOf d Z i + srcC d d' sel c' (Z.getD i []) k
  | [], _, h, _, _ => by simp at h
  | c :: Z, 0, _, k, hk => by
    simp only [ksOf, srcS, ite_eq_left hk, offOf, List.take_zero, List.map_nil, List.sum_nil,
      zero_add, List.getD_cons_zero]
  | c :: Z, i + 1, h, k, hk => by
    show srcS d d' sel [c'] (c :: Z) (false :: ksOf Z i) k = _
    rw [srcS_drop, srcS_one (by simpa using h) hk]
    simp only [offOf, List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ]
    ring

theorem compIdx_offOf : ∀ {Z : TensorShape} {i x : ℕ}, i < Z.length → x < compDim d (Z.getD i []) →
    compIdx d Z (offOf d Z i + x) = i ∧ compOff d Z (offOf d Z i + x) = offOf d Z i
  | [], _, _, h, _ => by simp at h
  | c :: Z, 0, x, _, hx => by
    simp only [List.getD_cons_zero] at hx
    simp [offOf, compIdx, compOff, hx]
  | c :: Z, i + 1, x, h, hx => by
    simp only [List.getD_cons_succ] at hx
    obtain ⟨h1, h2⟩ := compIdx_offOf (Z := Z) (by simpa using h) hx
    have e : offOf d (c :: Z) (i + 1) = compDim d c + offOf d Z i := by
      simp [offOf, List.take_succ_cons]
    rw [e]
    simp only [compIdx, compOff, ite_eq_right (show ¬ compDim d c + offOf d Z i + x < compDim d c
      by omega), show compDim d c + offOf d Z i + x - compDim d c = offOf d Z i + x by omega, h1, h2]
    exact ⟨trivial, trivial⟩

theorem offOf_add_le : ∀ {Z : TensorShape} {i : ℕ}, i < Z.length →
    offOf d Z i + compDim d (Z.getD i []) ≤ shapeDim d Z
  | [], _, h => by simp at h
  | c :: Z, 0, _ => by simp [offOf, shapeDim]
  | c :: Z, i + 1, h => by
    have := offOf_add_le (Z := Z) (i := i) (by simpa using h)
    simp only [offOf, List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ,
      shapeDim] at this ⊢
    omega

/-- The new dimensions are at most the old ones, so is the dimension of the new summand. -/
theorem compDim_le_rel (hs : SelLt d d' om sel) (hi : SelInj d' sel) {c' c : Component}
    (hc : CompRel om c' c) : compDim d' c' ≤ compDim d c := by
  induction hc with
  | nil => exact le_rfl
  | @cons f' f c' c hf _ ih =>
    rw [compDim_cons, compDim_cons, hf.1]
    refine Nat.mul_le_mul ?_ ih
    -- an injective selection into `d (om j)`
    have : (Finset.range (d' f'.idx)).card ≤ (Finset.range (d (om f'.idx))).card :=
      Finset.card_le_card_of_injOn (sel f'.idx) (fun a ha => by
        simp only [Finset.coe_range, Set.mem_Iio] at ha ⊢
        exact hs _ _ ha) (fun a ha b hb he => hi _ _ _ (by simpa using ha) (by simpa using hb) he)
    simpa using this

end Shape

variable {R : RootPar} {g : CallSt} {lv : List (List ℕ)} {θ : ℕ}

/-- The index of the summand of the grade. -/
abbrev gci (g : CallSt) (θ : ℕ) : ℕ := compIdx g.1.d g.1.shape θ

theorem gShapeRel (hg : Pre g R) (hθ : θ < g.1.D) :
    ShapeRel (gOm g θ) [gC' g θ] g.1.shape (ksOf g.1.shape (gci g θ)) :=
  shapeRel_one (compIdx_spec hθ).1 (gCompRel hg hθ)

theorem goff_eq (hθ : θ < g.1.D) : goff g θ = offOf g.1.d g.1.shape (gci g θ) :=
  compOff_eq_offOf hθ

theorem gDim_le (hg : Pre g R) (hθ : θ < g.1.D) :
    compDim (gDn g lv θ) (gC' g θ) ≤ compDim g.1.d (gCs g θ) :=
  compDim_le_rel gSelLt gSelInj (gCompRel hg hθ)

/-- The source coordinate of the coordinate `k` of the grade. -/
abbrev gsrc (g : CallSt) (lv : List (List ℕ)) (θ k : ℕ) : ℕ :=
  srcS g.1.d (gDn g lv θ) (gSel g lv θ) [gC' g θ] g.1.shape (ksOf g.1.shape (gci g θ)) k

theorem gsrc_eq (hθ : θ < g.1.D) {k : ℕ} (hk : k < compDim (gDn g lv θ) (gC' g θ)) :
    gsrc g lv θ k = goff g θ + srcC g.1.d (gDn g lv θ) (gSel g lv θ) (gC' g θ) (gCs g θ) k := by
  rw [goff_eq hθ]
  exact srcS_one (compIdx_spec hθ).1 hk

/-- The factor data of the grade for the source fold. -/
theorem gFacD_rel (hg : Pre g R) (hθ : θ < g.1.D) :
    List.Forall₂ (fun f' y => y.1 = gDn g lv θ f'.idx ∧ ∀ a, y.2.1.getD a 0 = gSel g lv θ f'.idx a)
      (gC' g θ) ((List.range (gLen g θ)).map (gFacD g lv θ)) ∧
    List.Forall₂ (fun f y => y.2.2 = g.1.d f.idx) (gCs g θ)
      ((List.range (gLen g θ)).map (gFacD g lv θ)) := by
  have hl : ((List.range (gLen g θ)).map (gFacD g lv θ)).length = gLen g θ := by simp
  refine ⟨List.forall₂_of_length_eq_of_get (by rw [gC'_length, hl]) fun t h1 h2 => ?_,
    List.forall₂_of_length_eq_of_get (by rw [hl, gLen_eq hg hθ]) fun t h1 h2 => ?_⟩
  · have ht : t < gLen g θ := by rw [gC'_length] at h1; exact h1
    have e1 : (gC' g θ).get ⟨t, h1⟩ = gFac g θ t := by
      rw [List.get_eq_getElem, ← List.getD_eq_getElem _ fac0, gC'_getD ht]
    have e2 : ((List.range (gLen g θ)).map (gFacD g lv θ)).get ⟨t, h2⟩ = gFacD g lv θ t := by
      simp
    rw [e1, e2]
    obtain ⟨hj, hk⟩ := gIdx_spec (gKey_mem ht)
    have hidx : (gFac g θ t).idx = gIdx g θ (gKey g θ t) := rfl
    refine ⟨?_, fun a => ?_⟩
    · show (selLv g lv (gKey g θ t)).length = _
      rw [hidx, gDn_eq hj, hk]
    · show (selLv g lv (gKey g θ t)).getD a 0 = _
      unfold gSel
      rw [hidx, hk]
  · have ht : t < gLen g θ := by rw [gLen_eq hg hθ]; exact h1
    have e1 : (gCs g θ).get ⟨t, h1⟩ = (gCs g θ).getD t fac0 := by
      rw [List.get_eq_getElem, List.getD_eq_getElem _ _ h1]
    have e2 : ((List.range (gLen g θ)).map (gFacD g lv θ)).get ⟨t, h2⟩ = gFacD g lv θ t := by
      simp
    rw [e1, e2]
    show g.1.dims.getD ((gComp g θ).getD t (0, false, 0)).1 0 = _
    rw [gComp_getD hg hθ]
    rfl

/-- **The computed source coordinates.** -/
theorem gSrc_eq (hg : Pre g R) (hθ : θ < g.1.D) :
    gSrc g lv θ = (List.range (compDim (gDn g lv θ) (gC' g θ))).map (gsrc g lv θ) := by
  have hx := x_length hg
  obtain ⟨h2, h3⟩ := gFacD_rel (lv := lv) hg hθ
  obtain ⟨hsrc, hpdn, hpdo⟩ := srcC_eq_srcCL (gCompRel hg hθ) h2 h3
  set ys := (List.range (gLen g θ)).map (gFacD g lv θ) with hys
  have hle := gDim_le (lv := lv) hg hθ
  have hcs : compDim g.1.d (gCs g θ) ≤ g.1.D := by
    have := offOf_add_le (d := g.1.d) (compIdx_spec hθ).1 (Z := g.1.shape)
    exact this.trans' (Nat.le_add_left _ _)
  have hdim : gDimC g lv θ (g.1.x.length + 1) = compDim (gDn g lv θ) (gC' g θ) := by
    unfold gDimC
    rw [← hys, capFold_eq' _ (fun y => y.1) ys 1 (by omega), one_mul]
    show min (pdn ys) _ = _
    rw [← hpdn, min_eq_left (by omega)]
  unfold gSrc
  rw [hdim, compAt_eq hg hθ]
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  dsimp only
  rw [gsrc_eq hθ hk, ← hys]
  have hpos : 0 < compDim (gDn g lv θ) (gC' g θ) := lt_of_le_of_lt (Nat.zero_le _) hk
  have hdata : DataOK ys := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    rw [List.mem_range] at ht
    have hft : gFacD g lv θ t = ((selLv g lv (gKey g θ t)).length, selLv g lv (gKey g θ t),
        g.1.dims.getD ((gComp g θ).getD t (0, false, 0)).1 0) := rfl
    rw [hft]
    have hkey : (gKey g θ t).1 = ((gComp g θ).getD t (0, false, 0)).1 := rfl
    -- the selection is nonempty since the grade is
    have hsel_pos : 0 < (selLv g lv (gKey g θ t)).length := by
      have hmem : gFac g θ t ∈ gC' g θ := by
        rw [← gC'_getD ht]; exact getD_mem_of_lt (by rw [gC'_length]; exact ht) _
      have hz : gDn g lv θ (gFac g θ t).idx ≠ 0 := by
        intro h0
        have : compDim (gDn g lv θ) (gC' g θ) = 0 := by
          unfold compDim
          exact List.prod_eq_zero (List.mem_map.2 ⟨_, hmem, h0⟩)
        omega
      obtain ⟨hj, hk'⟩ := gIdx_spec (gKey_mem ht)
      rw [show (gFac g θ t).idx = gIdx g θ (gKey g θ t) from rfl, gDn_eq hj, hk'] at hz
      omega
    refine ⟨hsel_pos, ?_, fun a ha => ?_⟩
    · obtain ⟨a0, ha0⟩ := List.length_pos_iff_exists_mem.1 hsel_pos
      have := (mem_selLv.1 ha0).1
      rw [hkey] at this
      exact lt_of_le_of_lt (Nat.zero_le _) this
    · have := (mem_selLv.1 (selLv_getD_mem ha)).1
      rw [hkey] at this
      exact this
  rw [srcFold_spec hdata (by rw [← hpdo]; omega), ← hpdn, Nat.mod_eq_of_lt hk, zero_add, mul_one,
    ← hsrc]

/-- **The sources are in the grade.** -/
theorem kap_gsrc (hg : Pre g R) (ha : Adapted R g lv) (hθ : θ < g.1.D) {k : ℕ}
    (hk : k < compDim (gDn g lv θ) (gC' g θ)) : kapG g lv (gsrc g lv θ k) = θ := by
  have hci := (compIdx_spec (d := g.1.d) hθ).1
  have hlt := srcC_lt gSelLt (gCompRel hg hθ) hk
  have hle := offOf_add_le (d := g.1.d) hci
  have hs : gsrc g lv θ k < g.1.D := by
    rw [gsrc_eq hθ hk, goff_eq hθ]
    simp only [gci, gCs] at hlt hle ⊢
    exact lt_of_lt_of_le (by omega) hle
  rw [kapS_eq_iff (lfLt_of ha) hs hθ]
  rw [gsrc_eq hθ hk, goff_eq hθ]
  obtain ⟨h1, -⟩ := compIdx_offOf hci hlt
  refine ⟨h1, ?_⟩
  rw [← goff_eq hθ, Nat.add_sub_cancel_left,
    kapC_srcC gSelLt (gCompRel hg hθ) (gSelGrade hg ha hθ) hk, gTgt_eq hg hθ]

/-- **Every coordinate of label `θ` is a source.** -/
theorem gsrc_surj (hg : Pre g R) (ha : Adapted R g lv) (hθ : θ < g.1.D) {s : ℕ}
    (hs : s < g.1.D) (he : kapG g lv s = θ) :
    ∃ k < compDim (gDn g lv θ) (gC' g θ), gsrc g lv θ k = s := by
  rw [kapS_eq_iff (lfLt_of ha) hs hθ] at he
  obtain ⟨h1, h2⟩ := he
  obtain ⟨-, hs2, hs3⟩ := compIdx_spec (d := g.1.d) hs
  have ho : compOff g.1.d g.1.shape s = goff g θ := by
    show compOff g.1.d g.1.shape s = compOff g.1.d g.1.shape θ
    rw [compOff_eq_offOf hs, compOff_eq_offOf hθ, h1]
  rw [ho, h1] at hs3
  rw [ho] at hs2
  rw [← gTgt_eq hg hθ] at h2
  obtain ⟨k, hk, hke⟩ := srcC_surj (lfLt_of ha) (gCompRel hg hθ) (gSelGrade hg ha hθ)
    (by show s - goff g θ < compDim g.1.d (g.1.shape.getD _ []); omega) h2
  refine ⟨k, hk, ?_⟩
  rw [gsrc_eq hθ hk, hke]
  have h0 : compOff g.1.d g.1.shape θ ≤ s := by
    rw [show compOff g.1.d g.1.shape θ = goff g θ from rfl, ← ho]
    exact (compIdx_spec (d := g.1.d) hs).2.1
  show compOff g.1.d g.1.shape θ + (s - compOff g.1.d g.1.shape θ) = s
  omega

theorem gsrc_lt (hg : Pre g R) (hθ : θ < g.1.D) {k : ℕ}
    (hk : k < compDim (gDn g lv θ) (gC' g θ)) : gsrc g lv θ k < g.1.D := by
  have hk' : k < shapeDim (gDn g lv θ) [gC' g θ] := by simpa [shapeDim] using hk
  exact srcS_lt gSelLt (gShapeRel hg hθ) hk'

theorem gsrc_inj (hg : Pre g R) (hθ : θ < g.1.D) {k k' : ℕ}
    (hk : k < compDim (gDn g lv θ) (gC' g θ)) (hk' : k' < compDim (gDn g lv θ) (gC' g θ))
    (he : gsrc g lv θ k = gsrc g lv θ k') : k = k' := by
  have h1 : k < shapeDim (gDn g lv θ) [gC' g θ] := by simpa [shapeDim] using hk
  have h2 : k' < shapeDim (gDn g lv θ) [gC' g θ] := by simpa [shapeDim] using hk'
  exact srcS_inj gSelLt gSelInj (gShapeRel hg hθ) h1 h2 he

end GroupIso.Deg2.R1
