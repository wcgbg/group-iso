import GroupIso.Deg2.R1.GradeRep

/-!
# The instance of the grade

`rewrite:step-flag` (step R1(b): "express `Q` in its single nonzero tensor grade") and
`transport:current-filtration` (`transport:from-factor-flags-filtration-z-q`). The call is first restricted to
`Z_{θ+1}` (`gcOf`, `corrCall` of `Deg2/Alg3/ChildCorr.lean`: `N' = N ∩ Z_{θ+1}`,
`P' = P ∩ Z_{θ+1}`, the points moved into `Z_{θ+1}` modulo `P`), then presented on the
coordinates of the grade `θ` (`projInst`). The selection is equivariant on `Z_{θ+1}`
(`grade_projHyp`), and injective on `N'/P'` because `N ∩ Z_θ ≤ P` (`grade_inj`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg

variable {R : RootPar} {g : CallSt} {lv : List (List ℕ)} {θ : ℕ}

/-- The restriction of the call to `Z_{θ+1}`. -/
abbrev gcOf (g : CallSt) (lv : List (List ℕ)) (θ : ℕ) : CallSt := corrCall g (gOut g lv θ)

/-- **The restriction to `Z_{θ+1}`**: a call with the same group and transporter, with
`N' = N ∩ Z_{θ+1}` and `P' = P ∩ Z_{θ+1}`. -/
theorem gc_ok (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ) :
    Pre (gcOf g lv θ) R ∧ (∀ m, grp (gcOf g lv θ) m = grp g m) ∧
      tr (gcOf g lv θ) R.m = tr g R.m ∧
      (gcOf g lv θ).1.Nsp (decFp R.p) =
        g.1.Nsp (decFp R.p) ⊓ kerSub R.p g.1.D (outOf (kaps g lv) (θ + 1)) ∧
      (gcOf g lv θ).1.Psp (decFp R.p) =
        g.1.Psp (decFp R.p) ⊓ kerSub R.p g.1.D (outOf (kaps g lv) (θ + 1)) ∧
      bnum (gcOf g lv θ) = bnum g ∧ vOf (gcOf g lv θ) = vOf g :=
  corrCall_ok hg (outOf_lt hg (θ + 1)) (Z_inv hg ha (θ + 1)) hθ.cov

theorem gSrc_lt (hg : Pre g R) (hθ : θ < g.1.D) : ∀ s ∈ gSrc g lv θ, s < g.1.D := by
  intro s hs
  rw [gSrc_eq hg hθ] at hs
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
  exact gsrc_lt hg hθ (List.mem_range.1 hk)

theorem gInst0_D : (gInst0 g lv θ).D = compDim (gDn g lv θ) (gC' g θ) := by
  show shapeDim (gDn g lv θ) [gC' g θ] = _
  simp [shapeDim]

theorem gSrc_length (hg : Pre g R) (hθ : θ < g.1.D) :
    (gSrc g lv θ).length = compDim (gDn g lv θ) (gC' g θ) := by
  rw [gSrc_eq hg hθ, List.length_map, List.length_range]

/-- **The representations of the grade are those of its instance.** -/
theorem grade_repOK (hg : Pre g R) (ha : Adapted R g lv) (hθD : θ < g.1.D)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod R.p)}
    (hρ' : g.1.RepOK (decFp R.p) ρ) :
    (gInst0 g lv θ).RepOK (decFp R.p) (gRep (θ := θ) ha hρ') := by
  intro j hj s hs σ hσ
  have hj' : j < (gMods g θ).length := by simpa [gInst0, projInst, gDims] using hj
  have hm : (gMods g θ).getD j (0, 0) ∈ gMods g θ := getD_mem_of_lt hj' _
  obtain ⟨t, ht, hte⟩ := mem_gMods.1 hm
  have hμ : gOm g θ j < g.1.dims.length := by
    unfold gOm
    rw [← hte, gKey_eq hg hθD]
    exact hg.valid.factors _ (getD_mem_of_lt (compIdx_spec hθD).1 [])
      ((gCs g θ).getD t fac0) (getD_mem_of_lt (by rw [← gLen_eq hg hθD]; exact ht) _)
  have h1 := hρ' (gOm g θ j) hμ s hs σ hσ
  have hs' : s < g.1.reps.length := by rw [hg.valid.reps_len]; exact hs
  have hs'' : s < (gReps g lv θ).length := by
    rw [gReps, List.length_map]; exact hs'
  have h1' := h1.trans (getD_map_lt _ _ _ hs')
  refine (congrArg (fun M => compF M (gDn g lv θ j) (gSel g lv θ j)) h1').trans ?_
  have hval : ((gReps g lv θ).map fun r =>
      decMat (decFp R.p) (gDn g lv θ j) (gDn g lv θ j) (r.getD j [])).getD s 1 =
      decMat (decFp R.p) (gDn g lv θ j) (gDn g lv θ j)
        (compressM (g.1.reps[s].getD (gOm g θ j) []) (selLv g lv ((gMods g θ).getD j (0, 0)))) := by
    rw [getD_map_lt _ _ _ hs'']
    simp only [gReps, List.getElem_map]
    rw [getD_map_lt _ _ _ hj', ← List.getD_eq_getElem _ (0, 0) hj']
    rfl
  refine Eq.trans ?_ hval.symm
  unfold gSel
  rw [gDn_eq hj']
  exact (decMat_compressM _ fun a ha' => (mem_selLv.1 ha').1).symm

/-- **The coordinate selection of the grade** satisfies `ProjHyp`. -/
theorem grade_projHyp (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ)
    (hbud : R.p ^ (gDims g lv θ).sum ≤ g.1.budget) :
    ProjHyp (gcOf g lv θ).1 R.p R.r (gDims g lv θ) (gReps g lv θ) (gShape g θ) (gSrc g lv θ) := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hθD := hθ.lt
  have hfp : g.1.field.p = R.p := by rw [hg.field]; rfl
  refine ⟨?_, gSrc_lt hg hθD, ?_, ?_, ?_, ?_, hbud, ?_⟩
  · show (gSrc g lv θ).length = (gInst0 g lv θ).D
    rw [gSrc_length hg hθD, gInst0_D]
  · show (g.1.reps.map _).length = g.1.gens.length
    rw [List.length_map]; exact hg.valid.reps_len
  · intro r hr
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hrl, hrw⟩ := hg.valid.reps_wf row hrow
    refine ⟨by simp [gDims], fun j hj => ?_⟩
    simp only [gDims, List.length_map] at hj
    have hm : (gMods g θ).getD j (0, 0) ∈ gMods g θ := getD_mem_of_lt hj _
    obtain ⟨t, ht, hte⟩ := mem_gMods.1 hm
    set key := (gMods g θ).getD j (0, 0) with hkey
    have hμ : key.1 < g.1.dims.length := by
      rw [← hte, gKey_eq hg hθD]
      have := hg.valid.factors _ (getD_mem_of_lt (compIdx_spec hθD).1 [])
        ((gCs g θ).getD t fac0) (getD_mem_of_lt (by rw [← gLen_eq hg hθD]; exact ht) _)
      exact this
    have hA := hrw key.1 hμ
    rw [hg.field] at hA
    have e1 : ((gMods g θ).map fun key => compressM (row.getD key.1 []) (selLv g lv key)).getD j [] =
        compressM (row.getD key.1 []) (selLv g lv key) := by
      rw [getD_map_lt _ _ _ hj, ← List.getD_eq_getElem _ (0, 0) hj]
    show WellFormedMat _ _ (gDn g lv θ j) (gDn g lv θ j) _
    rw [e1, gDn_eq hj, ← hkey]
    refine ⟨by simp [compressM], fun rr hrr => ?_⟩
    simp only [compressM, List.mem_map] at hrr
    obtain ⟨a, ha', rfl⟩ := hrr
    have had := (mem_selLv.1 ha').1
    have hrow' : (row.getD key.1 []).getD a [] ∈ row.getD key.1 [] :=
      getD_mem_of_lt (by rw [hA.1]; exact had) []
    obtain ⟨hl, he⟩ := hA.2 _ hrow'
    refine ⟨by simp, fun e he' => ?_⟩
    simp only [List.mem_map] at he'
    obtain ⟨b, hb, rfl⟩ := he'
    exact he _ (getD_mem_of_lt (by rw [hl]; exact (mem_selLv.1 hb).1) [])
  · intro c hc f hf
    rw [gShape_eq, List.mem_singleton] at hc
    subst hc
    simp only [gC', List.mem_map, List.mem_range] at hf
    obtain ⟨t, ht, rfl⟩ := hf
    simp only [gDims, List.length_map]
    exact (gIdx_spec (gKey_mem ht)).1
  · rw [degree_le_iff]
    intro c hc
    rw [gShape_eq, List.mem_singleton] at hc
    subst hc
    rw [gC'_length, gLen_eq hg hθD]
    exact (degree_le_iff _ _).1 hg.valid.degree _ (getD_mem_of_lt (compIdx_spec hθD).1 [])
  · intro ρ hρ
    have hρ' : g.1.RepOK (decFp R.p) ρ := hρ
    refine ⟨gRep (θ := θ) ha hρ', ?_, fun h z hz => ?_⟩
    · exact grade_repOK hg ha hθD hρ'
    · -- equivariance on `Z_{θ+1}`
      have hzN : z ∈ (gcOf g lv θ).1.Nsp (decFp R.p) := hz
      rw [(gc_ok hg ha hθ).2.2.2.1] at hzN
      have hzZ := (mem_Z hg ha).1 hzN.2
      have hsrc := gSrc_eq (lv := lv) hg hθD
      show prL (shapeDim g.1.d g.1.shape) (shapeDim (gDn g lv θ) [gC' g θ]) (gSrc g lv θ)
          ((shapeMat g.1.field.p g.1.d (fun i => ρ i h) g.1.shape).mulVec z) =
        (shapeMat g.1.field.p (gDn g lv θ) (fun j => gRep (θ := θ) ha hρ' j h)
          [gC' g θ]).mulVec (prL (shapeDim g.1.d g.1.shape)
            (shapeDim (gDn g lv θ) [gC' g θ]) (gSrc g lv θ) z)
      have hD' : shapeDim (gDn g lv θ) [gC' g θ] = compDim (gDn g lv θ) (gC' g θ) := by
        simp [shapeDim]
      have hsrc' : gSrc g lv θ =
          (List.range (shapeDim (gDn g lv θ) [gC' g θ])).map (gsrc g lv θ) := by
        rw [hsrc, hD']
      rw [hsrc', hfp]
      refine prL_mulVec (gsrc g lv θ) (fun k hk => gsrc_lt hg hθD (by rw [← hD']; exact hk))
        (fun k hk k' hk' he => gsrc_inj hg hθD (by rw [← hD']; exact hk) (by rw [← hD']; exact hk')
          he) _ _ (fun k hk k' hk' => ?_) z (fun k hk l hl hne => ?_)
      · exact mv_shapeMat_srcS gSelLt (facComp_gRep ha hρ' h) (gShapeRel hg hθD) hk hk'
      · have hL := left_ne_zero_of_mul hne
        have hzl := right_ne_zero_of_mul hne
        have h1 : kapG g lv (gsrc g lv θ k) ≤ kapG g lv l := by
          have := L_support hg ha hρ' h (a := gsrc g lv θ k) (b := l)
          unfold QTMTInst.L at this
          rw [hfp] at this
          exact this hL
        rw [kap_gsrc hg ha hθD (by rw [← hD']; exact hk)] at h1
        have h2 : kapG g lv l < θ + 1 := by
          by_contra hge
          push Not at hge
          exact hzl (by simp only [vv, dite_eq_left hl]; exact hzZ ⟨l, hl⟩ hge)
        exact (gsrc_surj hg ha hθD hl (by omega)).imp fun k' hk' =>
          ⟨by rw [hD']; exact hk'.1, hk'.2.symm⟩

end GroupIso.Deg2.R1
