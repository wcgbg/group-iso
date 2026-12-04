import GroupIso.Deg2.R1.GradeDims

/-!
# The modules of the grade

`rewrite:step-flag` ("replace the active factors by the corresponding composition factors"),
`transport:factors-selected-summands-call` and `transport:structural-guarantees-recursive-data` (`transport:hereditary`). The representations of the call of the grade
are the diagonal blocks `gRep` (`grade_rep_eq`). Its active modules are composition factors, so
they are irreducible (`grade_irred`); its auxiliary modules are those of the call, with the same
blocks (`grade_auxOK`), and its joint auxiliary image is a quotient of that of the call
(`grade_hered`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg

/-- Irreducibility is a property of the entries. -/
theorem irr_congr {R : RootPar} {G : Type*} {n n' : ℕ} (hn : n = n')
    (M : G → Matrix (Fin n) (Fin n) (ZMod R.p)) (M' : G → Matrix (Fin n') (Fin n') (ZMod R.p))
    (h : ∀ x a b, mv (M x) a b = mv (M' x) a b) : IrrFam R M' → IrrFam R M := by
  subst hn
  have : M = M' := funext fun x => matrix_eq_of_mv (h x)
  subst this
  exact id

variable {R : RootPar} {g : CallSt} {lv : List (List ℕ)} {θ : ℕ} {r : ℕ}

/-- The representations of the grade, typed over its instance. -/
noncomputable def gRepI (ha : Adapted R g lv)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod R.p)}
    (hρ : g.1.RepOK (decFp R.p) ρ) (j : ℕ) :
    (gInst g lv θ).H →* Matrix (Fin ((gInst g lv θ).d j)) (Fin ((gInst g lv θ).d j)) (ZMod R.p) :=
  gRep ha hρ j

theorem grade_rep (hg : Pre g R) (ha : Adapted R g lv) (hθD : θ < g.1.D)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod R.p)}
    (hρ : g.1.RepOK (decFp R.p) ρ) : (gInst g lv θ).RepOK (decFp R.p) (gRepI (θ := θ) ha hρ) := by
  intro j hj s hs σ hσ
  exact grade_repOK hg ha hθD hρ j hj s hs σ hσ

/-- **The active modules of the grade are irreducible**: they are composition factors. -/
theorem grade_irred (hg : Pre g R) (ha : Adapted R g lv) (hθD : θ < g.1.D) :
    IrredActive (gradeCall g lv θ r) R := by
  intro ρ' hρ' j hj hk W hW
  rw [grade_nmod] at hj
  rw [grade_kind hj] at hk
  obtain ⟨ρ, hρ⟩ := hg.valid.rep
  have hρeq := rep_unique hρ' (grade_rep hg ha hθD hρ)
  subst hρeq
  have hirr := ha.irr ρ hρ (gOm g θ j) hk ((gMods g θ).getD j (0, 0)).2
  refine irr_congr (R := R) (gDn_eq hj) (fun h => gRep (θ := θ) ha hρ j h)
    (fun h => blk R g lv (gOm g θ j) ((gMods g θ).getD j (0, 0)).2 (ρ (gOm g θ j) h))
    (fun h a b => ?_) hirr W hW
  rw [gRep_apply]
  unfold blk
  have hlen : (selLv g lv (gOm g θ j, ((gMods g θ).getD j (0, 0)).2)).length =
      gDn g lv θ j := (gDn_eq hj).symm
  by_cases hab : a < gDn g lv θ j ∧ b < gDn g lv θ j
  · have ha' : a < (selLv g lv (gOm g θ j, ((gMods g θ).getD j (0, 0)).2)).length := by
      rw [hlen]; exact hab.1
    have hb' : b < (selLv g lv (gOm g θ j, ((gMods g θ).getD j (0, 0)).2)).length := by
      rw [hlen]; exact hab.2
    rw [mv_compF _ _ hab.1 hab.2]
    exact (mv_compF _ _ ha' hb').symm
  · have hab' : ¬ (a < (selLv g lv ((gMods g θ).getD j (0, 0))).length ∧
        b < (selLv g lv ((gMods g θ).getD j (0, 0))).length) := by
      rw [← gDn_eq hj]; exact hab
    unfold mv
    rw [dite_eq_right hab, dite_eq_right hab']

/-- **The auxiliary modules of the grade** are the auxiliary modules of the call. -/
theorem grade_auxOK (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ)
    (hm : 1 ≤ mOf g) : AuxOK (gradeCall g lv θ r) R := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  intro j hj hk
  rw [grade_nmod] at hj
  rw [grade_kind hj] at hk
  have hμ := gOm_lt hg hθ.lt hj
  obtain ⟨hsum, hpos, haux⟩ := hg.aux _ hμ hk
  obtain ⟨hdn, hsel⟩ := gAux hg ha hθ hm hj (by omega)
  rw [grade_blocks hj]
  refine ⟨by rw [grade_d, hdn, hsum], hpos, fun ρ' hρ' => ?_⟩
  obtain ⟨ρ, hρ⟩ := hg.valid.rep
  have hρeq := rep_unique hρ' (grade_rep hg ha hθ.lt hρ)
  subst hρeq
  set bs := blocksOf g (gOm g θ j) with hbs
  have hl : lpL bs (List.range bs.length) = List.range (g.1.d (gOm g θ j)) := by
    rw [lpL_range, hsum]
  have this := lp_aux_compress (p := R.p) (ρ (gOm g θ j)) (gRep (θ := θ) ha hρ j) hsum hpos
    (sb := List.range bs.length) (fun α hα => List.mem_range.1 hα) List.nodup_range
    (by rw [hl, List.length_range, hdn]) (fun h a b => ?_)
    (fun h α hα => ?_) (fun α hα => (haux ρ hρ).2 α hα)
  · rw [lpBs_range] at this
    exact this
  · rw [hl, List.getD_eq_getElem _ _ (by rw [List.length_range, ← hdn]; exact a.2),
      List.getD_eq_getElem _ _ (by rw [List.length_range, ← hdn]; exact b.2), List.getElem_range,
      List.getElem_range]
    show mv (ρ (gOm g θ j) h) (gSel g lv θ j a) (gSel g lv θ j b) = _
    rw [hsel a a.2, hsel b b.2]
  · obtain ⟨β, hβ, he⟩ := (haux ρ hρ).1 h α (List.mem_range.1 hα)
    exact ⟨β, List.mem_range.2 hβ, he⟩

/-- **`transport:hereditary` for the grade**: its joint auxiliary image is a quotient of that of
the call. -/
theorem grade_hered (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ) :
    ∀ ρ', (gradeCall g lv θ r).1.RepOK (decFp R.p) ρ' →
      GroupIso.Deg2.SecGood (GroupIso.Deg2.HeredGood R.weak R.p (R.p ^ (R.Cstar * R.d)))
        (auxImage (gradeCall g lv θ r) R ρ').range := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  intro ρ' hρ'
  obtain ⟨ρ, hρ⟩ := hg.valid.rep
  have hρeq := rep_unique hρ' (grade_rep hg ha hθ.lt hρ)
  subst hρeq
  refine GroupIso.Deg2.SecGood.of_ker_le (auxImage g R ρ) _ (fun h hh => ?_) (hg.hered ρ hρ)
  rw [MonoidHom.mem_ker] at hh
  refine MonoidHom.mem_ker.2 ?_
  funext j
  have hhj := congrFun hh
  simp only [auxImage, MonoidHom.pi_apply, Pi.one_apply] at hhj
  simp only [auxImage]
  erw [MonoidHom.pi_apply]
  split_ifs with hk
  · have hj : (j : ℕ) < (gMods g θ).length := by rw [← grade_nmod (r := r)]; exact j.2
    rw [grade_kind hj] at hk
    have hμ : gOm g θ j < nmod g := gOm_lt hg hθ.lt hj
    have h1 := hhj ⟨_, hμ⟩
    simp only [hk, ite_true] at h1
    have h2 : ρ (gOm g θ j) h = 1 := by
      have := congrArg Units.val h1
      simpa using this
    refine Units.ext ?_
    show compF (ρ (gOm g θ j) h) _ _ = 1
    rw [h2]
    exact compF_one (gSelLt j) fun a ha' b hb => gSelInj j a b ha' hb
  · rfl

end GroupIso.Deg2.R1
