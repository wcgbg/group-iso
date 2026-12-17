import GroupIso.Deg2.R1.GradeAux
import GroupIso.Deg2.Alg3.Child1

/-!
# The call of the single grade

`rewrite:step-flag` (step R1(b) of `rewrite:common-algorithm`) with `transport:current-filtration`
(`transport:from-factor-flags-filtration-z-q`). If `Q` lies in the single grade `θ` (`GradeHyp`), the call of the grade
`gradeCall g lv θ r` satisfies the invariants (`grade_pre`), has the same group and transporter
(`grade_tr`) and the same `m` (`grade_mOf`), `b' ≤ b` and `v' ≤ v`, and its active factors are
irreducible: `FlagSingle` (`gradeCall_ok'`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg

variable {R : RootPar} {g : CallSt} {lv : List (List ℕ)} {θ : ℕ}

theorem gDims_sum (r : ℕ) : (gradeCall g lv θ r).1.dims.sum =
    ∑ j ∈ Finset.range (nmod (gradeCall g lv θ r)), (gradeCall g lv θ r).1.d j := by
  rw [Finset.sum_range (fun j => (gradeCall g lv θ r).1.d j)]
  unfold nmod QTMTInst.d
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  simp

theorem grade_dims_le (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ)
    (hm : 1 ≤ mOf g) : (gDims g lv θ).sum ≤ vOf g + R.r * auxDim g := by
  have h1 := dims_sum_le (grade_bookOK (lv := lv) hg hθ.lt)
  have hv := grade_vOf_le (lv := lv) (r := R.r) hg hθ.lt
  have hax := grade_auxDim_le (r := R.r) hg ha hθ hm
  have : R.r * auxDim (gradeCall g lv θ R.r) ≤ R.r * auxDim g := Nat.mul_le_mul_left _ hax
  rw [show (gDims g lv θ).sum = (gradeCall g lv θ R.r).1.dims.sum from rfl, gDims_sum R.r]
  omega

theorem grade_budget (hB : R.Bounds) (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ)
    (hm : 1 ≤ mOf g) (hr : 1 ≤ R.r) : R.p ^ (gDims g lv θ).sum ≤ g.1.budget := by
  have h1 := grade_dims_le hg ha hθ hm
  have h2 := hg.dimBudget
  have hk := hB.one_le_kap
  have h3 : vOf g + R.r * auxDim g ≤ R.r * R.kap * R.d := by
    have : vOf g ≤ R.kap * vOf g := Nat.le_mul_of_pos_left _ hk
    have h4 : vOf g + R.r * auxDim g ≤ R.r * (R.kap * vOf g + auxDim g) := by
      have : vOf g ≤ R.r * vOf g := Nat.le_mul_of_pos_left _ hr
      nlinarith
    calc vOf g + R.r * auxDim g ≤ R.r * (R.kap * vOf g + auxDim g) := h4
      _ ≤ R.r * (R.kap * R.d) := Nat.mul_le_mul_left _ (by omega)
      _ = R.r * R.kap * R.d := by ring
  rw [hg.budget]
  exact (Nat.pow_le_pow_right (by have := hB.two_le_p; omega) (h1.trans h3)).trans hB.pd_fb

/-! ### Validity -/

section Valid

variable (hB : R.Bounds) (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ)
  (hm : 1 ≤ mOf g) (hr : 1 ≤ R.r)

include hB hg ha hθ hm hr

theorem grade_projHyp' :
    ProjHyp (gcOf g lv θ).1 R.p R.r (gDims g lv θ) (gReps g lv θ) (gShape g θ) (gSrc g lv θ) :=
  grade_projHyp hg ha hθ (grade_budget hB hg ha hθ hm hr)

theorem gInst0_valid : (gInst0 g lv θ).ValidOver (decFp R.p) R.r :=
  have : Fact R.p.Prime := ⟨hg.prime⟩
  projInst_valid (grade_projHyp' hB hg ha hθ hm hr) (gc_ok hg ha hθ).1.valid
    (gc_ok hg ha hθ).1.field

theorem gInst0_xlen : (gInst0 g lv θ).x.length = (gInst0 g lv θ).D :=
  ((gInst0_valid hB hg ha hθ hm hr).vecs_wf _ (by simp)).1

theorem gInst_spans :
    (gInst g lv θ).Nsp (decFp R.p) = (gInst0 g lv θ).Nsp (decFp R.p) ∧
      (gInst g lv θ).Psp (decFp R.p) = (gInst0 g lv θ).Psp (decFp R.p) := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hp : g.1.field.p = R.p := by rw [hg.field]; rfl
  have hx := gInst0_xlen hB hg ha hθ hm hr
  constructor
  · show spanVecs (decFp R.p) (gInst0 g lv θ).D
      (FpLA.spanBasis g.1.field.p (gInst0 g lv θ).x.length (gInst0 g lv θ).N) = _
    rw [hp, hx, FpLA.spanBasis_span]; rfl
  · show spanVecs (decFp R.p) (gInst0 g lv θ).D
      (FpLA.spanBasis g.1.field.p (gInst0 g lv θ).x.length (gInst0 g lv θ).P) = _
    rw [hp, hx, FpLA.spanBasis_span]; rfl

theorem gInst_valid : (gInst g lv θ).ValidOver (decFp R.p) R.r := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hp : g.1.field.p = R.p := by rw [hg.field]; rfl
  have hvJ := gInst0_valid hB hg ha hθ hm hr
  have hx := gInst0_xlen hB hg ha hθ hm hr
  have hJf : (gInst0 g lv θ).field = FieldPres.prime R.p := hg.field
  have hdeg : (gInst0 g lv θ).field.deg = 1 := by rw [hJf]; rfl
  have hJp : (gInst0 g lv θ).field.p = R.p := by rw [hJf]; rfl
  refine validOver_basis hvJ (gInst_spans hB hg ha hθ hm hr).1 (gInst_spans hB hg ha hθ hm hr).2
    ?_ ?_
  · intro v hv
    show WellFormedVec (gInst0 g lv θ).field.p (gInst0 g lv θ).field.deg (gInst0 g lv θ).D v
    rw [hdeg, hJp]
    have hv' : v ∈ FpLA.spanBasis R.p (gInst0 g lv θ).D (gInst0 g lv θ).N := by
      rw [← hp, ← hx]; exact hv
    exact FpLA.spanBasis_wellFormed _ _ v hv'
  · intro v hv
    show WellFormedVec (gInst0 g lv θ).field.p (gInst0 g lv θ).field.deg (gInst0 g lv θ).D v
    rw [hdeg, hJp]
    have hv' : v ∈ FpLA.spanBasis R.p (gInst0 g lv θ).D (gInst0 g lv θ).P := by
      rw [← hp, ← hx]; exact hv
    exact FpLA.spanBasis_wellFormed _ _ v hv'

end Valid

/-! ### The invariants -/

theorem gradeCall_fst (r : ℕ) : (gradeCall g lv θ r).1 = gInst g lv θ := rfl

theorem grade_nmod_le (hB : R.Bounds) (hg : Pre g R) (ha : Adapted R g lv)
    (hθ : GradeHyp R g lv θ) (hm : 1 ≤ mOf g) :
    nmod (gradeCall g lv θ R.r) ≤ R.L + R.r * R.kap * R.d := by
  have h1 := grade_dims_le hg ha hθ hm
  have hpos : nmod (gradeCall g lv θ R.r) ≤ (gDims g lv θ).sum := by
    rw [show (gDims g lv θ).sum = (gradeCall g lv θ R.r).1.dims.sum from rfl, gDims_sum R.r]
    calc nmod (gradeCall g lv θ R.r) = ∑ _j ∈ Finset.range (nmod (gradeCall g lv θ R.r)), 1 := by
          simp
      _ ≤ _ := Finset.sum_le_sum fun j hj => gDn_pos hg ha hθ hm
          (by rw [← grade_nmod (r := R.r)]; exact Finset.mem_range.1 hj)
  have hk := hB.one_le_kap
  have hvd := vOf_le_d hg hk
  have had := auxDim_le hg
  have hdL := lp_d_le_L hB
  have h3 : R.r * auxDim g ≤ R.r * (R.kap * R.d) := Nat.mul_le_mul_left _ had
  rw [Nat.mul_assoc]
  omega

/-- **The call of the grade satisfies the invariants.** -/
theorem grade_pre (hB : R.Bounds) (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ)
    (hm : 1 ≤ mOf g) (hr : 1 ≤ R.r) : Pre (gradeCall g lv θ R.r) R := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hp : g.1.field.p = R.p := by rw [hg.field]; rfl
  have hx := gInst0_xlen hB hg ha hθ hm hr
  have hv := grade_vOf_le (lv := lv) (r := R.r) hg hθ.lt
  have hax := grade_auxDim_le (r := R.r) hg ha hθ hm
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hg.size
  have hL : 2 ≤ R.L := le_trans hB.two_le_p hB.p_le
  refine ⟨hg.prime, hg.field, hg.m_eq, hg.budget, gInst_valid hB hg ha hθ hm hr,
    grade_bookOK hg hθ.lt, grade_auxOK hg ha hθ hm, ?_, grade_hered hg ha hθ, ⟨s1, ?_, ?_,
      grade_nmod_le hB hg ha hθ hm, ?_, ?_, ?_, ?_⟩, ?_, hg.d_eq⟩
  · have h1 := hg.dimBudget
    have h2 : R.kap * vOf (gradeCall g lv θ R.r) ≤ R.kap * vOf g := Nat.mul_le_mul_left _ hv
    omega
  · show (((gcOf g lv θ).1.c).map _).length ≤ _
    rw [List.length_map]
    show (g.1.c.map _).length ≤ _
    rw [List.length_map]; exact s2
  · show [gC' g θ].length ≤ _
    simp only [List.length_singleton]; omega
  · intro c hc f hf
    rw [grade_shape, List.mem_singleton] at hc
    subst hc
    simp only [gC', List.mem_map, List.mem_range] at hf
    obtain ⟨t, ht, rfl⟩ := hf
    show ((gComp g θ).getD t (0, false, 0)).2.2 ≤ R.L
    rw [gComp_getD hg hθ.lt]
    exact s5 _ (getD_mem_of_lt (compIdx_spec hθ.lt).1 []) _
      (getD_mem_of_lt (lt_of_lt_of_eq ht (gLen_eq hg hθ.lt)) _)
  · show (FpLA.spanBasis g.1.field.p (gInst0 g lv θ).x.length (gInst0 g lv θ).N).length ≤ _
    rw [hp, hx]
    exact (lp_spanBasis_length_le _ _ _).trans (Nat.le_add_right _ _)
  · show (FpLA.spanBasis g.1.field.p (gInst0 g lv θ).x.length (gInst0 g lv θ).P).length ≤ _
    rw [hp, hx]
    exact (lp_spanBasis_length_le _ _ _).trans (Nat.le_add_right _ _)
  · intro x hx'
    obtain ⟨key, hkey, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hkey
    have hμ := gOm_lt hg hθ.lt hj
    have hpl : gOm g θ j < g.2.2.2.1.length := by rw [hg.book.parent_len]; exact hμ
    have := s8 _ (getD_mem_of_lt hpl 0)
    unfold gOm at this
    rw [List.getD_eq_getElem _ _ hj] at this
    exact this
  · show bnumC R.r (gInst g lv θ, gBook0 g θ) = bDef (gradeCall g lv θ R.r) R.r
    rw [bnumC_eq]
    rfl

/-! ### The transporter and the dimension -/

/-- The projection of the grade. -/
abbrev prG (R : RootPar) (g : CallSt) (lv : List (List ℕ)) (θ : ℕ) :
    (Fin g.1.D → ZMod R.p) →ₗ[ZMod R.p] (Fin (gInst0 g lv θ).D → ZMod R.p) :=
  prL g.1.D (gInst0 g lv θ).D (gSrc g lv θ)

/-- **The projection is injective on `N'/P'`** (`transport:r3-selected-summands-exact-fibers`): an element of
`N ∩ Z_{θ+1}` with no coordinate in the grade lies in `N ∩ Z_θ ≤ P`. -/
theorem grade_inj (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ) :
    ∀ n ∈ (gcOf g lv θ).1.Nsp (decFp R.p), prG R g lv θ n ∈ ((gcOf g lv θ).1.Psp (decFp R.p)).map
      (prG R g lv θ) → n ∈ (gcOf g lv θ).1.Psp (decFp R.p) := by
  have hθD := hθ.lt
  obtain ⟨-, -, -, hN, hP, -, -⟩ := gc_ok hg ha hθ
  rw [hN, hP]
  rintro (n : Fin g.1.D → ZMod R.p) ⟨hnN, hnZ⟩ ⟨q, ⟨hqP, hqZ⟩, hpq⟩
  have hw : n - q ∈ kerSub R.p g.1.D (outOf (kaps g lv) θ) := by
    rw [mem_Z hg ha]
    intro s hs
    have hZ := (mem_Z hg ha).1 (Submodule.sub_mem _ hnZ hqZ)
    rcases Nat.lt_or_ge θ (kapG g lv s) with h | h
    · exact hZ s h
    · have he : kapG g lv s = θ := le_antisymm h hs
      obtain ⟨k, hk, hks⟩ := gsrc_surj hg ha hθD s.2 he
      have hk' : k < (gInst0 g lv θ).D := by rw [gInst0_D]; exact hk
      have := congrFun hpq ⟨k, hk'⟩
      rw [prL_apply, prL_apply, gSrc_eq hg hθD, getD_map_lt _ _ _ (by simpa using hk),
        List.getElem_range, hks] at this
      have hsub : (n - q) s = vv n s - vv q s := by simp [vv]
      rw [hsub, this, sub_self]
  have hwP : n - q ∈ g.1.Psp (decFp R.p) :=
    hθ.low ⟨Submodule.sub_mem _ hnN (hg.valid.P_le_N hqP), hw⟩
  have e : n = (n - q) + q := by abel
  rw [e]
  exact ⟨Submodule.add_mem _ hwP hqP, Submodule.add_mem _ (Submodule.sub_mem _ hnZ hqZ) hqZ⟩

/-- **The transporter of the grade** is that of the call. -/
theorem grade_tr (hB : R.Bounds) (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ)
    (hm : 1 ≤ mOf g) (hr : 1 ≤ R.r) : tr (gradeCall g lv θ R.r) R.m = tr g R.m := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hpre := grade_pre hB hg ha hθ hm hr
  have hJ := grade_projHyp' hB hg ha hθ hm hr
  have hspans := gInst_spans hB hg ha hθ hm hr
  have hinj := grade_inj hg ha hθ
  obtain ⟨hgc, -, hgctr, -⟩ := gc_ok hg ha hθ
  rw [← hgctr]
  have hv := hgc.valid
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := g
  have hfield := hg.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm' := hg.m_eq
  dsimp only at hm'
  subst hm'
  obtain ⟨ρ, ch, hρ, hch⟩ := exists_pair hgc
  obtain ⟨ρ', ch', hρ', hch', hsub, heq⟩ := projInst_trans hJ hv hρ hch
  have htr := tr_eq_trans hgc hρ hch
  have hch'' : (instM (gradeCall (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y,
      bud⟩, bk) lv θ R.r) R.m).CocycleOK (decFp (pOf (gradeCall (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims,
      reps, shape, P, N, c, x, y, bud⟩, bk) lv θ R.r))) ρ' ch' := by
    obtain ⟨h1, h2, h3⟩ := hch'
    refine ⟨fun g' => ?_, fun g' h' => ?_, fun j hj σ hσ => ?_⟩
    · show ch' g' ∈ (gInst _ lv θ).Nsp (decFp R.p)
      rw [hspans.1]; exact h1 g'
    · show _ ∈ (gInst _ lv θ).Psp (decFp R.p)
      rw [hspans.2]; exact h2 g' h'
    · show _ ∈ (gInst _ lv θ).Psp (decFp R.p)
      rw [hspans.2]; exact h3 j hj σ hσ
  have htr' := tr_eq_trans hpre (ρ := ρ') (ch := ch') hρ' hch''
  have hTr : (instM (gradeCall (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y,
      bud⟩, bk) lv θ R.r) R.m).Trans (decFp (pOf (gradeCall (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims,
      reps, shape, P, N, c, x, y, bud⟩, bk) lv θ R.r))) ρ' ch' =
      (gInst0 (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) lv θ).Trans
        (decFp R.p) ρ' ch' := by
    ext σ
    simp only [QTMTInst.Trans, Set.mem_ofPred_eq]
    refine exists_congr fun h' => and_congr_right fun _ => ?_
    show _ ∈ (gInst _ lv θ).Psp (decFp R.p) ↔ _
    rw [hspans.2]
    rfl
  rw [htr'.trans hTr, htr]
  exact Set.Subset.antisymm (heq hinj) hsub

/-- **The dimension of the grade** is that of the call. -/
theorem grade_mOf (hB : R.Bounds) (hg : Pre g R) (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ)
    (hm : 1 ≤ mOf g) (hr : 1 ≤ R.r) : mOf (gradeCall g lv θ R.r) = mOf g := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hpre := grade_pre hB hg ha hθ hm hr
  have hJ := grade_projHyp' hB hg ha hθ hm hr
  have hspans := gInst_spans hB hg ha hθ hm hr
  have hinj := grade_inj hg ha hθ
  obtain ⟨-, -, -, hN, hP, -, -⟩ := gc_ok hg ha hθ
  set Z := kerSub R.p g.1.D (outOf (kaps g lv) (θ + 1)) with hZ
  have e0 : (gInst0 g lv θ).Nsp (decFp R.p) = ((gcOf g lv θ).1.Nsp (decFp R.p)).map
      (prG R g lv θ) := projInst_N hJ
  have e0' : (gInst0 g lv θ).Psp (decFp R.p) = ((gcOf g lv θ).1.Psp (decFp R.p)).map
      (prG R g lv θ) := projInst_P hJ
  have e1 : (gInst g lv θ).Nsp (decFp R.p) =
      (g.1.Nsp (decFp R.p) ⊓ Z).map (prG R g lv θ) :=
    hspans.1.trans (e0.trans (congrArg (fun S : Submodule (ZMod R.p) (Fin g.1.D → ZMod R.p) =>
      S.map (prG R g lv θ)) hN))
  have e2 : (gInst g lv θ).Psp (decFp R.p) =
      (g.1.Psp (decFp R.p) ⊓ Z).map (prG R g lv θ) :=
    hspans.2.trans (e0'.trans (congrArg (fun S : Submodule (ZMod R.p) (Fin g.1.D → ZMod R.p) =>
      S.map (prG R g lv θ)) hP))
  have hker : (g.1.Nsp (decFp R.p) ⊓ Z) ⊓ LinearMap.ker (prG R g lv θ) =
      (g.1.Psp (decFp R.p) ⊓ Z) ⊓ LinearMap.ker (prG R g lv θ) := by
    refine le_antisymm (fun n ⟨hn, hk⟩ => ⟨?_, hk⟩) (inf_le_inf_right _ (inf_le_inf_right _
      hg.valid.P_le_N))
    have hn' : n ∈ (gcOf g lv θ).1.Nsp (decFp R.p) := by rw [hN]; exact hn
    have := hinj n hn' ⟨0, by rw [hP]; exact Submodule.zero_mem _, by
      rw [map_zero]; exact (LinearMap.mem_ker.1 hk).symm⟩
    rw [hP] at this
    exact this
  have h1 := rn_map (prG R g lv θ) (g.1.Nsp (decFp R.p) ⊓ Z)
  have h2 := rn_map (prG R g lv θ) (g.1.Psp (decFp R.p) ⊓ Z)
  rw [hker] at h1
  -- `(N ∩ Z) + P = N` and `(N ∩ Z) ∩ P = P ∩ Z`
  have hsup : g.1.Nsp (decFp R.p) ⊓ Z ⊔ g.1.Psp (decFp R.p) = g.1.Nsp (decFp R.p) := by
    refine le_antisymm (sup_le inf_le_left hg.valid.P_le_N) fun n hn => ?_
    obtain ⟨z, hz, q, hq, rfl⟩ := Submodule.mem_sup.1 (hθ.cov hn)
    have hzN : z ∈ g.1.Nsp (decFp R.p) := by
      have : z = (z + q) - q := by abel
      rw [this]; exact Submodule.sub_mem _ hn (hg.valid.P_le_N hq)
    exact Submodule.add_mem_sup ⟨hzN, hz⟩ hq
  have hinf : g.1.Nsp (decFp R.p) ⊓ Z ⊓ g.1.Psp (decFp R.p) = g.1.Psp (decFp R.p) ⊓ Z := by
    rw [inf_right_comm, inf_eq_right.2 hg.valid.P_le_N]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (g.1.Nsp (decFp R.p) ⊓ Z)
    (g.1.Psp (decFp R.p))
  rw [hsup, hinf] at h3
  have hm1 : mOf (gradeCall g lv θ R.r) = Module.finrank (ZMod R.p) ((g.1.Nsp (decFp R.p) ⊓ Z).map
      (prG R g lv θ)) - Module.finrank (ZMod R.p) ((g.1.Psp (decFp R.p) ⊓ Z).map (prG R g lv θ)) := by
    rw [mOf_eq hpre, gradeCall_fst, e1, e2]
    rfl
  have hle : Module.finrank (ZMod R.p) ↥(g.1.Psp (decFp R.p) ⊓ Z) ≤
      Module.finrank (ZMod R.p) ↥(g.1.Nsp (decFp R.p) ⊓ Z) :=
    Submodule.finrank_mono (inf_le_inf_right _ hg.valid.P_le_N)
  rw [hm1, mOf_eq hg]
  omega

/-- **The call of the single grade** (`FlagSingle`). -/
theorem gradeCall_ok' (hB : R.Bounds) (hg : Pre g R) (ha : Adapted R g lv)
    (hθ : GradeHyp R g lv θ) (hm : 1 ≤ mOf g) (hr : 1 ≤ R.r) :
    FlagSingle R g (gradeCall g lv θ R.r) :=
  ⟨grade_pre hB hg ha hθ hm hr, rfl, grade_tr hB hg ha hθ hm hr, grade_mOf hB hg ha hθ hm hr,
    by rw [(grade_pre hB hg ha hθ hm hr).bnum_eq, hg.bnum_eq]; exact grade_bDef_le hg hθ.lt R.r,
    grade_vOf_le hg hθ.lt, grade_irred hg ha hθ.lt⟩

end GroupIso.Deg2.R1
