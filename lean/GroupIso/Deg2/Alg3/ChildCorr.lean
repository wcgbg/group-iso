import GroupIso.Deg2.Alg3.ChildCorr1

/-!
# The children of step R3: restriction to `ker pr_A` and the fibre direction space

`rewrite:step-split`, `transport:r3-selected-summands-exact-fibers` (`transport:reset`): the computed spanning lists of
`span(vs) ∩ ker pr` (`kerCombos`), the moved points (`movedV`), the restriction of a call to
`ker pr` (`corrCall_ok`), and the basis of `(N ∩ ker pr_A) + P` (`faOf_spec`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

/-- The subspace `ker pr = {z : z_s = 0 for s ∈ sl}`. -/
abbrev kerSub (p D : ℕ) (sl : List ℕ) : Submodule (ZMod p) (Fin D → ZMod p) :=
  LinearMap.ker (prL (K := ZMod p) D sl.length sl)

section Spec

variable {p : ℕ} [Fact p.Prime] {D : ℕ} {sl : List ℕ}

/-- **`kerCombos` spans `span(vs) ∩ ker pr`**, with well-formed vectors, at most `|vs|` of
them. -/
theorem kerCombos_spec (hlt : ∀ s ∈ sl, s < D) (vs : List FVec) :
    spanVecs (decFp p) D (kerCombos p D sl vs) = spanVecs (decFp p) D vs ⊓ kerSub p D sl ∧
      (∀ v ∈ kerCombos p D sl vs, WellFormedVec p 1 D v) ∧
      (kerCombos p D sl vs).length ≤ vs.length := by
  have hk := FpLA.spanVecs_kernel_eq_ker (p := p) sl.length vs.length (colsAt sl vs)
  set K := FpLA.kernel p sl.length vs.length (colsAt sl vs)
  set M := ccMat p D vs
  set C := decMat (decFp p) sl.length vs.length (colsAt sl vs)
  have hmap : spanVecs (decFp p) D (kerCombos p D sl vs) =
      (spanVecs (decFp p) vs.length K).map M.mulVecLin := by
    unfold kerCombos spanVecs
    rw [Submodule.map_span]
    congr 1
    ext w
    simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨_, ⟨u, hu, rfl⟩, (cc_lincomb D vs u).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨_, ⟨u, hu, rfl⟩, cc_lincomb D vs u⟩
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · rw [hmap, hk, cc_span]
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_inf,
      LinearMap.mem_range]
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine ⟨⟨l, rfl⟩, ?_⟩
      rw [← cc_colsAt hlt]; exact hl
    · rintro ⟨⟨l, rfl⟩, h0⟩
      exact ⟨l, by rw [cc_colsAt hlt]; exact h0, rfl⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
    exact cc_lincomb_wf D vs u
  · rw [kerCombos, List.length_map]
    exact cc_length_le_of_li (FpLA.kernel_linearIndependent sl.length vs.length (colsAt sl vs))

/-- **The moved vector** lies in `ker pr` and differs from `v` by an element of `span(ps)`, when
`v ∈ ker pr + span(ps)`; it is well formed. -/
theorem movedV_spec (hlt : ∀ s ∈ sl, s < D) (ps : List FVec) (v : FVec) :
    WellFormedVec p 1 D (movedV p D sl ps v) ∧
      (decVec (decFp p) D v ∈ kerSub p D sl ⊔ spanVecs (decFp p) D ps →
        decVec (decFp p) D (movedV p D sl ps v) ∈ kerSub p D sl ∧
          decVec (decFp p) D (movedV p D sl ps v) - decVec (decFp p) D v ∈
            spanVecs (decFp p) D ps) := by
  refine ⟨FpA.wellFormed_vecAddP _ _ _, fun hv => ?_⟩
  set M := ccMat p D ps
  set C := decMat (decFp p) sl.length ps.length (colsAt sl ps)
  have hb : decVec (decFp p) sl.length (selV sl v) = prL D sl.length sl (decVec (decFp p) D v) :=
    decVec_selV _ rfl hlt v
  obtain ⟨w, hw, q, hq, hwq⟩ := Submodule.mem_sup.1 hv
  rw [cc_span] at hq
  obtain ⟨μ, rfl⟩ := hq
  have hsol : ∃ x : Fin ps.length → ZMod p, C.mulVec x = decVec (decFp p) sl.length (selV sl v) := by
    refine ⟨μ, ?_⟩
    rw [hb, cc_colsAt hlt, ← hwq, map_add, LinearMap.mem_ker.1 hw, zero_add]
    rfl
  obtain ⟨x0, hx0⟩ : ∃ x0, FpLA.solve p sl.length ps.length (colsAt sl ps) (selV sl v) = some x0 := by
    cases h : FpLA.solve p sl.length ps.length (colsAt sl ps) (selV sl v) with
    | none => exact absurd hsol ((FpLA.solve_eq_none_iff _ _ _ _).1 h)
    | some x0 => exact ⟨x0, rfl⟩
  have hC := (FpLA.solve_some hx0).1
  have hdec : decVec (decFp p) D (movedV p D sl ps v) =
      decVec (decFp p) D v - M.mulVec (decVec (decFp p) ps.length x0) := by
    rw [movedV, hx0, Option.getD_some, FpA.decVec_vecAddP, FpA.decVec_vecNegP, cc_lincomb]
    abel
  refine ⟨?_, ?_⟩
  · rw [LinearMap.mem_ker, hdec, map_sub, ← cc_colsAt hlt, hC, hb, sub_self]
  · rw [hdec, sub_sub_cancel_left, cc_span]
    exact Submodule.neg_mem _ ⟨_, rfl⟩

end Spec

variable {R : RootPar} {g f : CallSt} {i : ℕ} {A : List (ℕ × ℕ)} {sl : List ℕ}

/-- The transporter of a call whose instance is restricted by `withData` (`CorrHyp`). -/
theorem cc_tr_withData {P' N' c' : List FVec} {x' y' : FVec}
    {W : Submodule (ZMod R.p) (Fin g.1.D → ZMod R.p)} (hg : Pre g R)
    (hC : CorrHyp g.1 R.p W P' N' c' x' y') (hpre : Pre (withData g.1 P' N' c' x' y', g.2) R) :
    tr (withData g.1 P' N' c' x' y', g.2) R.m = tr g R.m := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  obtain ⟨⟨⟨p0, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := g
  have hfield := hg.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hg.m_eq
  dsimp only at hm
  subst hm
  have hv := hg.valid
  obtain ⟨ρ, ch, hρ, hch⟩ := exists_pair hg
  have hok := movedCh_ok hv hC hρ hch
  rw [tr_eq_trans hg hρ hch, tr_eq_trans hpre (ρ := ρ) hρ hok]
  exact withData_trans hv hC hρ hch

/-- **The restriction of a call to an invariant `ker pr`** with `N ≤ ker pr + P` satisfies the
invariants, with the same group, transporter, `b` and `v`, and `N' = N ∩ ker pr`,
`P' = P ∩ ker pr`. -/
theorem corrCall_ok (hg : Pre g R) (hlt : ∀ s ∈ sl, s < g.1.D)
    (hinv : ∀ ρ, g.1.RepOK (decFp R.p) ρ → ∀ h,
      (kerSub R.p g.1.D sl).map (Matrix.toLin' (g.1.L ρ h)) ≤ kerSub R.p g.1.D sl)
    (hcov : g.1.Nsp (decFp R.p) ≤ kerSub R.p g.1.D sl ⊔ g.1.Psp (decFp R.p)) :
    Pre (corrCall g sl) R ∧ (∀ m, grp (corrCall g sl) m = grp g m) ∧
      tr (corrCall g sl) R.m = tr g R.m ∧
      (corrCall g sl).1.Nsp (decFp R.p) = g.1.Nsp (decFp R.p) ⊓ kerSub R.p g.1.D sl ∧
      (corrCall g sl).1.Psp (decFp R.p) = g.1.Psp (decFp R.p) ⊓ kerSub R.p g.1.D sl ∧
      bnum (corrCall g sl) = bnum g ∧ vOf (corrCall g sl) = vOf g := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hp : g.1.field.p = R.p := by rw [hg.field]; rfl
  have hD : g.1.x.length = g.1.D := (hg.valid.vecs_wf g.1.x (by simp)).1
  have hv := hg.valid
  have hcN : ∀ j < g.1.gens.length,
      decVec (decFp R.p) g.1.D (g.1.c.getD j []) ∈ g.1.Nsp (decFp R.p) := by
    intro j hj
    obtain ⟨ρ, hρ⟩ := hv.rep
    obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    obtain ⟨σ, hσ⟩ := hv.perms _ (List.getElem_mem hj)
    have h1 := hch.2.2 j hj σ hσ
    have h2 := hch.1 ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩
    have e : decVec (decFp R.p) g.1.D (g.1.c.getD j []) =
        ch ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ -
          (ch ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ -
            decVec (decFp R.p) g.1.D (g.1.c.getD j [])) := by abel
    rw [e]
    exact Submodule.sub_mem _ h2 (hv.P_le_N h1)
  have hC : CorrHyp g.1 R.p (kerSub R.p g.1.D sl)
      (kerCombos g.1.field.p g.1.x.length sl g.1.P) (kerCombos g.1.field.p g.1.x.length sl g.1.N)
      (g.1.c.map (movedV g.1.field.p g.1.x.length sl g.1.P))
      (movedV g.1.field.p g.1.x.length sl g.1.P g.1.x)
      (movedV g.1.field.p g.1.x.length sl g.1.P g.1.y) := by
    rw [hp, hD]
    obtain ⟨hP1, hP2, -⟩ := kerCombos_spec (p := R.p) hlt g.1.P
    obtain ⟨hN1, hN2, -⟩ := kerCombos_spec (p := R.p) hlt g.1.N
    have hmv := fun v => movedV_spec (p := R.p) hlt g.1.P v
    refine ⟨hinv, hN1, hP1, hcov, (hmv _).2 (hcov hv.x_mem), (hmv _).2 (hcov hv.y_mem),
      fun j hj => ?_, fun v hv' => ?_⟩
    · by_cases hjc : j < g.1.c.length
      · rw [List.getD_eq_getElem _ _ (by simpa using hjc), List.getElem_map,
          ← List.getD_eq_getElem _ [] hjc]
        exact (hmv _).2 (hcov (hcN j hj))
      · rw [List.getD_eq_default _ _ (by simpa using hjc), List.getD_eq_default _ _ (by omega),
          FpA.decVec_nil, sub_self]
        exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with ((hv' | hv') | ⟨w, -, rfl⟩) | rfl | rfl
      · exact hP2 v hv'
      · exact hN2 v hv'
      · exact (hmv w).1
      · exact (hmv _).1
      · exact (hmv _).1
  have hvalid := withData_valid hv hC hg.field
  have hlenN : (kerCombos g.1.field.p g.1.x.length sl g.1.N).length ≤ g.1.N.length := by
    rw [hp, hD]; exact (kerCombos_spec (p := R.p) hlt g.1.N).2.2
  have hlenP : (kerCombos g.1.field.p g.1.x.length sl g.1.P).length ≤ g.1.P.length := by
    rw [hp, hD]; exact (kerCombos_spec (p := R.p) hlt g.1.P).2.2
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hg.size
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hg.book
  have s2' : (corrCall g sl).1.c.length ≤ R.L * R.L := by
    show (g.1.c.map _).length ≤ _
    rw [List.length_map]; exact s2
  have hpre : Pre (corrCall g sl) R :=
    ⟨hg.prime, hg.field, hg.m_eq, hg.budget, hvalid, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, hg.aux,
      hg.dimBudget, hg.hered, ⟨s1, s2', s3, s4, s5, hlenN.trans s6, hlenP.trans s7, s8⟩,
      hg.bnum_eq, hg.d_eq⟩
  refine ⟨hpre, fun m => rfl, cc_tr_withData hg hC hpre, ?_, ?_, rfl, rfl⟩
  · show spanVecs (decFp R.p) g.1.D (kerCombos g.1.field.p g.1.x.length sl g.1.N) = _
    rw [hp, hD]; exact (kerCombos_spec hlt _).1
  · show spanVecs (decFp R.p) g.1.D (kerCombos g.1.field.p g.1.x.length sl g.1.P) = _
    rw [hp, hD]; exact (kerCombos_spec hlt _).1

/-- **The basis of `(N ∩ ker pr_A) + P`.** -/
theorem faOf_spec (hf : Pre f R) :
    spanVecs (decFp R.p) f.1.D (faOf f i A) =
      f.1.Nsp (decFp R.p) ⊓ kerSub R.p f.1.D (srcAOf f i A) ⊔ f.1.Psp (decFp R.p) ∧
      (∀ v ∈ faOf f i A, WellFormedVec R.p 1 f.1.D v) ∧ (faOf f i A).length ≤ f.1.D := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  have hD : f.1.x.length = f.1.D := (hf.valid.vecs_wf f.1.x (by simp)).1
  have hlt : ∀ s ∈ srcAOf f i A, s < f.1.D := lblInst_srcLt hf
  unfold faOf nbOf
  rw [hp, hD]
  refine ⟨?_, FpLA.spanBasis_wellFormed _ _, cc_length_le_of_li
    (FpLA.spanBasis_linearIndependent _ _)⟩
  rw [FpLA.spanBasis_span, cc_spanVecs_append, (kerCombos_spec hlt _).1, FpLA.spanBasis_span]
  rfl

end GroupIso.Deg2.Alg3
