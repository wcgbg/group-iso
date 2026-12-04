import GroupIso.Deg2.Alg3.LblPreAux

/-!
# The label projection of a call: the invariants of the child

`rewrite:step-evaluate`, `quadratic:flow` (the invariants of a call) and `transport:reset`. The child call state
`lblCall R.r g i S` of a label projection satisfies the invariants `Pre`, its `b` drops by at
least `b_i - |S|`, and its active dimension does not grow.
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

variable {R : RootPar} {g : CallSt} {i : ℕ} {S : List (ℕ × ℕ)}

/-- A basis has at most as many vectors as the dimension. -/
theorem lp_spanBasis_length_le (p n : ℕ) [Fact p.Prime] (vs : List FVec) :
    (FpLA.spanBasis p n vs).length ≤ n := by
  have := (FpLA.spanBasis_linearIndependent (p := p) n vs).fintype_card_le_finrank
  simpa using this

/-- The original dimension is at most the input length (`p^d ≤ L`). -/
theorem lp_d_le_L (hB : R.Bounds) : R.d ≤ R.L := by
  have h1 : R.d < 2 ^ R.d := Nat.lt_two_pow_self
  have h2 : 2 ^ R.d ≤ R.p ^ R.d := Nat.pow_le_pow_left hB.two_le_p _
  have := hB.pd_le
  omega

/-- **The child of a label projection satisfies the invariants.** -/
theorem lblCall_pre (hB : R.Bounds) (h : LblHyp R g i S) : Pre (lblCall R.r g i S) R := by
  have hf := h.pre
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hr1 : 1 ≤ R.r := by have := h.i_lt; omega
  have hJ := lblInst_projHyp hf h.stab (lp_budget (i := i) (S := S) hB hf hr1)
  have hvJ := projInst_valid hJ hf.valid hf.field
  have hfp : g.1.field.p = R.p := by rw [hf.field]; rfl
  have hxl : (lblInst g i S).x.length = (lblInst g i S).D :=
    (hvJ.vecs_wf _ (by simp only [List.mem_append, List.mem_cons]; exact Or.inr (Or.inl rfl))).1
  have hJf : (lblInst g i S).field = FieldPres.prime R.p := hf.field
  have hdeg : (lblInst g i S).field.deg = 1 := by rw [hJf]; rfl
  have hJp : (lblInst g i S).field.p = R.p := by rw [hJf]; rfl
  have hvalid : (lblInstB g i S).ValidOver (decFp R.p) R.r := by
    refine validOver_basis hvJ ?_ ?_ ?_ ?_
    · show spanVecs _ _ (FpLA.spanBasis g.1.field.p (lblInst g i S).x.length _) = _
      rw [hfp, hxl]; exact FpLA.spanBasis_span _ _
    · show spanVecs _ _ (FpLA.spanBasis g.1.field.p (lblInst g i S).x.length _) = _
      rw [hfp, hxl]; exact FpLA.spanBasis_span _ _
    · intro v hv
      show WellFormedVec (lblInst g i S).field.p (lblInst g i S).field.deg (lblInst g i S).D v
      rw [hdeg, hJp]
      have hv' : v ∈ FpLA.spanBasis R.p (lblInst g i S).D (lblInst g i S).N := by
        rw [← hfp, ← hxl]; exact hv
      exact FpLA.spanBasis_wellFormed _ _ v hv'
    · intro v hv
      show WellFormedVec (lblInst g i S).field.p (lblInst g i S).field.deg (lblInst g i S).D v
      rw [hdeg, hJp]
      have hv' : v ∈ FpLA.spanBasis R.p (lblInst g i S).D (lblInst g i S).P := by
        rw [← hfp, ← hxl]; exact hv
      exact FpLA.spanBasis_wellFormed _ _ v hv'
  have hNl : (lblInstB g i S).N.length ≤ (lblInstB g i S).D := by
    show (FpLA.spanBasis g.1.field.p (lblInst g i S).x.length _).length ≤ (lblInst g i S).D
    rw [hfp, hxl]; exact lp_spanBasis_length_le _ _ _
  have hPl : (lblInstB g i S).P.length ≤ (lblInstB g i S).D := by
    show (FpLA.spanBasis g.1.field.p (lblInst g i S).x.length _).length ≤ (lblInst g i S).D
    rw [hfp, hxl]; exact lp_spanBasis_length_le _ _ _
  have hk := hB.one_le_kap
  have hv := lp_vOf_le (r := R.r) (g := g) (i := i) (S := S)
  have ha := lp_auxDim_le (r := R.r) (i := i) (S := S) hf
  obtain ⟨-, hnm⟩ := lp_dims_sum_le (i := i) (S := S) hf
  have hvd := vOf_le_d hf hk
  have had := auxDim_le hf
  have hdL := lp_d_le_L hB
  refine ⟨hf.prime, hf.field, hf.m_eq, hf.budget, hvalid, lp_bookOK hf, lp_auxOK hf h.stab, ?_,
    lp_hered hf h.stab, ?_, ?_, hf.d_eq⟩
  · have h1 := hf.dimBudget
    have h2 : R.kap * vOf (lblCall R.r g i S) ≤ R.kap * vOf g := Nat.mul_le_mul_left _ hv
    omega
  · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hf.size
    refine ⟨s1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (g.1.c.map _).length ≤ _
      rw [List.length_map]; exact s2
    · rw [lp_shape_length]
      exact (List.length_filter_le _ _).trans (by simp [lenShape_eq, s3])
    · have h3 : R.r * auxDim g ≤ R.r * (R.kap * R.d) := Nat.mul_le_mul_left _ had
      calc nmod (lblCall R.r g i S) ≤ vOf g + R.r * auxDim g := hnm
        _ ≤ R.L + R.r * R.kap * R.d := by rw [Nat.mul_assoc]; omega
    · intro comp hc x hx
      rw [lp_shape] at hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      simp only [newComp, List.mem_map, List.mem_range] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      obtain ⟨hc1, -⟩ := lp_mem_K.1 hc0
      exact s5 _ (getD_mem_of_lt hc1 []) (facOf g c0 t) (getD_mem_of_lt ht _)
    · exact hNl.trans (Nat.le_add_right _ _)
    · exact hPl.trans (Nat.le_add_right _ _)
    · intro x hx
      obtain ⟨key, hkey, rfl⟩ := List.mem_map.1 hx
      have hμ := lp_key_lt hkey
      have hpl : key.1 < g.2.2.2.1.length := by rw [hf.book.parent_len]; exact hμ
      exact s8 _ (getD_mem_of_lt hpl 0)
  · show bnumC R.r (lblInstB g i S, lblBook0 g i S) = bDef (lblCall R.r g i S) R.r
    rw [bnumC_eq]
    rfl

theorem lp_bAt_card (f : CallSt) (j : ℕ) : bAt f j = (lblSet f j).card := by
  rw [← Stab.length_lbl f j, ← List.toFinset_card_of_nodup (Stab.lbl_nodup f j)]
  congr 1
  ext l
  rw [List.mem_toFinset, Stab.mem_lbl]

open Classical in
theorem lp_mem_lblSet (f : CallSt) (j : ℕ) (l : ℕ × ℕ) :
    l ∈ lblSet f j ↔ (l.1 < nmod f ∧ kindOf f l.1 = 1 ∧ usedAt f l.1 j ∧
      l.2 < (blocksOf f l.1).length) ∨ (botAt f j ∧ l = (nmod f, 0)) := by
  obtain ⟨μ, α⟩ := l
  unfold lblSet
  by_cases hb : botAt f j
  · simp only [hb, ite_true, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_range, Finset.mem_image, Finset.mem_singleton, Prod.mk.injEq, true_and]
    constructor
    · rintro (⟨ν, ⟨hν, hk, hu⟩, β, hβ, rfl, rfl⟩ | h)
      · exact Or.inl ⟨hν, hk, hu, hβ⟩
      · exact Or.inr h
    · rintro (⟨hν, hk, hu, hβ⟩ | h)
      · exact Or.inl ⟨μ, ⟨hν, hk, hu⟩, α, hβ, rfl, rfl⟩
      · exact Or.inr h
  · simp only [hb, ite_false, Finset.union_empty, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_range, Finset.mem_image, Prod.mk.injEq, false_and, or_false]
    constructor
    · rintro ⟨ν, ⟨hν, hk, hu⟩, β, hβ, rfl, rfl⟩
      exact ⟨hν, hk, hu, hβ⟩
    · rintro ⟨hν, hk, hu, hβ⟩
      exact ⟨μ, ⟨hν, hk, hu⟩, α, hβ, rfl, rfl⟩

theorem lp_memL_iff {S : List (ℕ × ℕ)} {l : ℕ × ℕ} : memL S l = true ↔ l ∈ S := by
  unfold memL
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, he⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    rwa [show l = y from Prod.ext he.1.symm he.2.symm]
  · intro hl
    exact ⟨l, hl, by simp⟩

theorem lpSb_length_le (key : ℕ × Bool) : (lpSb g S key).length ≤ (blocksOf g key.1).length := by
  unfold lpSb
  split_ifs
  · exact (List.length_filter_le _ _).trans (by simp [blocksT_eq])
  · simp

/-- Outside the divided position, the child has at most the labels of the parent. -/
theorem lp_bAt_le (hf : Pre g R) (j : ℕ) : bAt (lblCall R.r g i S) j ≤ bAt g j := by
  classical
  have hp := planOK_of_pre hf
  have hb := lp_bookOK (i := i) (S := S) hf
  rw [lp_bAt_card, lp_bAt_card]
  let φ : ℕ × ℕ → ℕ × ℕ := fun l =>
    if l.1 < nmod (lblCall R.r g i S) then ((lpKey g i S l.1).1, l.2) else (nmod g, 0)
  refine Finset.card_le_card_of_injOn φ (fun l hl => ?_) (fun l1 hl1 l2 hl2 he => ?_)
  · rw [Finset.mem_coe, lp_mem_lblSet] at hl
    rw [Finset.mem_coe, lp_mem_lblSet]
    rcases hl with ⟨hj, hk, hu, hα⟩ | ⟨hbot, rfl⟩
    · simp only [φ, ite_eq_left hj]
      rw [lp_nmod] at hj
      rw [lp_kind hj] at hk
      obtain ⟨c0, hc0, t, ht, he, hpos⟩ := (lp_usedAt hp hj).1 hu
      obtain ⟨hc1, -⟩ := lp_mem_K.1 hc0
      refine Or.inl ⟨lp_key_lt (getD_mods_mem hj), hk, ⟨c0, hc1, t, ht, by rw [← he], hpos⟩, ?_⟩
      rw [lp_blocks_eq hj] at hα
      simp only [lpBs, List.length_map] at hα
      exact hα.trans_le (lpSb_length_le _)
    · simp only [φ, lt_irrefl, ite_false]
      obtain ⟨c0, hc0, hcond⟩ := (lp_botAt hp).1 hbot
      exact Or.inr ⟨⟨c0, (lp_mem_K.1 hc0).1, hcond⟩, by simp⟩
  · rw [Finset.mem_coe, lp_mem_lblSet] at hl1 hl2
    rcases hl1 with ⟨hj1, hk1, hu1, -⟩ | ⟨-, rfl⟩ <;> rcases hl2 with ⟨hj2, hk2, hu2, -⟩ | ⟨-, rfl⟩
    · simp only [φ, ite_eq_left hj1, ite_eq_left hj2, Prod.mk.injEq] at he
      refine Prod.ext ?_ he.2
      have hj1' := hj1; have hj2' := hj2
      rw [lp_nmod] at hj1' hj2'
      exact hb.uniq _ hj1 _ hj2 hk1 hk2 (by rw [lp_parent hj1', lp_parent hj2', he.1]) j hu1 hu2
    · simp only [φ, ite_eq_left hj1, lt_irrefl, ite_false, Prod.mk.injEq] at he
      rw [lp_nmod] at hj1
      exact absurd he.1 (Nat.ne_of_lt (lp_key_lt (getD_mods_mem hj1)))
    · simp only [φ, ite_eq_left hj2, lt_irrefl, ite_false, Prod.mk.injEq] at he
      rw [lp_nmod] at hj2
      exact absurd he.1.symm (Nat.ne_of_lt (lp_key_lt (getD_mods_mem hj2)))
    · rfl

/-- In the divided position, the labels of the child are labels of `S`. -/
theorem lp_bAt_i_le (hf : Pre g R) (hnd : S.Nodup) : bAt (lblCall R.r g i S) i ≤ S.length := by
  classical
  have hp := planOK_of_pre hf
  have hb := lp_bookOK (i := i) (S := S) hf
  rw [lp_bAt_card, ← List.toFinset_card_of_nodup hnd]
  let φ : ℕ × ℕ → ℕ × ℕ := fun l =>
    if l.1 < nmod (lblCall R.r g i S) then
      ((lpKey g i S l.1).1, (lpSb g S (lpKey g i S l.1)).getD l.2 0) else (nmod g, 0)
  refine Finset.card_le_card_of_injOn φ (fun l hl => ?_) (fun l1 hl1 l2 hl2 he => ?_)
  · rw [Finset.mem_coe, lp_mem_lblSet] at hl
    rw [Finset.mem_coe, List.mem_toFinset]
    rcases hl with ⟨hj, hk, hu, hα⟩ | ⟨hbot, rfl⟩
    · simp only [φ, ite_eq_left hj]
      rw [lp_nmod] at hj
      rw [lp_kind hj] at hk
      obtain ⟨c0, hc0, t, ht, he, hpos⟩ := (lp_usedAt hp hj).1 hu
      have hk' : kindOf g (facOf g c0 t).idx = 1 := by
        have := congrArg Prod.fst he; simp only at this; rw [this]; exact hk
      have hr : isRestr (lblData g) i c0 t = true := lp_isRestr_iff.2 ⟨hpos, hk'⟩
      have hkey2 : (lpKey g i S l.1).2 = true := by
        have := congrArg Prod.snd he; simp only at this; rw [← this]; exact hr
      rw [lp_blocks_eq hj] at hα
      simp only [lpBs, List.length_map] at hα
      have hsb : lpSb g S (lpKey g i S l.1) = selBl (lblData g) S (lpKey g i S l.1).1 := by
        unfold lpSb; exact ite_eq_left hkey2
      have hmem : (lpSb g S (lpKey g i S l.1)).getD l.2 0 ∈ selBl (lblData g) S (lpKey g i S l.1).1 := by
        rw [← hsb]; exact getD_mem_of_lt hα 0
      exact lp_memL_iff.1 (selBl_sub hmem).2
    · simp only [φ, lt_irrefl, ite_false]
      obtain ⟨c0, hc0, hcond⟩ := (lp_botAt hp).1 hbot
      obtain ⟨hc1, hkeep⟩ := lp_mem_K.1 hc0
      have hnone : auxAt (lblData g) i c0 = none := by
        unfold auxAt
        rw [Option.map_eq_none_iff, List.find?_eq_none]
        intro t ht hr
        rw [List.mem_range, lenT_eq] at ht
        obtain ⟨hpos, hk⟩ := lp_isRestr_iff.1 hr
        rcases hcond with h1 | ⟨t0, ht0, hp0, hk0⟩
        · exact h1 t ht hpos
        · have := hp.pos c0 hc1 t ht t0 ht0 (hpos.trans hp0.symm)
          subst this
          omega
      simp only [keepC, hnone, Option.elim_none, Bool.and_eq_true] at hkeep
      exact lp_memL_iff.1 hkeep.2
  · rw [Finset.mem_coe, lp_mem_lblSet] at hl1 hl2
    rcases hl1 with ⟨hj1, hk1, hu1, hα1⟩ | ⟨-, rfl⟩ <;>
      rcases hl2 with ⟨hj2, hk2, hu2, hα2⟩ | ⟨-, rfl⟩
    · simp only [φ, ite_eq_left hj1, ite_eq_left hj2, Prod.mk.injEq] at he
      have hj1' := hj1; have hj2' := hj2
      rw [lp_nmod] at hj1' hj2'
      have hjj := hb.uniq _ hj1 _ hj2 hk1 hk2 (by rw [lp_parent hj1', lp_parent hj2', he.1]) i hu1 hu2
      refine Prod.ext hjj ?_
      rw [hjj] at he hα1
      rw [lp_blocks_eq hj2'] at hα1 hα2
      simp only [lpBs, List.length_map] at hα1 hα2
      rw [List.getD_eq_getElem _ _ hα1, List.getD_eq_getElem _ _ hα2] at he
      exact (List.Nodup.getElem_inj_iff (lpSb_nodup _)).1 he.2
    · simp only [φ, ite_eq_left hj1, lt_irrefl, ite_false, Prod.mk.injEq] at he
      rw [lp_nmod] at hj1
      exact absurd he.1 (Nat.ne_of_lt (lp_key_lt (getD_mods_mem hj1)))
    · simp only [φ, ite_eq_left hj2, lt_irrefl, ite_false, Prod.mk.injEq] at he
      rw [lp_nmod] at hj2
      exact absurd he.1.symm (Nat.ne_of_lt (lp_key_lt (getD_mods_mem hj2)))
    · rfl

/-- **The parameter `b` of the child** (`rewrite:step-evaluate`, `transport:a-balanced-split`): the labels of position
`i` are those of `S`, and the other positions lose labels only. -/
theorem lblCall_bnum (h : LblHyp R g i S) :
    bnum (lblCall R.r g i S) + (bAt g i - S.length) ≤ bnum g := by
  classical
  have hf := h.pre
  have hS : S.length ≤ bAt g i := by
    rw [lp_bAt_card, ← List.toFinset_card_of_nodup h.nodup]
    exact Finset.card_le_card fun l hl => h.sub l (List.mem_toFinset.1 hl)
  have hc : bnum (lblCall R.r g i S) = ∑ j ∈ Finset.range R.r, bAt (lblCall R.r g i S) j := by
    show bnumC R.r (lblInstB g i S, lblBook0 g i S) = _
    rw [bnumC_eq, bDef_eq_sum]
    rfl
  have hi : i ∈ Finset.range R.r := Finset.mem_range.2 h.i_lt
  rw [hc, bnum_eq_sum hf, ← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
  have h1 := lp_bAt_i_le hf h.nodup (g := g) (i := i)
  have h2 : ∑ j ∈ (Finset.range R.r).erase i, bAt (lblCall R.r g i S) j ≤
      ∑ j ∈ (Finset.range R.r).erase i, bAt g j :=
    Finset.sum_le_sum fun j _ => lp_bAt_le hf j
  omega

/-- **The active dimension of the child** does not grow. -/
theorem lblCall_vOf (h : LblHyp R g i S) : vOf (lblCall R.r g i S) ≤ vOf g :=
  (fun _ => lp_vOf_le) h.pre

end GroupIso.Deg2.Alg3
