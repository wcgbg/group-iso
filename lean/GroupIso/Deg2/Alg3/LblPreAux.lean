import GroupIso.Deg2.Alg3.LblPreBlk

/-!
# The label projection of a call: the auxiliary modules of the child

`transport:factors-selected-summands-call`, `transport:structural-guarantees-recursive-data` (`transport:hereditary`) and `quadratic:flow`. The representations of the
child of a label projection are the compressed representations `compHom` (`lp_rep`, `lp_rep_eq`).
Its auxiliary modules are selections of whole blocks of auxiliary modules of the parent, so their
blocks are permuted with bounded stabilizer images (`lp_auxOK`), and the joint image of the
auxiliary modules of the child is a quotient of that of the parent (`lp_hered`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.GroupIsoSec.CohomAlg Matrix

/-- Homomorphisms with nested kernels: simple sections of the second image are bounded when those
of the first are. -/
theorem simpleSectionBound_of_ker_le {G A B : Type} [Group G] [Group A] [Group B]
    (α : G →* A) (β : G →* B) (hk : α.ker ≤ β.ker) {T : ℕ}
    (h : GroupIso.Deg2.SimpleSectionBound α.range T) :
    GroupIso.Deg2.SimpleSectionBound β.range T := by
  let φ : α.range →* β.range := (QuotientGroup.quotientKerEquivRange β).toMonoidHom.comp
    ((QuotientGroup.map α.ker β.ker (MonoidHom.id G) hk).comp
      (QuotientGroup.quotientKerEquivRange α).symm.toMonoidHom)
  refine h.of_surjective φ fun y => ?_
  obtain ⟨_, x, rfl⟩ := y
  refine ⟨⟨α x, x, rfl⟩, ?_⟩
  have e1 : (QuotientGroup.quotientKerEquivRange α).symm ⟨α x, x, rfl⟩ = (x : G ⧸ α.ker) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e1]
  rfl

variable {R : RootPar} {g : CallSt} {i : ℕ} {S : List (ℕ × ℕ)} {r : ℕ}

/-- The rows of the selected coordinates are stable, from the stable blocks. -/
theorem lp_rowStable [Fact R.p.Prime] (hf : Pre g R) (hst : BlkStab R g i S)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod R.p)}
    (hρ : g.1.RepOK (decFp R.p) ρ) : RowStable g.1.d (dN g i S) (omN g i S) (selN g i S) ρ :=
  fun j h a ha l _ hne => selBlock_plan hf hst hρ h j a l ha (Or.inl hne)

/-- **The compressed representations are representations of the child.** -/
theorem lp_rep [Fact R.p.Prime] (hf : Pre g R) (hst : BlkStab R g i S)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod R.p)}
    (hρ : g.1.RepOK (decFp R.p) ρ) :
    (lblCall r g i S).1.RepOK (decFp R.p)
      (compHom (selLt_plan (planOK_of_pre hf)) selInj_plan ρ (lp_rowStable hf hst hρ)) := by
  have hsl := selLt_plan (i := i) (S := S) (planOK_of_pre hf)
  have hsi := selInj_plan (f := g) (i := i) (S := S)
  intro j hj s hs σ hσ
  have hj' : j < (mods (lblData g) i S).length := by
    simpa [lblCall, lblInstB, lblInst, projInst, newDims] using hj
  have hm := getD_mods_mem hj' (x := lblData g) (i := i) (S := S)
  have hμ : omN g i S j < g.1.dims.length := (mem_mods.1 hm).1
  have h1 := hρ (omN g i S j) hμ s hs σ hσ
  have hs' : s < g.1.reps.length := by rw [hf.valid.reps_len]; exact hs
  have hs'' : s < (newReps (lblData g) i S g.1.reps).length := by
    rw [newReps, List.length_map]; exact hs'
  have h1' := h1.trans (getD_map_lt _ _ _ hs')
  refine (congrArg (fun M => compF M (dN g i S j) (selN g i S j)) h1').trans ?_
  have hval : ((newReps (lblData g) i S g.1.reps).map fun r =>
      decMat (decFp R.p) (dN g i S j) (dN g i S j) (r.getD j [])).getD s 1 =
      decMat (decFp R.p) (dN g i S j) (dN g i S j) (compressM (g.1.reps[s].getD (omN g i S j) [])
        (selCo (lblData g) S ((mods (lblData g) i S).getD j (0, false)))) := by
    rw [getD_map_lt _ _ _ hs'']
    simp only [newReps, List.getElem_map]
    rw [getD_map_lt _ _ _ hj', ← List.getD_eq_getElem _ (0, false) hj']
    rfl
  refine Eq.trans ?_ hval.symm
  unfold selN
  rw [dN_eq hj']
  exact (decMat_compressM _ fun a ha => selCo_lt_d hf hm ha).symm

/-- Every representation of the child is the compressed representation. -/
theorem lp_rep_eq [Fact R.p.Prime] (hf : Pre g R) (hst : BlkStab R g i S)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod R.p)}
    (hρ : g.1.RepOK (decFp R.p) ρ) {ρ' : (j : ℕ) → (lblCall r g i S).1.H →*
      Matrix (Fin ((lblCall r g i S).1.d j)) (Fin ((lblCall r g i S).1.d j)) (ZMod R.p)}
    (hρ' : (lblCall r g i S).1.RepOK (decFp R.p) ρ') :
    ρ' = compHom (selLt_plan (planOK_of_pre hf)) selInj_plan ρ (lp_rowStable hf hst hρ) :=
  rep_unique hρ' (lp_rep hf hst hρ)

/-- The selected blocks of the module of a key: the selection `selBl`, or all blocks. -/
def lpSb (g : CallSt) (S : List (ℕ × ℕ)) (key : ℕ × Bool) : List ℕ :=
  if key.2 then selBl (lblData g) S key.1 else List.range (blocksOf g key.1).length

theorem lpSb_sub (key : ℕ × Bool) : ∀ α ∈ lpSb g S key, α < (blocksOf g key.1).length := by
  intro α hα
  unfold lpSb at hα
  split_ifs at hα
  · exact (selBl_sub hα).1
  · exact List.mem_range.1 hα

theorem lpSb_nodup (key : ℕ × Bool) : (lpSb g S key).Nodup := by
  unfold lpSb
  split_ifs
  · exact (List.nodup_range).filter _
  · exact List.nodup_range

theorem lp_blocks_eq {j : ℕ} (hj : j < (lpM g i S).length) :
    blocksOf (lblCall r g i S) j = lpBs (blocksOf g (lpKey g i S j).1) (lpSb g S (lpKey g i S j)) := by
  rw [lp_blocks hj, lpSb]
  split_ifs
  · rfl
  · rw [lpBs_range]

theorem lp_selCo_eq (hf : Pre g R) {key : ℕ × Bool} (hk : kindOf g key.1 = 1)
    (hμ : key.1 < nmod g) :
    selCo (lblData g) S key = lpL (blocksOf g key.1) (lpSb g S key) := by
  obtain ⟨μ, b⟩ := key
  cases b
  · simp only [selCo, lpSb, Bool.false_eq_true, ite_false]
    rw [lpL_range, (hf.aux μ hμ hk).1]
    rfl
  · simp only [selCo, lpSb, ite_true, lpL]
    refine List.flatMap_congr fun α _ => ?_
    rw [blkStart_eq]
    rfl

/-- **The auxiliary modules of the child** are selections of whole blocks: their blocks are
permuted, with stabilizer images of order at most `p^{c d}`. -/
theorem lp_auxOK (hf : Pre g R) (hst : BlkStab R g i S) : AuxOK (lblCall r g i S) R := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  intro j hj hk
  rw [lp_nmod] at hj
  rw [lp_kind hj] at hk
  have hm := getD_mods_mem hj (x := lblData g) (i := i) (S := S)
  have hμ : (lpKey g i S j).1 < nmod g := lp_key_lt hm
  obtain ⟨hsum, hpos, haux⟩ := hf.aux _ hμ hk
  set key := lpKey g i S j with hkey
  set bs := blocksOf g key.1
  set sb := lpSb g S key
  have hsb := lpSb_sub (g := g) (S := S) key
  have hnd := lpSb_nodup (g := g) (S := S) key
  have hsel := lp_selCo_eq (S := S) hf hk hμ
  have hdj : (lblCall r g i S).1.d j = (lpL bs sb).length := by
    rw [lp_dN_eq hj, ← hkey, hsel]
  rw [lp_blocks_eq hj]
  refine ⟨by rw [hdj, lpL_length], lpBs_pos hpos hsb, fun ρ' hρ' => ?_⟩
  obtain ⟨ρ, hρ⟩ := hf.valid.rep
  have hρ'eq := lp_rep_eq hf hst hρ hρ'
  subst hρ'eq
  have hperm : ∀ h : g.1.H, ∀ α ∈ sb, ∃ β ∈ sb,
      (blockSub R.p (g.1.d key.1) bs α).map (Matrix.toLin' (ρ key.1 h)) =
        blockSub R.p (g.1.d key.1) bs β := by
    intro h α hα
    cases hb : key.2
    · obtain ⟨β, hβ, he⟩ := (haux ρ hρ).1 h α (hsb α hα)
      refine ⟨β, ?_, he⟩
      simp only [sb, lpSb, hb, Bool.false_eq_true, ite_false, List.mem_range]
      exact hβ
    · have hα' : α ∈ selBl (lblData g) S key.1 := by
        simpa [sb, lpSb, hb] using hα
      obtain ⟨hαl, hαs⟩ := selBl_sub hα'
      have hm' : (key.1, true) ∈ lpM g i S := by rw [← hb]; exact hm
      obtain ⟨β, hβ, hβs, he⟩ := hst ρ hρ h _ hμ hk (usedAt_of_restr hm') α hαl hαs
      refine ⟨β, ?_, he⟩
      simp only [sb, lpSb, hb, ite_true]
      exact List.mem_filter.2 ⟨List.mem_range.2 hβ, hβs⟩
  exact lp_aux_compress (ρ key.1)
    (compHom (selLt_plan (planOK_of_pre hf)) selInj_plan ρ (lp_rowStable hf hst hρ) j)
    hsum hpos hsb hnd hdj (fun h a b => by
      rw [compHom_apply]
      show mv (ρ key.1 h) ((selCo (lblData g) S key).getD a 0)
        ((selCo (lblData g) S key).getD b 0) = _
      rw [hsel]) hperm (fun α hα => (haux ρ hρ).2 α hα)

/-- **`transport:hereditary` for the child** (`transport:hereditary`): its joint auxiliary image is a
quotient of that of the parent, since its auxiliary matrices are compressions of the parent's. -/
theorem lp_hered (hf : Pre g R) (hst : BlkStab R g i S) :
    ∀ ρ', (lblCall r g i S).1.RepOK (decFp R.p) ρ' →
      GroupIso.Deg2.SecGood (GroupIso.Deg2.HeredGood R.weak R.p (R.p ^ (R.Cstar * R.d)))
        (auxImage (lblCall r g i S) R ρ').range := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  intro ρ' hρ'
  obtain ⟨ρ, hρ⟩ := hf.valid.rep
  have hρ'eq := lp_rep_eq (r := r) hf hst hρ hρ'
  subst hρ'eq
  have hp := planOK_of_pre hf
  refine GroupIso.Deg2.SecGood.of_ker_le (auxImage g R ρ) _ (fun h hh => ?_) (hf.hered ρ hρ)
  rw [MonoidHom.mem_ker] at hh
  refine MonoidHom.mem_ker.2 ?_
  funext j
  have hhj := congrFun hh
  simp only [auxImage, MonoidHom.pi_apply, Pi.one_apply] at hhj
  simp only [auxImage]
  erw [MonoidHom.pi_apply]
  split_ifs with hk
  · have hj : (j : ℕ) < (lpM g i S).length := by rw [← lp_nmod (r := r)]; exact j.2
    rw [lp_kind hj] at hk
    have hμ : (lpKey g i S j).1 < nmod g := lp_key_lt (getD_mods_mem hj)
    have h1 := hhj ⟨_, hμ⟩
    simp only [hk, ite_true] at h1
    have h2 : ρ (lpKey g i S j).1 h = 1 := by
      have := congrArg Units.val h1
      simpa using this
    refine Units.ext ?_
    show compF (ρ (lpKey g i S j).1 h) _ _ = 1
    rw [h2]
    exact compF_one (selLt_plan hp j) fun a ha b hb => selInj_plan j a b ha hb
  · rfl

end GroupIso.Deg2.Alg3
