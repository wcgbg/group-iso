import GroupIso.Deg2.Alg3.LblPreBook
import GroupIso.Deg2.Alg.Size

/-!
# The label projection of a call: dimensions of the child

`quadratic:flow` (the dimension budget of a call): the modules of the child of a label
projection are compressions of modules of the parent, so its active dimension `v` and its
auxiliary dimension do not grow (`lp_vOf_le`, `lp_auxDim_le`), and its modules have positive
dimensions (`lp_d_pos`). For any call with consistent bookkeeping, the dimensions of all modules
add up to at most `v + r · auxDim` (`dims_sum_le`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

/-! ### Sums over the modules of a call -/

section Sums

variable {R : RootPar} {f : CallSt}

/-- A sum over a union is at most the sum of the sums. -/
theorem lp_sum_biUnion_le {ι : Type*} [DecidableEq ι] (s : Finset ℕ) (U : ℕ → Finset ι)
    (w : ι → ℕ) : ∑ x ∈ s.biUnion U, w x ≤ ∑ j ∈ s, ∑ x ∈ U j, w x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (s₁ := U a) (s₂ := s.biUnion U) (f := w)
    omega

open Classical in
/-- Modules of kind `1` with distinct parents have total dimension at most `auxDim`. -/
theorem sum_le_auxDim {T : Finset ℕ} (hT : ∀ i ∈ T, i < nmod f ∧ kindOf f i = 1)
    (hinj : Set.InjOn (parentOf f) T) : ∑ i ∈ T, f.1.d i ≤ auxDim f := by
  set sup := fun ν => ((Finset.range (nmod f)).filter fun i' =>
      kindOf f i' = 1 ∧ parentOf f i' = ν).sup f.1.d
  have hd : ∀ i ∈ T, f.1.d i ≤ sup (parentOf f i) := by
    intro i hi
    exact Finset.le_sup (f := f.1.d)
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (hT i hi).1, (hT i hi).2, rfl⟩)
  calc (∑ i ∈ T, f.1.d i) ≤ ∑ i ∈ T, sup (parentOf f i) := Finset.sum_le_sum hd
    _ = ∑ ν ∈ T.image (parentOf f), sup ν := (Finset.sum_image hinj).symm
    _ ≤ ∑ ν ∈ (Finset.range (nmod f)).image (parentOf f), sup ν :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_image fun i hi =>
          Finset.mem_range.2 (hT i hi).1)
    _ = auxDim f := rfl

open Classical in
/-- **The dimensions of all modules** add up to at most `v + r · auxDim`, for consistent
bookkeeping (every auxiliary module is used, one module per parent and position). -/
theorem dims_sum_le (hb : BookOK f R) :
    ∑ i ∈ Finset.range (nmod f), f.1.d i ≤ vOf f + R.r * auxDim f := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (nmod f)) (fun i => kindOf f i = 0)]
  refine Nat.add_le_add (le_of_eq (by unfold vOf; rfl)) ?_
  set T := (Finset.range (nmod f)).filter fun i => ¬kindOf f i = 0
  set U := fun j => (Finset.range (nmod f)).filter fun i => kindOf f i = 1 ∧ usedAt f i j
  have hsub : T ⊆ (Finset.range R.r).biUnion U := by
    intro i hi
    obtain ⟨hi1, hk⟩ := Finset.mem_filter.1 hi
    have hk1 : kindOf f i = 1 := by
      have := hb.kind_le i (Finset.mem_range.1 hi1); omega
    obtain ⟨j, hj, hu⟩ := hb.used i (Finset.mem_range.1 hi1) hk1
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Finset.mem_filter.2 ⟨hi1, hk1, hu⟩⟩
  calc (∑ i ∈ T, f.1.d i) ≤ ∑ i ∈ (Finset.range R.r).biUnion U, f.1.d i :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ j ∈ Finset.range R.r, ∑ i ∈ U j, f.1.d i := lp_sum_biUnion_le _ _ _
    _ ≤ ∑ _j ∈ Finset.range R.r, auxDim f := Finset.sum_le_sum fun j _ => by
        refine sum_le_auxDim (fun i hi => ?_) (fun i hi i' hi' he => ?_)
        · obtain ⟨hi1, hk, -⟩ := Finset.mem_filter.1 hi
          exact ⟨Finset.mem_range.1 hi1, hk⟩
        · obtain ⟨hi1, hk, hu⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
          obtain ⟨hi1', hk', hu'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi')
          exact hb.uniq i (Finset.mem_range.1 hi1) i' (Finset.mem_range.1 hi1') hk hk' he j hu hu'
    _ = R.r * auxDim f := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end Sums

/-! ### The child -/

section Child

variable {R : RootPar} {g : CallSt} {i : ℕ} {S : List (ℕ × ℕ)} {r : ℕ}

theorem lp_dN_eq {j : ℕ} (hj : j < (lpM g i S).length) :
    (lblCall r g i S).1.d j = (selCo (lblData g) S (lpKey g i S j)).length := dN_eq hj

/-- A module of the child is not larger than its old module. -/
theorem lp_dN_le (hf : Pre g R) {j : ℕ} (hj : j < (lpM g i S).length) :
    (lblCall r g i S).1.d j ≤ g.1.d (lpKey g i S j).1 := by
  rw [lp_dN_eq hj]
  have hm := getD_mods_mem hj (x := lblData g) (i := i) (S := S)
  refine selCo_length_le fun hr => ?_
  have hm' : ((lpKey g i S j).1, true) ∈ lpM g i S := by rw [← hr]; exact hm
  exact (hf.aux _ (lp_key_lt hm) (kind_of_restr hm')).1

/-- A full key has the dimension of its old module. -/
theorem lp_dN_full {j : ℕ} (hj : j < (lpM g i S).length) (hr : (lpKey g i S j).2 = false) :
    (lblCall r g i S).1.d j = g.1.d (lpKey g i S j).1 := by
  rw [lp_dN_eq hj]
  generalize lpKey g i S j = key at hr ⊢
  obtain ⟨μ, b⟩ := key
  simp only at hr
  subst hr
  simp [selCo, dimT_eq]

/-- **The modules of the child have positive dimensions.** -/
theorem lp_d_pos (hf : Pre g R) {j : ℕ} (hj : j < (lpM g i S).length) :
    0 < (lblCall r g i S).1.d j := by
  have hp := planOK_of_pre hf
  obtain ⟨c0, hc0, t, ht, he⟩ := lp_key_src (getD_mods_mem hj (x := lblData g) (i := i) (S := S))
  obtain ⟨hc1, hk⟩ := lp_mem_K.1 hc0
  have hdata := dataOK_ysN hp hc1 hk
  have hy := (hdata (facD (lblData g) i S c0 t)
    (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)).1
  rw [lp_dN_eq hj]
  show 0 < (selCo (lblData g) S ((mods (lblData g) i S).getD j (0, false))).length
  rw [← he]
  simpa [facD, facT_eq, FpA.toT] using hy

/-- A restricted key is an auxiliary module of the parent. -/
theorem lp_kind_restr {j : ℕ} (hj : j < (lpM g i S).length) (hr : (lpKey g i S j).2 = true) :
    kindOf g (lpKey g i S j).1 = 1 := by
  have hm := getD_mods_mem hj (x := lblData g) (i := i) (S := S)
  have hm' : ((lpKey g i S j).1, true) ∈ lpM g i S := by rw [← hr]; exact hm
  exact kind_of_restr hm'

open Classical in
/-- **The active dimension of the child does not grow.** -/
theorem lp_vOf_le : vOf (lblCall r g i S) ≤ vOf g := by
  classical
  unfold vOf
  set T := (Finset.range (nmod (lblCall r g i S))).filter (kindOf (lblCall r g i S) · = 0)
  have hT : ∀ j ∈ T, j < (lpM g i S).length ∧ kindOf g (lpKey g i S j).1 = 0 ∧
      (lpKey g i S j).2 = false := by
    intro j hj
    obtain ⟨hj1, hk⟩ := Finset.mem_filter.1 hj
    rw [Finset.mem_range, lp_nmod] at hj1
    rw [lp_kind hj1] at hk
    refine ⟨hj1, hk, ?_⟩
    cases hr : (lpKey g i S j).2
    · rfl
    · have := lp_kind_restr hj1 hr; omega
  have hinj : Set.InjOn (fun j => (lpKey g i S j).1) T := by
    intro j hj j' hj' he
    obtain ⟨h1, -, h2⟩ := hT j hj
    obtain ⟨h1', -, h2'⟩ := hT j' hj'
    exact lp_key_inj h1 h1' (Prod.ext he (h2.trans h2'.symm))
  calc ∑ j ∈ T, (lblCall r g i S).1.d j = ∑ j ∈ T, g.1.d (lpKey g i S j).1 :=
        Finset.sum_congr rfl fun j hj => lp_dN_full (hT j hj).1 (hT j hj).2.2
    _ = ∑ μ ∈ T.image (fun j => (lpKey g i S j).1), g.1.d μ := (Finset.sum_image hinj).symm
    _ ≤ ∑ μ ∈ (Finset.range (nmod g)).filter (kindOf g · = 0), g.1.d μ := by
        refine Finset.sum_le_sum_of_subset fun μ hμ => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hμ
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2
          (lp_key_lt (getD_mods_mem (hT j hj).1 (x := lblData g) (i := i) (S := S))),
          (hT j hj).2.1⟩

open Classical in
/-- **The auxiliary dimension of the child does not grow.** -/
theorem lp_auxDim_le (hf : Pre g R) : auxDim (lblCall r g i S) ≤ auxDim g := by
  classical
  unfold auxDim
  set c := lblCall r g i S
  set supg := fun ν => ((Finset.range (nmod g)).filter fun i' =>
      kindOf g i' = 1 ∧ parentOf g i' = ν).sup g.1.d
  have hle : ∀ ν, ((Finset.range (nmod c)).filter fun j => kindOf c j = 1 ∧ parentOf c j = ν).sup
      c.1.d ≤ supg ν := by
    intro ν
    refine Finset.sup_le fun j hj => ?_
    obtain ⟨hj1, hk, hpar⟩ := Finset.mem_filter.1 hj
    rw [Finset.mem_range, lp_nmod] at hj1
    rw [lp_kind hj1] at hk
    rw [lp_parent hj1] at hpar
    refine (lp_dN_le hf hj1).trans (Finset.le_sup (f := g.1.d) (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (lp_key_lt (getD_mods_mem hj1 (x := lblData g) (i := i) (S := S))),
        hk, hpar⟩))
  calc _ ≤ ∑ ν ∈ (Finset.range (nmod c)).image (parentOf c), supg ν := Finset.sum_le_sum fun ν _ => hle ν
    _ ≤ ∑ ν ∈ (Finset.range (nmod g)).image (parentOf g), supg ν := by
        refine Finset.sum_le_sum_of_subset fun ν hν => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hν
        rw [Finset.mem_range, lp_nmod] at hj
        rw [lp_parent hj]
        exact Finset.mem_image.2 ⟨_, Finset.mem_range.2
          (lp_key_lt (getD_mods_mem hj (x := lblData g) (i := i) (S := S))), rfl⟩

/-- **The dimensions of the modules of the child** add up to at most `v + r · auxDim` of the
parent; so do their number. -/
theorem lp_dims_sum_le (hf : Pre g R) :
    (lblCall R.r g i S).1.dims.sum ≤ vOf g + R.r * auxDim g ∧
      nmod (lblCall R.r g i S) ≤ vOf g + R.r * auxDim g := by
  classical
  have hb := lp_bookOK (i := i) (S := S) hf
  have h1 := dims_sum_le hb
  have hsum : (lblCall R.r g i S).1.dims.sum =
      ∑ j ∈ Finset.range (nmod (lblCall R.r g i S)), (lblCall R.r g i S).1.d j := by
    rw [Finset.sum_range (fun j => (lblCall R.r g i S).1.d j)]
    unfold nmod QTMTInst.d
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp
  have hv := lp_vOf_le (r := R.r) (g := g) (i := i) (S := S)
  have ha := lp_auxDim_le (r := R.r) (i := i) (S := S) hf
  have hrm : R.r * auxDim (lblCall R.r g i S) ≤ R.r * auxDim g := Nat.mul_le_mul_left _ ha
  have hdim : (lblCall R.r g i S).1.dims.sum ≤ vOf g + R.r * auxDim g := by omega
  refine ⟨hdim, le_trans ?_ hdim⟩
  rw [hsum]
  calc nmod (lblCall R.r g i S) = ∑ _j ∈ Finset.range (nmod (lblCall R.r g i S)), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun j hj => lp_d_pos hf
        (by rw [← lp_nmod (r := R.r)]; exact Finset.mem_range.1 hj)

end Child

end GroupIso.Deg2.Alg3
