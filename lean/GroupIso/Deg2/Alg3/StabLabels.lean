import GroupIso.Deg2.Alg3.StabAlg

/-!
# The set stabilizer of step R3(b): the labels

`transport:selected-coordinates-splitting-parameter`, `rewrite:step-evaluate`. The computed label lists of `Deg2/Alg3/StabAlg.lean` are the
index sets `I_j` of `Deg2/Alg2/Labels.lean`:

* `usedB_iff`, `botB_iff`: the tests are `usedAt` and `botAt`;
* `mem_lblL`, `lblL_nodup`, `length_lblL`: the list `lblL … j` lists `lblSet f j` without
  repetitions, so its length is `b_j = bAt f j`;
* `selPos_lt`, `selPos_max`: the chosen position has maximal `b_i`.
-/

namespace GroupIso.Deg2.Alg3.Stab

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

variable (f : CallSt)

/-- The label list `I_j` of a call. -/
def lbl (j : ℕ) : List (ℕ × ℕ) := lblL (nOf f) f.2.1 (blensOf f) (idxsOf f) f.2.2.2.2.1 j

theorem idxsOf_getD (c : ℕ) : (idxsOf f).getD c [] = (f.1.shape.getD c []).map Factor.idx := by
  unfold idxsOf
  exact List.getD_map _ [] _

theorem idxsOf_getD_getD (c t : ℕ) : ((idxsOf f).getD c []).getD t 0 = (facOf f c t).idx := by
  rw [idxsOf_getD]
  exact List.getD_map _ (⟨0, false, 0⟩ : Factor) _

theorem idxsOf_length : (idxsOf f).length = f.1.shape.length := by simp [idxsOf]

theorem idxsOf_getD_length (c : ℕ) : ((idxsOf f).getD c []).length = compLen f c := by
  rw [idxsOf_getD, List.length_map]; rfl

theorem blensOf_getD (μ : ℕ) : (blensOf f).getD μ 0 = (blocksOf f μ).length := by
  unfold blensOf blocksOf
  exact List.getD_map _ [] _

theorem usedB_iff (μ j : ℕ) : usedB (idxsOf f) f.2.2.2.2.1 μ j = true ↔ usedAt f μ j := by
  simp only [usedB, anyRow, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    idxsOf_length, idxsOf_getD_length, idxsOf_getD_getD]
  rfl

theorem botB_iff (j : ℕ) : botB (idxsOf f) f.2.2.2.2.1 f.2.1 j = true ↔ botAt f j := by
  simp only [botB, botRow, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, idxsOf_length, idxsOf_getD_length,
    idxsOf_getD_getD]
  rfl

theorem mem_selMods (j μ : ℕ) : μ ∈ selMods (nOf f) f.2.1 (idxsOf f) f.2.2.2.2.1 j ↔
    μ < nmod f ∧ kindOf f μ = 1 ∧ usedAt f μ j := by
  simp only [selMods, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq, usedB_iff]
  rfl

theorem mem_pairsOf {μ n : ℕ} {l : ℕ × ℕ} : l ∈ pairsOf μ n ↔ l.1 = μ ∧ l.2 < n := by
  obtain ⟨a, b⟩ := l
  simp only [pairsOf, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨α, hα, rfl, rfl⟩; exact ⟨rfl, hα⟩
  · rintro ⟨rfl, hb⟩; exact ⟨b, hb, rfl, rfl⟩

theorem pairsOf_nodup (μ n : ℕ) : (pairsOf μ n).Nodup :=
  (List.nodup_range).map fun a b h => by simpa using h

theorem length_pairsOf (μ n : ℕ) : (pairsOf μ n).length = n := by simp [pairsOf]

/-- **The labels `I_j`** (`transport:selected-coordinates-splitting-parameter`). -/
theorem mem_lbl (j : ℕ) (l : ℕ × ℕ) : l ∈ lbl f j ↔ l ∈ lblSet f j := by
  classical
  simp only [lbl, lblL, List.mem_append, List.mem_flatMap, mem_selMods, blensOf_getD, mem_pairsOf,
    lblSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
    Finset.mem_image, botB_iff]
  constructor
  · rintro (⟨μ, ⟨hμ, hk, hu⟩, h1, h2⟩ | h)
    · left
      exact ⟨μ, ⟨hμ, hk, hu⟩, l.2, h2, by rw [← h1]⟩
    · right
      split_ifs at h ⊢ with hb
      · rw [mem_pairsOf] at h
        obtain ⟨h1, h2⟩ := h
        rw [Finset.mem_singleton]
        exact Prod.ext h1 (by omega)
      · simp at h
  · rintro (⟨μ, ⟨hμ, hk, hu⟩, α, hα, rfl⟩ | h)
    · exact Or.inl ⟨μ, ⟨hμ, hk, hu⟩, rfl, hα⟩
    · right
      split_ifs at h ⊢ with hb
      · rw [Finset.mem_singleton] at h
        subst h
        rw [mem_pairsOf]
        exact ⟨rfl, Nat.one_pos⟩
      · simp at h

theorem lbl_nodup (j : ℕ) : (lbl f j).Nodup := by
  unfold lbl lblL
  refine List.Nodup.append ?_ ?_ ?_
  · refine List.nodup_flatMap.2 ⟨fun μ _ => pairsOf_nodup _ _, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range.filter _)
    intro a b _ _ hab l hla hlb
    rw [mem_pairsOf] at hla hlb
    exact hab (hla.1.symm.trans hlb.1)
  · split_ifs
    · exact pairsOf_nodup _ _
    · exact List.nodup_nil
  · intro l hl hl'
    rw [List.mem_flatMap] at hl
    obtain ⟨μ, hμ, hl⟩ := hl
    rw [mem_selMods] at hμ
    split_ifs at hl' with hb
    · rw [mem_pairsOf] at hl hl'
      have := hμ.1
      unfold nmod at this
      unfold nOf at hl'
      omega
    · simp at hl'

open Classical in
/-- **`b_j = |I_j|`** (`transport:selected-coordinates-splitting-parameter`). -/
theorem length_lbl (j : ℕ) : (lbl f j).length = bAt f j := by
  classical
  unfold lbl lblL bAt
  rw [List.length_append, List.length_flatMap]
  congr 1
  · symm
    have hfin : (Finset.range (nmod f)).filter (fun i => kindOf f i = 1 ∧ usedAt f i j) =
        (selMods (nOf f) f.2.1 (idxsOf f) f.2.2.2.2.1 j).toFinset := by
      ext μ
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, mem_selMods]
    have hnd : (selMods (nOf f) f.2.1 (idxsOf f) f.2.2.2.2.1 j).Nodup :=
      List.nodup_range.filter _
    rw [hfin, List.sum_toFinset _ hnd]
    congr 1
    refine List.map_congr_left fun μ _ => ?_
    rw [length_pairsOf, blensOf_getD]
  · have hb := botB_iff f j
    by_cases h : botAt f j
    · simp only [hb.2 h, h, ↓reduceIte, length_pairsOf]
    · have h' : botB (idxsOf f) f.2.2.2.2.1 f.2.1 j = false := by
        cases e : botB (idxsOf f) f.2.2.2.2.1 f.2.1 j
        · rfl
        · exact absurd (hb.1 e) h
      simp only [h', h, Bool.false_eq_true, ↓reduceIte, List.length_nil]

/-! ### The chosen position -/

theorem argmaxL_spec {l : List ℕ} (hl : l ≠ []) :
    argmaxL l < l.length ∧ ∀ j < l.length, l.getD j 0 ≤ l.getD (argmaxL l) 0 := by
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.range l.length) (fun j => l.getD j 0)
    (by simpa [Finset.nonempty_range_iff] using hl)
  set F := (List.range l.length).filter fun j =>
    (List.range l.length).all fun j' => decide (l.getD j' 0 ≤ l.getD j 0)
  have hmem : j₀ ∈ F := by
    simp only [F, List.mem_filter, List.mem_range, List.all_eq_true, decide_eq_true_eq]
    exact ⟨Finset.mem_range.1 hj₀, fun j' hj' => hmax j' (Finset.mem_range.2 hj')⟩
  have hne : F ≠ [] := List.ne_nil_of_mem hmem
  have hhead : argmaxL l ∈ F := by
    unfold argmaxL
    obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hne
    rw [show (List.range l.length).filter (fun j => (List.range l.length).all fun j' =>
      decide (l.getD j' 0 ≤ l.getD j 0)) = F from rfl, ht]
    simp
  simp only [F, List.mem_filter, List.mem_range, List.all_eq_true, decide_eq_true_eq] at hhead
  exact ⟨hhead.1, fun j hj => hhead.2 j hj⟩

theorem lblsOf_eq (r : ℕ) : lblsOf r f = (List.range r).map (lbl f) := rfl

theorem lengths_lblsOf (r : ℕ) : (lblsOf r f).map List.length = (List.range r).map (bAt f) := by
  rw [lblsOf_eq, List.map_map]
  exact List.map_congr_left fun j _ => length_lbl f j

theorem selPos_spec {r : ℕ} (hr : 0 < r) :
    selPos r f < r ∧ ∀ j < r, bAt f j ≤ bAt f (selPos r f) := by
  have hne : (lblsOf r f).map List.length ≠ [] := by
    rw [lengths_lblsOf]; simpa [List.range_eq_nil] using hr.ne'
  obtain ⟨h1, h2⟩ := argmaxL_spec hne
  rw [lengths_lblsOf, List.length_map, List.length_range] at h1 h2
  unfold selPos
  rw [lengths_lblsOf]
  have key : ∀ j < r, ((List.range r).map (bAt f)).getD j 0 = bAt f j := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp
  refine ⟨h1, fun j hj => ?_⟩
  have := h2 j hj
  rwa [key j hj, key _ h1] at this

theorem lblOf_eq {r : ℕ} (hr : 0 < r) : lblOf r f = lbl f (selPos r f) := by
  unfold lblOf
  rw [lblsOf_eq, List.getD_eq_getElem _ _ (by simpa using (selPos_spec f hr).1)]
  simp

end GroupIso.Deg2.Alg3.Stab
