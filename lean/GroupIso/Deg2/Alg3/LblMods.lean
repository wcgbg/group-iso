import GroupIso.Deg2.Alg3.Lbl

/-!
# The plan of a label projection: modules and selections

Properties of the modules `mods` of a label projection (`rewrite:step-evaluate`, `transport:reset`) and of
the selected coordinates `selCo`: the keys are distinct, `newIdx` finds them, and the selected
coordinates of a key are distinct and in range (a union of whole blocks of the old module).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

section Mods

variable {x : LblData} {i : ℕ} {S : List (ℕ × ℕ)}

theorem mem_mods {key : ℕ × Bool} :
    key ∈ mods x i S ↔ key.1 < nmodT x ∧ usedK x i S key.1 key.2 = true := by
  obtain ⟨μ, r⟩ := key
  simp only [mods, List.mem_flatMap, List.mem_range, List.mem_append]
  constructor
  · rintro ⟨ν, hν, h⟩
    rcases h with h | h <;> split_ifs at h with hu <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      exact ⟨hν, hu⟩
  · rintro ⟨hμ, hu⟩
    refine ⟨μ, hμ, ?_⟩
    cases r
    · left; rw [ite_eq_left hu]; simp
    · right; rw [ite_eq_left hu]; simp

theorem mods_nodup : (mods x i S).Nodup := by
  unfold mods
  refine List.nodup_flatMap.2 ⟨fun μ _ => ?_, ?_⟩
  · split_ifs <;> simp
  · refine List.Pairwise.imp (R := (· ≠ ·)) ?_ (List.nodup_range)
    intro a b hab
    rw [Function.onFun, List.disjoint_left]
    intro key h1 h2
    have e1 : key.1 = a := by
      simp only [List.mem_append] at h1; split_ifs at h1 <;> simp at h1 <;> rcases h1 with h | h <;>
        simp_all
    have e2 : key.1 = b := by
      simp only [List.mem_append] at h2; split_ifs at h2 <;> simp at h2 <;> rcases h2 with h | h <;>
        simp_all
    exact hab (e1.symm.trans e2)

theorem newIdx_spec {key : ℕ × Bool} (h : key ∈ mods x i S) :
    newIdx x i S key < (mods x i S).length ∧ (mods x i S).getD (newIdx x i S key) (0, false) = key := by
  obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem h
  have hmem : j ∈ (List.range (mods x i S).length).filter fun j =>
      (mods x i S).getD j (0, false) == key := by
    simp only [List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨hj, by rw [List.getD_eq_getElem _ _ hj, hjk]⟩
  have hne : (List.range (mods x i S).length).filter (fun j =>
      (mods x i S).getD j (0, false) == key) ≠ [] := List.ne_nil_of_mem hmem
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
  have ha : a ∈ (List.range (mods x i S).length).filter fun j =>
      (mods x i S).getD j (0, false) == key := by rw [hal]; exact List.mem_cons_self ..
  simp only [List.mem_filter, List.mem_range, beq_iff_eq] at ha
  unfold newIdx
  rw [hal, List.headD_cons]
  exact ha

theorem newIdx_getD {key : ℕ × Bool} (h : key ∈ mods x i S) :
    (mods x i S).getD (newIdx x i S key) (0, false) = key := (newIdx_spec h).2

theorem newIdx_lt {key : ℕ × Bool} (h : key ∈ mods x i S) :
    newIdx x i S key < (mods x i S).length := (newIdx_spec h).1

theorem getD_mods_mem {j : ℕ} (hj : j < (mods x i S).length) :
    (mods x i S).getD j (0, false) ∈ mods x i S := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

theorem newIdx_getD_self {j : ℕ} (hj : j < (mods x i S).length) :
    newIdx x i S ((mods x i S).getD j (0, false)) = j := by
  have hm := getD_mods_mem hj (x := x) (i := i) (S := S)
  have hjj := List.getD_eq_getElem (mods x i S) (0, false) hj
  generalize (mods x i S).getD j (0, false) = key at hm hjj ⊢
  obtain ⟨h1, h2⟩ := newIdx_spec hm
  rw [List.getD_eq_getElem _ _ h1] at h2
  exact (List.Nodup.getElem_inj_iff mods_nodup).1 (h2.trans hjj)

/-- A restricted key is an auxiliary module. -/
theorem kind_of_restr {μ : ℕ} (h : (μ, true) ∈ mods x i S) : kindT x μ = 1 := by
  obtain ⟨-, hu⟩ := mem_mods.1 h
  simp only [usedK, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range] at hu
  obtain ⟨c, -, t, -, rfl, hr⟩ := hu
  simp only [isRestr, Bool.and_eq_true, beq_iff_eq] at hr
  exact hr.2

end Mods

/-! ### Selected coordinates -/

section Sel

variable {x : LblData} {S : List (ℕ × ℕ)}

theorem blkStart_eq (μ α : ℕ) : blkStart x μ α = ((blocksT x μ).take α).sum := by
  unfold blkStart
  rw [List.length_flatMap]
  simp

theorem blkStart_succ {μ α : ℕ} (hα : α < (blocksT x μ).length) :
    blkStart x μ (α + 1) = blkStart x μ α + (blocksT x μ).getD α 0 := by
  rw [blkStart_eq, blkStart_eq, List.take_add_one, List.sum_append,
    List.getD_eq_getElem _ _ hα, List.getElem?_eq_getElem hα]
  simp

theorem blkStart_add_le {μ α : ℕ} (hα : α < (blocksT x μ).length) :
    blkStart x μ α + (blocksT x μ).getD α 0 ≤ (blocksT x μ).sum := by
  rw [← blkStart_succ hα, blkStart_eq]
  exact (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _

theorem blkStart_mono {μ α β : ℕ} (h : α ≤ β) : blkStart x μ α ≤ blkStart x μ β := by
  rw [blkStart_eq, blkStart_eq]
  exact List.Sublist.sum_le_sum (List.take_sublist_take_left h) (fun _ _ => Nat.zero_le _)

theorem mem_selCo_restr {μ k : ℕ} :
    k ∈ selCo x S (μ, true) ↔ ∃ α ∈ selBl x S μ, blkStart x μ α ≤ k ∧
      k < blkStart x μ α + (blocksT x μ).getD α 0 := by
  simp only [selCo, ite_true, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨α, hα, b, hb, rfl⟩
    exact ⟨α, hα, by omega, by omega⟩
  · rintro ⟨α, hα, h1, h2⟩
    exact ⟨α, hα, k - blkStart x μ α, by omega, by omega⟩

theorem selBl_sub {μ α : ℕ} (h : α ∈ selBl x S μ) : α < (blocksT x μ).length ∧ memL S (μ, α) := by
  simpa [selBl] using h

theorem selCo_nodup (key : ℕ × Bool) : (selCo x S key).Nodup := by
  obtain ⟨μ, r⟩ := key
  cases r
  · simp only [selCo, Bool.false_eq_true, ite_false]; exact List.nodup_range
  · simp only [selCo, ite_true]
    refine List.nodup_flatMap.2 ⟨fun α _ => (List.nodup_range).map fun a b h => by omega, ?_⟩
    have hsorted : (selBl x S μ).Pairwise (· < ·) := by
      unfold selBl
      exact (List.pairwise_lt_range).filter _
    refine hsorted.imp_of_mem ?_
    intro a b ha hb hab
    rw [Function.onFun, List.disjoint_left]
    intro k h1 h2
    simp only [List.mem_map, List.mem_range] at h1 h2
    obtain ⟨u, hu, rfl⟩ := h1
    obtain ⟨v, hv, he⟩ := h2
    have ha' := (selBl_sub ha).1
    have h3 := blkStart_succ ha' (x := x)
    have h4 := blkStart_mono (x := x) (μ := μ) (show a + 1 ≤ b by omega)
    omega

/-- The selected coordinates of a key are in range, when the blocks of a restricted key sum to the
dimension. -/
theorem selCo_lt {key : ℕ × Bool} (hsum : key.2 = true → (blocksT x key.1).sum = dimT x key.1)
    {k : ℕ} (hk : k ∈ selCo x S key) : k < dimT x key.1 := by
  obtain ⟨μ, r⟩ := key
  cases r
  · simpa [selCo] using hk
  · obtain ⟨α, hα, -, h2⟩ := mem_selCo_restr.1 hk
    have h3 := blkStart_add_le (x := x) (selBl_sub hα).1
    have h4 : (blocksT x μ).sum = dimT x μ := hsum rfl
    show k < dimT x μ
    omega

theorem selCo_length_le {key : ℕ × Bool}
    (hsum : key.2 = true → (blocksT x key.1).sum = dimT x key.1) :
    (selCo x S key).length ≤ dimT x key.1 := by
  have hsub : (selCo x S key).toFinset ⊆ Finset.range (dimT x key.1) := fun k hk =>
    Finset.mem_range.2 (selCo_lt hsum (List.mem_toFinset.1 hk))
  rw [← List.toFinset_card_of_nodup (selCo_nodup key)]
  exact (Finset.card_le_card hsub).trans (Finset.card_range _).le

end Sel

end GroupIso.Deg2.Alg3
