import GroupIso.Deg2.W4Bridge.NatLin

/-!
# The natural modules of a classical core: list bookkeeping

Facts about the list `natBlocks` of natural modules computed by `nmAlg`
(`Deg2/W4Bridge/NatAlg.lean`; `thm:deg3`). Not a numbered environment; all proved.

* `mem_natBlocks`: the natural modules are the summands of the decompositions of the active
  factors;
* `natBlocks_filter`: the natural modules of the active factor `i` are, in order, the summands of
  its decomposition;
* `blkIdxOf`: the indices of the natural modules of the factor `i`, and their properties.
-/

namespace GroupIso.W4Bridge

open GroupIso.GroupIsoSec.ModAlg

theorem map_getD_filter_range {α : Type*} (d : α) (P : α → Bool) :
    ∀ l : List α, ((List.range l.length).filter (fun k => P (l.getD k d))).map
      (fun k => l.getD k d) = l.filter P
  | [] => by simp
  | a :: l => by
    have ih := map_getD_filter_range d P l
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
    rw [List.filter_cons]
    split_ifs with h
    · simp only [List.map_cons, List.getD_cons_zero, List.map_map, Function.comp_def,
        List.getD_cons_succ]
      rw [ih]
    · simp only [List.map_map, Function.comp_def, List.getD_cons_succ]
      rw [ih]

theorem mem_actIdx {x : NmIn} {i : ℕ} : i ∈ actIdx x ↔ i < x.2.1.length ∧ x.2.2.2.1.getD i 0 = 0 := by
  simp [actIdx]

theorem actIdx_nodup (x : NmIn) : (actIdx x).Nodup := List.nodup_range.filter _

theorem mem_blocksAt {i : ℕ} {st : DState} {ib : ℕ × List FVec} :
    ib ∈ blocksAt i st ↔ ∃ j < st.2.2, ib = (i, blkOf st j) := by
  simp only [blocksAt, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

/-- The natural modules are the summands of the decompositions of the active factors. -/
theorem mem_natBlocks {x : NmIn} {ib : ℕ × List FVec} :
    ib ∈ natBlocks x ↔ ib.1 ∈ actIdx x ∧ ∃ j < (facDec x ib.1).2.2, ib.2 = blkOf (facDec x ib.1) j := by
  simp only [natBlocks, List.mem_flatMap, mem_blocksAt]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨hi, j, hj, rfl⟩
  · rintro ⟨hi, j, hj, he⟩
    exact ⟨ib.1, hi, j, hj, Prod.ext rfl he⟩

theorem filter_flatMap_nodup {f : ℕ → List (ℕ × List FVec)} (hf : ∀ i, ∀ ib ∈ f i, ib.1 = i)
    (i : ℕ) : ∀ l : List ℕ, l.Nodup →
      (l.flatMap f).filter (fun ib => ib.1 == i) = if i ∈ l then f i else []
  | [], _ => by simp
  | i' :: l, hnd => by
    rw [List.flatMap_cons, List.filter_append, filter_flatMap_nodup hf i l hnd.of_cons]
    have hfi : (f i').filter (fun ib => ib.1 == i) = if i' = i then f i' else [] := by
      split_ifs with h
      · subst h
        rw [List.filter_eq_self]; intro ib hib; simp [hf _ ib hib]
      · rw [List.filter_eq_nil_iff]; intro ib hib; simp [hf _ ib hib, h]
    rw [hfi]
    by_cases h : i' = i
    · subst h
      have : i' ∉ l := (List.nodup_cons.1 hnd).1
      simp [this]
    · have h' : ¬ i = i' := fun e => h e.symm
      simp only [h, ite_false, List.nil_append, List.mem_cons, h', false_or]

/-- **The natural modules of the active factor `i`** are the summands of its decomposition, in
order. -/
theorem natBlocks_filter (x : NmIn) (i : ℕ) :
    (natBlocks x).filter (fun ib => ib.1 == i) =
      if i ∈ actIdx x then blocksAt i (facDec x i) else [] :=
  filter_flatMap_nodup (fun i ib hib => by obtain ⟨j, -, rfl⟩ := mem_blocksAt.1 hib; rfl) i _
    (actIdx_nodup x)

/-- The indices of the natural modules of the factor `i`. -/
def blkIdxOf (x : NmIn) (i : ℕ) : List ℕ :=
  (List.range (natBlocks x).length).filter fun k => ((natBlocks x).getD k (0, [])).1 == i

theorem map_blkIdxOf (x : NmIn) (i : ℕ) :
    (blkIdxOf x i).map (fun k => (natBlocks x).getD k (0, [])) =
      if i ∈ actIdx x then blocksAt i (facDec x i) else [] := by
  rw [← natBlocks_filter]
  exact map_getD_filter_range (0, []) (fun ib => ib.1 == i) (natBlocks x)

theorem lt_of_mem_blkIdxOf {x : NmIn} {i k : ℕ} (h : k ∈ blkIdxOf x i) :
    k < (natBlocks x).length := by
  simp only [blkIdxOf, List.mem_filter, List.mem_range] at h; exact h.1

theorem fst_of_mem_blkIdxOf {x : NmIn} {i k : ℕ} (h : k ∈ blkIdxOf x i) :
    ((natBlocks x).getD k (0, [])).1 = i := by
  simp only [blkIdxOf, List.mem_filter, List.mem_range, beq_iff_eq] at h; exact h.2

end GroupIso.W4Bridge
