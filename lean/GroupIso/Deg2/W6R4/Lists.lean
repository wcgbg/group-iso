import GroupIso.Deg2.W6R4.Alg

/-!
# Step L2: list bookkeeping of the recognition algorithm

Facts about the lists computed by the recognition algorithm (`Deg2/W6R4/Alg.lean`) that do not
depend on the group: first indices with a property, the labels and their argument spaces, the
representatives of an equivalence, and the indexing of the factor generators. Not a numbered
environment; all proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.Deg2.R4b
  GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.MatrixGroup.W3Coords GroupIso.W4Bridge GroupIso.W5R4

/-! ### First indices -/

theorem mem_filter_range {P : ℕ → Bool} {n m : ℕ} : m ∈ (List.range n).filter P ↔ m < n ∧ P m := by
  simp

theorem headD_map_succ (l : List ℕ) (d : ℕ) : (l.map Nat.succ).headD (d + 1) = l.headD d + 1 := by
  cases l <;> rfl

/-- The head of `filter P (range n)` is the least index with `P`. -/
theorem head_filter_range (P : ℕ → Bool) {n k : ℕ} (hk : k < n) (hP : P k = true) :
    ((List.range n).filter P).headD k ≤ k ∧ ((List.range n).filter P).headD k < n ∧
      P (((List.range n).filter P).headD k) = true ∧
      ∀ m < ((List.range n).filter P).headD k, P m = false := by
  induction n generalizing P k with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ_eq_map, List.filter_cons]
    by_cases h0 : P 0 = true
    · simp only [h0, ↓reduceIte, List.headD_cons]
      exact ⟨Nat.zero_le _, Nat.succ_pos _, trivial, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    · have h0' : P 0 = false := by simpa using h0
      have hk0 : k ≠ 0 := by rintro rfl; exact h0 hP
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp only [h0', Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_map, Nat.succ_eq_add_one, headD_map_succ]
      have ih' := ih (P := P ∘ Nat.succ) (k := k') (by omega) hP
      refine ⟨by omega, by omega, ih'.2.2.1, fun m hm => ?_⟩
      rcases m with _ | m
      · exact h0'
      · exact ih'.2.2.2 m (by omega)

/-- The head of `filter P (range k)` with default `k`: the least index below `k` with `P`, or
`k`. -/
theorem head_filter_range_self (P : ℕ → Bool) (k : ℕ) :
    ((List.range k).filter P).headD k ≤ k ∧
      (((List.range k).filter P).headD k < k → P (((List.range k).filter P).headD k) = true) ∧
      ∀ m < ((List.range k).filter P).headD k, P m = false := by
  by_cases h : ∃ m < k, P m = true
  · obtain ⟨m, hm, hPm⟩ := h
    have := head_filter_range P hm hPm
    have e : ((List.range k).filter P).headD k = ((List.range k).filter P).headD m := by
      have hne : (List.range k).filter P ≠ [] := by
        intro he
        have : m ∈ (List.range k).filter P := mem_filter_range.2 ⟨hm, hPm⟩
        rw [he] at this; simp at this
      obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
      rw [hl]; rfl
    rw [e]
    exact ⟨by omega, fun _ => this.2.2.1, this.2.2.2⟩
  · push Not at h
    have hnil : (List.range k).filter P = [] := by
      rw [List.filter_eq_nil_iff]
      intro m hm
      have := h m (List.mem_range.1 hm)
      simpa using this
    rw [hnil, List.headD_nil]
    exact ⟨le_refl _, fun h => absurd h (lt_irrefl _), fun m hm => by
      have := h m hm; simpa using this⟩

/-- The first position `a` in a list `l` with `l[a] = v`, when `v ∈ l`. -/
theorem head_filter_idx {l : List ℕ} {v : ℕ} (hv : v ∈ l) :
    ((List.range l.length).filter fun a => l.getD a 0 == v).headD 0 < l.length ∧
      l.getD (((List.range l.length).filter fun a => l.getD a 0 == v).headD 0) 0 = v := by
  obtain ⟨a, ha, hav⟩ := List.getElem_of_mem hv
  have hP : (fun b => l.getD b 0 == v) a = true := by
    show (l.getD a 0 == v) = true
    rw [List.getD_eq_getElem _ _ ha, hav, beq_self_eq_true]
  have h := head_filter_range (fun b => l.getD b 0 == v) ha hP
  have e : ((List.range l.length).filter fun b => l.getD b 0 == v).headD 0 =
      ((List.range l.length).filter fun b => l.getD b 0 == v).headD a := by
    have hne : (List.range l.length).filter (fun b => l.getD b 0 == v) ≠ [] := by
      intro he
      have : a ∈ (List.range l.length).filter (fun b => l.getD b 0 == v) :=
        mem_filter_range.2 ⟨ha, hP⟩
      rw [he] at this; simp at this
    obtain ⟨c, l', hl⟩ := List.exists_cons_of_ne_nil hne
    rw [hl]; rfl
  rw [e]
  exact ⟨h.2.1, by simpa using h.2.2.1⟩

/-! ### Labels -/

theorem eqLab_iff (a b : ℕ × Bool) : eqLab a b = true ↔ a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp [eqLab, Prod.ext_iff]

variable (ordA : PermGrp → ℕ) (x : NmIn)

/-- The argument space of the label of `k`: the least natural module with the same label. -/
theorem lbk_spec {k : ℕ} (hk : k < nbk x) :
    lbk ordA x k ≤ k ∧ lbk ordA x k < nbk x ∧ labB ordA x (lbk ordA x k) = labB ordA x k ∧
      ∀ m < lbk ordA x k, labB ordA x m ≠ labB ordA x k := by
  have h := head_filter_range (fun k' => eqLab (labB ordA x k') (labB ordA x k)) hk
    ((eqLab_iff _ _).2 rfl)
  refine ⟨h.1, h.2.1, (eqLab_iff _ _).1 h.2.2.1, fun m hm he => ?_⟩
  have := h.2.2.2 m hm
  rw [(eqLab_iff _ _).2 he] at this
  exact absurd this (by simp)

theorem lbk_eq_of_labB {k k' : ℕ} (hk : k < nbk x) (hk' : k' < nbk x)
    (h : labB ordA x k' = labB ordA x k) : lbk ordA x k' = lbk ordA x k := by
  have h1 := lbk_spec ordA x hk
  have h2 := lbk_spec ordA x hk'
  rw [h] at h2
  rcases lt_trichotomy (lbk ordA x k') (lbk ordA x k) with hlt | heq | hgt
  · exact absurd h2.2.2.1 (h1.2.2.2 _ hlt)
  · exact heq
  · exact absurd h1.2.2.1 (h2.2.2.2 _ hgt)

theorem lbk_lbk {k : ℕ} (hk : k < nbk x) : lbk ordA x (lbk ordA x k) = lbk ordA x k :=
  lbk_eq_of_labB ordA x hk (lbk_spec ordA x hk).2.1 (lbk_spec ordA x hk).2.2.1

theorem mem_labBlks {k : ℕ} : k ∈ labBlks ordA x ↔ k < nbk x ∧ lbk ordA x k = k := by
  unfold labBlks; simp

theorem lbk_mem_labBlks {k : ℕ} (hk : k < nbk x) : lbk ordA x k ∈ labBlks ordA x :=
  (mem_labBlks ordA x).2 ⟨(lbk_spec ordA x hk).2.1, lbk_lbk ordA x hk⟩

theorem labBlks_nodup : (labBlks ordA x).Nodup := List.nodup_range.filter _

/-- The label index of `k` points to the argument space of its label. -/
theorem labIdx_spec {k : ℕ} (hk : k < nbk x) :
    labIdx ordA x k < (labBlks ordA x).length ∧
      (labBlks ordA x).getD (labIdx ordA x k) 0 = lbk ordA x k := by
  unfold labIdx
  exact head_filter_idx (lbk_mem_labBlks ordA x hk)

theorem labs_nodup : ((labBlks ordA x).map (labB ordA x)).Nodup := by
  rw [List.nodup_map_iff_inj_on (labBlks_nodup ordA x)]
  intro k hk k' hk' he
  obtain ⟨hk1, hk2⟩ := (mem_labBlks ordA x).1 hk
  obtain ⟨hk1', hk2'⟩ := (mem_labBlks ordA x).1 hk'
  have h3 := lbk_eq_of_labB ordA x hk1' hk1 he
  omega

theorem getD_labBlks_lt {a : ℕ} (ha : a < (labBlks ordA x).length) :
    (labBlks ordA x).getD a 0 < nbk x := by
  rw [List.getD_eq_getElem _ _ ha]
  exact ((mem_labBlks ordA x).1 (List.getElem_mem ha)).1

theorem lbk_getD_labBlks {a : ℕ} (ha : a < (labBlks ordA x).length) :
    lbk ordA x ((labBlks ordA x).getD a 0) = (labBlks ordA x).getD a 0 := by
  rw [List.getD_eq_getElem _ _ ha]
  exact ((mem_labBlks ordA x).1 (List.getElem_mem ha)).2

/-- The label index of an argument space is its position. -/
theorem labIdx_getD_labBlks {a : ℕ} (ha : a < (labBlks ordA x).length) :
    labIdx ordA x ((labBlks ordA x).getD a 0) = a := by
  have hk := getD_labBlks_lt ordA x ha
  obtain ⟨h1, h2⟩ := labIdx_spec ordA x hk
  have h3 := lbk_getD_labBlks ordA x ha
  rw [h3] at h2
  generalize labIdx ordA x ((labBlks ordA x).getD a 0) = b at h1 h2 ⊢
  generalize hL : labBlks ordA x = L at h1 h2 ha
  have hnd : L.Nodup := hL ▸ labBlks_nodup ordA x
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ ha] at h2
  exact (hnd.getElem_inj_iff).1 h2

/-! ### Representatives of the factors -/

/-- **The representatives**, for a same-factor test that is the equality of a function `F` on the
natural modules. -/
theorem repOf_spec {F : ℕ → ℕ}
    (hS : ∀ k < nbk x, ∀ k' < k, same ordA x k' k = true ↔ F k' = F k) {k : ℕ}
    (hk : k < nbk x) :
    repOf ordA x k ≤ k ∧ F (repOf ordA x k) = F k ∧ ∀ m < repOf ordA x k, F m ≠ F k := by
  have h := head_filter_range_self (fun k' => same ordA x k' k) k
  unfold repOf
  refine ⟨h.1, ?_, fun m hm he => ?_⟩
  · rcases lt_or_eq_of_le h.1 with hlt | heq
    · exact (hS k hk _ hlt).1 (h.2.1 hlt)
    · rw [heq]
  · have := h.2.2 m hm
    have hm' : m < k := by omega
    rw [(hS k hk m hm').2 he] at this
    exact absurd this (by simp)

theorem repOf_eq_of {F : ℕ → ℕ}
    (hS : ∀ k < nbk x, ∀ k' < k, same ordA x k' k = true ↔ F k' = F k) {k k' : ℕ}
    (hk : k < nbk x) (hk' : k' < nbk x) (h : F k' = F k) : repOf ordA x k' = repOf ordA x k := by
  have h1 := repOf_spec ordA x hS hk
  have h2 := repOf_spec ordA x hS hk'
  rw [h] at h2
  rcases lt_trichotomy (repOf ordA x k') (repOf ordA x k) with hlt | heq | hgt
  · exact absurd h2.2.1 (h1.2.2 _ hlt)
  · exact heq
  · exact absurd h1.2.1 (h2.2.2 _ hgt)

theorem repOf_lt {F : ℕ → ℕ}
    (hS : ∀ k < nbk x, ∀ k' < k, same ordA x k' k = true ↔ F k' = F k) {k : ℕ}
    (hk : k < nbk x) : repOf ordA x k < nbk x :=
  lt_of_le_of_lt (repOf_spec ordA x hS hk).1 hk

theorem repOf_repOf {F : ℕ → ℕ}
    (hS : ∀ k < nbk x, ∀ k' < k, same ordA x k' k = true ↔ F k' = F k) {k : ℕ}
    (hk : k < nbk x) : repOf ordA x (repOf ordA x k) = repOf ordA x k :=
  repOf_eq_of ordA x hS hk (repOf_lt ordA x hS hk) (repOf_spec ordA x hS hk).2.1

theorem mem_reps {k : ℕ} : k ∈ reps ordA x ↔ k < nbk x ∧ repOf ordA x k = k := by
  unfold reps; simp

theorem reps_nodup : (reps ordA x).Nodup := List.nodup_range.filter _

theorem repOf_mem_reps {F : ℕ → ℕ}
    (hS : ∀ k < nbk x, ∀ k' < k, same ordA x k' k = true ↔ F k' = F k) {k : ℕ}
    (hk : k < nbk x) : repOf ordA x k ∈ reps ordA x :=
  (mem_reps ordA x).2 ⟨repOf_lt ordA x hS hk, repOf_repOf ordA x hS hk⟩

/-- The factor of `k` points to its representative. -/
theorem jOf_spec {F : ℕ → ℕ}
    (hS : ∀ k < nbk x, ∀ k' < k, same ordA x k' k = true ↔ F k' = F k) {k : ℕ}
    (hk : k < nbk x) :
    jOf ordA x k < nfac ordA x ∧ repJ ordA x (jOf ordA x k) = repOf ordA x k := by
  unfold jOf repJ nfac
  exact head_filter_idx (repOf_mem_reps ordA x hS hk)

theorem repJ_lt {j : ℕ} (hj : j < nfac ordA x) : repJ ordA x j < nbk x := by
  unfold repJ
  rw [List.getD_eq_getElem _ _ hj]
  exact ((mem_reps ordA x).1 (List.getElem_mem hj)).1

theorem repOf_repJ {j : ℕ} (hj : j < nfac ordA x) : repOf ordA x (repJ ordA x j) = repJ ordA x j := by
  unfold repJ
  rw [List.getD_eq_getElem _ _ hj]
  exact ((mem_reps ordA x).1 (List.getElem_mem hj)).2

theorem jOf_repJ {F : ℕ → ℕ}
    (hS : ∀ k < nbk x, ∀ k' < k, same ordA x k' k = true ↔ F k' = F k) {j : ℕ}
    (hj : j < nfac ordA x) : jOf ordA x (repJ ordA x j) = j := by
  obtain ⟨h1, h2⟩ := jOf_spec ordA x hS (repJ_lt ordA x hj)
  rw [repOf_repJ ordA x hj] at h2
  generalize jOf ordA x (repJ ordA x j) = b at h1 h2 ⊢
  unfold repJ nfac at *
  generalize hL : reps ordA x = L at h1 h2 hj
  have hnd : L.Nodup := hL ▸ reps_nodup ordA x
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hj] at h2
  exact (hnd.getElem_inj_iff).1 h2

theorem repJ_injective {j j' : ℕ} (hj : j < nfac ordA x) (hj' : j' < nfac ordA x)
    (h : repJ ordA x j = repJ ordA x j') : j = j' := by
  unfold repJ at h
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at h
  exact ((reps_nodup ordA x).getElem_inj_iff).1 h

/-! ### The factor generators -/

theorem length_gensIdx : (gensIdx ordA x).length = nfac ordA x * ngen x := by
  unfold gensIdx
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]

theorem flatMap_range_pairs (n m : ℕ) :
    (List.range n).flatMap (fun j => (List.range m).map fun g => (j, g)) =
      (List.range (n * m)).map fun t => (t / m, t % m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · refine List.map_congr_left fun g hg => ?_
      have hg' := List.mem_range.1 hg
      simp only [Function.comp_apply, Prod.mk.injEq]
      constructor
      · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hg', zero_add]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg']

theorem getD_gensIdx {j g : ℕ} (hj : j < nfac ordA x) (hg : g < ngen x) :
    (gensIdx ordA x).getD (j * ngen x + g) (0, 0) = (j, g) := by
  unfold gensIdx
  rw [flatMap_range_pairs]
  have hlt : j * ngen x + g < nfac ordA x * ngen x := by
    calc j * ngen x + g < j * ngen x + ngen x := by omega
      _ = (j + 1) * ngen x := by ring
      _ ≤ nfac ordA x * ngen x := Nat.mul_le_mul_right _ hj
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range]
  have hm : 0 < ngen x := by omega
  simp only [Prod.mk.injEq]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hg, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]

end GroupIso.W6R4
