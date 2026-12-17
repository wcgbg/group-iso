import GroupIso.Deg2.Cl2.MergeAlg

/-!
# The merge of the classical solver: index bookkeeping

Facts about the renumbering of the argument spaces in `W3Cl.mgAlg` (`Cl2/MergeAlg.lean`), for the
proof of `Cl2.merge_rewrite` (`sec:deg2-classical`, `app:classical-transporter`):

* the kept spaces `keepOf md n` are the spaces below `n` that are not removed, in increasing
  order, and the new index `posOf md a` of a kept space `a` is its position in that list;
* for correct merge data (`MergeOK`), every entry `(k, i, T)` is a dual pair, its partner `i` is
  kept, and `V_i` and `V_k` have the same dimension (`T` is invertible).
-/

namespace GroupIso.Deg2.W3Cl

open GroupIso.Deg2.Cl2

/-! ### Kept spaces and new indices -/

section Keep

variable (md : MergeData)

theorem mem_keepOf {n a : ℕ} : a ∈ keepOf md n ↔ a < n ∧ remB md a = false := by
  simp [keepOf]

theorem keepOf_nodup (n : ℕ) : (keepOf md n).Nodup :=
  (List.nodup_range).filter _

theorem keepOf_split {n a : ℕ} (h : a < n) (ha : remB md a = false) :
    ∃ rest, keepOf md n = keepOf md a ++ a :: rest := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  refine ⟨((List.range k).map fun j => a + 1 + j).filter fun b => !remB md b, ?_⟩
  rw [keepOf, show a + k + 1 = a + (k + 1) by omega, List.range_add, List.range_succ_eq_map,
    List.filter_append, List.map_cons, List.map_map, List.filter_cons]
  simp only [ha, Bool.not_false, ite_true, Nat.add_zero]
  refine congrArg (fun l => keepOf md a ++ a :: l) ?_
  congr 2
  funext j
  simp only [Function.comp_apply]
  omega

theorem posOf_lt {n a : ℕ} (h : a < n) (ha : remB md a = false) :
    posOf md a < (keepOf md n).length := by
  obtain ⟨rest, hr⟩ := keepOf_split md h ha
  rw [hr, posOf, List.length_append, List.length_cons]
  omega

theorem getElem_posOf {n a : ℕ} (h : a < n) (ha : remB md a = false) :
    (keepOf md n)[posOf md a]'(posOf_lt md h ha) = a := by
  obtain ⟨rest, hr⟩ := keepOf_split md h ha
  have : ∀ l : List ℕ, l = keepOf md a ++ a :: rest → ∀ hl : posOf md a < l.length,
      l[posOf md a] = a := by
    rintro l rfl hl
    rw [List.getElem_append_right (by simp [posOf])]
    simp [posOf]
  exact this _ hr _

theorem keepOf_getElem_mem {n a' : ℕ} (h : a' < (keepOf md n).length) :
    (keepOf md n)[a'] < n ∧ remB md (keepOf md n)[a'] = false :=
  (mem_keepOf md).1 (List.getElem_mem h)

theorem posOf_getElem {n a' : ℕ} (h : a' < (keepOf md n).length) :
    posOf md (keepOf md n)[a'] = a' := by
  obtain ⟨h1, h2⟩ := keepOf_getElem_mem md h
  have hp := posOf_lt md h1 h2
  have e := getElem_posOf md h1 h2
  exact (List.Nodup.getElem_inj_iff (keepOf_nodup md n)).1 e

theorem keepL_getD {α : Type} {n a' : ℕ} (l : List α) (dflt dflt' : α)
    (h : a' < (keepOf md n).length) :
    (keepL md n l dflt).getD a' dflt' = l.getD (keepOf md n)[a'] dflt := by
  rw [keepL, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]

theorem keepL_getD_of_le {α : Type} {n a' : ℕ} (l : List α) (dflt dflt' : α)
    (h : (keepOf md n).length ≤ a') : (keepL md n l dflt).getD a' dflt' = dflt' := by
  rw [keepL, List.getD_eq_default _ _ (by simpa using h)]

theorem length_keepL {α : Type} (n : ℕ) (l : List α) (dflt : α) :
    (keepL md n l dflt).length = (keepOf md n).length := by
  simp [keepL]

end Keep

/-! ### Correct merge data -/

section MergeData

variable {I : ClassicalQTMTInst} {md : MergeData}

theorem remB_iff {a : ℕ} : remB md a = true ↔ ∃ e ∈ md, e.1 = a := by
  simp [remB, ksOf]

theorem entOf_spec {a : ℕ} (ha : remB md a = true) : entOf md a ∈ md ∧ (entOf md a).1 = a := by
  obtain ⟨e, he, rfl⟩ := remB_iff.1 ha
  have hne : md.filter (fun e' => e'.1 == e.1) ≠ [] := by
    intro h0
    have : e ∈ md.filter (fun e' => e'.1 == e.1) := List.mem_filter.2 ⟨he, by simp⟩
    rw [h0] at this
    simp at this
  obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil hne
  have hx : x ∈ md.filter (fun e' => e'.1 == e.1) := by rw [hxl]; exact List.mem_cons_self ..
  rw [entOf, hxl, List.headD_cons]
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
  exact ⟨h1, by simpa using h2⟩

theorem dualPair_of_mem (hmd : MergeOK I md) {e : ℕ × ℕ × FMat} (he : e ∈ md) :
    DualPair I e.1 e.2.1 :=
  (hmd.1 e.1 e.2.1).2 ⟨e.2.2, he⟩

theorem remB_partner (hmd : MergeOK I md) {e : ℕ × ℕ × FMat} (he : e ∈ md) :
    remB md e.2.1 = false := by
  by_contra h
  obtain ⟨e', he', h'⟩ := remB_iff.1 (Bool.eq_true_of_not_eq_false h)
  have h1 := (dualPair_of_mem hmd he').2.2.1
  have h2 := (dualPair_of_mem hmd he).2.2.2
  rw [h'] at h1
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem lt_of_remB (hmd : MergeOK I md) {a : ℕ} (ha : remB md a = true) :
    a < I.qtmt.dims.length := by
  obtain ⟨e, he, rfl⟩ := remB_iff.1 ha
  exact (dualPair_of_mem hmd he).1

theorem partner_lt (hmd : MergeOK I md) {e : ℕ × ℕ × FMat} (he : e ∈ md) :
    e.2.1 < I.qtmt.dims.length :=
  (dualPair_of_mem hmd he).2.1

/-- The two spaces of a merge entry have the same dimension: `T` is invertible. -/
theorem dim_partner (hp : I.qtmt.field.p.Prime) (hmd : MergeOK I md) {e : ℕ × ℕ × FMat}
    (he : e ∈ md) : I.qtmt.d e.2.1 = I.qtmt.d e.1 := by
  have : Fact I.qtmt.field.p.Prime := ⟨hp⟩
  obtain ⟨⟨T', h1, h2⟩, -⟩ := hmd.2.2 e he
  set T := decMat (decFp I.qtmt.field.p) (I.qtmt.d e.2.1) (I.qtmt.d e.1) e.2.2
  have := LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap (Matrix.toLin' T) (Matrix.toLin' T')
    (by rw [← Matrix.toLin'_mul, h2, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, h1, Matrix.toLin'_one]))
  simpa [Module.finrank_fin_fun] using this.symm

end MergeData

end GroupIso.Deg2.W3Cl
