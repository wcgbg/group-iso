import GroupIso.MatrixGroup.AltReal.Defs

/-!
# `app:matrix-alternating-realization`: the pair orbits

`app:matrix-alternating-realization` ("For each proposed image of one letter, take its pair orbit under the two
letter actions on `[a] × [a]`. An orbit is the graph of an intertwining bijection ..."). If the
letter actions `τ_q = π σ_q π⁻¹` of the conjugated generators are conjugate to the letter actions
`σ_q` of the generators by a permutation `π`, and the `σ_q` move `0` to every letter, then the pair
orbit of `(0, π 0)` computed by `pairOrb` is the graph of `π`, and `psiOf` reads `π` from it
(`permRep_psiOf_pairOrb`).
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup

section Pairs

variable {a : ℕ} {σs τs : List (List ℕ)} {π : Equiv.Perm (Fin a)} {σf : ℕ → Equiv.Perm (Fin a)}

theorem mem_allPairs (ij : ℕ × ℕ) : ij ∈ allPairs a ↔ ij.1 < a ∧ ij.2 < a := by
  obtain ⟨i, j⟩ := ij
  simp [allPairs]

theorem pMem_iff (P : List (ℕ × ℕ)) (ij : ℕ × ℕ) : pMem P ij = true ↔ ij ∈ P := by
  obtain ⟨i, j⟩ := ij
  simp only [pMem, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl, rfl⟩; exact h
  · intro h; exact ⟨(i, j), h, rfl, rfl⟩

theorem pHit_iff (P : List (ℕ × ℕ)) (ij : ℕ × ℕ) :
    pHit σs τs P ij = true ↔ ∃ q < σs.length, ∃ xy ∈ P,
      (σs.getD q []).getD xy.1 0 = ij.1 ∧ (τs.getD q []).getD xy.2 0 = ij.2 := by
  simp only [pHit, pImg, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]

theorem mem_pairStep (P : List (ℕ × ℕ)) (ij : ℕ × ℕ) :
    ij ∈ pairStep a σs τs P ↔ ij ∈ allPairs a ∧ (ij ∈ P ∨ ∃ q < σs.length, ∃ xy ∈ P,
      (σs.getD q []).getD xy.1 0 = ij.1 ∧ (τs.getD q []).getD xy.2 0 = ij.2) := by
  simp only [pairStep, List.mem_filter, Bool.or_eq_true, pMem_iff, pHit_iff]

/-- The pairs of the list lie on the graph of `π`. -/
def OnGraph (π : Equiv.Perm (Fin a)) (P : List (ℕ × ℕ)) : Prop :=
  ∀ xy ∈ P, ∃ x : Fin a, xy = ((x : ℕ), (π x : ℕ))

/-- The letters `x` with `(x, π x)` in the list. -/
noncomputable def graphSet (π : Equiv.Perm (Fin a)) (P : List (ℕ × ℕ)) : Finset (Fin a) := by
  classical
  exact Finset.univ.filter fun x : Fin a => ((x : ℕ), (π x : ℕ)) ∈ P

theorem mem_graphSet (P : List (ℕ × ℕ)) (x : Fin a) :
    x ∈ graphSet π P ↔ ((x : ℕ), (π x : ℕ)) ∈ P := by
  classical
  simp [graphSet]

variable (hστ : ∀ q < σs.length, PermRep a (σs.getD q []) (σf q) ∧
  PermRep a (τs.getD q []) (π * σf q * π⁻¹))
include hστ

theorem onGraph_step {P : List (ℕ × ℕ)} (hP : OnGraph π P) : OnGraph π (pairStep a σs τs P) := by
  intro ij hij
  rcases ((mem_pairStep P ij).1 hij).2 with h | ⟨q, hq, xy, hxy, h1, h2⟩
  · exact hP ij h
  · obtain ⟨y, rfl⟩ := hP xy hxy
    refine ⟨σf q y, Prod.ext ?_ ?_⟩
    · rw [← h1, (hστ q hq).1.2 y]
    · rw [← h2, (hστ q hq).2.2 (π y)]
      simp

theorem mem_graphSet_step {P : List (ℕ × ℕ)} (hP : OnGraph π P) (x : Fin a) :
    x ∈ graphSet π (pairStep a σs τs P) ↔
      x ∈ graphSet π P ∨ ∃ q < σs.length, ∃ y ∈ graphSet π P, σf q y = x := by
  rw [mem_graphSet, mem_pairStep, mem_graphSet, mem_allPairs]
  simp only [Fin.is_lt, and_self, true_and]
  refine or_congr Iff.rfl ⟨fun ⟨q, hq, xy, hxy, h1, _⟩ => ?_, fun ⟨q, hq, y, hy, hyx⟩ => ?_⟩
  · obtain ⟨y, rfl⟩ := hP xy hxy
    refine ⟨q, hq, y, (mem_graphSet P y).2 hxy, Fin.ext ?_⟩
    rw [← h1, (hστ q hq).1.2 y]
  · refine ⟨q, hq, ((y : ℕ), (π y : ℕ)), (mem_graphSet P y).1 hy, ?_, ?_⟩
    · rw [(hστ q hq).1.2 y, hyx]
    · rw [(hστ q hq).2.2 (π y)]
      simp [hyx]

/-- **The pair orbit is the graph of `π`** (`app:matrix-alternating-realization`), when the `σ_q` move `0` to every
letter. -/
theorem permRep_psiOf_pairOrb (ha : 0 < a)
    (htr : ∀ R : Finset (Fin a), (⟨0, ha⟩ : Fin a) ∈ R →
      (∀ q < σs.length, ∀ y ∈ R, σf q y ∈ R) → R = Finset.univ) :
    PermRep a (psiOf a (pairOrb a σs τs (π ⟨0, ha⟩))) π := by
  set P0 := (allPairs a).filter fun ij => ij.1 == 0 && ij.2 == (π ⟨0, ha⟩ : ℕ) with hP0
  have hP0g : OnGraph π P0 := by
    intro xy hxy
    simp only [hP0, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hxy
    exact ⟨⟨0, ha⟩, Prod.ext hxy.2.1 hxy.2.2⟩
  have h0 : (⟨0, ha⟩ : Fin a) ∈ graphSet π P0 := by
    rw [mem_graphSet, hP0, List.mem_filter, mem_allPairs]
    simp [ha]
  -- the iterates
  set Pt : ℕ → List (ℕ × ℕ) := fun t => (pairStep a σs τs)^[t] P0 with hPt
  have hg : ∀ t, OnGraph π (Pt t) := by
    intro t
    induction t with
    | zero => exact hP0g
    | succ t ih =>
      simp only [hPt, Function.iterate_succ_apply']
      exact onGraph_step hστ ih
  have hstep : ∀ t, Pt (t + 1) = pairStep a σs τs (Pt t) := fun t => by
    simp only [hPt, Function.iterate_succ_apply']
  have hmono : ∀ t, graphSet π (Pt t) ⊆ graphSet π (Pt (t + 1)) := fun t x hx => by
    rw [hstep, mem_graphSet_step hστ (hg t)]; exact Or.inl hx
  have hgrow : ∀ t, graphSet π (Pt t) = Finset.univ ∨ t + 1 ≤ (graphSet π (Pt t)).card := by
    intro t
    induction t with
    | zero =>
      right
      exact Finset.card_pos.2 ⟨_, h0⟩
    | succ t ih =>
      rcases ih with h | h
      · left
        exact Finset.eq_univ_of_forall fun x => hmono t (h ▸ Finset.mem_univ x)
      · by_cases heq : graphSet π (Pt (t + 1)) = graphSet π (Pt t)
        · -- closed, hence everything
          left
          rw [heq]
          refine htr _ ?_ fun q hq y hy => ?_
          · have : ∀ s, (⟨0, ha⟩ : Fin a) ∈ graphSet π (Pt s) := by
              intro s
              induction s with
              | zero => exact h0
              | succ s ihs => exact hmono s ihs
            exact this t
          · rw [← heq, hstep, mem_graphSet_step hστ (hg t)]
            exact Or.inr ⟨q, hq, y, hy, rfl⟩
        · right
          have hss : graphSet π (Pt t) ⊂ graphSet π (Pt (t + 1)) :=
            Finset.ssubset_iff_subset_ne.2 ⟨hmono t, Ne.symm heq⟩
          have := Finset.card_lt_card hss
          omega
  have hle : a - 1 ≤ a * a := (Nat.sub_le a 1).trans (Nat.le_mul_of_pos_left a ha)
  have hall : graphSet π (Pt (a * a)) = Finset.univ := by
    have hmono' : ∀ s t, s ≤ t → graphSet π (Pt s) ⊆ graphSet π (Pt t) := by
      intro s t hst
      induction t with
      | zero => rw [Nat.le_zero.1 hst]
      | succ t ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hst) with h | h
        · exact (ih (Nat.lt_succ_iff.1 h)).trans (hmono t)
        · rw [h]
    rcases hgrow (a - 1) with h | h
    · exact Finset.eq_univ_of_forall fun x =>
        hmono' (a - 1) (a * a) hle (h ▸ Finset.mem_univ x)
    · have hc : (graphSet π (Pt (a - 1))).card = a := by
        have := Finset.card_le_univ (graphSet π (Pt (a - 1)))
        simp only [Fintype.card_fin] at this
        omega
      have : graphSet π (Pt (a - 1)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hc, Fintype.card_fin])
      exact Finset.eq_univ_of_forall fun x =>
        hmono' (a - 1) (a * a) hle (this ▸ Finset.mem_univ x)
  -- reading `π`
  have hfold : pairOrb a σs τs (π ⟨0, ha⟩) = Pt (a * a) := by
    simp only [pairOrb, hPt, ← hP0]
    rw [Alg.foldl_const_eq_iterate]
    simp
  rw [hfold]
  refine ⟨by simp [psiOf], fun i => ?_⟩
  have hmem : ((i : ℕ), (π i : ℕ)) ∈ Pt (a * a) := (mem_graphSet _ i).1 (hall ▸ Finset.mem_univ i)
  simp only [psiOf]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  have hne : (Pt (a * a)).filter (fun xy => xy.1 == (i : ℕ)) ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.2 ⟨hmem, by simp⟩)
  obtain ⟨xy, rest, hxy⟩ := List.exists_cons_of_ne_nil hne
  rw [hxy, List.headD_cons]
  have hxmem : xy ∈ (Pt (a * a)).filter (fun xy => xy.1 == (i : ℕ)) := by
    rw [hxy]; exact List.mem_cons_self
  obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hxmem
  obtain ⟨x, rfl⟩ := hg _ _ hx1
  simp only [beq_iff_eq] at hx2
  rw [Fin.ext hx2]

end Pairs

end GroupIso.W4AltDom
