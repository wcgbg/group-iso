import GroupIso.MatrixGroup.AltReal.Tens
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# `app:matrix-alternating-realization`: the genuine coordinate differences

`app:matrix-alternating-realization`. For a presentation `ε : F_p^a ⊗ F_p^m → W` of `S ≅ Alt_a` acting as
`U_a ⊗ M` (`a ≥ 8`) and `x = f_0`, the coordinate differences `root j k = ε((e_j - e_k) ⊗ x)`:

* `alt_three`: `Alt_a` is `3`-transitive (`a ≥ 5`);
* `root_smul`: `s · root j k = root (ι s j) (ι s k)`;
* `root_eq_iff`: two coordinate differences agree only for the same ordered pair, or the reversed
  pair in characteristic `2` (`app:matrix-alternating-realization`, the lines `F_p(e_j - e_k)` stay distinct);
* `root_eq_add_iff`: a coordinate difference is never the sum of two coordinate differences with
  a common first letter, except `root k l = root j k + root j l` in characteristic `2`.
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup Matrix

variable {p : ℕ} [Fact p.Prime]

/-- **`Alt_a` is `3`-transitive** for `a ≥ 5`. -/
theorem alt_three {a : ℕ} (ha : 5 ≤ a) {j k l j' k' l' : Fin a} (h1 : j ≠ k) (h2 : j ≠ l)
    (h3 : k ≠ l) (h1' : j' ≠ k') (h2' : j' ≠ l') (h3' : k' ≠ l') :
    ∃ g ∈ alternatingGroup (Fin a), g j = j' ∧ g k = k' ∧ g l = l' := by
  have h := alternatingGroup.isMultiplyPretransitive (Fin a)
  have h3t : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin a)) (Fin a) 3 :=
    MulAction.isMultiplyPretransitive_of_le (n := Nat.card (Fin a) - 2)
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
  let x : Fin 3 ↪ Fin a := ⟨![j, k, l], by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [eq_comm]⟩
  let y : Fin 3 ↪ Fin a := ⟨![j', k', l'], by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [eq_comm]⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin a)) x y
  have e : ∀ i : Fin 3, (g : Equiv.Perm (Fin a)) (x i) = y i := fun i => by
    have := congrArg (fun e : Fin 3 ↪ Fin a => e i) hg
    exact this
  exact ⟨g, g.2, e 0, e 1, e 2⟩

/-- **`Alt_a` is `2`-transitive** for `a ≥ 5`. -/
theorem alt_two {a : ℕ} (ha : 5 ≤ a) {j k j' k' : Fin a} (h1 : j ≠ k) (h1' : j' ≠ k') :
    ∃ g ∈ alternatingGroup (Fin a), g j = j' ∧ g k = k' := by
  obtain ⟨l, hl1, hl2, -, -⟩ := exists_ne3 ha j k j k
  obtain ⟨l', hl1', hl2', -, -⟩ := exists_ne3 ha j' k' j' k'
  obtain ⟨g, hg, e1, e2, -⟩ := alt_three ha h1 (Ne.symm hl1) (Ne.symm hl2) h1' (Ne.symm hl1')
    (Ne.symm hl2')
  exact ⟨g, hg, e1, e2⟩

theorem one_eq_neg_one_iff : (1 : ZMod p) = -1 ↔ (2 : ZMod p) = 0 := by
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

theorem one_ne_zero' : (1 : ZMod p) ≠ 0 := one_ne_zero

theorem ed_self {a : ℕ} {j k : Fin a} (h : j ≠ k) : (ed j k : Fin a → ZMod p) j = 1 := by
  simp [ed_apply, h]

theorem ed_right {a : ℕ} {j k : Fin a} (h : j ≠ k) : (ed j k : Fin a → ZMod p) k = -1 := by
  simp [ed_apply, Ne.symm h]

theorem ed_other {a : ℕ} {j k i : Fin a} (hj : i ≠ j) (hk : i ≠ k) :
    (ed j k : Fin a → ZMod p) i = 0 := by
  simp [ed_apply, hj, hk]

theorem mem_of_ed_ne_zero {a : ℕ} {j k i : Fin a} (h : (ed j k : Fin a → ZMod p) i ≠ 0) :
    i = j ∨ i = k := by
  by_contra hno
  push Not at hno
  exact h (ed_other hno.1 hno.2)

theorem neg_one_ne_zero' : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero

theorem ed_eq_iff {a : ℕ} {j k j' k' : Fin a} (h : j ≠ k) (h' : j' ≠ k') :
    (ed j k : Fin a → ZMod p) = ed j' k' ↔
      (j = j' ∧ k = k') ∨ (j = k' ∧ k = j' ∧ (2 : ZMod p) = 0) := by
  constructor
  · intro he
    have hj : (ed j' k' : Fin a → ZMod p) j ≠ 0 := by
      rw [← he, ed_self h]; exact one_ne_zero
    have hk : (ed j' k' : Fin a → ZMod p) k ≠ 0 := by
      rw [← he, ed_right h]; exact neg_one_ne_zero'
    rcases mem_of_ed_ne_zero hj with e1 | e1
    · subst e1
      rcases mem_of_ed_ne_zero hk with e2 | e2
      · exact absurd e2.symm h
      · exact Or.inl ⟨rfl, e2⟩
    · subst e1
      rcases mem_of_ed_ne_zero hk with e2 | e2
      · subst e2
        refine Or.inr ⟨rfl, rfl, ?_⟩
        have := congrFun he j
        rw [ed_self h, ed_right h'] at this
        exact one_eq_neg_one_iff.1 this
      · exact absurd e2 (Ne.symm h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, h2⟩)
    · rfl
    · funext i
      have hneg : (-1 : ZMod p) = 1 := (one_eq_neg_one_iff.2 h2).symm
      by_cases hij : i = j
      · subst hij; rw [ed_self h, ed_right h', hneg]
      · by_cases hik : i = k
        · subst hik; rw [ed_right h, ed_self h', hneg]
        · rw [ed_other hij hik, ed_other hik hij]

section Roots

variable {d a m : ℕ} (S : Subgroup (GLin (ZMod p) (Vec p d)))
  (ι : S ≃* alternatingGroup (Fin a)) (ε : Tens p a m →ₗ[ZMod p] Vec p d)

/-- The presentation of `S` (the hypothesis `IsDeletedSum`). -/
abbrev GenPres : Prop :=
  DeletedPresentation ⊥ ⊤ S a m ε ((alternatingGroup (Fin a)).subtype.comp ι.toMonoidHom) 1

variable {S ι ε}

theorem GenPres.kerConst (h : GenPres S ι ε) : KerConst ε := fun Y hY => by
  rw [← Submodule.mem_bot (R := ZMod p)]; exact DeletedPresentation.ker h Y hY

theorem GenPres.surj (h : GenPres S ι ε) (u : Vec p d) : ∃ Y, InAug Y ∧ ε Y = u := by
  obtain ⟨Y, hY, he⟩ := DeletedPresentation.onto h u Submodule.mem_top
  exact ⟨Y, hY, (sub_eq_zero.1 ((Submodule.mem_bot (R := ZMod p)).1 he)).symm⟩

theorem GenPres.eqv (h : GenPres S ι ε) (s : S) {Y : Tens p a m} (hY : InAug Y) :
    ((s : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (ε Y) =
      ε (permTens (ι s : Equiv.Perm (Fin a)) 1 Y) := by
  have := (Submodule.mem_bot (R := ZMod p)).1 (DeletedPresentation.equiv h s Y hY)
  exact sub_eq_zero.1 this

/-- The coordinate difference `ε((e_j - e_k) ⊗ f_0)`. -/
noncomputable def root (ε : Tens p a m →ₗ[ZMod p] Vec p d) (hm : 0 < m) (j k : Fin a) : Vec p d :=
  ε (tp (ed j k) (Pi.single ⟨0, hm⟩ 1))

theorem root_smul (h : GenPres S ι ε) (hm : 0 < m) (s : S) (j k : Fin a) :
    ((s : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (root ε hm j k) =
      root ε hm ((ι s : Equiv.Perm (Fin a)) j) ((ι s : Equiv.Perm (Fin a)) k) := by
  rw [root, h.eqv s (inAug_tp_ed _ _ _), permTens_tp_ed, one_mulVec]; rfl

theorem root_eq_iff (h : GenPres S ι ε) (ha : 5 ≤ a) (hm : 0 < m) {j k j' k' : Fin a}
    (hjk : j ≠ k) (hjk' : j' ≠ k') :
    root ε hm j k = root ε hm j' k' ↔
      (j = j' ∧ k = k') ∨ (j = k' ∧ k = j' ∧ (2 : ZMod p) = 0) := by
  rw [← ed_eq_iff hjk hjk']
  constructor
  · intro he
    have := tp_eq_of_eps h.kerConst ha he
    funext i
    have := congrFun (congrFun this i) ⟨0, hm⟩
    simpa [tp] using this
  · intro he; rw [root, root, he]

/-- Five letters miss a sixth one (`a ≥ 6`). -/
theorem exists_ne5 {a : ℕ} (ha : 6 ≤ a) (x y z w u : Fin a) :
    ∃ l : Fin a, l ≠ x ∧ l ≠ y ∧ l ≠ z ∧ l ≠ w ∧ l ≠ u := by
  by_contra hno
  push Not at hno
  have : (Finset.univ : Finset (Fin a)) ⊆ {x, y, z, w, u} := fun l _ => by
    by_cases h1 : l = x
    · simp [h1]
    by_cases h2 : l = y
    · simp [h2]
    by_cases h3 : l = z
    · simp [h3]
    by_cases h4 : l = w
    · simp [h4]
    simp [hno l h1 h2 h3 h4]
  have h := Finset.card_le_card this
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have : ({x, y, z, w, u} : Finset (Fin a)).card ≤ 5 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    simp
  omega

theorem ed_sum_eq {a : ℕ} (h2 : (2 : ZMod p) = 0) {j k l : Fin a} (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) (i : Fin a) :
    (ed k l : Fin a → ZMod p) i = ed j k i + ed j l i := by
  have hneg : (-1 : ZMod p) = 1 := (one_eq_neg_one_iff.2 h2).symm
  by_cases hij : i = j
  · subst hij
    rw [ed_other hjk hjl, ed_self hjk, ed_self hjl]; linear_combination -h2
  · by_cases hik : i = k
    · subst hik
      rw [ed_self hkl, ed_right hjk, ed_other hij hkl, hneg, add_zero]
    · by_cases hil : i = l
      · subst hil
        rw [ed_right hkl, ed_other hij hik, ed_right hjl, hneg, zero_add]
      · rw [ed_other hik hil, ed_other hij hik, ed_other hij hil, add_zero]

/-- **A coordinate difference as a sum** of two with a common first letter. -/
theorem root_eq_add_iff (h : GenPres S ι ε) (ha : 6 ≤ a) (hm : 0 < m) {j k l u v : Fin a}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (huv : u ≠ v) :
    root ε hm u v = root ε hm j k + root ε hm j l ↔
      (2 : ZMod p) = 0 ∧ ((u = k ∧ v = l) ∨ (u = l ∧ v = k)) := by
  set x : Fin m → ZMod p := Pi.single ⟨0, hm⟩ 1
  have hsum : root ε hm j k + root ε hm j l = ε (tp (ed j k) x + tp (ed j l) x) := by
    rw [root, root, map_add]
  rw [hsum]
  have hx0 : x ⟨0, hm⟩ = 1 := Pi.single_eq_same _ _
  constructor
  · intro he
    have hc := (h.kerConst _ (inAug_sub (inAug_tp_ed u v x)
      (inAug_add (inAug_tp_ed j k x) (inAug_tp_ed j l x)))).1 (by
        rw [map_sub, ← he]; unfold root; rw [sub_self])
    obtain ⟨l0, h1, h2, h3, h4, h5⟩ := exists_ne5 ha j k l u v
    have h0 := eq_zero_of_const hc (l := l0) fun r => by simp [tp, ed_apply, h1, h2, h3, h4, h5]
    have hed : ∀ i, (ed u v : Fin a → ZMod p) i = ed j k i + ed j l i := fun i => by
      have := congrFun (congrFun h0 i) ⟨0, hm⟩
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, tp, hx0, mul_one] at this
      linear_combination this
    have hk : (ed u v : Fin a → ZMod p) k ≠ 0 := by
      rw [hed k, ed_right hjk, ed_other (Ne.symm hjk) hkl, add_zero]; exact neg_one_ne_zero'
    have hl : (ed u v : Fin a → ZMod p) l ≠ 0 := by
      rw [hed l, ed_other (Ne.symm hjl) (Ne.symm hkl), ed_right hjl, zero_add]
      exact neg_one_ne_zero'
    have hj := hed j
    rw [ed_self hjk, ed_self hjl] at hj
    rcases mem_of_ed_ne_zero hk with e1 | e1 <;> rcases mem_of_ed_ne_zero hl with e2 | e2
    · exact absurd (e1.trans e2.symm) hkl
    · subst e1; subst e2
      rw [ed_other hjk hjl] at hj
      exact ⟨by linear_combination -hj, Or.inl ⟨rfl, rfl⟩⟩
    · subst e1; subst e2
      rw [ed_other hjl hjk] at hj
      exact ⟨by linear_combination -hj, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd (e1.trans e2.symm) hkl
  · rintro ⟨h2, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · rw [root]; congr 1
      funext i r
      simp only [tp, Pi.add_apply, ← add_mul]
      congr 1
      exact ed_sum_eq h2 hjk hjl hkl i
    · rw [root]; congr 1
      funext i r
      simp only [tp, Pi.add_apply, ← add_mul]
      congr 1
      rw [add_comm]
      exact ed_sum_eq h2 hjl hjk huv i

end Roots

end GroupIso.W4AltDom
