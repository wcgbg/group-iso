import GroupIso.ThreeTensor.Alg3.W20Ax.OAlt
import GroupIso.ThreeTensor.Alg3.W15Ax.OContract

/-!
# Orbit tensors and the contraction on the invariant tensors of the orthogonal cube

For the cube over a letter type `L` with an injective rank:

* `PermT ι κ`: `κ` is an arrangement of the letters of `ι`; the orbit tensor `oT ι` is the
  indicator of the arrangements of `ι`, and a symmetric tensor is the combination of the orbit
  tensors of its nondecreasing triples (`gam_decomp`);
* in the orthogonal coordinates (`GroupIso.W15Ax`), `refL w` is a hyperbolic letter of a class
  different from that of `w`; a symmetric tensor killed by the contraction `c₁₂` and supported on
  the arrangements of the reference triples `(refL w, refL w', w)` is zero (`ref_zero`): at `w` the
  contraction reads `2 h(refL w, refL w', w)`.

Used for the generation of the layer `ω₁ + ω₂` of the invariant tensors `Γ³V` of the orthogonal
cube in characteristic three (`cubic:ternary-pure-powers`). All proved.
-/

namespace GroupIso.W20Ax

open GroupIso.W14Ax GroupIso.W15Ax GroupIso.W18Ax Matrix

section Gen

variable {K : Type*} [Field K] {L : Type*} [Fintype L] [DecidableEq L]

/-- `κ` is an arrangement of the letters of `ι`. -/
def PermT (ι κ : I3 L) : Prop :=
  κ = ι ∨ κ = (ι.1, ι.2.2, ι.2.1) ∨ κ = (ι.2.1, ι.1, ι.2.2) ∨ κ = (ι.2.1, ι.2.2, ι.1) ∨
    κ = (ι.2.2, ι.1, ι.2.1) ∨ κ = (ι.2.2, ι.2.1, ι.1)

instance (ι κ : I3 L) : Decidable (PermT ι κ) := by unfold PermT; infer_instance

/-- The orbit tensor: the indicator of the arrangements of `(x, y, z)`. -/
def oT (x y z : L) : I3 L → K := fun κ => if PermT (x, y, z) κ then 1 else 0

omit [Fintype L] [DecidableEq L] in
theorem permT_12 (x y z : L) (κ : I3 L) : PermT (y, x, z) κ ↔ PermT (x, y, z) κ := by
  simp only [PermT]; tauto

omit [Fintype L] [DecidableEq L] in
theorem permT_23 (x y z : L) (κ : I3 L) : PermT (x, z, y) κ ↔ PermT (x, y, z) κ := by
  simp only [PermT]; tauto

omit [Fintype L] in
theorem oT_12 (x y z : L) : (oT y x z : I3 L → K) = oT x y z := by
  funext κ; simp only [oT, permT_12]

omit [Fintype L] in
theorem oT_23 (x y z : L) : (oT x z y : I3 L → K) = oT x y z := by
  funext κ; simp only [oT, permT_23]

omit [Fintype L] [DecidableEq L] in
theorem gam_permT {f : I3 L → K} (hf : f ∈ Gam) {ι κ : I3 L} (h : PermT ι κ) : f κ = f ι := by
  obtain ⟨x, y, z⟩ := ι
  obtain ⟨s1, s2, s3, s4, s5⟩ := gam_vals hf x y z
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [rfl, s1, s2, s3, s4, s5]

omit [Fintype L] in
theorem sT_eq_oT {x y z : L} (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
    symT (ev x : L → K) (ev y) (ev z) = oT x y z := by
  funext ⟨i, j, l⟩
  rw [symT_ev_apply, oT]
  simp only [PermT, Prod.mk.injEq]
  by_cases c1 : i = x ∧ j = y ∧ l = z
  · obtain ⟨rfl, rfl, rfl⟩ := c1; simp [h₁, h₂, h₃, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]
  by_cases c2 : i = x ∧ j = z ∧ l = y
  · obtain ⟨rfl, rfl, rfl⟩ := c2; simp [h₁, h₂, h₃, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]
  by_cases c3 : i = y ∧ j = x ∧ l = z
  · obtain ⟨rfl, rfl, rfl⟩ := c3; simp [h₁, h₂, h₃, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]
  by_cases c4 : i = y ∧ j = z ∧ l = x
  · obtain ⟨rfl, rfl, rfl⟩ := c4; simp [h₁, h₂, h₃, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]
  by_cases c5 : i = z ∧ j = x ∧ l = y
  · obtain ⟨rfl, rfl, rfl⟩ := c5; simp [h₁, h₂, h₃, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]
  by_cases c6 : i = z ∧ j = y ∧ l = x
  · obtain ⟨rfl, rfl, rfl⟩ := c6; simp [h₁, h₂, h₃, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]
  simp only [c1, c2, c3, c4, c5, c6, ite_false, add_zero, or_self]

omit [Fintype L] in
theorem sT_rep_eq {x z : L} (h : x ≠ z) :
    symT (ev x : L → K) (ev x) (ev z) = (2 : K) • oT x x z := by
  funext ⟨i, j, l⟩
  rw [symT_ev_apply, Pi.smul_apply, oT]
  simp only [PermT, Prod.mk.injEq, smul_eq_mul]
  by_cases c1 : i = x ∧ j = x ∧ l = z
  · obtain ⟨rfl, rfl, rfl⟩ := c1; simp [h, Ne.symm h]; norm_num
  by_cases c2 : i = x ∧ j = z ∧ l = x
  · obtain ⟨rfl, rfl, rfl⟩ := c2; simp [h, Ne.symm h]; norm_num
  by_cases c3 : i = z ∧ j = x ∧ l = x
  · obtain ⟨rfl, rfl, rfl⟩ := c3; simp [h, Ne.symm h]; norm_num
  have e : ¬(i = x ∧ j = x ∧ l = z ∨ i = x ∧ j = z ∧ l = x ∨ i = x ∧ j = x ∧ l = z ∨
      i = x ∧ j = z ∧ l = x ∨ i = z ∧ j = x ∧ l = x ∨ i = z ∧ j = x ∧ l = x) := by tauto
  simp only [c1, c2, c3, ite_false, add_zero, or_self, mul_zero]

section Rank

variable {rk : L → ℕ}

/-- The triple is nondecreasing for the rank. -/
def NonDec (rk : L → ℕ) (ι : I3 L) : Prop := rk ι.1 ≤ rk ι.2.1 ∧ rk ι.2.1 ≤ rk ι.2.2

instance (ι : I3 L) : Decidable (NonDec rk ι) := by unfold NonDec; infer_instance

omit [Fintype L] [DecidableEq L] in
theorem exists_nonDec (κ : I3 L) : ∃ ι, NonDec rk ι ∧ PermT ι κ := by
  obtain ⟨x, y, z⟩ := κ
  rcases le_total (rk x) (rk y) with h1 | h1 <;> rcases le_total (rk y) (rk z) with h2 | h2 <;>
    rcases le_total (rk x) (rk z) with h3 | h3
  · exact ⟨(x, y, z), ⟨h1, h2⟩, Or.inl rfl⟩
  · exact ⟨(x, y, z), ⟨h1, h2⟩, Or.inl rfl⟩
  · exact ⟨(x, z, y), ⟨h3, h2⟩, Or.inr (Or.inl rfl)⟩
  · exact ⟨(z, x, y), ⟨h3, h1⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  · exact ⟨(y, x, z), ⟨h1, h3⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨(y, z, x), ⟨h2, h3⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  · exact ⟨(z, y, x), ⟨h2, h1⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  · exact ⟨(z, y, x), ⟨h2, h1⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

omit [Fintype L] [DecidableEq L] in
theorem nonDec_unique (hrk : Function.Injective rk) {ι ι' κ : I3 L} (h : NonDec rk ι)
    (h' : NonDec rk ι') (hp : PermT ι κ) (hp' : PermT ι' κ) : ι = ι' := by
  obtain ⟨x, y, z⟩ := ι
  obtain ⟨x', y', z'⟩ := ι'
  obtain ⟨a1, a2⟩ := h
  obtain ⟨b1, b2⟩ := h'
  simp only at a1 a2 b1 b2
  unfold PermT at hp hp'
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hp' with e | e | e | e | e | e <;>
    simp only [Prod.mk.injEq] at e <;> obtain ⟨e1, e2, e3⟩ := e <;> subst e1 e2 e3 <;>
    (refine Prod.ext (hrk ?_) (Prod.ext (hrk ?_) (hrk ?_)) <;> simp only <;> omega)

/-- **A symmetric tensor is the combination of the orbit tensors of its nondecreasing
triples.** -/
theorem gam_decomp (hrk : Function.Injective rk) {f : I3 L → K} (hf : f ∈ Gam) :
    f = ∑ ι, (if NonDec rk ι then f ι else 0) • oT ι.1 ι.2.1 ι.2.2 := by
  classical
  funext κ
  obtain ⟨s, hs, hsκ⟩ := exists_nonDec (rk := rk) κ
  rw [Finset.sum_apply, Finset.sum_eq_single s]
  · rw [Pi.smul_apply, ite_eq_left hs, oT, ite_eq_left (by obtain ⟨a, b, c⟩ := s; exact hsκ),
      smul_eq_mul, mul_one, gam_permT hf hsκ]
  · intro ι _ hne
    rw [Pi.smul_apply]
    split_ifs with h
    · rw [oT, ite_eq_right, smul_zero]
      intro hp
      exact hne (nonDec_unique hrk h hs (by obtain ⟨a, b, c⟩ := ι; exact hp) hsκ)
    · rw [zero_smul]
  · intro h; exact absurd (Finset.mem_univ s) h

end Rank

end Gen

/-! ## The reference triples and the contraction -/

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

theorem exists_cls_ne (hm : 2 ≤ m) (w : OL m k) : ∃ j : Fin m, ∀ s, w ≠ .inl (j, s) := by
  rcases w with ⟨i, t⟩ | z
  · obtain ⟨j, hj⟩ := exists_other hm i
    exact ⟨j, fun s e => hj (by simp only [Sum.inl.injEq, Prod.mk.injEq] at e; exact e.1.symm)⟩
  · exact ⟨⟨0, by omega⟩, fun s => by simp⟩

/-- The class of the reference pair at `w`. -/
noncomputable def refC (hm : 2 ≤ m) (w : OL m k) : Fin m := Classical.choose (exists_cls_ne hm w)

theorem refC_spec (hm : 2 ≤ m) (w : OL m k) : ∀ s, w ≠ .inl (refC hm w, s) :=
  Classical.choose_spec (exists_cls_ne hm w)

/-- The reference letter at `w`. -/
noncomputable def refL (hm : 2 ≤ m) (w : OL m k) : Lt m := (refC hm w, false)

/-- `h` is supported on the arrangements of the reference triples. -/
def RefSupp (hm : 2 ≤ m) (h : I3 (OL m k) → K) : Prop :=
  ∀ κ, h κ ≠ 0 → ∃ w : OL m k, PermT (.inl (refL hm w), .inl (pt (refL hm w)), w) κ

theorem refSupp_zero (hm : 2 ≤ m) : RefSupp hm (0 : I3 (OL m k) → K) := fun _ h => absurd rfl h

theorem refSupp_add {hm : 2 ≤ m} {g h : I3 (OL m k) → K} (hg : RefSupp hm g) (hh : RefSupp hm h) :
    RefSupp hm (g + h) := fun κ hκ => by
  by_cases h1 : g κ = 0
  · exact hh κ (by rw [Pi.add_apply, h1, zero_add] at hκ; exact hκ)
  · exact hg κ h1

theorem refSupp_smul {hm : 2 ≤ m} (c : K) {h : I3 (OL m k) → K} (hh : RefSupp hm h) :
    RefSupp hm (c • h) := fun κ hκ => hh κ fun e => hκ (by rw [Pi.smul_apply, e, smul_zero])

theorem refSupp_sum {hm : 2 ≤ m} {ι : Type*} (s : Finset ι) {h : ι → I3 (OL m k) → K}
    (hh : ∀ i ∈ s, RefSupp hm (h i)) : RefSupp hm (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refSupp_zero (k := k) (K := K) hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact refSupp_add (hh a (Finset.mem_insert_self _ _))
      (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))

theorem refSupp_oT (hm : 2 ≤ m) (w : OL m k) :
    RefSupp hm (oT (.inl (refL hm w)) (.inl (pt (refL hm w))) w : I3 (OL m k) → K) :=
  fun κ hκ => ⟨w, by by_contra h; exact hκ (by rw [oT, ite_eq_right h])⟩

/-- An arrangement of a reference triple containing a partner pair `x, x'` in its first two
positions has its third letter at the reference place. -/
theorem ref_match {j : Fin m} {w w' x : OL m k} (hw' : ∀ s, w' ≠ .inl (j, s))
    (h : PermT (.inl (j, false), .inl (j, true), w') (x, ptO x, w)) :
    w = w' ∧ (x = .inl (j, false) ∨ x = .inl (j, true)) := by
  unfold PermT at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
    ⟨e1, e2, e3⟩
  · exact ⟨e3, Or.inl e1⟩
  · subst e1; exact absurd (by rw [← e2]; rfl) (hw' true)
  · exact ⟨e3, Or.inr e1⟩
  · subst e1; exact absurd (by rw [← e2]; rfl) (hw' false)
  · subst e1
    exact absurd (by rw [← ptO_ptO x, e2]; rfl) (hw' true)
  · subst e1
    exact absurd (by rw [← ptO_ptO x, e2]; rfl) (hw' false)

/-- **A symmetric tensor killed by `c₁₂` and supported on the reference triples is zero**
(`2 ≠ 0`). -/
theorem ref_zero (h2 : (2 : K) ≠ 0) (hm : 2 ≤ m) {h : I3 (OL m k) → K} (hG : h ∈ Gam)
    (hc : c12 d h = 0) (hR : RefSupp hm h) : h = 0 := by
  classical
  funext κ
  rw [Pi.zero_apply]
  by_contra hne
  obtain ⟨w, hw⟩ := hR κ hne
  set A : OL m k := .inl (refL hm w)
  set A' : OL m k := .inl (pt (refL hm w))
  have hA : A = .inl (refC hm w, false) := rfl
  have hA' : A' = .inl (refC hm w, true) := rfl
  have hAA : A ≠ A' := by rw [hA, hA']; simp
  have hv : h (A, A', w) ≠ 0 := by rwa [← gam_permT hG hw]
  have hcw := congrFun hc w
  rw [W15Ax.c12_apply, Pi.zero_apply] at hcw
  rw [Finset.sum_eq_add A A' hAA] at hcw
  · have e1 : ptO A = A' := by rw [hA, hA']; rfl
    have e2 : ptO A' = A := by rw [hA, hA']; rfl
    rw [e1, e2, hA, hA', gs_inl, gs_inl, one_mul, one_mul] at hcw
    rw [← hA, ← hA'] at hcw
    have s := (gam_vals hG A A' w).2.1
    rw [s] at hcw
    exact hv ((mul_eq_zero.1 (by linear_combination hcw : (2 : K) * h (A, A', w) = 0)).resolve_left h2)
  · intro x _ hx
    by_contra hx0
    have hx0' : h (x, ptO x, w) ≠ 0 := fun e => hx0 (by rw [e, mul_zero])
    obtain ⟨w', hw'⟩ := hR _ hx0'
    obtain ⟨rfl, hxw⟩ := ref_match (refC_spec hm w') hw'
    rcases hxw with e | e
    · exact hx.1 e
    · exact hx.2 e
  · simp
  · simp

end GroupIso.W20Ax
