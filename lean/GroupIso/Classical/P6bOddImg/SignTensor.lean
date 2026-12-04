import GroupIso.Classical.DerivedTransfer
import GroupIso.Classical.P6bOddImg.SignAvg

/-!
# Sign characters on odd tensor modules (helpers for `tensor:odd-cubic-cohomology`)

`tensor:odd-cubic-cohomology`. A diagonal sign matrix `diag(ε)` acts on the coordinate vector `e_w` of a
tensor module by `∏_i ε_i^{m_i}`, where `m = shapeWeight` (`glTensorRep_diag`). For a component of
odd length the exponents sum to an odd number (`sum_shapeWeight_odd`), so the positions with odd
exponent form a set `L` of odd size at most `3` ("an occurring sign character has odd support at
most three", `tensor:odd-cubic-cohomology`). The combinatorial lemma `exists_sign_finset` produces, for any block
`B` of at most five coordinates and any two coordinate classes of size at least `9` (one class may
be empty), a sign vector that is even on each class, constant on `B` and `-1` on `L`; so the sign
elements constant on `B` fix no nonzero tensor (`fixed_eq_zero_local`), also in a frame `P`
(`torusHom P`). Elements supported on `B` in the frame commute with them (`IsLocal`,
`commute_torusHom_of_isLocal`).

All proved.
-/

namespace GroupIso.Classical.P6bOddImg

open GroupIso GroupIso.Classical Matrix

section Parity

variable (p n : ℕ)

theorem odd_factor_weight (hp : Odd p) (f : Factor) :
    Odd ((if f.dual then -1 else 1) * ((p ^ f.twist : ℕ) : ℤ)) := by
  have h : Odd (((p ^ f.twist : ℕ) : ℤ)) := by exact_mod_cast hp.pow
  split
  · simpa using h.neg
  · simpa using h

/-- The exponents of a component weight sum to the length of the component modulo `2`. -/
theorem sum_compWeight_emod (hp : Odd p) (c : Component) (w : Fin (compDim (fun _ => n) c)) :
    (∑ i, compWeight p n c w i) % 2 = (c.length : ℤ) % 2 := by
  induction c with
  | nil => simp [compWeight]
  | cons f c ih =>
    rw [show compWeight p n (f :: c) w = Pi.single (finProdFinEquiv.symm w).1
        ((if f.dual then -1 else 1) * ((p ^ f.twist : ℕ) : ℤ)) +
          compWeight p n c (finProdFinEquiv.symm w).2 from rfl]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ite_true, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := ih (finProdFinEquiv.symm w).2
    have h2 := Int.odd_iff.1 (odd_factor_weight p hp f)
    omega

/-- Every coordinate of a tensor module lies in one component. -/
theorem shapeWeight_eq_comp (Z : TensorShape) (w : Fin (shapeDim (fun _ => n) Z)) :
    ∃ c ∈ Z, ∃ w' : Fin (compDim (fun _ => n) c), shapeWeight p n Z w = compWeight p n c w' := by
  induction Z with
  | nil => exact w.elim0
  | cons c Z ih =>
    change ∃ c' ∈ c :: Z, ∃ w' : Fin (compDim (fun _ => n) c'),
      Sum.elim (compWeight p n c) (shapeWeight p n Z) (finSumFinEquiv.symm
        (w : Fin (compDim (fun _ => n) c + shapeDim (fun _ => n) Z))) = compWeight p n c' w'
    have e : ∀ v, finSumFinEquiv.symm
        (w : Fin (compDim (fun _ => n) c + shapeDim (fun _ => n) Z)) = v →
        Sum.elim (compWeight p n c) (shapeWeight p n Z) (finSumFinEquiv.symm
          (w : Fin (compDim (fun _ => n) c + shapeDim (fun _ => n) Z))) =
          Sum.elim (compWeight p n c) (shapeWeight p n Z) v := by rintro v rfl; rfl
    rcases hv : finSumFinEquiv.symm (w : Fin (compDim (fun _ => n) c + shapeDim (fun _ => n) Z))
      with u | u
    · exact ⟨c, List.mem_cons_self, u, e _ hv⟩
    · obtain ⟨c', hc', w', h'⟩ := ih u
      exact ⟨c', List.mem_cons_of_mem _ hc', w', (e _ hv).trans h'⟩

/-- For a tensor module whose components have odd length, every weight has odd exponent sum. -/
theorem sum_shapeWeight_odd (hp : Odd p) (Z : TensorShape) (hZ : ∀ c ∈ Z, Odd c.length)
    (w : Fin (shapeDim (fun _ => n) Z)) : Odd (∑ i, shapeWeight p n Z w i) := by
  obtain ⟨c, hc, w', h⟩ := shapeWeight_eq_comp p n Z w
  rw [h, Int.odd_iff, sum_compWeight_emod p n hp c w']
  exact Int.odd_iff.1 (by exact_mod_cast hZ c hc)

end Parity

section Signs

variable {K : Type} [Field K] {n : ℕ}

/-- The sign vector `-1` on `T` and `1` elsewhere. -/
def signOf (T : Finset (Fin n)) : Fin n → Kˣ := fun i => if i ∈ T then -1 else 1

theorem signOf_sq (T : Finset (Fin n)) (i : Fin n) : signOf (K := K) T i ^ 2 = 1 := by
  unfold signOf; split <;> simp

theorem prod_signOf (T S : Finset (Fin n)) :
    ∏ i ∈ S, signOf (K := K) T i = (-1) ^ (S ∩ T).card := by
  classical
  unfold signOf
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Finset.filter_mem_eq_inter]

theorem prod_zpow_eq {ι G : Type*} [CommGroup G] (s : Finset ι) (f : ι → ℤ) (a : G) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]

theorem prod_signOf_zpow (T : Finset (Fin n)) (m : Fin n → ℤ) :
    ∏ i, signOf (K := K) T i ^ m i = (-1) ^ (∑ i ∈ T, m i) := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ T) (fun i _ hi => by simp [signOf, hi]),
    Finset.prod_congr rfl (g := fun i => (-1 : Kˣ) ^ m i) (fun i hi => by simp [signOf, hi]),
    prod_zpow_eq]

/-- `(-1)^k` in `Kˣ` only depends on the parity of `k`. -/
theorem neg_one_zpow_of_odd {k : ℤ} (hk : Odd k) : ((-1 : Kˣ) ^ k) = -1 := hk.neg_one_zpow

/-- The parity of `Σ_{i ∈ T} m_i` is the number of positions of `T` with odd `m_i`. -/
theorem sum_emod_two (T : Finset (Fin n)) (m : Fin n → ℤ) :
    (∑ i ∈ T, m i) % 2 = ((T ∩ Finset.univ.filter fun i => Odd (m i)).card : ℤ) % 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hma : Odd (m a)
    · have hmem : a ∈ Finset.univ.filter fun i => Odd (m i) := by simp [hma]
      rw [Finset.insert_inter_of_mem hmem, Finset.card_insert_of_notMem
        (fun h => ha (Finset.mem_inter.1 h).1), Nat.cast_add, Nat.cast_one]
      have h1 := Int.odd_iff.1 hma
      omega
    · have hmem : a ∉ Finset.univ.filter fun i => Odd (m i) := by simp [hma]
      rw [Finset.insert_inter_of_notMem hmem]
      have h1 := Int.not_odd_iff.1 hma
      omega

end Signs

section Comb

variable {n : ℕ}

/-- **The sign-character combinatorics** (`tensor:odd-cubic-cohomology`). Let `L` have odd size at
most `3`, `B` at most `5`, and let the coordinates be split into a class `C` and its complement,
each of size at least `9` or (for `C`) empty. Then some `T` (the `-1` positions of a sign vector)
has even intersection with both classes, contains or misses `B`, and meets `L` in an odd number of
points: no odd character of support at most three is trivial on the signs constant on `B`. -/
theorem exists_sign_finset (C L B : Finset (Fin n)) (hL : Odd L.card) (hL3 : L.card ≤ 3)
    (hB : B.card ≤ 5) (hC : C = ∅ ∨ 9 ≤ C.card) (hCc : 9 ≤ Cᶜ.card) :
    ∃ T : Finset (Fin n), Even (T ∩ C).card ∧ Even (T ∩ Cᶜ).card ∧ (B ⊆ T ∨ Disjoint B T) ∧
      Odd (T ∩ L).card := by
  classical
  by_cases hLB : L ⊆ B
  · -- `T = B` plus one point of each class where `B` is odd
    have hpick : ∀ D : Finset (Fin n), 9 ≤ D.card → ∃ w ∈ D, w ∉ B := fun D hD =>
      Finset.exists_mem_notMem_of_card_lt_card (by omega)
    let X : Finset (Fin n) → Finset (Fin n) := fun D =>
      if h : Odd (B ∩ D).card ∧ 9 ≤ D.card then {Classical.choose (hpick D h.2)} else ∅
    have hX : ∀ D, X D ⊆ D ∧ Disjoint (X D) B ∧ (Even ((B ∩ D).card + (X D).card) ∨
        (D.card < 9)) := fun D => by
      by_cases h : Odd (B ∩ D).card ∧ 9 ≤ D.card
      · have hw := Classical.choose_spec (hpick D h.2)
        simp only [X, h, and_self, ↓reduceDIte, Finset.singleton_subset_iff, Finset.disjoint_singleton_left,
          Finset.card_singleton]
        exact ⟨hw.1, hw.2, Or.inl (h.1.add_one)⟩
      · simp only [X, h, ↓reduceDIte, Finset.empty_subset, Finset.disjoint_empty_left,
          Finset.card_empty, add_zero, true_and]
        by_cases h9 : 9 ≤ D.card
        · exact Or.inl (Nat.not_odd_iff_even.1 fun ho => h ⟨ho, h9⟩)
        · exact Or.inr (by omega)
    refine ⟨B ∪ X C ∪ X Cᶜ, ?_, ?_, Or.inl (fun x hx => by simp [hx]), ?_⟩
    · -- the class `C`
      have e : (B ∪ X C ∪ X Cᶜ) ∩ C = (B ∩ C) ∪ X C := by
        ext x
        have h1 := (hX C).1; have h2 := (hX Cᶜ).1
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hx | hx) | hx, hxC⟩
          · exact Or.inl ⟨hx, hxC⟩
          · exact Or.inr hx
          · exact absurd hxC (Finset.mem_compl.1 (h2 hx))
        · rintro (⟨hx, hxC⟩ | hx)
          · exact ⟨Or.inl (Or.inl hx), hxC⟩
          · exact ⟨Or.inl (Or.inr hx), h1 hx⟩
      rw [e, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_left
        (hX C).2.1.symm)]
      rcases (hX C).2.2 with h | h
      · exact h
      · rcases hC with rfl | hC
        · simp [Finset.subset_empty.1 (hX ∅).1]
        · omega
    · -- the class `Cᶜ`
      have e : (B ∪ X C ∪ X Cᶜ) ∩ Cᶜ = (B ∩ Cᶜ) ∪ X Cᶜ := by
        ext x
        have h1 := (hX C).1; have h2 := (hX Cᶜ).1
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hx | hx) | hx, hxC⟩
          · exact Or.inl ⟨hx, hxC⟩
          · exact absurd (h1 hx) (Finset.mem_compl.1 hxC)
          · exact Or.inr hx
        · rintro (⟨hx, hxC⟩ | hx)
          · exact ⟨Or.inl (Or.inl hx), hxC⟩
          · exact ⟨Or.inr hx, h2 hx⟩
      rw [e, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_left
        (hX Cᶜ).2.1.symm)]
      rcases (hX Cᶜ).2.2 with h | h
      · exact h
      · omega
    · have e : (B ∪ X C ∪ X Cᶜ) ∩ L = L := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · exact fun h => h.2
        · exact fun hx => ⟨Or.inl (Or.inl (hLB hx)), hx⟩
      rw [e]; exact hL
  · -- a point `u ∈ L \ B` and a partner `w` of the same class outside `B ∪ L`
    obtain ⟨u, huL, huB⟩ := Finset.not_subset.1 hLB
    set D := if u ∈ C then C else Cᶜ
    have hD : 9 ≤ D.card := by
      simp only [D]
      split
      · rcases hC with rfl | hC
        · simp_all
        · exact hC
      · exact hCc
    obtain ⟨w, hwD, hwBL⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B ∪ L) (t := D)
      (by have := Finset.card_union_le B L; omega)
    have hwB : w ∉ B := fun h => hwBL (Finset.mem_union_left _ h)
    have hwL : w ∉ L := fun h => hwBL (Finset.mem_union_right _ h)
    have huw : u ≠ w := by rintro rfl; exact hwL huL
    have hsame : (u ∈ C ↔ w ∈ C) := by
      simp only [D] at hwD
      split at hwD
      · exact ⟨fun _ => hwD, fun _ => by assumption⟩
      · rename_i hu
        exact ⟨fun h => absurd h hu, fun h => absurd h (Finset.mem_compl.1 hwD)⟩
    refine ⟨{u, w}, ?_, ?_, Or.inr ?_, ?_⟩
    · by_cases hu : u ∈ C
      · have e : ({u, w} : Finset (Fin n)) ∩ C = {u, w} := Finset.inter_eq_left.2 (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hu
          · exact hsame.1 hu)
        rw [e, Finset.card_pair huw]; exact even_two
      · have e : ({u, w} : Finset (Fin n)) ∩ C = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl)
          · exact hu
          · exact fun h => hu (hsame.2 h)
        rw [e]; simp
    · by_cases hu : u ∈ C
      · have e : ({u, w} : Finset (Fin n)) ∩ Cᶜ = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and, Finset.mem_compl, not_not]
          rintro (rfl | rfl)
          · exact hu
          · exact hsame.1 hu
        rw [e]; simp
      · have e : ({u, w} : Finset (Fin n)) ∩ Cᶜ = {u, w} := Finset.inter_eq_left.2 (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_compl.2 hu
          · exact Finset.mem_compl.2 fun h => hu (hsame.2 h))
        rw [e, Finset.card_pair huw]; exact even_two
    · rw [Finset.disjoint_iff_ne]
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact fun h => huB (h ▸ ha)
      · exact fun h => hwB (h ▸ ha)
    · have e : ({u, w} : Finset (Fin n)) ∩ L = {u} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · exact absurd hx hwL
        · rintro rfl; exact ⟨Or.inl rfl, huL⟩
      rw [e, Finset.card_singleton]; exact odd_one

end Comb

section Action

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ}

/-- **The diagonal torus on a tensor module**: `diag(λ)` multiplies the coordinate `w` by
`∏_i λ_i^{m_w(i)}`, `m = shapeWeight`. -/
theorem glTensorRep_diag (Z : TensorShape) (l : Fin n → Kˣ) (v : Fin (shapeDim (fun _ => n) Z) → K)
    (w : Fin (shapeDim (fun _ => n) Z)) :
    glTensorRep (K := K) (F := K) p n Z (diagHom n l) v w =
      ((∏ i, l i ^ shapeWeight p n Z w i : Kˣ) : K) * v w := by
  have hg : glToF (F := K) n (diagHom n l) = diagonal fun i => (l i : K) := by
    show ((diagHom n l : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (algebraMap K K) = _
    rw [diagHom_coe, Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id]
  show Matrix.toLin' (shapeMat p (fun _ => n) (fun _ => glToF (F := K) n (diagHom n l)) Z) v w = _
  rw [hg, shapeMat_diag, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

/-- **Fixed-point freeness from sign characters.** If for every tensor coordinate some element of
`S` acts on it by `-1`, then the elements `P diag(λ) P⁻¹`, `λ ∈ S`, fix no nonzero vector. -/
theorem fixed_eq_zero_of_neg (hp : p ≠ 2) (Z : TensorShape) (P : GL (Fin n) K)
    (S : Set (Fin n → Kˣ))
    (hS : ∀ w : Fin (shapeDim (fun _ => n) Z), ∃ l ∈ S, ∏ i, l i ^ shapeWeight p n Z w i = -1)
    (x : Fin (shapeDim (fun _ => n) Z) → K)
    (hx : ∀ l ∈ S, glTensorRep (K := K) (F := K) p n Z (torusHom P l) x = x) : x = 0 := by
  set ρ := glTensorRep (K := K) (F := K) p n Z
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff K p 2).1 (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 this)
  set y := ρ P⁻¹ x
  have hy : ∀ l ∈ S, ρ (diagHom n l) y = y := fun l hl => by
    have := hx l hl
    rw [torusHom_apply, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp] at this
    have e := congrArg (ρ P⁻¹) this
    rwa [← mul_apply_eq_comp (ρ P⁻¹) (ρ P), ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self] at e
  have hy0 : y = 0 := by
    funext w
    obtain ⟨l, hl, hlw⟩ := hS w
    have := congrFun (hy l hl) w
    rw [glTensorRep_diag, hlw, Units.val_neg, Units.val_one, neg_one_mul, neg_eq_iff_add_eq_zero,
      ← two_mul] at this
    exact (mul_eq_zero.1 this).resolve_left h2
  have : x = ρ P (ρ P⁻¹ x) := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [this, show ρ P⁻¹ x = y from rfl, hy0, map_zero]

theorem degree_le_of_forall (Z : TensorShape) {r : ℕ} (h : ∀ c ∈ Z, c.length ≤ r) :
    Z.degree ≤ r := by
  induction Z with
  | nil => simp [TensorShape.degree]
  | cons c Z ih =>
    simp only [TensorShape.degree, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h c List.mem_cons_self) (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

/-- The sign vectors that are even on a class `C` and on its complement and constant on `B`. -/
def signLocal (C B : Finset (Fin n)) : Set (Fin n → Kˣ) :=
  {l | (∀ i, l i ^ 2 = 1) ∧ ∏ i, l i = 1 ∧ ∏ i ∈ C, l i = 1 ∧ ∀ i ∈ B, ∀ j ∈ B, l i = l j}

/-- **The sign vectors detect odd characters** (`tensor:odd-cubic-cohomology`): if the exponents
`m` have odd sum and support of size at most `3`, some sign vector of `signLocal C B` has
`∏_i λ_i^{m_i} = -1`, when `|B| ≤ 5` and both classes have size at least `9` (`C` may be empty). -/
theorem exists_signLocal_neg (m : Fin n → ℤ) (hm : Odd (∑ i, m i))
    (hm3 : (Finset.univ.filter fun i => m i ≠ 0).card ≤ 3) (C B : Finset (Fin n))
    (hB : B.card ≤ 5) (hC : C = ∅ ∨ 9 ≤ C.card) (hCc : 9 ≤ Cᶜ.card) :
    ∃ l ∈ signLocal (K := K) C B, ∏ i, l i ^ m i = -1 := by
  classical
  have hL3 : (Finset.univ.filter fun i => Odd (m i)).card ≤ 3 := by
    refine le_trans (Finset.card_le_card fun i hi => ?_) hm3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rintro h; rw [h] at hi; exact (Int.not_odd_iff_even.2 ⟨0, rfl⟩) hi
  have hLodd : Odd (Finset.univ.filter fun i => Odd (m i)).card := by
    have h := sum_emod_two Finset.univ m
    rw [Finset.univ_inter, Int.odd_iff.1 hm] at h
    refine Nat.odd_iff.2 ?_
    omega
  obtain ⟨T, hTC, hTCc, hTB, hTL⟩ := exists_sign_finset C _ B hLodd hL3 hB hC hCc
  refine ⟨signOf T, ⟨fun i => signOf_sq T i, ?_, ?_, ?_⟩, ?_⟩
  · rw [prod_signOf, Finset.univ_inter]
    have : T = (T ∩ C) ∪ (T ∩ Cᶜ) := by
      rw [← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ]
    rw [this, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left
      Finset.inter_subset_right (Finset.disjoint_of_subset_right Finset.inter_subset_right
        disjoint_compl_right))]
    exact (hTC.add hTCc).neg_one_pow
  · rw [prod_signOf, Finset.inter_comm]; exact hTC.neg_one_pow
  · intro i hi j hj
    unfold signOf
    rcases hTB with h | h
    · simp [h hi, h hj]
    · simp [Finset.disjoint_left.1 h hi, Finset.disjoint_left.1 h hj]
  · rw [prod_signOf_zpow]
    refine Odd.neg_one_zpow (Int.odd_iff.2 ?_)
    rw [sum_emod_two]
    have := Nat.odd_iff.1 hTL
    omega

/-- **No sign-fixed odd tensors** (`tensor:odd-cubic-cohomology`): for a tensor module whose
components have odd length at most `3`, the sign elements of `signLocal C B` (in any frame `P`)
fix no nonzero vector, when `|B| ≤ 5` and both classes have size at least `9` (`C` may be empty). -/
theorem fixed_eq_zero_local (hp : p ≠ 2) (Z : TensorShape)
    (hZ : ∀ c ∈ Z, Odd c.length ∧ c.length ≤ 3) (P : GL (Fin n) K) (C B : Finset (Fin n))
    (hB : B.card ≤ 5) (hC : C = ∅ ∨ 9 ≤ C.card) (hCc : 9 ≤ Cᶜ.card)
    (x : Fin (shapeDim (fun _ => n) Z) → K)
    (hx : ∀ l ∈ signLocal C B, glTensorRep (K := K) (F := K) p n Z (torusHom P l) x = x) :
    x = 0 := by
  have hpo : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  refine fixed_eq_zero_of_neg p hp Z P _ (fun w => ?_) x hx
  exact exists_signLocal_neg _ (sum_shapeWeight_odd p n hpo Z (fun c hc => (hZ c hc).1) w)
    ((card_support_shapeWeight p n Z w).trans (degree_le_of_forall Z fun c hc => (hZ c hc).2))
    C B hB hC hCc

end Action

section Local

variable {K : Type} [Field K] {n : ℕ}

/-- `g` is supported on the coordinate block `B` in the frame `P`: `P⁻¹ g P` agrees with the
identity matrix outside `B × B`. -/
def IsLocal (P : GL (Fin n) K) (B : Finset (Fin n)) (g : GL (Fin n) K) : Prop :=
  ∀ i j, (i ∉ B ∨ j ∉ B) →
    ((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j

/-- **Local elements commute with the signs constant on their block** (`tensor:odd-cubic-cohomology`: "the
elementary matrix `u_{ij}(t)` commutes with `S_{ij}`"). -/
theorem commute_torusHom_of_isLocal {P : GL (Fin n) K} {B : Finset (Fin n)} {g : GL (Fin n) K}
    (hg : IsLocal P B g) {l : Fin n → Kˣ} (hl : ∀ i ∈ B, ∀ j ∈ B, l i = l j) :
    Commute g (torusHom P l) := by
  set g' := P⁻¹ * g * P
  have hg' : g = P * g' * P⁻¹ := by simp [g', mul_assoc]
  have hc : Commute g' (diagHom n l) := by
    refine Units.ext ?_
    simp only [Units.val_mul, diagHom_coe]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : i ∈ B ∧ j ∈ B
    · rw [hl i hij.1 j hij.2, mul_comm]
    · have h := hg i j (not_and_or.1 hij)
      by_cases hij' : i = j
      · subst hij'; rw [mul_comm]
      · rw [show ((g' : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0 by
          rw [h, Matrix.one_apply_ne hij']]
        simp
  rw [hg', torusHom_apply]
  have : P * g' * P⁻¹ * (P * diagHom n l * P⁻¹) = P * (g' * diagHom n l) * P⁻¹ := by group
  have h2 : P * diagHom n l * P⁻¹ * (P * g' * P⁻¹) = P * (diagHom n l * g') * P⁻¹ := by group
  show P * g' * P⁻¹ * (P * diagHom n l * P⁻¹) = P * diagHom n l * P⁻¹ * (P * g' * P⁻¹)
  rw [this, h2, hc.eq]

end Local

end GroupIso.Classical.P6bOddImg
