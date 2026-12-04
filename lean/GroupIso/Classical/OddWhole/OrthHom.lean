import GroupIso.Classical.OddWhole.OrthLevi

/-!
# Orthogonal factors: additive equivariant maps of `SL_m(K)`

Helpers for the radical step `std_radical_nat` (`family:odd-whole-hom`, "Natural intertwiner
matching"): an additive map `α : K^m → K^m` with `α(g y) = g^{[r]} α(y)` for `g ∈ SL_m(K)` is
`y ↦ κ y^{[r]}` (`hom_nat`), and with `α(g y) = (g^{[r]})^{-t} α(y)` it is zero (`hom_dual`),
`m ≥ 3`. Elementary: the stabilizer of `e_i` contains the transvections `1 + E_ab`, `b ≠ i`, which
force `α(λ e_i)` onto the line of `e_i` (respectively to zero), and `1 + E_ji` and the diagonal
torus fix the scalar. An additive `SL_m(K)`-invariant function of alternating matrices vanishes
(`alt_invariant_zero`). Proved.
-/

namespace GroupIso.Classical.P6Orth

open Matrix GroupIso.Classical

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

/-- The transvections lie in `SL_m(K)`. -/
theorem tGL_mem_slG {i j : Fin m} (hij : i ≠ j) (c : K) : tGL hij c ∈ slG K m := by
  rw [slG, MonoidHom.mem_ker]
  apply Units.ext
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  exact Matrix.det_transvection_of_ne i j hij c

/-- Transvections with entry `±1` are fixed by the Frobenius twist. -/
theorem twist_tGL (r : ℕ) {i j : Fin m} (hij : i ≠ j) :
    ((twistHom p m r (tGL hij (1 : K)) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      Matrix.transvection i j 1 := by
  change (Matrix.transvection i j (1 : K)).map (iterateFrobenius K p r) = _
  ext a b
  simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply]

theorem twist_tGL_inv (r : ℕ) {i j : Fin m} (hij : i ≠ j) :
    ((((twistHom p m r (tGL hij (1 : K)))⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K) =
      Matrix.transvection i j (-1) := by
  rw [← map_inv]
  change (Matrix.transvection i j (-(1 : K))).map (iterateFrobenius K p r) = _
  ext a b
  simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem exists_third (hm : 3 ≤ m) (i j : Fin m) : ∃ b : Fin m, b ≠ i ∧ b ≠ j := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (Fin m)) ⊆ {i, j} := fun b _ => by
    by_cases hb : b = i
    · simp [hb]
    · simp [h b hb]
  have := Finset.card_le_card this
  simp at this
  have := Finset.card_le_two (a := i) (b := j)
  omega

/-- **Dual targets**: an additive map `α : K^m → K^m` with `α(g y) = (g^{[r]})^{-t} α(y)` for
`g ∈ SL_m(K)`, `m ≥ 3`, vanishes. -/
theorem hom_dual (hm : 3 ≤ m) (r : ℕ) (α : (Fin m → K) → (Fin m → K))
    (hadd : ∀ y y', α (y + y') = α y + α y')
    (heq : ∀ g ∈ slG K m, ∀ y, α ((g : Matrix (Fin m) (Fin m) K) *ᵥ y) =
      ((((twistHom p m r g)⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ α y) :
    ∀ y, α y = 0 := by
  have h0 : α 0 = 0 := by
    have := hadd 0 0; simp only [add_zero] at this
    exact left_eq_add.mp this
  -- `α(λ e_i) = 0`
  have hsingle : ∀ (i : Fin m) (c : K), α (Pi.single i c) = 0 := by
    intro i c
    funext a
    obtain ⟨b, hbi, hba⟩ := exists_third hm i a
    have hab : a ≠ b := Ne.symm hba
    have h := heq (tGL hab 1) (tGL_mem_slG hab 1) (Pi.single i c)
    have hfix : ((tGL hab (1 : K) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ Pi.single i c =
        Pi.single i c := by
      change Matrix.transvection a b 1 *ᵥ Pi.single i c = _
      rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
      simp [Ne.symm hbi]
    rw [hfix, twist_tGL_inv, Matrix.transvection, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_single, Matrix.add_mulVec, Matrix.one_mulVec] at h
    have := congrFun h b
    simp [Matrix.single_mulVec] at this
    simpa using this
  intro y
  have hy : y = ∑ i, Pi.single i (y i) := by
    funext a; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∀ s : Finset (Fin m), α (∑ i ∈ s, Pi.single i (y i)) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert i s hi ih => rw [Finset.sum_insert hi, hadd, hsingle, ih, add_zero]
  rw [hy]
  exact hsum _

/-- **Natural targets**: an additive map `α : K^m → K^m` with `α(g y) = g^{[r]} α(y)` for
`g ∈ SL_m(K)`, `m ≥ 3`, is `y ↦ κ y^{[r]}`. -/
theorem hom_nat (hm : 3 ≤ m) (r : ℕ) (α : (Fin m → K) → (Fin m → K))
    (hadd : ∀ y y', α (y + y') = α y + α y')
    (heq : ∀ g ∈ slG K m, ∀ y, α ((g : Matrix (Fin m) (Fin m) K) *ᵥ y) =
      ((twistHom p m r g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ α y) :
    ∃ κ : K, ∀ y, α y = κ • fun i => iterateFrobenius K p r (y i) := by
  set φ := iterateFrobenius K p r
  have h0 : α 0 = 0 := by
    have := hadd 0 0; simp only [add_zero] at this
    exact left_eq_add.mp this
  -- Step 1: `α(c e_i) ∈ K e_i`
  have hline : ∀ (i : Fin m) (c : K), α (Pi.single i c) = Pi.single i (α (Pi.single i c) i) := by
    intro i c
    funext b
    by_cases hbi : b = i
    · subst hbi; simp
    obtain ⟨a, hab, -⟩ := exists_third hm b i
    have h := heq (tGL hab 1) (tGL_mem_slG hab 1) (Pi.single i c)
    have hfix : ((tGL hab (1 : K) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ Pi.single i c =
        Pi.single i c := by
      change Matrix.transvection a b 1 *ᵥ Pi.single i c = _
      rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
      simp [hbi]
    rw [hfix, twist_tGL, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec] at h
    have := congrFun h a
    simp [Matrix.single_mulVec] at this
    simp [hbi, this]
  set f : Fin m → K → K := fun i c => α (Pi.single i c) i
  -- Step 2: the torus
  have htorus : ∀ (i : Fin m) (μ : K), μ ≠ 0 → f i μ = φ μ * f i 1 := by
    intro i μ hμ
    obtain ⟨j, hji, -⟩ := exists_third hm i i
    set d : Fin m → K := Function.update (Function.update 1 i μ) j μ⁻¹
    have hd0 : ∀ l, d l ≠ 0 := fun l => by
      by_cases hl : l = j
      · subst hl; simp [d, hμ]
      · by_cases hl' : l = i
        · subst hl'; simp [d, hl, hμ]
        · simp [d, hl, hl']
    have hdet : diagGL d hd0 ∈ slG K m := by
      rw [slG, MonoidHom.mem_ker]
      apply Units.ext
      simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, diagGL_coe,
        Matrix.det_diagonal]
      rw [show (Finset.univ : Finset (Fin m)) = insert j (insert i (Finset.univ.erase i |>.erase j))
        by ext l; by_cases h1 : l = j <;> by_cases h2 : l = i <;> simp [h1, h2]]
      rw [Finset.prod_insert (by simp [hji]), Finset.prod_insert (by simp)]
      rw [Finset.prod_eq_one fun l hl => by
        simp only [Finset.mem_erase] at hl
        simp [d, hl.1, hl.2.1]]
      simp [d, hji.symm, hμ]
    have h := heq _ hdet (Pi.single i 1)
    have hdv : ((diagGL d hd0 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ Pi.single i 1 =
        Pi.single i μ := by
      rw [diagGL_coe, Matrix.mulVec_single]
      funext l; simp [d, Pi.single_apply, hji.symm]
    rw [hdv, hline i 1] at h
    have hmap : ((twistHom p m r (diagGL d hd0) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
        Matrix.diagonal fun l => φ (d l) := by
      change (Matrix.diagonal d).map φ = _
      simp
    rw [hmap, Matrix.mulVec_single] at h
    have := congrFun h i
    simpa [f, d, Pi.single_apply, hji.symm, mul_comm] using this
  -- Step 3: `f i 1 = f j 1`
  have hconst : ∀ i j : Fin m, f i 1 = f j 1 := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    have hji : j ≠ i := Ne.symm hij
    have h := heq (tGL hji 1) (tGL_mem_slG hji 1) (Pi.single i 1)
    have hgv : ((tGL hji (1 : K) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ Pi.single i 1 =
        Pi.single i 1 + Pi.single j 1 := by
      change Matrix.transvection j i 1 *ᵥ Pi.single i 1 = _
      rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
      simp
      rfl
    rw [hgv, hadd, twist_tGL, hline i 1, hline j 1, Matrix.transvection, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.single_mulVec] at h
    have := congrFun h j
    simpa [Pi.single_apply, hij, hji] using this.symm
  -- Step 4
  have hm0 : 0 < m := by omega
  refine ⟨f ⟨0, hm0⟩ 1, fun y => ?_⟩
  have hc : ∀ (i : Fin m) (c : K), α (Pi.single i c) = Pi.single i (φ c * f ⟨0, hm0⟩ 1) := by
    intro i c
    rw [hline i c]
    by_cases hc0 : c = 0
    · subst hc0; simp [h0]
    · change Pi.single i (f i c) = (Pi.single i (φ c * f ⟨0, hm0⟩ 1) : Fin m → K)
      rw [htorus i c hc0, hconst i ⟨0, hm0⟩]
  have hy : y = ∑ i, Pi.single i (y i) := by
    funext a; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∀ s : Finset (Fin m), α (∑ i ∈ s, Pi.single i (y i)) =
      ∑ i ∈ s, Pi.single i (φ (y i) * f ⟨0, hm0⟩ 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert i s hi ih => rw [Finset.sum_insert hi, hadd, hc, ih, Finset.sum_insert hi]
  rw [hy, hsum]
  funext a
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

/-- `diag(μ at i, ν at j)` with `μ ν = 1` lies in `SL_m(K)`. -/
theorem diag_two_mem_slG {i j : Fin m} (hji : j ≠ i) {μ ν : K} (hμν : μ * ν = 1)
    (hd0 : ∀ l, Function.update (Function.update (1 : Fin m → K) i μ) j ν l ≠ 0) :
    diagGL _ hd0 ∈ slG K m := by
  rw [slG, MonoidHom.mem_ker]
  apply Units.ext
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, diagGL_coe,
    Matrix.det_diagonal]
  rw [show (Finset.univ : Finset (Fin m)) = insert j (insert i (Finset.univ.erase i |>.erase j))
    by ext l; by_cases h1 : l = j <;> by_cases h2 : l = i <;> simp [h1, h2]]
  rw [Finset.prod_insert (by simp [hji]), Finset.prod_insert (by simp)]
  rw [Finset.prod_eq_one fun l hl => by
    simp only [Finset.mem_erase] at hl
    simp [hl.1, hl.2.1]]
  simp [hji.symm, mul_comm, hμν]

/-- An additive `SL_m(K)`-invariant function of alternating matrices vanishes (`m ≥ 3`,
characteristic not two). -/
theorem alt_invariant_zero {k' : ℕ} (hm : 3 ≤ m) (h2 : (2 : K) ≠ 0)
    (ζ : Matrix (Fin m) (Fin m) K → (Fin k' → K))
    (hadd : ∀ A A', Aᵀ = -A → A'ᵀ = -A' → ζ (A + A') = ζ A + ζ A')
    (hinv : ∀ g ∈ slG K m, ∀ A, Aᵀ = -A →
      ζ ((g : Matrix (Fin m) (Fin m) K) * A * ((g : Matrix (Fin m) (Fin m) K))ᵀ) = ζ A) :
    ∀ A, Aᵀ = -A → ζ A = 0 := by
  have h0 : ζ 0 = 0 := by
    have := hadd 0 0 (by simp) (by simp); simp only [add_zero] at this
    exact left_eq_add.mp this
  -- elementary alternating matrices
  have helem : ∀ (a b : Fin m) (c : K),
      ζ (c • (Matrix.single a b 1 - Matrix.single b a 1)) = 0 := by
    intro a b c
    by_cases hab : a = b
    · subst hab; simp [h0]
    set X : Matrix (Fin m) (Fin m) K := c • (Matrix.single a b 1 - Matrix.single b a 1)
    have hX : Xᵀ = -X := by
      simp only [X, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_single]
      module
    obtain ⟨j, hja, hjb⟩ := exists_third hm a b
    have hd0 : ∀ l, Function.update (Function.update (1 : Fin m → K) a (-1)) j (-1) l ≠ 0 := by
      intro l
      by_cases h1 : l = j
      · subst h1; simp
      · by_cases h2' : l = a
        · subst h2'; simp [h1]
        · simp [h1, h2']
    have hg := diag_two_mem_slG hja (by norm_num : (-1 : K) * -1 = 1) hd0
    have hconj : ((diagGL _ hd0 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * X *
        ((diagGL _ hd0 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ = -X := by
      have hdd : ∀ (d : Fin m → K) (x y : Fin m) (e : K), Matrix.diagonal d * Matrix.single x y e *
          Matrix.diagonal d = Matrix.single x y (d x * e * d y) := fun d x y e => by
        ext p q
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; ring
        · simp
      rw [diagGL_coe, Matrix.diagonal_transpose]
      simp only [X, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hdd]
      have hda : Function.update (Function.update (1 : Fin m → K) a (-1)) j (-1) a = -1 := by
        simp [Ne.symm hja]
      have hdb : Function.update (Function.update (1 : Fin m → K) a (-1)) j (-1) b = 1 := by
        simp [Ne.symm hjb, Ne.symm hab]
      rw [hda, hdb]
      have hs : ∀ x y : Fin m, Matrix.single x y (-1 : K) = -Matrix.single x y 1 := fun x y => by
        ext p q; simp only [Matrix.single_apply, Matrix.neg_apply]; split_ifs <;> simp
      simp only [mul_one, mul_neg, hs]
      show _ = -(c • (Matrix.single a b (1 : K) - Matrix.single b a 1))
      module
    have h1 := hinv _ hg X hX
    rw [hconj] at h1
    have h2' := hadd X (-X) hX (by rw [Matrix.transpose_neg, hX])
    rw [add_neg_cancel, h0, h1, ← two_smul K (ζ X)] at h2'
    exact (smul_eq_zero.1 h2'.symm).resolve_left h2
  intro A hA
  have hdecomp : A = ∑ a, ∑ b, ((2 : K)⁻¹ * A a b) •
      (Matrix.single a b 1 - Matrix.single b a 1) := by
    ext p q
    have hqp : A q p = -A p q := by
      have := congrFun (congrFun hA p) q; simpa using this
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
      smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
    simp [ite_and, Finset.sum_ite_eq', hqp]
    rw [← mul_two, mul_comm, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hP : ∀ s t : Finset (Fin m), (∑ a ∈ s, ∑ b ∈ t, ((2 : K)⁻¹ * A a b) •
      (Matrix.single a b 1 - Matrix.single b a (1 : K)))ᵀ =
        -(∑ a ∈ s, ∑ b ∈ t, ((2 : K)⁻¹ * A a b) • (Matrix.single a b 1 - Matrix.single b a 1)) ∧
      ζ (∑ a ∈ s, ∑ b ∈ t, ((2 : K)⁻¹ * A a b) •
        (Matrix.single a b 1 - Matrix.single b a 1)) = 0 := by
    intro s t
    refine Finset.sum_induction _ (fun B => Bᵀ = -B ∧ ζ B = 0)
      (fun B B' hB hB' => ⟨by rw [Matrix.transpose_add, hB.1, hB'.1, neg_add],
        by rw [hadd B B' hB.1 hB'.1, hB.2, hB'.2, add_zero]⟩) ⟨by simp, h0⟩ fun a _ => ?_
    refine Finset.sum_induction _ (fun B => Bᵀ = -B ∧ ζ B = 0)
      (fun B B' hB hB' => ⟨by rw [Matrix.transpose_add, hB.1, hB'.1, neg_add],
        by rw [hadd B B' hB.1 hB'.1, hB.2, hB'.2, add_zero]⟩) ⟨by simp, h0⟩ fun b _ => ?_
    refine ⟨?_, helem a b _⟩
    simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_single]
    module
  rw [hdecomp]
  exact (hP _ _).2

end GroupIso.Classical.P6Orth
