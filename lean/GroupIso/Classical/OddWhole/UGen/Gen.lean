import GroupIso.Classical.OddWhole.UGen.Moves

/-!
# `family:unitary-coordinate-generators`: the induction

The proof of `family:unitary-coordinate-generators` (proof of `family:unitary-coordinate-generators`) for a finite
field `K` with an involution `σ ≠ 1` and the standard Hermitian form (Gram matrix `1`).

* `exists_to_single` (`family:unitary-coordinate-generators`): for `|S| ≥ 3` and `s ∈ S`, every vector of Hermitian
  norm one supported on `S` is mapped to the basis vector `e_s` by an element of `⟨gens σ n⟩` that
  agrees with the identity outside `S × S`. By induction on the size of the support. A support of
  size two or more is shortened by the move on two coordinates `a, b` of the support with
  `N(v_a) + N(v_b) ≠ 0` (`family:unitary-coordinate-generators`), or, if three coordinates of the support have all
  pair sums zero (then the characteristic is two, `family:unitary-coordinate-generators`), by the move on these three
  coordinates. A support `{t}` is moved to `s` by a move on two coordinates (the coordinate
  permutations and scalings of `family:unitary-coordinate-generators`).
* `blkSub_le_closure` (`family:unitary-coordinate-generators`): by induction on `|S| ≥ 3`, every element `g ∈ SU_n`
  that agrees with the identity outside `S × S` lies in `⟨gens σ n⟩`. If `|S| > 3`, pick `s ∈ S`
  and `h` with `h g e_s = e_s` (`exists_to_single` for the column `g e_s`); then `h g` is unitary,
  so its row `s` is also that of the identity, and `h g` agrees with the identity outside
  `(S \ {s}) × (S \ {s})`.
* `closure_gens_eq`: the case `S = Fin n`.

Deviation (equivalent): the paper first shows that the unitary groups on at most three coordinates
and the diagonal torus generate `U_n` (`family:unitary-coordinate-generators`) and then passes to `SU_n` through the
determinant (`family:unitary-coordinate-generators`). Here every move is already a matrix of determinant one on three
coordinates, so the induction runs inside `SU_n` and the torus is not needed. The orthonormal
completions of `family:unitary-coordinate-generators` are written out as explicit matrices (`pairMat`, `tripMat`), so
the anisotropic-vector argument of `family:unitary-coordinate-generators` is not needed; the surjectivity of the norm
(`norm_onto`) is.

Everything here is proved and uses no cited axiom.
-/
namespace GroupIso.Classical.P6UGen

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- A unitary matrix whose column `s` is `e_s` has row `s` equal to `e_sᵀ`. -/
theorem row_of_col (σ : K ≃+* K) (A : Matrix (Fin n) (Fin n) K) (hA : (A.map σ)ᵀ * A = 1)
    (s : Fin n) (hcol : ∀ i, A i s = (1 : Matrix (Fin n) (Fin n) K) i s) (j : Fin n) :
    A s j = (1 : Matrix (Fin n) (Fin n) K) s j := by
  have h := congrFun (congrFun hA j) s
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => by rw [hcol k]] at h
  simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  apply σ.injective
  rw [h, Matrix.one_apply]
  by_cases hjs : j = s
  · simp [hjs]
  · simp [hjs, Ne.symm hjs]

/-- Two elements of a set of size at least three leave a third. -/
theorem exists_third {S : Finset (Fin n)} (hS : 3 ≤ S.card) (a b : Fin n) :
    ∃ c ∈ S, c ≠ a ∧ c ≠ b := by
  have h1 := Finset.pred_card_le_card_erase (s := S) (a := a)
  have h2 := Finset.pred_card_le_card_erase (s := S.erase a) (a := b)
  obtain ⟨c, hc⟩ : ((S.erase a).erase b).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨hcb, hc'⟩ := Finset.mem_erase.1 hc
  obtain ⟨hca, hcS⟩ := Finset.mem_erase.1 hc'
  exact ⟨c, hcS, hca, hcb⟩

/-- **Transitivity on vectors of norm one** (`family:unitary-coordinate-generators`): for `|S| ≥ 3` and `s ∈ S`, a
vector of Hermitian norm one supported on `S`, with `k` nonzero coordinates, is mapped to `e_s` by
an element of `⟨gens σ n⟩ ∩ blkSub σ S`. -/
theorem exists_to_single [Fintype K] [DecidableEq K] (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K)
    (hσσ : ∀ x, σ (σ x) = x) (S : Finset (Fin n)) (hS : 3 ≤ S.card) (s : Fin n) (hs : s ∈ S) :
    ∀ (k : ℕ) (v : Fin n → K), (Finset.univ.filter fun i => v i ≠ 0).card = k →
      (∀ i, i ∉ S → v i = 0) → hermNorm σ v = 1 →
      ∃ g : GL (Fin n) K, g ∈ Subgroup.closure (gens σ n) ∧ g ∈ blkSub σ S ∧
        (g : Matrix (Fin n) (Fin n) K) *ᵥ v = Pi.single s 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro v hk hvS hv1
  set T := Finset.univ.filter fun i => v i ≠ 0 with hT
  have hmemT : ∀ i, i ∈ T ↔ v i ≠ 0 := fun i => by simp [hT]
  have hTS : ∀ i, v i ≠ 0 → i ∈ S := fun i hi => by
    by_contra h
    exact hi (hvS i h)
  have hNσ : ∀ i j, σ (v i * σ (v i) + v j * σ (v j)) = v i * σ (v i) + v j * σ (v j) :=
    fun i j => by simp only [map_add, map_mul, hσσ, mul_comm]
  -- One step of the induction: a move that shortens the support.
  have step : ∀ g : GL (Fin n) K, g ∈ Subgroup.closure (gens σ n) → g ∈ blkSub σ S →
      ∀ x ∈ T, (∀ i, ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) i ≠ 0 → i ∈ T ∧ i ≠ x) →
      ∃ g : GL (Fin n) K, g ∈ Subgroup.closure (gens σ n) ∧ g ∈ blkSub σ S ∧
        (g : Matrix (Fin n) (Fin n) K) *ᵥ v = Pi.single s 1 := by
    intro g hcl hbl x hx hsupp
    set w := (g : Matrix (Fin n) (Fin n) K) *ᵥ v with hw
    have hlt : (Finset.univ.filter fun i => w i ≠ 0).card < k := by
      rw [← hk]
      apply Finset.card_lt_card
      refine Finset.ssubset_of_subset_of_ssubset (s₂ := T.erase x) ?_ (Finset.erase_ssubset hx)
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨h1, h2⟩ := hsupp i hi
      exact Finset.mem_erase.2 ⟨h2, h1⟩
    have hwS : ∀ i, i ∉ S → w i = 0 := fun i hi => by
      rw [hw, blkSub_mulVec_out σ hbl v i hi]
      exact hvS i hi
    have hw1 : hermNorm σ w = 1 := by
      rw [hw, hermNorm_mulVec σ _ ((mem_suG_iff σ g).1 hbl.1).1, hv1]
    obtain ⟨g', hcl', hbl', hg'⟩ := ih _ hlt w rfl hwS hw1
    refine ⟨g' * g, mul_mem hcl' hcl, mul_mem hbl' hbl, ?_⟩
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← hw, hg']
  -- A move on two coordinates `x, y` of the support with `N(v_x) + N(v_y) ≠ 0`.
  have pairRed : ∀ x y z, x ∈ T → y ∈ T → z ∈ S → x ≠ y → x ≠ z → y ≠ z →
      v x * σ (v x) + v y * σ (v y) ≠ 0 →
      ∃ g : GL (Fin n) K, g ∈ Subgroup.closure (gens σ n) ∧ g ∈ blkSub σ S ∧
        (g : Matrix (Fin n) (Fin n) K) *ᵥ v = Pi.single s 1 := by
    intro x y z hx hy hz hxy hxz hyz hN
    obtain ⟨l, hl⟩ := norm_onto σ hσ hσσ hN (hNσ x y)
    have hl0 : l ≠ 0 := by
      rintro rfl
      exact hN (by rw [← hl, zero_mul])
    obtain ⟨g, hcl, hbl, hg⟩ := pair_move σ hσσ (hTS x ((hmemT x).1 hx))
      (hTS y ((hmemT y).1 hy)) hz hxy hxz hyz v hl0 hl
    refine step g hcl hbl y hy fun i hi => ?_
    rw [hg] at hi
    by_cases hiy : i = y
    · subst hiy
      simp at hi
    by_cases hix : i = x
    · subst hix
      exact ⟨hx, hxy⟩
    · rw [Function.update_of_ne hiy, Function.update_of_ne hix] at hi
      exact ⟨(hmemT i).2 hi, hiy⟩
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · -- Support of size at most one.
    interval_cases k
    · exfalso
      have hv0 : ∀ i, v i = 0 := fun i => by
        by_contra h
        have : i ∈ T := (hmemT i).2 h
        rw [Finset.card_eq_zero.1 hk] at this
        simp at this
      simp [hermNorm, hv0] at hv1
    · obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hk
      have hvt : ∀ i, i ≠ t → v i = 0 := fun i hi => by
        by_contra h
        have : i ∈ T := (hmemT i).2 h
        rw [ht, Finset.mem_singleton] at this
        exact hi this
      have hNt : v t * σ (v t) = 1 := by
        rw [← hv1, hermNorm, Finset.sum_eq_single t (fun i _ hi => by simp [hvt i hi]) (by simp),
          mul_comm]
      have htS : t ∈ S := hTS t fun h => by simp [h] at hNt
      by_cases hts : t = s
      · subst hts
        obtain ⟨u, huS, hut, -⟩ := exists_third hS t t
        obtain ⟨w, hwS, hwt, hwu⟩ := exists_third hS t u
        obtain ⟨g, hcl, hbl, hg⟩ := pair_move σ hσσ hs huS hwS (Ne.symm hut) (Ne.symm hwt)
          (Ne.symm hwu) v one_ne_zero (by rw [hvt u hut, hNt]; simp)
        refine ⟨g, hcl, hbl, ?_⟩
        rw [hg]
        funext i
        by_cases hiu : i = u
        · subst hiu
          simp [hut]
        by_cases hit : i = t
        · subst hit
          simp [Function.update_of_ne hiu]
        · rw [Function.update_of_ne hiu, Function.update_of_ne hit, hvt i hit,
            Pi.single_eq_of_ne hit]
      · obtain ⟨w, hwS, hws, hwt⟩ := exists_third hS s t
        obtain ⟨g, hcl, hbl, hg⟩ := pair_move σ hσσ hs htS hwS (Ne.symm hts) (Ne.symm hws)
          (Ne.symm hwt) v one_ne_zero (by rw [hvt s (Ne.symm hts), hNt]; simp)
        refine ⟨g, hcl, hbl, ?_⟩
        rw [hg]
        funext i
        by_cases hit : i = t
        · subst hit
          simp [hts]
        by_cases his : i = s
        · subst his
          simp [Function.update_of_ne hit]
        · rw [Function.update_of_ne hit, Function.update_of_ne his, hvt i hit,
            Pi.single_eq_of_ne his]
  · -- Support of size at least two.
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < T.card by omega)
    by_cases hNab : v a * σ (v a) + v b * σ (v b) = 0
    · -- A third coordinate `c` of the support.
      obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ T, c ≠ a ∧ c ≠ b := by
        by_contra hno
        push Not at hno
        apply one_ne_zero (α := K)
        rw [← hv1, hermNorm, ← Finset.sum_subset (Finset.subset_univ {a, b}) fun i _ hi => ?_,
          Finset.sum_pair hab, mul_comm (σ (v a)), mul_comm (σ (v b)), hNab]
        have : v i = 0 := by
          by_contra h
          have h' := hno i ((hmemT i).2 h)
          by_cases hia : i = a
          · exact hi (by simp [hia])
          · exact hi (by simp [h' hia])
        simp [this]
      by_cases hNac : v a * σ (v a) + v c * σ (v c) = 0
      · by_cases hNbc : v b * σ (v b) + v c * σ (v c) = 0
        · obtain ⟨g, hcl, hbl, μ, hμ, hg⟩ := triple_move σ hσ hσσ (hTS a ((hmemT a).1 ha))
            (hTS b ((hmemT b).1 hb)) (hTS c ((hmemT c).1 hc)) hab (Ne.symm hca) (Ne.symm hcb) v
            ((hmemT a).1 ha) ((hmemT b).1 hb) ((hmemT c).1 hc) hNab hNac hNbc
          refine step g hcl hbl b hb fun i hi => ?_
          rw [hg] at hi
          by_cases hic : i = c
          · subst hic
            simp at hi
          by_cases hib : i = b
          · subst hib
            simp [Function.update_of_ne hic] at hi
          by_cases hia : i = a
          · subst hia
            exact ⟨ha, hab⟩
          · rw [Function.update_of_ne hic, Function.update_of_ne hib,
              Function.update_of_ne hia] at hi
            exact ⟨(hmemT i).2 hi, hib⟩
        · exact pairRed b c a hb hc (hTS a ((hmemT a).1 ha)) (Ne.symm hcb) (Ne.symm hab) hca
            hNbc
      · exact pairRed a c b ha hc (hTS b ((hmemT b).1 hb)) (Ne.symm hca) hab hcb hNac
    · obtain ⟨c, hcS, hca, hcb⟩ := exists_third hS a b
      exact pairRed a b c ha hb hcS hab (Ne.symm hca) (Ne.symm hcb) hNab

/-- **Generation on a set of coordinates** (`family:unitary-coordinate-generators`): for `|S| ≥ 3`, every element of
`SU_n` that agrees with the identity outside `S × S` lies in `⟨gens σ n⟩`. -/
theorem blkSub_le_closure [Fintype K] (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K)
    (hσσ : ∀ x, σ (σ x) = x) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k + 3 → blkSub σ S ≤ Subgroup.closure (gens σ n) := by
  intro k
  induction k with
  | zero =>
    intro S hS g hg
    exact Subgroup.subset_closure (Set.mem_iUnion.2 ⟨S, Set.mem_iUnion.2 ⟨hS, hg⟩⟩)
  | succ k ih =>
    intro S hS g hg
    classical
    obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have hu := ((mem_suG_iff σ g).1 hg.1).1
    set v : Fin n → K := fun i => (g : Matrix (Fin n) (Fin n) K) i s with hv
    have hvS : ∀ i, i ∉ S → v i = 0 := fun i hi => by
      rw [hv]
      dsimp only
      rw [hg.2 i s (Or.inl hi), Matrix.one_apply_ne fun h => hi (by rw [h]; exact hs)]
    have hv1 : hermNorm σ v = 1 := by
      have h := congrFun (congrFun hu s) s
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      simpa [hermNorm, hv] using h
    obtain ⟨h, hcl, hbl, hhv⟩ := exists_to_single σ hσ hσσ S (by omega) s hs _ v rfl hvS hv1
    have hcol : ∀ i, ((h * g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i s =
        (1 : Matrix (Fin n) (Fin n) K) i s := by
      intro i
      have h1 := congrFun hhv i
      rw [Units.val_mul, Matrix.mul_apply]
      rw [Matrix.mulVec, dotProduct] at h1
      rw [h1, Pi.single_apply, Matrix.one_apply]
    have hhg : h * g ∈ blkSub σ (S.erase s) := by
      refine ⟨mul_mem hbl.1 hg.1, fun i j hij => ?_⟩
      by_cases hiS : i ∉ S ∨ j ∉ S
      · exact (mul_mem hbl hg).2 i j hiS
      push Not at hiS
      rcases hij with hi | hj
      · have his : i = s := by
          by_contra h'
          exact hi (Finset.mem_erase.2 ⟨h', hiS.1⟩)
        subst his
        exact row_of_col σ _ ((mem_suG_iff σ _).1 (mul_mem hbl.1 hg.1)).1 i hcol j
      · have hjs : j = s := by
          by_contra h'
          exact hj (Finset.mem_erase.2 ⟨h', hiS.2⟩)
        subst hjs
        exact hcol i
    have hmem := ih (S.erase s) (by rw [Finset.card_erase_of_mem hs, hS]; rfl) hhg
    have hg' : g = h⁻¹ * (h * g) := by group
    rw [hg']
    exact mul_mem (inv_mem hcl) hmem

/-- The statement of `family:unitary-coordinate-generators` for the generating set
`gens σ n`: for a finite field `K` with an involution `σ ≠ 1` and `n ≥ 3`, the elements of `SU_n`
(Gram matrix `1`) that agree with the identity outside `I × I`, `|I| = 3`, generate `SU_n`. -/
theorem closure_gens_eq [Fintype K] (hn3 : 3 ≤ n) (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K)
    (hσσ : ∀ x, σ (σ x) = x) : Subgroup.closure (gens σ n) = suG σ 1 := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro g hg
    obtain ⟨I, hI⟩ := Set.mem_iUnion.1 hg
    obtain ⟨-, hg'⟩ := Set.mem_iUnion.1 hI
    exact hg'.1
  · intro g hg
    have hS : (Finset.univ : Finset (Fin n)).card = (n - 3) + 3 := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    exact blkSub_le_closure σ hσ hσσ (n - 3) Finset.univ hS
      ⟨hg, fun i j h => by simp at h⟩

end GroupIso.Classical.P6UGen
