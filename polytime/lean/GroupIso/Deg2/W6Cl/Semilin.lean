import GroupIso.Deg2.W6Cl.TraceDual
import GroupIso.Classical.OddWhole.ExtBase

/-!
# Semilinear intertwiners and common scalar eigenspaces

Two elementary facts for the count of the scalar-shift tuples in odd characteristic (`family:projected-equation-construction`, with `family:scalar-shifts`; the count is in the docstring of
`W5Cl.odd_shifts`):

* `exists_semilinear`: over a finite field `K` of characteristic `p`, an additive bijection `Q`
  of `K^n` intertwining an irreducible family `g` of matrices with a family `h`
  (`Q (g v) = h (Q v)`) can be replaced by a bijection `S = Q ∘ R` that is semilinear for a field
  automorphism, with `R` commuting with `g`. (The Frobenius parts of `Q` sum to `Q`, each
  intertwines, and a nonzero one is bijective by irreducibility.)
* `eigen_card_le`: simultaneous eigenvectors of a family of linear operators with distinct tuples
  of eigenvalues are linearly independent, so there are at most `dim M` such tuples (the
  "at most `n²` nonzero common scalar eigenspaces" of `family:scalar-shifts`).
-/

namespace GroupIso.W6Cl

open Module Matrix

/-! ### Additive maps over `F_p` -/

section Fp

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem algebraMap_zmod_smul (c : ZMod p) (v : V) :
    letI := ZMod.algebra K p
    algebraMap (ZMod p) K c • v = c.val • v := by
  let := ZMod.algebra K p
  have : algebraMap (ZMod p) K c = (c.val : K) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    rw [map_natCast]
  rw [this, Nat.cast_smul_eq_nsmul]

/-- An additive map of `K`-modules commutes with the scalars of `F_p`. -/
theorem klin_zmod (X : V →+ W) :
    letI := ZMod.algebra K p
    KLin (ZMod p) K X := by
  let := ZMod.algebra K p
  intro c v
  rw [algebraMap_zmod_smul, algebraMap_zmod_smul, map_nsmul]

end Fp

/-! ### Semilinear intertwiners -/

section Semilinear

variable {K : Type} [Field K] [Fintype K] {n : ℕ} {ι : Type*}

/-- **A semilinear intertwiner** (`family:projected-equation-construction`, the identification of twisted occurrences,
`family:projected-equation-construction`). If `Q` is an additive bijection of `K^n` with `Q (g_i v) = h_i (Q v)` and the family
`g` is irreducible, then some bijection `S = Q ∘ R` is semilinear for a field automorphism `σ`,
where `R` is an additive bijection commuting with every `g_i`. -/
theorem exists_semilinear (p : ℕ) [Fact p.Prime] [CharP K p] (g h : ι → Matrix (Fin n) (Fin n) K)
    (hirr : GroupIso.Classical.P6Ext.IrredFam g) (Q : (Fin n → K) ≃+ (Fin n → K))
    (hQ : ∀ i v, Q (g i *ᵥ v) = h i *ᵥ Q v) :
    ∃ (σ : K ≃+* K) (S R : (Fin n → K) ≃+ (Fin n → K)), (∀ (κ : K) v, S (κ • v) = σ κ • S v) ∧
      (∀ i v, R (g i *ᵥ v) = g i *ᵥ R v) ∧ ∀ v, S v = Q (R v) := by
  let := ZMod.algebra K p
  by_cases hV : ∀ v : Fin n → K, v = 0
  · refine ⟨RingEquiv.refl K, Q, AddEquiv.refl _, fun κ v => ?_, fun i v => ?_, fun v => rfl⟩
    · rw [hV v, smul_zero, map_zero, smul_zero]
    · rw [hV v, mulVec_zero, map_zero, mulVec_zero]
  push Not at hV
  obtain ⟨v₀, hv₀⟩ := hV
  set b := Module.finBasis (ZMod p) K
  set S : ℕ → (Fin n → K) → (Fin n → K) := fun s => semiPart b (iterateFrobenius K p s) Q.toAddMonoidHom
  have hsum : ∀ v, ∑ s ∈ Finset.range (finrank (ZMod p) K), S s v = Q v := fun v =>
    sum_semiPart_frob b (klin_zmod Q.toAddMonoidHom) v
  have hQ0 : Q v₀ ≠ 0 := fun h => hv₀ (Q.injective (h.trans (map_zero Q).symm))
  obtain ⟨s, -, hs⟩ : ∃ s ∈ Finset.range (finrank (ZMod p) K), S s v₀ ≠ 0 := by
    by_contra! h
    exact hQ0 ((hsum v₀).symm.trans (Finset.sum_eq_zero h))
  -- the part `S s`
  have hadd : ∀ v w, S s (v + w) = S s v + S s w := semiPart_add _ _ _
  have hsmul : ∀ (κ : K) v, S s (κ • v) = iterateFrobenius K p s κ • S s v :=
    semiPart_smul b (frob_fix s) (klin_zmod Q.toAddMonoidHom)
  have hint : ∀ i v, S s (g i *ᵥ v) = h i *ᵥ S s v := by
    intro i v
    simp only [S, semiPart, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mulVec_smul, AddEquiv.coe_toAddMonoidHom, hQ]
  -- injective by irreducibility
  have hinj : Function.Injective (S s) := by
    let U : Submodule K (Fin n → K) :=
      { carrier := {v | S s v = 0}
        add_mem' := fun {v w} hv hw => by
          simp only [Set.mem_ofPred_eq] at hv hw ⊢; rw [hadd, hv, hw, add_zero]
        zero_mem' := by
          simp only [Set.mem_ofPred_eq]
          simpa using hsmul 0 0
        smul_mem' := fun κ v hv => by
          simp only [Set.mem_ofPred_eq] at hv ⊢; rw [hsmul, hv, smul_zero] }
    rcases hirr U fun i v hv => by
        simp only [U, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq] at hv ⊢
        rw [hint, hv, mulVec_zero] with hU | hU
    · intro v w hvw
      have hm : v - w ∈ U := by
        show S s (v - w) = 0
        have := hadd (v - w) w
        rw [sub_add_cancel, hvw] at this
        exact (add_eq_right.1 this.symm)
      rw [hU, Submodule.mem_bot] at hm
      exact sub_eq_zero.1 hm
    · exact absurd (show S s v₀ = 0 from (hU ▸ Submodule.mem_top : v₀ ∈ U)) hs
  have hbij : Function.Bijective (S s) := ⟨hinj, Finite.surjective_of_injective hinj⟩
  have h0 : S s 0 = 0 := by simpa using hsmul 0 0
  set Se : (Fin n → K) ≃+ (Fin n → K) :=
    AddEquiv.ofBijective (({ toFun := S s, map_zero' := h0, map_add' := hadd } :
      (Fin n → K) →+ (Fin n → K))) hbij
  have hfrob : Function.Bijective (iterateFrobenius K p s) :=
    ⟨(iterateFrobenius K p s).injective, Finite.surjective_of_injective
      (iterateFrobenius K p s).injective⟩
  refine ⟨RingEquiv.ofBijective _ hfrob, Se, Se.trans Q.symm, fun κ v => hsmul κ v, fun i v => ?_,
    fun v => ?_⟩
  · simp only [AddEquiv.trans_apply]
    show Q.symm (S s (g i *ᵥ v)) = g i *ᵥ Q.symm (S s v)
    rw [hint]
    apply Q.injective
    rw [hQ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  · simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

end Semilinear

/-! ### Common scalar eigenspaces -/

section Eigen

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {J Λ : Type*}

/-- Simultaneous eigenvectors with distinct tuples of eigenvalues are linearly independent. -/
theorem eigen_linearIndependent (T : J → M →ₗ[K] M) (κ : Λ → J → K)
    (hκ : Function.Injective κ) (v : Λ → M) (hv : ∀ l, v l ≠ 0)
    (hT : ∀ l j, T j (v l) = κ l j • v l) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    intro c hc i hi
    rw [Finset.sum_insert has] at hc
    have hs : ∀ l ∈ s, c l = 0 := by
      intro l hl
      have hne : κ l ≠ κ a := fun h => has (hκ h ▸ hl)
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      have h1 := congrArg (fun w => T j w - κ a j • w) hc
      simp only [map_add, map_sum, map_smul, hT, smul_add, Finset.smul_sum, map_zero,
        smul_zero, sub_zero, smul_smul] at h1
      rw [add_sub_add_comm, mul_comm, sub_self, zero_add, ← Finset.sum_sub_distrib] at h1
      simp_rw [← sub_smul] at h1
      have := ih (fun l => c l * κ l j - κ a j * c l) h1 l hl
      rw [mul_comm (κ a j), ← mul_sub] at this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hj)
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Finset.sum_eq_zero fun l hl => by rw [hs l hl, zero_smul], add_zero] at hc
      exact (smul_eq_zero.1 hc).resolve_right (hv _)
    · exact hs i hi

/-- **At most `dim M` common scalar eigenspaces** (`family:scalar-shifts`). -/
theorem eigen_card_le [FiniteDimensional K M] [Fintype Λ] (T : J → M →ₗ[K] M) (κ : Λ → J → K)
    (hκ : Function.Injective κ) (v : Λ → M) (hv : ∀ l, v l ≠ 0)
    (hT : ∀ l j, T j (v l) = κ l j • v l) : Fintype.card Λ ≤ finrank K M :=
  (eigen_linearIndependent T κ hκ v hv hT).fintype_card_le_finrank

end Eigen

end GroupIso.W6Cl
