import GroupIso.Classical.P6bPrSteps.SignSep
import GroupIso.Classical.Pairing.CubicA

/-!
# The constituents occurring in degree at most two of a cubic module

Helpers for `GroupIso.Classical.odd_constituent_basic` (`tensor:insertion-support`), namespace
`GroupIso.Classical.P6bPrSteps`.

* `false_of_sign_ne`: if `c ∈ K[G]` acts on two modules by different scalars, no simple subquotient
  of one is isomorphic to a subquotient of the other.
* `subquotIso_top_of_equiv`: a simple subquotient of a module isomorphic to an irreducible module
  `V` is the whole module, hence isomorphic to `V`.
* `slot_none_iso`, `none_slot_iso`: the degree-one modules `S ⊗ K` and `K ⊗ S` of a basic module
  `S`: their simple subquotients are isomorphic to `S`.
* `exists_sign_ne`: if the module of degree at most two has an even number of basic factors (zero
  or two), some factor `i` has `(-1)^{a_i} ≠ (-1)^{b_i}`, because `Σ_i a_i = 3` is odd.

All proved.
-/

namespace GroupIso.Classical.P6bPrSteps

open Matrix Module GroupIso GroupIso.Classical
open scoped TensorProduct

section Generic

variable {K : Type} [Field K] {G : Type} [Group G] {W W' : Type} [AddCommGroup W] [Module K W]
  [AddCommGroup W'] [Module K W']

/-- **Different signs exclude isomorphic subquotients** (`tensor:insertion-support`, "The central signs
in the full classical groups separate the eigenspaces of those signs"). -/
theorem false_of_sign_ne {ρ : Representation K G W} {ρ' : Representation K G W'}
    {N Q : Submodule K W} {N' P' : Submodule K W'} (hNQ : IsSimpleSubquot ρ N Q)
    (hiso : SubquotIso ρ N Q ρ' N' P') (c : MonoidAlgebra K G) {ε ε' : K}
    (hc : ρ.asAlgebraHom c = ε • 1) (hc' : ρ'.asAlgebraHom c = ε' • 1) (hne : ε ≠ ε') : False := by
  obtain ⟨f, -, f2, -, f4⟩ := hiso
  apply (not_le_of_gt hNQ.le)
  intro x hx
  have h := subquot_algebraHom N P' f f4 c x hx
  rw [hc, hc', LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, one_apply_eq_self,
    map_smul, ← sub_smul] at h
  have h' : f x ∈ P' := by
    have := P'.smul_mem (ε - ε')⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at this
  exact (f2 x hx).1 h'

/-- **A simple subquotient of a module isomorphic to an irreducible module** `V` is the whole
module, and it is isomorphic to `V`. -/
theorem subquotIso_top_of_equiv {ρ : Representation K G W} {ρ' : Representation K G W'}
    (e : W ≃ₗ[K] W') (he : ∀ g x, e (ρ g x) = ρ' g (e x))
    (hirr : ∀ U : Submodule K W', (∀ g, ∀ v ∈ U, ρ' g v ∈ U) → U = ⊥ ∨ U = ⊤)
    {N' P' : Submodule K W} (hs : IsSimpleSubquot ρ N' P') : SubquotIso ρ N' P' ρ' ⊤ ⊥ := by
  have hirrW : ∀ X : Submodule K W, (∀ g, ∀ x ∈ X, ρ g x ∈ X) → X = ⊥ ∨ X = ⊤ := by
    intro X hX
    have hY : ∀ g, ∀ v ∈ X.map e.toLinearMap, ρ' g v ∈ X.map e.toLinearMap := by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨ρ g x, hX g x hx, he g x⟩
    rcases hirr _ hY with h | h
    · left
      exact Submodule.map_injective_of_injective e.injective (h.trans (Submodule.map_bot _).symm)
    · right
      rw [eq_top_iff]
      intro x _
      have : e x ∈ X.map e.toLinearMap := h ▸ Submodule.mem_top
      obtain ⟨y, hy, hyx⟩ := this
      rwa [e.injective hyx] at hy
  have hP : P' = ⊥ := by
    rcases hirrW P' hs.invP with h | h
    · exact h
    · exact absurd (h ▸ hs.le) (not_lt_of_ge le_top)
  have hN : N' = ⊤ := by
    rcases hirrW N' hs.invN with h | h
    · exact absurd (hP ▸ h ▸ hs.le) (lt_irrefl _)
    · exact h
  subst hP hN
  refine ⟨e.toLinearMap, fun _ _ => Submodule.mem_top, fun x _ => ?_, fun y _ => ?_,
    fun g x _ => ?_⟩
  · simp only [Submodule.mem_bot, LinearEquiv.coe_coe, map_eq_zero_iff _ e.injective]
  · exact ⟨e.symm y, Submodule.mem_top, by simp⟩
  · simp [he]

end Generic

section Slots

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- The slot module `S_u` is irreducible in the stable range. -/
theorem sRep_irreducible [Fintype K] (hF : KProd.InRange Fm 64 32) (u : Slot t)
    (U : Submodule K (Fin (ns u.1) → K)) (hU : ∀ g, ∀ v ∈ U, sRep (Fm := Fm) p u g v ∈ U) :
    U = ⊥ ∨ U = ⊤ :=
  (slot_irr_cent (p := p) hF (by norm_num) (by norm_num) u).1 U hU

/-- **The module `S_u ⊗ K` of degree one**: its simple subquotients are isomorphic to `S_u`. -/
theorem slot_none_iso [Fintype K] (hF : KProd.InRange Fm 64 32) (u : Slot t)
    {N' P' : Submodule K _}
    (hs : IsSimpleSubquot ((slotRep (Fm := Fm) p (some u)).tprod (slotRep (Fm := Fm) p none))
      N' P') :
    SubquotIso ((slotRep (Fm := Fm) p (some u)).tprod (slotRep (Fm := Fm) p none)) N' P'
      (sRep (Fm := Fm) p u) ⊤ ⊥ := by
  let e : (Fin (ns u.1) → K) ⊗[K] (Fin 1 → K) ≃ₗ[K] (Fin (ns u.1) → K) :=
    (LinearEquiv.lTensor _ (LinearEquiv.funUnique (Fin 1) K K)).trans (TensorProduct.rid K _)
  have he1 : ∀ (v : Fin (ns u.1) → K) (c : Fin 1 → K), e (v ⊗ₜ c) = c 0 • v := fun v c => by
    simp [e]
  refine subquotIso_top_of_equiv e (fun g x => ?_) (sRep_irreducible hF u) hs
  induction x using TensorProduct.inductionOn with
  | tmul v c =>
    change e ((sRep (Fm := Fm) p u g v) ⊗ₜ[K] c) = sRep (Fm := Fm) p u g (e (v ⊗ₜ[K] c))
    rw [he1, he1, map_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- **The module `K ⊗ S_u` of degree one**: its simple subquotients are isomorphic to `S_u`. -/
theorem none_slot_iso [Fintype K] (hF : KProd.InRange Fm 64 32) (u : Slot t)
    {N' P' : Submodule K _}
    (hs : IsSimpleSubquot ((slotRep (Fm := Fm) p none).tprod (slotRep (Fm := Fm) p (some u)))
      N' P') :
    SubquotIso ((slotRep (Fm := Fm) p none).tprod (slotRep (Fm := Fm) p (some u))) N' P'
      (sRep (Fm := Fm) p u) ⊤ ⊥ := by
  let e : (Fin 1 → K) ⊗[K] (Fin (ns u.1) → K) ≃ₗ[K] (Fin (ns u.1) → K) :=
    (LinearEquiv.rTensor _ (LinearEquiv.funUnique (Fin 1) K K)).trans (TensorProduct.lid K _)
  have he1 : ∀ (c : Fin 1 → K) (v : Fin (ns u.1) → K), e (c ⊗ₜ v) = c 0 • v := fun c v => by
    simp [e]
  refine subquotIso_top_of_equiv e (fun g x => ?_) (sRep_irreducible hF u) hs
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    change e (c ⊗ₜ[K] (sRep (Fm := Fm) p u g v)) = sRep (Fm := Fm) p u g (e (c ⊗ₜ[K] v))
    rw [he1, he1, map_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

omit [Fact p.Prime] in
/-- The positions of a cubic module, counted by factor, sum to `3`. -/
theorem sum_card_slots (s₁ s₂ s₃ : Slot t) :
    ∑ i, (Finset.univ.filter fun j : Fin 3 => (![s₁, s₂, s₃] j).1 = i).card = 3 := by
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun j : Fin 3 => (![s₁, s₂, s₃] j).1)
    (fun _ _ => Finset.mem_univ _)]
  simp

omit [Fact p.Prime] in
/-- The same for two basic positions. -/
theorem sum_card_two (u v : Slot t) :
    ∑ i, (Finset.univ.filter fun j : Fin 2 =>
      (![some u, some v] j).map Prod.fst = some i).card = 2 := by
  have e : ∀ i, (Finset.univ.filter fun j : Fin 2 =>
      (![some u, some v] j).map Prod.fst = some i) =
      Finset.univ.filter fun j : Fin 2 => (![u, v] j).1 = i := fun i =>
    Finset.filter_congr fun j _ => by fin_cases j <;> simp
  simp_rw [e]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun j : Fin 2 => (![u, v] j).1)
    (fun _ _ => Finset.mem_univ _)]
  simp

omit [Fact p.Prime] in
/-- No basic position. -/
theorem sum_card_none (i : Fin t) :
    (Finset.univ.filter fun j : Fin 2 =>
      (![(none : Option (Slot t)), none] j).map Prod.fst = some i).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  fin_cases j <;> simp

omit [Fact p.Prime] in
/-- **A factor with different signs** (`tensor:insertion-support`): if the numbers `b_i` of positions in
the factor `i` of the module of degree at most two sum to an even number, some factor `i` has
`(-1)^{a_i} ≠ (-1)^{b_i}`, since `Σ_i a_i = 3`. -/
theorem exists_sign_ne (hp : p ≠ 2) (s₁ s₂ s₃ : Slot t) (b : Fin t → ℕ) (hb : Even (∑ i, b i)) :
    ∃ i, (-1 : K) ^ (Finset.univ.filter fun j : Fin 3 => (![s₁, s₂, s₃] j).1 = i).card ≠
      (-1 : K) ^ b i := by
  by_contra h
  push Not at h
  have hprod : ∏ i, (-1 : K) ^ (Finset.univ.filter fun j : Fin 3 => (![s₁, s₂, s₃] j).1 = i).card =
      ∏ i, (-1 : K) ^ b i := Finset.prod_congr rfl fun i _ => h i
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, sum_card_slots, hb.neg_one_pow]
    at hprod
  have h2 : ringChar K = 2 := (neg_one_eq_one_iff).1 (by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, (even_two).neg_one_pow, one_mul] at hprod
    exact hprod)
  exact hp ((ringChar.eq K p).symm.trans h2)

end Slots

end GroupIso.Classical.P6bPrSteps
