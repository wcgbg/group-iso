import GroupIso.Classical.Pairing.Base
import GroupIso.Classical.P6bPrSteps.PairInj

/-!
# Pairing submodules and the cubic cohomology (Appendix C.5): part Steps

Split verbatim from `GroupIso/Classical/Pairing.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.
-/

namespace GroupIso.Classical

open Matrix
open scoped TensorProduct

/-! ## Steps shared by the cubic containment proofs

The proofs of `tensor:binary-insertion-support` (`family:char2-invariant-tools`),
`tensor:binary-cubic-invariants` (`family:char2-invariant-tools`) and `tensor:insertion-support`. -/

section PairingSteps

variable {K : Type} [Field K] {t : ℕ} {ns : Fin t → ℕ} {Fm : ∀ i, ClForm K (ns i)}

/-! ### Subquotients -/

section Subquot

variable {G W W' W'' : Type*} [Group G] [AddCommGroup W] [Module K W] [AddCommGroup W']
  [Module K W'] [AddCommGroup W''] [Module K W'']

/-- Isomorphisms of subquotients compose. -/
theorem subquotIso_trans {ρ : Representation K G W} {ρ' : Representation K G W'}
    {ρ'' : Representation K G W''} {N P : Submodule K W} {N' P' : Submodule K W'}
    {N'' P'' : Submodule K W''} (hP' : P' ≤ N') (h₁ : SubquotIso ρ N P ρ' N' P')
    (h₂ : SubquotIso ρ' N' P' ρ'' N'' P'') : SubquotIso ρ N P ρ'' N'' P'' := by
  obtain ⟨f, f1, f2, f3, f4⟩ := h₁
  obtain ⟨f', g1, g2, g3, g4⟩ := h₂
  have hmap : ∀ y ∈ P', f' y ∈ P'' := fun y hy => (g2 y (hP' hy)).2 hy
  refine ⟨f' ∘ₗ f, fun x hx => g1 _ (f1 x hx), fun x hx => ?_, fun z hz => ?_, fun g x hx => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [g2 _ (f1 x hx), f2 x hx]
  · obtain ⟨y, hy, hyz⟩ := g3 z hz
    obtain ⟨x, hx, hxy⟩ := f3 y hy
    refine ⟨x, hx, ?_⟩
    have e : f' (f x) - z = f' (f x - y) + (f' y - z) := by rw [map_sub]; abel
    simp only [LinearMap.comp_apply]
    rw [e]
    exact P''.add_mem (hmap _ hxy) hyz
  · simp only [LinearMap.comp_apply]
    have e : f' (f (ρ g x)) - ρ'' g (f' (f x)) =
        f' (f (ρ g x) - ρ' g (f x)) + (f' (ρ' g (f x)) - ρ'' g (f' (f x))) := by
      rw [map_sub]; abel
    rw [e]
    exact P''.add_mem (hmap _ (f4 g x hx)) (g4 g _ (f1 x hx))

/-- An isomorphism of subquotients is compatible with the group algebra: for `c ∈ K[G]`,
`f(c · x) - c · f(x) ∈ P'` for `x ∈ N`. -/
theorem subquot_algebraHom {ρ : Representation K G W} {ρ' : Representation K G W'}
    (N : Submodule K W) (P' : Submodule K W') (f : W →ₗ[K] W')
    (hf : ∀ g, ∀ x ∈ N, f (ρ g x) - ρ' g (f x) ∈ P') (c : MonoidAlgebra K G) :
    ∀ x ∈ N, f (ρ.asAlgebraHom c x) - ρ'.asAlgebraHom c (f x) ∈ P' := by
  induction c using MonoidAlgebra.induction_on with
  | of g =>
    intro x hx
    simpa [Representation.asAlgebraHom_of] using hf g x hx
  | add a b ha hb =>
    intro x hx
    have e : f (ρ.asAlgebraHom (a + b) x) - ρ'.asAlgebraHom (a + b) (f x) =
        (f (ρ.asAlgebraHom a x) - ρ'.asAlgebraHom a (f x)) +
          (f (ρ.asAlgebraHom b x) - ρ'.asAlgebraHom b (f x)) := by
      simp only [map_add, LinearMap.add_apply]; abel
    rw [e]
    exact P'.add_mem (ha x hx) (hb x hx)
  | smul r a ha =>
    intro x hx
    have e : f (ρ.asAlgebraHom (r • a) x) - ρ'.asAlgebraHom (r • a) (f x) =
        r • (f (ρ.asAlgebraHom a x) - ρ'.asAlgebraHom a (f x)) := by
      simp only [map_smul, LinearMap.smul_apply, smul_sub]
    rw [e]
    exact P'.smul_mem r (ha x hx)

/-- Invariant submodules are invariant under the group algebra. -/
theorem algebraHom_mem {ρ : Representation K G W} (N : Submodule K W)
    (hN : ∀ g, ∀ x ∈ N, ρ g x ∈ N) (c : MonoidAlgebra K G) : ∀ x ∈ N, ρ.asAlgebraHom c x ∈ N := by
  induction c using MonoidAlgebra.induction_on with
  | of g =>
    intro x hx
    simpa [Representation.asAlgebraHom_of] using hN g x hx
  | add a b ha hb =>
    intro x hx
    rw [map_add, LinearMap.add_apply]
    exact N.add_mem (ha x hx) (hb x hx)
  | smul r a ha =>
    intro x hx
    rw [map_smul, LinearMap.smul_apply]
    exact N.smul_mem r (ha x hx)

theorem inv_sup {ρ : Representation K G W} {A B : Submodule K W} (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A)
    (hB : ∀ g, ∀ x ∈ B, ρ g x ∈ B) : ∀ g, ∀ x ∈ A ⊔ B, ρ g x ∈ A ⊔ B := by
  intro g x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (hA g a ha) (hB g b hb)

theorem inv_inf {ρ : Representation K G W} {A B : Submodule K W} (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A)
    (hB : ∀ g, ∀ x ∈ B, ρ g x ∈ B) : ∀ g, ∀ x ∈ A ⊓ B, ρ g x ∈ A ⊓ B :=
  fun g x hx => ⟨hA g x hx.1, hB g x hx.2⟩

/-- `N/Q ≅ S/J` through the identity when `N + J = S` and `N ∩ J ≤ Q ≤ J`. -/
theorem subquotIso_id_of_sup {ρ : Representation K G W} {N Q S J : Submodule K W}
    (hS : N ⊔ J = S) (hNJ : N ⊓ J ≤ Q) (hQJ : Q ≤ J) : SubquotIso ρ N Q ρ S J := by
  refine ⟨LinearMap.id, fun x hx => hS ▸ Submodule.mem_sup_left hx,
    fun x hx => ⟨fun h => hNJ ⟨hx, h⟩, fun h => hQJ h⟩, fun y hy => ?_, fun g x _ => ?_⟩
  · rw [← hS] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨a, ha, ?_⟩
    simpa using J.neg_mem hb
  · simp

/-- Isomorphisms of subquotients of invariant subspaces are symmetric. -/
theorem subquotIso_symm {ρ : Representation K G W} {ρ' : Representation K G W'}
    {N P : Submodule K W} {N' P' : Submodule K W'} (hN : ∀ g, ∀ x ∈ N, ρ g x ∈ N)
    (hN' : ∀ g, ∀ x ∈ N', ρ' g x ∈ N') (hP' : ∀ g, ∀ x ∈ P', ρ' g x ∈ P')
    (h : SubquotIso ρ N P ρ' N' P') : SubquotIso ρ' N' P' ρ N P := by
  obtain ⟨f, f1, f2, f3, f4⟩ := h
  let P'' : Submodule K N' := P'.comap N'.subtype
  let fN : N →ₗ[K] N' := (f.comp N.subtype).codRestrict N' (fun x => f1 x x.2)
  let F : N →ₗ[K] N' ⧸ P'' := P''.mkQ.comp fN
  have hFx : ∀ x : N, F x = P''.mkQ ⟨f x, f1 x x.2⟩ := fun _ => rfl
  have hFs : LinearMap.range F = ⊤ := by
    refine LinearMap.range_eq_top.2 fun z => ?_
    obtain ⟨y, rfl⟩ := P''.mkQ_surjective z
    obtain ⟨x, hx, hxy⟩ := f3 y y.2
    refine ⟨⟨x, hx⟩, ?_⟩
    rw [hFx, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact hxy
  have hFker : ∀ x : N, F x = 0 ↔ (x : W) ∈ P := by
    intro x
    rw [hFx, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact f2 x x.2
  obtain ⟨s, hs⟩ := F.exists_rightInverse_of_surjective hFs
  have hFs' : ∀ z, F (s z) = z := fun z => congrArg (fun h => h z) hs
  obtain ⟨r, hr⟩ := N'.subtype.exists_leftInverse_of_injective N'.ker_subtype
  have hr' : ∀ y (hy : y ∈ N'), r y = ⟨y, hy⟩ := fun y hy => congrArg (fun h => h ⟨y, hy⟩) hr
  let g : W' →ₗ[K] W := N.subtype ∘ₗ s ∘ₗ P''.mkQ ∘ₗ r
  have hg : ∀ y (hy : y ∈ N'), g y = (s (P''.mkQ ⟨y, hy⟩) : W) := by
    intro y hy
    simp only [g, LinearMap.comp_apply, hr' y hy, Submodule.subtype_apply]
  have hFg : ∀ y (hy : y ∈ N'), F (s (P''.mkQ ⟨y, hy⟩)) = P''.mkQ ⟨y, hy⟩ := fun _ _ => hFs' _
  have hfg : ∀ y (hy : y ∈ N'), f (g y) - y ∈ P' := by
    intro y hy
    have := hFg y hy
    rw [hFx, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at this
    rw [hg y hy]
    exact this
  refine ⟨g, fun y _ => (s _).2, fun y hy => ?_, fun x hx => ?_, fun γ y hy => ?_⟩
  · rw [hg y hy]
    rw [← hFker, hFg, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  · refine ⟨f x, f1 x hx, ?_⟩
    have h0 : F (s (P''.mkQ ⟨f x, f1 x hx⟩) - ⟨x, hx⟩) = 0 := by
      rw [map_sub, hFs', hFx, sub_self]
    rw [hg _ (f1 x hx)]
    exact (hFker _).1 h0
  · have hρy : ρ' γ y ∈ N' := hN' γ y hy
    let a : N := s (P''.mkQ ⟨ρ' γ y, hρy⟩)
    let b : N := ⟨ρ γ (g y), hN γ _ (by rw [hg y hy]; exact (s _).2)⟩
    have hab : F (a - b) = 0 := by
      rw [map_sub, hFs', hFx, sub_eq_zero, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      show ρ' γ y - f (ρ γ (g y)) ∈ P'
      have e : ρ' γ y - f (ρ γ (g y)) =
          -((f (ρ γ (g y)) - ρ' γ (f (g y))) + ρ' γ (f (g y) - y)) := by
        rw [map_sub]; abel
      rw [e]
      refine P'.neg_mem (P'.add_mem ?_ (hP' γ _ (hfg y hy)))
      refine f4 γ (g y) ?_
      rw [hg y hy]; exact (s _).2
    have := (hFker _).1 hab
    rw [hg _ hρy]
    exact this

/-- **Pulling back a simple subquotient** along an equivariant map `f : U → W`: if `N/Q` is a
simple subquotient of `W` with `N ≤ Q + f(U)`, then `f⁻¹(N)/f⁻¹(Q)` is a simple subquotient of `U`
and `f` induces an isomorphism onto `N/Q`. -/
theorem simpleSubquot_comap {U : Type*} [AddCommGroup U] [Module K U] {σ : Representation K G U}
    {ρ : Representation K G W} (f : U →ₗ[K] W) (hf : ∀ g x, f (σ g x) = ρ g (f x))
    {N Q : Submodule K W} (hNQ : IsSimpleSubquot ρ N Q) (hN : N ≤ Q ⊔ LinearMap.range f) :
    IsSimpleSubquot σ (N.comap f) (Q.comap f) ∧ SubquotIso σ (N.comap f) (Q.comap f) ρ N Q := by
  have hQN : Q ≤ N := hNQ.le.le
  have hsurj : ∀ y ∈ N, ∃ x, f x ∈ N ∧ f x - y ∈ Q := by
    intro y hy
    obtain ⟨q, hq, z, ⟨x, rfl⟩, hz⟩ := Submodule.mem_sup.1 (hN hy)
    refine ⟨x, ?_, ?_⟩
    · have e : f x = y - q := by rw [← hz]; abel
      rw [e]; exact N.sub_mem hy (hQN hq)
    · have e : f x - y = -q := by rw [← hz]; abel
      rw [e]; exact Q.neg_mem hq
  refine ⟨{ le := ?_, invN := ?_, invP := ?_, simple := ?_ },
    ⟨f, fun x hx => hx, fun x _ => Iff.rfl, fun y hy => ?_, fun g x _ => ?_⟩⟩
  · refine lt_of_le_of_ne (Submodule.comap_mono hQN) fun h => ?_
    obtain ⟨y, hyN, hyQ⟩ := IsConcreteLE.exists_of_lt hNQ.le
    obtain ⟨x, hxN, hxy⟩ := hsurj y hyN
    have hxQ : x ∈ Q.comap f := h ▸ hxN
    exact hyQ (by simpa using Q.sub_mem hxQ hxy)
  · intro g x hx
    show f (σ g x) ∈ N
    rw [hf]; exact hNQ.invN g _ hx
  · intro g x hx
    show f (σ g x) ∈ Q
    rw [hf]; exact hNQ.invP g _ hx
  · intro X hQX hXN hX
    have hY := hNQ.simple (Q ⊔ X.map f) le_sup_left
      (sup_le hQN (Submodule.map_le_iff_le_comap.2 hXN))
      (inv_sup hNQ.invP (by
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨σ g x, hX g x hx, hf g x⟩))
    rcases hY with hY | hY
    · left
      refine le_antisymm (fun x hx => ?_) hQX
      show f x ∈ Q
      rw [← hY]
      exact Submodule.mem_sup_right ⟨x, hx, rfl⟩
    · right
      refine le_antisymm hXN fun x hx => ?_
      have hfx : f x ∈ Q ⊔ X.map f := hY ▸ hx
      obtain ⟨q, hq, z, ⟨x', hx', rfl⟩, hz⟩ := Submodule.mem_sup.1 hfx
      have hd : x - x' ∈ X := by
        apply hQX
        show f (x - x') ∈ Q
        rw [map_sub, ← hz]; simpa using hq
      simpa using X.add_mem hd hx'
  · obtain ⟨x, hxN, hxy⟩ := hsurj y hy
    exact ⟨x, hxN, hxy⟩
  · rw [hf, sub_self]; exact Q.zero_mem

/-- A simple subquotient below `Q + A + B` comes from `Q + A` or from `(Q + A) + B`
(`tensor:insertion-support`, the Zassenhaus argument once more). -/
theorem simpleSubquot_sup_cases {ρ : Representation K G W} {N Q A B : Submodule K W}
    (hNQ : IsSimpleSubquot ρ N Q) (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) (hN : N ≤ Q ⊔ (A ⊔ B)) :
    N ≤ Q ⊔ A ∨ ∃ S, S ≤ (Q ⊔ A) ⊔ B ∧ IsSimpleSubquot ρ S (Q ⊔ A) ∧
      SubquotIso ρ N Q ρ S (Q ⊔ A) := by
  have hQN : Q ≤ N := hNQ.le.le
  have hQA := inv_sup hNQ.invP hA
  rcases hNQ.simple (Q ⊔ N ⊓ (Q ⊔ A)) le_sup_left (sup_le hQN inf_le_left)
      (inv_sup hNQ.invP (inv_inf hNQ.invN hQA)) with hX | hX
  · right
    have hNJ : N ⊓ (Q ⊔ A) ≤ Q := le_sup_right.trans hX.le
    have hNQA : ¬N ≤ Q ⊔ A := fun h => (not_le_of_gt hNQ.le) (le_trans (le_inf le_rfl h) hNJ)
    refine ⟨N ⊔ (Q ⊔ A), sup_le (hN.trans (by rw [sup_assoc])) le_sup_left, ?_,
      subquotIso_id_of_sup rfl hNJ le_sup_left⟩
    refine { le := lt_of_le_of_ne le_sup_right fun h => hNQA (h ▸ le_sup_left)
             invN := inv_sup hNQ.invN hQA, invP := hQA, simple := fun X hX₁ hX₂ hXi => ?_ }
    rcases hNQ.simple (Q ⊔ N ⊓ X) le_sup_left (sup_le hQN inf_le_left)
        (inv_sup hNQ.invP (inv_inf hNQ.invN hXi)) with hY | hY
    · left
      apply le_antisymm _ hX₁
      calc X = (N ⊔ (Q ⊔ A)) ⊓ X := (inf_eq_right.2 hX₂).symm
        _ = ((Q ⊔ A) ⊔ N) ⊓ X := by rw [sup_comm]
        _ = (Q ⊔ A) ⊔ N ⊓ X := sup_inf_assoc_of_le N hX₁
        _ ≤ Q ⊔ A := sup_le le_rfl (le_trans (le_sup_right.trans hY.le) le_sup_left)
    · right
      have hNX : N ≤ X := hY.symm.le.trans (sup_le (le_sup_left.trans hX₁) inf_le_right)
      exact le_antisymm hX₂ (sup_le hNX hX₁)
  · left
    exact hX.symm.le.trans (sup_le le_sup_left inf_le_right)

end Subquot

/-! ### Extensions of modules occurring in degree at most two (`tensor:insertion-support`) -/

/-- **Extension step** of the proof of `tensor:insertion-support`: let
`J ≤ S` be invariant with `S/J` simple and occurring in degree at most two, and suppose that every
simple subquotient `N/Q` with `N ≤ Q + J` occurs in degree at most two. Then every simple
subquotient `N/Q` with `N ≤ S` occurs in degree at most two (the Zassenhaus argument). -/
theorem occursDeg2_of_extension {p : ℕ} [Fact p.Prime] [CharP K p] {W : Type} [AddCommGroup W]
    [Module K W] (ρ : Representation K (KProd K ns Fm) W) (J S : Submodule K W)
    (hJ : ∀ N Q, N ≤ Q ⊔ J → IsSimpleSubquot ρ N Q → OccursDeg2 (p := p) ρ N Q)
    (hS : IsSimpleSubquot ρ S J) (hSocc : OccursDeg2 (p := p) ρ S J) :
    ∀ N Q, N ≤ S → IsSimpleSubquot ρ N Q → OccursDeg2 (p := p) ρ N Q := by
  intro N Q hNS hNQ
  have hJinv := hS.invP
  have hQN : Q ≤ N := hNQ.le.le
  have hX := hNQ.simple (Q ⊔ N ⊓ J) le_sup_left (sup_le hQN inf_le_left)
    (inv_sup hNQ.invP (inv_inf hNQ.invN hJinv))
  rcases hX with hX | hX
  · -- `N ∩ J ≤ Q`: then `N/Q ≅ S/J`
    have hNJ : N ⊓ J ≤ Q := hX ▸ le_sup_right
    have hY := hS.simple (N ⊔ J) le_sup_right (sup_le hNS hS.le.le) (inv_sup hNQ.invN hJinv)
    have hNJS : N ⊔ J = S := by
      rcases hY with hY | hY
      · exfalso
        have hNJ' : N ≤ J := hY ▸ le_sup_left
        exact (not_le_of_gt hNQ.le) (le_trans (le_inf le_rfl hNJ') hNJ)
      · exact hY
    have hZ := hS.simple (Q ⊔ J) le_sup_right (sup_le (hQN.trans hNS) hS.le.le)
      (inv_sup hNQ.invP hJinv)
    have hQJ : Q ≤ J := by
      rcases hZ with hZ | hZ
      · exact hZ ▸ le_sup_left
      · exfalso
        have hN : N ≤ Q ⊔ J := hZ ▸ hNS
        have : N = Q := by
          apply le_antisymm _ hQN
          calc N = (Q ⊔ J) ⊓ N := (inf_eq_right.2 hN).symm
            _ = Q ⊔ J ⊓ N := sup_inf_assoc_of_le J hQN
            _ ≤ Q := sup_le le_rfl (by rw [inf_comm]; exact hNJ)
        exact (ne_of_gt hNQ.le) this
    obtain ⟨s₁, s₂, N', P', hsimp, hiso⟩ := hSocc
    exact ⟨s₁, s₂, N', P', hsimp,
      subquotIso_trans hS.le.le (subquotIso_id_of_sup hNJS hNJ hQJ) hiso⟩
  · -- `N = Q + N ∩ J ≤ Q + J`
    exact hJ N Q (hX ▸ sup_le_sup_left inf_le_right Q) hNQ

/-- The second half of `tensor:insertion-support` (ii) from the first (`tensor:insertion-support`): if
every simple subquotient of `J(T)` occurs in degree at most two and every invariant `P ≤ T` all of
whose composition factors occur in degree at most two lies in `J`, then no simple submodule of
`T/J` occurs in degree at most two. -/
theorem not_occursDeg2_of_containment {p : ℕ} [Fact p.Prime] [CharP K p] {W : Type}
    [AddCommGroup W] [Module K W] (ρ : Representation K (KProd K ns Fm) W) (J : Submodule K W)
    (hJ : ∀ N Q, N ≤ Q ⊔ J → IsSimpleSubquot ρ N Q → OccursDeg2 (p := p) ρ N Q)
    (hcont : ∀ P : Submodule K W, (∀ g, ∀ x ∈ P, ρ g x ∈ P) →
      (∀ N Q, N ≤ P → IsSimpleSubquot ρ N Q → OccursDeg2 (p := p) ρ N Q) → P ≤ J) :
    ∀ S : Submodule K W, IsSimpleSubquot ρ S J → ¬OccursDeg2 (p := p) ρ S J := by
  intro S hS hocc
  exact (not_le_of_gt hS.le) (hcont S hS.invN (occursDeg2_of_extension ρ J S hJ hS hocc))

/-! ### Weight spaces of prime-to-`p` subgroups (`family:char2-invariant-tools`) -/

/-- `c ∈ K[D]` acts as zero on every tensor product of at most two natural, dual, twisted or
trivial modules. -/
def KillsDeg2 (p : ℕ) [Fact p.Prime] [CharP K p] (c : MonoidAlgebra K (KProd K ns Fm)) : Prop :=
  ∀ s₁ s₂ : Option (Fin t × ℕ × Bool),
    ((slotRep (Fm := Fm) p s₁).tprod (slotRep (Fm := Fm) p s₂)).asAlgebraHom c = 0

/-- The consequence of the composition-factor hypothesis used by the characteristic-two
containment proof (`family:char2-invariant-tools`, `tensor:binary-insertion-support`): every element `c ∈ K[D]` acting as an
idempotent on `W` and as zero on every module of degree at most two kills `P`. The weight
projectors of the odd-order tori of the proof (and of their conjugates) are such elements: they
are products of the averaging idempotents `|A|⁻¹ Σ_{a ∈ A} a` and their complements, for
subgroups `A` of odd order. -/
def WeightKilled (p : ℕ) [Fact p.Prime] [CharP K p] {W : Type} [AddCommGroup W] [Module K W]
    (ρ : Representation K (KProd K ns Fm) W) (P : Submodule K W) : Prop :=
  ∀ c : MonoidAlgebra K (KProd K ns Fm), KillsDeg2 (Fm := Fm) p c →
    IsIdempotentElem (ρ.asAlgebraHom c) → ∀ x ∈ P, ρ.asAlgebraHom c x = 0

/-- **Weight-space exactness** (`family:char2-invariant-tools`: "This remains valid for a submodule with
nonsplit extensions, because taking these weight spaces is exact"). If every composition factor
of an invariant `P` occurs in degree at most two, then every group-algebra element acting as an
idempotent, and as zero in degree at most two, kills `P`: it maps each step of a composition
series into the next, hence a power of it, which is itself, kills `P`. -/
theorem weightKilled_of_occursDeg2 {p : ℕ} [Fact p.Prime] [CharP K p] {W : Type}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K (KProd K ns Fm) W) (P : Submodule K W)
    (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P)
    (hocc : ∀ N Q, N ≤ P → IsSimpleSubquot ρ N Q → OccursDeg2 (p := p) ρ N Q) :
    WeightKilled (Fm := Fm) p ρ P := by
  intro c hc hE
  suffices H : ∀ k, ∀ N : Submodule K W, Module.finrank K N = k → N ≤ P →
      (∀ g, ∀ x ∈ N, ρ g x ∈ N) → ∀ x ∈ N, ρ.asAlgebraHom c x = 0 from
    H _ P rfl le_rfl hP
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro N hk hNP hN x hx
  by_cases hbot : N = ⊥
  · subst hbot
    rw [Submodule.mem_bot] at hx
    simp [hx]
  -- a maximal invariant proper submodule `M < N`
  obtain ⟨M, ⟨hMinv, hMN⟩, hMmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance
    {X : Submodule K W | (∀ g, ∀ x ∈ X, ρ g x ∈ X) ∧ X < N}
    ⟨⊥, fun g x hx => by rw [Submodule.mem_bot] at hx ⊢; simp [hx], bot_lt_iff_ne_bot.2 hbot⟩
  have hsimp : IsSimpleSubquot ρ N M :=
    { le := hMN, invN := hN, invP := hMinv
      simple := fun X hMX hXN hX => by
        rcases eq_or_lt_of_le hXN with h | h
        · exact Or.inr h
        · exact Or.inl (eq_of_le_of_not_lt hMX (hMmax X ⟨hX, h⟩)).symm }
  obtain ⟨s₁, s₂, N', P', -, f, -, hf2, -, hf4⟩ := hocc N M hNP hsimp
  have hEN : ∀ y ∈ N, ρ.asAlgebraHom c y ∈ M := by
    intro y hy
    have h1 := subquot_algebraHom N P' f hf4 c y hy
    rw [hc s₁ s₂, LinearMap.zero_apply, sub_zero] at h1
    exact (hf2 _ (algebraHom_mem N hN c y hy)).1 h1
  have hM : ∀ y ∈ M, ρ.asAlgebraHom c y = 0 :=
    ih _ (hk ▸ Submodule.finrank_lt_finrank_of_lt hMN) M rfl (hMN.le.trans hNP) hMinv
  have := hM _ (hEN x hx)
  rwa [← mul_apply_eq_comp, hE.eq] at this

/-! ### Ranges, fixed vectors and pairing parameters -/

/-- A subspace of dimension `w₀` contains subspaces of every dimension `w ≤ w₀`. -/
theorem exists_le_finrank_eq {V : Type*} [AddCommGroup V] [Module K V] (U : Submodule K V)
    [FiniteDimensional K U] {w : ℕ} (hw : w ≤ Module.finrank K U) :
    ∃ U' ≤ U, Module.finrank K U' = w := by
  let b := Module.finBasis K U
  let v : Fin w → V := fun i => (b (Fin.castLE hw i) : V)
  have hli : LinearIndependent K v :=
    (b.linearIndependent.map' U.subtype U.ker_subtype).comp _ (Fin.castLE_injective hw)
  refine ⟨Submodule.span K (Set.range v), Submodule.span_le.2 ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (b _).2
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- A Witt index at least `w₀` is at least every `w₁ ≤ w₀`. -/
theorem ClForm.wittGE_mono {n : ℕ} (F : ClForm K n) {w₀ w₁ : ℕ} (h : F.WittGE w₀)
    (hw : w₁ ≤ w₀) : F.WittGE w₁ := by
  cases F with
  | linear => trivial
  | symplectic J =>
    obtain ⟨U, hU, hiso⟩ := h
    obtain ⟨U', hle, hU'⟩ := exists_le_finrank_eq U (hU ▸ hw)
    exact ⟨U', hU', fun u hu v hv => hiso u (hle hu) v (hle hv)⟩
  | unitary σ H =>
    obtain ⟨U, hU, hiso⟩ := h
    obtain ⟨U', hle, hU'⟩ := exists_le_finrank_eq U (hU ▸ hw)
    exact ⟨U', hU', fun u hu v hv => hiso u (hle hu) v (hle hv)⟩
  | orthogonal Q =>
    obtain ⟨U, hU, hiso⟩ := h
    obtain ⟨U', hle, hU'⟩ := exists_le_finrank_eq U (hU ▸ hw)
    exact ⟨U', hU', fun u hu => hiso u (hle hu)⟩

/-- The range conditions are monotone. -/
theorem KProd.InRange.mono {n₀ w₀ n₁ w₁ : ℕ} (h : KProd.InRange Fm n₀ w₀) (hn : n₁ ≤ n₀)
    (hw : w₁ ≤ w₀) : KProd.InRange Fm n₁ w₁ :=
  fun i => ⟨(h i).1, hn.trans (h i).2.1, (Fm i).wittGE_mono (h i).2.2 hw⟩

/-- If `V^D = 0`, then `(V ⊗ B)^D = 0` for the action on the left factor only. -/
theorem rTensor_fixed_eq_zero {D V B : Type*} [Group D] [AddCommGroup V] [Module K V]
    [AddCommGroup B] [Module K B] (ρ : Representation K D V) (hρ : ρ.invariants = ⊥)
    (y : V ⊗[K] B) (hy : ∀ g, (ρ g).rTensor B y = y) : y = 0 := by
  classical
  let b := Module.Free.chooseBasis K B
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have key : ∀ g (z : V ⊗[K] B), TensorProduct.rid K V ((b.coord i).lTensor V ((ρ g).rTensor B z))
      = ρ g (TensorProduct.rid K V ((b.coord i).lTensor V z)) := by
    intro g z
    induction z using TensorProduct.inductionOn with
    | tmul m n => simp
    | add a c ha hc => simp only [map_add, ha, hc]
  have hmem : TensorProduct.equivFinsuppOfBasisRight b y i ∈ ρ.invariants := by
    intro g
    rw [TensorProduct.equivFinsuppOfBasisRight_apply, ← key, hy g]
  rw [hρ] at hmem
  exact (Submodule.mem_bot K).1 hmem

/-- If `V^D = 0`, then `(B ⊗ V)^D = 0` for the action on the right factor only. -/
theorem lTensor_fixed_eq_zero {D V B : Type*} [Group D] [AddCommGroup V] [Module K V]
    [AddCommGroup B] [Module K B] (ρ : Representation K D V) (hρ : ρ.invariants = ⊥)
    (y : B ⊗[K] V) (hy : ∀ g, (ρ g).lTensor B y = y) : y = 0 := by
  classical
  let b := Module.Free.chooseBasis K B
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have key : ∀ g (z : B ⊗[K] V), TensorProduct.lid K V ((b.coord i).rTensor V ((ρ g).lTensor B z))
      = ρ g (TensorProduct.lid K V ((b.coord i).rTensor V z)) := by
    intro g z
    induction z using TensorProduct.inductionOn with
    | tmul m n => simp
    | add a c ha hc => simp only [map_add, ha, hc]
  have hmem : TensorProduct.equivFinsuppOfBasisLeft b y i ∈ ρ.invariants := by
    intro g
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply, ← key, hy g]
  rw [hρ] at hmem
  exact (Submodule.mem_bot K).1 hmem

/-- A fixed vector of `T` lying in `J(T)` is zero when `𝒥_T` is injective and no `T_i` has a
nonzero fixed vector: `J(T)^D ≅ ⊕_i T_i^D ⊗ B_i = 0` (`tensor:binary-cubic-invariants`). -/
theorem fixed_mem_pairingSub_eq_zero {D V₁ V₂ V₃ : Type} [Group D] [AddCommGroup V₁]
    [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
    (ρ₁ : Representation K D V₁) (ρ₂ : Representation K D V₂) (ρ₃ : Representation K D V₃)
    (hinj : Function.Injective (pairingMap ρ₁ ρ₂ ρ₃)) (h₁ : ρ₁.invariants = ⊥)
    (h₂ : ρ₂.invariants = ⊥) (h₃ : ρ₃.invariants = ⊥) (u : V₁ ⊗[K] (V₂ ⊗[K] V₃))
    (hu : u ∈ pairingSub ρ₁ ρ₂ ρ₃) (hfix : ∀ g, cubeRep ρ₁ ρ₂ ρ₃ g u = u) : u = 0 := by
  obtain ⟨x, rfl⟩ := hu
  have hx : ∀ g, paramRep ρ₁ ρ₂ ρ₃ g x = x := by
    intro g
    apply hinj
    have := congrArg (fun f => f x) (pairingMap_equivariant ρ₁ ρ₂ ρ₃ g)
    simp only [LinearMap.comp_apply] at this
    rw [this, hfix g]
  obtain ⟨x₁, x₂, x₃⟩ := x
  have e₁ : x₁ = 0 := rTensor_fixed_eq_zero ρ₁ h₁ x₁ fun g => congrArg Prod.fst (hx g)
  have e₂ : x₂ = 0 := lTensor_fixed_eq_zero ρ₂ h₂ x₂ fun g =>
    congrArg (fun y => y.2.1) (hx g)
  have e₃ : x₃ = 0 := lTensor_fixed_eq_zero ρ₃ h₃ x₃ fun g =>
    congrArg (fun y => y.2.2) (hx g)
  subst e₁ e₂ e₃
  exact map_zero _

/-- A fixed vector spans a trivial submodule, which occurs in degree zero (`tensor:binary-cubic-invariants`). -/
theorem span_fixed_occursDeg2 {p : ℕ} [Fact p.Prime] [CharP K p] {W : Type} [AddCommGroup W]
    [Module K W] (ρ : Representation K (KProd K ns Fm) W) (u : W) (hu : ∀ g, ρ g u = u) :
    ∀ N Q, N ≤ K ∙ u → IsSimpleSubquot ρ N Q → OccursDeg2 (p := p) ρ N Q := by
  intro N Q hNu hNQ
  -- `N = K u` and `Q = 0`
  obtain ⟨x, hxN, hxQ⟩ := IsConcreteLE.exists_of_lt hNQ.le
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hNu hxN)
  have ha : a ≠ 0 := by rintro rfl; exact hxQ (by simp)
  have huN : u ∈ N := by simpa [smul_smul, ha] using N.smul_mem a⁻¹ hxN
  have hQ : ∀ y ∈ N, y ∈ Q ↔ y = 0 := by
    intro y hy
    refine ⟨fun hyQ => ?_, fun h => h ▸ Q.zero_mem⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hNu hy)
    by_contra hc
    have hc' : c ≠ 0 := by rintro rfl; exact hc (zero_smul _ _)
    exact hxQ (Q.smul_mem a (by simpa [smul_smul, hc'] using Q.smul_mem c⁻¹ hyQ))
  have hu0 : u ≠ 0 := by rintro rfl; exact hxQ (by simp)
  -- the trivial module of degree zero
  let W₀ := (Fin 1 → K) ⊗[K] (Fin 1 → K)
  have hW₀ : Module.finrank K W₀ = 1 := by
    simp [W₀, Module.finrank_tensorProduct]
  have : Nontrivial W₀ := Module.nontrivial_of_finrank_eq_succ hW₀
  obtain ⟨e, he⟩ := exists_ne (0 : W₀)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K W, φ u = 1 := by
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K W, φ u ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hu0 ((Module.forall_dual_apply_eq_zero_iff K u).1 h)
    exact ⟨(φ u)⁻¹ • φ, by simp [hφ]⟩
  have hso : IsSimpleOrder (Submodule K W₀) := is_simple_module_of_finrank_eq_one hW₀
  let ρ₀ : Representation K (KProd K ns Fm) W₀ :=
    (slotRep (Fm := Fm) p none).tprod (slotRep (Fm := Fm) p none)
  have hρ₀ : ∀ g (y : W₀), ρ₀ g y = y := by
    intro g y
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      change ((slotRep (Fm := Fm) p none).tprod (slotRep (Fm := Fm) p none)) g (a ⊗ₜ b) = _
      rw [Representation.tprod_apply]
      exact (TensorProduct.map_tmul _ _ a b).trans rfl
    | add a b ha hb => rw [map_add, ha, hb]
  have hsimp : IsSimpleSubquot ρ₀ (⊤ : Submodule K W₀) ⊥ :=
    { le := bot_lt_top
      invN := fun _ _ _ => trivial
      invP := fun g x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
      simple := fun X _ _ _ => IsSimpleOrder.eq_bot_or_eq_top X }
  have hsurj : ∀ y : W₀, ∃ x ∈ N, φ x • e - y ∈ (⊥ : Submodule K W₀) := by
    intro y
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' e he).1 hW₀ y
    refine ⟨c • u, N.smul_mem c huN, ?_⟩
    rw [map_smul, hφ, smul_eq_mul, mul_one, hc, sub_self]
    exact Submodule.zero_mem _
  refine ⟨none, none, ⊤, ⊥, hsimp, LinearMap.smulRight φ e, fun _ _ => trivial,
    fun y hy => ?_, fun y _ => hsurj y, fun g y hy => ?_⟩
  · rw [hQ y hy, Submodule.mem_bot]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hNu hy)
    change φ (c • u) • e = 0 ↔ c • u = 0
    rw [map_smul, hφ, smul_eq_mul, mul_one, smul_eq_zero, smul_eq_zero]
    simp [he, hu0]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hNu hy)
    rw [Submodule.mem_bot]
    change LinearMap.smulRight φ e (ρ g (c • u)) - ρ₀ g (LinearMap.smulRight φ e (c • u)) = 0
    rw [hρ₀, map_smul, hu g, sub_self]

/-! ### Composition factors in degree at most two -/

/-- A subquotient isomorphic to a simple subquotient of a basic module `S` occurs in degree at
most two (through `S ≅ S ⊗ K`). -/
theorem occursDeg2_of_sRep {p : ℕ} [Fact p.Prime] [CharP K p] {W : Type} [AddCommGroup W]
    [Module K W] (ρ : Representation K (KProd K ns Fm) W) (u : Slot t) (N Q : Submodule K W)
    (N' Q' : Submodule K (Fin (ns u.1) → K)) (hs : IsSimpleSubquot (sRep (Fm := Fm) p u) N' Q')
    (hiso : SubquotIso ρ N Q (sRep (Fm := Fm) p u) N' Q') : OccursDeg2 (p := p) ρ N Q := by
  let e : (Fin (ns u.1) → K) ⊗[K] (Fin 1 → K) →ₗ[K] (Fin (ns u.1) → K) :=
    (TensorProduct.rid K (Fin (ns u.1) → K)).toLinearMap ∘ₗ
      LinearMap.lTensor (Fin (ns u.1) → K) (LinearMap.proj 0)
  have he : ∀ (v : Fin (ns u.1) → K) (c : Fin 1 → K), e (v ⊗ₜ c) = c 0 • v := fun v c => by
    simp [e]
  have hesurj : LinearMap.range e = ⊤ :=
    LinearMap.range_eq_top.2 fun v => ⟨v ⊗ₜ (fun _ => 1), by rw [he, one_smul]⟩
  let σ : Representation K (KProd K ns Fm) ((Fin (ns u.1) → K) ⊗[K] (Fin 1 → K)) :=
    (slotRep (Fm := Fm) p (some u)).tprod (slotRep (Fm := Fm) p none)
  have hσ : ∀ g (v : Fin (ns u.1) → K) (c : Fin 1 → K),
      σ g (v ⊗ₜ c) = sRep (Fm := Fm) p u g v ⊗ₜ c := fun g v c =>
    TensorProduct.map_tmul _ _ v c
  have heq : ∀ g x, e (σ g x) = sRep (Fm := Fm) p u g (e x) := by
    intro g x
    induction x using TensorProduct.inductionOn with
    | tmul v c => rw [hσ, he, he, map_smul]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  obtain ⟨hsimp, hiso'⟩ := simpleSubquot_comap e heq hs (by rw [hesurj, sup_top_eq]; exact le_top)
  exact ⟨some u, none, N'.comap e, Q'.comap e, hsimp,
    subquotIso_trans hs.le.le hiso (subquotIso_symm hsimp.invN hs.invN hs.invP hiso')⟩

/-- A simple subquotient below `Q + φ(S)`, for an equivariant map `φ` from a basic module `S`,
occurs in degree at most two. -/
theorem occursDeg2_of_range {p : ℕ} [Fact p.Prime] [CharP K p] {W : Type} [AddCommGroup W]
    [Module K W] (ρ : Representation K (KProd K ns Fm) W) (u : Slot t)
    (φ : (Fin (ns u.1) → K) →ₗ[K] W) (hφ : ∀ g x, φ (sRep (Fm := Fm) p u g x) = ρ g (φ x)) :
    ∀ N Q, N ≤ Q ⊔ LinearMap.range φ → IsSimpleSubquot ρ N Q → OccursDeg2 (p := p) ρ N Q := by
  intro N Q hN hNQ
  obtain ⟨hs, hiso⟩ := simpleSubquot_comap φ hφ hNQ hN
  exact occursDeg2_of_sRep ρ u N Q _ _ hs (subquotIso_symm hs.invN hNQ.invN hNQ.invP hiso)

/-- Occurrence in degree at most two below `Q + (A + B)`, from that below `Q + A` and `Q + B`. -/
theorem occursDeg2_of_le_sup {p : ℕ} [Fact p.Prime] [CharP K p] {W : Type} [AddCommGroup W]
    [Module K W] (ρ : Representation K (KProd K ns Fm) W) (A B : Submodule K W)
    (hAinv : ∀ g, ∀ x ∈ A, ρ g x ∈ A)
    (hA : ∀ N Q, N ≤ Q ⊔ A → IsSimpleSubquot ρ N Q → OccursDeg2 (p := p) ρ N Q)
    (hB : ∀ N Q, N ≤ Q ⊔ B → IsSimpleSubquot ρ N Q → OccursDeg2 (p := p) ρ N Q) :
    ∀ N Q, N ≤ Q ⊔ (A ⊔ B) → IsSimpleSubquot ρ N Q → OccursDeg2 (p := p) ρ N Q := by
  intro N Q hN hNQ
  rcases simpleSubquot_sup_cases hNQ hAinv hN with h | ⟨S, hS, hSs, hiso⟩
  · exact hA N Q h hNQ
  · obtain ⟨s₁, s₂, N', P', hsimp, hiso'⟩ := hB S (Q ⊔ A) hS hSs
    exact ⟨s₁, s₂, N', P', hsimp, subquotIso_trans hSs.le.le hiso hiso'⟩

/-- Occurrence in degree at most two below `Q + Σ_i A_i` for a finite family. -/
theorem occursDeg2_of_le_iSup {p : ℕ} [Fact p.Prime] [CharP K p] {W : Type} [AddCommGroup W]
    [Module K W] (ρ : Representation K (KProd K ns Fm) W) {ι : Type*} [Fintype ι]
    (A : ι → Submodule K W) (hAinv : ∀ i g, ∀ x ∈ A i, ρ g x ∈ A i)
    (hA : ∀ i N Q, N ≤ Q ⊔ A i → IsSimpleSubquot ρ N Q → OccursDeg2 (p := p) ρ N Q) :
    ∀ N Q, N ≤ Q ⊔ ⨆ i, A i → IsSimpleSubquot ρ N Q → OccursDeg2 (p := p) ρ N Q := by
  classical
  have key : ∀ s : Finset ι, ∀ N Q, N ≤ Q ⊔ ⨆ i ∈ s, A i → IsSimpleSubquot ρ N Q →
      OccursDeg2 (p := p) ρ N Q := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro N Q hN hNQ
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, sup_bot_eq] at hN
      exact absurd hN (not_le_of_gt hNQ.le)
    | insert a s _ ih =>
      intro N Q hN hNQ
      rw [Finset.iSup_insert] at hN
      exact occursDeg2_of_le_sup ρ (A a) _ (hAinv a) (hA a) ih N Q hN hNQ
  intro N Q hN hNQ
  exact key Finset.univ N Q (by simpa using hN) hNQ

/-- The sum of a family of invariant subspaces is invariant. -/
theorem inv_iSup {G W : Type*} [Group G] [AddCommGroup W] [Module K W] {ρ : Representation K G W}
    {ι : Type*} (A : ι → Submodule K W) (hA : ∀ i g, ∀ x ∈ A i, ρ g x ∈ A i) :
    ∀ g, ∀ x ∈ ⨆ i, A i, ρ g x ∈ ⨆ i, A i := by
  intro g x hx
  induction hx using Submodule.iSup_induction' with
  | mem i x hx => exact Submodule.mem_iSup_of_mem i (hA i g x hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- The range of an equivariant map is invariant. -/
theorem inv_range {G U W : Type*} [Group G] [AddCommGroup U] [Module K U] [AddCommGroup W]
    [Module K W] {σ : Representation K G U} {ρ : Representation K G W} (f : U →ₗ[K] W)
    (hf : ∀ g x, f (σ g x) = ρ g (f x)) : ∀ g, ∀ x ∈ LinearMap.range f, ρ g x ∈ LinearMap.range f := by
  rintro g _ ⟨x, rfl⟩
  exact ⟨σ g x, hf g x⟩

/-! ### The insertion maps of invariant pairings -/

section Insertions

variable {D V₁ V₂ V₃ : Type} [Group D] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂] [AddCommGroup V₃] [Module K V₃]
  (ρ₁ : Representation K D V₁) (ρ₂ : Representation K D V₂) (ρ₃ : Representation K D V₃)

/-- `κ_{1,η}` is equivariant for an invariant pairing `η ∈ B₁`. -/
theorem kappa₁_gen_equivariant {η : V₂ ⊗[K] V₃} (hη : η ∈ pB₁ ρ₂ ρ₃) (g : D) (v : V₁) :
    (TensorProduct.mk K V₁ (V₂ ⊗[K] V₃)).flip η (ρ₁ g v) =
      cubeRep ρ₁ ρ₂ ρ₃ g ((TensorProduct.mk K V₁ (V₂ ⊗[K] V₃)).flip η v) := by
  have : TensorProduct.map (ρ₂ g) (ρ₃ g) η = η := by simpa [Representation.tprod_apply] using hη g
  simp [cubeRep, Representation.tprod_apply, this]

/-- `κ_{2,η}` is equivariant for an invariant pairing `η ∈ B₂`. -/
theorem kappa₂_gen_equivariant {η : V₁ ⊗[K] V₃} (hη : η ∈ pB₂ ρ₁ ρ₃) (g : D) (v : V₂) :
    kappa₂ (TensorProduct.mk K (V₁ ⊗[K] V₃) V₂ η (ρ₂ g v)) =
      cubeRep ρ₁ ρ₂ ρ₃ g (kappa₂ (TensorProduct.mk K (V₁ ⊗[K] V₃) V₂ η v)) := by
  have := kappa₂_equivariant ρ₁ ρ₂ ρ₃ g η v
  rw [show (ρ₁.tprod ρ₃) g η = η from hη g] at this
  exact this

/-- `κ_{3,η}` is equivariant for an invariant pairing `η ∈ B₃`. -/
theorem kappa₃_gen_equivariant {η : V₁ ⊗[K] V₂} (hη : η ∈ pB₃ ρ₁ ρ₂) (g : D) (v : V₃) :
    kappa₃ (TensorProduct.mk K (V₁ ⊗[K] V₂) V₃ η (ρ₃ g v)) =
      cubeRep ρ₁ ρ₂ ρ₃ g (kappa₃ (TensorProduct.mk K (V₁ ⊗[K] V₂) V₃ η v)) := by
  have := kappa₃_equivariant ρ₁ ρ₂ ρ₃ g η v
  rw [show (ρ₁.tprod ρ₂) g η = η from hη g] at this
  exact this

omit [Group D] in
/-- Expansion of `x ∈ V ⊗ B` in a basis of `B`. -/
theorem tensor_eq_sum_right {V B : Type*} [AddCommGroup V] [Module K V] [AddCommGroup B]
    [Module K B] {ι : Type*} [Fintype ι] (b : Module.Basis ι K B) (x : V ⊗[K] B) :
    x = ∑ k, TensorProduct.rid K V ((b.coord k).lTensor V x) ⊗ₜ b k := by
  classical
  conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply x]
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [TensorProduct.equivFinsuppOfBasisRight_apply]

omit [Group D] in
/-- Expansion of `x ∈ B ⊗ V` in a basis of `B`. -/
theorem tensor_eq_sum_left {V B : Type*} [AddCommGroup V] [Module K V] [AddCommGroup B]
    [Module K B] {ι : Type*} [Fintype ι] (b : Module.Basis ι K B) (x : B ⊗[K] V) :
    x = ∑ k, b k ⊗ₜ TensorProduct.lid K V ((b.coord k).rTensor V x) := by
  classical
  conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply x]
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [TensorProduct.equivFinsuppOfBasisLeft_apply]

/-- `J(T)` is spanned by the images of the insertions `κ_{i,η}` for `η` in bases of the `B_i`. -/
theorem pairingSub_le_iSup [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    [FiniteDimensional K V₃] :
    pairingSub ρ₁ ρ₂ ρ₃ ≤
      (⨆ k, LinearMap.range ((TensorProduct.mk K V₁ (V₂ ⊗[K] V₃)).flip
          (Module.Free.chooseBasis K (pB₁ ρ₂ ρ₃) k : V₂ ⊗[K] V₃))) ⊔
      ((⨆ k, LinearMap.range (kappa₂ ∘ₗ TensorProduct.mk K (V₁ ⊗[K] V₃) V₂
          (Module.Free.chooseBasis K (pB₂ ρ₁ ρ₃) k))) ⊔
       (⨆ k, LinearMap.range (kappa₃ ∘ₗ TensorProduct.mk K (V₁ ⊗[K] V₂) V₃
          (Module.Free.chooseBasis K (pB₃ ρ₁ ρ₂) k)))) := by
  rintro _ ⟨⟨a, b, c⟩, rfl⟩
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply]
  set b₁ := Module.Free.chooseBasis K (pB₁ ρ₂ ρ₃)
  set b₂ := Module.Free.chooseBasis K (pB₂ ρ₁ ρ₃)
  set b₃ := Module.Free.chooseBasis K (pB₃ ρ₁ ρ₂)
  refine Submodule.add_mem_sup ?_ (Submodule.add_mem_sup ?_ ?_)
  · rw [tensor_eq_sum_right b₁ a, map_sum]
    exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k
      ⟨TensorProduct.rid K V₁ ((b₁.coord k).lTensor V₁ a), by simp⟩
  · rw [tensor_eq_sum_left b₂ b, map_sum, map_sum]
    exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k
      ⟨TensorProduct.lid K V₂ ((b₂.coord k).rTensor V₂ b), by simp⟩
  · rw [tensor_eq_sum_left b₃ c, map_sum, map_sum]
    exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k
      ⟨TensorProduct.lid K V₃ ((b₃.coord k).rTensor V₃ c), by simp⟩

end Insertions

/-- The composition factors of `J(T)` occur in degree at most two once those of the images of
equivariant maps from each `T_i` do: `J(T)` is the sum of the images of the insertions
`κ_{i,η}` for `η` in bases of the `B_i` (`pairingSub_le_iSup`). -/
theorem pairingSub_occursDeg2_of {p : ℕ} [Fact p.Prime] [CharP K p] {V₁ V₂ V₃ : Type}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃]
    [Module K V₃] [FiniteDimensional K V₁] [FiniteDimensional K V₂] [FiniteDimensional K V₃]
    (ρ₁ : Representation K (KProd K ns Fm) V₁) (ρ₂ : Representation K (KProd K ns Fm) V₂)
    (ρ₃ : Representation K (KProd K ns Fm) V₃)
    (h₁ : ∀ φ : V₁ →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃), (∀ g x, φ (ρ₁ g x) = cubeRep ρ₁ ρ₂ ρ₃ g (φ x)) →
      ∀ N Q, N ≤ Q ⊔ LinearMap.range φ → IsSimpleSubquot (cubeRep ρ₁ ρ₂ ρ₃) N Q →
        OccursDeg2 (p := p) (cubeRep ρ₁ ρ₂ ρ₃) N Q)
    (h₂ : ∀ φ : V₂ →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃), (∀ g x, φ (ρ₂ g x) = cubeRep ρ₁ ρ₂ ρ₃ g (φ x)) →
      ∀ N Q, N ≤ Q ⊔ LinearMap.range φ → IsSimpleSubquot (cubeRep ρ₁ ρ₂ ρ₃) N Q →
        OccursDeg2 (p := p) (cubeRep ρ₁ ρ₂ ρ₃) N Q)
    (h₃ : ∀ φ : V₃ →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃), (∀ g x, φ (ρ₃ g x) = cubeRep ρ₁ ρ₂ ρ₃ g (φ x)) →
      ∀ N Q, N ≤ Q ⊔ LinearMap.range φ → IsSimpleSubquot (cubeRep ρ₁ ρ₂ ρ₃) N Q →
        OccursDeg2 (p := p) (cubeRep ρ₁ ρ₂ ρ₃) N Q) :
    ∀ N Q, N ≤ Q ⊔ pairingSub ρ₁ ρ₂ ρ₃ → IsSimpleSubquot (cubeRep ρ₁ ρ₂ ρ₃) N Q →
      OccursDeg2 (p := p) (cubeRep ρ₁ ρ₂ ρ₃) N Q := by
  intro N Q hN hNQ
  have e₁ := fun k => kappa₁_gen_equivariant ρ₁ ρ₂ ρ₃ (Module.Free.chooseBasis K (pB₁ ρ₂ ρ₃) k).2
  have e₂ := fun k => kappa₂_gen_equivariant ρ₁ ρ₂ ρ₃ (Module.Free.chooseBasis K (pB₂ ρ₁ ρ₃) k).2
  have e₃ := fun k => kappa₃_gen_equivariant ρ₁ ρ₂ ρ₃ (Module.Free.chooseBasis K (pB₃ ρ₁ ρ₂) k).2
  refine occursDeg2_of_le_sup _ _ _ (inv_iSup _ fun k => inv_range _ (e₁ k))
    (occursDeg2_of_le_iSup _ _ (fun k => inv_range _ (e₁ k)) fun k => h₁ _ (e₁ k))
    (occursDeg2_of_le_sup _ _ _ (inv_iSup _ fun k => inv_range _ (e₂ k))
      (occursDeg2_of_le_iSup _ _ (fun k => inv_range _ (e₂ k)) fun k => h₂ _ (e₂ k))
      (occursDeg2_of_le_iSup _ _ (fun k => inv_range _ (e₃ k)) fun k => h₃ _ (e₃ k)))
    N Q (hN.trans (sup_le_sup_left (pairingSub_le_iSup ρ₁ ρ₂ ρ₃) Q)) hNQ

/-! ### Semisimplicity from vanishing extensions (`tensor:insertion-support`) -/

section Semisimple

variable {G T : Type*} [Group G] [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- A nonzero invariant subspace has a maximal invariant proper subspace. -/
theorem exists_simpleSubquot_top (ρ : Representation K G T) (N : Submodule K T)
    (hN : ∀ g, ∀ x ∈ N, ρ g x ∈ N) (hbot : N ≠ ⊥) : ∃ M, IsSimpleSubquot ρ N M := by
  obtain ⟨M, ⟨hMinv, hMN⟩, hMmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance
    {X : Submodule K T | (∀ g, ∀ x ∈ X, ρ g x ∈ X) ∧ X < N}
    ⟨⊥, fun g x hx => by rw [Submodule.mem_bot] at hx ⊢; simp [hx], bot_lt_iff_ne_bot.2 hbot⟩
  exact ⟨M, { le := hMN, invN := hN, invP := hMinv
              simple := fun X hMX hXN hX => by
                rcases eq_or_lt_of_le hXN with h | h
                · exact Or.inr h
                · exact Or.inl (eq_of_le_of_not_lt hMX (hMmax X ⟨hX, h⟩)).symm }⟩

omit [FiniteDimensional K T] in
/-- A linear section of a map onto a whole module, with values in `N`. -/
theorem exists_section_of_subquotIso {W' : Type*} [AddCommGroup W'] [Module K W']
    {ρ : Representation K G T} {ρ' : Representation K G W'} {N Q : Submodule K T}
    (h : SubquotIso ρ N Q ρ' ⊤ ⊥) :
    ∃ f : T →ₗ[K] W', ∃ s : W' →ₗ[K] T, (∀ y, s y ∈ N) ∧ (∀ y, f (s y) = y) ∧
      (∀ x ∈ N, f x = 0 ↔ x ∈ Q) ∧ ∀ g, ∀ x ∈ N, f (ρ g x) = ρ' g (f x) := by
  obtain ⟨f, -, f2, f3, f4⟩ := h
  have hs : LinearMap.range (f ∘ₗ N.subtype) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨x, hx, hxy⟩ := f3 y trivial
    exact ⟨⟨x, hx⟩, by simpa [sub_eq_zero] using hxy⟩
  obtain ⟨s₀, hs₀⟩ := (f ∘ₗ N.subtype).exists_rightInverse_of_surjective hs
  refine ⟨f, N.subtype ∘ₗ s₀, fun y => (s₀ y).2, fun y => LinearMap.congr_fun hs₀ y,
    fun x hx => ?_, fun g x hx => ?_⟩
  · rw [← f2 x hx, Submodule.mem_bot]
  · have := f4 g x hx
    rwa [Submodule.mem_bot, sub_eq_zero] at this

/-- **Vanishing of `H^1(G, Hom(V_i, M))`** for an invariant `M ≤ P` whose composition factors are
among the `V_j`, when `H^1(G, Hom(V_i, V_j)) = 0` for all `i, j` (the long exact sequence, by
induction on a composition series of `M`). Cocycles are maps `c : G → Hom(V_i, T)` with values in
`M`. -/
theorem h1_hom_of_basic (σ : ∀ i, Representation K G (V i)) (ρ : Representation K G T)
    (hExt : ∀ i j, H1Zero ((σ i).linHom (σ j))) (P : Submodule K T)
    (hbasic : ∀ N Q, N ≤ P → IsSimpleSubquot ρ N Q → ∃ j, SubquotIso ρ N Q (σ j) ⊤ ⊥) (i : ι) :
    ∀ M : Submodule K T, M ≤ P → (∀ g, ∀ x ∈ M, ρ g x ∈ M) →
      ∀ c : G → (V i →ₗ[K] T), (∀ g v, c g v ∈ M) →
        (∀ g h, c (g * h) = c g + (σ i).linHom ρ g (c h)) →
        ∃ b : V i →ₗ[K] T, (∀ v, b v ∈ M) ∧ ∀ g, c g = (σ i).linHom ρ g b - b := by
  suffices H : ∀ k, ∀ M : Submodule K T, Module.finrank K M = k → M ≤ P →
      (∀ g, ∀ x ∈ M, ρ g x ∈ M) →
      ∀ c : G → (V i →ₗ[K] T), (∀ g v, c g v ∈ M) →
        (∀ g h, c (g * h) = c g + (σ i).linHom ρ g (c h)) →
        ∃ b : V i →ₗ[K] T, (∀ v, b v ∈ M) ∧ ∀ g, c g = (σ i).linHom ρ g b - b from
    fun M => H _ M rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro M hk hMP hM c hcM hcoc
  by_cases hbot : M = ⊥
  · refine ⟨0, fun v => by simp, fun g => ?_⟩
    ext v
    have := hcM g v
    rw [hbot, Submodule.mem_bot] at this
    simp [this]
  obtain ⟨M', hM'⟩ := exists_simpleSubquot_top ρ M hM hbot
  obtain ⟨j, hj⟩ := hbasic M M' hMP hM'
  obtain ⟨f, s, hsM, hfs, hker, hfeq⟩ := exists_section_of_subquotIso hj
  -- the image cocycle in `Hom(V_i, V_j)`
  let c' : G → (V i →ₗ[K] V j) := fun g => f ∘ₗ c g
  have hc'coc : ∀ g h, c' (g * h) = c' g + (σ i).linHom (σ j) g (c' h) := by
    intro g h
    ext v
    simp only [c', LinearMap.comp_apply, hcoc g h, LinearMap.add_apply, map_add,
      Representation.linHom_apply]
    rw [hfeq g _ (hcM h _)]
  obtain ⟨b', -, hb'⟩ := hExt i j c' (fun _ => AddSubgroup.mem_top _) fun g h => by
    rw [hc'coc, sub_self]; exact AddSubgroup.zero_mem _
  have hb'' : ∀ g, c' g = (σ i).linHom (σ j) g b' - b' := fun g => by
    have := hb' g; rwa [AddSubgroup.mem_bot, sub_eq_zero] at this
  -- lift `b'` to `M` and correct `c`
  let b₁ : V i →ₗ[K] T := s ∘ₗ b'
  let c₂ : G → (V i →ₗ[K] T) := fun g => c g - ((σ i).linHom ρ g b₁ - b₁)
  have hb₁M : ∀ v, b₁ v ∈ M := fun v => hsM _
  have hc₂M : ∀ g v, c₂ g v ∈ M := by
    intro g v
    simp only [c₂, LinearMap.sub_apply, Representation.linHom_apply, LinearMap.comp_apply]
    exact M.sub_mem (hcM g v) (M.sub_mem (hM g _ (hb₁M _)) (hb₁M v))
  have hc₂M' : ∀ g v, c₂ g v ∈ M' := by
    intro g v
    refine (hker _ (hc₂M g v)).1 ?_
    have h1 := LinearMap.congr_fun (hb'' g) v
    simp only [c', LinearMap.comp_apply, LinearMap.sub_apply, Representation.linHom_apply] at h1
    simp only [c₂, LinearMap.sub_apply, Representation.linHom_apply, LinearMap.comp_apply, map_sub,
      b₁, hfeq g _ (hsM _), hfs, h1, sub_self]
  have hc₂coc : ∀ g h, c₂ (g * h) = c₂ g + (σ i).linHom ρ g (c₂ h) := by
    intro g h
    simp only [c₂, hcoc g h, map_sub, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
    abel
  obtain ⟨b₂, hb₂M', hb₂⟩ := ih _ (hk ▸ Submodule.finrank_lt_finrank_of_lt hM'.le) M' rfl
    (hM'.le.le.trans hMP) hM'.invP c₂ hc₂M' hc₂coc
  refine ⟨b₁ + b₂, fun v => M.add_mem (hb₁M v) (hM'.le.le (hb₂M' v)), fun g => ?_⟩
  have := hb₂ g
  simp only [c₂] at this
  rw [map_add]
  rw [sub_eq_iff_eq_add] at this
  rw [this]
  abel

/-- **Step: semisimplicity** (`tensor:insertion-support`: "Hence `P` is semisimple"). If every simple
subquotient of an invariant `P` is isomorphic to one of the `V_j` and
`H^1(G, Hom(V_i, V_j)) = 0` for all `i, j`, then `P` is the sum of the images of the equivariant
maps from the `V_j`. -/
theorem le_iSup_range_of_basic (σ : ∀ i, Representation K G (V i)) (ρ : Representation K G T)
    (hExt : ∀ i j, H1Zero ((σ i).linHom (σ j))) (P : Submodule K T)
    (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P)
    (hbasic : ∀ N Q, N ≤ P → IsSimpleSubquot ρ N Q → ∃ j, SubquotIso ρ N Q (σ j) ⊤ ⊥) :
    P ≤ ⨆ (i : ι) (φ : V i →ₗ[K] T) (_ : ∀ g, φ ∘ₗ σ i g = ρ g ∘ₗ φ), LinearMap.range φ := by
  set R := ⨆ (i : ι) (φ : V i →ₗ[K] T) (_ : ∀ g, φ ∘ₗ σ i g = ρ g ∘ₗ φ), LinearMap.range φ
  suffices H : ∀ k, ∀ N : Submodule K T, Module.finrank K N = k → N ≤ P →
      (∀ g, ∀ x ∈ N, ρ g x ∈ N) → N ≤ R from H _ P rfl le_rfl hP
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro N hk hNP hN
  by_cases hbot : N = ⊥
  · rw [hbot]; exact bot_le
  obtain ⟨M, hNM⟩ := exists_simpleSubquot_top ρ N hN hbot
  have hMR : M ≤ R := ih _ (hk ▸ Submodule.finrank_lt_finrank_of_lt hNM.le) M rfl
    (hNM.le.le.trans hNP) hNM.invP
  obtain ⟨i, hi⟩ := hbasic N M hNP hNM
  obtain ⟨f, s, hsN, hfs, hker, hfeq⟩ := exists_section_of_subquotIso hi
  -- the obstruction cocycle `g ↦ g·s - s`, with values in `M`
  let c : G → (V i →ₗ[K] T) := fun g => (σ i).linHom ρ g s - s
  have hcM : ∀ g v, c g v ∈ M := by
    intro g v
    refine (hker _ ?_).1 ?_
    · simp only [c, LinearMap.sub_apply, Representation.linHom_apply, LinearMap.comp_apply]
      exact N.sub_mem (hN g _ (hsN _)) (hsN v)
    · simp only [c, LinearMap.sub_apply, Representation.linHom_apply, LinearMap.comp_apply,
        map_sub, hfeq g _ (hsN _), hfs]
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self,
        sub_self]
  have hcoc : ∀ g h, c (g * h) = c g + (σ i).linHom ρ g (c h) := by
    intro g h
    simp only [c, map_sub, map_mul, mul_apply_eq_comp]
    abel
  obtain ⟨b, hbM, hb⟩ := h1_hom_of_basic σ ρ hExt P hbasic i M (hNM.le.le.trans hNP) hNM.invP
    c hcM hcoc
  -- the equivariant lift `φ = s - b`
  let φ : V i →ₗ[K] T := s - b
  have hφfix : ∀ g, (σ i).linHom ρ g φ = φ := by
    intro g
    have := hb g
    simp only [c] at this
    simp only [φ, map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.1 this
  have hφ : ∀ g, φ ∘ₗ σ i g = ρ g ∘ₗ φ := by
    intro g
    have h := congrArg (fun F => F ∘ₗ σ i g) (hφfix g)
    simp only [Representation.linHom_apply, LinearMap.comp_assoc] at h
    rw [← h, ← Module.End.mul_eq_comp (σ i g⁻¹), ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_eq_id, LinearMap.comp_id]
  have hφR : LinearMap.range φ ≤ R :=
    le_iSup_of_le i (le_iSup_of_le φ (le_iSup_of_le hφ le_rfl))
  intro x hx
  have hxM : x - φ (f x) ∈ M := by
    have h1 : x - s (f x) ∈ M := (hker _ (N.sub_mem hx (hsN _))).1 (by rw [map_sub, hfs, sub_self])
    have : x - φ (f x) = (x - s (f x)) + b (f x) := by simp only [φ, LinearMap.sub_apply]; abel
    rw [this]
    exact M.add_mem h1 (hbM _)
  have : x = (x - φ (f x)) + φ (f x) := by abel
  rw [this]
  exact R.add_mem (hMR hxM) (hφR ⟨_, rfl⟩)

end Semisimple

/-! ### Steps of `tensor:insertion-support` and `tensor:binary-cubic-invariants` -/

/-- **Step: the insertion images are independent** (`tensor:insertion-support`, `tensor:binary-cubic-invariants` in
characteristic 2), so `𝒥_T` is injective.

Proof: the slot modules are irreducible with scalar commutant (`P6bPrSteps.slot_irr_cent`, from
root elements), so each `B_i` is zero or spanned by one invariant pairing of full rank
(`P6bPrSteps.finrank_invariants_le_one`); viewing a kernel element as a trilinear form and fixing
the coordinate of one position leaves an element of `B_i` whose matrix is a sum of at most two
rank-one matrices, which therefore vanishes (the paper's coordinate test,
`P6bPrSteps.pairingMap_injective_of_irred`). No citation is needed. -/
theorem pairingMap_injective {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p]
    (hF : KProd.InRange Fm 36 12) (s₁ s₂ s₃ : Slot t) :
    Function.Injective
      (pairingMap (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃)) := by
  obtain ⟨hI₁, hC₁⟩ := P6bPrSteps.slot_irr_cent (p := p) hF (by norm_num) (by norm_num) s₁
  obtain ⟨hI₂, hC₂⟩ := P6bPrSteps.slot_irr_cent (p := p) hF (by norm_num) (by norm_num) s₂
  obtain ⟨hI₃, -⟩ := P6bPrSteps.slot_irr_cent (p := p) hF (by norm_num) (by norm_num) s₃
  have ha := (hF s₁.1).2.1
  have hb := (hF s₂.1).2.1
  exact P6bPrSteps.pairingMap_injective_of_irred (by omega) (by omega) _ _ _ hI₁ hC₁ hI₂ hC₂ hI₃

/-- **Step: the natural parameters have no fixed vectors** (`tensor:binary-cubic-invariants`: "The natural
parameters have no fixed vectors"): a natural, dual or Frobenius-twisted natural module of a
derived classical group of natural dimension at least `36` (Witt index at least `12`) has no
nonzero fixed vector.

*elementary:* the argument is uniform in `p` (including `p = 3`) and in the parity of `n`. For
the natural module, let `v ≠ 0`. The derived group contains root elements: transvections
`x ↦ x + φ(x) w` (`SL_n`), symplectic transvections `x ↦ x + a B(x, w) w` (`Sp`), unitary
transvections along an isotropic `w` (`SU`), and Siegel/Eichler transformations
`x ↦ x + B(x, u) w - B(x, w) u` for singular `u, w` with `u ⊥ w` (`Ω`). Since the Witt index is
at least `12`, one of them moves `v`, so the fixed space `V^D` is zero (equivalently: `V^D` is a
`D`-submodule of the irreducible natural module, on which `D` acts nontrivially). A fixed vector
of `V^{[r]}` gives one of `V` by applying the inverse Frobenius entrywise. A nonzero fixed vector
of the dual `V^*` is an invariant functional, whose kernel would be a `D`-submodule of
codimension one, which is impossible since `V` is irreducible of dimension at least `36`.

Proof: the slot module is irreducible (`P6bPrSteps.slot_irr_cent`; the root-element arguments
of `GroupIso.Deg2.R2bIndex.sl_irreducible`, `sp_irreducible`, `su_irreducible`,
`omega_irreducible`, transported to the twists and duals), so its fixed space, an invariant
subspace on which `D` acts trivially, is zero (`P6Ext.IrredFam.fixed_eq_zero`). -/
theorem sRep_invariants_eq_bot {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p]
    (hF : KProd.InRange Fm 36 12) (s : Slot t) : (sRep (Fm := Fm) p s).invariants = ⊥ := by
  obtain ⟨hI, -⟩ := P6bPrSteps.slot_irr_cent (p := p) hF (by norm_num) (by norm_num) s
  have hn := (hF s.1).2.1
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  exact hI.fixed_eq_zero (by omega) fun g => hv g

/-- **Step: the composition factors of `J(T)` occur in degree at most two** (`tensor:insertion-support`:
"`J(T)` itself has composition factors occurring in degree at most two"). Every simple
subquotient `N/Q` with `N ≤ Q + J(T)` occurs in degree at most two: `J(T)` is the sum of the
images of the insertions `κ_{i,η}` (`η` in bases of the `B_i`), so by the Zassenhaus argument
(`occursDeg2_of_le_sup`) `N/Q` is isomorphic to a simple subquotient of one `T_i ≅ T_i ⊗ K`
(`occursDeg2_of_range`). -/
theorem pairingSub_occursDeg2 {p : ℕ} [Fact p.Prime] [CharP K p] (s₁ s₂ s₃ : Slot t) :
    let ρ₁ := sRep (Fm := Fm) p s₁
    let ρ₂ := sRep (Fm := Fm) p s₂
    let ρ₃ := sRep (Fm := Fm) p s₃
    ∀ N Q, N ≤ Q ⊔ pairingSub ρ₁ ρ₂ ρ₃ → IsSimpleSubquot (cubeRep ρ₁ ρ₂ ρ₃) N Q →
      OccursDeg2 (p := p) (cubeRep ρ₁ ρ₂ ρ₃) N Q := by
  intro ρ₁ ρ₂ ρ₃
  exact pairingSub_occursDeg2_of ρ₁ ρ₂ ρ₃ (fun φ hφ => occursDeg2_of_range _ s₁ φ hφ)
    (fun φ hφ => occursDeg2_of_range _ s₂ φ hφ) (fun φ hφ => occursDeg2_of_range _ s₃ φ hφ)

end PairingSteps

end GroupIso.Classical
