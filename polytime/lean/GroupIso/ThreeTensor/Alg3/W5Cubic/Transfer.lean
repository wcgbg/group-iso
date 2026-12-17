import GroupIso.Classical.Pairing.Base

/-!
# Changing the acting group of a cubic module

Used for `cubic:detection`: the targets are modules for the cover `Ĥ` of
the head comparison, while `tensor:cubic-cohomology` is about the product cover `∏ G_i` of the
central product `D` (`cubic:detection`: "the same assertions hold for a specified
central-product image through which all the representations factor"; `cubic:detection`: "pulling back
through a specified central-product quotient changes neither invariant subspaces nor Hom spaces,
since its kernel acts trivially throughout").

* `pairingSub_eq_of_rel`: two groups inducing the same sets of joint transformations of the three
  factors have the same pairing submodule.
* `h1_transfer`: `H^1` modulo an invariant subspace passes from `G'` to `G` along a relation
  `R ⊆ G × G'` that is total on both sides, multiplicative, compatible with the actions, and
  whose fibres over `G'` differ by elements on which the cocycle vanishes.
-/

namespace GroupIso.W5Cubic

open GroupIso.Classical
open scoped TensorProduct

variable {F : Type} [Field F] {G G' : Type} [Group G] [Group G']

/-- Invariants of a tensor product depend only on the set of transformations. -/
theorem tprod_invariants_eq_of_rel {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] (ρ : Representation F G V) (σ : Representation F G W)
    (ρ' : Representation F G' V) (σ' : Representation F G' W)
    (h₁ : ∀ g, ∃ x, ρ g = ρ' x ∧ σ g = σ' x) (h₂ : ∀ x, ∃ g, ρ g = ρ' x ∧ σ g = σ' x) :
    (ρ.tprod σ).invariants = (ρ'.tprod σ').invariants := by
  ext t
  simp only [Representation.mem_invariants, Representation.tprod_apply]
  constructor
  · intro h x
    obtain ⟨g, hg, hg'⟩ := h₂ x
    rw [← hg, ← hg']
    exact h g
  · intro h g
    obtain ⟨x, hx, hx'⟩ := h₁ g
    rw [hx, hx']
    exact h x

/-- **The pairing submodule depends only on the joint transformations.** -/
theorem pairingSub_eq_of_rel {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂]
    [Module F V₂] [AddCommGroup V₃] [Module F V₃] (ρ₁ : Representation F G V₁)
    (ρ₂ : Representation F G V₂) (ρ₃ : Representation F G V₃) (ρ₁' : Representation F G' V₁)
    (ρ₂' : Representation F G' V₂) (ρ₃' : Representation F G' V₃)
    (h₁ : ∀ g, ∃ x, ρ₁ g = ρ₁' x ∧ ρ₂ g = ρ₂' x ∧ ρ₃ g = ρ₃' x)
    (h₂ : ∀ x, ∃ g, ρ₁ g = ρ₁' x ∧ ρ₂ g = ρ₂' x ∧ ρ₃ g = ρ₃' x) :
    pairingSub ρ₁ ρ₂ ρ₃ = pairingSub ρ₁' ρ₂' ρ₃' := by
  have e₁ : pB₁ ρ₂ ρ₃ = pB₁ ρ₂' ρ₃' := tprod_invariants_eq_of_rel _ _ _ _
    (fun g => (h₁ g).imp fun _ h => ⟨h.2.1, h.2.2⟩)
    (fun x => (h₂ x).imp fun _ h => ⟨h.2.1, h.2.2⟩)
  have e₂ : pB₂ ρ₁ ρ₃ = pB₂ ρ₁' ρ₃' := tprod_invariants_eq_of_rel _ _ _ _
    (fun g => (h₁ g).imp fun _ h => ⟨h.1, h.2.2⟩)
    (fun x => (h₂ x).imp fun _ h => ⟨h.1, h.2.2⟩)
  have e₃ : pB₃ ρ₁ ρ₂ = pB₃ ρ₁' ρ₂' := tprod_invariants_eq_of_rel _ _ _ _
    (fun g => (h₁ g).imp fun _ h => ⟨h.1, h.2.1⟩)
    (fun x => (h₂ x).imp fun _ h => ⟨h.1, h.2.1⟩)
  simp only [pairingSub, pairingMap, LinearMap.range_coprod]
  rw [e₁, e₂, e₃]

/-- **Transfer of `H^1` modulo an invariant subspace along a relation between groups.** Let
`R ⊆ G × G'` be total on both sides and multiplicative, let related elements act in the same way,
and let two elements of `G` related to the same element of `G'` differ by an element on which the
cocycle `c` vanishes modulo `J`. If `H^1(G', W/J) = 0` then `c` is a coboundary modulo `J`. -/
theorem h1_transfer {W : Type} [AddCommGroup W] [Module F W] (T : Representation F G W)
    (T' : Representation F G' W) (J : Submodule F W) (hJ : ∀ g, ∀ w ∈ J, T g w ∈ J)
    (R : G → G' → Prop) (hcov : ∀ g, ∃ x, R g x) (hsurj : ∀ x, ∃ g, R g x)
    (hmul : ∀ g h x y, R g x → R h y → R (g * h) (x * y))
    (hact : ∀ g x, R g x → T g = T' x)
    (c : G → W) (hc : ∀ g h, c (g * h) - (c g + T g (c h)) ∈ J)
    (hker : ∀ g g' x, R g x → R g' x → c (g⁻¹ * g') ∈ J)
    (hH : H1QuotZero T' ⊤ J.toAddSubgroup) :
    ∃ b, ∀ g, c g - (T g b - b) ∈ J := by
  choose gx hgx using hsurj
  -- `c (g k) ≡ c g` when `c k ∈ J`
  have hshift : ∀ g k, c k ∈ J → c (g * k) - c g ∈ J := by
    intro g k hk
    have e : c (g * k) - c g = (c (g * k) - (c g + T g (c k))) + T g (c k) := by abel
    rw [e]
    exact J.add_mem (hc g k) (hJ g _ hk)
  have hsame : ∀ g g' x, R g x → R g' x → c g' - c g ∈ J := by
    intro g g' x hg hg'
    have := hshift g (g⁻¹ * g') (hker g g' x hg hg')
    rwa [mul_inv_cancel_left] at this
  let c' : G' → W := fun x => c (gx x)
  have hc' : ∀ x y, c' (x * y) - (c' x + T' x (c' y)) ∈ J.toAddSubgroup := by
    intro x y
    have h1 := hsame (gx x * gx y) (gx (x * y)) (x * y) (hmul _ _ _ _ (hgx x) (hgx y)) (hgx _)
    have h2 := hc (gx x) (gx y)
    rw [hact _ _ (hgx x)] at h2
    have e : c' (x * y) - (c' x + T' x (c' y)) =
        (c (gx (x * y)) - c (gx x * gx y)) + (c (gx x * gx y) - (c (gx x) + T' x (c (gx y)))) := by
      simp only [c']; abel
    rw [Submodule.mem_toAddSubgroup, e]
    exact J.add_mem h1 h2
  obtain ⟨b, -, hb⟩ := hH c' (fun _ => AddSubgroup.mem_top _) hc'
  refine ⟨b, fun g => ?_⟩
  obtain ⟨x, hx⟩ := hcov g
  have h1 := hsame g (gx x) x hx (hgx x)
  have h2 : c' x - (T' x b - b) ∈ J := hb x
  rw [hact g x hx]
  have e : c g - (T' x b - b) = (c' x - (T' x b - b)) - (c (gx x) - c g) := by
    simp only [c']; abel
  rw [e]
  exact J.sub_mem h2 h1

end GroupIso.W5Cubic
