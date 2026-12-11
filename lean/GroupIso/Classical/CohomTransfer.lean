import GroupIso.Classical.Cocycles
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Transfer of low-degree cohomology

Elementary tools for the cubic cohomology calculations of Appendix C (`app:classical`),
stated with the cocycle predicates of `Basic.lean`:

* descent along a surjective homomorphism of groups: a cocycle on the image pulls back
  (`tensor:cubic-cohomology`, "a primitive for the pulled-back cocycle is a primitive on the image");
* inflation from one factor of a product of groups, when the factor has no fixed vectors;
* passage to a quotient module `W/ker f` along a surjective equivariant map `f`;
* the fixed vectors of `W/W^G` for a perfect group `G` (`tensor:cubic-cohomology`);
* the cohomology of `(X/I) ⊗ Y` for a product `G₁ × G₂` (`tensor:cubic-cohomology`), from
  `family:product-cocycles`;
* the comparison of `H1Zero` and `H2Zero` with Mathlib's `groupCohomology` in degrees one and two.
-/

namespace GroupIso.Classical

open TensorProduct

section Descent

variable {k G D W : Type*} [CommRing k] [Group G] [Group D] [AddCommGroup W] [Module k W]

/-- Fixed vectors descend along a surjective homomorphism of groups. -/
theorem h0QuotZero_of_comp_surj (ρ : Representation k D W) (ψ : G →* D) {N P : AddSubgroup W}
    (h : H0QuotZero (ρ.comp ψ) N P) : H0QuotZero ρ N P :=
  fun x hx hfix => h x hx fun g => hfix (ψ g)

/-- Fixed vectors pull back along a surjective homomorphism of groups. -/
theorem h0QuotZero_comp_of_surj (ρ : Representation k D W) (ψ : G →* D)
    (hψ : Function.Surjective ψ) {N P : AddSubgroup W} (h : H0QuotZero ρ N P) :
    H0QuotZero (ρ.comp ψ) N P :=
  fun x hx hfix => h x hx fun d => by
    obtain ⟨g, rfl⟩ := hψ d
    exact hfix g

/-- **Descent of `H^1`** along a surjective homomorphism `ψ : G → D` (`tensor:cubic-cohomology`): a
cocycle on `D` pulls back to `G`, and a primitive there is a primitive on `D`. -/
theorem h1QuotZero_of_comp_surj (ρ : Representation k D W) (ψ : G →* D)
    (hψ : Function.Surjective ψ) {N P : AddSubgroup W} (h : H1QuotZero (ρ.comp ψ) N P) :
    H1QuotZero ρ N P := by
  intro c hcN hc
  obtain ⟨b, hbN, hb⟩ := h (c ∘ ψ) (fun g => hcN _) (fun g h => by
    simpa only [Function.comp_apply, map_mul, MonoidHom.coe_comp] using hc (ψ g) (ψ h))
  refine ⟨b, hbN, fun d => ?_⟩
  obtain ⟨g, rfl⟩ := hψ d
  exact hb g

end Descent

section Inflation

variable {k W : Type*} [CommRing k] [AddCommGroup W] [Module k W]
  {ι : Type*} [DecidableEq ι] {H : ι → Type*} [∀ i, Group (H i)]

/-- **Inflation from one factor**: if `H i` acts on `W` with `(W/P)^{H i} = 0` and
`H^1(H i, W/P) = 0`, then the product `∏_j H j`, acting through its `i`-th factor, also has
`H^1 = 0` on `W/P`. A cocycle is constant modulo `P` on the kernel of the projection, because the
kernel commutes with the `i`-th factor and its values are fixed by it. -/
theorem h1QuotZero_comp_eval (i : ι) (ρ : Representation k (H i) W) (P : AddSubgroup W)
    (h0 : H0QuotZero ρ ⊤ P) (h1 : H1QuotZero ρ ⊤ P) :
    H1QuotZero (ρ.comp (Pi.evalMonoidHom H i)) ⊤ P := by
  intro c _ hc
  set s : H i →* (∀ j, H j) := MonoidHom.mulSingle H i with hs
  have hρs : ∀ a, ρ (Pi.evalMonoidHom H i (s a)) = ρ a := fun a => by simp [hs]
  -- the kernel part of `x`
  let nn : (∀ j, H j) → (∀ j, H j) := fun x => Function.update x i 1
  have hn1 : ∀ x, ρ (Pi.evalMonoidHom H i (nn x)) = 1 := fun x => by simp [nn]
  have hdec : ∀ x, x = nn x * s (x i) := fun x => by
    funext j
    by_cases hj : j = i
    · subst hj; simp [nn, hs]
    · simp [nn, hs, hj]
  have hcomm : ∀ x a, s a * nn x = nn x * s a := fun x a => by
    funext j
    by_cases hj : j = i
    · subst hj; simp [nn, hs]
    · simp [nn, hs, hj]
  -- `c` vanishes modulo `P` on the kernel part
  have hker : ∀ x, c (nn x) ∈ P := by
    intro x
    refine h0 _ (AddSubgroup.mem_top _) fun a => ?_
    have e1 := hc (s a) (nn x)
    have e2 := hc (nn x) (s a)
    rw [hcomm x a] at e1
    simp only [MonoidHom.coe_comp, Function.comp_apply, hρs, hn1, one_apply_eq_self] at e1 e2
    have : ρ a (c (nn x)) - c (nn x) =
        (c (nn x * s a) - (c (nn x) + c (s a))) - (c (nn x * s a) - (c (s a) + ρ a (c (nn x)))) := by
      abel
    rw [this]
    exact P.sub_mem e2 e1
  -- the restriction to the `i`-th factor is a cocycle modulo `P`
  obtain ⟨b, -, hb⟩ := h1 (fun a => c (s a)) (fun _ => AddSubgroup.mem_top _) (fun a a' => by
    have := hc (s a) (s a')
    simp only [MonoidHom.coe_comp, Function.comp_apply, hρs, ← map_mul] at this
    exact this)
  refine ⟨b, AddSubgroup.mem_top _, fun x => ?_⟩
  have e := hc (nn x) (s (x i))
  rw [← hdec x] at e
  simp only [MonoidHom.coe_comp, Function.comp_apply, hn1, one_apply_eq_self] at e
  have hxi : Pi.evalMonoidHom H i x = x i := rfl
  simp only [MonoidHom.coe_comp, Function.comp_apply, hxi]
  have : c x - (ρ (x i) b - b) =
      (c x - (c (nn x) + c (s (x i)))) + c (nn x) + (c (s (x i)) - (ρ (x i) b - b)) := by abel
  rw [this]
  exact P.add_mem (P.add_mem e (hker x)) (hb (x i))

end Inflation

section PiSelect

variable {ι : Type*} [DecidableEq ι] {H : ι → Type*} [∀ i, Group (H i)]

/-- `(x, y) ↦ (y_i at i, x_j elsewhere)`: a surjective homomorphism `D × D → D` for
`D = ∏_j H j`, splitting off the factor `i`. -/
def piSelect (i : ι) : (∀ j, H j) × (∀ j, H j) →* ∀ j, H j where
  toFun xy := fun j => if j = i then xy.2 j else xy.1 j
  map_one' := by funext j; split_ifs <;> rfl
  map_mul' a b := by funext j; simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]; split_ifs <;> rfl

/-- `piSelect i` takes the `i`-th coordinate from the second argument. -/
theorem piSelect_apply_self (i : ι) (x y : ∀ j, H j) : piSelect i (x, y) i = y i := by
  simp [piSelect]

/-- `piSelect i` takes the other coordinates from the first argument. -/
theorem piSelect_apply_ne {i j : ι} (h : j ≠ i) (x y : ∀ j, H j) : piSelect i (x, y) j = x j := by
  simp [piSelect, h]

/-- `piSelect i` is surjective (take `(x, x)`). -/
theorem piSelect_surjective (i : ι) : Function.Surjective (piSelect (H := H) i) :=
  fun x => ⟨(x, x), by funext j; simp [piSelect]⟩

end PiSelect

section TensorInvariants

variable {k G H X Y : Type*} [Field k] [Group G] [Group H] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y]

/-- `(X ⊗ Y)^G = 0` when a homomorphism `s : H → G` acts trivially on `Y` and without fixed
vectors on `X` (coordinates along a basis of `Y`). -/
theorem tprod_invariants_eq_bot_left [FiniteDimensional k Y] (ρ₁ : Representation k G X)
    (ρ₂ : Representation k G Y) (s : H →* G) (h₁ : H0Zero (ρ₁.comp s))
    (h₂ : ∀ h, ρ₂ (s h) = 1) : (ρ₁.tprod ρ₂).invariants = ⊥ := by
  rw [eq_bot_iff]
  intro t ht
  rw [Submodule.mem_bot]
  let b := Module.finBasis k Y
  refine tensor_eq_zero_of_coord b t fun i => ?_
  refine AddSubgroup.mem_bot.1 (h₁ _ (AddSubgroup.mem_top _) fun h => ?_)
  rw [AddSubgroup.mem_bot, sub_eq_zero]
  have hinv := ht (s h)
  rw [Representation.tprod_apply] at hinv
  conv_rhs => rw [← hinv]
  rw [tensorCoord_map, h₂, Module.End.one_eq_id, LinearMap.comp_id]
  rfl

/-- `(X ⊗ Y)^G = 0` when a homomorphism `s : H → G` acts trivially on `X` and without fixed
vectors on `Y`. -/
theorem tprod_invariants_eq_bot_right [FiniteDimensional k X] (ρ₁ : Representation k G X)
    (ρ₂ : Representation k G Y) (s : H →* G) (h₁ : ∀ h, ρ₁ (s h) = 1)
    (h₂ : H0Zero (ρ₂.comp s)) : (ρ₁.tprod ρ₂).invariants = ⊥ := by
  have hl := tprod_invariants_eq_bot_left ρ₂ ρ₁ s h₂ h₁
  rw [eq_bot_iff]
  intro t ht
  have hc : TensorProduct.comm k X Y t ∈ (ρ₂.tprod ρ₁).invariants := fun g => by
    have h := congrArg (TensorProduct.comm k X Y) (ht g)
    rw [Representation.tprod_apply] at h ⊢
    rw [← TensorProduct.map_comm] at h
    exact h
  rw [hl, Submodule.mem_bot] at hc
  rw [Submodule.mem_bot]
  simpa using hc

end TensorInvariants

section KernelQuotient

variable {k G W W' : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]
  [AddCommGroup W'] [Module k W']

/-- Fixed vectors of `W/ker f` for an equivariant map `f : W → W'`, when `W'` has none. -/
theorem h0QuotZero_ker_of_equivariant (ρ : Representation k G W) (ρ' : Representation k G W')
    (f : W →ₗ[k] W') (hfe : ∀ g x, f (ρ g x) = ρ' g (f x)) (h0 : H0Zero ρ') :
    H0QuotZero ρ ⊤ (LinearMap.ker f).toAddSubgroup := by
  intro x _ hx
  have hfix : ∀ g, ρ' g (f x) - f x ∈ (⊥ : AddSubgroup W') := fun g => by
    have := hx g
    simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_ker, map_sub] at this
    rw [AddSubgroup.mem_bot, ← hfe, this]
  have := h0 (f x) (AddSubgroup.mem_top _) hfix
  simpa using this

/-- `H^1(G, W/ker f) = 0` for a surjective equivariant map `f : W → W'` with `H^1(G, W') = 0`. -/
theorem h1QuotZero_ker_of_equivariant (ρ : Representation k G W) (ρ' : Representation k G W')
    (f : W →ₗ[k] W') (hf : Function.Surjective f) (hfe : ∀ g x, f (ρ g x) = ρ' g (f x))
    (h1 : H1Zero ρ') : H1QuotZero ρ ⊤ (LinearMap.ker f).toAddSubgroup := by
  intro c _ hc
  obtain ⟨b', -, hb'⟩ := h1 (fun g => f (c g)) (fun _ => AddSubgroup.mem_top _) (fun g h => by
    have := hc g h
    simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_ker, map_sub, map_add] at this
    rw [AddSubgroup.mem_bot, ← hfe, this])
  obtain ⟨b, rfl⟩ := hf b'
  refine ⟨b, AddSubgroup.mem_top _, fun g => ?_⟩
  have := hb' g
  rw [AddSubgroup.mem_bot, ← hfe] at this
  simpa [Submodule.mem_toAddSubgroup, LinearMap.mem_ker, map_sub] using this

end KernelQuotient

section Perfect

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]

/-- **Fixed cosets of the invariants** (`tensor:cubic-cohomology`): for a perfect group `G`,
`(W/W^G)^G = 0`. If `(g - 1) x ∈ W^G` for all `g`, then `g ↦ (g - 1) x` is a homomorphism to the
additive group `W^G`, which vanishes on the commutator subgroup. -/
theorem h0QuotZero_invariants_of_perfect (ρ : Representation k G W) (hG : commutator G = ⊤) :
    H0QuotZero ρ ⊤ ρ.invariants.toAddSubgroup := by
  intro x _ hx
  let f : G →* Multiplicative ρ.invariants :=
    { toFun := fun g => Multiplicative.ofAdd ⟨ρ g x - x, hx g⟩
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext; simp
      map_mul' := fun g h => by
        apply Multiplicative.toAdd.injective
        ext
        have hh : ρ g (ρ h x - x) = ρ h x - x := (hx h) g
        simp only [toAdd_ofAdd, toAdd_mul, Submodule.coe_add, map_mul, mul_apply_eq_comp]
        rw [map_sub] at hh
        calc ρ g (ρ h x) - x = (ρ g (ρ h x) - ρ g x) + (ρ g x - x) := by abel
          _ = (ρ h x - x) + (ρ g x - x) := by rw [hh]
          _ = _ := by abel }
  have hf : ∀ g, f g = 1 := fun g => by
    have : g ∈ f.ker := Group.Abelianization.commutator_le_ker f (hG ▸ Subgroup.mem_top g)
    exact this
  intro g
  have := congrArg (fun z : Multiplicative ρ.invariants => ((Multiplicative.toAdd z : ρ.invariants) : W)) (hf g)
  simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one,
    ZeroMemClass.coe_zero] at this
  exact sub_eq_zero.1 this

/-- A finite product of perfect groups is perfect. -/
theorem commutator_pi_eq_top {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*}
    [∀ i, Group (H i)] (hH : ∀ i, commutator (H i) = ⊤) : commutator (∀ i, H i) = ⊤ := by
  set f : (∀ i, H i) →* Group.Abelianization (∀ i, H i) := Group.Abelianization.of
  have hsingle : ∀ i (a : H i), f (Pi.mulSingle i a) = 1 := fun i a => by
    have : a ∈ (f.comp (MonoidHom.mulSingle H i)).ker :=
      Group.Abelianization.commutator_le_ker _ (hH i ▸ Subgroup.mem_top a)
    simpa using this
  have key : ∀ S : Finset ι, ∀ x : ∀ i, H i, (∀ j ∉ S, x j = 1) → f x = 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      have : x = 1 := funext fun j => hx j (Finset.notMem_empty j)
      rw [this, map_one]
    | insert i S hiS ih =>
      intro x hx
      have hdec : x = Pi.mulSingle i (x i) * Function.update x i 1 := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hdec, map_mul, hsingle, one_mul]
      refine ih _ fun j hj => ?_
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hx j (by simp [hji, hj])
  rw [eq_top_iff]
  intro x _
  rw [← Group.Abelianization.ker_of]
  exact key Finset.univ x (fun j hj => absurd (Finset.mem_univ j) hj)

end Perfect

section TwoBlock

variable {k G₁ G₂ D X Y W : Type*} [Field k] [Group G₁] [Group G₂] [Group D]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup W] [Module k W]

/-- `(X ⊗ Y)^{G₁ × G₂} = 0` once `X^{G₁} = 0` (coordinates in a basis of `Y`). -/
theorem h0Zero_prodTensorRep [FiniteDimensional k Y] (ρ₁ : Representation k G₁ X)
    (ρ₂ : Representation k G₂ Y) (hX : H0Zero ρ₁) : H0Zero (prodTensorRep ρ₁ ρ₂) := by
  intro t _ ht
  rw [AddSubgroup.mem_bot]
  let b := Module.finBasis k Y
  refine tensor_eq_zero_of_coord b t fun i => ?_
  refine AddSubgroup.mem_bot.1 (hX _ (AddSubgroup.mem_top _) fun g => ?_)
  have h := ht (g, 1)
  rw [AddSubgroup.mem_bot, sub_eq_zero] at h
  rw [AddSubgroup.mem_bot, sub_eq_zero]
  conv_rhs => rw [← h]
  rw [prodTensorRep_apply, tensorCoord_map, map_one, Module.End.one_eq_id, LinearMap.comp_id]

/-- **The two-block computation** (`tensor:cubic-cohomology`). Let `ψ : G₁ × G₂ → D` be surjective, `X` a
`G₁`-module with an invariant subspace `I` such that `(X/I)^{G₁} = 0`, `Y` a `G₂`-module with
`Y^{G₂} = 0`, and `e : X ⊗ Y ≅ W` with `e ∘ (g₁ ⊗ g₂) = ψ(g₁, g₂) ∘ e`. Then the quotient of `W`
by `e(I ⊗ Y)` has no fixed vectors and no first cohomology for `D`: it is `(X/I) ⊗ Y`, and
`family:product-cocycles` applies. -/
theorem two_block_cohomology [FiniteDimensional k X] [FiniteDimensional k Y]
    (ψ : G₁ × G₂ →* D) (hψ : Function.Surjective ψ) (ρX : Representation k G₁ X)
    (ρY : Representation k G₂ Y) (ρ : Representation k D W) (e : X ⊗[k] Y ≃ₗ[k] W)
    (he : ∀ g₁ g₂ t, e (TensorProduct.map (ρX g₁) (ρY g₂) t) = ρ (ψ (g₁, g₂)) (e t))
    (I : Submodule k X) (hI : ∀ g, I ≤ I.comap (ρX g)) (hX : H0QuotZero ρX ⊤ I.toAddSubgroup)
    (hY : H0Zero ρY) :
    H0QuotZero ρ ⊤ ((LinearMap.range (LinearMap.rTensor Y I.subtype)).map e.toLinearMap).toAddSubgroup ∧
      H1QuotZero ρ ⊤
        ((LinearMap.range (LinearMap.rTensor Y I.subtype)).map e.toLinearMap).toAddSubgroup := by
  set ρQ := ρX.quotient I hI
  have hQ : H0Zero ρQ := by
    intro x _ hx
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective I x
    rw [AddSubgroup.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine hX x (AddSubgroup.mem_top _) fun g => ?_
    have := hx g
    rw [AddSubgroup.mem_bot] at this
    simp only [ρQ, Representation.quotient_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero] at this
    exact this
  let f : W →ₗ[k] (X ⧸ I) ⊗[k] Y := LinearMap.rTensor Y I.mkQ ∘ₗ e.symm.toLinearMap
  have hfs : Function.Surjective f :=
    (LinearMap.rTensor_surjective Y (Submodule.mkQ_surjective I)).comp e.symm.surjective
  have hker : LinearMap.ker f =
      (LinearMap.range (LinearMap.rTensor Y I.subtype)).map e.toLinearMap := by
    ext w
    simp only [f, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mem_map]
    rw [← LinearMap.mem_ker, rTensor_mkQ]
    constructor
    · intro h
      exact ⟨_, h, by simp⟩
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
  have hfe : ∀ g x, f ((ρ.comp ψ) g x) = prodTensorRep ρQ ρY g (f x) := by
    rintro ⟨g₁, g₂⟩ w
    obtain ⟨t, rfl⟩ := e.surjective w
    simp only [MonoidHom.coe_comp, Function.comp_apply, f, LinearMap.coe_comp,
      LinearEquiv.coe_coe, ← he, LinearEquiv.symm_apply_apply, prodTensorRep_apply_mk]
    induction t using TensorProduct.inductionOn with
    | tmul x y => simp [ρQ]
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [← hker]
  constructor
  · exact h0QuotZero_of_comp_surj ρ ψ (h0QuotZero_ker_of_equivariant _ _ f hfe
      (h0Zero_prodTensorRep ρQ ρY hQ))
  · exact h1QuotZero_of_comp_surj ρ ψ hψ (h1QuotZero_ker_of_equivariant _ _ f hfs hfe
      (family_product_cocycles ρQ ρY hQ hY))

end TwoBlock

section Transport

variable {k G W W' : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]
  [AddCommGroup W'] [Module k W']

/-- `H0Zero` is the vanishing of the invariant submodule. -/
theorem h0Zero_iff_invariants (ρ : Representation k G W) : H0Zero ρ ↔ ρ.invariants = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro x hx
    have := h x (AddSubgroup.mem_top x) fun g => by
      rw [hx g, sub_self]; exact AddSubgroup.zero_mem _
    simpa using this
  · intro h x _ hx
    have hx' : x ∈ ρ.invariants := fun g => by
      have := hx g
      rwa [AddSubgroup.mem_bot, sub_eq_zero] at this
    rw [h, Submodule.mem_bot] at hx'
    rw [hx']
    exact AddSubgroup.zero_mem _

/-- Fixed vectors transported along an equivariant linear isomorphism. -/
theorem h0QuotZero_of_equiv (ρ : Representation k G W) (ρ' : Representation k G W')
    (e : W ≃ₗ[k] W') (he : ∀ g x, e (ρ g x) = ρ' g (e x)) {N P : AddSubgroup W}
    {N' P' : AddSubgroup W'} (hN : ∀ x, x ∈ N ↔ e x ∈ N') (hP : ∀ x, x ∈ P ↔ e x ∈ P')
    (h : H0QuotZero ρ' N' P') : H0QuotZero ρ N P := by
  intro x hx hfix
  rw [hP]
  refine h (e x) ((hN x).1 hx) fun g => ?_
  rw [← he, ← map_sub, ← hP]
  exact hfix g

/-- First cohomology transported along an equivariant linear isomorphism. -/
theorem h1QuotZero_of_equiv (ρ : Representation k G W) (ρ' : Representation k G W')
    (e : W ≃ₗ[k] W') (he : ∀ g x, e (ρ g x) = ρ' g (e x)) {N P : AddSubgroup W}
    {N' P' : AddSubgroup W'} (hN : ∀ x, x ∈ N ↔ e x ∈ N') (hP : ∀ x, x ∈ P ↔ e x ∈ P')
    (h : H1QuotZero ρ' N' P') : H1QuotZero ρ N P := by
  intro c hcN hc
  obtain ⟨b', hb'N, hb'⟩ := h (fun g => e (c g)) (fun g => (hN _).1 (hcN g)) fun g h => by
    rw [← he, ← map_add, ← map_sub, ← hP]
    exact hc g h
  refine ⟨e.symm b', (hN _).2 (by simpa using hb'N), fun g => ?_⟩
  rw [hP, map_sub, map_sub, he, e.apply_symm_apply]
  exact hb' g

/-- Second cohomology transported along an equivariant linear isomorphism. -/
theorem h2QuotZero_of_equiv (ρ : Representation k G W) (ρ' : Representation k G W')
    (e : W ≃ₗ[k] W') (he : ∀ g x, e (ρ g x) = ρ' g (e x)) {N P : AddSubgroup W}
    {N' P' : AddSubgroup W'} (hN : ∀ x, x ∈ N ↔ e x ∈ N') (hP : ∀ x, x ∈ P ↔ e x ∈ P')
    (h : H2QuotZero ρ' N' P') : H2QuotZero ρ N P := by
  intro f hfN hf
  obtain ⟨b', hb'N, hb'⟩ := h (fun g h => e (f g h)) (fun g h => (hN _).1 (hfN g h))
    fun g h l => by
      rw [← he, ← map_sub, ← map_add, ← map_sub, ← hP]
      exact hf g h l
  refine ⟨fun g => e.symm (b' g), fun g => (hN _).2 (by simpa using hb'N g), fun g h => ?_⟩
  rw [hP, map_sub, map_add, map_sub, he, e.apply_symm_apply, e.apply_symm_apply,
    e.apply_symm_apply]
  exact hb' g h

/-- Membership in `⊥` is preserved by an injective linear map. -/
theorem mem_bot_iff_of_equiv (e : W ≃ₗ[k] W') (x : W) :
    x ∈ (⊥ : AddSubgroup W) ↔ e x ∈ (⊥ : AddSubgroup W') := by
  simp

end Transport

section DirectSums

variable {k G X Y P W : Type*} [Field k] [Group G] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup P] [Module k P] [AddCommGroup W] [Module k W]

/-- `H^1(G, X ⊗ B) = 0` for a trivial finite-dimensional `B` when `H^1(G, X) = 0` (coordinates
along a basis of `B`). -/
theorem h1Zero_rTensor [FiniteDimensional k Y] (ρ : Representation k G X)
    (σ : Representation k G (X ⊗[k] Y)) (hσ : ∀ g, σ g = (ρ g).rTensor Y) (h : H1Zero ρ) :
    H1Zero σ := by
  intro c _ hc
  let b := Module.finBasis k Y
  have hco : ∀ (φ : Module.Dual k Y) g t, tensorCoord φ (σ g t) = ρ g (tensorCoord φ t) := by
    intro φ g t
    rw [hσ, LinearMap.rTensor, tensorCoord_map, LinearMap.comp_id]
  have hcoc : ∀ i, ∃ a, ∀ g, tensorCoord (b.coord i) (c g) = ρ g a - a := by
    intro i
    obtain ⟨a, -, ha⟩ := h (fun g => tensorCoord (b.coord i) (c g)) (fun _ => AddSubgroup.mem_top _)
      fun g h => by
        have := hc g h
        rw [AddSubgroup.mem_bot, sub_eq_zero] at this ⊢
        rw [this, map_add, hco]
    exact ⟨a, fun g => by simpa [sub_eq_zero] using ha g⟩
  choose a ha using hcoc
  refine ⟨∑ i, a i ⊗ₜ b i, AddSubgroup.mem_top _, fun g => ?_⟩
  rw [AddSubgroup.mem_bot, sub_eq_zero, tensor_eq_sum_coord b (c g)]
  simp only [ha, map_sum, hσ, LinearMap.rTensor_tmul, TensorProduct.sub_tmul,
    Finset.sum_sub_distrib]

/-- `H^2(G, X ⊗ B) = 0` for a trivial finite-dimensional `B` when `H^2(G, X) = 0`. -/
theorem h2Zero_rTensor [FiniteDimensional k Y] (ρ : Representation k G X)
    (σ : Representation k G (X ⊗[k] Y)) (hσ : ∀ g, σ g = (ρ g).rTensor Y) (h : H2Zero ρ) :
    H2Zero σ := by
  intro f _ hf
  let b := Module.finBasis k Y
  have hco : ∀ (φ : Module.Dual k Y) g t, tensorCoord φ (σ g t) = ρ g (tensorCoord φ t) := by
    intro φ g t
    rw [hσ, LinearMap.rTensor, tensorCoord_map, LinearMap.comp_id]
  have hcoc : ∀ i, ∃ a : G → X, ∀ g h, tensorCoord (b.coord i) (f g h) =
      ρ g (a h) - a (g * h) + a g := by
    intro i
    obtain ⟨a, -, ha⟩ := h (fun g h => tensorCoord (b.coord i) (f g h))
      (fun _ _ => AddSubgroup.mem_top _) fun g h l => by
        have := hf g h l
        rw [AddSubgroup.mem_bot] at this ⊢
        rw [← hco, ← map_sub, ← map_add, ← map_sub, this, map_zero]
    exact ⟨a, fun g h => by simpa [sub_eq_zero] using ha g h⟩
  choose a ha using hcoc
  refine ⟨fun g => ∑ i, a i g ⊗ₜ b i, fun _ => AddSubgroup.mem_top _, fun g h => ?_⟩
  rw [AddSubgroup.mem_bot, sub_eq_zero, tensor_eq_sum_coord b (f g h)]
  simp only [ha, map_sum, hσ, LinearMap.rTensor_tmul, TensorProduct.sub_tmul,
    TensorProduct.add_tmul, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- `H^1(G, B ⊗ X) = 0` for a trivial finite-dimensional `B` when `H^1(G, X) = 0`. -/
theorem h1Zero_lTensor [FiniteDimensional k Y] (ρ : Representation k G X)
    (σ : Representation k G (Y ⊗[k] X)) (hσ : ∀ g, σ g = (ρ g).lTensor Y) (h : H1Zero ρ) :
    H1Zero σ := by
  let σ' : Representation k G (X ⊗[k] Y) :=
    { toFun := fun g => (ρ g).rTensor Y
      map_one' := by rw [map_one, Module.End.one_eq_id, LinearMap.rTensor_id]; rfl
      map_mul' := fun g h => by simp [LinearMap.rTensor_mul] }
  have h' := h1Zero_rTensor ρ σ' (fun _ => rfl) h
  refine h1QuotZero_of_equiv σ σ' (TensorProduct.comm k Y X) (fun g t => ?_) (fun _ => by simp)
    (mem_bot_iff_of_equiv _) h'
  rw [hσ]
  show TensorProduct.comm k Y X (LinearMap.lTensor Y (ρ g) t) =
    LinearMap.rTensor Y (ρ g) (TensorProduct.comm k Y X t)
  exact LinearMap.congr_fun (LinearMap.rTensor_comp_comm (ρ g)).symm t

/-- `H^2(G, B ⊗ X) = 0` for a trivial finite-dimensional `B` when `H^2(G, X) = 0`. -/
theorem h2Zero_lTensor [FiniteDimensional k Y] (ρ : Representation k G X)
    (σ : Representation k G (Y ⊗[k] X)) (hσ : ∀ g, σ g = (ρ g).lTensor Y) (h : H2Zero ρ) :
    H2Zero σ := by
  let σ' : Representation k G (X ⊗[k] Y) :=
    { toFun := fun g => (ρ g).rTensor Y
      map_one' := by rw [map_one, Module.End.one_eq_id, LinearMap.rTensor_id]; rfl
      map_mul' := fun g h => by simp [LinearMap.rTensor_mul] }
  have h' := h2Zero_rTensor ρ σ' (fun _ => rfl) h
  refine h2QuotZero_of_equiv σ σ' (TensorProduct.comm k Y X) (fun g t => ?_) (fun _ => by simp)
    (mem_bot_iff_of_equiv _) h'
  rw [hσ]
  show TensorProduct.comm k Y X (LinearMap.lTensor Y (ρ g) t) =
    LinearMap.rTensor Y (ρ g) (TensorProduct.comm k Y X t)
  exact LinearMap.congr_fun (LinearMap.rTensor_comp_comm (ρ g)).symm t

/-- `H^1` of a direct sum vanishes when it vanishes on both summands. -/
theorem h1Zero_prod (ρ : Representation k G X) (σ : Representation k G Y)
    (τ : Representation k G (X × Y)) (hτ : ∀ g, τ g = (ρ g).prodMap (σ g)) (h₁ : H1Zero ρ)
    (h₂ : H1Zero σ) : H1Zero τ := by
  intro c _ hc
  have hc' : ∀ g h, c (g * h) = c g + τ g (c h) := fun g h => by
    have := hc g h
    rwa [AddSubgroup.mem_bot, sub_eq_zero] at this
  obtain ⟨a, -, ha⟩ := h₁ (fun g => (c g).1) (fun _ => AddSubgroup.mem_top _) fun g h => by
    rw [AddSubgroup.mem_bot, sub_eq_zero, hc', hτ]; rfl
  obtain ⟨b, -, hb⟩ := h₂ (fun g => (c g).2) (fun _ => AddSubgroup.mem_top _) fun g h => by
    rw [AddSubgroup.mem_bot, sub_eq_zero, hc', hτ]; rfl
  refine ⟨(a, b), AddSubgroup.mem_top _, fun g => ?_⟩
  have h1 := ha g
  have h2 := hb g
  rw [AddSubgroup.mem_bot, sub_eq_zero] at h1 h2 ⊢
  rw [hτ]
  exact Prod.ext h1 h2

/-- `H^2` of a direct sum vanishes when it vanishes on both summands. -/
theorem h2Zero_prod (ρ : Representation k G X) (σ : Representation k G Y)
    (τ : Representation k G (X × Y)) (hτ : ∀ g, τ g = (ρ g).prodMap (σ g)) (h₁ : H2Zero ρ)
    (h₂ : H2Zero σ) : H2Zero τ := by
  intro f _ hf
  have hf' : ∀ g h l, τ g (f h l) - f (g * h) l + f g (h * l) - f g h = 0 := fun g h l => by
    have := hf g h l
    rwa [AddSubgroup.mem_bot] at this
  obtain ⟨a, -, ha⟩ := h₁ (fun g h => (f g h).1) (fun _ _ => AddSubgroup.mem_top _)
    fun g h l => by
      rw [AddSubgroup.mem_bot]
      have := congrArg Prod.fst (hf' g h l)
      rw [hτ] at this
      exact this
  obtain ⟨b, -, hb⟩ := h₂ (fun g h => (f g h).2) (fun _ _ => AddSubgroup.mem_top _)
    fun g h l => by
      rw [AddSubgroup.mem_bot]
      have := congrArg Prod.snd (hf' g h l)
      rw [hτ] at this
      exact this
  refine ⟨fun g => (a g, b g), fun _ => AddSubgroup.mem_top _, fun g h => ?_⟩
  have h1 := ha g h
  have h2 := hb g h
  rw [AddSubgroup.mem_bot, sub_eq_zero] at h1 h2 ⊢
  rw [hτ]
  exact Prod.ext h1 h2

/-- The diagonal action on `Fin d → X`. -/
def piRep (d : ℕ) (ρ : Representation k G X) : Representation k G (Fin d → X) where
  toFun g := LinearMap.pi fun i => ρ g ∘ₗ LinearMap.proj i
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp] theorem piRep_apply (d : ℕ) (ρ : Representation k G X) (g : G) (x : Fin d → X) (i : Fin d) :
    piRep d ρ g x i = ρ g (x i) := rfl

/-- `H^1(G, X^d) = 0` when `H^1(G, X) = 0`. -/
theorem h1Zero_pi (d : ℕ) (ρ : Representation k G X) (h : H1Zero ρ) : H1Zero (piRep d ρ) := by
  intro c _ hc
  have hcoc : ∀ i, ∃ a, ∀ g, c g i = ρ g a - a := by
    intro i
    obtain ⟨a, -, ha⟩ := h (fun g => c g i) (fun _ => AddSubgroup.mem_top _) fun g h => by
      have := hc g h
      rw [AddSubgroup.mem_bot, sub_eq_zero] at this ⊢
      rw [this]; rfl
    exact ⟨a, fun g => by simpa [sub_eq_zero] using ha g⟩
  choose a ha using hcoc
  refine ⟨a, AddSubgroup.mem_top _, fun g => ?_⟩
  rw [AddSubgroup.mem_bot, sub_eq_zero]
  funext i
  rw [ha]; rfl

/-- `H^2(G, X^d) = 0` when `H^2(G, X) = 0`. -/
theorem h2Zero_pi (d : ℕ) (ρ : Representation k G X) (h : H2Zero ρ) : H2Zero (piRep d ρ) := by
  intro f _ hf
  have hcoc : ∀ i, ∃ a : G → X, ∀ g h, f g h i = ρ g (a h) - a (g * h) + a g := by
    intro i
    obtain ⟨a, -, ha⟩ := h (fun g h => f g h i) (fun _ _ => AddSubgroup.mem_top _)
      fun g h l => by
        have := congrFun (AddSubgroup.mem_bot.1 (hf g h l)) i
        rw [AddSubgroup.mem_bot]
        exact this
    exact ⟨a, fun g h => by simpa [sub_eq_zero] using ha g h⟩
  choose a ha using hcoc
  refine ⟨fun g i => a i g, fun _ => AddSubgroup.mem_top _, fun g h => ?_⟩
  rw [AddSubgroup.mem_bot, sub_eq_zero]
  funext i
  rw [ha]; rfl

/-- `H^1(G, im f) = 0` for an injective equivariant map `f` from a module with `H^1 = 0`. -/
theorem h1QuotZero_range_of_injective (π : Representation k G P) (ρ : Representation k G W)
    (f : P →ₗ[k] W) (hf : Function.Injective f) (hfe : ∀ g x, f (π g x) = ρ g (f x))
    (h : H1Zero π) : H1QuotZero ρ (LinearMap.range f).toAddSubgroup ⊥ := by
  intro c hcJ hc
  choose c' hc' using fun g => hcJ g
  obtain ⟨a, -, ha⟩ := h c' (fun _ => AddSubgroup.mem_top _) fun g h => by
    rw [AddSubgroup.mem_bot, sub_eq_zero]
    apply hf
    have := hc g h
    rw [AddSubgroup.mem_bot, sub_eq_zero] at this
    rw [hc', map_add, hfe, hc', hc', this]
  refine ⟨f a, LinearMap.mem_range_self f a, fun g => ?_⟩
  have := ha g
  rw [AddSubgroup.mem_bot, sub_eq_zero] at this ⊢
  rw [← hc', this, map_sub, hfe]

/-- `H^2(G, im f) = 0` for an injective equivariant map `f` from a module with `H^2 = 0`. -/
theorem h2QuotZero_range_of_injective (π : Representation k G P) (ρ : Representation k G W)
    (f : P →ₗ[k] W) (hf : Function.Injective f) (hfe : ∀ g x, f (π g x) = ρ g (f x))
    (h : H2Zero π) : H2QuotZero ρ (LinearMap.range f).toAddSubgroup ⊥ := by
  intro F hFJ hF
  choose F' hF' using fun g h => hFJ g h
  obtain ⟨a, -, ha⟩ := h F' (fun _ _ => AddSubgroup.mem_top _) fun g h l => by
    rw [AddSubgroup.mem_bot]
    apply hf
    have := hF g h l
    rw [AddSubgroup.mem_bot] at this
    rw [map_zero, map_sub, map_add, map_sub, hfe, hF', hF', hF', hF', this]
  refine ⟨fun g => f (a g), fun g => LinearMap.mem_range_self f (a g), fun g h => ?_⟩
  have := ha g h
  rw [AddSubgroup.mem_bot, sub_eq_zero] at this ⊢
  rw [← hF', this, map_add, map_sub, hfe]

end DirectSums

section Bridge

variable {k G W : Type} [CommRing k] [Group G] [AddCommGroup W] [Module k W]

/-- `H1Zero` is the vanishing of Mathlib's `H^1(G, W)` (cocycles modulo coboundaries). -/
theorem h1Zero_iff_groupCohomology (ρ : Representation k G W) :
    H1Zero ρ ↔ ∀ x : groupCohomology (Rep.of ρ) 1, x = 0 := by
  constructor
  · intro H x
    induction x using groupCohomology.H1_induction_on with
    | h c =>
      rw [groupCohomology.H1π_eq_zero_iff]
      have hc := (groupCohomology.mem_cocycles₁_iff (A := Rep.of ρ) c).1 c.2
      obtain ⟨b, -, hb⟩ := H c (fun _ => AddSubgroup.mem_top _) fun g h => by
        rw [AddSubgroup.mem_bot, hc g h]
        abel
      refine ⟨b, funext fun g => ?_⟩
      have := hb g
      rw [AddSubgroup.mem_bot, sub_eq_zero] at this
      exact this.symm
  · intro H c _ hc
    have hmem : c ∈ groupCohomology.cocycles₁ (Rep.of ρ) := by
      rw [groupCohomology.mem_cocycles₁_iff]
      intro g h
      have := hc g h
      rw [AddSubgroup.mem_bot, sub_eq_zero] at this
      rw [this, add_comm]
    have h0 := H (groupCohomology.H1π (Rep.of ρ) ⟨c, hmem⟩)
    rw [groupCohomology.H1π_eq_zero_iff] at h0
    obtain ⟨b, hb⟩ := h0
    refine ⟨b, AddSubgroup.mem_top _, fun g => ?_⟩
    have := congrFun hb g
    rw [AddSubgroup.mem_bot, sub_eq_zero]
    exact this.symm

/-- `H2Zero` is the vanishing of Mathlib's `H^2(G, W)` (cocycles modulo coboundaries). -/
theorem h2Zero_iff_groupCohomology (ρ : Representation k G W) :
    H2Zero ρ ↔ ∀ x : groupCohomology (Rep.of ρ) 2, x = 0 := by
  constructor
  · intro H x
    induction x using groupCohomology.H2_induction_on with
    | h f =>
      rw [groupCohomology.H2π_eq_zero_iff]
      have hf := (groupCohomology.mem_cocycles₂_def (A := Rep.of ρ) f).1 f.2
      obtain ⟨b, -, hb⟩ := H (fun g h => f (g, h)) (fun _ _ => AddSubgroup.mem_top _)
        fun g h l => by
          rw [AddSubgroup.mem_bot]
          simpa only [Rep.of_ρ] using hf g h l
      refine ⟨b, funext fun gh => ?_⟩
      have := hb gh.1 gh.2
      rw [AddSubgroup.mem_bot, sub_eq_zero] at this
      simp only [groupCohomology.d₁₂_hom_apply]
      exact this.symm
  · intro H f _ hf
    have hmem : (fun gh : G × G => f gh.1 gh.2) ∈ groupCohomology.cocycles₂ (Rep.of ρ) := by
      rw [groupCohomology.mem_cocycles₂_def]
      intro g h l
      have := hf g h l
      rw [AddSubgroup.mem_bot] at this
      simpa only [Rep.of_ρ] using this
    have h0 := H (groupCohomology.H2π (Rep.of ρ) ⟨_, hmem⟩)
    rw [groupCohomology.H2π_eq_zero_iff] at h0
    obtain ⟨b, hb⟩ := h0
    refine ⟨b, fun _ => AddSubgroup.mem_top _, fun g h => ?_⟩
    have := congrFun hb (g, h)
    simp only [groupCohomology.d₁₂_hom_apply] at this
    rw [AddSubgroup.mem_bot, sub_eq_zero]
    exact this.symm

end Bridge

end GroupIso.Classical
