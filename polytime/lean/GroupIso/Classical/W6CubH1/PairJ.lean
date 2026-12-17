import GroupIso.Classical.W6CubH1.Blocks
import Mathlib.RingTheory.Flat.Basic

/-!
# The pairing submodule over the Levi subgroup (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab` and `su_cubic_h1_stab_trivChar` (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`), namespace `GroupIso.W6CubH1`. If the pairing map is
injective, `J(T) ≅ ⊕_i T_i ⊗ B_i` with trivial action on the `B_i` (`pairing_param`, the
coordinates of `pairingSub_cohomology_of_injective`). Over a homomorphism `ψ : L → G` this gives:

* `pairing_h2`: `H^2(L, J(T)) = 0` if every `H^2(L, T_i) = 0` ("The same lemma gives
  `H^2(L, J(T)) = 0`", `tensor:su-cubic-cohomology`);
* `pairing_pre_h1`: `H^1(L, R ⊗ J(T)) = 0` if every `H^1(L, R ⊗ T_i) = 0` (the vanishing of
  `Ext^1_{L'}(S, J_d)`, `tensor:su-cubic-cohomology`, with `R = S^*`).

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical
open scoped TensorProduct

variable {K G : Type} [Field K] [Group G] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]

/-- **Coordinates of the pairing submodule** (`tensor:insertion-support`, `tensor:binary-cubic-invariants`): if the pairing
map is injective, `J(T)` is the injective equivariant image of `V₁^{d₁} × V₂^{d₂} × V₃^{d₃}`,
`d_i = dim B_i`. -/
theorem pairing_param [FiniteDimensional K V₁] [FiniteDimensional K V₂] [FiniteDimensional K V₃]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) (ρ₃ : Representation K G V₃)
    (hinj : Function.Injective (pairingMap ρ₁ ρ₂ ρ₃)) :
    ∃ (d₁ d₂ d₃ : ℕ)
      (Φ : (Fin d₁ → V₁) × ((Fin d₂ → V₂) × (Fin d₃ → V₃)) →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃)),
      Function.Injective Φ ∧ LinearMap.range Φ = pairingSub ρ₁ ρ₂ ρ₃ ∧
      ∀ g x, Φ ((piRep d₁ ρ₁ g x.1, (piRep d₂ ρ₂ g x.2.1, piRep d₃ ρ₃ g x.2.2))) =
        cubeRep ρ₁ ρ₂ ρ₃ g (Φ x) := by
  classical
  let b₁ := Module.finBasis K (pB₁ ρ₂ ρ₃)
  let b₂ := Module.finBasis K (pB₂ ρ₁ ρ₃)
  let b₃ := Module.finBasis K (pB₃ ρ₁ ρ₂)
  let d₁ := Module.finrank K (pB₁ ρ₂ ρ₃)
  let d₂ := Module.finrank K (pB₂ ρ₁ ρ₃)
  let d₃ := Module.finrank K (pB₃ ρ₁ ρ₂)
  let Φ₁ : (Fin d₁ → V₁) →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
    ∑ i, (TensorProduct.mk K V₁ (V₂ ⊗[K] V₃)).flip (b₁ i : V₂ ⊗[K] V₃) ∘ₗ LinearMap.proj i
  let Φ₂ : (Fin d₂ → V₂) →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
    ∑ i, kappa₂ ∘ₗ TensorProduct.mk K (V₁ ⊗[K] V₃) V₂ (b₂ i : V₁ ⊗[K] V₃) ∘ₗ LinearMap.proj i
  let Φ₃ : (Fin d₃ → V₃) →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
    ∑ i, kappa₃ ∘ₗ TensorProduct.mk K (V₁ ⊗[K] V₂) V₃ (b₃ i : V₁ ⊗[K] V₂) ∘ₗ LinearMap.proj i
  let Φ := Φ₁.coprod (Φ₂.coprod Φ₃)
  have hΦ₁ : ∀ x, Φ₁ x = ∑ i, x i ⊗ₜ[K] (b₁ i : V₂ ⊗[K] V₃) := fun x => by
    simp [Φ₁, LinearMap.sum_apply]
    rfl
  have hΦ₂ : ∀ y, Φ₂ y = ∑ i, kappa₂ ((b₂ i : V₁ ⊗[K] V₃) ⊗ₜ[K] y i) := fun y => by
    simp [Φ₂, LinearMap.sum_apply]
  have hΦ₃ : ∀ z, Φ₃ z = ∑ i, kappa₃ ((b₃ i : V₁ ⊗[K] V₂) ⊗ₜ[K] z i) := fun z => by
    simp [Φ₃, LinearMap.sum_apply]
  have hΦ : ∀ x : (Fin d₁ → V₁) × ((Fin d₂ → V₂) × (Fin d₃ → V₃)),
      Φ x = pairingMap ρ₁ ρ₂ ρ₃ (∑ i, x.1 i ⊗ₜ b₁ i,
        (∑ i, b₂ i ⊗ₜ x.2.1 i, ∑ i, b₃ i ⊗ₜ x.2.2 i)) := by
    rintro ⟨x, y, z⟩
    show Φ₁ x + (Φ₂ y + Φ₃ z) = _
    rw [hΦ₁, hΦ₂, hΦ₃]
    simp [pairingMap, map_sum]
  have hcoord : ∀ {X : Type} [AddCommGroup X] [Module K X] {d : ℕ} {Y : Type}
      [AddCommGroup Y] [Module K Y] (b : Module.Basis (Fin d) K Y) (x : Fin d → X),
      ∑ i, x i ⊗ₜ[K] b i = 0 → x = 0 := by
    intro X _ _ d Y _ _ b x hx
    funext j
    have := congrArg (tensorCoord (b.coord j)) hx
    simp only [map_sum, tensorCoord_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
      map_zero] at this
    simpa [Finsupp.single_apply] using this
  have hcoord' : ∀ {X : Type} [AddCommGroup X] [Module K X] {d : ℕ} {Y : Type}
      [AddCommGroup Y] [Module K Y] (b : Module.Basis (Fin d) K Y) (x : Fin d → X),
      ∑ i, b i ⊗ₜ[K] x i = 0 → x = 0 := by
    intro X _ _ d Y _ _ b x hx
    refine hcoord b x ?_
    have := congrArg (TensorProduct.comm K Y X) hx
    simpa [map_sum] using this
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨x, y, z⟩ hx
    rw [LinearMap.mem_ker, hΦ] at hx
    have h0 := hinj (hx.trans (map_zero _).symm)
    simp only [Prod.mk_eq_zero] at h0
    obtain ⟨h1, h2, h3⟩ := h0
    rw [Submodule.mem_bot, Prod.mk_eq_zero, Prod.mk_eq_zero]
    exact ⟨hcoord b₁ x h1, hcoord' b₂ y h2, hcoord' b₃ z h3⟩
  have hrange : LinearMap.range Φ = pairingSub ρ₁ ρ₂ ρ₃ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hΦ]
      exact LinearMap.mem_range_self _ _
    · rintro _ ⟨⟨a, b, c⟩, rfl⟩
      refine ⟨(fun i => tensorCoord (b₁.coord i) a,
        (fun i => tensorCoord (b₂.coord i) (TensorProduct.comm K _ _ b),
          fun i => tensorCoord (b₃.coord i) (TensorProduct.comm K _ _ c))), ?_⟩
      rw [hΦ]
      congr 1
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact (tensor_eq_sum_coord b₁ a).symm
      · apply (TensorProduct.comm K _ _).injective
        rw [map_sum]
        simp only [TensorProduct.comm_tmul]
        exact (tensor_eq_sum_coord b₂ _).symm
      · apply (TensorProduct.comm K _ _).injective
        rw [map_sum]
        simp only [TensorProduct.comm_tmul]
        exact (tensor_eq_sum_coord b₃ _).symm
  refine ⟨d₁, d₂, d₃, Φ, hΦinj, hrange, ?_⟩
  rintro g ⟨x, y, z⟩
  show Φ₁ _ + (Φ₂ _ + Φ₃ _) = cubeRep ρ₁ ρ₂ ρ₃ g (Φ₁ x + (Φ₂ y + Φ₃ z))
  rw [hΦ₁, hΦ₂, hΦ₃, hΦ₁, hΦ₂, hΦ₃, map_add, map_add, map_sum, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hb := (b₁ i).2 g
    rw [Representation.tprod_apply] at hb
    simp [cubeRep, Representation.tprod_apply, hb]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change kappa₂ (_ ⊗ₜ[K] ρ₂ g (y i)) = _
    rw [← kappa₂_equivariant, (b₂ i).2 g]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change kappa₃ (_ ⊗ₜ[K] ρ₃ g (z i)) = _
    rw [← kappa₃_equivariant, (b₃ i).2 g]

/-- A product representation is a product, through the identity. -/
theorem isProdEquiv_prod {L A B : Type} [Group L] [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] (α : Representation K L A) (β : Representation K L B) :
    IsProdEquiv (α.prod β) α β (LinearEquiv.refl K (A × B)) := fun _ _ => rfl

/-- Tensor products commute with finite powers, equivariantly. -/
theorem piRight_equivariant {L R V : Type} [Group L] [AddCommGroup R] [Module K R]
    [AddCommGroup V] [Module K V] (τ : Representation K L R) (ρ : Representation K L V) (d : ℕ)
    (g : L) (z : R ⊗[K] (Fin d → V)) :
    TensorProduct.piRight K K R (fun _ : Fin d => V) (tp τ (piRep d ρ) g z) =
      piRep d (tp τ ρ) g (TensorProduct.piRight K K R (fun _ : Fin d => V) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    funext i
    simp [tp_apply, piRep_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem h1Zero_tp_piRep {L R V : Type} [Group L] [AddCommGroup R] [Module K R]
    [AddCommGroup V] [Module K V] (τ : Representation K L R) (ρ : Representation K L V) (d : ℕ)
    (h : H1Zero (tp τ ρ)) : H1Zero (tp τ (piRep d ρ)) :=
  (rpH1 K L).equiv _ _ _ (piRep d (tp τ ρ)) (TensorProduct.piRight K K R (fun _ : Fin d => V))
    (piRight_equivariant τ ρ d) (h1Zero_pi d _ h)

theorem tJ_eq_range {m : ℕ} {P W : Type} [AddCommGroup P] [Module K P] [AddCommGroup W]
    [Module K W] (Φ : P →ₗ[K] W) :
    tJ (m := m) (LinearMap.range Φ) =
      LinearMap.range (LinearMap.lTensor ((Fin m → K) ⊗[K] (Fin m → K)) Φ) := by
  unfold tJ
  have : LinearMap.lTensor ((Fin m → K) ⊗[K] (Fin m → K)) Φ =
      LinearMap.lTensor ((Fin m → K) ⊗[K] (Fin m → K)) (LinearMap.range Φ).subtype ∘ₗ
        LinearMap.lTensor ((Fin m → K) ⊗[K] (Fin m → K)) Φ.rangeRestrict := by
    rw [← LinearMap.lTensor_comp]
    rfl
  rw [this, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.2 (LinearMap.lTensor_surjective _ (LinearMap.surjective_rangeRestrict Φ))

variable [FiniteDimensional K V₁] [FiniteDimensional K V₂] [FiniteDimensional K V₃]
  {L : Type} [Group L] (ψ : L →* G)

/-- **`H^2` of the pairing submodule over a subgroup** (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`):
`J(T) ≅ ⊕_i T_i ⊗ B_i`, so `H^2(L, J(T)) = 0` once every `H^2(L, T_i) = 0`. -/
theorem pairing_h2 (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂)
    (ρ₃ : Representation K G V₃) (hinj : Function.Injective (pairingMap ρ₁ ρ₂ ρ₃))
    (h₁ : H2Zero (ρ₁.comp ψ)) (h₂ : H2Zero (ρ₂.comp ψ)) (h₃ : H2Zero (ρ₃.comp ψ)) :
    H2QuotZero ((cubeRep ρ₁ ρ₂ ρ₃).comp ψ) (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup ⊥ := by
  obtain ⟨d₁, d₂, d₃, Φ, hΦ, hrange, hequiv⟩ := pairing_param ρ₁ ρ₂ ρ₃ hinj
  rw [← hrange]
  let π := (piRep d₁ (ρ₁.comp ψ)).prod ((piRep d₂ (ρ₂.comp ψ)).prod (piRep d₃ (ρ₃.comp ψ)))
  exact h2QuotZero_range_of_injective π _ Φ hΦ (fun g x => hequiv (ψ g) x)
    (h2Zero_prod _ _ π (fun _ => rfl) (h2Zero_pi _ _ h₁)
      (h2Zero_prod _ _ _ (fun _ => rfl) (h2Zero_pi _ _ h₂) (h2Zero_pi _ _ h₃)))

/-- **`H^1` of a dual quadratic product with the pairing submodule** (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`): `H^1(L, D ⊗ J(T)) = 0` once every `H^1(L, D ⊗ T_i) = 0`. -/
theorem pairing_pre_h1 {m : ℕ} (τ : Representation K L ((Fin m → K) ⊗[K] (Fin m → K)))
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂)
    (ρ₃ : Representation K G V₃) (hinj : Function.Injective (pairingMap ρ₁ ρ₂ ρ₃))
    (h₁ : H1Zero (tp τ (ρ₁.comp ψ))) (h₂ : H1Zero (tp τ (ρ₂.comp ψ)))
    (h₃ : H1Zero (tp τ (ρ₃.comp ψ))) :
    H1QuotZero (tp τ ((cubeRep ρ₁ ρ₂ ρ₃).comp ψ)) (tJA (m := m) (pairingSub ρ₁ ρ₂ ρ₃)) ⊥ := by
  obtain ⟨d₁, d₂, d₃, Φ, hΦ, hrange, hequiv⟩ := pairing_param ρ₁ ρ₂ ρ₃ hinj
  let π := (piRep d₁ (ρ₁.comp ψ)).prod ((piRep d₂ (ρ₂.comp ψ)).prod (piRep d₃ (ρ₃.comp ψ)))
  have hJ : tJA (m := m) (pairingSub ρ₁ ρ₂ ρ₃) =
      (LinearMap.range (LinearMap.lTensor ((Fin m → K) ⊗[K] (Fin m → K)) Φ)).toAddSubgroup := by
    unfold tJA
    rw [← hrange, tJ_eq_range]
  rw [hJ]
  refine h1QuotZero_range_of_injective (tp τ π) _ _
    (Module.Flat.lTensor_preserves_injective_linearMap Φ hΦ) (fun g z => ?_) ?_
  · induction z using TensorProduct.inductionOn with
    | tmul r x =>
      simp only [tp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul, MonoidHom.coe_comp,
        Function.comp_apply]
      congr 1
      exact hequiv (ψ g) x
    | add x y hx hy => simp only [map_add, hx, hy]
  · refine (rpH1 K L).of_prodEquiv (prodEquiv_right (isProdEquiv_prod _ _) τ)
      (h1Zero_tp_piRep τ _ d₁ h₁) ?_
    exact (rpH1 K L).of_prodEquiv (prodEquiv_right (isProdEquiv_prod _ _) τ)
      (h1Zero_tp_piRep τ _ d₂ h₂) (h1Zero_tp_piRep τ _ d₃ h₃)

end GroupIso.W6CubH1
