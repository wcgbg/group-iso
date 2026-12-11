import GroupIso.Classical.W6CubH1.OddBlk
import GroupIso.Classical.W6CubH1.Grade
import GroupIso.Classical.W6CubH1.PairJ

/-!
# The leading weight of a radical cocycle, with a non-abelian radical (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`), namespace
`GroupIso.W6CubH1`:

* `lead_props`: if the weights below `d` of a cocycle on the radical parameters lie in `J`, its
  weight-`d` part is additive and Levi-equivariant modulo `J`, for a parametrization that is
  additive and Levi-equivariant up to elements on which the cocycle lies in `J` (the center:
  "For `z ∈ C` and `u ∈ U`, centrality and `c(C) = 0` give `c(uz) = c(u) = z c(u)`", `tensor:su-cubic-cohomology`);
* `bq3_comm_of_block`, `piW3_comm_levi`: the weight projections commute with the Levi;
* `piW3_blk`: the weights of a pure tensor of block vectors;
* `lTensor_piW3_eq`: a tensor of weight `d` is the sum of its block components of weight `d`;
* `pairing_pre_h1V`: `H^1(L, W_a^* ⊗ J(T)) = 0` from the factors (`J(T) ≅ ⊕ T_i ⊗ B_i`).

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

section Lead

variable {k P W : Type*} [Field k] [Group P] [AddCommGroup W] [Module k W]

/-- **The leading weight** (`tensor:su-cubic-cohomology`): see the module docstring. -/
theorem lead_props (ρ : Representation k P W) (J : Submodule k W)
    (hJ : ∀ g, ∀ x ∈ J, ρ g x ∈ J) {L Γ : Type*} [Group L] [AddCommGroup Γ] (ℓ : L →* P)
    (υ : Γ → P) (act : L → Γ → Γ) (D : ℕ) (π : ℕ → W →ₗ[k] W)
    (hsum : ∀ w, ∑ d ∈ Finset.range D, π d w = w)
    (hπL : ∀ d A w, π d (ρ (ℓ A) w) = ρ (ℓ A) (π d w))
    (hπU : ∀ x d e w, e ≤ d → π e (ρ (υ x) (π d w) - π d w) = 0)
    (hπJ : ∀ d w, w ∈ J → π d w ∈ J)
    (c : P → W) (hc : ∀ g h, c (g * h) - (c g + ρ g (c h)) ∈ J) (hcL : ∀ A, c (ℓ A) ∈ J)
    (hυ : ∀ x y, c (υ (x + y)) - c (υ x * υ y) ∈ J)
    (hconj : ∀ A x, c (υ (act A x)) - c (ℓ A * υ x * (ℓ A)⁻¹) ∈ J)
    (d : ℕ) (hlow : ∀ x, ∀ e < d, π e (c (υ x)) ∈ J) :
    (∀ x y, π d (c (υ (x + y))) - (π d (c (υ x)) + π d (c (υ y))) ∈ J) ∧
      ∀ A x, π d (c (υ (act A x))) - ρ (ℓ A) (π d (c (υ x))) ∈ J := by
  have hlowρ : ∀ x y, π d (ρ (υ x) (c (υ y)) - c (υ y)) ∈ J := by
    intro x y
    set w := c (υ y)
    have e : ρ (υ x) w - w = ∑ e ∈ Finset.range D, (ρ (υ x) (π e w) - π e w) := by
      conv_lhs => rw [← hsum w]
      rw [map_sum, Finset.sum_sub_distrib]
    rw [e, map_sum]
    refine J.sum_mem fun e _ => ?_
    by_cases hde : d ≤ e
    · rw [hπU x e d w hde]
      exact J.zero_mem
    · push Not at hde
      have hw : π e w ∈ J := hlow y e hde
      exact hπJ d _ (J.sub_mem (hJ _ _ hw) hw)
  refine ⟨fun x y => ?_, fun A x => ?_⟩
  · have h1 := hπJ d _ (hc (υ x) (υ y))
    have h2 := hπJ d _ (hυ x y)
    have e : π d (c (υ (x + y))) - (π d (c (υ x)) + π d (c (υ y))) =
        π d (c (υ (x + y)) - c (υ x * υ y)) +
          π d (c (υ x * υ y) - (c (υ x) + ρ (υ x) (c (υ y)))) +
            π d (ρ (υ x) (c (υ y)) - c (υ y)) := by
      simp only [map_sub, map_add]
      abel
    rw [e]
    exact J.add_mem (J.add_mem h2 h1) (hlowρ x y)
  · have h3 := cocycle_three ρ J c hc (ℓ A) (υ x) (ℓ A)⁻¹
    have hinv : c (ℓ A)⁻¹ ∈ J := by rw [← map_inv]; exact hcL A⁻¹
    have h3' : c (ℓ A * υ x * (ℓ A)⁻¹) - ρ (ℓ A) (c (υ x)) ∈ J := by
      have e : c (ℓ A * υ x * (ℓ A)⁻¹) - ρ (ℓ A) (c (υ x)) =
          (c (ℓ A * υ x * (ℓ A)⁻¹) - (c (ℓ A) + ρ (ℓ A) (c (υ x)) +
            ρ (ℓ A * υ x) (c (ℓ A)⁻¹))) + (c (ℓ A) + ρ (ℓ A * υ x) (c (ℓ A)⁻¹)) := by abel
      rw [e]
      exact J.add_mem h3 (J.add_mem (hcL A) (hJ _ _ hinv))
    have h4 := J.add_mem (hconj A x) h3'
    rw [sub_add_sub_cancel] at h4
    have := hπJ d _ h4
    rwa [map_sub, hπL] at this

end Lead

section Levi

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

local notation "LG" => (⊤ : Subgroup (GL (Fin m) K))

omit [Fintype K] in
theorem bq3_comm_of_block {V : Type} [AddCommGroup V] [Module K V]
    {ρ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V} {e} {a b : ℕ} {N : ℤ}
    (h : IsBlock3 ρ e a N b) (A : LG) (c : Fin 3) : bq3 e c ∘ₗ ρ A = ρ A ∘ₗ bq3 e c :=
  bq3_comm e (ρ A) (bas LG (a, false) A) (chr (dch K m N) A) (bas LG (b, true) A)
    (fun v => h A v) c

end Levi

section Weights

variable {K : Type} [Field K] {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y]
  [Module K Y] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃] (e₁ : V₁ ≃ₗ[K] X × (Y × X)) (e₂ : V₂ ≃ₗ[K] X × (Y × X))
  (e₃ : V₃ ≃ₗ[K] X × (Y × X))

theorem bq3_self {V : Type} [AddCommGroup V] [Module K V] (e : V ≃ₗ[K] X × (Y × X))
    {c c' : Fin 3} {v : V} (hv : bq3 e c v = v) : bq3 e c' v = if c' = c then v else 0 := by
  rw [← hv, ← LinearMap.comp_apply, bq3_mul]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- **The weights of a pure tensor of block vectors.** -/
theorem piW3_blk {c₁ c₂ c₃ : Fin 3} {v₁ : V₁} {v₂ : V₂} {v₃ : V₃} (h₁ : bq3 e₁ c₁ v₁ = v₁)
    (h₂ : bq3 e₂ c₂ v₂ = v₂) (h₃ : bq3 e₃ c₃ v₃ = v₃) (d : ℕ) :
    piW3 e₁ e₂ e₃ d (v₁ ⊗ₜ (v₂ ⊗ₜ v₃)) =
      if (c₁ : ℕ) + c₂ + c₃ = d then v₁ ⊗ₜ (v₂ ⊗ₜ v₃) else 0 := by
  rw [piW3_apply]
  have hQ : ∀ β : Fin 3 × Fin 3 × Fin 3, Qb3 e₁ e₂ e₃ β (v₁ ⊗ₜ (v₂ ⊗ₜ v₃)) =
      if β = (c₁, c₂, c₃) then v₁ ⊗ₜ (v₂ ⊗ₜ v₃) else 0 := by
    rintro ⟨b₁, b₂, b₃⟩
    simp only [Qb3, TensorProduct.map_tmul, bq3_self e₁ h₁, bq3_self e₂ h₂, bq3_self e₃ h₃,
      Prod.mk.injEq]
    by_cases h1 : b₁ = c₁ <;> by_cases h2 : b₂ = c₂ <;> by_cases h3 : b₃ = c₃ <;> simp [h1, h2, h3]
  simp only [hQ]
  rw [Finset.sum_eq_single (c₁, c₂, c₃)]
  · simp [wt3_mk]
  · intro β _ hβ
    simp [hβ]
  · simp

/-- **A tensor of weight `d` is the sum of its block components of weight `d`.** -/
theorem lTensor_piW3_eq {D : Type} [AddCommGroup D] [Module K D] (d : ℕ)
    (y : D ⊗[K] (V₁ ⊗[K] (V₂ ⊗[K] V₃))) :
    LinearMap.lTensor D (piW3 e₁ e₂ e₃ d) y =
      ∑ β, if wt3 β = d then LinearMap.lTensor D (Qb3 e₁ e₂ e₃ β) y else 0 := by
  have : LinearMap.lTensor D (piW3 e₁ e₂ e₃ d) =
      ∑ β, if wt3 β = d then LinearMap.lTensor D (Qb3 e₁ e₂ e₃ β) else 0 := by
    unfold piW3
    rw [show LinearMap.lTensor D (∑ β, if wt3 β = d then Qb3 e₁ e₂ e₃ β else 0) =
      LinearMap.lTensorHom (M := D) (∑ β, if wt3 β = d then Qb3 e₁ e₂ e₃ β else 0) from rfl,
      map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs
    · rfl
    · simp
  rw [this, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> simp

end Weights

section Fixed

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

local notation "LG" => (⊤ : Subgroup (GL (Fin m) K))

omit [Fintype K] in
/-- **A fixed tensor of weight `d` lives in the special blocks** (`tensor:su-cubic-cohomology`): if every
non-special product of blocks of weight `d` has no invariants after the prefix `τ`, a fixed tensor
of weight `d` is the sum of its components in the special products of blocks. -/
theorem fixed_weight_eq {V₁ V₂ V₃ D : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
    [Module K V₂] [AddCommGroup V₃] [Module K V₃] [AddCommGroup D] [Module K D]
    {ρ₁ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₁}
    {ρ₂ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₂}
    {ρ₃ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₃} {e₁ e₂ e₃}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} {N₁ N₂ N₃ : ℤ}
    (h₁ : IsBlock3 ρ₁ e₁ a₁ N₁ b₁) (h₂ : IsBlock3 ρ₂ e₂ a₂ N₂ b₂) (h₃ : IsBlock3 ρ₃ e₃ a₃ N₃ b₃)
    (τ : Representation K (⊤ : Subgroup (GL (Fin m) K)) D) (d : ℕ)
    (hH0 : ∀ β, wt3 β = d → ¬ SpecialB β → H0Zero (tp τ (tp (blkOf h₁ β.1).σ
      (tp (blkOf h₂ β.2.1).σ (blkOf h₃ β.2.2).σ))))
    (y : D ⊗[K] (V₁ ⊗[K] (V₂ ⊗[K] V₃))) (hy : ∀ g, tp τ (tp ρ₁ (tp ρ₂ ρ₃)) g y = y)
    (hyd : LinearMap.lTensor D (piW3 e₁ e₂ e₃ d) y = y) :
    y = ∑ β, if wt3 β = d ∧ SpecialB β then LinearMap.lTensor D (Qb3 e₁ e₂ e₃ β) y else 0 := by
  conv_lhs => rw [← hyd, lTensor_piW3_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases hw : wt3 β = d
  · by_cases hs : SpecialB β
    · rw [iteT hw, iteT ⟨hw, hs⟩]
    · rw [iteT hw, iteF (fun h => hs h.2)]
      have := lTensor_blk_zero τ (blkOf h₁ β.1) (blkOf h₂ β.2.1) (blkOf h₃ β.2.2)
        (hH0 β hw hs) y hy
      rwa [blkOf_bq, blkOf_bq, blkOf_bq] at this
  · rw [iteF hw, iteF (fun h => hw h.1)]

end Fixed

section PairV

variable {K G : Type} [Field K] [Group G] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₁]
  [FiniteDimensional K V₂] [FiniteDimensional K V₃] {L : Type} [Group L] (ψ : L →* G)

theorem tJV_eq_range {m : ℕ} {P W : Type} [AddCommGroup P] [Module K P] [AddCommGroup W]
    [Module K W] (Φ : P →ₗ[K] W) :
    tJV (m := m) (LinearMap.range Φ) = LinearMap.range (LinearMap.lTensor (Fin m → K) Φ) := by
  unfold tJV
  have : LinearMap.lTensor (Fin m → K) Φ =
      LinearMap.lTensor (Fin m → K) (LinearMap.range Φ).subtype ∘ₗ
        LinearMap.lTensor (Fin m → K) Φ.rangeRestrict := by
    rw [← LinearMap.lTensor_comp]
    rfl
  rw [this, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.2
    (LinearMap.lTensor_surjective _ (LinearMap.surjective_rangeRestrict Φ))

/-- **`H^1` of `W_a^*` with the pairing submodule** (`tensor:su-cubic-cohomology`): `J(T) ≅ ⊕ T_i ⊗ B_i`,
so `H^1(L, W_a^* ⊗ J(T)) = 0` once every `H^1(L, W_a^* ⊗ T_i) = 0`. -/
theorem pairing_pre_h1V {m : ℕ} (τ : Representation K L (Fin m → K))
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂)
    (ρ₃ : Representation K G V₃) (hinj : Function.Injective (pairingMap ρ₁ ρ₂ ρ₃))
    (h₁ : H1Zero (tp τ (ρ₁.comp ψ))) (h₂ : H1Zero (tp τ (ρ₂.comp ψ)))
    (h₃ : H1Zero (tp τ (ρ₃.comp ψ))) :
    H1QuotZero (tp τ ((cubeRep ρ₁ ρ₂ ρ₃).comp ψ)) (tJV (m := m) (pairingSub ρ₁ ρ₂ ρ₃)).toAddSubgroup
      ⊥ := by
  obtain ⟨d₁, d₂, d₃, Φ, hΦ, hrange, hequiv⟩ := pairing_param ρ₁ ρ₂ ρ₃ hinj
  let π := (piRep d₁ (ρ₁.comp ψ)).prod ((piRep d₂ (ρ₂.comp ψ)).prod (piRep d₃ (ρ₃.comp ψ)))
  have hJ : (tJV (m := m) (pairingSub ρ₁ ρ₂ ρ₃)).toAddSubgroup =
      (LinearMap.range (LinearMap.lTensor (Fin m → K) Φ)).toAddSubgroup := by
    rw [← hrange, tJV_eq_range]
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

end PairV

end GroupIso.W6CubH1
