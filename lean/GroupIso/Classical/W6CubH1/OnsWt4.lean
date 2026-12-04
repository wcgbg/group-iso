import GroupIso.Classical.W6CubH1.OnsClass

/-!
# The quotient radical of the nonsplit orthogonal parabolic: the leading weights
(wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab_nonsplit` (`tensor:omega-cubic-cohomology`), namespace
`GroupIso.W6CubH1`. Let `f : Mat_{m×2}(K) → T` be the weight-`d` part of a radical cocycle on the
quotient parameters, additive and Levi-equivariant modulo `J` (`X ↦ A X T⁻¹`):

* `pairing_pre_h1R`: `H^1(L, D ⊗ J(T)) = 0` from the factors (`J(T) ≅ ⊕ T_i ⊗ B_i`), for
  `D = K^m ⊗ K^k`;
* `quo_nomap_ons`: if no special product of blocks has weight `d`, `f` takes values in `J`
  ("A first nonzero weight is an `L`-equivariant map `W_a → Q_d` ... Hence it lifts uniquely to
  `T_d`. The only possible maps into `T_d` have one matching `A` factor and two `Z` factors, in
  weight four", `tensor:omega-cubic-cohomology`);
* `quo_wt4_ons`: in weight four, `f(X) ≡ X_1(b_1) + X_2(b_2) + X_3(b_3)` modulo `J`, with `b_1`
  fixed by `S` (`tensor:omega-cubic-cohomology`).

All proved; no cited axiom (the inputs of `tensor:gl-cohomology` are hypotheses).
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

section PairR

variable {K G : Type} [Field K] [Group G] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₁]
  [FiniteDimensional K V₂] [FiniteDimensional K V₃] {L : Type} [Group L] (ψ : L →* G)

theorem tJR_eq_range {m k : ℕ} {P W : Type} [AddCommGroup P] [Module K P] [AddCommGroup W]
    [Module K W] (Φ : P →ₗ[K] W) :
    tJR m k (LinearMap.range Φ) =
      LinearMap.range (LinearMap.lTensor ((Fin m → K) ⊗[K] (Fin k → K)) Φ) := by
  unfold tJR
  have : LinearMap.lTensor ((Fin m → K) ⊗[K] (Fin k → K)) Φ =
      LinearMap.lTensor ((Fin m → K) ⊗[K] (Fin k → K)) (LinearMap.range Φ).subtype ∘ₗ
        LinearMap.lTensor ((Fin m → K) ⊗[K] (Fin k → K)) Φ.rangeRestrict := by
    rw [← LinearMap.lTensor_comp]
    rfl
  rw [this, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.2
    (LinearMap.lTensor_surjective _ (LinearMap.surjective_rangeRestrict Φ))

/-- **`H^1` of `D ⊗ J(T)`** (`tensor:omega-cubic-cohomology`): `J(T) ≅ ⊕ T_i ⊗ B_i`, so
`H^1(L, D ⊗ J(T)) = 0` once every `H^1(L, D ⊗ T_i) = 0`. -/
theorem pairing_pre_h1R {m k : ℕ} (τ : Representation K L ((Fin m → K) ⊗[K] (Fin k → K)))
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂)
    (ρ₃ : Representation K G V₃) (hinj : Function.Injective (pairingMap ρ₁ ρ₂ ρ₃))
    (h₁ : H1Zero (tp τ (ρ₁.comp ψ))) (h₂ : H1Zero (tp τ (ρ₂.comp ψ)))
    (h₃ : H1Zero (tp τ (ρ₃.comp ψ))) :
    H1QuotZero (tp τ ((cubeRep ρ₁ ρ₂ ρ₃).comp ψ))
      (tJR m k (pairingSub ρ₁ ρ₂ ρ₃)).toAddSubgroup ⊥ := by
  obtain ⟨d₁, d₂, d₃, Φ, hΦ, hrange, hequiv⟩ := pairing_param ρ₁ ρ₂ ρ₃ hinj
  let π := (piRep d₁ (ρ₁.comp ψ)).prod ((piRep d₂ (ρ₂.comp ψ)).prod (piRep d₃ (ρ₃.comp ψ)))
  rw [← hrange, tJR_eq_range]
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

end PairR

section Quo

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ} {L₀ : Subgroup (GL (Fin m) K)}
  {S : Type} [CommGroup S] {ν : S →* GL (Fin 2) K} {s₀ : S}
  {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃]
  {ρ₁ : Representation K (L₀ × S) V₁} {ρ₂ : Representation K (L₀ × S) V₂}
  {ρ₃ : Representation K (L₀ × S) V₃} {e₁ : V₁ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K))}
  {e₂ : V₂ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K))}
  {e₃ : V₃ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K))} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}

omit [Fintype K] in
/-- The weight projections commute with the Levi. -/
theorem piW3_comm_Z (h₁ : IsBlockZ L₀ ν ρ₁ e₁ a₁ b₁) (h₂ : IsBlockZ L₀ ν ρ₂ e₂ a₂ b₂)
    (h₃ : IsBlockZ L₀ ν ρ₃ e₃ a₃ b₃) (d : ℕ) (g : L₀ × S) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    piW3 e₁ e₂ e₃ d (tp ρ₁ (tp ρ₂ ρ₃) g w) = tp ρ₁ (tp ρ₂ ρ₃) g (piW3 e₁ e₂ e₃ d w) :=
  piW3_comm e₁ e₂ e₃ (ρ₁ g) (ρ₂ g) (ρ₃ g) (bq3_comm_Z h₁ g) (bq3_comm_Z h₂ g)
    (bq3_comm_Z h₃ g) d w

variable (hν : ∀ s : ℕ × Bool,
    Function.Bijective (basic 2 ν s s₀ - (1 : (Fin 2 → K) →ₗ[K] (Fin 2 → K))))
  (hm : 12 ≤ m) (hSL : slG K m ≤ L₀) (hGL : GLInputs L₀)
  (h₁ : IsBlockZ L₀ ν ρ₁ e₁ a₁ b₁) (h₂ : IsBlockZ L₀ ν ρ₂ e₂ a₂ b₂)
  (h₃ : IsBlockZ L₀ ν ρ₃ e₃ a₃ b₃) (J : Submodule K (V₁ ⊗[K] (V₂ ⊗[K] V₃)))
  (hJ : ∀ g, ∀ x ∈ J, tp ρ₁ (tp ρ₂ ρ₃) g x ∈ J)
  (h1 : ∀ a, H1QuotZero (tp (parQ L₀ ν a) (tp ρ₁ (tp ρ₂ ρ₃))) (tJR m 2 J).toAddSubgroup ⊥)

include hν hm hSL hGL h₁ h₂ h₃ hJ h1 in
/-- **No maps from the quotient radical parameters outside weight four** (`tensor:omega-cubic-cohomology`). -/
theorem quo_nomap_ons (d : ℕ) (hπJ : ∀ x ∈ J, piW3 e₁ e₂ e₃ d x ∈ J)
    (hd : ∀ β, wt3 β = d → ¬ SpecialB β)
    (f : Matrix (Fin m) (Fin 2) K → V₁ ⊗[K] (V₂ ⊗[K] V₃))
    (hπf : ∀ X, piW3 e₁ e₂ e₃ d (f X) = f X) (hadd : ∀ X Y, f (X + Y) - (f X + f Y) ∈ J)
    (heq : ∀ g X, f ((φA L₀ S g : Matrix (Fin m) (Fin m) K) * X * (tw 0 (κQ L₀ ν g))ᵀ) -
      tp ρ₁ (tp ρ₂ ρ₃) g (f X) ∈ J) :
    ∀ X, f X ∈ J := by
  obtain ⟨y, hyfix, hyπ, hy⟩ := add_rect_lift (tp ρ₁ (tp ρ₂ ρ₃)) J hJ (piW3 e₁ e₂ e₃ d)
    (fun g w => piW3_comm_Z h₁ h₂ h₃ d g w) hπJ (fun w => by rw [piW3_mul, iteT rfl])
    (φA L₀ S) (κQ L₀ ν) 0 (fun a => by rw [parQ_eq]; exact h1 a) f hπf hadd heq
  have hy0 : ∀ a, y a = 0 := by
    intro a
    have hfix' : ∀ g, tp (parQ L₀ ν a) (tp ρ₁ (tp ρ₂ ρ₃)) g (y a) = y a := by
      rw [← parQ_eq]; exact hyfix a
    have := fixed_weight_eqZ h₁ h₂ h₃ (parQ L₀ ν a) d
      (fun β _ hs => quo_h0_ons hν hm hSL hGL a h₁ h₂ h₃ β hs) (y a) hfix' (hyπ a)
    rw [this]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [iteF (fun h => hd β h.1 h.2)]
  intro X
  have := hy X
  simpa [hy0, coordMapR_zero] using this

include hν hm hSL hGL h₁ h₂ h₃ hJ h1 in
/-- **The weight-four values on the quotient radical** (`tensor:omega-cubic-cohomology`). -/
theorem quo_wt4_ons (hπJ : ∀ x ∈ J, piW3 e₁ e₂ e₃ 4 x ∈ J)
    (f : Matrix (Fin m) (Fin 2) K → V₁ ⊗[K] (V₂ ⊗[K] V₃))
    (hπf : ∀ X, piW3 e₁ e₂ e₃ 4 (f X) = f X) (hadd : ∀ X Y, f (X + Y) - (f X + f Y) ∈ J)
    (heq : ∀ g X, f ((φA L₀ S g : Matrix (Fin m) (Fin m) K) * X * (tw 0 (κQ L₀ ν g))ᵀ) -
      tp ρ₁ (tp ρ₂ ρ₃) g (f X) ∈ J) :
    ∃ c₁ c₂ c₃ : Cf K, (∀ s, sactC (tw a₁ (ν s)) (tw a₂ (ν s)) (tw a₃ (ν s)) c₁ = c₁) ∧
      ∀ X, f X - (ιZ₁ e₁ e₂ e₃ (mtw a₁ X) c₁ + ιZ₂ e₁ e₂ e₃ (mtw a₂ X) c₂ +
        ιZ₃ e₁ e₂ e₃ (mtw a₃ X) c₃) ∈ J := by
  classical
  obtain ⟨y, hyfix, hyπ, hy⟩ := add_rect_lift (tp ρ₁ (tp ρ₂ ρ₃)) J hJ (piW3 e₁ e₂ e₃ 4)
    (fun g w => piW3_comm_Z h₁ h₂ h₃ 4 g w) hπJ (fun w => by rw [piW3_mul, iteT rfl])
    (φA L₀ S) (κQ L₀ ν) 0 (fun a => by rw [parQ_eq]; exact h1 a) f hπf hadd heq
  -- each fixed tensor lives in the special blocks
  have hsplit : ∀ a Y, coordMapR (y a) Y = Qb3 e₁ e₂ e₃ (2, 1, 1) (coordMapR (y a) Y) +
      Qb3 e₁ e₂ e₃ (1, 2, 1) (coordMapR (y a) Y) + Qb3 e₁ e₂ e₃ (1, 1, 2) (coordMapR (y a) Y) := by
    intro a Y
    have hfix' : ∀ g, tp (parQ L₀ ν a) (tp ρ₁ (tp ρ₂ ρ₃)) g (y a) = y a := by
      rw [← parQ_eq]; exact hyfix a
    have hya := fixed_weight_eqZ h₁ h₂ h₃ (parQ L₀ ν a) 4
      (fun β _ hs => quo_h0_ons hν hm hSL hGL a h₁ h₂ h₃ β hs) (y a) hfix' (hyπ a)
    rw [sum_special] at hya
    conv_lhs => rw [hya]
    rw [coordMapR_add, coordMapR_add, coordMapR_lTensor, coordMapR_lTensor, coordMapR_lTensor]
  have hs₁ := fun a => schur₁ h₁ h₂ h₃ a (y a) (hyfix a) (by omega) hSL
  have hs₂ := fun a => schur₂ h₁ h₂ h₃ a (y a) (hyfix a) (by omega) hSL
  have hs₃ := fun a => schur₃ h₁ h₂ h₃ a (y a) (hyfix a) (by omega) hSL
  choose μ₁ hμ₁ hf₁ using hs₁
  choose μ₂ hμ₂ hf₂ using hs₂
  choose μ₃ hμ₃ hf₃ using hs₃
  set e := Nat.log 2 (Fintype.card K)
  refine ⟨∑ a ∈ Finset.range e, μ₁ a, ∑ a ∈ Finset.range e, μ₂ a, ∑ a ∈ Finset.range e, μ₃ a,
    fun s => ?_, fun X => ?_⟩
  · have hinv : ∀ a, sactC (tw a₁ (ν s)) (tw a₂ (ν s)) (tw a₃ (ν s)) (μ₁ a) = μ₁ a :=
      fun a => inv₁ h₁ h₂ h₃ a (y a) (hyfix a) (by omega) (μ₁ a) (hμ₁ a) (hf₁ a) s
    induction (Finset.range e) using Finset.induction_on with
    | empty => simp [sactC_zero]
    | insert x t hx ih => rw [Finset.sum_insert hx, sactC_add, hinv, ih]
  · have hsum : ∀ (t : Finset ℕ) (X : Matrix (Fin m) (Fin 2) K),
        ∑ a ∈ t, coordMapR (y a) (mtw a X) =
          ιZ₁ e₁ e₂ e₃ (mtw a₁ X) (∑ a ∈ t, μ₁ a) + ιZ₂ e₁ e₂ e₃ (mtw a₂ X) (∑ a ∈ t, μ₂ a) +
            ιZ₃ e₁ e₂ e₃ (mtw a₃ X) (∑ a ∈ t, μ₃ a) := by
      intro t X
      induction t using Finset.induction_on with
      | empty => simp [ιZ₁_zero, ιZ₂_zero, ιZ₃_zero]
      | insert x t hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx,
          Finset.sum_insert hx, ih, ιZ₁_add, ιZ₂_add, ιZ₃_add, hsplit x,
          form₁ x (y x) (μ₁ x) (hμ₁ x) (hf₁ x),
          form₂ x (y x) (μ₂ x) (hμ₂ x) (hf₂ x),
          form₃ x (y x) (μ₃ x) (hμ₃ x) (hf₃ x)]
        abel
    rw [← hsum]
    exact hy X

end Quo

end GroupIso.W6CubH1
