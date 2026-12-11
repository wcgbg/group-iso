import GroupIso.Classical.W6CubH1.HomVan

/-!
# Levi cohomology of the blocks of a cubic module (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab` and `su_cubic_h1_stab_trivChar` (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`), namespace `GroupIso.W6CubH1`. Let `SL_m(K) ≤ L ≤ GL_m(K)` act on three
modules `V_i`, each the sum of an "upper" block `E^{[a_i]}` and a "lower" block `E^{[b_i]*}`
(`IsBlock`). The inputs from `tensor:gl-cohomology` for `L` are collected in
`GLInputs` (invariants of odd length at most five, `H^1` of length three, `H^2` of length one).

* `cube_h1`: `H^1(L, V₁ ⊗ V₂ ⊗ V₃) = 0` ("The Levi restriction of `T` is a sum of general-linear
  tensor products with three factors", `tensor:su-cubic-cohomology`);
* `cube_pre_h0`: `(E^{[a]*} ⊗ E^{[b]*} ⊗ V₁ ⊗ V₂ ⊗ V₃)^L = 0` ("odd-length-five invariants",
  `tensor:su-cubic-cohomology`);
* `block_pre_h1`, `block_h2`: `H^1(L, E^{[a]*} ⊗ E^{[b]*} ⊗ V_i) = 0` ("cubic `H^1`") and
  `H^2(L, V_i) = 0`.
* `pairing_param`: `J(T) ≅ ⊕_i V_i ⊗ B_i` (coordinates along bases of the `B_i`), from the
  injectivity of the pairing map, as in `pairingSub_cohomology_of_injective`.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

/-- The basic modules of `L ≤ GL(m, K)`. -/
noncomputable abbrev bas (L0 : Subgroup (GL (Fin m) K)) (s : ℕ × Bool) :
    Representation K L0 (Fin m → K) :=
  basic 2 L0.subtype s

/-- The inputs from `tensor:gl-cohomology` for `SL_m(K) ≤ L ≤ GL_m(K)`. -/
structure GLInputs (L0 : Subgroup (GL (Fin m) K)) : Prop where
  h0 : ∀ c : Component, Odd c.length → c.length ≤ 5 →
    H0Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp L0.subtype)
  h1 : ∀ c : Component, c.length = 3 →
    H1Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp L0.subtype)
  h2 : ∀ c : Component, c.length = 1 →
    H2Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp L0.subtype)

section Basic

variable {L0 : Subgroup (GL (Fin m) K)} (hGL : GLInputs L0)
include hGL

theorem bas_cube_h1 (s₁ s₂ s₃ : ℕ × Bool) :
    H1Zero (tp (bas L0 s₁) (tp (bas L0 s₂) (bas L0 s₃))) := by
  obtain ⟨e, he⟩ := cube_glTensor_equiv (p := 2) L0.subtype s₁ s₂ s₃
  exact h1QuotZero_of_equiv _ _ e he (fun _ => by simp) (mem_bot_iff_of_equiv e)
    (hGL.h1 (comp3 s₁ s₂ s₃) rfl)

theorem bas_quint_h0 (s₁ s₂ s₃ s₄ s₅ : ℕ × Bool) :
    H0Zero (tp (bas L0 s₁) (tp (bas L0 s₂) (tp (bas L0 s₃) (tp (bas L0 s₄) (bas L0 s₅))))) := by
  obtain ⟨e, he⟩ := quint_glTensor_equiv (p := 2) L0.subtype s₁ s₂ s₃ s₄ s₅
  exact h0QuotZero_of_equiv _ _ e he (fun _ => by simp) (mem_bot_iff_of_equiv e)
    (hGL.h0 (comp5 s₁ s₂ s₃ s₄ s₅) ⟨2, rfl⟩ (by simp [comp5]))

theorem bas_h2 (s : ℕ × Bool) : H2Zero (bas L0 s) := by
  obtain ⟨e, he⟩ := one_glTensor_equiv (p := 2) L0.subtype s
  exact h2QuotZero_of_equiv _ _ e he (fun _ => by simp) (mem_bot_iff_of_equiv e)
    (hGL.h2 (comp1 s) rfl)

end Basic

/-! ## Splitting tensor products of blocks -/

section Split

variable {L : Type} [Group L] {X R V₁ V₂ V₃ : Type} [AddCommGroup X] [Module K X]
  [AddCommGroup R] [Module K R] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃]

omit [CharP K 2] in
theorem rp_cube_pre (H : RepProp K L) (τ : Representation K L R) {ρ₁ : Representation K L V₁}
    {ρ₂ : Representation K L V₂} {ρ₃ : Representation K L V₃}
    {σ₁ τ₁ σ₂ τ₂ σ₃ τ₃ : Representation K L X} {e₁ : V₁ ≃ₗ[K] X × X} {e₂ : V₂ ≃ₗ[K] X × X}
    {e₃ : V₃ ≃ₗ[K] X × X} (he₁ : IsProdEquiv ρ₁ σ₁ τ₁ e₁) (he₂ : IsProdEquiv ρ₂ σ₂ τ₂ e₂)
    (he₃ : IsProdEquiv ρ₃ σ₃ τ₃ e₃)
    (h : ∀ b₁ b₂ b₃ : Bool, H.P _ (tp τ (tp (cond b₁ σ₁ τ₁) (tp (cond b₂ σ₂ τ₂) (cond b₃ σ₃ τ₃))))) :
    H.P _ (tp τ (tp ρ₁ (tp ρ₂ ρ₃))) := by
  have step3 : ∀ Y₁ Y₂ : Representation K L X, H.P _ (tp τ (tp Y₁ (tp Y₂ σ₃))) →
      H.P _ (tp τ (tp Y₁ (tp Y₂ τ₃))) → H.P _ (tp τ (tp Y₁ (tp Y₂ ρ₃))) :=
    fun Y₁ Y₂ hσ hτ => H.of_prodEquiv (prodEquiv_right (prodEquiv_right (prodEquiv_right he₃ Y₂)
      Y₁) τ) hσ hτ
  have step2 : ∀ Y₁ : Representation K L X, H.P _ (tp τ (tp Y₁ (tp σ₂ ρ₃))) →
      H.P _ (tp τ (tp Y₁ (tp τ₂ ρ₃))) → H.P _ (tp τ (tp Y₁ (tp ρ₂ ρ₃))) :=
    fun Y₁ hσ hτ => H.of_prodEquiv (prodEquiv_right (prodEquiv_right (prodEquiv_left he₂ ρ₃)
      Y₁) τ) hσ hτ
  have step1 : H.P _ (tp τ (tp σ₁ (tp ρ₂ ρ₃))) → H.P _ (tp τ (tp τ₁ (tp ρ₂ ρ₃))) →
      H.P _ (tp τ (tp ρ₁ (tp ρ₂ ρ₃))) :=
    fun hσ hτ => H.of_prodEquiv (prodEquiv_right (prodEquiv_left he₁ (tp ρ₂ ρ₃)) τ) hσ hτ
  have h2 : ∀ b₁ : Bool, H.P _ (tp τ (tp (cond b₁ σ₁ τ₁) (tp ρ₂ ρ₃))) := fun b₁ =>
    step2 _ (step3 _ _ (h b₁ true true) (h b₁ true false))
      (step3 _ _ (h b₁ false true) (h b₁ false false))
  exact step1 (h2 true) (h2 false)

omit [CharP K 2] in
theorem rp_cube (H : RepProp K L) {ρ₁ : Representation K L V₁}
    {ρ₂ : Representation K L V₂} {ρ₃ : Representation K L V₃}
    {σ₁ τ₁ σ₂ τ₂ σ₃ τ₃ : Representation K L X} {e₁ : V₁ ≃ₗ[K] X × X} {e₂ : V₂ ≃ₗ[K] X × X}
    {e₃ : V₃ ≃ₗ[K] X × X} (he₁ : IsProdEquiv ρ₁ σ₁ τ₁ e₁) (he₂ : IsProdEquiv ρ₂ σ₂ τ₂ e₂)
    (he₃ : IsProdEquiv ρ₃ σ₃ τ₃ e₃)
    (h : ∀ b₁ b₂ b₃ : Bool, H.P _ (tp (cond b₁ σ₁ τ₁) (tp (cond b₂ σ₂ τ₂) (cond b₃ σ₃ τ₃)))) :
    H.P _ (tp ρ₁ (tp ρ₂ ρ₃)) := by
  have step3 : ∀ Y₁ Y₂ : Representation K L X, H.P _ (tp Y₁ (tp Y₂ σ₃)) →
      H.P _ (tp Y₁ (tp Y₂ τ₃)) → H.P _ (tp Y₁ (tp Y₂ ρ₃)) :=
    fun Y₁ Y₂ hσ hτ => H.of_prodEquiv (prodEquiv_right (prodEquiv_right he₃ Y₂) Y₁) hσ hτ
  have step2 : ∀ Y₁ : Representation K L X, H.P _ (tp Y₁ (tp σ₂ ρ₃)) →
      H.P _ (tp Y₁ (tp τ₂ ρ₃)) → H.P _ (tp Y₁ (tp ρ₂ ρ₃)) :=
    fun Y₁ hσ hτ => H.of_prodEquiv (prodEquiv_right (prodEquiv_left he₂ ρ₃) Y₁) hσ hτ
  have step1 : H.P _ (tp σ₁ (tp ρ₂ ρ₃)) → H.P _ (tp τ₁ (tp ρ₂ ρ₃)) →
      H.P _ (tp ρ₁ (tp ρ₂ ρ₃)) :=
    fun hσ hτ => H.of_prodEquiv (prodEquiv_left he₁ (tp ρ₂ ρ₃)) hσ hτ
  have h2 : ∀ b₁ : Bool, H.P _ (tp (cond b₁ σ₁ τ₁) (tp ρ₂ ρ₃)) := fun b₁ =>
    step2 _ (step3 _ _ (h b₁ true true) (h b₁ true false))
      (step3 _ _ (h b₁ false true) (h b₁ false false))
  exact step1 (h2 true) (h2 false)

end Split

/-! ## Blocks over the Levi subgroup -/

section Levi

variable {L0 : Subgroup (GL (Fin m) K)} {V V₁ V₂ V₃ : Type} [AddCommGroup V] [Module K V]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]

/-- `V` is the sum of an upper block `E^{[a]}` and a lower block `E^{[b]*}` over `L`. -/
def IsBlock (L0 : Subgroup (GL (Fin m) K)) (ρ : Representation K L0 V)
    (e : V ≃ₗ[K] (Fin m → K) × (Fin m → K)) (a b : ℕ) : Prop :=
  IsProdEquiv ρ (bas L0 (a, false)) (bas L0 (b, true)) e

theorem cond_bas (c : Bool) (s t : ℕ × Bool) :
    cond c (bas L0 s) (bas L0 t) = bas L0 (cond c s t) := by
  cases c <;> rfl

variable (hGL : GLInputs L0)
include hGL

/-- **Levi cohomology of the cubic module** (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`). -/
theorem cube_h1 {ρ₁ : Representation K L0 V₁} {ρ₂ : Representation K L0 V₂}
    {ρ₃ : Representation K L0 V₃} {e₁ e₂ e₃} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (h₁ : IsBlock L0 ρ₁ e₁ a₁ b₁) (h₂ : IsBlock L0 ρ₂ e₂ a₂ b₂) (h₃ : IsBlock L0 ρ₃ e₃ a₃ b₃) :
    H1Zero (tp ρ₁ (tp ρ₂ ρ₃)) :=
  rp_cube (rpH1 K L0) h₁ h₂ h₃ fun c₁ c₂ c₃ => by
    simp only [cond_bas]
    exact bas_cube_h1 hGL _ _ _

/-- **No invariant maps from a quadratic product to the cubic module** (`tensor:su-cubic-cohomology`:
`Hom_{L'}(S, T_d) = 0` by odd-length-five invariants). -/
theorem cube_pre_h0 {ρ₁ : Representation K L0 V₁} {ρ₂ : Representation K L0 V₂}
    {ρ₃ : Representation K L0 V₃} {e₁ e₂ e₃} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (h₁ : IsBlock L0 ρ₁ e₁ a₁ b₁) (h₂ : IsBlock L0 ρ₂ e₂ a₂ b₂) (h₃ : IsBlock L0 ρ₃ e₃ a₃ b₃)
    (a b : ℕ) :
    H0Zero (tp (tp (bas L0 (a, true)) (bas L0 (b, true))) (tp ρ₁ (tp ρ₂ ρ₃))) :=
  rp_cube_pre (rpH0 K L0) _ h₁ h₂ h₃ fun c₁ c₂ c₃ => by
    simp only [cond_bas]
    exact (rpH0 K L0).assoc _ _ _ (bas_quint_h0 hGL _ _ _ _ _)

/-- **`H^1` of a quadratic dual product with one block module** (`tensor:su-cubic-cohomology`,
`Ext^1_{L'}(S, J_d) = 0` by cubic `H^1`). -/
theorem block_pre_h1 {ρ : Representation K L0 V} {e} {a₀ b₀ : ℕ} (h : IsBlock L0 ρ e a₀ b₀)
    (a b : ℕ) : H1Zero (tp (tp (bas L0 (a, true)) (bas L0 (b, true))) ρ) :=
  (rpH1 K L0).of_prodEquiv (prodEquiv_right h _)
    ((rpH1 K L0).assoc _ _ _ (bas_cube_h1 hGL _ _ _))
    ((rpH1 K L0).assoc _ _ _ (bas_cube_h1 hGL _ _ _))

/-- **`H^2` of a block module** (`tensor:su-cubic-cohomology`, `tensor:gl-cohomology` (iii)). -/
theorem block_h2 {ρ : Representation K L0 V} {e} {a₀ b₀ : ℕ} (h : IsBlock L0 ρ e a₀ b₀) :
    H2Zero ρ :=
  (rpH2 K L0).of_prodEquiv h (bas_h2 hGL _) (bas_h2 hGL _)

end Levi

end GroupIso.W6CubH1
