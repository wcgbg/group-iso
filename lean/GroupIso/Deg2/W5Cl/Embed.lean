import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Matrices over an extension field as bilinear forms over the prime field

"For a defining-field-valued bilinear or Hermitian form, use its `F_p`-coordinates obtained from a
trace-dual basis; preserving these coordinates is equivalent to preserving the original form"
(`family:projected-equation-construction`). `tau_embed` is the form of this used by the fixed-shift solver: for a
finite extension `L/F` and `F`-linear identifications `P₁ : F^{d₁} ≅ L^a`, `P₂ : F^{d₂} ≅ L^b`, there
is an injective `F`-linear map `B : Mat(a × b, L) → Mat(d₁ × d₂, F)` with
`B(A₁ Y A₂ᵀ) = g₁ B(Y) g₂ᵀ` whenever `P_i ∘ g_i = A_i ∘ P_i`. It is built from a nonzero linear form
`τ : L → F` (the trace would do; any nonzero form does): `B(Y)_{kl} = τ(α₁(e_k) · Y α₂(e_l))`,
where `α_i` is dual to `P_i` for the pairing `(u, w) ↦ τ(u · w)`.
-/

namespace GroupIso.W5Cl

open Matrix

section TauEmbed

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

/-- The dot product with a fixed vector, as a linear form. -/
def dotForm {d : ℕ} : (Fin d → F) →ₗ[F] Module.Dual F (Fin d → F) where
  toFun ξ :=
    { toFun := fun v => ξ ⬝ᵥ v
      map_add' := fun v w => dotProduct_add _ _ _
      map_smul' := fun c v => by simp [dotProduct_smul] }
  map_add' ξ η := by ext v; simp [add_dotProduct]
  map_smul' c ξ := by ext v; simp [smul_dotProduct]

theorem dotForm_injective {d : ℕ} : Function.Injective (dotForm (F := F) (d := d)) := by
  intro ξ η h
  funext k
  have := LinearMap.congr_fun h (Pi.single k 1)
  simpa [dotForm] using this

/-- The pairing `v ↦ τ(u · P v)` defined by `u`. -/
def pairOf (τ : L →ₗ[F] F) {d a : ℕ} (P : (Fin d → F) ≃ₗ[F] (Fin a → L)) :
    (Fin a → L) →ₗ[F] Module.Dual F (Fin d → F) where
  toFun u :=
    { toFun := fun v => τ (u ⬝ᵥ P v)
      map_add' := fun v w => by rw [map_add, dotProduct_add, map_add]
      map_smul' := fun c v => by
        rw [map_smul, dotProduct_smul, map_smul]; rfl }
  map_add' u w := by ext v; simp [add_dotProduct]
  map_smul' c u := by ext v; simp [smul_dotProduct]

omit [FiniteDimensional F L] in
theorem eq_zero_of_tau {τ : L →ₗ[F] F} (hτ : τ 1 ≠ 0) {a : ℕ} {u : Fin a → L}
    (h : ∀ w : Fin a → L, τ (u ⬝ᵥ w) = 0) : u = 0 := by
  funext x
  by_contra hx
  apply hτ
  have := h (Pi.single x (u x)⁻¹)
  rwa [dotProduct_single, mul_inv_cancel₀ hx] at this

omit [FiniteDimensional F L] in
theorem pairOf_injective {τ : L →ₗ[F] F} (hτ : τ 1 ≠ 0) {d a : ℕ}
    (P : (Fin d → F) ≃ₗ[F] (Fin a → L)) : Function.Injective (pairOf τ P) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  refine eq_zero_of_tau hτ fun w => ?_
  have := LinearMap.congr_fun hu (P.symm w)
  simpa [pairOf] using this

theorem pairOf_bijective {τ : L →ₗ[F] F} (hτ : τ 1 ≠ 0) {d a : ℕ}
    (P : (Fin d → F) ≃ₗ[F] (Fin a → L)) : Function.Bijective (pairOf τ P) := by
  refine ⟨pairOf_injective hτ P, ?_⟩
  have hdim : Module.finrank F (Fin a → L) = Module.finrank F (Module.Dual F (Fin d → F)) := by
    rw [Subspace.dual_finrank_eq, ← P.finrank_eq]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
    (pairOf_injective hτ P)

theorem dotForm_bijective {d : ℕ} : Function.Bijective (dotForm (F := F) (d := d)) := by
  refine ⟨dotForm_injective, ?_⟩
  have hdim : Module.finrank F (Fin d → F) = Module.finrank F (Module.Dual F (Fin d → F)) := by
    rw [Subspace.dual_finrank_eq]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 dotForm_injective

/-- The dual map `α` of `P`: `τ(α ξ · P v) = ξ · v`. -/
noncomputable def alphaOf {τ : L →ₗ[F] F} (hτ : τ 1 ≠ 0) {d a : ℕ}
    (P : (Fin d → F) ≃ₗ[F] (Fin a → L)) : (Fin d → F) →ₗ[F] (Fin a → L) :=
  (LinearEquiv.ofBijective (pairOf τ P) (pairOf_bijective hτ P)).symm.toLinearMap ∘ₗ dotForm

theorem alphaOf_spec {τ : L →ₗ[F] F} (hτ : τ 1 ≠ 0) {d a : ℕ}
    (P : (Fin d → F) ≃ₗ[F] (Fin a → L)) (ξ v : Fin d → F) :
    τ (alphaOf hτ P ξ ⬝ᵥ P v) = ξ ⬝ᵥ v := by
  have := LinearEquiv.apply_symm_apply
    (LinearEquiv.ofBijective (pairOf τ P) (pairOf_bijective hτ P)) (dotForm ξ)
  exact LinearMap.congr_fun this v

theorem alphaOf_surjective {τ : L →ₗ[F] F} (hτ : τ 1 ≠ 0) {d a : ℕ}
    (P : (Fin d → F) ≃ₗ[F] (Fin a → L)) : Function.Surjective (alphaOf hτ P) := by
  intro u
  obtain ⟨ξ, hξ⟩ := dotForm_bijective.2
    ((LinearEquiv.ofBijective (pairOf τ P) (pairOf_bijective hτ P)) u)
  refine ⟨ξ, ?_⟩
  simp only [alphaOf, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hξ,
    LinearEquiv.symm_apply_apply]

theorem alphaOf_intertwine {τ : L →ₗ[F] F} (hτ : τ 1 ≠ 0) {d a : ℕ}
    (P : (Fin d → F) ≃ₗ[F] (Fin a → L)) {A : Matrix (Fin a) (Fin a) L}
    {g : Matrix (Fin d) (Fin d) F} (hP : ∀ v, P (g *ᵥ v) = A *ᵥ P v) (ξ : Fin d → F) :
    Aᵀ *ᵥ alphaOf hτ P ξ = alphaOf hτ P (gᵀ *ᵥ ξ) := by
  apply pairOf_injective hτ P
  refine LinearMap.ext fun v => ?_
  show τ ((Aᵀ *ᵥ alphaOf hτ P ξ) ⬝ᵥ P v) = τ (alphaOf hτ P (gᵀ *ᵥ ξ) ⬝ᵥ P v)
  rw [mulVec_transpose, ← dotProduct_mulVec, ← hP, alphaOf_spec, alphaOf_spec,
    dotProduct_mulVec, mulVec_transpose]

/-- The bilinear form `(ξ, η) ↦ τ(α₁ ξ · Y α₂ η)`. -/
def betaOf (τ : L →ₗ[F] F) {a b d₁ d₂ : ℕ} (α₁ : (Fin d₁ → F) →ₗ[F] (Fin a → L))
    (α₂ : (Fin d₂ → F) →ₗ[F] (Fin b → L)) (Y : Matrix (Fin a) (Fin b) L) :
    (Fin d₁ → F) →ₗ[F] (Fin d₂ → F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun ξ η => τ (α₁ ξ ⬝ᵥ (Y *ᵥ α₂ η)))
    (fun ξ ξ' η => by simp [add_dotProduct])
    (fun c ξ η => by simp [smul_dotProduct])
    (fun ξ η η' => by simp [mulVec_add, dotProduct_add])
    (fun c ξ η => by simp [mulVec_smul, dotProduct_smul])

/-- **Matrices over `L` as bilinear forms over `F`** (`family:projected-equation-construction`): an injective
`F`-linear `B : Mat(a × b, L) → Mat(d₁ × d₂, F)` with `B(A₁ Y A₂ᵀ) = g₁ B(Y) g₂ᵀ` whenever
`P_i ∘ g_i = A_i ∘ P_i`. -/
theorem tau_embed {a b d₁ d₂ : ℕ} (P₁ : (Fin d₁ → F) ≃ₗ[F] (Fin a → L))
    (P₂ : (Fin d₂ → F) ≃ₗ[F] (Fin b → L)) :
    ∃ B : Matrix (Fin a) (Fin b) L →ₗ[F] Matrix (Fin d₁) (Fin d₂) F, Function.Injective B ∧
      ∀ (A₁ : Matrix (Fin a) (Fin a) L) (A₂ : Matrix (Fin b) (Fin b) L)
        (g₁ : Matrix (Fin d₁) (Fin d₁) F) (g₂ : Matrix (Fin d₂) (Fin d₂) F),
        (∀ v, P₁ (g₁ *ᵥ v) = A₁ *ᵥ P₁ v) → (∀ v, P₂ (g₂ *ᵥ v) = A₂ *ᵥ P₂ v) →
        ∀ Y, B (A₁ * Y * A₂ᵀ) = g₁ * B Y * g₂ᵀ := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Module.Dual F L, τ 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff F (1 : L)).1 h)
  let Bl : Matrix (Fin a) (Fin b) L →ₗ[F] ((Fin d₁ → F) →ₗ[F] (Fin d₂ → F) →ₗ[F] F) :=
    { toFun := betaOf τ (alphaOf hτ P₁) (alphaOf hτ P₂)
      map_add' := fun Y Z => by
        ext ξ η
        simp [betaOf, add_mulVec, dotProduct_add]
      map_smul' := fun c Y => by
        ext ξ η
        simp [betaOf, smul_mulVec, dotProduct_smul] }
  refine ⟨(LinearMap.toMatrix₂' F).toLinearMap ∘ₗ Bl, ?_, ?_⟩
  · intro Y Z hYZ
    rw [← sub_eq_zero]
    have h0 : Bl (Y - Z) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.toMatrix₂' F).injective hYZ
    have hw : ∀ w : Fin b → L, (Y - Z) *ᵥ w = 0 := by
      intro w
      refine eq_zero_of_tau hτ fun u => ?_
      obtain ⟨ξ, rfl⟩ := alphaOf_surjective hτ P₁ u
      obtain ⟨η, rfl⟩ := alphaOf_surjective hτ P₂ w
      have := LinearMap.congr_fun₂ h0 ξ η
      simpa [Bl, betaOf, dotProduct_comm] using this
    ext x y
    have := congrFun (hw (Pi.single y 1)) x
    simpa [mulVec_single] using this
  · intro A₁ A₂ g₁ g₂ h₁ h₂ Y
    have hb : Bl (A₁ * Y * A₂ᵀ) = (Bl Y).compl₁₂ (toLin' g₁ᵀ) (toLin' g₂ᵀ) := by
      refine LinearMap.ext₂ fun ξ η => ?_
      simp only [Bl, LinearMap.coe_mk, AddHom.coe_mk, betaOf, LinearMap.mk₂_apply,
        LinearMap.compl₁₂_apply, toLin'_apply]
      rw [← alphaOf_intertwine hτ P₁ h₁, ← alphaOf_intertwine hτ P₂ h₂, ← mulVec_mulVec,
        ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, mulVec_transpose]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hb,
      LinearMap.toMatrix₂'_compl₁₂, LinearMap.toMatrix'_toLin', transpose_transpose]

end TauEmbed

end GroupIso.W5Cl
