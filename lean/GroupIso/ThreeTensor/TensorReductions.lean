import GroupIso.ThreeTensor.Basic
import GroupIso.ThreeTensor.ZeroBlock
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The tensor reductions (Steps T0–T4): mathematical cores

Appendix "Tensor reductions" (`app:tensor`) for ordinary comparisons `ρ_h(T) = T'` on
`Z = Hom(A₁ ⊗ A₂ ⊗ A₃, M)`; in the recursion `M = F_p` with trivial action.

* `tensor:ordinary-contraction`: `tensor_ordinary_contraction`, contraction
  ranks are invariant, `rank 𝒞_{hv}(ρ_h F) = rank 𝒞_v(F)`; hence the rank test of Step T1 has the
  same answer on isomorphic tensors. The covariance `𝒞_{h₁v}(ρ_h T) = h₃^{-T} 𝒞_v(T) h₂⁻¹` of
  `tensor:ordinary-contraction` is `contr_smul`.
* `tensor:ordinary-kernel-reduction`: `tensor_ordinary_kernel_reduction`, a
  solution covariant up to an injective map on the values sends `ker λ_T` onto `ker λ_{T'}`.
* `tensor:zero-block-reduction`: `tensor_zero_block_reduction`, the canonical
  pair `(X, E)` of the contraction space is covariant and gives a nonzero proper subspace of
  `A₂` or `A₃^*`, whose stabilizer is proper.

## Internal steps

`tensor:ordinary-tuples` and `tensor:ordinary-field-maps` concern the tests,
branch lists and costs of Steps T2–T3; they are internal proof steps of `tensor:three-tensor`.
The algebraic statements behind Step T2 are in `GroupIso.ThreeTensor.Algebras`.
-/

namespace GroupIso.ThreeTensor

open GroupIso Module

variable {k : Type*} [Field k] {A₁ A₂ A₃ M : Type*} [AddCommGroup A₁] [Module k A₁]
  [AddCommGroup A₂] [Module k A₂] [AddCommGroup A₃] [Module k A₃] [AddCommGroup M] [Module k M]

section Contraction

variable {G : Type*} [Group G]

/-- The rank of the contraction `𝒞_v(F) : A₂ → Hom(A₃, M)`, `b ↦ F(v, b, -)`
(`tensor:T1`, `tensor:tensor-details`). -/
noncomputable def contrRank (F : Tri k A₁ A₂ A₃ M) (v : A₁) : ℕ :=
  Module.finrank k (LinearMap.range (F v))

variable (ρ₁ : Representation k G A₁) (ρ₂ : Representation k G A₂)
  (ρ₃ : Representation k G A₃) (ρM : Representation k G M)

theorem contrRank_smul (h : G) (F : Tri k A₁ A₂ A₃ M) (v : A₁) :
    contrRank (triRep ρ₁ ρ₂ ρ₃ ρM h F) (ρ₁ h v) = contrRank F v := by
  let Ψ : (A₃ →ₗ[k] M) ≃ₗ[k] (A₃ →ₗ[k] M) := (repEquiv ρ₃ h).arrowCongr (repEquiv ρM h)
  have e : triRep ρ₁ ρ₂ ρ₃ ρM h F (ρ₁ h v) = (Ψ : _ →ₗ[k] _) ∘ₗ F v ∘ₗ ρ₂ h⁻¹ := by
    ext b c
    simp [Ψ, repEquiv, LinearEquiv.arrowCongr_apply]
  have hsurj : LinearMap.range (ρ₂ h⁻¹) = ⊤ :=
    LinearMap.range_eq_top.2 fun b => ⟨ρ₂ h b, rep_inv_apply_self ρ₂ h b⟩
  unfold contrRank
  rw [e, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ hsurj,
    LinearEquiv.finrank_map_eq]

/-- **`tensor:ordinary-contraction`**, mathematical core. Contraction ranks are
invariant: `rank 𝒞_{h v}(ρ_h F) = rank 𝒞_v(F)` (stated for a general value module `M`; the
recursion has `M = F_p`). Consequently, if `ρ_h(T) = T'` then `T` has a contraction of rank at
least `r` exactly when `T'` does; so if exactly one of them has one, the transporter is empty.
The number of candidate cosets, the loss `ν(E_K) ≤ ν(E) - r` (from
`tensor:g7-offdiagonal-progress`) and the costs are internal. -/
theorem tensor_ordinary_contraction :
    (∀ h (F : Tri k A₁ A₂ A₃ M) v, contrRank (triRep ρ₁ ρ₂ ρ₃ ρM h F) (ρ₁ h v) = contrRank F v) ∧
    ∀ h (T T' : Tri k A₁ A₂ A₃ M) (r : ℕ), triRep ρ₁ ρ₂ ρ₃ ρM h T = T' →
      ((∃ v, r ≤ contrRank T v) ↔ ∃ v, r ≤ contrRank T' v) := by
  refine ⟨contrRank_smul ρ₁ ρ₂ ρ₃ ρM, fun h T T' r hT => ⟨fun ⟨v, hv⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩⟩
  · exact ⟨ρ₁ h v, by rw [← hT, contrRank_smul]; exact hv⟩
  · refine ⟨ρ₁ h⁻¹ v, ?_⟩
    rw [← contrRank_smul ρ₁ ρ₂ ρ₃ ρM h, hT, rep_apply_inv_self]
    exact hv

/-- The contragredient action `λ ↦ λ ∘ ρ₃(h)⁻¹` of `h` on `A₃^* = Hom(A₃, F_p)`
(`σ_3(d)^{-T}` of `tensor:T0`). -/
def dualEquiv (h : G) : (A₃ →ₗ[k] k) ≃ₗ[k] (A₃ →ₗ[k] k) :=
  (repEquiv ρ₃ h).arrowCongr (LinearEquiv.refl k k)

/-- Contraction covariance (`tensor:ordinary-contraction`): for scalar-valued `T`,
`𝒞_{h₁v}(ρ_h T) = h₃^{-T} 𝒞_v(T) h₂⁻¹`, so the contraction space of `ρ_h T` is the image of that
of `T` under `A ↦ h₃^{-T} A h₂⁻¹`. -/
theorem contr_smul (h : G) (T : Tri k A₁ A₂ A₃ k) :
    triRep ρ₁ ρ₂ ρ₃ (Representation.trivial k G k) h T =
      conjMap (repEquiv ρ₂ h) (dualEquiv ρ₃ h) ∘ₗ T ∘ₗ ρ₁ h⁻¹ ∧
    LinearMap.range (triRep ρ₁ ρ₂ ρ₃ (Representation.trivial k G k) h T) =
      (LinearMap.range T).map (conjMap (repEquiv ρ₂ h) (dualEquiv ρ₃ h)) := by
  have e : triRep ρ₁ ρ₂ ρ₃ (Representation.trivial k G k) h T =
      conjMap (repEquiv ρ₂ h) (dualEquiv ρ₃ h) ∘ₗ T ∘ₗ ρ₁ h⁻¹ := by
    ext a b c
    rfl
  have hsurj : LinearMap.range (ρ₁ h⁻¹) = ⊤ :=
    LinearMap.range_eq_top.2 fun a => ⟨ρ₁ h a, rep_inv_apply_self ρ₁ h a⟩
  refine ⟨e, ?_⟩
  rw [e, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ hsurj]

end Contraction

/-- **`tensor:ordinary-kernel-reduction`**, mathematical core of Step T3(a). If
a solution acts on `A₁` by the bijection `h_{A₁}` and satisfies
`λ_{T'} ∘ h_{A₁} = ψ ∘ λ_T` with `ψ` injective (here `ψ = β_h θ_h`, the covariance
`(tensor:T3-covariance)` of `tensor:T3-covariance`), then `h_{A₁}(ker λ_T) = ker λ_{T'}`. So
subspace transport of `W = ker λ_T` to `W' = ker λ_{T'}` is a necessary condition, unequal kernel
dimensions are rejected, and `W = 0` (resp. `W = A₁`) holds for `T` exactly when it holds for
`T'`. The remaining alternatives of Step T3 and their costs are internal. -/
theorem tensor_ordinary_kernel_reduction {E E' : Type*} [AddCommGroup E] [Module k E]
    [AddCommGroup E'] [Module k E'] (lamT : A₁ →ₗ[k] E) (lamT' : A₁ →ₗ[k] E')
    (hA : A₁ ≃ₗ[k] A₁) (ψ : E →ₗ[k] E') (hψ : Function.Injective ψ)
    (hcov : lamT' ∘ₗ (hA : A₁ →ₗ[k] A₁) = ψ ∘ₗ lamT) :
    (LinearMap.ker lamT).map (hA : A₁ →ₗ[k] A₁) = LinearMap.ker lamT' := by
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have := LinearMap.congr_fun hcov v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [this, hv, map_zero]
  · intro hw
    refine ⟨hA.symm w, ?_, by simp⟩
    have := LinearMap.congr_fun hcov (hA.symm w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    rw [hw] at this
    exact hψ (by rw [← this, map_zero])

section ZeroBlock

variable {G : Type*} [Group G]

/-- **`tensor:zero-block-reduction`**, mathematical core. Let `T ≠ 0` be a
scalar-valued trilinear map whose contractions `𝒞_v(T) : A₂ → A₃^*` all have rank at most `R`,
with `32 R ≤ min(dim A₂, dim A₃)` (the rank bound of Step T4). The contraction space
`𝓛 = {𝒞_v(T)} = range T` has a canonical pair `(X, E)`, `X` the smallest minimizer of
`codim X + dim 𝓛(X)` (`tensor:g7-canonical-boundary`) and `E = 𝓛(X)`, such that:

1. `codim X + dim E ≤ (1/8) min(dim A₂, dim A₃)`;
2. `X ≠ 0`, `E ≠ A₃^*`, and `E ≠ 0` if `X = A₂`;
3. (covariance) for every `h`, the canonical pair of `ρ_h T` is `(h₂ X, h₃^{-T} E)`; so every
   tensor solution matches `X` to `X'` and `E` to `E'`;
4. the subspace that Step T4 matches (`X` if `X < A₂`, otherwise `E`) is nonzero and proper in
   the module `A₂` or `A₃^*`, so when that module is irreducible some `h` moves it: its
   stabilizer `K` is a proper subgroup.

Hence one subspace comparison gives emptiness or a coset of the proper subgroup `K` containing
every tensor solution. The subspace transport (`transport:frames`) and the costs are not
formalized. -/
theorem tensor_zero_block_reduction [Fintype k] [FiniteDimensional k A₂] [FiniteDimensional k A₃]
    (ρ₁ : Representation k G A₁) (ρ₂ : Representation k G A₂) (ρ₃ : Representation k G A₃)
    (T : Tri k A₁ A₂ A₃ k) (R : ℕ) (hR : ∀ v, finrank k (LinearMap.range (T v)) ≤ R)
    (h₂ : 32 * R ≤ finrank k A₂) (h₃ : 32 * R ≤ finrank k A₃) (hT : T ≠ 0) :
    ∃ X : Submodule k A₂,
      IsSmallestMin (LinearMap.range T) X ∧
      (∀ X', IsSmallestMin (LinearMap.range T) X' → X' = X) ∧
      8 * bnum (LinearMap.range T) X ≤ finrank k A₂ ∧
      8 * bnum (LinearMap.range T) X ≤ finrank k A₃ ∧
      X ≠ ⊥ ∧ img (LinearMap.range T) X ≠ ⊤ ∧ (X = ⊤ → img (LinearMap.range T) X ≠ ⊥) ∧
      (∀ h : G,
        IsSmallestMin (LinearMap.range (triRep ρ₁ ρ₂ ρ₃ (Representation.trivial k G k) h T))
          (X.map (ρ₂ h)) ∧
        img (LinearMap.range (triRep ρ₁ ρ₂ ρ₃ (Representation.trivial k G k) h T))
          (X.map (ρ₂ h)) =
          (img (LinearMap.range T) X).map (dualEquiv ρ₃ h : (A₃ →ₗ[k] k) →ₗ[k] (A₃ →ₗ[k] k))) ∧
      ((∀ U : Submodule k A₂, (∀ h, U.map (ρ₂ h) ≤ U) → U = ⊥ ∨ U = ⊤) →
        X ≠ ⊤ → ∃ h, X.map (ρ₂ h) ≠ X) ∧
      ((∀ U : Submodule k (A₃ →ₗ[k] k),
          (∀ h, U.map (dualEquiv ρ₃ h : (A₃ →ₗ[k] k) →ₗ[k] (A₃ →ₗ[k] k)) ≤ U) →
            U = ⊥ ∨ U = ⊤) →
        X = ⊤ → ∃ h, (img (LinearMap.range T) X).map
          (dualEquiv ρ₃ h : (A₃ →ₗ[k] k) →ₗ[k] (A₃ →ₗ[k] k)) ≠ img (LinearMap.range T) X) := by
  have hR' : ∀ B ∈ LinearMap.range T, finrank k (LinearMap.range B) ≤ R := by
    rintro _ ⟨v, rfl⟩; exact hR v
  -- the canonical `X` of `tensor:g7-canonical-boundary`
  obtain ⟨X, hX⟩ := exists_isSmallestMin (LinearMap.range T)
  obtain ⟨U₁, hU₁⟩ := bnum_le_of_rank_le R (LinearMap.range T) hR'
  have hb : bnum (LinearMap.range T) X ≤ 4 * R := (hX.1 U₁).trans hU₁
  have huniq : ∀ X', IsSmallestMin (LinearMap.range T) X' → X' = X := fun X' hX' =>
    hX'.unique _ hX
  -- a nonzero value of `T`
  obtain ⟨a, b, c, habc⟩ : ∃ a b c, T a b c ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hT (LinearMap.ext fun a => LinearMap.ext fun b => LinearMap.ext fun c => hall a b c)
  have hb0 : b ≠ 0 := by rintro rfl; simp at habc
  have hc0 : c ≠ 0 := by rintro rfl; simp at habc
  have hA₂ : 0 < finrank k A₂ := Module.finrank_pos_iff_exists_ne_zero.2 ⟨b, hb0⟩
  have hA₃ : 0 < finrank k A₃ := Module.finrank_pos_iff_exists_ne_zero.2 ⟨c, hc0⟩
  have hb2 : 8 * bnum (LinearMap.range T) X ≤ finrank k A₂ := by omega
  have hb3 : 8 * bnum (LinearMap.range T) X ≤ finrank k A₃ := by omega
  have hdual : finrank k (A₃ →ₗ[k] k) = finrank k A₃ := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  have hXne : X ≠ ⊥ := by
    rintro rfl
    unfold bnum at hb2
    rw [finrank_bot] at hb2
    omega
  have hEne : img (LinearMap.range T) X ≠ ⊤ := by
    intro htop
    have : finrank k (img (LinearMap.range T) X) ≤ bnum (LinearMap.range T) X := by
      unfold bnum; omega
    rw [htop, finrank_top, hdual] at this
    omega
  have hEbot : X = ⊤ → img (LinearMap.range T) X ≠ ⊥ := by
    rintro rfl hbot
    have hle : (⊤ : Submodule k A₂).map (T a) ≤ img (LinearMap.range T) ⊤ :=
      le_iSup (fun B : LinearMap.range T => (⊤ : Submodule k A₂).map (B : A₂ →ₗ[k] A₃ →ₗ[k] k))
        ⟨T a, LinearMap.mem_range_self T a⟩
    rw [hbot, Submodule.map_top, le_bot_iff, LinearMap.range_eq_bot] at hle
    exact habc (by rw [hle]; rfl)
  refine ⟨X, hX, huniq, hb2, hb3, hXne, hEne, hEbot, fun h => ?_, fun hirr hXtop => ?_,
    fun hirr hXtop => ?_⟩
  · rw [(contr_smul ρ₁ ρ₂ ρ₃ h T).2]
    exact ⟨isSmallestMin_map _ (repEquiv ρ₂ h) (dualEquiv ρ₃ h) hX,
      img_map _ (repEquiv ρ₂ h) (dualEquiv ρ₃ h) X⟩
  · by_contra hall
    push Not at hall
    rcases hirr X fun h => (hall h).le with h0 | h0
    · exact hXne h0
    · exact hXtop h0
  · by_contra hall
    push Not at hall
    rcases hirr _ fun h => (hall h).le with h0 | h0
    · exact hEbot hXtop h0
    · exact hEne h0

end ZeroBlock

end GroupIso.ThreeTensor
