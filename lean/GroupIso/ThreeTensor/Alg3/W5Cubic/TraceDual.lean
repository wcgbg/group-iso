import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod

/-!
# The prime-field contragredient of a natural module

Used for `cubic:detection`, whose targets are tensor products over `F_p`
of the duals `X^*` of the natural and dual modules: if `X = F_p^m` is identified additively with
`K^n` (`K` a finite field of characteristic `p`) so that a matrix `N` on `F_p^m` corresponds to
`A` on `K^n`, then the trace pairing `(u, u') ↦ Tr_{K/F_p}(u ⬝ u')` identifies the contragredient
coordinates: `Nᵀ` on `F_p^m` corresponds to `Aᵀ` on `K^n` (`exists_trace_dual`). Hence the
prime-field dual of a natural (resp. dual) module of a classical group is its dual (resp.
natural) module.
-/

namespace GroupIso.W5Cubic

open Matrix

/-- **The trace pairing identifies the prime-field contragredient.** For an additive isomorphism
`e : F_p^m ≅ K^n` there is an additive isomorphism `e'` such that whenever `e ∘ N = A ∘ e` for
matrices `N` over `F_p` and `A` over `K`, also `e' ∘ Nᵀ = Aᵀ ∘ e'`: take `e'(w)` with
`Tr(e'(w) ⬝ u) = w ⬝ e⁻¹(u)` for all `u`. -/
theorem exists_trace_dual {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p]
    {m n : ℕ} (e : (Fin m → ZMod p) ≃+ (Fin n → K)) :
    ∃ e' : (Fin m → ZMod p) ≃+ (Fin n → K), ∀ (N : Matrix (Fin m) (Fin m) (ZMod p))
      (A : Matrix (Fin n) (Fin n) K), (∀ v, e (N *ᵥ v) = A *ᵥ e v) →
        ∀ w, e' (Nᵀ *ᵥ w) = Aᵀ *ᵥ e' w := by
  classical
  have hp : ringChar K = p := ringChar.eq K p
  subst hp
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  have : Module.Finite (ZMod (ringChar K)) K := Module.Finite.of_finite
  set tr := Algebra.trace (ZMod (ringChar K)) K
  -- the trace form on `K^n`
  let B : LinearMap.BilinForm (ZMod (ringChar K)) (Fin n → K) :=
    LinearMap.mk₂ (ZMod (ringChar K)) (fun y w => tr (y ⬝ᵥ w))
      (fun y y' w => by rw [add_dotProduct, map_add])
      (fun c y w => by rw [smul_dotProduct, map_smul])
      (fun y w w' => by rw [dotProduct_add, map_add])
      (fun c y w => by rw [dotProduct_smul, map_smul])
  have hB : ∀ y w, B y w = tr (y ⬝ᵥ w) := fun y w => rfl
  have hnd : B.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    by_contra hy0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy0
    obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate K hi
    apply hb
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 hy) (Pi.single i b)
    rwa [LinearMap.zero_apply, hB, dotProduct_single] at this
  -- `e` is `F_p`-linear
  let eL : (Fin m → ZMod (ringChar K)) ≃ₗ[ZMod (ringChar K)] (Fin n → K) :=
    { e.toAddMonoidHom.toZModLinearMap (ringChar K) with
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }
  have heL : ∀ v, eL v = e v := fun _ => rfl
  -- `w ↦ (u ↦ w ⬝ e⁻¹ u)`
  let φ : (Fin m → ZMod (ringChar K)) →ₗ[ZMod (ringChar K)] Module.Dual (ZMod (ringChar K)) (Fin n → K) :=
    { toFun := fun w => (dotProductEquiv (ZMod (ringChar K)) (Fin m) w).comp eL.symm.toLinearMap
      map_add' := fun w w' => by rw [map_add, LinearMap.add_comp]
      map_smul' := fun c w => by rw [map_smul, LinearMap.smul_comp, RingHom.id_apply] }
  have hφ : ∀ w u, φ w u = w ⬝ᵥ e.symm u := fun _ _ => rfl
  have hφinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    funext i
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 hw) (e (Pi.single i 1))
    rwa [hφ, AddEquiv.symm_apply_apply, dotProduct_single, mul_one, LinearMap.zero_apply] at this
  have hrank : Module.finrank (ZMod (ringChar K)) (Fin m → ZMod (ringChar K)) =
      Module.finrank (ZMod (ringChar K)) (Module.Dual (ZMod (ringChar K)) (Fin n → K)) := by
    rw [Subspace.dual_finrank_eq, LinearEquiv.finrank_eq eL]
  have hφbij : Function.Bijective φ :=
    ⟨hφinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hφinj⟩
  let E : (Fin m → ZMod (ringChar K)) ≃ₗ[ZMod (ringChar K)] (Fin n → K) :=
    (LinearEquiv.ofBijective φ hφbij).trans (B.toDual hnd).symm
  have hE : ∀ w u, tr (E w ⬝ᵥ u) = w ⬝ᵥ e.symm u := by
    intro w u
    rw [← hB, ← hφ]
    show (B.toDual hnd) ((B.toDual hnd).symm (φ w)) u = φ w u
    rw [LinearEquiv.apply_symm_apply]
  refine ⟨E.toAddEquiv, fun N A hNA w => ?_⟩
  show E (Nᵀ *ᵥ w) = Aᵀ *ᵥ E w
  have hsymm : ∀ u, e.symm (A *ᵥ u) = N *ᵥ e.symm u := fun u => by
    rw [AddEquiv.symm_apply_eq, hNA, AddEquiv.apply_symm_apply]
  apply (B.toDual hnd).injective
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def, hB, hB, hE,
    mulVec_transpose, ← dotProduct_mulVec, mulVec_transpose, ← dotProduct_mulVec, hE, hsymm]

end GroupIso.W5Cubic
