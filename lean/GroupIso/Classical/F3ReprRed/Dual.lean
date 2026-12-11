import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Module.ZMod

/-!
# Dual coordinates through the trace form

For an `F_p`-linear bijection `ξ : F_p^d → L^b` onto a vector space over a finite field `L` of
characteristic `p`, there are dual coordinates `ξ' : F_p^d → L^b` (surjective) with
`Tr_{L/F_p}(ξ'(w) · ξ(v)) = w · v`. They carry transposes over `F_p` to transposes over `L`: if
`ξ (M v) = Y ξ(v)` for an `F_p`-matrix `M` and an `L`-matrix `Y`, then `ξ' (Mᵀ w) = Yᵀ ξ'(w)`
(`exists_dualCoord`). This is the trace-dual identification of the `F_p`-dual of a module with its
`L`-dual used for the dual modules of `family:representation-reduction` (as `W4Cogen.dualCoord`,
`matrix:local-structural-input-its-construction`).
-/

namespace GroupIso.F3ReprRed

open Matrix

/-- **Dual coordinates through the trace form.** -/
theorem exists_dualCoord {P d b : ℕ} [Fact P.Prime] {L : Type*} [Field L] [Finite L] [CharP L P]
    (ξ : (Fin d → ZMod P) →+ (Fin b → L)) (hξ : Function.Bijective ξ) :
    ∃ ξ' : (Fin d → ZMod P) →+ (Fin b → L), Function.Surjective ξ' ∧
      ∀ (M : Matrix (Fin d) (Fin d) (ZMod P)) (Y : Matrix (Fin b) (Fin b) L),
        (∀ v, ξ (M *ᵥ v) = Y *ᵥ ξ v) → ∀ w, ξ' (Mᵀ *ᵥ w) = Yᵀ *ᵥ ξ' w := by
  let _ : Algebra (ZMod P) L := ZMod.algebra L P
  have : FiniteDimensional (ZMod P) L := Module.Finite.of_finite
  let Tr : L →ₗ[ZMod P] ZMod P := Algebra.trace (ZMod P) L
  have hnd := traceForm_nondegenerate (ZMod P) L
  -- `Tr (c x) = 0` for all `c` forces `x = 0`
  have hTr : ∀ x : L, (∀ c : L, Tr (c * x) = 0) → x = 0 := fun x hx =>
    hnd.2 x fun c => by simpa [Algebra.traceForm_apply] using hx c
  let ξL : (Fin d → ZMod P) →ₗ[ZMod P] (Fin b → L) := ξ.toZModLinearMap P
  -- the pairing `(x, u) ↦ Tr (x ⬝ u)`
  let τ : (Fin b → L) →ₗ[ZMod P] (Fin b → L) →ₗ[ZMod P] ZMod P :=
    LinearMap.mk₂ (ZMod P) (fun x u => Tr (x ⬝ᵥ u))
      (fun x y u => by rw [add_dotProduct, map_add])
      (fun c x u => by rw [smul_dotProduct, map_smul])
      (fun x u u' => by rw [dotProduct_add, map_add])
      (fun c x u => by rw [dotProduct_smul, map_smul])
  let Θ : (Fin b → L) →ₗ[ZMod P] Module.Dual (ZMod P) (Fin d → ZMod P) :=
    (LinearMap.lcomp (ZMod P) (ZMod P) ξL).comp τ
  have hΘ : ∀ x v, Θ x v = Tr (x ⬝ᵥ ξ v) := fun _ _ => rfl
  have hΘinj : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    funext j
    refine hTr (x j) fun c => ?_
    obtain ⟨v, hv⟩ := hξ.2 (Pi.single j c)
    have := LinearMap.congr_fun hx v
    rw [hΘ, hv, dotProduct_single, LinearMap.zero_apply] at this
    rwa [mul_comm]
  have hdim : Module.finrank (ZMod P) (Fin b → L) =
      Module.finrank (ZMod P) (Module.Dual (ZMod P) (Fin d → ZMod P)) := by
    rw [Subspace.dual_finrank_eq]
    exact ((LinearEquiv.ofBijective ξL hξ).finrank_eq).symm
  have hΘbij : Function.Bijective Θ :=
    ⟨hΘinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hΘinj⟩
  let eΘ := LinearEquiv.ofBijective Θ hΘbij
  -- the functional `v ↦ w ⬝ v`
  let Ψ : (Fin d → ZMod P) →ₗ[ZMod P] Module.Dual (ZMod P) (Fin d → ZMod P) :=
    LinearMap.mk₂ (ZMod P) (fun w v => w ⬝ᵥ v)
      (fun w w' v => add_dotProduct w w' v) (fun c w v => smul_dotProduct c w v)
      (fun w v v' => dotProduct_add w v v') (fun c w v => dotProduct_smul c w v)
  have hΨ : Function.Surjective Ψ := by
    intro φ
    refine ⟨fun j => φ (Pi.single j 1), LinearMap.ext fun v => ?_⟩
    change ∑ j, φ (Pi.single j 1) * v j = φ v
    conv_rhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Pi.single j (v j) = v j • Pi.single j (1 : ZMod P) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  let ξ'L : (Fin d → ZMod P) →ₗ[ZMod P] (Fin b → L) := eΘ.symm.toLinearMap.comp Ψ
  have hξ' : ∀ w v, Tr (ξ'L w ⬝ᵥ ξ v) = w ⬝ᵥ v := fun w v => by
    rw [← hΘ]
    change eΘ (eΘ.symm (Ψ w)) v = w ⬝ᵥ v
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨ξ'L.toAddMonoidHom, fun x => ?_, fun M Y hMY w => ?_⟩
  · obtain ⟨w, hw⟩ := hΨ (eΘ x)
    exact ⟨w, by
      change eΘ.symm (Ψ w) = x
      rw [hw, LinearEquiv.symm_apply_apply]⟩
  · apply hΘinj
    refine LinearMap.ext fun v => ?_
    rw [hΘ, hΘ]
    change Tr (ξ'L (Mᵀ *ᵥ w) ⬝ᵥ ξ v) = Tr ((Yᵀ *ᵥ ξ'L w) ⬝ᵥ ξ v)
    rw [hξ', mulVec_transpose Y, ← dotProduct_mulVec, ← hMY, hξ', dotProduct_mulVec,
      ← mulVec_transpose]

end GroupIso.F3ReprRed
