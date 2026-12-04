import GroupIso.Classical.F2ClMod.DualGen
import GroupIso.Classical.F2ClMod.Split
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# The natural modules over the prime field (wave F2, `ClMod`)

A helper for the polynomial-size cogenerator of `family:binary-images`.
For each factor `i` the natural module `V_i = K_i^{n_i}` and its dual, viewed over `F_p`
(restriction of scalars), written in `F_p`-coordinates `natCoord : K_i^{n_i} ≃+ F_p^{d_i}`,
`d_i = [K_i : F_p] n_i` (`natDim`); `natRep i δ` is the matrix action, a basic module
(`isBasicRep_natRep`).

Proved, without axioms beyond Lean's core.
-/

namespace GroupIso.F2ClMod

open GroupIso.Classical Matrix

variable {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)

/-- The `F_p`-dimension `d_i = [K_i : F_p] n_i` of the natural module of the factor `i`. -/
noncomputable abbrev natDim (i : Fin t) : ℕ := (Fs i).deg * (Fs i).n

theorem card_K (i : Fin t) : Nat.card (Fs i).K = p ^ (Fs i).deg := by
  obtain ⟨k, -, hk⟩ := FiniteField.card (Fs i).K p
  rw [Nat.card_eq_fintype_card, ClFactor.deg, hk, Nat.log_pow (Fact.out : p.Prime).one_lt]

omit [Fact p.Prime] in
theorem nsmul_natSpace (i : Fin t) (v : Fin (Fs i).n → (Fs i).K) : p • v = 0 := by
  funext k
  simp [nsmul_eq_mul, CharP.cast_eq_zero]

theorem card_natSpace (i : Fin t) :
    Nat.card (Fin (Fs i).n → (Fs i).K) = p ^ natDim Fs i := by
  rw [Nat.card_fun, Nat.card_fin, card_K, ← pow_mul]

/-- An additive (hence `F_p`-linear) identification of `K_i^{n_i}` with `F_p^{d_i}`. -/
noncomputable def natCoord (i : Fin t) :
    (Fin (Fs i).n → (Fs i).K) ≃+ (Fin (natDim Fs i) → ZMod p) :=
  let _ : Module (ZMod p) (Fin (Fs i).n → (Fs i).K) := zmodModuleOf (nsmul_natSpace Fs i)
  have : Module.Finite (ZMod p) (Fin (Fs i).n → (Fs i).K) := Module.Finite.of_finite
  have hr : Module.finrank (ZMod p) (Fin (Fs i).n → (Fs i).K) =
      Module.finrank (ZMod p) (Fin (natDim Fs i) → ZMod p) := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Fin (Fs i).n → (Fs i).K)
    rw [card_natSpace, Nat.card_zmod] at h1
    rw [Module.finrank_fin_fun, ← Nat.pow_right_injective (Fact.out : p.Prime).two_le h1]
  (LinearEquiv.ofFinrankEq (Fin (Fs i).n → (Fs i).K) (Fin (natDim Fs i) → ZMod p) hr).toAddEquiv

/-- The action `twistDualHom p n 0 δ` of `D` on `K_i^{n_i}` (`δ`: the dual). -/
noncomputable abbrev natM (i : Fin t) (δ : Bool) (g : ClProd Fs) :
    Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K :=
  ((twistDualHom p (Fs i).n 0 δ (ClProd.nat Fs i g) : GL _ _) : Matrix _ _ _)

/-- The action on `F_p^{d_i}` transported by `natCoord`, as an `F_p`-linear map. -/
noncomputable def natLin (i : Fin t) (δ : Bool) (g : ClProd Fs) :
    (Fin (natDim Fs i) → ZMod p) →ₗ[ZMod p] (Fin (natDim Fs i) → ZMod p) :=
  AddMonoidHom.toZModLinearMap p
    { toFun := fun v => natCoord Fs i (natM Fs i δ g *ᵥ (natCoord Fs i).symm v)
      map_zero' := by simp
      map_add' := fun v w => by simp [Matrix.mulVec_add] }

theorem natLin_apply (i : Fin t) (δ : Bool) (g : ClProd Fs) (v : Fin (natDim Fs i) → ZMod p) :
    natLin Fs i δ g v = natCoord Fs i (natM Fs i δ g *ᵥ (natCoord Fs i).symm v) := rfl

theorem natM_mul (i : Fin t) (δ : Bool) (g h : ClProd Fs) :
    natM Fs i δ (g * h) = natM Fs i δ g * natM Fs i δ h := by
  simp [natM, map_mul]

theorem natM_one (i : Fin t) (δ : Bool) : natM Fs i δ 1 = 1 := by
  simp [natM, map_one]

/-- **The natural module (or its dual) over `F_p`** in the coordinates `natCoord`. -/
noncomputable def natRep (i : Fin t) (δ : Bool) : ClProd Fs →* GL (Fin (natDim Fs i)) (ZMod p) :=
  MonoidHom.toHomUnits
    { toFun := fun g => LinearMap.toMatrix' (natLin Fs i δ g)
      map_one' := by
        rw [← LinearMap.toMatrix'_id]
        congr 1
        ext v k
        simp [natLin_apply, natM_one]
      map_mul' := fun g h => by
        rw [← LinearMap.toMatrix'_comp]
        congr 1
        ext v k
        simp [natLin_apply, natM_mul, Matrix.mulVec_mulVec] }

theorem natRep_mulVec (i : Fin t) (δ : Bool) (g : ClProd Fs) (v : Fin (natDim Fs i) → ZMod p) :
    ((natRep Fs i δ g : GL _ _) : Matrix _ _ (ZMod p)) *ᵥ v =
      natCoord Fs i (natM Fs i δ g *ᵥ (natCoord Fs i).symm v) := by
  change LinearMap.toMatrix' (natLin Fs i δ g) *ᵥ v = _
  rw [LinearMap.toMatrix'_mulVec, natLin_apply]

/-- The natural module over `F_p` is a basic module (restriction of scalars along
`F_p → K_i`, twist `0`). -/
theorem isBasicRep_natRep (i : Fin t) (δ : Bool) : IsBasicRep Fs (natRep Fs i δ) := by
  refine Or.inr ⟨i, ZMod.castHom (dvd_refl p) (Fs i).K, 0, δ, ?_⟩
  let _ : Module (ZMod p) (Fin (Fs i).n → (Fs i).K) :=
    Module.compHom _ (ZMod.castHom (dvd_refl p) (Fs i).K)
  have hsm : ∀ (c : ZMod p) (v : Fin (Fs i).n → (Fs i).K), c • v = c.val • v := by
    intro c v
    change ZMod.castHom (dvd_refl p) (Fs i).K c • v = c.val • v
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    rw [map_natCast, Nat.cast_smul_eq_nsmul]
  let e : (Fin (Fs i).n → (Fs i).K) ≃ₗ[ZMod p] (Fin (natDim Fs i) → ZMod p) :=
    { natCoord Fs i with
      map_smul' := fun c v => by
        change natCoord Fs i (c • v) = c • natCoord Fs i v
        rw [hsm, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] }
  refine ⟨Module.Basis.ofEquivFun e, fun g c => ?_⟩
  have hsum : ∀ c' : Fin (natDim Fs i) → ZMod p,
      ∑ k, c' k • Module.Basis.ofEquivFun e k = (natCoord Fs i).symm c' := by
    intro c'
    rw [← Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_ofEquivFun]
    rfl
  rw [hsum, hsum, natRep_mulVec, AddEquiv.symm_apply_apply]

end GroupIso.F2ClMod
