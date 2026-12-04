import GroupIso.Deg2.W10Shifts.ShRep
import GroupIso.Deg2.W10Shifts.ShCount
import GroupIso.Deg2.W10Shifts.ShJob
import GroupIso.Deg2.W10Shifts.ShTrk

/-!
# The scalar-shift tuples in characteristic two: decoding of the equation matrices

Helpers for `W10Shifts.combineL2_tracked` (`family:projected-equation-construction`):

* `decMat_xMat_slice`: the square matrix read by `xMat` at an offset is the copy read by `Coord`
  from the slice at that offset (padded by the identity rectangle `idR`).
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W6Cl GroupIso.W9Forms Deg2.Alg2.FpA

noncomputable section

variable {P : ℕ} [hP : Fact P.Prime]

local notation "V[" n "] " v => decVec (decFp P) n v

/-- **The matrix read by `xMat`** at offset `o`: the copy `Coord` of the slice at `o`. -/
theorem decMat_xMat_slice (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (_hV : S.field.Valid) (hp : S.field.p = P) (u : FVec) (o : ℕ) (hab : S.a ≤ S.b) :
    decMat S.field.dec S.a S.a (xMat u o S.a S.b (degL S)) =
      Coord P S (V[S.a * S.b * S.field.deg] (sliceL u o (S.a * S.b * S.field.deg))) *
        (idR S.a S.b)ᵀ := by
  ext r c
  have hc : (c : ℕ) < S.b := by omega
  rw [mul_idR_transpose_apply _ _ _ hc]
  simp only [decMat, xMat]
  rw [getD_map_range _ _ r.2, getD_map_range _ _ c.2,
    dec_eq_coef _ (by simp only [xEnt, List.length_map, List.length_range]; rfl)]
  simp only [Coord, of_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hk : (((r : ℕ) * S.b + c) * S.field.deg + t) < S.a * S.b * S.field.deg := by
    have := idx_first_lt r.2 hc t.2; omega
  have hidx : ((finProdFinEquiv (finProdFinEquiv (r, (⟨c, hc⟩ : Fin S.b)), t) :
      Fin (S.a * S.b * S.field.deg)) : ℕ) = ((r : ℕ) * S.b + c) * S.field.deg + t := by
    simp [finProdFinEquiv_apply_val]; ring
  congr 2
  simp only [xEnt]
  rw [getD_map_range _ _ (show (t : ℕ) < degL S from t.2)]
  simp only [decVec]
  rw [hidx, sliceL_getD _ _ _ _ hk]
  rw [show (decFp P (u.getD (o + (((r : ℕ) * S.b + c) * S.field.deg + t)) [])) =
      ((vel u (o + ((r : ℕ) * S.b + c) * S.field.deg + t) : ℕ) : ZMod P) by
    rw [← Nat.add_assoc]; rfl]
  rw [cast_val_natCast hp]
  rfl

/-! ### The tracked copies of the denominators are fixed -/

/-- The inverse `ω = J⁻¹` of an invariant Gram matrix is fixed: `ρ J⁻¹ ρᵀ = J⁻¹`. -/
theorem inv_form_fixed {L : Type*} [Field L] {a : ℕ} (ρ : GL (Fin a) L)
    {J : Matrix (Fin a) (Fin a) L} (hJ : IsUnit J.det)
    (hρ : (ρ : Matrix (Fin a) (Fin a) L)ᵀ * J * (ρ : Matrix (Fin a) (Fin a) L) = J) :
    (ρ : Matrix (Fin a) (Fin a) L) * J⁻¹ * (ρ : Matrix (Fin a) (Fin a) L)ᵀ = J⁻¹ := by
  set G := ((ρ⁻¹ : GL (Fin a) L) : Matrix (Fin a) (Fin a) L)
  have hρG : (ρ : Matrix (Fin a) (Fin a) L) * G = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hGT : Gᵀ * (ρ : Matrix (Fin a) (Fin a) L)ᵀ = 1 := by
    rw [← transpose_mul, hρG, transpose_one]
  have hJρ : J * (ρ : Matrix (Fin a) (Fin a) L) = Gᵀ * J := by
    calc J * (ρ : Matrix (Fin a) (Fin a) L)
        = Gᵀ * ((ρ : Matrix (Fin a) (Fin a) L)ᵀ * J * (ρ : Matrix (Fin a) (Fin a) L)) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGT, Matrix.one_mul]
      _ = Gᵀ * J := by rw [hρ]
  symm
  refine Matrix.inv_eq_right_inv ?_
  calc J * ((ρ : Matrix (Fin a) (Fin a) L) * J⁻¹ * (ρ : Matrix (Fin a) (Fin a) L)ᵀ)
      = Gᵀ * (J * J⁻¹) * (ρ : Matrix (Fin a) (Fin a) L)ᵀ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJρ, Matrix.mul_assoc Gᵀ J]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hJ, Matrix.mul_one, hGT]

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

/-- A matrix of a square summand whose square view is fixed by `ρ₁` is fixed. -/
theorem fixed_of_sqC (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    (hK : S.KindOK ρ₁ ρ₂) (hk : 2 ≤ S.kind) (Y : S.Mat)
    (hY : ∀ g, (ρ₁ g : Matrix (Fin S.a) (Fin S.a) S.L) * sqC (hK.2.2.1 hk).1 Y *
      (ρ₁ g : Matrix (Fin S.a) (Fin S.a) S.L)ᵀ = sqC (hK.2.2.1 hk).1 Y) (g : R.grp) :
    (ρ₁ g : Matrix (Fin S.a) (Fin S.a) S.L) * Y * (ρ₂ g : Matrix (Fin S.b) (Fin S.b) S.L)ᵀ = Y := by
  rw [sq_rho_eq S h₁ h₂ hK hk g Y, hY g]
  ext x y
  simp [sqC]

/-- The scalar multiples of `ω` in a square summand of kind `T/Kω` or `I_0` are fixed. -/
theorem omega_smul_fixed (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (hK : S.KindOK ρ₁ ρ₂) (hk : 4 ≤ S.kind) (c : S.L) (g : R.grp) :
    (ρ₁ g : Matrix (Fin S.a) (Fin S.a) S.L) * (c • omegaMat S.formMat) *
      (ρ₁ g : Matrix (Fin S.a) (Fin S.a) S.L)ᵀ = c • omegaMat S.formMat := by
  obtain ⟨-, -, hJu, hinv⟩ := hK.2.2.2 hk
  rw [Matrix.mul_smul, Matrix.smul_mul, omegaMat, inv_form_fixed (ρ₁ g) hJu (hinv g)]

/-- **The tracked copy of a denominator element is fixed.** -/
theorem den_trk_fixed (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    (hK : S.KindOK ρ₁ ρ₂) (htrk : trk S = true) {d : S.Amb} (hd : d ∈ S.den) (g : R.grp) :
    (ρ₁ g : Matrix (Fin S.a) (Fin S.a) S.L) * trkC S d * (ρ₂ g : Matrix (Fin S.b) (Fin S.b) S.L)ᵀ =
      trkC S d := by
  have hk5 := hK.1
  unfold SumPres.den at hd
  rcases hkind : S.kind with _ | _ | _ | _ | _ | _ | k
  · rw [hkind] at hd
    rw [AddSubgroup.mem_bot.1 hd]; simp [trkC]
  · rw [hkind] at hd
    rw [AddSubgroup.mem_bot.1 hd]; simp [trkC]
  · have hk : 2 ≤ S.kind := by omega
    have hab := (hK.2.2.1 hk).1
    rw [hkind] at hd
    simp only [dite_eq_left hab, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, sqDen,
      SumPres.sqKindOf, Submodule.mem_bot] at hd
    have h1 : d.1 = 0 := (sqC_eq_zero hab).1 (congrArg Prod.fst hd)
    simp [trkC, hkind, h1]
  · exfalso; simp [trk, hkind] at htrk
  · have hk : 4 ≤ S.kind := by omega
    have hab := (hK.2.2.1 (by omega)).1
    rw [hkind] at hd
    simp only [dite_eq_left hab, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, sqDen,
      SumPres.sqKindOf, Submodule.mem_prod] at hd
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hd.1
    have e : trkC S d = d.1 := by simp [trkC, hkind]
    rw [e]
    refine fixed_of_sqC S h₁ h₂ hK (by omega) d.1 (fun g => ?_) g
    have : sqC (hK.2.2.1 (by omega)).1 d.1 = c • omegaMat S.formMat := hc.symm
    rw [this]
    exact omega_smul_fixed S hK hk c g
  · have hk : 4 ≤ S.kind := by omega
    have hab := (hK.2.2.1 (by omega)).1
    have he : S.a / 2 % 2 = 0 := by
      simp only [trk, hkind, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true] at htrk
      omega
    have hev : Even (S.a / 2) := Nat.even_iff.2 he
    rw [hkind] at hd
    simp only [dite_eq_left hab, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, sqDen,
      SumPres.sqKindOf, ite_eq_left hev, I0Den, Submodule.mem_map] at hd
    obtain ⟨X, -, hX⟩ := hd
    have hX2 := congrArg Prod.snd hX
    simp only [LinearMap.prod_apply] at hX2
    have e : trkC S d = d.2 := by simp [trkC, hkind]
    rw [e]
    refine fixed_of_sqC S h₁ h₂ hK (by omega) d.2 (fun g => ?_) g
    have : sqC (hK.2.2.1 (by omega)).1 d.2 = ellMat S.formMat X • omegaMat S.formMat := by
      exact hX2.symm
    rw [this]
    exact omega_smul_fixed S hK hk _ g
  · omega

end

end GroupIso.W10Shifts
