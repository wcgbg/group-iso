import GroupIso.Deg2.W5Cl.FixedDecode
import GroupIso.Deg2.W5Cl.Joint

/-!
# The fixed-shift branch: the data of the summands

* `ractL_decode`: the list `ractL` of a generator decodes to `Rhat`, its action on the first copy
  of a summand (`family:projected-equation-construction`);
* `homKer_equivariant`: the maps of the basis `homKer` are equivariant for `D`;
* `homKer_separates`: they separate the points of the first copy (from `exists_equivariant`);
* `data_iff`: for `g ∈ D`, `g` carries the images of `x_S` to those of `z_S` under all maps of the
  basis exactly when `Rhat g x_S = z_S`.
-/

namespace GroupIso.W5Cl

open Matrix GroupIso.Classical Deg2.Alg2.FpA

noncomputable section

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "M[" n ", " m "] " A => decMat (decFp R.p) n m A
local notation "V[" n "] " v => decVec (decFp R.p) n v

/-! ### The action of a generator on a summand -/

theorem dim_eq_of_basicOK {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p) {a : ℕ}
    {i : ℕ} {δ : Bool} {E : FMat} {ρ : R.grp →* GL (Fin a) S.L}
    (hB : R.BasicOK S.field a (some (i, δ)) E ρ) : R.d i = a * S.field.deg := by
  obtain ⟨-, hbij, -⟩ := hB
  have h1 := Nat.card_congr (Equiv.ofBijective _ hbij)
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin, natCard_K hV, hp,
    ← pow_mul] at h1
  have := Nat.pow_right_injective hR.out.two_le h1
  rw [this, mul_comm]

theorem coordMat_isUnit {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p) {a : ℕ}
    {i : ℕ} {δ : Bool} {E : FMat} {ρ : R.grp →* GL (Fin a) S.L}
    (hB : R.BasicOK S.field a (some (i, δ)) E ρ) :
    IsUnit (M[a * S.field.deg, a * S.field.deg] E) := by
  have hd := dim_eq_of_basicOK hV hp hB
  obtain ⟨-, hbij, -⟩ := hB
  rw [← mulVec_injective_iff_isUnit]
  intro v v' h
  have h' : (M[a * S.field.deg, R.d i] E) *ᵥ (fun c => v (Fin.cast hd c)) =
      (M[a * S.field.deg, R.d i] E) *ᵥ (fun c => v' (Fin.cast hd c)) := by
    rw [decMat_mulVec_cast hd, decMat_mulVec_cast hd, h]
  have := hbij.1 (show presCoord S.field a E (fun c => v (Fin.cast hd c)) =
    presCoord S.field a E (fun c => v' (Fin.cast hd c)) from congrArg (cvec R.p S a) h')
  funext r
  have := congrFun this (Fin.cast hd.symm r)
  simp only [Fin.cast_cast, Fin.cast_eq_self] at this
  exact this

theorem transL_decode (n : ℕ) (A : FMat) : (M[n, n] (transL R.p n A)) = (M[n, n] A)ᵀ := by
  ext r c
  simp only [decMat, transL, transpose_apply]
  rw [getD_map_range _ _ r.2, getD_map_range _ _ c.2, decFp_singleton, cast_md]
  rfl

omit hR in
theorem castM_eq {k n : ℕ} (h : k = n) (M : Matrix (Fin k) (Fin k) (ZMod R.p)) (A : FMat)
    (hM : M = M[k, k] A) : castM R n M = M[n, n] A := by
  subst h hM
  ext r c
  simp [castM]

/-- **The list `cmatL` of a generator decodes to `Cmat`.** -/
theorem cmatL_decode {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p) {a : ℕ}
    {src : Option (ℕ × Bool)} {E : FMat} {ρ : R.grp →* GL (Fin a) S.L}
    (hB : R.BasicOK S.field a src E ρ) {g : R.grp} {gk : List FMat}
    (hg : ∀ i : Fin R.t, (((g : R.Amb) i : GL _ _) : Matrix _ _ (ZMod R.p)) =
      M[R.d i, R.d i] (gk.getD i [])) :
    (M[a * S.field.deg, a * S.field.deg] (cmatL R.p (a * S.field.deg) src E gk)) =
      Cmat R (a * S.field.deg) E src g := by
  rcases src with _ | ⟨i, δ⟩
  · simp [cmatL, Cmat, decMat_idMatP]
  have hd := dim_eq_of_basicOK hV hp hB
  have hE := coordMat_isUnit hV hp hB
  obtain ⟨hi, -, -⟩ := hB
  have hgi : ((R.natGL i g : GL _ _) : Matrix _ _ (ZMod R.p)) = M[R.d i, R.d i] (gk.getD i []) := by
    rw [natGL_of_lt hi]
    exact hg ⟨i, hi⟩
  simp only [cmatL, Option.elim, Cmat, gsM]
  rw [decMat_matMulP, decMat_matMulP, decMat_matInvP _ _ (mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).1 hE))]
  congr 2
  rcases δ with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (castM_eq hd _ _ hgi).symm
  · simp only [↓reduceIte]
    have hM : ((dualHomR (R.d i) (R.natGL i g) : GL _ _) : Matrix _ _ (ZMod R.p)) =
        M[R.d i, R.d i] (transL R.p (R.d i) (matInvP R.p (R.d i) (gk.getD i []))) := by
      rw [transL_decode, decMat_matInvP _ _ (B := ((R.natGL i g)⁻¹ : GL _ _)) (by
        rw [← hgi, ← Units.val_mul, mul_inv_cancel, Units.val_one]), ← hgi]
      simp only [dualHomR, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk, Matrix.coe_units_inv]
    rw [castM_eq hd _ _ hM, hd]

theorem rcolL_decode (S : SumPres) (C : FMat) :
    (M[S.a * S.b * S.field.deg, S.a * S.b * S.field.deg] (rcolL R.p S.a S.b S.field.deg C)) =
      RcolM R.p S (M[S.a * S.field.deg, S.a * S.field.deg] C) := by
  ext r c
  simp only [decMat, rcolL, rcolEnt, RcolM, of_apply]
  rw [getD_map_range _ _ r.2, getD_map_range _ _ c.2, decFp_singleton]
  by_cases h : r.divNat.modNat = c.divNat.modNat
  · rw [ite_eq_left h, ite_eq_left (by simpa [Fin.divNat, Fin.modNat] using congrArg Fin.val h),
      cast_md]
    show (elt C _ _ : ZMod R.p) = decFp R.p ((C.getD (r % _ + _ * (r / _ / _)) []).getD
      (c % _ + _ * (c / _ / _)) [])
    rw [decFp_elt]
    congr 2 <;> ring
  · rw [ite_eq_right h, ite_eq_right, Nat.cast_zero]
    intro h'
    exact h (Fin.ext (by simpa [Fin.divNat, Fin.modNat] using h'))

theorem rrowL_decode (S : SumPres) (C : FMat) :
    (M[S.a * S.b * S.field.deg, S.a * S.b * S.field.deg] (rrowL R.p S.a S.b S.field.deg C)) =
      RrowM R.p S (M[S.b * S.field.deg, S.b * S.field.deg] C) := by
  ext r c
  simp only [decMat, rrowL, rrowEnt, RrowM, of_apply]
  rw [getD_map_range _ _ r.2, getD_map_range _ _ c.2, decFp_singleton]
  by_cases h : r.divNat.divNat = c.divNat.divNat
  · rw [ite_eq_left h, ite_eq_left (by simpa [Fin.divNat, Fin.modNat] using congrArg Fin.val h),
      cast_md]
    show (elt C _ _ : ZMod R.p) = decFp R.p ((C.getD (r % _ + _ * (r / _ % _)) []).getD
      (c % _ + _ * (c / _ % _)) [])
    rw [decFp_elt]
    congr 2 <;> ring
  · rw [ite_eq_right h, ite_eq_right, Nat.cast_zero]
    intro h'
    exact h (Fin.ext (by simpa [Fin.divNat, Fin.modNat] using h'))

/-- **The list `ractL` of a generator decodes to `Rhat`** (`family:projected-equation-construction`). -/
theorem ractL_decode {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p)
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    {g : R.grp} {gk : List FMat}
    (hg : ∀ i : Fin R.t, (((g : R.Amb) i : GL _ _) : Matrix _ _ (ZMod R.p)) =
      M[R.d i, R.d i] (gk.getD i [])) :
    (M[S.a * S.b * S.field.deg, S.a * S.b * S.field.deg] (ractL R.p S gk)) = Rhat R S g := by
  show (M[S.a * S.b * S.field.deg, S.a * S.b * S.field.deg] (matMulP R.p (S.a * S.b * S.field.deg)
    (rcolL R.p S.a S.b S.field.deg (cmatL R.p (S.a * S.field.deg) S.src₁ S.coord₁ gk))
    (rrowL R.p S.a S.b S.field.deg (cmatL R.p (S.b * S.field.deg) S.src₂ S.coord₂ gk)))) = _
  rw [decMat_matMulP, rcolL_decode, rrowL_decode]
  show RcolM R.p S (M[S.a * S.field.deg, S.a * S.field.deg] (cmatL R.p (S.a * S.field.deg) S.src₁
    S.coord₁ gk)) * RrowM R.p S (M[S.b * S.field.deg, S.b * S.field.deg] (cmatL R.p
      (S.b * S.field.deg) S.src₂ S.coord₂ gk)) = _
  rw [cmatL_decode hV hp h₁ hg, cmatL_decode hV hp h₂ hg]
  rfl

end

end GroupIso.W5Cl
