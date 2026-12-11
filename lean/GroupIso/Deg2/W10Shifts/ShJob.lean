import GroupIso.Deg2.W10Shifts.ShAlg
import GroupIso.Deg2.W6Cl.ShiftDec

/-!
# The scalar-shift tuples in characteristic two: the equations of a job

For a summand whose first basic module is the `i`-th input module `V_i` or its dual, with
coordinates `P = presCoord E` (`ReprRedInst.BasicOK`), the equation matrices of
`W10Shifts/ShAlg.lean` (`family:projected-equation-construction`):

* `presCoord_uMatC`: `P (uMatC X C · v) = (X C⁻¹) · P v` for an invertible matrix `C` over the
  summand field;
* `eqn_of_conj`: if `ρ(g) (X C⁻¹) = ((Y + Z) C⁻¹) ρ(g)` (a matrix equation modulo the shift
  `Z C⁻¹`), then `N = g_i` satisfies `N U_X = (U_Y + U_Z) N` for the equation matrices (transposed
  for a dual module);
* `comm_of_conj`: if `Z C⁻¹` commutes with `ρ(D)`, the equation matrix `U_Z` commutes with `D` on
  `V_i`;
* `uMatC_inj`: `U_Z` determines `Z`.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W6Cl Deg2.Alg2.FpA

noncomputable section

/-- The action matrix `G` of `g` on the coordinates (`g_i` or its contragredient). -/
def gAct (R : ReprRedInst) (i : ℕ) (δ : Bool) (g : R.grp) :
    Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p) :=
  ((if δ then dualHomR (R.d i) (R.natGL i g) else R.natGL i g : GL (Fin (R.d i)) (ZMod R.p)) :
    Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))

section Coord

variable {R : ReprRedInst} {S : SumPres} {i : ℕ} {δ : Bool} {ρ : R.grp →* GL (Fin S.a) S.L}
  (hB : R.BasicOK S.field S.a (some (i, δ)) S.coord₁ ρ)
include hB

theorem presCoord_inj : Function.Injective
    (presCoord S.field S.a S.coord₁ : (Fin (R.d i) → ZMod R.p) → Fin S.a → S.L) :=
  hB.2.1.1

theorem presCoord_surj : Function.Surjective
    (presCoord S.field S.a S.coord₁ : (Fin (R.d i) → ZMod R.p) → Fin S.a → S.L) :=
  hB.2.1.2

end Coord

variable {R : ReprRedInst} [hR : Fact R.p.Prime] {S : SumPres} [Fact S.field.p.Prime]
  [Fact (Irreducible S.field.toPoly)] (hV : S.field.Valid)
  (hp : S.field.p = R.p) {i : ℕ} {δ : Bool} {ρ : R.grp →* GL (Fin S.a) S.L}
  (hB : R.BasicOK S.field S.a (some (i, δ)) S.coord₁ ρ)

local notation "MD[" A "]" => decMat (decFp R.p) (R.d i) (R.d i) A
local notation "dL[" A "]" => decMat S.field.dec S.a S.a A

include hV hp hB

omit [Fact (Irreducible S.field.toPoly)] [Fact S.field.p.Prime] hB in
theorem cvec_castv_inj' {D : ℕ} (hD : D = S.a * S.field.deg) (w w' : Fin D → ZMod R.p)
    (h : cvec R.p S S.a (castv hD w) = cvec R.p S S.a (castv hD w')) : w = w' :=
  castv_injective _ (cvec_injective hV hp S.a h)

/-- Left multiplication by an invertible matrix is invertible over `F_p`. -/
theorem lmul_isUnit (C : FMat) (hC : IsUnit dL[C]) :
    IsUnit (MD[lmulMat S.field.p S.field.poly (R.d i) (degL S) C]) := by
  have hD := dim_eq_of_basicOK hV hp hB
  have key : Function.Injective (MD[lmulMat S.field.p S.field.poly (R.d i) (degL S) C]).mulVec := by
    intro w w' h
    refine cvec_castv_inj' hV hp hD w w' ?_
    have h1 := cvec_lmulMat hV hp hD C w
    have h2 := cvec_lmulMat hV hp hD C w'
    have h3 : dL[C] *ᵥ cvec R.p S S.a (castv hD w) = dL[C] *ᵥ cvec R.p S S.a (castv hD w') := by
      rw [← h1, ← h2, h]
    have hinj : Function.Injective (dL[C]).mulVec := mulVec_injective_iff_isUnit.2 hC
    exact hinj h3
  exact mulVec_injective_iff_isUnit.1 key

theorem cvec_lmulInv (C : FMat) (hC : IsUnit dL[C]) (w : Fin (R.d i) → ZMod R.p) :
    cvec R.p S S.a (castv (dim_eq_of_basicOK hV hp hB)
        (MD[matInvP R.p (R.d i) (lmulMat S.field.p S.field.poly (R.d i) (degL S) C)] *ᵥ w)) =
      (dL[C])⁻¹ *ᵥ cvec R.p S S.a (castv (dim_eq_of_basicOK hV hp hB) w) := by
  have hD := dim_eq_of_basicOK hV hp hB
  have hU := lmul_isUnit hV hp hB C hC
  have hinv : MD[matInvP R.p (R.d i) (lmulMat S.field.p S.field.poly (R.d i) (degL S) C)] =
      (MD[lmulMat S.field.p S.field.poly (R.d i) (degL S) C])⁻¹ :=
    decMat_matInvP _ _ (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hU))
  rw [hinv]
  set u := (MD[lmulMat S.field.p S.field.poly (R.d i) (degL S) C])⁻¹ *ᵥ w
  have hw : MD[lmulMat S.field.p S.field.poly (R.d i) (degL S) C] *ᵥ u = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hU), one_mulVec]
  have h1 := cvec_lmulMat hV hp hD C u
  rw [hw] at h1
  rw [h1, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hC), one_mulVec]

/-- **The equation matrix**: `P (uMatC X C · v) = (X C⁻¹) · P v`. -/
theorem presCoord_uMatC (X C : FMat) (hC : IsUnit dL[C]) (v : Fin (R.d i) → ZMod R.p) :
    presCoord S.field S.a S.coord₁ (MD[uMatC R.p (R.d i) S X C] *ᵥ v) =
      (dL[X] * (dL[C])⁻¹) *ᵥ presCoord S.field S.a S.coord₁ v := by
  have hD := dim_eq_of_basicOK hV hp hB
  have hE := coordD_isUnit hV hp hB
  have hinv : MD[matInvP R.p (R.d i) S.coord₁] = (MD[S.coord₁])⁻¹ :=
    decMat_matInvP _ _ (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hE))
  rw [uMatC, decMat_matMulP, decMat_matMulP, decMat_matMulP, hinv, presCoord_eq_castv hV hp hB,
    presCoord_eq_castv hV hp hB, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_mulVec (M := MD[S.coord₁]), mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hE),
    one_mulVec, cvec_lmulMat hV hp hD X, cvec_lmulInv hV hp hB C hC, mulVec_mulVec]

omit hV hp in
theorem presCoord_gAct (g : R.grp) (v : Fin (R.d i) → ZMod R.p) :
    presCoord S.field S.a S.coord₁ (gAct R i δ g *ᵥ v) =
      ((ρ g : GL _ _) : Matrix (Fin S.a) (Fin S.a) S.L) *ᵥ presCoord S.field S.a S.coord₁ v :=
  hB.2.2 g v

omit [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)] hV hp hB in
/-- From the equation of `G = gAct g` to the equation of `N = g_i` (transposed for a dual). -/
theorem natGL_eqn_of_gAct (g : R.grp) (A B : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))
    (h : gAct R i δ g * A = B * gAct R i δ g) :
    ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *
        (if δ then Aᵀ else A) =
      (if δ then Bᵀ else B) * ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) := by
  set N := ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))
  cases δ with
  | false => simpa [gAct] using h
  | true =>
    simp only [gAct, ite_true] at h ⊢
    set Gi := (((R.natGL i g)⁻¹ : GL (Fin (R.d i)) (ZMod R.p)) :
      Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))
    have hG : ((dualHomR (R.d i) (R.natGL i g) : GL (Fin (R.d i)) (ZMod R.p)) :
        Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) = Giᵀ := rfl
    have hNGi : N * Gi = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hGiN : Gi * N = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hG] at h
    have h2 := congrArg Matrix.transpose h
    simp only [transpose_mul, transpose_transpose] at h2
    -- `Aᵀ Gi = Gi Bᵀ`
    calc N * Aᵀ = N * Aᵀ * (Gi * N) := by rw [hGiN, Matrix.mul_one]
      _ = N * (Aᵀ * Gi) * N := by simp only [Matrix.mul_assoc]
      _ = N * (Gi * Bᵀ) * N := by rw [h2]
      _ = Bᵀ * N := by rw [← Matrix.mul_assoc, hNGi, Matrix.one_mul]

/-- **The realized element solves the equation of a job**: if
`ρ(g) (X C⁻¹) = ((Y + Z) C⁻¹) ρ(g)`, then `N U_X = (U_Y + U_Z) N`. -/
theorem eqn_of_conj (X Y Z C : FMat) (hC : IsUnit dL[C]) (g : R.grp)
    (h : ((ρ g : GL _ _) : Matrix (Fin S.a) (Fin S.a) S.L) * (dL[X] * (dL[C])⁻¹) =
      ((dL[Y] + dL[Z]) * (dL[C])⁻¹) * ((ρ g : GL _ _) : Matrix (Fin S.a) (Fin S.a) S.L)) :
    ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *
        MD[trIf R.p (R.d i) δ (uMatC R.p (R.d i) S X C)] =
      (MD[trIf R.p (R.d i) δ (uMatC R.p (R.d i) S Y C)] +
        MD[trIf R.p (R.d i) δ (uMatC R.p (R.d i) S Z C)]) *
        ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) := by
  have hG : gAct R i δ g * MD[uMatC R.p (R.d i) S X C] =
      (MD[uMatC R.p (R.d i) S Y C] + MD[uMatC R.p (R.d i) S Z C]) * gAct R i δ g := by
    refine GroupIso.W5Cl.matrix_eq_of_mulVec fun v => presCoord_inj hB ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, presCoord_gAct hB, presCoord_uMatC hV hp hB X C hC,
      add_mulVec, presCoord_add hp, presCoord_uMatC hV hp hB Y C hC,
      presCoord_uMatC hV hp hB Z C hC, presCoord_gAct hB, mulVec_mulVec, h, ← add_mulVec,
      ← Matrix.add_mul, mulVec_mulVec]
  have := natGL_eqn_of_gAct g _ _ hG
  rw [trIf_decode, trIf_decode, trIf_decode]
  convert this using 2
  split_ifs <;> simp [transpose_add]

/-- **The shift matrix commutes with `D`** when `Z C⁻¹` commutes with `ρ(D)`. -/
theorem comm_of_conj (Z C : FMat) (hC : IsUnit dL[C]) (g : R.grp)
    (h : ((ρ g : GL _ _) : Matrix (Fin S.a) (Fin S.a) S.L) * (dL[Z] * (dL[C])⁻¹) =
      (dL[Z] * (dL[C])⁻¹) * ((ρ g : GL _ _) : Matrix (Fin S.a) (Fin S.a) S.L)) :
    ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *
        MD[trIf R.p (R.d i) δ (uMatC R.p (R.d i) S Z C)] =
      MD[trIf R.p (R.d i) δ (uMatC R.p (R.d i) S Z C)] *
        ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) := by
  have hG : gAct R i δ g * MD[uMatC R.p (R.d i) S Z C] =
      MD[uMatC R.p (R.d i) S Z C] * gAct R i δ g := by
    refine GroupIso.W5Cl.matrix_eq_of_mulVec fun v => presCoord_inj hB ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, presCoord_gAct hB, presCoord_uMatC hV hp hB Z C hC,
      presCoord_uMatC hV hp hB Z C hC, presCoord_gAct hB, mulVec_mulVec, h, mulVec_mulVec]
  have := natGL_eqn_of_gAct g _ _ hG
  rw [trIf_decode]
  exact this

/-- **The shift matrix determines the shift.** -/
theorem uMatC_inj (Z Z' C : FMat) (hC : IsUnit dL[C])
    (h : MD[trIf R.p (R.d i) δ (uMatC R.p (R.d i) S Z C)] =
      MD[trIf R.p (R.d i) δ (uMatC R.p (R.d i) S Z' C)]) : dL[Z] = dL[Z'] := by
  rw [trIf_decode, trIf_decode] at h
  have h' : MD[uMatC R.p (R.d i) S Z C] = MD[uMatC R.p (R.d i) S Z' C] := by
    split_ifs at h with hd
    · exact Matrix.transpose_injective h
    · exact h
  have hm : dL[Z] * (dL[C])⁻¹ = dL[Z'] * (dL[C])⁻¹ := by
    refine GroupIso.W5Cl.matrix_eq_of_mulVec fun w => ?_
    obtain ⟨v, rfl⟩ := presCoord_surj hB w
    rw [← presCoord_uMatC hV hp hB Z C hC, ← presCoord_uMatC hV hp hB Z' C hC, h']
  have hCu := (isUnit_iff_isUnit_det _).1 hC
  calc dL[Z] = dL[Z] * (dL[C])⁻¹ * dL[C] := by
        rw [Matrix.mul_assoc, nonsing_inv_mul _ hCu, Matrix.mul_one]
    _ = dL[Z'] := by rw [hm, Matrix.mul_assoc, nonsing_inv_mul _ hCu, Matrix.mul_one]

end

end GroupIso.W10Shifts
