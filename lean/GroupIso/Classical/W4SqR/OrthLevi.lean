import GroupIso.Classical.W4SqR.OrthCoords

/-!
# The finite Levi of a Witt decomposition

Helpers (wave 4, key `SqR`) for `GroupIso.Classical.leviGrade_compDisjoint` (`family:orthogonal-density`). In coordinates `OrthCoords` for `K^n = U ⊕ U' ⊕ W`:

* `leviHom`: `GL(m, K) → GL(n, K)`, `g ↦ Q_a g P_a + Q_b g^{-t} P_b + C` (acting as `g`, `g^{-t}`,
  `1` on `U`, `U'`, `W`); it lies in `O(Q)` and commutes with `A`, `B`; on `SL(m, K)`, `m ≥ 3`, it
  lies in `Ω(Q) = [O(Q), O(Q)]` (transvections are commutators).
* `torus_elt`: for `dim W = 2`, the commutator `z = [r_a, r_b]` of two reflections in vectors of
  `W` with `b(a, b) ≠ 0` lies in `Ω(Q)`, is trivial on `U ⊕ U'` and has no nonzero fixed vector
  in `W` (the torus `T₀` of `family:orthogonal-density`).

All proved.
-/

namespace GroupIso.W4SqR

open GroupIso.Classical Matrix Module QuadraticMap
open scoped commutatorElement

section Levi

variable {K : Type} [Field K] {n m k : ℕ} {Q : QuadraticForm K (Fin n → K)}
  {A B C : Matrix (Fin n) (Fin n) K}

theorem cross_zero {a b : ℕ} {Q₁ : Matrix (Fin n) (Fin a) K} {P₁ : Matrix (Fin a) (Fin n) K}
    {Q₂ : Matrix (Fin n) (Fin b) K} {P₂ : Matrix (Fin b) (Fin n) K} (h₁ : P₁ * Q₁ = 1)
    (h₂ : P₂ * Q₂ = 1) (h : Q₁ * P₁ * (Q₂ * P₂) = 0) : P₁ * Q₂ = 0 := by
  calc P₁ * Q₂ = P₁ * Q₁ * P₁ * Q₂ * (P₂ * Q₂) := by rw [h₁, h₂, Matrix.one_mul, Matrix.mul_one]
    _ = P₁ * (Q₁ * P₁ * (Q₂ * P₂)) * Q₂ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- The relations of the coordinates, from those of the projections. -/
structure OrthRel (X : OrthCoords Q A B C m k) : Prop where
  ab : X.Pa * X.Qb = 0
  ac : X.Pa * X.Qc = 0
  ba : X.Pb * X.Qa = 0
  bc : X.Pb * X.Qc = 0
  ca : X.Pc * X.Qa = 0
  cb : X.Pc * X.Qb = 0

theorem orthRel_of (X : OrthCoords Q A B C m k) (hAB : A * B = 0) (hAC : A * C = 0)
    (hBA : B * A = 0) (hBC : B * C = 0) (hCA : C * A = 0) (hCB : C * B = 0) : OrthRel X := by
  refine ⟨cross_zero X.ha X.hb ?_, cross_zero X.ha X.hc ?_, cross_zero X.hb X.ha ?_,
    cross_zero X.hb X.hc ?_, cross_zero X.hc X.ha ?_, cross_zero X.hc X.hb ?_⟩ <;>
  simp only [X.hA, X.hB, X.hC, hAB, hAC, hBA, hBC, hCA, hCB]

/-- The Levi matrix `Q_a g P_a + Q_b g^{-t} P_b + C`. -/
noncomputable def leviMat (X : OrthCoords Q A B C m k) (g : GL (Fin m) K) :
    Matrix (Fin n) (Fin n) K :=
  X.Qa * (g : Matrix (Fin m) (Fin m) K) * X.Pa +
    X.Qb * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ * X.Pb + C

variable (X : OrthCoords Q A B C m k)

theorem C_mul_Qa (R : OrthRel X) : C * X.Qa = 0 := by
  calc C * X.Qa = X.Qc * (X.Pc * X.Qa) := by rw [← Matrix.mul_assoc, X.hC]
    _ = 0 := by rw [R.ca, Matrix.mul_zero]
theorem C_mul_Qb (R : OrthRel X) : C * X.Qb = 0 := by
  calc C * X.Qb = X.Qc * (X.Pc * X.Qb) := by rw [← Matrix.mul_assoc, X.hC]
    _ = 0 := by rw [R.cb, Matrix.mul_zero]
theorem C_mul_Qc : C * X.Qc = X.Qc := by
  calc C * X.Qc = X.Qc * (X.Pc * X.Qc) := by rw [← Matrix.mul_assoc, X.hC]
    _ = X.Qc := by rw [X.hc, Matrix.mul_one]
theorem Pa_mul_C (R : OrthRel X) : X.Pa * C = 0 := by
  calc X.Pa * C = X.Pa * X.Qc * X.Pc := by rw [Matrix.mul_assoc, X.hC]
    _ = 0 := by rw [R.ac, Matrix.zero_mul]
theorem Pb_mul_C (R : OrthRel X) : X.Pb * C = 0 := by
  calc X.Pb * C = X.Pb * X.Qc * X.Pc := by rw [Matrix.mul_assoc, X.hC]
    _ = 0 := by rw [R.bc, Matrix.zero_mul]
theorem A_mul_Qc (R : OrthRel X) : A * X.Qc = 0 := by
  calc A * X.Qc = X.Qa * (X.Pa * X.Qc) := by rw [← Matrix.mul_assoc, X.hA]
    _ = 0 := by rw [R.ac, Matrix.mul_zero]
theorem B_mul_Qc (R : OrthRel X) : B * X.Qc = 0 := by
  calc B * X.Qc = X.Qb * (X.Pb * X.Qc) := by rw [← Matrix.mul_assoc, X.hB]
    _ = 0 := by rw [R.bc, Matrix.mul_zero]

theorem leviMat_mul (R : OrthRel X) (hCC : C * C = C) (g h : GL (Fin m) K) :
    leviMat X g * leviMat X h = leviMat X (g * h) := by
  have e1 : ((g * h)⁻¹ : GL (Fin m) K) = h⁻¹ * g⁻¹ := mul_inv_rev g h
  simp only [leviMat, e1, Units.val_mul, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add]
  have t1 : ∀ (M N : Matrix (Fin m) (Fin m) K), X.Qa * M * X.Pa * (X.Qa * N * X.Pa) =
      X.Qa * (M * N) * X.Pa := fun M N => by
    rw [show X.Qa * M * X.Pa * (X.Qa * N * X.Pa) = X.Qa * M * (X.Pa * X.Qa) * N * X.Pa by
      simp only [Matrix.mul_assoc], X.ha, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have t2 : ∀ (M N : Matrix (Fin m) (Fin m) K), X.Qb * M * X.Pb * (X.Qb * N * X.Pb) =
      X.Qb * (M * N) * X.Pb := fun M N => by
    rw [show X.Qb * M * X.Pb * (X.Qb * N * X.Pb) = X.Qb * M * (X.Pb * X.Qb) * N * X.Pb by
      simp only [Matrix.mul_assoc], X.hb, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have t3 : ∀ (M N : Matrix (Fin m) (Fin m) K), X.Qa * M * X.Pa * (X.Qb * N * X.Pb) = 0 :=
    fun M N => by
      rw [show X.Qa * M * X.Pa * (X.Qb * N * X.Pb) = X.Qa * M * (X.Pa * X.Qb) * N * X.Pb by
        simp only [Matrix.mul_assoc], R.ab]; simp
  have t4 : ∀ (M N : Matrix (Fin m) (Fin m) K), X.Qb * M * X.Pb * (X.Qa * N * X.Pa) = 0 :=
    fun M N => by
      rw [show X.Qb * M * X.Pb * (X.Qa * N * X.Pa) = X.Qb * M * (X.Pb * X.Qa) * N * X.Pa by
        simp only [Matrix.mul_assoc], R.ba]; simp
  have t5 : ∀ (M : Matrix (Fin m) (Fin m) K), X.Qa * M * X.Pa * C = 0 := fun M => by
    rw [Matrix.mul_assoc, Pa_mul_C X R, Matrix.mul_zero]
  have t6 : ∀ (M : Matrix (Fin m) (Fin m) K), X.Qb * M * X.Pb * C = 0 := fun M => by
    rw [Matrix.mul_assoc, Pb_mul_C X R, Matrix.mul_zero]
  have t7 : ∀ (M : Matrix (Fin m) (Fin m) K), C * (X.Qa * M * X.Pa) = 0 := fun M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, C_mul_Qa X R, Matrix.zero_mul, Matrix.zero_mul]
  have t8 : ∀ (M : Matrix (Fin m) (Fin m) K), C * (X.Qb * M * X.Pb) = 0 := fun M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, C_mul_Qb X R, Matrix.zero_mul, Matrix.zero_mul]
  rw [t1, t2, t3, t4, t5, t6, t7, t8, hCC]
  simp only [add_zero, zero_add]

theorem leviMat_one (hsum : A + B + C = 1) : leviMat X 1 = 1 := by
  simp only [leviMat, inv_one, Units.val_one, Matrix.transpose_one, Matrix.mul_one, X.hA, X.hB,
    hsum]

/-- The Levi embedding `GL(m, K) → GL(n, K)`. -/
noncomputable def leviHom (R : OrthRel X) (hCC : C * C = C) (hsum : A + B + C = 1) :
    GL (Fin m) K →* GL (Fin n) K where
  toFun g := ⟨leviMat X g, leviMat X g⁻¹, by rw [leviMat_mul X R hCC, mul_inv_cancel,
    leviMat_one X hsum], by rw [leviMat_mul X R hCC, inv_mul_cancel, leviMat_one X hsum]⟩
  map_one' := Units.ext (leviMat_one X hsum)
  map_mul' g h := Units.ext (leviMat_mul X R hCC g h).symm

@[simp] theorem leviHom_coe (R : OrthRel X) (hCC : C * C = C) (hsum : A + B + C = 1)
    (g : GL (Fin m) K) :
    ((leviHom X R hCC hsum g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = leviMat X g := rfl

theorem leviMat_Qa (R : OrthRel X) (g : GL (Fin m) K) :
    leviMat X g * X.Qa = X.Qa * (g : Matrix (Fin m) (Fin m) K) := by
  simp only [leviMat, Matrix.add_mul, Matrix.mul_assoc, X.ha, R.ba, C_mul_Qa X R, Matrix.mul_one,
    Matrix.mul_zero, add_zero]

theorem leviMat_Qb (R : OrthRel X) (g : GL (Fin m) K) :
    leviMat X g * X.Qb = X.Qb * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ := by
  simp only [leviMat, Matrix.add_mul, Matrix.mul_assoc, X.hb, R.ab, C_mul_Qb X R, Matrix.mul_one,
    Matrix.mul_zero, zero_add, add_zero]

theorem leviMat_Qc (R : OrthRel X) (g : GL (Fin m) K) : leviMat X g * X.Qc = X.Qc := by
  simp only [leviMat, Matrix.add_mul, Matrix.mul_assoc, R.ac, R.bc, C_mul_Qc X, Matrix.mul_zero,
    zero_add]

theorem leviMat_comm_A (R : OrthRel X) (g : GL (Fin m) K) :
    leviMat X g * A = A * leviMat X g := by
  have h1 : leviMat X g * (X.Qa * X.Pa) = X.Qa * (g : Matrix (Fin m) (Fin m) K) * X.Pa := by
    rw [← Matrix.mul_assoc, leviMat_Qa X R]
  have h2 : X.Qa * X.Pa * leviMat X g = X.Qa * (g : Matrix (Fin m) (Fin m) K) * X.Pa := by
    simp only [leviMat, Matrix.mul_add, Matrix.mul_assoc, ← Matrix.mul_assoc X.Pa, X.ha, R.ab,
      Pa_mul_C X R, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  rw [X.hA] at h1 h2
  rw [h1, h2]

theorem leviMat_comm_B (R : OrthRel X) (g : GL (Fin m) K) :
    leviMat X g * B = B * leviMat X g := by
  have h1 : leviMat X g * (X.Qb * X.Pb) =
      X.Qb * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ * X.Pb := by
    rw [← Matrix.mul_assoc, leviMat_Qb X R]
  have h2 : X.Qb * X.Pb * leviMat X g =
      X.Qb * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ * X.Pb := by
    simp only [leviMat, Matrix.mul_add, Matrix.mul_assoc, ← Matrix.mul_assoc X.Pb, X.hb, R.ba,
      Pb_mul_C X R, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [X.hB] at h1 h2
  rw [h1, h2]

/-- `Q(Q_a a + Q_b b + Q_c c) = Q(Q_c c) + a ⬝ b`. -/
theorem quad_decomp (a b : Fin m → K) (c : Fin k → K) :
    Q (X.Qa *ᵥ a + X.Qb *ᵥ b + X.Qc *ᵥ c) = Q (X.Qc *ᵥ c) + a ⬝ᵥ b := by
  rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, X.qa, X.qb, QuadraticMap.polar_add_left,
    X.pab, X.pac, X.pbc]
  ring

theorem decomp_vec (hsum : A + B + C = 1) (v : Fin n → K) :
    v = X.Qa *ᵥ (X.Pa *ᵥ v) + X.Qb *ᵥ (X.Pb *ᵥ v) + X.Qc *ᵥ (X.Pc *ᵥ v) := by
  simp only [Matrix.mulVec_mulVec, X.hA, X.hB, X.hC, ← Matrix.add_mulVec, hsum,
    Matrix.one_mulVec]

theorem leviMat_mem_oG (R : OrthRel X) (hsum : A + B + C = 1) (g : GL (Fin m) K)
    (v : Fin n → K) : Q (leviMat X g *ᵥ v) = Q v := by
  have hv := decomp_vec X hsum v
  have hL : leviMat X g *ᵥ v = X.Qa *ᵥ ((g : Matrix (Fin m) (Fin m) K) *ᵥ (X.Pa *ᵥ v)) +
      X.Qb *ᵥ (((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ (X.Pb *ᵥ v)) +
      X.Qc *ᵥ (X.Pc *ᵥ v) := by
    conv_lhs => rw [hv]
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, leviMat_Qa X R,
      leviMat_Qb X R, leviMat_Qc X R]
  rw [hL, quad_decomp]
  conv_rhs => rw [hv]
  rw [quad_decomp]
  congr 1
  rw [dot_mulVec_left, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mulVec]

theorem leviHom_mem_oG (R : OrthRel X) (hCC : C * C = C) (hsum : A + B + C = 1)
    (g : GL (Fin m) K) : leviHom X R hCC hsum g ∈ oG Q :=
  fun v => leviMat_mem_oG X R hsum g v

theorem leviHom_mem_omegaG (R : OrthRel X) (hCC : C * C = C) (hsum : A + B + C = 1)
    (hm : 3 ≤ m) {g : GL (Fin m) K} (hg : g ∈ slG K m) :
    leviHom X R hCC hsum g ∈ omegaG Q := by
  have h1 := P6bC2OrthH1.slG_le_commutator' (K := K) hm hg
  have h2 : leviHom X R hCC hsum g ∈ Subgroup.map (leviHom X R hCC hsum)
      ⁅(⊤ : Subgroup (GL (Fin m) K)), ⊤⁆ := ⟨g, h1, rfl⟩
  rw [Subgroup.map_commutator] at h2
  have h3 : (⊤ : Subgroup (GL (Fin m) K)).map (leviHom X R hCC hsum) ≤ oG Q := by
    rintro _ ⟨x, -, rfl⟩; exact leviHom_mem_oG X R hCC hsum x
  exact Subgroup.commutator_mono h3 h3 h2

end Levi

section Torus

variable {K : Type} [Field K] [CharP K 2] {n m : ℕ} {Q : QuadraticForm K (Fin n → K)}
  {A B C : Matrix (Fin n) (Fin n) K} (X : OrthCoords Q A B C m 2)

/-- **The torus element** (`family:orthogonal-density`: `T₀ = Ω(Z)` on the anisotropic plane `Z`).
For `dim W = 2`, the commutator of the reflections in `a = Q_c e₀` and `b = Q_c e₁` lies in
`Ω(Q)`, is trivial on `U ⊕ U'` (it commutes with `A` and `B` and fixes their ranges) and has no
nonzero fixed vector in `W`. -/
theorem torus_elt (hV : (ClForm.orthogonal Q).Valid) (R : OrthRel X) (hsum : A + B + C = 1)
    (haniso : ∀ z, Q (X.Qc *ᵥ z) = 0 → z = 0) :
    ∃ z : GL (Fin n) K, z ∈ omegaG Q ∧ (z : Matrix (Fin n) (Fin n) K) * A = A ∧
      A * (z : Matrix (Fin n) (Fin n) K) = A ∧ (z : Matrix (Fin n) (Fin n) K) * B = B ∧
      B * (z : Matrix (Fin n) (Fin n) K) = B ∧
      ∀ w, (z : Matrix (Fin n) (Fin n) K) *ᵥ (X.Qc *ᵥ w) = X.Qc *ᵥ w → w = 0 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  set a := X.Qc *ᵥ Pi.single 0 1 with ha_def
  set b := X.Qc *ᵥ Pi.single 1 1 with hb_def
  have hpp : ∀ v, polar Q v v = 0 := fun v => by
    rw [QuadraticMap.polar_self, two_smul, CharTwo.add_self_eq_zero]
  have hα : Q a ≠ 0 := fun h => by
    have := congrFun (haniso _ h) 0; simp at this
  have hγ : Q b ≠ 0 := fun h => by
    have := congrFun (haniso _ h) 1; simp at this
  have hW : ∀ w, X.Qc *ᵥ w = w 0 • a + w 1 • b := fun w => by
    conv_lhs => rw [show w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 by
      ext i; fin_cases i <;> simp]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  -- vectors of `W` are orthogonal to `U ⊕ U'`
  have hperp : ∀ w v, polar Q (X.Qc *ᵥ w) v = polar Q (X.Qc *ᵥ w) (X.Qc *ᵥ (X.Pc *ᵥ v)) := by
    intro w v
    conv_lhs => rw [decomp_vec X hsum v]
    rw [QuadraticMap.polar_add_right, QuadraticMap.polar_add_right,
      QuadraticMap.polar_comm Q (X.Qc *ᵥ w) (X.Qa *ᵥ (X.Pa *ᵥ v)), X.pac,
      QuadraticMap.polar_comm Q (X.Qc *ᵥ w) (X.Qb *ᵥ (X.Pb *ᵥ v)), X.pbc, zero_add, zero_add]
  have hβ : polar Q a b ≠ 0 := by
    intro hab
    have ha0 : a = 0 := by
      refine hV.1 a fun v => ?_
      rw [QuadraticMap.polarBilin_apply_apply, ha_def, hperp, hW (X.Pc *ᵥ v),
        QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_smul_right, ← ha_def, hpp, hab]
      simp
    exact hα (by rw [ha0, QuadraticMap.map_zero])
  -- the reflections
  set ra := reflGL Q a
  set rb := reflGL Q b
  have hra : ∀ y, (ra : Matrix (Fin n) (Fin n) K) *ᵥ y = y + ((Q a)⁻¹ * polar Q y a) • a :=
    fun y => reflMat_mulVec Q a y
  have hrb : ∀ y, (rb : Matrix (Fin n) (Fin n) K) *ᵥ y = y + ((Q b)⁻¹ * polar Q y b) • b :=
    fun y => reflMat_mulVec Q b y
  have hrainv : ra⁻¹ = ra := inv_eq_of_mul_eq_one_right (Units.ext (reflMat_mul_self Q a))
  have hrbinv : rb⁻¹ = rb := inv_eq_of_mul_eq_one_right (Units.ext (reflMat_mul_self Q b))
  set z : GL (Fin n) K := ⁅ra, rb⁆
  have hz : (z : Matrix (Fin n) (Fin n) K) = (ra : Matrix (Fin n) (Fin n) K) * rb * ra * rb := by
    simp only [z, commutatorElement_def, hrainv, hrbinv, Units.val_mul]
  -- `A`, `B` and the reflections
  have hpa : ∀ v, polar Q (A *ᵥ v) a = 0 := fun v => by
    rw [← X.hA, ← Matrix.mulVec_mulVec, X.pac]
  have hpb : ∀ v, polar Q (B *ᵥ v) a = 0 := fun v => by
    rw [← X.hB, ← Matrix.mulVec_mulVec, X.pbc]
  have hpa' : ∀ v, polar Q (A *ᵥ v) b = 0 := fun v => by
    rw [← X.hA, ← Matrix.mulVec_mulVec, X.pac]
  have hpb' : ∀ v, polar Q (B *ᵥ v) b = 0 := fun v => by
    rw [← X.hB, ← Matrix.mulVec_mulVec, X.pbc]
  have hAa : A *ᵥ a = 0 := by rw [ha_def, Matrix.mulVec_mulVec, A_mul_Qc X R, Matrix.zero_mulVec]
  have hAb : A *ᵥ b = 0 := by rw [hb_def, Matrix.mulVec_mulVec, A_mul_Qc X R, Matrix.zero_mulVec]
  have hBa : B *ᵥ a = 0 := by rw [ha_def, Matrix.mulVec_mulVec, B_mul_Qc X R, Matrix.zero_mulVec]
  have hBb : B *ᵥ b = 0 := by rw [hb_def, Matrix.mulVec_mulVec, B_mul_Qc X R, Matrix.zero_mulVec]
  have ext := fun {M N : Matrix (Fin n) (Fin n) K} (h : ∀ v, M *ᵥ v = N *ᵥ v) =>
    P6bC2Dens.mat_ext_mulVec' h
  have e1 : (ra : Matrix (Fin n) (Fin n) K) * A = A := ext fun v => by
    rw [← Matrix.mulVec_mulVec, hra, hpa]; simp
  have e2 : (rb : Matrix (Fin n) (Fin n) K) * A = A := ext fun v => by
    rw [← Matrix.mulVec_mulVec, hrb, hpa']; simp
  have e3 : (ra : Matrix (Fin n) (Fin n) K) * B = B := ext fun v => by
    rw [← Matrix.mulVec_mulVec, hra, hpb]; simp
  have e4 : (rb : Matrix (Fin n) (Fin n) K) * B = B := ext fun v => by
    rw [← Matrix.mulVec_mulVec, hrb, hpb']; simp
  have f1 : A * (ra : Matrix (Fin n) (Fin n) K) = A := ext fun v => by
    rw [← Matrix.mulVec_mulVec, hra, Matrix.mulVec_add, Matrix.mulVec_smul, hAa]; simp
  have f2 : A * (rb : Matrix (Fin n) (Fin n) K) = A := ext fun v => by
    rw [← Matrix.mulVec_mulVec, hrb, Matrix.mulVec_add, Matrix.mulVec_smul, hAb]; simp
  have f3 : B * (ra : Matrix (Fin n) (Fin n) K) = B := ext fun v => by
    rw [← Matrix.mulVec_mulVec, hra, Matrix.mulVec_add, Matrix.mulVec_smul, hBa]; simp
  have f4 : B * (rb : Matrix (Fin n) (Fin n) K) = B := ext fun v => by
    rw [← Matrix.mulVec_mulVec, hrb, Matrix.mulVec_add, Matrix.mulVec_smul, hBb]; simp
  refine ⟨z, Subgroup.commutator_mem_commutator (reflGL_mem Q a hα) (reflGL_mem Q b hγ), ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hz]; simp only [Matrix.mul_assoc, e1, e2]
  · rw [hz]; simp only [← Matrix.mul_assoc, f1, f2]
  · rw [hz]; simp only [Matrix.mul_assoc, e3, e4]
  · rw [hz]; simp only [← Matrix.mul_assoc, f3, f4]
  · intro w hw
    set x := X.Qc *ᵥ w
    rw [hz, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hw
    have hrara : ∀ y, (ra : Matrix (Fin n) (Fin n) K) *ᵥ ((ra : Matrix (Fin n) (Fin n) K) *ᵥ y) =
        y := fun y => by
      rw [Matrix.mulVec_mulVec, show (ra : Matrix (Fin n) (Fin n) K) * ra = 1 from
        reflMat_mul_self Q a, Matrix.one_mulVec]
    have h1 : (rb : Matrix (Fin n) (Fin n) K) *ᵥ ((ra : Matrix (Fin n) (Fin n) K) *ᵥ
        ((rb : Matrix (Fin n) (Fin n) K) *ᵥ x)) = (ra : Matrix (Fin n) (Fin n) K) *ᵥ x := by
      rw [← hrara (_ *ᵥ _), hw]
    set α := Q a
    set γ := Q b
    set β := polar Q a b
    set p := polar Q x a
    set q := polar Q x b
    have hba : polar Q b a = β := QuadraticMap.polar_comm _ _ _
    have hpa1 := congrArg (fun y => polar Q y a) h1
    have hpb1 := congrArg (fun y => polar Q y b) h1
    simp only [hra, hrb, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, smul_eq_mul,
      hpp, hba] at hpa1 hpb1
    have hq : q = 0 := by
      have : α⁻¹ * γ⁻¹ * β * β * q = 0 := by linear_combination hpb1
      simpa [hα, hγ, hβ] using this
    have hp : p = 0 := by
      have : α⁻¹ * γ⁻¹ * β * β * p = 0 := by
        linear_combination hpa1 - (γ⁻¹ * β) * hpb1 - (γ⁻¹ * β * q) * h2
      simpa [hα, hγ, hβ] using this
    have hx := hW w
    have hpx : p = w 1 * β := by
      simp only [p, x, hx, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, smul_eq_mul,
        hpp, hba, mul_zero, zero_add]
    have hqx : q = w 0 * β := by
      simp only [q, x, hx, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, smul_eq_mul,
        hpp, mul_zero, add_zero]
      rfl
    funext i
    fin_cases i
    · have : w 0 * β = 0 := by rw [← hqx, hq]
      simpa [hβ] using this
    · have : w 1 * β = 0 := by rw [← hpx, hp]
      simpa [hβ] using this

end Torus

end GroupIso.W4SqR
