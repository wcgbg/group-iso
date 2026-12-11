import GroupIso.Deg2.W5Cl.FixedData
import GroupIso.Deg2.W5Cl.Index
import GroupIso.Deg2.W5Cl.Joint

/-!
# The action of the ambient group on a square summand

The paper uses "the actions of the containing full classical groups on the target coordinates"
(`family:projected-equation-construction`): for a coset `aS` returned by the form solver, `S` acts on a symplectic
summand `T = V ⊗ V` and `δ(s) = ℓ(sY - Y)`. In the Lean model the target
model carries only the action of `D`; this file extends it to the ambient group `gInv` (the
elements of `∏_i GL(V_i)` preserving every bilinear form on `W⁺` preserved by `D`).

* `gsA`, `CmatA`, `RhatA S h`: the matrices `E h_src E⁻¹` of `h ∈ ∏_i GL(V_i)` on the basic
  modules of a summand and of its action on the first copy (`W5Cl.Rhat` for `h ∈ D`,
  `RhatA_eq_Rhat`); `ractL_decodeA`: the list `ractL` of the matrices of `h` decodes to `RhatA h`.
* `exists_linA`: an element `h ∈ gInv` acts `L`-linearly on a basic module `V ≅ L^a` (it preserves
  the `D`-invariant forms `C_λ J` of the field multiplications `C_λ`, `family:projected-equation-construction`):
  `P(h_src v) = A P(v)` for an `L`-matrix `A`; `Coord_RhatA`: then `h` acts on the first copy of a
  square summand by `Y ↦ A Y Aᵀ`.
* `linA_form`: `A` preserves the `D`-invariant form `J` of the summand (its `F_p`-coordinates are
  `D`-invariant forms on `W⁺`, `family:projected-equation-construction`).
* `ellMat_conj`: "`ℓ` is invariant under the symplectic group":
  `ℓ(A α Aᵀ) = ℓ(α)` for `α ∈ A = im(1 + τ)` and `Aᵀ J A = J`.
-/

namespace GroupIso.W9Forms

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA

noncomputable section

variable {R : ReprRedInst}

local notation "M[" n ", " m "] " A => decMat (decFp R.p) n m A

/-! ### The matrices of an element of the ambient group -/

/-- The matrix of `h` on the source of a basic module (as `W5Cl.gsM`, for any `h`). -/
def gsA (src : Option (ℕ × Bool)) (h : R.Amb) (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod R.p) :=
  match src with
  | none => 1
  | some (i, δ) => if hi : i < R.t then castM R n (blkL R h (some (⟨i, hi⟩, δ))) else 1

/-- The matrix `E h_src E⁻¹` of `h` on a basic module. -/
def CmatA (n : ℕ) (E : FMat) (src : Option (ℕ × Bool)) (h : R.Amb) :
    Matrix (Fin n) (Fin n) (ZMod R.p) :=
  match src with
  | none => 1
  | some _ => (M[n, n] E) * gsA src h n * (M[n, n] E)⁻¹

/-- The matrix of `h` on the first copy of the summand `S`. -/
def RhatA (S : SumPres) (h : R.Amb) :
    Matrix (Fin (S.a * S.b * S.field.deg)) (Fin (S.a * S.b * S.field.deg)) (ZMod R.p) :=
  RcolM R.p S (CmatA (S.a * S.field.deg) S.coord₁ S.src₁ h) *
    RrowM R.p S (CmatA (S.b * S.field.deg) S.coord₂ S.src₂ h)

variable [hR : Fact R.p.Prime]

omit hR in
theorem gsA_eq_gsM {i : ℕ} (hi : i < R.t) (δ : Bool) (g : R.grp) (n : ℕ) :
    gsA (some (i, δ)) (g : R.Amb) n = gsM R (some (i, δ)) g n := by
  simp only [gsA, gsM]
  rw [dite_eq_left hi, blkL_some hi]

theorem CmatA_eq_Cmat {a : ℕ} {src : Option (ℕ × Bool)} {E : FMat} {S : SumPres}
    {ρ : R.grp →* GL (Fin a) S.L} (hB : R.BasicOK S.field a src E ρ) (g : R.grp) (n : ℕ) :
    CmatA n E src (g : R.Amb) = Cmat R n E src g := by
  rcases src with _ | ⟨i, δ⟩
  · rfl
  · simp only [CmatA, Cmat, gsA_eq_gsM hB.1]

/-- **The extended action agrees with the action of `D`.** -/
theorem RhatA_eq_Rhat {S : SumPres} {ρ₁ : R.grp →* GL (Fin S.a) S.L}
    {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    (g : R.grp) : RhatA S (g : R.Amb) = Rhat R S g := by
  simp only [RhatA, Rhat, CmatA_eq_Cmat h₁, CmatA_eq_Cmat h₂]

theorem cmatL_decodeA {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p) {a : ℕ}
    {src : Option (ℕ × Bool)} {E : FMat} {ρ : R.grp →* GL (Fin a) S.L}
    (hB : R.BasicOK S.field a src E ρ) {h : R.Amb} {gk : List FMat}
    (hg : Deg2.W3Cl.TupRep R gk h) :
    (M[a * S.field.deg, a * S.field.deg] (cmatL R.p (a * S.field.deg) src E gk)) =
      CmatA (a * S.field.deg) E src h := by
  rcases src with _ | ⟨i, δ⟩
  · simp [cmatL, CmatA, decMat_idMatP]
  have hd := dim_eq_of_basicOK hV hp hB
  have hE := coordMat_isUnit hV hp hB
  obtain ⟨hi, -, -⟩ := hB
  have hgi : ((h ⟨i, hi⟩ : GL _ _) : Matrix _ _ (ZMod R.p)) = M[R.d i, R.d i] (gk.getD i []) :=
    hg ⟨i, hi⟩
  simp only [cmatL, Option.elim, CmatA, gsA]
  rw [dite_eq_left hi]
  rw [decMat_matMulP, decMat_matMulP, decMat_matInvP _ _ (mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).1 hE))]
  congr 2
  rcases δ with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte, blkL]
    exact (castM_eq hd _ _ hgi).symm
  · simp only [↓reduceIte, blkL]
    have hM : ((dualHomR (R.d i) (h ⟨i, hi⟩) : GL _ _) : Matrix _ _ (ZMod R.p)) =
        M[R.d i, R.d i] (transL R.p (R.d i) (matInvP R.p (R.d i) (gk.getD i []))) := by
      rw [transL_decode, decMat_matInvP _ _ (B := ((h ⟨i, hi⟩)⁻¹ : GL _ _)) (by
        rw [← hgi, ← Units.val_mul, mul_inv_cancel, Units.val_one]), ← hgi]
      simp only [dualHomR, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk, Matrix.coe_units_inv]
    rw [castM_eq hd _ _ hM, hd]

/-- **The list `ractL` of the matrices of `h` decodes to `RhatA h`.** -/
theorem ractL_decodeA {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p)
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    {h : R.Amb} {gk : List FMat} (hg : Deg2.W3Cl.TupRep R gk h) :
    (M[S.a * S.b * S.field.deg, S.a * S.b * S.field.deg] (ractL R.p S gk)) = RhatA S h := by
  show (M[S.a * S.b * S.field.deg, S.a * S.b * S.field.deg] (matMulP R.p (S.a * S.b * S.field.deg)
    (rcolL R.p S.a S.b S.field.deg (cmatL R.p (S.a * S.field.deg) S.src₁ S.coord₁ gk))
    (rrowL R.p S.a S.b S.field.deg (cmatL R.p (S.b * S.field.deg) S.src₂ S.coord₂ gk)))) = _
  rw [decMat_matMulP, rcolL_decode, rrowL_decode]
  show RcolM R.p S (M[S.a * S.field.deg, S.a * S.field.deg] (cmatL R.p (S.a * S.field.deg) S.src₁
    S.coord₁ gk)) * RrowM R.p S (M[S.b * S.field.deg, S.b * S.field.deg] (cmatL R.p
      (S.b * S.field.deg) S.src₂ S.coord₂ gk)) = _
  rw [cmatL_decodeA hV hp h₁ hg, cmatL_decodeA hV hp h₂ hg]
  rfl

/-! ### The action of an element intertwining a basic module -/

/-- **The coordinate matrix of `h` on a basic module** (as `W5Cl.Cmat_spec`): if
`P(h_src v) = A P(v)` for the coordinate map `P`, then `CmatA h` is the matrix of `A` in
power-basis coordinates. -/
theorem CmatA_spec {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p) {a : ℕ}
    {i : ℕ} {δ : Bool} {E : FMat} (hi : i < R.t)
    (hbij : Function.Bijective (presCoord S.field a E : (Fin (R.d i) → ZMod R.p) → Fin a → S.L))
    {h : R.Amb} {A : Matrix (Fin a) (Fin a) S.L}
    (hA : ∀ v, presCoord S.field a E (blkL R h (some (⟨i, hi⟩, δ)) *ᵥ v) =
      A *ᵥ presCoord S.field a E v) (w : Fin (a * S.field.deg) → ZMod R.p) :
    cvec R.p S a (CmatA (a * S.field.deg) E (some (i, δ)) h *ᵥ w) = A *ᵥ cvec R.p S a w := by
  have hd : R.d i = a * S.field.deg := by
    have h1 := Nat.card_congr (Equiv.ofBijective _ hbij)
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin, natCard_K hV, hp,
      ← pow_mul] at h1
    have := Nat.pow_right_injective hR.out.two_le h1
    rw [this, mul_comm]
  set E'' := decMat (decFp R.p) (a * S.field.deg) (R.d i) E
  set E' := decMat (decFp R.p) (a * S.field.deg) (a * S.field.deg) E
  have hE'' : Function.Injective (fun v => E'' *ᵥ v) := by
    intro v v' h
    apply hbij.1
    simp only [presCoord_eq]
    exact congrArg (cvec R.p S a) h
  have hcast : ∀ v' : Fin (a * S.field.deg) → ZMod R.p,
      E' *ᵥ v' = E'' *ᵥ fun c => v' (Fin.cast hd c) :=
    fun v' => (decMat_mulVec_cast hd E v').symm
  have hE' : IsUnit E' := by
    rw [← mulVec_injective_iff_isUnit]
    intro v v' h
    rw [hcast, hcast] at h
    have := hE'' h
    funext r
    have := congrFun this (Fin.cast hd.symm r)
    simpa using this
  have hEinv : E' * E'⁻¹ = 1 := mul_nonsing_inv E' ((isUnit_iff_isUnit_det E').1 hE')
  set v : Fin (R.d i) → ZMod R.p := fun c => (E'⁻¹ *ᵥ w) (Fin.cast hd c)
  have hv : E'' *ᵥ v = w := by
    rw [← hcast, mulVec_mulVec, hEinv, one_mulVec]
  have hC : CmatA (a * S.field.deg) E (some (i, δ)) h *ᵥ w =
      E'' *ᵥ (blkL R h (some (⟨i, hi⟩, δ)) *ᵥ v) := by
    simp only [CmatA, gsA]
    rw [dite_eq_left hi, ← mulVec_mulVec, ← mulVec_mulVec, castM_mulVec hd, hcast]
    congr 1
  rw [hC, ← presCoord_eq, hA v, presCoord_eq, hv]

omit hR in
/-- **The action of `h` on the first copy**, given its matrices on the basic modules. -/
theorem Coord_RhatA {S : SumPres} {h : R.Amb} {A₁ : Matrix (Fin S.a) (Fin S.a) S.L}
    {A₂ : Matrix (Fin S.b) (Fin S.b) S.L}
    (hC₁ : ∀ w, cvec R.p S S.a (CmatA (S.a * S.field.deg) S.coord₁ S.src₁ h *ᵥ w) =
      A₁ *ᵥ cvec R.p S S.a w)
    (hC₂ : ∀ w, cvec R.p S S.b (CmatA (S.b * S.field.deg) S.coord₂ S.src₂ h *ᵥ w) =
      A₂ *ᵥ cvec R.p S S.b w) (u : Fin (S.a * S.b * S.field.deg) → ZMod R.p) :
    Coord R.p S (RhatA S h *ᵥ u) = A₁ * Coord R.p S u * A₂ᵀ := by
  rw [RhatA, ← mulVec_mulVec, Coord_RcolM R.p S hC₁, Coord_RrowM R.p S hC₂, Matrix.mul_assoc]

/-! ### Linearity over the summand field -/

theorem blkL_dual_mul (h : R.Amb) (i : Fin R.t) (δ : Bool) :
    (blkL R h (some (i, !δ)))ᵀ * blkL R h (some (i, δ)) = 1 ∧
      blkL R h (some (i, δ)) * (blkL R h (some (i, !δ)))ᵀ = 1 := by
  have h1 : (((h i)⁻¹ : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *
      ((h i : GL _ _) : Matrix _ _ _) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : ((h i : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *
      (((h i)⁻¹ : GL _ _) : Matrix _ _ _) = 1 := by rw [← Units.val_mul, mul_inv_cancel,
          Units.val_one]
  rcases δ with _ | _
  · change (((h i)⁻¹ : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))ᵀᵀ *
        ((h i : GL _ _) : Matrix _ _ _) = 1 ∧
      ((h i : GL _ _) : Matrix _ _ _) * (((h i)⁻¹ : GL _ _) :
        Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))ᵀᵀ = 1
    rw [transpose_transpose]
    exact ⟨h1, h2⟩
  · change ((h i : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))ᵀ *
        (((h i)⁻¹ : GL _ _) : Matrix _ _ _)ᵀ = 1 ∧
      (((h i)⁻¹ : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))ᵀ *
        ((h i : GL _ _) : Matrix _ _ _)ᵀ = 1
    rw [← transpose_mul, ← transpose_mul, h1, h2, transpose_one]
    exact ⟨rfl, rfl⟩

/-- A matrix on the block `V_s × V_{s'}` (`s'` the dual of `s`) is preserved by `g` exactly when
it commutes with the action of `g` on `V_s`. -/
theorem pres_comm_iff' (g : R.Amb) (i : Fin R.t) (δ : Bool)
    (C : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) :
    Pres R g (single R (some (i, δ)) (some (i, !δ)) C) ↔
      blkL R g (some (i, δ)) * C = C * blkL R g (some (i, δ)) := by
  rw [pres_single_iff]
  obtain ⟨h1, h2⟩ := blkL_dual_mul g i δ
  constructor
  · intro h
    calc blkL R g (some (i, δ)) * C
        = blkL R g (some (i, δ)) * C * (blkL R g (some (i, !δ)))ᵀ * blkL R g (some (i, δ)) := by
          rw [Matrix.mul_assoc _ (blkL R g (some (i, !δ)))ᵀ, h1, Matrix.mul_one]
      _ = _ := by rw [h]
  · intro h
    rw [h, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- A matrix on the block `V_{s'} × V_{s'}` is preserved by `g` exactly when the bilinear form it
defines on `V_s` is preserved by the action of `g` on `V_s`. -/
theorem pres_form_iff' (g : R.Amb) (i : Fin R.t) (δ : Bool)
    (B : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) :
    Pres R g (single R (some (i, !δ)) (some (i, !δ)) B) ↔
      ∀ u v, (blkL R g (some (i, δ)) *ᵥ u) ⬝ᵥ B *ᵥ (blkL R g (some (i, δ)) *ᵥ v) =
        u ⬝ᵥ B *ᵥ v := by
  rw [pres_single_iff]
  simp only [form_mulVec]
  obtain ⟨h1, h2⟩ := blkL_dual_mul g i δ
  set G := blkL R g (some (i, δ))
  set H := blkL R g (some (i, !δ))
  constructor
  · intro h u v
    congr 2
    calc Gᵀ * B * G = Gᵀ * (H * B * Hᵀ) * G := by rw [h]
      _ = (Hᵀ * G)ᵀ * B * (Hᵀ * G) := by simp only [transpose_mul, transpose_transpose,
          Matrix.mul_assoc]
      _ = B := by rw [h1, transpose_one, Matrix.one_mul, Matrix.mul_one]
  · intro h
    have hB : Gᵀ * B * G = B := matrix_eq_of_form h
    calc H * B * Hᵀ = H * (Gᵀ * B * G) * Hᵀ := by rw [hB]
      _ = (G * Hᵀ)ᵀ * B * (G * Hᵀ) := by simp only [transpose_mul, transpose_transpose,
          Matrix.mul_assoc]
      _ = B := by rw [h2, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- **An element of `gInv` acts linearly over the summand field on a basic module** (`family:projected-equation-construction`: the forms `C_λ J` of the field multiplications `C_λ = P⁻¹ ∘ (λ ·) ∘ P`, which commute
with `D`, are preserved): `P(h_src v) = A P(v)` for an `L`-matrix `A`. -/
theorem exists_linA {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p) {a i : ℕ}
    {δ : Bool} {E : FMat} {ρ : R.grp →* GL (Fin a) S.L} (hB : R.BasicOK S.field a (some (i, δ)) E ρ)
    {h : R.Amb} (hh : h ∈ gInv R) :
    ∃ A : Matrix (Fin a) (Fin a) S.L, ∀ v, presCoord S.field a E
      (blkL R h (some (⟨i, hB.1⟩, δ)) *ᵥ v) = A *ᵥ presCoord S.field a E v := by
  obtain ⟨hi, hbij, hint⟩ := hB
  rcases S with ⟨⟨q, poly⟩, a', b', src₁, coord₁, src₂, coord₂, kind, form⟩
  simp only at hp
  subst hp
  set P := LinearEquiv.ofBijective (presLin R.p poly a (R.d i) E) hbij with hPdef
  have hPv : ∀ v, P v = presCoord ⟨R.p, poly⟩ a E v := fun v => rfl
  have hint' : ∀ (g : R.grp) v, P (blkL R (g : R.Amb) (some (⟨i, hi⟩, δ)) *ᵥ v) =
      ((ρ g : GL _ _) : Matrix _ _ _) *ᵥ P v := by
    intro g v
    rw [blkL_some hi, hPv, hPv]
    exact hint g v
  let Cm : (FieldPres.mk R.p poly).K → (Fin (R.d i) → ZMod R.p) →+ (Fin (R.d i) → ZMod R.p) :=
    fun c => AddMonoidHom.mk' (fun v => P.symm (c • P v)) (fun v w => by
      simp only [map_add, smul_add])
  have hD : ∀ c, DInv R (single R (some (⟨i, hi⟩, δ)) (some (⟨i, hi⟩, !δ)) (addMat (Cm c))) := by
    intro c g hg
    rw [pres_comm_iff']
    refine matrix_eq_of_mulVec fun u => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, addMat_mulVec, addMat_mulVec]
    apply P.injective
    simp only [Cm, AddMonoidHom.mk'_apply, LinearEquiv.apply_symm_apply]
    rw [show g = ((⟨g, hg⟩ : R.grp) : R.Amb) from rfl, hint', hint',
      LinearEquiv.apply_symm_apply, mulVec_smul]
  have hcomm : ∀ (c : (FieldPres.mk R.p poly).K) v,
      blkL R h (some (⟨i, hi⟩, δ)) *ᵥ P.symm (c • P v) =
      P.symm (c • P (blkL R h (some (⟨i, hi⟩, δ)) *ᵥ v)) := by
    intro c v
    have h1 := (pres_comm_iff' h ⟨i, hi⟩ δ _).1 (hh _ (hD c))
    have h2 := congrArg (· *ᵥ v) h1
    simpa only [← mulVec_mulVec, addMat_mulVec, Cm, AddMonoidHom.mk'_apply] using h2
  let T : (Fin a → (FieldPres.mk R.p poly).K) →ₗ[(FieldPres.mk R.p poly).K]
      (Fin a → (FieldPres.mk R.p poly).K) :=
    { toFun := fun x => P (blkL R h (some (⟨i, hi⟩, δ)) *ᵥ P.symm x)
      map_add' := fun x y => by simp only [map_add, mulVec_add]
      map_smul' := fun c x => by
        have := hcomm c (P.symm x)
        rw [LinearEquiv.apply_symm_apply] at this
        simp only [RingHom.id_apply]
        rw [this, LinearEquiv.apply_symm_apply] }
  refine ⟨LinearMap.toMatrix' T, fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, ← hPv, ← hPv]
  simp only [T, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply]

/-- **The matrix `A` preserves the invariant form `J` of the summand** (`family:projected-equation-construction`: the
`F_p`-coordinates `ℓ(P u · J P v)` of `J` are `D`-invariant forms on `W⁺`, and they separate the
points of `L`). -/
theorem linA_form {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p) {a i : ℕ}
    {δ : Bool} {E : FMat} {ρ : R.grp →* GL (Fin a) S.L} (hB : R.BasicOK S.field a (some (i, δ)) E ρ)
    {J : Matrix (Fin a) (Fin a) S.L}
    (hJ : ∀ g, ((ρ g : GL _ _) : Matrix (Fin a) (Fin a) S.L)ᵀ * J * ((ρ g : GL _ _) : Matrix _ _
        _) =
      J)
    {h : R.Amb} (hh : h ∈ gInv R) {A : Matrix (Fin a) (Fin a) S.L}
    (hA : ∀ v, presCoord S.field a E (blkL R h (some (⟨i, hB.1⟩, δ)) *ᵥ v) =
      A *ᵥ presCoord S.field a E v) :
    Aᵀ * J * A = J := by
  obtain ⟨hi, hbij, hint⟩ := hB
  rcases S with ⟨⟨q, poly⟩, a', b', src₁, coord₁, src₂, coord₂, kind, form⟩
  simp only at hp
  subst hp
  have : Fact (Irreducible (FieldPres.toPoly ⟨R.p, poly⟩)) := ⟨hV.irreducible⟩
  have : CharP (FieldPres.mk R.p poly).K R.p :=
    charP_of_injective_algebraMap (algebraMap (ZMod R.p) _).injective R.p
  set P := LinearEquiv.ofBijective (presLin R.p poly a (R.d i) E) hbij with hPdef
  have hPv : ∀ v, P v = presCoord ⟨R.p, poly⟩ a E v := fun v => rfl
  have hint' : ∀ (g : R.grp) v, P (blkL R (g : R.Amb) (some (⟨i, hi⟩, δ)) *ᵥ v) =
      ((ρ g : GL _ _) : Matrix _ _ _) *ᵥ P v := by
    intro g v
    rw [blkL_some hi, hPv, hPv]
    exact hint g v
  have hA' : ∀ v, P (blkL R h (some (⟨i, hi⟩, δ)) *ᵥ v) = A *ᵥ P v := fun v => hA v
  let f : ((FieldPres.mk R.p poly).K →+ ZMod R.p) →
      (Fin (R.d i) → ZMod R.p) →+ (Fin (R.d i) → ZMod R.p) →+ ZMod R.p :=
    fun ℓ => AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun v => ℓ (P u ⬝ᵥ J *ᵥ P v))
      (fun v w => by simp only [map_add, mulVec_add, dotProduct_add]))
      (fun u u' => AddMonoidHom.ext fun v => by simp [add_dotProduct])
  have hD : ∀ ℓ, DInv R (single R (some (⟨i, hi⟩, !δ)) (some (⟨i, hi⟩, !δ)) (addGram (f ℓ))) := by
    intro ℓ g hg
    rw [pres_form_iff']
    intro u v
    rw [addGram_apply, addGram_apply]
    simp only [f, AddMonoidHom.mk'_apply]
    rw [show g = ((⟨g, hg⟩ : R.grp) : R.Amb) from rfl, hint', hint', form_mulVec, hJ]
  have key : ∀ (ℓ : (FieldPres.mk R.p poly).K →+ ZMod R.p) u v,
      ℓ ((A *ᵥ P u) ⬝ᵥ J *ᵥ (A *ᵥ P v)) = ℓ (P u ⬝ᵥ J *ᵥ P v) := by
    intro ℓ u v
    have := (pres_form_iff' h ⟨i, hi⟩ δ _).1 (hh _ (hD ℓ)) u v
    rw [addGram_apply, addGram_apply] at this
    simpa only [f, AddMonoidHom.mk'_apply, hA'] using this
  refine matrix_eq_of_form fun x y => ?_
  obtain ⟨u, rfl⟩ := P.surjective x
  obtain ⟨v, rfl⟩ := P.surjective y
  rw [← form_mulVec, ← sub_eq_zero]
  refine eq_zero_of_forall_addHom (p := R.p) _ fun ℓ => ?_
  rw [map_sub, key, sub_self]

/-! ### The invariant linear map `ℓ` -/

section Ell

variable {K : Type*} [Field K] {n : ℕ}

/-- `ℓ(X + Xᵀ) = Σ_{x,y} X_xy J_xy` for a symmetric `J` with zero diagonal. -/
theorem ellMat_sqX {J : Matrix (Fin n) (Fin n) K} (hJ : Jᵀ = J) (hJd : ∀ x, J x x = 0)
    (X : Matrix (Fin n) (Fin n) K) :
    ellMat J (X + Xᵀ) = ∑ x, ∑ y, X x y * J x y := by
  simp only [ellMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, transpose_apply]
  have key : ∀ x y : Fin n, X x y * J x y =
      (if x < y then X x y * J x y else 0) + (if y < x then X x y * J y x else 0) := by
    intro x y
    have hJxy : J y x = J x y := by
      have := congrFun (congrFun hJ x) y; simpa [Matrix.transpose_apply] using this
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, not_lt.2 h.le]
    · simp [hJd]
    · simp [h, not_lt.2 h.le, hJxy]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => key x y]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if y < x then X x y * J y x else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split <;> ring

/-- **`ℓ` is invariant under the symplectic group**: `ℓ(A α Aᵀ) = ℓ(α)`
for `α ∈ A` and `Aᵀ J A = J`. -/
theorem ellMat_conj {J : Matrix (Fin n) (Fin n) K} (hJ : Jᵀ = J) (hJd : ∀ x, J x x = 0)
    {A : Matrix (Fin n) (Fin n) K} (hA : Aᵀ * J * A = J) {α : Matrix (Fin n) (Fin n) K}
    (hα : α ∈ altSub) : ellMat J (A * α * Aᵀ) = ellMat J α := by
  obtain ⟨X, rfl⟩ := hα
  change ellMat J (A * (X + Xᵀ) * Aᵀ) = ellMat J (X + Xᵀ)
  have e : A * (X + Xᵀ) * Aᵀ = A * X * Aᵀ + (A * X * Aᵀ)ᵀ := by
    simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, transpose_transpose,
      Matrix.mul_assoc]
  rw [e, ellMat_sqX hJ hJd, ellMat_sqX hJ hJd]
  have hL : ∑ x, ∑ y, (A * X * Aᵀ) x y * J x y =
      ∑ x, ∑ y, ∑ k, ∑ l, A x k * X k l * A y l * J x y := by
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
  have hR : ∑ k, ∑ l, X k l * J k l = ∑ k, ∑ l, ∑ x, ∑ y, A x k * X k l * A y l * J x y := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have := congrFun (congrFun hA k) l
    rw [← this]
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hL, hR]
  calc ∑ x, ∑ y, ∑ k, ∑ l, A x k * X k l * A y l * J x y
      = ∑ x, ∑ k, ∑ y, ∑ l, A x k * X k l * A y l * J x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ k, ∑ l, ∑ y, A x k * X k l * A y l * J x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ x, ∑ l, ∑ y, A x k * X k l * A y l * J x y := Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ x, ∑ y, A x k * X k l * A y l * J x y :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm

end Ell

end

end GroupIso.W9Forms
