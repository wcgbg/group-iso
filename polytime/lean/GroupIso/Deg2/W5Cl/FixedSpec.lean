import GroupIso.Deg2.W5Cl.FixedData

/-!
# The fixed-shift branch of the classical solver: correctness

`fixedAlg_spec` proves that `fixedAlg` (`W5Cl/FixedAlg.lean`), with an algorithm `alg` meeting
the specification of `W5Cl.matrix_tuple_coset_odd`, solves one fixed-shift branch (`family:projected-equation-construction`): its answer is at most one coset of `gInv` whose elements in `D` are exactly the
`g ∈ D` with `g·x = z` in the target model.

* `Γw g`: the action of `g` on `W⁺` in the list coordinates; `gamL_decode`.
* The forms of `invForms` are preserved by `D`, and a matrix preserving them preserves every form
  preserved by `D` (`invForms_pres`, `pres_of_invForms`); hence every solution of the instance is
  `ε • Γw h` with `ε² = 1` and `h ∈ gInv` (`sol_struct`, from `struct_of_pres`).
* For `g ∈ D`, `Γw g` solves the data equations exactly when `g·x = z` (`data_equiv`).
-/

namespace GroupIso.W5Cl

open Matrix GroupIso.Classical Deg2.Alg2.FpA

noncomputable section

variable (R : ReprRedInst)

/-- The action of `g` on `W⁺` in the list coordinates. -/
def Γw (g : R.Amb) : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p) :=
  (gamM R g).submatrix (eWEquiv R).symm (eWEquiv R).symm

theorem Γw_mul (g h : R.Amb) : Γw R (g * h) = Γw R g * Γw R h := by
  simp only [Γw, map_mul]
  exact (submatrix_mul_equiv _ _ _ _ _).symm

theorem Γw_one : Γw R 1 = 1 := by
  simp only [Γw, map_one]
  exact submatrix_one_equiv _

theorem Γw_inv (g : R.Amb) : Γw R g⁻¹ = (Γw R g)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← Γw_mul, inv_mul_cancel, Γw_one]

/-- A matrix on the list coordinates, transported to `WIdx R`. -/
def toσ (G : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p)) :
    Matrix (WIdx R) (WIdx R) (ZMod R.p) :=
  G.submatrix (eWEquiv R) (eWEquiv R)

/-- A matrix on `WIdx R`, transported to the list coordinates. -/
def toW (F : Matrix (WIdx R) (WIdx R) (ZMod R.p)) :
    Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p) :=
  F.submatrix (eWEquiv R).symm (eWEquiv R).symm

theorem toσ_toW (F : Matrix (WIdx R) (WIdx R) (ZMod R.p)) : toσ R (toW R F) = F := by
  ext x y; simp [toσ, toW]

theorem toW_toσ (G : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p)) :
    toW R (toσ R G) = G := by
  ext x y; simp [toσ, toW]

theorem toσ_mul (A B : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p)) :
    toσ R (A * B) = toσ R A * toσ R B :=
  (submatrix_mul_equiv _ _ _ _ _).symm

theorem toσ_transpose (A : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p)) :
    toσ R Aᵀ = (toσ R A)ᵀ := rfl

theorem toσ_Γw (g : R.Amb) : toσ R (Γw R g) = gamM R g := by
  ext x y; simp [toσ, Γw]

theorem toσ_smul (a : ZMod R.p) (A : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p)) :
    toσ R (a • A) = a • toσ R A := rfl

theorem toσ_injective : Function.Injective (toσ R) := fun A B h => by
  rw [← toW_toσ R A, ← toW_toσ R B, h]

/-- Preservation of a form, transported. -/
theorem pres_toσ_iff (G F : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p)) :
    G * F * Gᵀ = F ↔ toσ R G * toσ R F * (toσ R G)ᵀ = toσ R F := by
  rw [← toσ_transpose, ← toσ_mul, ← toσ_mul]
  exact (toσ_injective R).eq_iff.symm

/-! ### The generators -/

variable [hR : Fact R.p.Prime]

local notation "M[" n ", " m "] " A => decMat (decFp R.p) n m A

/-- **The list `gamL` of a generator decodes to its action** (`family:projected-equation-construction`). -/
theorem gamL_decode {g : R.Amb} {gk : List FMat}
    (hgk : ∀ i : Fin R.t, ((g i : GL _ _) : Matrix _ _ (ZMod R.p)) =
      M[R.d i, R.d i] (gk.getD i [])) :
    (M[wN R.dims, wN R.dims] (gamL R.p R.dims gk)) = Γw R g := by
  ext r c
  simp only [decMat, gamL, Γw, submatrix_apply]
  rw [getD_map_range _ _ r.2, getD_map_range _ _ c.2, decFp_singleton]
  have hr : (r : ℕ) = eW R ((eWEquiv R).symm r) := by
    rw [← eWEquiv_apply, Equiv.apply_symm_apply]
  have hc : (c : ℕ) = eW R ((eWEquiv R).symm c) := by
    rw [← eWEquiv_apply, Equiv.apply_symm_apply]
  rw [hr, hc]
  exact gamEnt_decode R hgk _ _

/-- The generator `k` of `D`, for a valid instance. -/
def genElt (hRV : R.Valid) {k : ℕ} (hk : k < R.gens.length) : R.Amb := fun i =>
  ((isUnit_iff_isUnit_det _).2 ((hRV.gens_wf _ (List.getElem_mem hk)).2 i i.2).2).unit

omit hR in
theorem genElt_apply (hRV : R.Valid) {k : ℕ} (hk : k < R.gens.length) (i : Fin R.t) :
    ((genElt R hRV hk i : GL _ _) : Matrix _ _ (ZMod R.p)) =
      M[R.d i, R.d i] ((R.gens.getD k []).getD i []) := by
  rw [List.getD_eq_getElem _ _ hk]
  rfl

omit hR in
theorem genElt_mem (hRV : R.Valid) {k : ℕ} (hk : k < R.gens.length) : genElt R hRV hk ∈ R.grp :=
  Subgroup.subset_closure ⟨k, hk, fun i => genElt_apply R hRV hk i⟩

/-- Closure induction for properties of the action on `W⁺`. -/
theorem grp_induction {P : R.Amb → Prop} (hgen : ∀ g ∈ R.genSet, P g) (hone : P 1)
    (hmul : ∀ g h, P g → P h → P (g * h)) (hinv : ∀ g, P g → P g⁻¹) {g : R.Amb} (hg : g ∈ R.grp) :
    P g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hgen x hx
  | one => exact hone
  | mul x y _ _ hx hy => exact hmul x y hx hy
  | inv x _ hx => exact hinv x hx

/-- Invariance of a form under a matrix and its inverse. -/
theorem pres_inv {G F : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p)} (hG : IsUnit G)
    (h : G * F * Gᵀ = F) : G⁻¹ * F * G⁻¹ᵀ = F := by
  have hu : G⁻¹ * G = 1 := nonsing_inv_mul G ((isUnit_iff_isUnit_det G).1 hG)
  calc G⁻¹ * F * G⁻¹ᵀ = G⁻¹ * (G * F * Gᵀ) * G⁻¹ᵀ := by rw [h]
    _ = (G⁻¹ * G) * F * (G⁻¹ * G)ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = F := by rw [hu]; simp

theorem Γw_isUnit (g : R.Amb) : IsUnit (Γw R g) :=
  IsUnit.of_mul_eq_one _ (by rw [← Γw_mul, mul_inv_cancel, Γw_one])

/-- A form preserved by the generators is preserved by `D`. -/
theorem pres_of_gens {F : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p)}
    (h : ∀ g ∈ R.genSet, Γw R g * F * (Γw R g)ᵀ = F) {g : R.Amb} (hg : g ∈ R.grp) :
    Γw R g * F * (Γw R g)ᵀ = F := by
  refine grp_induction R h (by simp [Γw_one]) (fun g h hg hh => ?_) (fun g hg => ?_) hg
  · rw [Γw_mul, transpose_mul]
    calc Γw R g * Γw R h * F * ((Γw R h)ᵀ * (Γw R g)ᵀ)
        = Γw R g * (Γw R h * F * (Γw R h)ᵀ) * (Γw R g)ᵀ := by simp only [Matrix.mul_assoc]
      _ = F := by rw [hh, hg]
  · rw [Γw_inv]
    exact pres_inv R (Γw_isUnit R g) hg

/-! ### The preserved forms -/

/-- The lists of the actions of the generators on `W⁺`. -/
abbrev gamsL : List FMat := R.gens.map (gamL R.p R.dims)

theorem gamsL_decode {g : R.Amb} {k : ℕ} (hk : k < R.gens.length)
    (hg : ∀ i : Fin R.t, ((g i : GL _ _) : Matrix _ _ (ZMod R.p)) =
      M[R.d i, R.d i] ((R.gens.getD k []).getD i [])) :
    (M[wN R.dims, wN R.dims] ((gamsL R).getD k [])) = Γw R g := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, gamL_decode R (gk := R.gens[k])]
  intro i
  rw [hg, List.getD_eq_getElem _ _ hk]

theorem genSet_iff {g : R.Amb} (hg : g ∈ R.genSet) : ∃ k, ∃ _ : k < R.gens.length,
    (M[wN R.dims, wN R.dims] ((gamsL R).getD k [])) = Γw R g := by
  obtain ⟨k, hk, hgk⟩ := hg
  exact ⟨k, hk, gamsL_decode R hk hgk⟩

theorem reshapeM_kernel {v : FVec} (hv : v ∈ FpLA.kernel R.p ((gamsL R).length * (wN R.dims * wN R.dims))
    (wN R.dims * wN R.dims) (sysInv R.p (wN R.dims) (gamsL R))) :
    ∀ k < (gamsL R).length, (M[wN R.dims, wN R.dims] ((gamsL R).getD k [])) *
      reshapeM (decVec (decFp R.p) (wN R.dims * wN R.dims) v) * (M[wN R.dims, wN R.dims] ((gamsL R).getD k []))ᵀ =
        reshapeM (decVec (decFp R.p) (wN R.dims * wN R.dims) v) := by
  rw [← sysInv_ker]
  have : decVec (decFp R.p) (wN R.dims * wN R.dims) v ∈ spanVecs (decFp R.p) (wN R.dims * wN R.dims) (FpLA.kernel R.p
      ((gamsL R).length * (wN R.dims * wN R.dims)) (wN R.dims * wN R.dims)
      (sysInv R.p (wN R.dims) (gamsL R))) := Submodule.subset_span ⟨v, hv, rfl⟩
  rw [FpLA.kernel_span] at this
  exact this

/-- **The listed forms are preserved by `D`** (`family:projected-equation-construction`). -/
theorem invForms_pres {F : FMat} (hF : F ∈ invForms R.p (wN R.dims) (gamsL R)) {g : R.Amb}
    (hg : g ∈ R.grp) :
    Γw R g * (M[wN R.dims, wN R.dims] F) * (Γw R g)ᵀ = M[wN R.dims, wN R.dims] F := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hF
  rw [reshapeL_decode]
  refine pres_of_gens R (fun g hg => ?_) hg
  obtain ⟨k, hk, hgk⟩ := genSet_iff R hg
  rw [← hgk]
  exact reshapeM_kernel R hv k (by simpa using hk)

/-- **A matrix preserving the listed forms preserves every form preserved by `D`.** -/
theorem pres_of_invForms (hRV : R.Valid) {G : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p)}
    (hG : ∀ F ∈ invForms R.p (wN R.dims) (gamsL R),
      G * (M[wN R.dims, wN R.dims] F) * Gᵀ = M[wN R.dims, wN R.dims] F)
    {F₀ : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p)}
    (hF₀ : ∀ g ∈ R.grp, Γw R g * F₀ * (Γw R g)ᵀ = F₀) : G * F₀ * Gᵀ = F₀ := by
  set v₀ := (reshapeE (p := R.p) (wN R.dims)).symm F₀
  have hv₀ : reshapeM v₀ = F₀ := (reshapeE (p := R.p) (wN R.dims)).apply_symm_apply F₀
  have hker : v₀ ∈ spanVecs (decFp R.p) (wN R.dims * wN R.dims) (FpLA.kernel R.p
      ((gamsL R).length * (wN R.dims * wN R.dims)) (wN R.dims * wN R.dims)
      (sysInv R.p (wN R.dims) (gamsL R))) := by
    rw [FpLA.kernel_span, LinearMap.mem_ker, mulVecLin_apply, sysInv_ker]
    intro k hk
    have hk' : k < R.gens.length := by simpa using hk
    rw [gamsL_decode R hk' (genElt_apply R hRV hk'), hv₀]
    exact hF₀ _ (genElt_mem R hRV hk')
  rw [← hv₀]
  refine Submodule.span_induction (p := fun v _ => G * reshapeM v * Gᵀ = reshapeM v)
    ?_ ?_ ?_ ?_ hker
  · rintro _ ⟨u, hu, rfl⟩
    rw [← reshapeL_decode]
    exact hG _ (List.mem_map_of_mem hu)
  · have : reshapeM (0 : Fin (wN R.dims * wN R.dims) → ZMod R.p) = 0 := by ext; simp [reshapeM]
    simp [this]
  · intro x y _ _ hx hy
    rw [reshapeM_add, Matrix.mul_add, Matrix.add_mul, hx, hy]
  · intro a x _ hx
    rw [reshapeM_smul, Matrix.mul_smul, Matrix.smul_mul, hx]

/-! ### The structure of the solutions -/

theorem dinv_toW {F : Matrix (WIdx R) (WIdx R) (ZMod R.p)} (hF : DInv R F) {g : R.Amb}
    (hg : g ∈ R.grp) : Γw R g * toW R F * (Γw R g)ᵀ = toW R F := by
  rw [pres_toσ_iff, toσ_Γw, toσ_toW]
  exact hF g hg

/-- **The solutions are `ε • Γw h` with `h ∈ gInv`** (`family:projected-equation-construction`). -/
theorem sol_struct (hRV : R.Valid) {G : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p)}
    (hG : ∀ F ∈ invForms R.p (wN R.dims) (gamsL R),
      G * (M[wN R.dims, wN R.dims] F) * Gᵀ = M[wN R.dims, wN R.dims] F) :
    G (eWEquiv R (Sum.inr 0)) (eWEquiv R (Sum.inr 0)) *
        G (eWEquiv R (Sum.inr 0)) (eWEquiv R (Sum.inr 0)) = 1 ∧
      ∃ h : R.Amb, G = G (eWEquiv R (Sum.inr 0)) (eWEquiv R (Sum.inr 0)) • Γw R h ∧ h ∈ gInv R ∧
        ∀ (i : Fin R.t) (a b : Fin (R.d i)), ((h i : GL _ _) : Matrix _ _ (ZMod R.p)) a b =
          G (eWEquiv R (Sum.inr 0)) (eWEquiv R (Sum.inr 0)) *
            G (eWEquiv R (Sum.inl ⟨i, Sum.inl a⟩)) (eWEquiv R (Sum.inl ⟨i, Sum.inl b⟩)) := by
  have hpres : ∀ F : Matrix (WIdx R) (WIdx R) (ZMod R.p), DInv R F →
      toσ R G * F * (toσ R G)ᵀ = F := by
    intro F hF
    have := pres_of_invForms R hRV hG (F₀ := toW R F) fun g hg => dinv_toW R hF hg
    rwa [pres_toσ_iff, toσ_toW] at this
  have hJ := hpres (Jm R) (fun g _ => pres_Jm R g)
  have hC := fun b => hpres (Cm R b * Jm R) (fun g _ => pres_CmJm R b g)
  obtain ⟨hε, h, hGh, hblk⟩ := struct_of_pres R hJ hC
  refine ⟨hε, h, ?_, ?_, fun i a b => ?_⟩
  · calc G = toW R (toσ R G) := (toW_toσ R G).symm
      _ = toW R (toσ R G (Sum.inr 0) (Sum.inr 0) • gamM R h) := congrArg (toW R) hGh
      _ = _ := rfl
  · intro F hF
    have h1 := hpres F hF
    · rw [hGh] at h1
      unfold Pres
      have h2 : (toσ R G (Sum.inr 0) (Sum.inr 0) • gamM R h) * F *
          (toσ R G (Sum.inr 0) (Sum.inr 0) • gamM R h)ᵀ =
          (toσ R G (Sum.inr 0) (Sum.inr 0) * toσ R G (Sum.inr 0) (Sum.inr 0)) •
            (gamM R h * F * (gamM R h)ᵀ) := by
        rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [h2, hε, one_smul] at h1
      exact h1
  · rw [hblk i]
    rfl

end

end GroupIso.W5Cl
