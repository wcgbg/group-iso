import GroupIso.Classical.C2BA.SpSymRad
import GroupIso.Classical.OddWhole.UnitaryTransport

/-!
# The special unitary group of even dimension in characteristic two: the Siegel parabolic

Helpers for `GroupIso.Classical.su_adjoint_h1` (`family:binary-acyclic`,
"In even dimension `2m`, the Siegel parabolic of `D` has odd index, Levi
`L = {g ∈ GL(m, K) : det g ∈ K₀^×}`, and additive Hermitian radical `u(Z)`"), namespace
`GroupIso.Classical.P6bC2BA`. In characteristic `2` the Gram matrix `hypH = [[0, 1], [1, 0]]` on
`K^{m ⊕ m}` is Hermitian, and `su0 = SU(σ, hypH)` (`P6Unit.suI`):

* `levU`: the Levi `A ↦ diag(A, A^{-H})` on `{A : det A ∈ K₀}` (`P6Unit.detK0`);
* `uU`: the radical `Z ↦ [[1, Z], [0, 1]]` on the Hermitian matrices `hermS` (`Zᴴ = Z`);
* `parU`: the Siegel parabolic, the elements with lower left block zero; `parU_decomp`: it is
  `levU(A) uU(Z)`; `parU_index_isUnit`: its index is odd (the radical is a `2`-group whose only
  fixed point on `su0 / parU` is the trivial coset, `mem_parU_of_conj`).
-/

namespace GroupIso.Classical.P6bC2BA

open GroupIso.Classical GroupIso.Classical.P6Sym Matrix
open GroupIso.Classical.P6Unit (cT cT_apply cT_mul cT_add cT_neg cT_smul cT_cT cT_one cT_zero suI
  mem_suI detK0)

variable {K : Type} [Field K]

/-! ## Conjugate transposes of blocks -/

theorem cT_fromBlocks (σ : K ≃+* K) {m : ℕ} (a b c d : Matrix (Fin m) (Fin m) K) :
    cT σ (fromBlocks a b c d) = fromBlocks (cT σ a) (cT σ c) (cT σ b) (cT σ d) := by
  simp only [cT, fromBlocks_map, fromBlocks_transpose]

theorem det_cT (σ : K ≃+* K) {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) :
    (cT σ M).det = σ M.det := by
  rw [cT, det_transpose]
  exact (RingHom.map_det (σ : K →+* K) M).symm

theorem cT_smul_one (σ : K ≃+* K) {ι : Type*} [DecidableEq ι] (c : K) :
    cT σ (c • (1 : Matrix ι ι K)) = σ c • 1 := by
  rw [cT_smul, cT_one]

/-! ## The standard Hermitian form and its special unitary group -/

variable (m : ℕ)

/-- The Gram matrix `[[0, 1], [1, 0]]` on `K^{m ⊕ m}`, Hermitian in characteristic `2`. -/
def hypH : Matrix (Ix m) (Ix m) K := fromBlocks 0 1 1 0

/-- `SU(σ, hypH)`. -/
abbrev su0 (σ : K ≃+* K) : Subgroup (GL (Ix m) K) := suI σ (hypH (K := K) m)

variable {m}

/-! ## The Levi -/

/-- `diag(A, A^{-H})`, `A^{-H} = (A⁻¹)ᴴ`. -/
noncomputable def levUMat (σ : K ≃+* K) (A : GL (Fin m) K) : Matrix (Ix m) (Ix m) K :=
  fromBlocks (A : Matrix (Fin m) (Fin m) K) 0 0 (cT σ ((A⁻¹ : GL (Fin m) K) :
    Matrix (Fin m) (Fin m) K))

theorem levUMat_mul (σ : K ≃+* K) (A B : GL (Fin m) K) :
    levUMat σ (A * B) = levUMat σ A * levUMat σ B := by
  simp [levUMat, fromBlocks_multiply, _root_.mul_inv_rev, cT_mul]

theorem levUMat_one (σ : K ≃+* K) : levUMat σ (1 : GL (Fin m) K) = 1 := by
  simp [levUMat, fromBlocks_one]

/-- `diag(A, A^{-H})` as an element of `GL`. -/
noncomputable def levUGL (σ : K ≃+* K) : GL (Fin m) K →* GL (Ix m) K where
  toFun A := ⟨levUMat σ A, levUMat σ A⁻¹, by rw [← levUMat_mul, mul_inv_cancel, levUMat_one],
    by rw [← levUMat_mul, inv_mul_cancel, levUMat_one]⟩
  map_one' := Units.ext (levUMat_one σ)
  map_mul' A B := Units.ext (levUMat_mul σ A B)

@[simp] theorem levUGL_coe (σ : K ≃+* K) (A : GL (Fin m) K) :
    ((levUGL σ A : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) = levUMat σ A := rfl

theorem levUGL_mem {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) {A : GL (Fin m) K}
    (hA : A ∈ detK0 m σ) : levUGL σ A ∈ su0 m σ := by
  have hA' : σ (A : Matrix (Fin m) (Fin m) K).det = (A : Matrix (Fin m) (Fin m) K).det := hA
  have e1 : ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * A = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e2 : cT σ (A : Matrix (Fin m) (Fin m) K) *
      cT σ ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← cT_mul, e1, cT_one]
  refine ⟨?_, ?_⟩
  · change cT σ (levUMat σ A) * hypH m * levUMat σ A = hypH m
    simp only [levUMat, hypH, cT_fromBlocks, cT_zero, cT_cT hσσ, fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, e1, e2]
  · change (levUMat σ A).det = 1
    have hdet : (A : Matrix (Fin m) (Fin m) K).det * ((A⁻¹ : GL (Fin m) K) :
        Matrix (Fin m) (Fin m) K).det = 1 := by
      rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
    rw [levUMat, det_fromBlocks_zero₁₂, det_cT]
    have : ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det =
        ((A : Matrix (Fin m) (Fin m) K).det)⁻¹ := eq_inv_of_mul_eq_one_right hdet
    rw [this, map_inv₀, hA', mul_inv_cancel₀]
    intro h0
    rw [h0, zero_mul] at hdet
    exact zero_ne_one hdet

/-- The Levi `A ↦ diag(A, A^{-H})`, `det A ∈ K₀`. -/
noncomputable def levU {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) : detK0 m σ →* su0 m σ :=
  ((levUGL σ).comp (detK0 m σ).subtype).codRestrict (su0 m σ) fun A => levUGL_mem hσσ A.2

@[simp] theorem levU_coe {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (A : detK0 m σ) :
    (((levU hσσ A : su0 m σ) : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) =
      levUMat σ (A : GL (Fin m) K) := rfl

/-! ## The radical -/

variable (m) in
/-- The Hermitian matrices `Zᴴ = Z` (in characteristic `2` also the antihermitian ones). -/
def hermS (σ : K ≃+* K) : AddSubgroup (Matrix (Fin m) (Fin m) K) where
  carrier := {Z | cT σ Z = Z}
  add_mem' {Z W} hZ hW := by
    simp only [Set.mem_ofPred_eq] at *
    rw [cT_add, hZ, hW]
  zero_mem' := cT_zero σ
  neg_mem' {Z} hZ := by
    simp only [Set.mem_ofPred_eq] at *
    rw [cT_neg, hZ]

variable [CharP K 2]

theorem uMat_mem_su0 {σ : K ≃+* K} (Z : hermS m σ) :
    uMat m (Z : Matrix (Fin m) (Fin m) K) ∈ {g : Matrix (Ix m) (Ix m) K |
      cT σ g * hypH m * g = hypH m ∧ g.det = 1} := by
  have hZ : cT σ (Z : Matrix (Fin m) (Fin m) K) = Z := Z.2
  refine ⟨?_, ?_⟩
  · simp only [uMat, hypH, cT_fromBlocks, cT_one, cT_zero, hZ, fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul]
    rw [show (Z : Matrix (Fin m) (Fin m) K) + Z = 0 by
      rw [← two_smul K, CharTwo.two_eq_zero, zero_smul]]
  · rw [uMat, det_fromBlocks_zero₂₁, det_one, one_mul]

/-- The radical `Z ↦ [[1, Z], [0, 1]]`, `Zᴴ = Z`. -/
noncomputable def uU (σ : K ≃+* K) : Multiplicative (hermS m σ) →* su0 m σ where
  toFun x := ⟨⟨uMat m (x.toAdd : Matrix (Fin m) (Fin m) K),
      uMat m (-(x.toAdd : Matrix (Fin m) (Fin m) K)),
      by rw [← uMat_add, add_neg_cancel, uMat_zero], by rw [← uMat_add, neg_add_cancel, uMat_zero]⟩,
    uMat_mem_su0 x.toAdd⟩
  map_one' := Subtype.ext (Units.ext (uMat_zero m))
  map_mul' x y := Subtype.ext (Units.ext (uMat_add m _ _))

@[simp] theorem uU_coe (σ : K ≃+* K) (Z : hermS m σ) :
    (((uU σ (Multiplicative.ofAdd Z) : su0 m σ) : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) =
      uMat m (Z : Matrix (Fin m) (Fin m) K) := rfl

omit [CharP K 2] in
theorem sandwich_mem_hermS {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (A : Matrix (Fin m) (Fin m) K)
    (Z : hermS m σ) : A * (Z : Matrix (Fin m) (Fin m) K) * cT σ A ∈ hermS m σ := by
  change cT σ (A * (Z : Matrix (Fin m) (Fin m) K) * cT σ A) = _
  rw [cT_mul, cT_mul, cT_cT hσσ, show cT σ (Z : Matrix (Fin m) (Fin m) K) = Z from Z.2,
    Matrix.mul_assoc]

/-- `A Z Aᴴ`. -/
def hermConj {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (A : Matrix (Fin m) (Fin m) K)
    (Z : hermS m σ) : hermS m σ :=
  ⟨A * (Z : Matrix (Fin m) (Fin m) K) * cT σ A, sandwich_mem_hermS hσσ A Z⟩

/-- `levU A · u(Z) = u(A Z Aᴴ) · levU A`. -/
theorem levU_mul_uU {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (A : detK0 m σ) (Z : hermS m σ) :
    levU hσσ A * uU σ (Multiplicative.ofAdd Z) =
      uU σ (Multiplicative.ofAdd (hermConj hσσ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) Z)) *
        levU hσσ A := by
  have e1 : cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      cT σ (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← cT_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, cT_one]
  apply Subtype.ext
  apply Units.ext
  change levUMat σ (A : GL (Fin m) K) * uMat m Z = uMat m (hermConj hσσ _ Z) * levUMat σ _
  simp only [levUMat, uMat, hermConj, fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Subgroup.coe_subtype]
  rw [Matrix.mul_assoc (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
    (Z : Matrix (Fin m) (Fin m) K)), e1, Matrix.mul_one]

/-! ## The Siegel parabolic -/

variable (m) in
/-- The Siegel parabolic: the elements of `su0` with lower left block zero. -/
noncomputable def parU (σ : K ≃+* K) : Subgroup (su0 m σ) where
  carrier := {g | ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K).toBlocks₂₁ = 0}
  one_mem' := by
    change (1 : Matrix (Ix m) (Ix m) K).toBlocks₂₁ = 0
    ext i j
    simp [Matrix.toBlocks₂₁]
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at *
    change (((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) * ((h : GL (Ix m) K) :
      Matrix (Ix m) (Ix m) K)).toBlocks₂₁ = 0
    rw [← fromBlocks_toBlocks ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K),
      ← fromBlocks_toBlocks ((h : GL (Ix m) K) : Matrix (Ix m) (Ix m) K), hg, hh,
      fromBlocks_multiply, toBlocks_fromBlocks₂₁]
    simp
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    -- `g⁻¹ = hypH gᴴ hypH`
    have hu := (g.2 : (g : GL (Ix m) K) ∈ su0 m σ).1
    have hinv : (((g⁻¹ : su0 m σ) : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) =
        hypH m * cT σ ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) * hypH m := by
      have hH : hypH (K := K) m * hypH m = 1 := by
        simp [hypH, fromBlocks_multiply, fromBlocks_one]
      have e : ((g⁻¹ : su0 m σ) : GL (Ix m) K) = ((g : GL (Ix m) K))⁻¹ := rfl
      rw [e, Matrix.coe_units_inv]
      refine Matrix.inv_eq_left_inv ?_
      calc hypH m * cT σ ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) * hypH m *
            ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) =
          hypH m * (cT σ ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) * hypH m *
            ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K)) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hu, hH]
    change (((g⁻¹ : su0 m σ) : GL (Ix m) K) : Matrix (Ix m) (Ix m) K).toBlocks₂₁ = 0
    rw [hinv, ← fromBlocks_toBlocks ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K), hg, hypH,
      cT_fromBlocks]
    simp [fromBlocks_multiply]

omit [CharP K 2] in
theorem levU_mem_parU {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (A : detK0 m σ) :
    levU hσσ A ∈ parU m σ := by
  change (levUMat σ (A : GL (Fin m) K)).toBlocks₂₁ = 0
  rw [levUMat, toBlocks_fromBlocks₂₁]

theorem uU_mem_parU {σ : K ≃+* K} (Z : hermS m σ) :
    uU σ (Multiplicative.ofAdd Z) ∈ parU m σ := by
  change (uMat m (Z : Matrix (Fin m) (Fin m) K)).toBlocks₂₁ = 0
  rw [uMat, toBlocks_fromBlocks₂₁]

/-- Every element of the Siegel parabolic is `levU(A) uU(Z)`. -/
theorem parU_decomp {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) {g : su0 m σ}
    (hg : g ∈ parU m σ) :
    ∃ (A : detK0 m σ) (Z : hermS m σ), g = levU hσσ A * uU σ (Multiplicative.ofAdd Z) := by
  set G := ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) with hG
  have h21 : G.toBlocks₂₁ = 0 := hg
  have hu : cT σ G * hypH m * G = hypH m := (g.2 : (g : GL (Ix m) K) ∈ su0 m σ).1
  have hdet : G.det = 1 := (g.2 : (g : GL (Ix m) K) ∈ su0 m σ).2
  set a := G.toBlocks₁₁
  set b := G.toBlocks₁₂
  set d := G.toBlocks₂₂
  have hGb : G = fromBlocks a b 0 d := by rw [← h21, fromBlocks_toBlocks]
  rw [hGb, hypH, cT_fromBlocks, cT_zero] at hu
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_one, fromBlocks_inj] at hu
  obtain ⟨-, had, hda, hbd⟩ := hu
  -- `had : aᴴ d = 1`, `hda : dᴴ a = 1`, `hbd : dᴴ b + bᴴ d = 0`
  have hda' : a * cT σ d = 1 := mul_eq_one_comm.1 hda
  let A : GL (Fin m) K := ⟨a, cT σ d, hda', hda⟩
  have hAinv : ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = cT σ d := rfl
  have hdA : cT σ ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = d := by
    rw [hAinv, cT_cT hσσ]
  -- `det A ∈ K₀`
  have hAdet : A ∈ detK0 m σ := by
    change σ a.det = a.det
    have h1 : a.det * d.det = 1 := by rw [← det_fromBlocks_zero₂₁ a b d, ← hGb, hdet]
    have h2 : σ d.det * a.det = 1 := by rw [← det_cT, ← det_mul, hda, det_one]
    have hd0 : d.det ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact zero_ne_one h1
    calc σ a.det = σ a.det * (σ d.det * a.det) := by rw [h2, mul_one]
      _ = σ (a.det * d.det) * a.det := by rw [map_mul]; ring
      _ = a.det := by rw [h1, map_one, one_mul]
  -- the Hermitian parameter `Z = a⁻¹ b = dᴴ b`
  set Z := cT σ d * b with hZ
  have hZh : cT σ Z = Z := by
    have e : cT σ Z = cT σ b * d := by rw [hZ, cT_mul, cT_cT hσσ]
    rw [e]
    have := eq_of_add_eq_zero₂ (K := K) hbd
    exact this.symm
  refine ⟨⟨A, hAdet⟩, ⟨Z, hZh⟩, ?_⟩
  apply Subtype.ext
  apply Units.ext
  change G = levUMat σ A * uMat m Z
  rw [hGb, levUMat, uMat, hdA]
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]
  change fromBlocks a b 0 d = fromBlocks a (a * (cT σ d * b)) 0 d
  rw [← Matrix.mul_assoc, hda', Matrix.one_mul]

/-- If every `g⁻¹ u(Z) g` lies in the Siegel parabolic, so does `g`: the lower left block of
`g⁻¹ u(Z) g - 1` is `cᴴ Z c` for the lower left block `c` of `g`, and `Z = E_kk` gives the norms
of the entries of `c`. -/
theorem mem_parU_of_conj {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (g : su0 m σ)
    (h : ∀ Z : hermS m σ, g⁻¹ * uU σ (Multiplicative.ofAdd Z) * g ∈ parU m σ) :
    g ∈ parU m σ := by
  classical
  set G := ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) with hG
  have hu : cT σ G * hypH m * G = hypH m := (g.2 : (g : GL (Ix m) K) ∈ su0 m σ).1
  have hH : hypH (K := K) m * hypH m = 1 := by
    simp [hypH, fromBlocks_multiply, fromBlocks_one]
  have hinv : (((g⁻¹ : su0 m σ) : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) =
      hypH m * cT σ G * hypH m := by
    have e : ((g⁻¹ : su0 m σ) : GL (Ix m) K) = ((g : GL (Ix m) K))⁻¹ := rfl
    rw [e, Matrix.coe_units_inv]
    refine Matrix.inv_eq_left_inv ?_
    calc hypH m * cT σ G * hypH m * G = hypH m * (cT σ G * hypH m * G) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hu, hH]
  have h1 : (hypH m * cT σ G * hypH m * G).toBlocks₂₁ = 0 := by
    have e : hypH m * cT σ G * hypH m * G = 1 := by
      calc hypH m * cT σ G * hypH m * G = hypH m * (cT σ G * hypH m * G) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hu, hH]
    rw [e]
    ext i j
    simp [Matrix.toBlocks₂₁]
  rw [← fromBlocks_toBlocks G, hypH, cT_fromBlocks] at h1
  simp only [fromBlocks_multiply, toBlocks_fromBlocks₂₁, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, Matrix.mul_one, Matrix.one_mul] at h1
  have key : ∀ Z : hermS m σ, cT σ G.toBlocks₂₁ * (Z : Matrix (Fin m) (Fin m) K) *
      G.toBlocks₂₁ = 0 := by
    intro Z
    have hZ := h Z
    change ((((g⁻¹ : su0 m σ) : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) *
      uMat m (Z : Matrix (Fin m) (Fin m) K) * G).toBlocks₂₁ = 0 at hZ
    rw [hinv, ← fromBlocks_toBlocks G, hypH, uMat, cT_fromBlocks] at hZ
    simp only [fromBlocks_multiply, toBlocks_fromBlocks₂₁, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_one, Matrix.one_mul] at hZ
    have e : cT σ G.toBlocks₂₁ * (Z : Matrix (Fin m) (Fin m) K) * G.toBlocks₂₁ =
        (cT σ G.toBlocks₂₁ * G.toBlocks₁₁ + (cT σ G.toBlocks₂₁ * (Z : Matrix (Fin m) (Fin m) K) +
          cT σ G.toBlocks₁₁) * G.toBlocks₂₁) -
        (cT σ G.toBlocks₂₁ * G.toBlocks₁₁ + cT σ G.toBlocks₁₁ * G.toBlocks₂₁) := by
      noncomm_ring
    rw [e, hZ, h1, sub_zero]
  have hE : ∀ k : Fin m, (Matrix.single k k (1 : K)) ∈ hermS m σ := fun k => by
    change cT σ (Matrix.single k k (1 : K)) = _
    ext i j
    rw [cT_apply, Matrix.single_apply, Matrix.single_apply]
    by_cases h1 : k = j ∧ k = i
    · obtain ⟨rfl, rfl⟩ := h1
      simp
    · have h2 : ¬(k = i ∧ k = j) := fun h => h1 ⟨h.2, h.1⟩
      simp only [h1, h2, ↓reduceIte, map_zero]
  have hent : ∀ (k i : Fin m) (M N : Matrix (Fin m) (Fin m) K),
      (M * Matrix.single k k (1 : K) * N) i i = M i k * N k i := by
    intro k i M N
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [Matrix.mul_apply, Matrix.single_apply]
    · intro b _ hb
      simp [Matrix.mul_apply, Ne.symm hb]
    · simp
  change G.toBlocks₂₁ = 0
  ext k i
  have := congrFun (congrFun (key ⟨_, hE k⟩) i) i
  rw [hent, cT_apply, Matrix.zero_apply] at this
  rcases mul_eq_zero.1 this with h0 | h0
  · have := congrArg σ h0
    rwa [hσσ, map_zero] at this
  · exact h0

variable [Fintype K]

/-- **The Siegel parabolic has odd index** (`family:binary-acyclic`): the radical `{u(Z)}` is a `2`-group
(`u(Z)² = u(2Z) = 1`) whose only fixed point on `su0 / parU` is the trivial coset
(`mem_parU_of_conj`), so the index is `≡ 1 (mod 2)`. -/
theorem parU_index_isUnit {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) :
    IsUnit ((parU m σ).index : K) := by
  classical
  let U : Subgroup (su0 m σ) := (uU (m := m) σ).range
  have hU : IsPGroup 2 U := by
    rintro ⟨_, x, rfl⟩
    refine ⟨1, Subtype.ext ?_⟩
    simp only [pow_one, Subgroup.coe_pow, OneMemClass.coe_one]
    rw [← map_pow]
    have : x ^ 2 = 1 := by
      change Multiplicative.ofAdd (2 • x.toAdd) = Multiplicative.ofAdd 0
      congr 1
      rw [two_nsmul]
      ext i j
      show (x.toAdd : Matrix (Fin m) (Fin m) K) i j + (x.toAdd : Matrix (Fin m) (Fin m) K) i j = 0
      exact CharTwo.add_self_eq_zero _
    rw [this, map_one]
  have hfix : MulAction.fixedPoints U (su0 m σ ⧸ parU m σ) =
      {((1 : su0 m σ) : su0 m σ ⧸ parU m σ)} := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    simp only [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
    constructor
    · intro hx
      rw [QuotientGroup.eq, mul_one, inv_mem_iff]
      refine mem_parU_of_conj hσσ g fun Z => ?_
      have := hx ⟨(uU σ (Multiplicative.ofAdd Z))⁻¹, U.inv_mem ⟨_, rfl⟩⟩
      rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, QuotientGroup.eq] at this
      simpa [mul_assoc] using this
    · intro hx u
      obtain ⟨_, x, rfl⟩ := u
      rw [QuotientGroup.eq, mul_one, inv_mem_iff] at hx
      rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, QuotientGroup.eq]
      refine (parU m σ).mul_mem ((parU m σ).inv_mem ((parU m σ).mul_mem ?_ hx)) hx
      exact uU_mem_parU (Multiplicative.toAdd x)
  have h := hU.card_modEq_card_fixedPoints (su0 m σ ⧸ parU m σ)
  have h1 : Nat.card ↥({((1 : su0 m σ) : su0 m σ ⧸ parU m σ)} :
      Set (su0 m σ ⧸ parU m σ)) = 1 := Nat.card_unique
  rw [hfix, h1] at h
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [CharP.cast_eq_zero_iff K 2] at h0
  have : Nat.card (su0 m σ ⧸ parU m σ) % 2 = 0 := Nat.mod_eq_zero_of_dvd h0
  rw [Nat.ModEq, this] at h
  exact absurd h (by norm_num)

end GroupIso.Classical.P6bC2BA
