import GroupIso.ThreeTensor.Alg3.W14Ax.Equivar

/-!
# The position action of `S₃` on the cube and the position idempotents

The position permutations `P₁₂, P₁₃, P₂₃` (transpositions) and `C₁, C₂` (3-cycles) of the cube
`V^{⊗3}` in coordinates, which commute with every `g ⊗ g ⊗ g` and with every derivation `dv X`
(`P12_kr`, `P12_dv`, …: "the position action of `S₃` commutes with the classical group",
`cubic:weight-multiplicities`), and the position idempotents of `cubic:weight-multiplicities` for `p > 3`:

* `Es = (1/6) Σ_σ σ` (symmetric summand), `Ea = (1/6) Σ_σ sgn σ σ` (alternating summand);
* `E1 = (1 + P₁₂)/2 - Es` and `E2 = (1 - P₁₂)/2 - Ea`, which split the standard-isotypic summand
  into two copies; `Es + Ea + E1 + E2 = 1` and the four are orthogonal idempotents
  (`E_sum`, `Es_idem`, …).

All proved.
-/

namespace GroupIso.W14Ax

open Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- Swap of positions `1, 2`. -/
def P12 : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K) where
  toFun f ι := f (ι.2.1, ι.1, ι.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Swap of positions `1, 3`. -/
def P13 : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K) where
  toFun f ι := f (ι.2.2, ι.2.1, ι.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Swap of positions `2, 3`. -/
def P23 : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K) where
  toFun f ι := f (ι.1, ι.2.2, ι.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A 3-cycle of the positions. -/
def C1 : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K) where
  toFun f ι := f (ι.2.1, ι.2.2, ι.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The other 3-cycle of the positions. -/
def C2 : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K) where
  toFun f ι := f (ι.2.2, ι.1, ι.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem P12_apply (f : I3 (Lt m) → K) (x y z : Lt m) : P12 f (x, y, z) = f (y, x, z) := rfl
@[simp] theorem P13_apply (f : I3 (Lt m) → K) (x y z : Lt m) : P13 f (x, y, z) = f (z, y, x) := rfl
@[simp] theorem P23_apply (f : I3 (Lt m) → K) (x y z : Lt m) : P23 f (x, y, z) = f (x, z, y) := rfl
@[simp] theorem C1_apply (f : I3 (Lt m) → K) (x y z : Lt m) : C1 f (x, y, z) = f (y, z, x) := rfl
@[simp] theorem C2_apply (f : I3 (Lt m) → K) (x y z : Lt m) : C2 f (x, y, z) = f (z, x, y) := rfl

theorem P12_t3 (f g h : Lt m → K) : P12 (t3 f g h) = t3 g f h := by
  funext ⟨x, y, z⟩; simp only [P12_apply, t3_apply]; ring
theorem P13_t3 (f g h : Lt m → K) : P13 (t3 f g h) = t3 h g f := by
  funext ⟨x, y, z⟩; simp only [P13_apply, t3_apply]; ring
theorem P23_t3 (f g h : Lt m → K) : P23 (t3 f g h) = t3 f h g := by
  funext ⟨x, y, z⟩; simp only [P23_apply, t3_apply]; ring
theorem C1_t3 (f g h : Lt m → K) : C1 (t3 f g h) = t3 h f g := by
  funext ⟨x, y, z⟩; simp only [C1_apply, t3_apply]; ring
theorem C2_t3 (f g h : Lt m → K) : C2 (t3 f g h) = t3 g h f := by
  funext ⟨x, y, z⟩; simp only [C2_apply, t3_apply]; ring

theorem P12_bv (x y z : Lt m) : P12 (bv (x, y, z) : I3 (Lt m) → K) = bv (y, x, z) := by
  rw [bv_eq_t3, bv_eq_t3, P12_t3]
theorem P13_bv (x y z : Lt m) : P13 (bv (x, y, z) : I3 (Lt m) → K) = bv (z, y, x) := by
  rw [bv_eq_t3, bv_eq_t3, P13_t3]
theorem P23_bv (x y z : Lt m) : P23 (bv (x, y, z) : I3 (Lt m) → K) = bv (x, z, y) := by
  rw [bv_eq_t3, bv_eq_t3, P23_t3]
theorem C1_bv (x y z : Lt m) : C1 (bv (x, y, z) : I3 (Lt m) → K) = bv (z, x, y) := by
  rw [bv_eq_t3, bv_eq_t3, C1_t3]
theorem C2_bv (x y z : Lt m) : C2 (bv (x, y, z) : I3 (Lt m) → K) = bv (y, z, x) := by
  rw [bv_eq_t3, bv_eq_t3, C2_t3]

/-! ## Commutation with the group and the Lie algebra -/

/-- A position permutation acting on pure tensors by permuting the factors commutes with
`g ⊗ g ⊗ g` and with `dv X`. -/
theorem perm_comm_kr (P : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K))
    (π : (Lt m → K) → (Lt m → K) → (Lt m → K) → I3 (Lt m) → K)
    (hP : ∀ f g h, P (t3 f g h) = π f g h)
    (hπ : ∀ (A : Matrix (Lt m) (Lt m) K) f g h, kr A A A *ᵥ π f g h = π (A *ᵥ f) (A *ᵥ g) (A *ᵥ h))
    (A : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) : P (kr A A A *ᵥ w) = kr A A A *ᵥ P w := by
  have := lin_ext_t3 (F := P ∘ₗ Matrix.mulVecLin (kr A A A)) (G := Matrix.mulVecLin (kr A A A) ∘ₗ P)
    (fun x y z => by simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, kr_t3, hP, hπ])
  exact LinearMap.congr_fun this w

theorem P12_kr (A : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    P12 (kr A A A *ᵥ w) = kr A A A *ᵥ P12 w :=
  perm_comm_kr P12 (fun f g h => t3 g f h) P12_t3 (fun A f g h => kr_t3 A A A g f h) A w
theorem P13_kr (A : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    P13 (kr A A A *ᵥ w) = kr A A A *ᵥ P13 w :=
  perm_comm_kr P13 (fun f g h => t3 h g f) P13_t3 (fun A f g h => kr_t3 A A A h g f) A w
theorem P23_kr (A : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    P23 (kr A A A *ᵥ w) = kr A A A *ᵥ P23 w :=
  perm_comm_kr P23 (fun f g h => t3 f h g) P23_t3 (fun A f g h => kr_t3 A A A f h g) A w
theorem C1_kr (A : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    C1 (kr A A A *ᵥ w) = kr A A A *ᵥ C1 w :=
  perm_comm_kr C1 (fun f g h => t3 h f g) C1_t3 (fun A f g h => kr_t3 A A A h f g) A w
theorem C2_kr (A : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    C2 (kr A A A *ᵥ w) = kr A A A *ᵥ C2 w :=
  perm_comm_kr C2 (fun f g h => t3 g h f) C2_t3 (fun A f g h => kr_t3 A A A g h f) A w

theorem perm_comm_dv (P : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K))
    (hP : ∀ (X : Matrix (Lt m) (Lt m) K) f g h, P (dv X *ᵥ t3 f g h) = dv X *ᵥ P (t3 f g h))
    (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) : P (dv X *ᵥ w) = dv X *ᵥ P w := by
  have := lin_ext_t3 (F := P ∘ₗ Matrix.mulVecLin (dv X)) (G := Matrix.mulVecLin (dv X) ∘ₗ P)
    (fun x y z => by simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, hP])
  exact LinearMap.congr_fun this w

theorem P12_dv (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    P12 (dv X *ᵥ w) = dv X *ᵥ P12 w :=
  perm_comm_dv P12 (fun X f g h => by simp only [dv_t3, map_add, P12_t3]; abel) X w
theorem P13_dv (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    P13 (dv X *ᵥ w) = dv X *ᵥ P13 w :=
  perm_comm_dv P13 (fun X f g h => by simp only [dv_t3, map_add, P13_t3]; abel) X w
theorem P23_dv (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    P23 (dv X *ᵥ w) = dv X *ᵥ P23 w :=
  perm_comm_dv P23 (fun X f g h => by simp only [dv_t3, map_add, P23_t3]; abel) X w
theorem C1_dv (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    C1 (dv X *ᵥ w) = dv X *ᵥ C1 w :=
  perm_comm_dv C1 (fun X f g h => by simp only [dv_t3, map_add, C1_t3]; abel) X w
theorem C2_dv (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    C2 (dv X *ᵥ w) = dv X *ᵥ C2 w :=
  perm_comm_dv C2 (fun X f g h => by simp only [dv_t3, map_add, C2_t3]; abel) X w

/-! ## The position idempotents -/

/-- The symmetrizer `(1/6) Σ_σ σ`. -/
noncomputable def Es : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K) :=
  (6 : K)⁻¹ • (LinearMap.id + P12 + P13 + P23 + C1 + C2)

/-- The antisymmetrizer `(1/6) Σ_σ sgn σ σ`. -/
noncomputable def Ea : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K) :=
  (6 : K)⁻¹ • (LinearMap.id - P12 - P13 - P23 + C1 + C2)

/-- The first standard idempotent `(1 + P₁₂)/2 - Es`. -/
noncomputable def E1 : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K) :=
  (2 : K)⁻¹ • (LinearMap.id + P12) - Es

/-- The second standard idempotent `(1 - P₁₂)/2 - Ea`. -/
noncomputable def E2 : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K) :=
  (2 : K)⁻¹ • (LinearMap.id - P12) - Ea

theorem Es_apply (f : I3 (Lt m) → K) (x y z : Lt m) : Es f (x, y, z) =
    (6 : K)⁻¹ * (f (x, y, z) + f (y, x, z) + f (z, y, x) + f (x, z, y) + f (y, z, x) +
      f (z, x, y)) := by
  simp [Es]; ring

theorem Ea_apply (f : I3 (Lt m) → K) (x y z : Lt m) : Ea f (x, y, z) =
    (6 : K)⁻¹ * (f (x, y, z) - f (y, x, z) - f (z, y, x) - f (x, z, y) + f (y, z, x) +
      f (z, x, y)) := by
  simp [Ea]; ring

theorem E1_apply (f : I3 (Lt m) → K) (x y z : Lt m) : E1 f (x, y, z) =
    (2 : K)⁻¹ * (f (x, y, z) + f (y, x, z)) - Es f (x, y, z) := by
  simp [E1]; ring

theorem E2_apply (f : I3 (Lt m) → K) (x y z : Lt m) : E2 f (x, y, z) =
    (2 : K)⁻¹ * (f (x, y, z) - f (y, x, z)) - Ea f (x, y, z) := by
  simp [E2]

section Idem

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

omit h2 h3 in
theorem six_ne_zero' (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (6 : K) ≠ 0 := by
  rw [show (6 : K) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3

theorem E_sum (f : I3 (Lt m) → K) : Es f + Ea f + E1 f + E2 f = f := by
  simp only [E1, E2, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply]
  funext ι
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have := six_ne_zero' h2 h3
  field_simp
  ring


theorem Es_idem (f : I3 (Lt m) → K) : Es (Es f) = Es f := by
  funext ⟨x, y, z⟩; simp only [Es_apply]; have := six_ne_zero' h2 h3; field_simp; ring

theorem Ea_idem (f : I3 (Lt m) → K) : Ea (Ea f) = Ea f := by
  funext ⟨x, y, z⟩; simp only [Ea_apply]; have := six_ne_zero' h2 h3; field_simp; ring

theorem E1_idem (f : I3 (Lt m) → K) : E1 (E1 f) = E1 f := by
  funext ⟨x, y, z⟩; simp only [E1_apply, Es_apply]; have := six_ne_zero' h2 h3; field_simp; ring

theorem E2_idem (f : I3 (Lt m) → K) : E2 (E2 f) = E2 f := by
  funext ⟨x, y, z⟩; simp only [E2_apply, Ea_apply]; have := six_ne_zero' h2 h3; field_simp; ring

omit h2 h3 in
theorem Es_Ea (f : I3 (Lt m) → K) : Es (Ea f) = 0 := by
  funext ⟨x, y, z⟩; simp only [Es_apply, Ea_apply, Pi.zero_apply]; ring

theorem Es_E1 (f : I3 (Lt m) → K) : Es (E1 f) = 0 := by
  funext ⟨x, y, z⟩
  simp only [Es_apply, E1_apply, Pi.zero_apply]
  have := six_ne_zero' h2 h3; field_simp; ring

theorem Ea_E1 (f : I3 (Lt m) → K) : Ea (E1 f) = 0 := by
  funext ⟨x, y, z⟩
  simp only [Ea_apply, E1_apply, Es_apply, Pi.zero_apply]
  have := six_ne_zero' h2 h3; field_simp; ring

end Idem

/-! ## Commutation of the idempotents -/

theorem Es_kr (A : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    Es (kr A A A *ᵥ w) = kr A A A *ᵥ Es w := by
  simp only [Es, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, P12_kr, P13_kr,
    P23_kr, C1_kr, C2_kr, Matrix.mulVec_add, Matrix.mulVec_smul]

theorem Ea_kr (A : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    Ea (kr A A A *ᵥ w) = kr A A A *ᵥ Ea w := by
  simp only [Ea, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_kr, P13_kr, P23_kr, C1_kr, C2_kr, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem E1_kr (A : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    E1 (kr A A A *ᵥ w) = kr A A A *ᵥ E1 w := by
  simp only [E1, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_kr, Es_kr, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem E2_kr (A : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    E2 (kr A A A *ᵥ w) = kr A A A *ᵥ E2 w := by
  simp only [E2, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_kr, Ea_kr, Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem Es_dv (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    Es (dv X *ᵥ w) = dv X *ᵥ Es w := by
  simp only [Es, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, P12_dv, P13_dv,
    P23_dv, C1_dv, C2_dv, Matrix.mulVec_add, Matrix.mulVec_smul]

theorem Ea_dv (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    Ea (dv X *ᵥ w) = dv X *ᵥ Ea w := by
  simp only [Ea, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_dv, P13_dv, P23_dv, C1_dv, C2_dv, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem E1_dv (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    E1 (dv X *ᵥ w) = dv X *ᵥ E1 w := by
  simp only [E1, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_dv, Es_dv, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem E2_dv (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) :
    E2 (dv X *ᵥ w) = dv X *ᵥ E2 w := by
  simp only [E2, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_dv, Ea_dv, Matrix.mulVec_sub, Matrix.mulVec_smul]

end GroupIso.W14Ax
