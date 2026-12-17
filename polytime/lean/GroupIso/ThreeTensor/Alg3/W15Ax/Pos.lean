import GroupIso.ThreeTensor.Alg3.W14Ax.Core

/-!
# The position action of `S₃` on a tensor cube over a general letter type

For the cube `V^{⊗3}`, `V = K^L`, in the coordinates `L × L × L → K` of `W14Ax/Core.lean`:

* the position permutations `P₁₂, P₁₃, P₂₃, C₁, C₂`, which commute with every `g ⊗ g ⊗ g` and every
  derivation `dv X` ("the position action of `S₃` commutes with the classical group", `cubic:weight-multiplicities`);
* the position idempotents of `cubic:weight-multiplicities` for `p > 3`: `Es = (1/6) Σ_σ σ`,
  `Ea = (1/6) Σ_σ sgn σ σ`, `E1 = (1 + P₁₂)/2 - Es`, `E2 = (1 - P₁₂)/2 - Ea`, four orthogonal
  idempotents with sum one;
* single-position actions and the derivation in coordinates (`dv_apply`), and the extension of
  linear identities from pure tensors (`lin_ext_t3`).

This generalizes `W14Ax/Pos.lean` (letters `Lt m`) to an arbitrary finite letter type, for the
orthogonal groups (letters `Lt m ⊕ Fin k`). All proved.
-/

namespace GroupIso.W15Ax

open Matrix GroupIso.W14Ax

variable {K : Type*} [Field K] {L : Type*} [Fintype L] [DecidableEq L]

/-- Swap of positions `1, 2`. -/
def P12 : (I3 L → K) →ₗ[K] (I3 L → K) where
  toFun f ι := f (ι.2.1, ι.1, ι.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Swap of positions `1, 3`. -/
def P13 : (I3 L → K) →ₗ[K] (I3 L → K) where
  toFun f ι := f (ι.2.2, ι.2.1, ι.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Swap of positions `2, 3`. -/
def P23 : (I3 L → K) →ₗ[K] (I3 L → K) where
  toFun f ι := f (ι.1, ι.2.2, ι.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A 3-cycle of the positions. -/
def C1 : (I3 L → K) →ₗ[K] (I3 L → K) where
  toFun f ι := f (ι.2.1, ι.2.2, ι.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The other 3-cycle of the positions. -/
def C2 : (I3 L → K) →ₗ[K] (I3 L → K) where
  toFun f ι := f (ι.2.2, ι.1, ι.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype L] [DecidableEq L] in
@[simp] theorem P12_apply (f : I3 L → K) (x y z : L) : P12 f (x, y, z) = f (y, x, z) := rfl
omit [Fintype L] [DecidableEq L] in
@[simp] theorem P13_apply (f : I3 L → K) (x y z : L) : P13 f (x, y, z) = f (z, y, x) := rfl
omit [Fintype L] [DecidableEq L] in
@[simp] theorem P23_apply (f : I3 L → K) (x y z : L) : P23 f (x, y, z) = f (x, z, y) := rfl
omit [Fintype L] [DecidableEq L] in
@[simp] theorem C1_apply (f : I3 L → K) (x y z : L) : C1 f (x, y, z) = f (y, z, x) := rfl
omit [Fintype L] [DecidableEq L] in
@[simp] theorem C2_apply (f : I3 L → K) (x y z : L) : C2 f (x, y, z) = f (z, x, y) := rfl

omit [Fintype L] [DecidableEq L] in
theorem P12_t3 (f g h : L → K) : P12 (t3 f g h) = t3 g f h := by
  funext ⟨x, y, z⟩; simp only [P12_apply, t3_apply]; ring
omit [Fintype L] [DecidableEq L] in
theorem P13_t3 (f g h : L → K) : P13 (t3 f g h) = t3 h g f := by
  funext ⟨x, y, z⟩; simp only [P13_apply, t3_apply]; ring
omit [Fintype L] [DecidableEq L] in
theorem P23_t3 (f g h : L → K) : P23 (t3 f g h) = t3 f h g := by
  funext ⟨x, y, z⟩; simp only [P23_apply, t3_apply]; ring
omit [Fintype L] [DecidableEq L] in
theorem C1_t3 (f g h : L → K) : C1 (t3 f g h) = t3 h f g := by
  funext ⟨x, y, z⟩; simp only [C1_apply, t3_apply]; ring
omit [Fintype L] [DecidableEq L] in
theorem C2_t3 (f g h : L → K) : C2 (t3 f g h) = t3 g h f := by
  funext ⟨x, y, z⟩; simp only [C2_apply, t3_apply]; ring

omit [Fintype L] in
theorem P12_bv (x y z : L) : P12 (bv (x, y, z) : I3 L → K) = bv (y, x, z) := by
  rw [bv_eq_t3, bv_eq_t3, P12_t3]
omit [Fintype L] in
theorem P13_bv (x y z : L) : P13 (bv (x, y, z) : I3 L → K) = bv (z, y, x) := by
  rw [bv_eq_t3, bv_eq_t3, P13_t3]
omit [Fintype L] in
theorem P23_bv (x y z : L) : P23 (bv (x, y, z) : I3 L → K) = bv (x, z, y) := by
  rw [bv_eq_t3, bv_eq_t3, P23_t3]
omit [Fintype L] in
theorem C1_bv (x y z : L) : C1 (bv (x, y, z) : I3 L → K) = bv (z, x, y) := by
  rw [bv_eq_t3, bv_eq_t3, C1_t3]
omit [Fintype L] in
theorem C2_bv (x y z : L) : C2 (bv (x, y, z) : I3 L → K) = bv (y, z, x) := by
  rw [bv_eq_t3, bv_eq_t3, C2_t3]


/-! ## Coordinates -/

/-- Two linear maps on the cube agreeing on pure tensors of basis vectors agree. -/
theorem lin_ext_t3 {M : Type*} [AddCommGroup M] [Module K M]
    {F G : (I3 L → K) →ₗ[K] M}
    (h : ∀ x y z : L, F (t3 (ev x) (ev y) (ev z)) = G (t3 (ev x) (ev y) (ev z))) : F = G := by
  refine LinearMap.pi_ext fun ι c => ?_
  have e : (Pi.single ι c : I3 L → K) = c • bv ι := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  obtain ⟨x, y, z⟩ := ι
  rw [e, map_smul, map_smul, bv_eq_t3, h]

theorem kr_X11_apply (X : Matrix L L K) (w : I3 L → K) (x y z : L) :
    (kr X 1 1 *ᵥ w) (x, y, z) = ∑ u, X x u * w (u, y, z) := by
  simp [Matrix.mulVec, dotProduct, kr_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem kr_1X1_apply (X : Matrix L L K) (w : I3 L → K) (x y z : L) :
    (kr 1 X 1 *ᵥ w) (x, y, z) = ∑ v, X y v * w (x, v, z) := by
  simp [Matrix.mulVec, dotProduct, kr_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem kr_11X_apply (X : Matrix L L K) (w : I3 L → K) (x y z : L) :
    (kr 1 1 X *ᵥ w) (x, y, z) = ∑ t, X z t * w (x, y, t) := by
  simp [Matrix.mulVec, dotProduct, kr_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem dv_apply (X : Matrix L L K) (w : I3 L → K) (x y z : L) :
    (dv X *ᵥ w) (x, y, z) =
      ∑ u, X x u * w (u, y, z) + ∑ v, X y v * w (x, v, z) + ∑ t, X z t * w (x, y, t) := by
  simp only [dv, Matrix.add_mulVec, Pi.add_apply, kr_X11_apply, kr_1X1_apply, kr_11X_apply]

omit [DecidableEq L] in
theorem kr_apply3 (g : Matrix L L K) (w : I3 L → K) (x y z : L) :
    (kr g g g *ᵥ w) (x, y, z) = ∑ u, ∑ v, ∑ t, g x u * (g y v * g z t) * w (u, v, t) := by
  simp only [Matrix.mulVec, dotProduct, kr_apply, Fintype.sum_prod_type]

theorem dv_bv (X : Matrix L L K) (x y z : L) :
    dv X *ᵥ bv (x, y, z) = t3 (X *ᵥ ev x) (ev y) (ev z) + t3 (ev x) (X *ᵥ ev y) (ev z) +
      t3 (ev x) (ev y) (X *ᵥ ev z) := by
  rw [bv_eq_t3, dv_t3]

theorem mulVec_ev (M : Matrix L L K) (u : L) : M *ᵥ ev u = fun x => M x u := by
  funext x; simp

/-! ## Commutation with the group and the Lie algebra -/

/-- A position permutation acting on pure tensors by permuting the factors commutes with
`g ⊗ g ⊗ g` and with `dv X`. -/
theorem perm_comm_kr (P : (I3 L → K) →ₗ[K] (I3 L → K))
    (π : (L → K) → (L → K) → (L → K) → I3 L → K)
    (hP : ∀ f g h, P (t3 f g h) = π f g h)
    (hπ : ∀ (A : Matrix L L K) f g h, kr A A A *ᵥ π f g h = π (A *ᵥ f) (A *ᵥ g) (A *ᵥ h))
    (A : Matrix L L K) (w : I3 L → K) : P (kr A A A *ᵥ w) = kr A A A *ᵥ P w := by
  have := lin_ext_t3 (F := P ∘ₗ Matrix.mulVecLin (kr A A A)) (G := Matrix.mulVecLin (kr A A A) ∘ₗ P)
    (fun x y z => by simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, kr_t3, hP, hπ])
  exact LinearMap.congr_fun this w

theorem P12_kr (A : Matrix L L K) (w : I3 L → K) :
    P12 (kr A A A *ᵥ w) = kr A A A *ᵥ P12 w :=
  perm_comm_kr P12 (fun f g h => t3 g f h) P12_t3 (fun A f g h => kr_t3 A A A g f h) A w
theorem P13_kr (A : Matrix L L K) (w : I3 L → K) :
    P13 (kr A A A *ᵥ w) = kr A A A *ᵥ P13 w :=
  perm_comm_kr P13 (fun f g h => t3 h g f) P13_t3 (fun A f g h => kr_t3 A A A h g f) A w
theorem P23_kr (A : Matrix L L K) (w : I3 L → K) :
    P23 (kr A A A *ᵥ w) = kr A A A *ᵥ P23 w :=
  perm_comm_kr P23 (fun f g h => t3 f h g) P23_t3 (fun A f g h => kr_t3 A A A f h g) A w
theorem C1_kr (A : Matrix L L K) (w : I3 L → K) :
    C1 (kr A A A *ᵥ w) = kr A A A *ᵥ C1 w :=
  perm_comm_kr C1 (fun f g h => t3 h f g) C1_t3 (fun A f g h => kr_t3 A A A h f g) A w
theorem C2_kr (A : Matrix L L K) (w : I3 L → K) :
    C2 (kr A A A *ᵥ w) = kr A A A *ᵥ C2 w :=
  perm_comm_kr C2 (fun f g h => t3 g h f) C2_t3 (fun A f g h => kr_t3 A A A g h f) A w

theorem perm_comm_dv (P : (I3 L → K) →ₗ[K] (I3 L → K))
    (hP : ∀ (X : Matrix L L K) f g h, P (dv X *ᵥ t3 f g h) = dv X *ᵥ P (t3 f g h))
    (X : Matrix L L K) (w : I3 L → K) : P (dv X *ᵥ w) = dv X *ᵥ P w := by
  have := lin_ext_t3 (F := P ∘ₗ Matrix.mulVecLin (dv X)) (G := Matrix.mulVecLin (dv X) ∘ₗ P)
    (fun x y z => by simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, hP])
  exact LinearMap.congr_fun this w

theorem P12_dv (X : Matrix L L K) (w : I3 L → K) :
    P12 (dv X *ᵥ w) = dv X *ᵥ P12 w :=
  perm_comm_dv P12 (fun X f g h => by simp only [dv_t3, map_add, P12_t3]; abel) X w
theorem P13_dv (X : Matrix L L K) (w : I3 L → K) :
    P13 (dv X *ᵥ w) = dv X *ᵥ P13 w :=
  perm_comm_dv P13 (fun X f g h => by simp only [dv_t3, map_add, P13_t3]; abel) X w
theorem P23_dv (X : Matrix L L K) (w : I3 L → K) :
    P23 (dv X *ᵥ w) = dv X *ᵥ P23 w :=
  perm_comm_dv P23 (fun X f g h => by simp only [dv_t3, map_add, P23_t3]; abel) X w
theorem C1_dv (X : Matrix L L K) (w : I3 L → K) :
    C1 (dv X *ᵥ w) = dv X *ᵥ C1 w :=
  perm_comm_dv C1 (fun X f g h => by simp only [dv_t3, map_add, C1_t3]; abel) X w
theorem C2_dv (X : Matrix L L K) (w : I3 L → K) :
    C2 (dv X *ᵥ w) = dv X *ᵥ C2 w :=
  perm_comm_dv C2 (fun X f g h => by simp only [dv_t3, map_add, C2_t3]; abel) X w

/-! ## The position idempotents -/

/-- The symmetrizer `(1/6) Σ_σ σ`. -/
noncomputable def Es : (I3 L → K) →ₗ[K] (I3 L → K) :=
  (6 : K)⁻¹ • (LinearMap.id + P12 + P13 + P23 + C1 + C2)

/-- The antisymmetrizer `(1/6) Σ_σ sgn σ σ`. -/
noncomputable def Ea : (I3 L → K) →ₗ[K] (I3 L → K) :=
  (6 : K)⁻¹ • (LinearMap.id - P12 - P13 - P23 + C1 + C2)

/-- The first standard idempotent `(1 + P₁₂)/2 - Es`. -/
noncomputable def E1 : (I3 L → K) →ₗ[K] (I3 L → K) :=
  (2 : K)⁻¹ • (LinearMap.id + P12) - Es

/-- The second standard idempotent `(1 - P₁₂)/2 - Ea`. -/
noncomputable def E2 : (I3 L → K) →ₗ[K] (I3 L → K) :=
  (2 : K)⁻¹ • (LinearMap.id - P12) - Ea

omit [Fintype L] [DecidableEq L] in
theorem Es_apply (f : I3 L → K) (x y z : L) : Es f (x, y, z) =
    (6 : K)⁻¹ * (f (x, y, z) + f (y, x, z) + f (z, y, x) + f (x, z, y) + f (y, z, x) +
      f (z, x, y)) := by
  simp [Es]; ring

omit [Fintype L] [DecidableEq L] in
theorem Ea_apply (f : I3 L → K) (x y z : L) : Ea f (x, y, z) =
    (6 : K)⁻¹ * (f (x, y, z) - f (y, x, z) - f (z, y, x) - f (x, z, y) + f (y, z, x) +
      f (z, x, y)) := by
  simp [Ea]; ring

omit [Fintype L] [DecidableEq L] in
theorem E1_apply (f : I3 L → K) (x y z : L) : E1 f (x, y, z) =
    (2 : K)⁻¹ * (f (x, y, z) + f (y, x, z)) - Es f (x, y, z) := by
  simp [E1]; ring

omit [Fintype L] [DecidableEq L] in
theorem E2_apply (f : I3 L → K) (x y z : L) : E2 f (x, y, z) =
    (2 : K)⁻¹ * (f (x, y, z) - f (y, x, z)) - Ea f (x, y, z) := by
  simp [E2]

section Idem

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

omit h2 h3 in
theorem six_ne_zero' (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (6 : K) ≠ 0 := by
  rw [show (6 : K) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3

omit [Fintype L] [DecidableEq L] in
theorem E_sum (f : I3 L → K) : Es f + Ea f + E1 f + E2 f = f := by
  simp only [E1, E2, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply]
  funext ι
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have := six_ne_zero' h2 h3
  field_simp
  ring


omit [Fintype L] [DecidableEq L] in
theorem Es_idem (f : I3 L → K) : Es (Es f) = Es f := by
  funext ⟨x, y, z⟩; simp only [Es_apply]; have := six_ne_zero' h2 h3; field_simp; ring

omit [Fintype L] [DecidableEq L] in
theorem Ea_idem (f : I3 L → K) : Ea (Ea f) = Ea f := by
  funext ⟨x, y, z⟩; simp only [Ea_apply]; have := six_ne_zero' h2 h3; field_simp; ring

omit [Fintype L] [DecidableEq L] in
theorem E1_idem (f : I3 L → K) : E1 (E1 f) = E1 f := by
  funext ⟨x, y, z⟩; simp only [E1_apply, Es_apply]; have := six_ne_zero' h2 h3; field_simp; ring

omit [Fintype L] [DecidableEq L] in
theorem E2_idem (f : I3 L → K) : E2 (E2 f) = E2 f := by
  funext ⟨x, y, z⟩; simp only [E2_apply, Ea_apply]; have := six_ne_zero' h2 h3; field_simp; ring

omit h2 h3 [Fintype L] [DecidableEq L] in
theorem Es_Ea (f : I3 L → K) : Es (Ea f) = 0 := by
  funext ⟨x, y, z⟩; simp only [Es_apply, Ea_apply, Pi.zero_apply]; ring

omit [Fintype L] [DecidableEq L] in
theorem Es_E1 (f : I3 L → K) : Es (E1 f) = 0 := by
  funext ⟨x, y, z⟩
  simp only [Es_apply, E1_apply, Pi.zero_apply]
  have := six_ne_zero' h2 h3; field_simp; ring

omit [Fintype L] [DecidableEq L] in
theorem Ea_E1 (f : I3 L → K) : Ea (E1 f) = 0 := by
  funext ⟨x, y, z⟩
  simp only [Ea_apply, E1_apply, Es_apply, Pi.zero_apply]
  have := six_ne_zero' h2 h3; field_simp; ring

end Idem

/-! ## Commutation of the idempotents -/

theorem Es_kr (A : Matrix L L K) (w : I3 L → K) :
    Es (kr A A A *ᵥ w) = kr A A A *ᵥ Es w := by
  simp only [Es, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, P12_kr, P13_kr,
    P23_kr, C1_kr, C2_kr, Matrix.mulVec_add, Matrix.mulVec_smul]

theorem Ea_kr (A : Matrix L L K) (w : I3 L → K) :
    Ea (kr A A A *ᵥ w) = kr A A A *ᵥ Ea w := by
  simp only [Ea, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_kr, P13_kr, P23_kr, C1_kr, C2_kr, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem E1_kr (A : Matrix L L K) (w : I3 L → K) :
    E1 (kr A A A *ᵥ w) = kr A A A *ᵥ E1 w := by
  simp only [E1, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_kr, Es_kr, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem E2_kr (A : Matrix L L K) (w : I3 L → K) :
    E2 (kr A A A *ᵥ w) = kr A A A *ᵥ E2 w := by
  simp only [E2, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_kr, Ea_kr, Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem Es_dv (X : Matrix L L K) (w : I3 L → K) :
    Es (dv X *ᵥ w) = dv X *ᵥ Es w := by
  simp only [Es, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, P12_dv, P13_dv,
    P23_dv, C1_dv, C2_dv, Matrix.mulVec_add, Matrix.mulVec_smul]

theorem Ea_dv (X : Matrix L L K) (w : I3 L → K) :
    Ea (dv X *ᵥ w) = dv X *ᵥ Ea w := by
  simp only [Ea, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_dv, P13_dv, P23_dv, C1_dv, C2_dv, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem E1_dv (X : Matrix L L K) (w : I3 L → K) :
    E1 (dv X *ᵥ w) = dv X *ᵥ E1 w := by
  simp only [E1, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_dv, Es_dv, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem E2_dv (X : Matrix L L K) (w : I3 L → K) :
    E2 (dv X *ᵥ w) = dv X *ᵥ E2 w := by
  simp only [E2, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_dv, Ea_dv, Matrix.mulVec_sub, Matrix.mulVec_smul]

end GroupIso.W15Ax
