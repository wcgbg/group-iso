import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Transport modulo pairing insertions: the mathematical core

The proof of `cubic:pairing-transport` (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`): comparisons modulo pairing
insertions become ordinary comparisons of an augmented tensor under a group of shears.

Let a group `G` act on `X₁, X₂, X₃`, let `t` be a function of three arguments (a trilinear form)
and let `r = (r₁, r₂, r₃)`, `r_i : X_i → (forms on X_j × X_k)`, be insertion data, with
`φ(r)(x₁, x₂, x₃) = r₁(x₁)(x₂, x₃) + r₂(x₂)(x₁, x₃) + r₃(x₃)(x₁, x₂)`. On `X̃_i = X_i × B_i`
(here `B_i` is the space of all functions of the other two arguments) put

* `aug t (x₁ + β₁, x₂ + β₂, x₃ + β₃) = t(x) + β₁(x₂, x₃) + β₂(x₁, x₃) + β₃(x₁, x₂)` (`aug`);
* the shear `s_r(x_i, β_i) = (x_i, β_i + r_i(x_i))` (`shear`);
* `d_h(x_i, β_i) = (h x_i, h·β_i)`, with the contragredient action on forms (`dAct`).

Functions of three arguments carry the action `(g·F)(y) = F(g⁻¹ y)` (`permAct`). Then:

* `permAct_shear_aug`: `s_r · t̃ = (t - φ(r))~`;
* `permAct_dAct_aug`: `d_h · t̃ = (h·t)~`;
* `dAct_shear_dAct_inv`: `d_h s_r d_h⁻¹ = s_{h·r}`; `shear_mul`, `dAct_mul`;
* `aug_injective`: `t ↦ t̃` is injective;
* `pairing_core`: `(s_r d_h) · t̃ = t̃' ↔ h·t - φ(r) = t'`;
* `closure_shear_dAct`: for a `G`-invariant additive subgroup `R` of insertion data, the group
  `Ã = ⟨d_h, s_r : r ∈ R⟩` is `{s_r d_h : r ∈ R, h ∈ G}`, and `s_r d_h` acts on the original
  coordinates as `h` (`shear_dAct_fst`);
* `pairing_transporter`: hence an element `s_r d_h` of `Ã` transports `t̃` to `t̃'` for some
  `r ∈ R` exactly when `h·t - t' ∈ φ(R)`: the projection of the augmented transporter is the
  transporter of `t + N` to `t' + N` with `N = φ(R)` (`cubic:pairing-transport`).

No linearity is needed for these identities; the paper applies them to trilinear forms and
bilinear pairings.
-/

namespace GroupIso.ThreeTensor.Alg

open Equiv

section Core

variable {K : Type*} [CommRing K] {G : Type*} [Group G] {X₁ X₂ X₃ : Type*}
  [MulAction G X₁] [MulAction G X₂] [MulAction G X₃]

variable (K X₁ X₂ X₃) in
/-- Functions of three arguments (trilinear forms). -/
abbrev Tri : Type _ := X₁ → X₂ → X₃ → K

variable (K X₁ X₂ X₃) in
/-- Insertion data `r = (r₁, r₂, r₃)`, `r_i : X_i → (forms on the other two spaces)`. -/
abbrev Ins : Type _ := (X₁ → X₂ → X₃ → K) × (X₂ → X₁ → X₃ → K) × (X₃ → X₁ → X₂ → K)

/-- The insertion map `φ(r)(x₁, x₂, x₃) = r₁(x₁)(x₂, x₃) + r₂(x₂)(x₁, x₃) + r₃(x₃)(x₁, x₂)`. -/
def insMap (r : Ins K X₁ X₂ X₃) : Tri K X₁ X₂ X₃ :=
  fun x₁ x₂ x₃ => r.1 x₁ x₂ x₃ + r.2.1 x₂ x₁ x₃ + r.2.2 x₃ x₁ x₂

/-- The contragredient action on forms of two arguments: `(h·β)(u, v) = β(h⁻¹u, h⁻¹v)`. -/
def biAct {U V : Type*} [MulAction G U] [MulAction G V] (h : G) (β : U → V → K) : U → V → K :=
  fun u v => β (h⁻¹ • u) (h⁻¹ • v)

/-- The contragredient action on functions of three arguments. -/
def triAct (h : G) (t : Tri K X₁ X₂ X₃) : Tri K X₁ X₂ X₃ :=
  fun x₁ x₂ x₃ => t (h⁻¹ • x₁) (h⁻¹ • x₂) (h⁻¹ • x₃)

/-- The induced action on insertion data: `(h·r)_i(x) = h·(r_i(h⁻¹x))`. -/
def insAct (h : G) (r : Ins K X₁ X₂ X₃) : Ins K X₁ X₂ X₃ :=
  (fun x => biAct h (r.1 (h⁻¹ • x)), fun x => biAct h (r.2.1 (h⁻¹ • x)),
    fun x => biAct h (r.2.2 (h⁻¹ • x)))

variable (K X₁ X₂ X₃) in
/-- The augmented spaces `X̃_i = X_i × (forms on the other two spaces)`, as a triple of types. -/
abbrev Aug : Type _ :=
  Perm (X₁ × (X₂ → X₃ → K)) × Perm (X₂ × (X₁ → X₃ → K)) × Perm (X₃ × (X₁ → X₂ → K))

/-- The augmented tensor `t̃(x + β) = t(x) + β₁(x₂, x₃) + β₂(x₁, x₃) + β₃(x₁, x₂)`. -/
def aug (t : Tri K X₁ X₂ X₃) :
    X₁ × (X₂ → X₃ → K) → X₂ × (X₁ → X₃ → K) → X₃ × (X₁ → X₂ → K) → K :=
  fun y₁ y₂ y₃ => t y₁.1 y₂.1 y₃.1 + y₁.2 y₂.1 y₃.1 + y₂.2 y₁.1 y₃.1 + y₃.2 y₁.1 y₂.1

/-- Triples of permutations act on functions of three arguments by `(g·F)(y) = F(g⁻¹ y)`. -/
def permAct (g : Aug K X₁ X₂ X₃)
    (F : X₁ × (X₂ → X₃ → K) → X₂ × (X₁ → X₃ → K) → X₃ × (X₁ → X₂ → K) → K) :
    X₁ × (X₂ → X₃ → K) → X₂ × (X₁ → X₃ → K) → X₃ × (X₁ → X₂ → K) → K :=
  fun y₁ y₂ y₃ => F (g.1⁻¹ y₁) (g.2.1⁻¹ y₂) (g.2.2⁻¹ y₃)

omit [CommRing K] in
theorem permAct_mul (g g' : Aug K X₁ X₂ X₃)
    (F : X₁ × (X₂ → X₃ → K) → X₂ × (X₁ → X₃ → K) → X₃ × (X₁ → X₂ → K) → K) :
    permAct (g * g') F = permAct g (permAct g' F) := by
  funext y₁ y₂ y₃
  simp [permAct, mul_inv_rev, Perm.mul_apply]

/-- The shear `(x, β) ↦ (x, β + f(x))` of `X × B`, as a permutation. -/
def shearPerm {X B : Type*} [AddGroup B] (f : X → B) : Perm (X × B) where
  toFun y := (y.1, y.2 + f y.1)
  invFun y := (y.1, y.2 - f y.1)
  left_inv y := by simp
  right_inv y := by simp

/-- The shear `s_r(x_i, β_i) = (x_i, β_i + r_i(x_i))`. -/
def shear (r : Ins K X₁ X₂ X₃) : Aug K X₁ X₂ X₃ :=
  (shearPerm r.1, shearPerm r.2.1, shearPerm r.2.2)

/-- `d_h(x, β) = (h x, h·β)` on `X × (forms on U × V)`. -/
def dPerm {X U V : Type*} [MulAction G X] [MulAction G U] [MulAction G V] (h : G) :
    Perm (X × (U → V → K)) where
  toFun y := (h • y.1, biAct h y.2)
  invFun y := (h⁻¹ • y.1, biAct h⁻¹ y.2)
  left_inv y := by
    ext <;> simp [biAct, smul_smul]
  right_inv y := by
    ext <;> simp [biAct, smul_smul]

/-- `d_h = h_{X_i} ⊕ h_{B_i}`. -/
def dAct (h : G) : Aug K X₁ X₂ X₃ := (dPerm h, dPerm h, dPerm h)

/-- **`s_r · t̃ = (t - φ(r))~`** (`cubic:pairing-transport`). -/
theorem permAct_shear_aug (r : Ins K X₁ X₂ X₃) (t : Tri K X₁ X₂ X₃) :
    permAct (shear r) (aug t) = aug (t - insMap r) := by
  funext y₁ y₂ y₃
  simp only [permAct, shear, aug, insMap, Perm.inv_def, shearPerm, Equiv.coe_fn_symm_mk,
    Pi.sub_apply]
  ring

/-- **`d_h · t̃ = (h·t)~`** (`cubic:pairing-transport`). -/
theorem permAct_dAct_aug (h : G) (t : Tri K X₁ X₂ X₃) :
    permAct (dAct h) (aug t) = aug (triAct h t) := by
  funext y₁ y₂ y₃
  simp [permAct, dAct, aug, triAct, Perm.inv_def, dPerm, biAct]

/-- `t ↦ t̃` is injective: `t̃` restricts to `t` on the original coordinates. -/
theorem aug_injective : Function.Injective (aug (K := K) (X₁ := X₁) (X₂ := X₂) (X₃ := X₃)) := by
  intro t t' h
  funext x₁ x₂ x₃
  have := congrFun (congrFun (congrFun h (x₁, 0)) (x₂, 0)) (x₃, 0)
  simpa [aug] using this

/-- **`(s_r d_h) · t̃ = t̃' ↔ h·t - φ(r) = t'`** (`cubic:pairing-transport`). -/
theorem pairing_core (r : Ins K X₁ X₂ X₃) (h : G) (t t' : Tri K X₁ X₂ X₃) :
    permAct (shear r * dAct h) (aug t) = aug t' ↔ triAct h t - insMap r = t' := by
  rw [permAct_mul, permAct_dAct_aug, permAct_shear_aug]
  exact aug_injective.eq_iff

theorem shearPerm_mul {X B : Type*} [AddCommGroup B] (f f' : X → B) :
    shearPerm f * shearPerm f' = shearPerm (f + f') := by
  ext y <;> simp [shearPerm, Perm.mul_apply, add_assoc, add_comm (f' y.1)]

theorem shear_mul (r r' : Ins K X₁ X₂ X₃) : shear r * shear r' = shear (r + r') := by
  simp only [shear, Prod.mk_mul_mk, shearPerm_mul]
  rfl

theorem shear_zero : shear (0 : Ins K X₁ X₂ X₃) = 1 := by
  ext y <;> simp [shear, shearPerm]

omit [CommRing K] in
theorem dPerm_mul {X U V : Type*} [MulAction G X] [MulAction G U] [MulAction G V] (h h' : G) :
    (dPerm (K := K) (X := X) (U := U) (V := V) (h * h')) = dPerm h * dPerm h' := by
  ext y
  · simp [dPerm, Perm.mul_apply, mul_smul]
  · simp [dPerm, Perm.mul_apply, biAct, mul_smul]

omit [CommRing K] in
theorem dAct_mul (h h' : G) :
    (dAct (h * h') : Aug K X₁ X₂ X₃) = dAct h * dAct h' := by
  simp only [dAct, dPerm_mul, Prod.mk_mul_mk]

omit [CommRing K] in
theorem dAct_one : (dAct (1 : G) : Aug K X₁ X₂ X₃) = 1 := by
  have := dAct_mul (K := K) (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) (1 : G) 1
  rw [one_mul] at this
  exact (mul_eq_left.1 this.symm)

omit [CommRing K] in
theorem dAct_inv (h : G) : (dAct h⁻¹ : Aug K X₁ X₂ X₃) = (dAct h)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← dAct_mul, inv_mul_cancel, dAct_one]

theorem dPerm_shearPerm {X U V : Type*} [MulAction G X] [MulAction G U] [MulAction G V] (h : G)
    (f : X → U → V → K) :
    dPerm (K := K) h * shearPerm f * (dPerm h)⁻¹ =
      shearPerm (fun x => biAct h (f (h⁻¹ • x))) := by
  ext y
  · simp [dPerm, shearPerm, Perm.mul_apply, Perm.inv_def]
  · simp [dPerm, shearPerm, Perm.mul_apply, Perm.inv_def, biAct]

/-- **`d_h s_r d_h⁻¹ = s_{h·r}`** (`cubic:pairing-transport`). -/
theorem dAct_shear_dAct_inv (h : G) (r : Ins K X₁ X₂ X₃) :
    dAct h * shear r * (dAct h)⁻¹ = shear (insAct h r) := by
  simp only [dAct, shear, insAct, Prod.mk_mul_mk, Prod.inv_mk, dPerm_shearPerm]

/-- `s_r d_h` acts on the original coordinates as `h` (the projection `π`). -/
theorem shear_dAct_fst (r : Ins K X₁ X₂ X₃) (h : G) (y : X₁ × (X₂ → X₃ → K))
    (y₂ : X₂ × (X₁ → X₃ → K)) (y₃ : X₃ × (X₁ → X₂ → K)) :
    ((shear r * dAct h).1 y).1 = h • y.1 ∧ ((shear r * dAct h).2.1 y₂).1 = h • y₂.1 ∧
      ((shear r * dAct h).2.2 y₃).1 = h • y₃.1 := by
  simp [shear, dAct, shearPerm, dPerm, Perm.mul_apply]

/-- **`Ã = R ⋊ A`** (`cubic:pairing-transport`): for an additive subgroup `R` of insertion data that
is invariant under `G`, the group generated by the `d_h` and the shears `s_r`, `r ∈ R`, consists of
the products `s_r d_h`. -/
theorem closure_shear_dAct (R : AddSubgroup (Ins K X₁ X₂ X₃))
    (hR : ∀ h : G, ∀ r ∈ R, insAct h r ∈ R) :
    (Subgroup.closure ({g | ∃ h : G, g = dAct h} ∪ {g | ∃ r ∈ R, g = shear r}) : Set _) =
      {g : Aug K X₁ X₂ X₃ | ∃ r ∈ R, ∃ h : G, g = shear r * dAct h} := by
  -- the products `s_r d_h` form a subgroup
  let S : Subgroup (Aug K X₁ X₂ X₃) :=
    { carrier := {g | ∃ r ∈ R, ∃ h : G, g = shear r * dAct h}
      one_mem' := ⟨0, R.zero_mem, 1, by rw [shear_zero, dAct_one, one_mul]⟩
      mul_mem' := by
        rintro _ _ ⟨r, hr, h, rfl⟩ ⟨r', hr', h', rfl⟩
        refine ⟨r + insAct h r', R.add_mem hr (hR h r' hr'), h * h', ?_⟩
        rw [← shear_mul, ← dAct_shear_dAct_inv, dAct_mul]
        group
      inv_mem' := by
        rintro _ ⟨r, hr, h, rfl⟩
        refine ⟨insAct h⁻¹ (-r), hR _ _ (R.neg_mem hr), h⁻¹, ?_⟩
        have hneg : (shear r)⁻¹ = shear (-r) := by
          rw [eq_comm, eq_inv_iff_mul_eq_one, shear_mul, neg_add_cancel, shear_zero]
        rw [← dAct_shear_dAct_inv, dAct_inv, inv_inv, mul_inv_rev, hneg]
        group }
  have hS : Subgroup.closure ({g | ∃ h : G, g = dAct h} ∪ {g | ∃ r ∈ R, g = shear r}) = S := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g (⟨h, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact ⟨0, R.zero_mem, h, by rw [shear_zero, one_mul]⟩
      · exact ⟨r, hr, 1, by rw [dAct_one, mul_one]⟩
    · rintro g ⟨r, hr, h, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ⟨r, hr, rfl⟩))
        (Subgroup.subset_closure (Or.inl ⟨h, rfl⟩))
  rw [hS]
  rfl

/-- **The augmented transporter projects onto the transporter modulo `N = φ(R)`** (`cubic:pairing-transport`): `h` is the original-coordinate part of an element `s_r d_h ∈ Ã`, `r ∈ R`, carrying
`t̃` to `t̃'` exactly when `h·t - t' ∈ φ(R)`. With `t' = t` this identifies the projection of the
stabilizer of `t̃` with the stabilizer of `t + N`. -/
theorem pairing_transporter (R : AddSubgroup (Ins K X₁ X₂ X₃)) (h : G) (t t' : Tri K X₁ X₂ X₃) :
    (∃ r ∈ R, permAct (shear r * dAct h) (aug t) = aug t') ↔
      ∃ r ∈ R, triAct h t - t' = insMap r := by
  simp only [pairing_core]
  constructor
  · rintro ⟨r, hr, e⟩
    exact ⟨r, hr, by rw [← e]; abel⟩
  · rintro ⟨r, hr, e⟩
    exact ⟨r, hr, by rw [← e]; abel⟩

end Core

end GroupIso.ThreeTensor.Alg
