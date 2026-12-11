import GroupIso.ThreeTensor.Alg3.W14Ax.Core

/-!
# Position operators on the cube over an arbitrary index type

For a finite type of letters `L` and the cube `V^{⊗3}` of `V = K^L` in coordinates (functions on
`I3 L = L × L × L`, with a matrix `A` acting by `kr A A A`), the position action of `S₃` commutes
with every `kr A A A` (`cubic:weight-multiplicities`: "The position action of `S_3` commutes with the classical
group"). This file is the version over `L` of `GroupIso.W16Ax` (`W16Ax/Pos.lean`, `Frob.lean`,
`Frob2.lean`, which are stated for `L = Fin n`), used for the symplectic cube in characteristic
`2` and `3` (`cubic:detection`):

* the swap `sw` of the last two positions, the rotation `rot`, `cyc = 1 + rot + rot²`,
  `psi = rot - rot²` and `om2 = 1 + sw`;
* the subspaces `Tp`, `Tm` (symmetric, antisymmetric in the last two positions), `RotK`
  (rotation invariant), `Gam = Tp ⊓ RotK` (`Γ³V`), `GamP` (invariant tensors with zero diagonal),
  `Alt` (alternating tensors: antisymmetric, rotation invariant, zero at repeated letters; the
  image of `Λ³V`), `Zp = Tp ⊓ ker cyc`, `Zm = Tm ⊓ ker cyc`;
* the diagonal `diagL : Γ³V → V^{[1]}` for `3 = 0` (`diagL_kr`) and `phiL f = (f(i, i, j))`, a map
  `Γ³V → V^{[1]} ⊗ V` for `2 = 0` (`phiL_kr`): the cubic, resp. quadratic, form of a symmetric
  form is additive in characteristic `3`, resp. `2`.
-/

namespace GroupIso.W18Ax

open GroupIso.W14Ax Matrix
open scoped Kronecker

variable {K : Type*} [Field K] {L : Type*} [Fintype L] [DecidableEq L]

omit [DecidableEq L] in
theorem kr_apply3L (A B C : Matrix L L K) (w : I3 L → K) (x y z : L) :
    (kr A B C *ᵥ w) (x, y, z) = ∑ u, ∑ v, ∑ t, A x u * (B y v * C z t) * w (u, v, t) := by
  simp only [Matrix.mulVec, dotProduct, kr_apply, Fintype.sum_prod_type]

/-! ## The operators -/

/-- The swap of the last two positions: `(sw f)(i, j, k) = f(i, k, j)`. -/
def sw : (I3 L → K) →ₗ[K] (I3 L → K) where
  toFun f ι := f (ι.1, ι.2.2, ι.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The rotation of the positions: `(rot f)(i, j, k) = f(k, i, j)`. -/
def rot : (I3 L → K) →ₗ[K] (I3 L → K) where
  toFun f ι := f (ι.2.2, ι.1, ι.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The cyclic sum `1 + rot + rot²`. -/
def cyc : (I3 L → K) →ₗ[K] (I3 L → K) := LinearMap.id + rot + rot ∘ₗ rot

/-- `psi = rot - rot²`. -/
def psi : (I3 L → K) →ₗ[K] (I3 L → K) := rot - rot ∘ₗ rot

/-- `1 - sw`. -/
def pim : (I3 L → K) →ₗ[K] (I3 L → K) := LinearMap.id - sw

/-- `1 + sw`. -/
def om2 : (I3 L → K) →ₗ[K] (I3 L → K) := LinearMap.id + sw

omit [Fintype L] [DecidableEq L] in
@[simp] theorem sw_apply (f : I3 L → K) (i j k : L) : sw f (i, j, k) = f (i, k, j) := rfl
omit [Fintype L] [DecidableEq L] in
@[simp] theorem rot_apply (f : I3 L → K) (i j k : L) : rot f (i, j, k) = f (k, i, j) := rfl
omit [Fintype L] [DecidableEq L] in
@[simp] theorem cyc_apply (f : I3 L → K) (i j k : L) :
    cyc f (i, j, k) = f (i, j, k) + f (k, i, j) + f (j, k, i) := rfl
omit [Fintype L] [DecidableEq L] in
@[simp] theorem psi_apply (f : I3 L → K) (i j k : L) :
    psi f (i, j, k) = f (k, i, j) - f (j, k, i) := rfl
omit [Fintype L] [DecidableEq L] in
@[simp] theorem pim_apply (f : I3 L → K) (i j k : L) :
    pim f (i, j, k) = f (i, j, k) - f (i, k, j) := rfl
omit [Fintype L] [DecidableEq L] in
@[simp] theorem om2_apply (f : I3 L → K) (i j k : L) :
    om2 f (i, j, k) = f (i, j, k) + f (i, k, j) := rfl

omit [DecidableEq L] in
theorem sw_kr (A : Matrix L L K) (f : I3 L → K) : sw (kr A A A *ᵥ f) = kr A A A *ᵥ sw f := by
  funext ⟨i, j, k⟩
  simp only [sw_apply, kr_apply3L]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => ?_
  ring

omit [DecidableEq L] in
theorem rot_kr (A : Matrix L L K) (f : I3 L → K) : rot (kr A A A *ᵥ f) = kr A A A *ᵥ rot f := by
  funext ⟨i, j, k⟩
  simp only [rot_apply, kr_apply3L]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => ?_
  ring

omit [DecidableEq L] in
theorem cyc_kr (A : Matrix L L K) (f : I3 L → K) : cyc (kr A A A *ᵥ f) = kr A A A *ᵥ cyc f := by
  simp only [cyc, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, rot_kr,
    Matrix.mulVec_add]

omit [DecidableEq L] in
theorem psi_kr (A : Matrix L L K) (f : I3 L → K) : psi (kr A A A *ᵥ f) = kr A A A *ᵥ psi f := by
  simp only [psi, LinearMap.sub_apply, LinearMap.comp_apply, rot_kr, Matrix.mulVec_sub]

omit [DecidableEq L] in
theorem pim_kr (A : Matrix L L K) (f : I3 L → K) : pim (kr A A A *ᵥ f) = kr A A A *ᵥ pim f := by
  simp only [pim, LinearMap.sub_apply, LinearMap.id_apply, sw_kr, Matrix.mulVec_sub]

omit [DecidableEq L] in
theorem om2_kr (A : Matrix L L K) (f : I3 L → K) : om2 (kr A A A *ᵥ f) = kr A A A *ᵥ om2 f := by
  simp only [om2, LinearMap.add_apply, LinearMap.id_apply, sw_kr, Matrix.mulVec_add]

/-! ## The subspaces -/

/-- Values at the triples `(i, j, j)`. -/
def repL : (I3 L → K) →ₗ[K] (L × L → K) where
  toFun f ι := f (ι.1, ι.2, ι.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The diagonal `f ↦ (f(i, i, i))_i`. -/
def diagL : (I3 L → K) →ₗ[K] (L → K) where
  toFun f i := f (i, i, i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype L] [DecidableEq L] in
@[simp] theorem diagL_apply (f : I3 L → K) (i : L) : diagL f i = f (i, i, i) := rfl

/-- Symmetric in the last two positions. -/
def Tp : Submodule K (I3 L → K) := LinearMap.ker (LinearMap.id - sw)

/-- Antisymmetric in the last two positions. -/
def Tm : Submodule K (I3 L → K) := LinearMap.ker (LinearMap.id + sw)

/-- Rotation invariant. -/
def RotK : Submodule K (I3 L → K) := LinearMap.ker (LinearMap.id - rot)

/-- The invariant tensors `Γ³V = (V^{⊗3})^{S₃}`. -/
def Gam : Submodule K (I3 L → K) := Tp ⊓ RotK

/-- Invariant tensors with zero diagonal. -/
def GamP : Submodule K (I3 L → K) := Gam ⊓ LinearMap.ker diagL

/-- Alternating tensors: antisymmetric, rotation invariant, zero at `(i, j, j)`. -/
def Alt : Submodule K (I3 L → K) := Tm ⊓ RotK ⊓ LinearMap.ker repL

/-- `Tp ⊓ ker cyc` (in characteristic `2`, the layer `E1` of `e V^{⊗3}`). -/
def Zp : Submodule K (I3 L → K) := Tp ⊓ LinearMap.ker cyc

/-- `Tm ⊓ ker cyc`. -/
def Zm : Submodule K (I3 L → K) := Tm ⊓ LinearMap.ker cyc

omit [Fintype L] [DecidableEq L] in
theorem mem_Tp {f : I3 L → K} : f ∈ Tp ↔ ∀ i j k, f (i, k, j) = f (i, j, k) := by
  simp only [Tp, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h i j k
    exact (congrFun h (i, j, k)).symm
  · intro h
    funext ⟨i, j, k⟩
    exact (h i j k).symm

omit [Fintype L] [DecidableEq L] in
theorem mem_Tm {f : I3 L → K} : f ∈ Tm ↔ ∀ i j k, f (i, k, j) = -f (i, j, k) := by
  simp only [Tm, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
  constructor
  · intro h i j k
    have := congrFun h (i, j, k)
    simp only [sw_apply, Pi.add_apply, Pi.zero_apply] at this
    linear_combination this
  · intro h
    funext ⟨i, j, k⟩
    simp only [sw_apply, Pi.add_apply, Pi.zero_apply]
    rw [h]
    ring

omit [Fintype L] [DecidableEq L] in
theorem mem_RotK {f : I3 L → K} : f ∈ RotK ↔ ∀ i j k, f (k, i, j) = f (i, j, k) := by
  simp only [RotK, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h i j k
    exact (congrFun h (i, j, k)).symm
  · intro h
    funext ⟨i, j, k⟩
    exact (h i j k).symm

omit [Fintype L] [DecidableEq L] in
theorem mem_ker_repL {f : I3 L → K} : f ∈ LinearMap.ker repL ↔ ∀ i j, f (i, j, j) = 0 := by
  simp only [LinearMap.mem_ker]
  constructor
  · intro h i j
    exact congrFun h (i, j)
  · intro h
    funext ⟨i, j⟩
    exact h i j

omit [Fintype L] [DecidableEq L] in
theorem mem_ker_diagL {f : I3 L → K} : f ∈ LinearMap.ker diagL ↔ ∀ i, f (i, i, i) = 0 := by
  simp only [LinearMap.mem_ker]
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

omit [Fintype L] [DecidableEq L] in
theorem mem_ker_cyc {f : I3 L → K} :
    f ∈ LinearMap.ker cyc ↔ ∀ i j k, f (i, j, k) + f (k, i, j) + f (j, k, i) = 0 := by
  simp only [LinearMap.mem_ker]
  constructor
  · intro h i j k
    exact congrFun h (i, j, k)
  · intro h
    funext ⟨i, j, k⟩
    exact h i j k

omit [Fintype L] [DecidableEq L] in
theorem mem_Gam {f : I3 L → K} :
    f ∈ Gam ↔ (∀ i j k, f (i, k, j) = f (i, j, k)) ∧ ∀ i j k, f (k, i, j) = f (i, j, k) := by
  simp only [Gam, Submodule.mem_inf, mem_Tp, mem_RotK]

omit [Fintype L] [DecidableEq L] in
theorem mem_Alt {f : I3 L → K} :
    f ∈ Alt ↔ (∀ i j k, f (i, k, j) = -f (i, j, k)) ∧ (∀ i j k, f (k, i, j) = f (i, j, k)) ∧
      ∀ i j, f (i, j, j) = 0 := by
  simp only [Alt, Submodule.mem_inf, mem_Tm, mem_RotK, mem_ker_repL, and_assoc]

omit [Fintype L] [DecidableEq L] in
/-- All the values of a symmetric tensor under the permutations of the positions. -/
theorem gam_vals {f : I3 L → K} (hf : f ∈ Gam) (a b c : L) :
    f (a, c, b) = f (a, b, c) ∧ f (b, a, c) = f (a, b, c) ∧ f (b, c, a) = f (a, b, c) ∧
      f (c, a, b) = f (a, b, c) ∧ f (c, b, a) = f (a, b, c) := by
  obtain ⟨h1, h2⟩ := mem_Gam.1 hf
  refine ⟨h1 a b c, ?_, (h2 b c a).symm, h2 a b c, ?_⟩
  · rw [h1 b c a, ← h2 b c a]
  · rw [h1 c a b, h2 a b c]

omit [Fintype L] [DecidableEq L] in
/-- All the values of an alternating tensor under the permutations of the positions. -/
theorem alt_vals {f : I3 L → K} (hf : f ∈ Alt) (a b c : L) :
    f (a, c, b) = -f (a, b, c) ∧ f (b, a, c) = -f (a, b, c) ∧ f (b, c, a) = f (a, b, c) ∧
      f (c, a, b) = f (a, b, c) ∧ f (c, b, a) = -f (a, b, c) := by
  obtain ⟨h1, h2, -⟩ := mem_Alt.1 hf
  refine ⟨h1 a b c, ?_, (h2 b c a).symm, h2 a b c, ?_⟩
  · rw [h1 b c a, ← h2 b c a]
  · rw [h1 c a b, h2 a b c]

omit [Fintype L] [DecidableEq L] in
/-- Alternating tensors vanish at every triple with a repeated letter. -/
theorem alt_rep {f : I3 L → K} (hf : f ∈ Alt) (i j : L) :
    f (i, j, j) = 0 ∧ f (j, i, j) = 0 ∧ f (j, j, i) = 0 := by
  obtain ⟨-, h2, h3⟩ := mem_Alt.1 hf
  refine ⟨h3 i j, ?_, ?_⟩
  · rw [h2 i j j]; exact h3 i j
  · rw [h2 j i j, h2 i j j]; exact h3 i j

/-! ## Invariance under every `kr A A A` -/

/-- A subspace invariant under `kr A A A` for every matrix `A`. -/
def AllInvL (M : Submodule K (I3 L → K)) : Prop :=
  ∀ A : Matrix L L K, ∀ f ∈ M, kr A A A *ᵥ f ∈ M

omit [DecidableEq L] in
theorem allInvL_ker {F : (I3 L → K) →ₗ[K] (I3 L → K)}
    (hF : ∀ A f, F (kr A A A *ᵥ f) = kr A A A *ᵥ F f) : AllInvL (LinearMap.ker F) := by
  intro A f hf
  rw [LinearMap.mem_ker] at hf ⊢
  rw [hF, hf, Matrix.mulVec_zero]

omit [DecidableEq L] in
theorem AllInvL.inf {M M' : Submodule K (I3 L → K)} (h₁ : AllInvL M) (h₂ : AllInvL M') :
    AllInvL (M ⊓ M') := fun A f hf => ⟨h₁ A f hf.1, h₂ A f hf.2⟩

omit [DecidableEq L] in
theorem allInvL_Tp : AllInvL (Tp : Submodule K (I3 L → K)) :=
  allInvL_ker fun A f => by simp [sw_kr, Matrix.mulVec_sub]

omit [DecidableEq L] in
theorem allInvL_Tm : AllInvL (Tm : Submodule K (I3 L → K)) :=
  allInvL_ker fun A f => by simp [sw_kr, Matrix.mulVec_add]

omit [DecidableEq L] in
theorem allInvL_RotK : AllInvL (RotK : Submodule K (I3 L → K)) :=
  allInvL_ker fun A f => by simp [rot_kr, Matrix.mulVec_sub]

omit [DecidableEq L] in
theorem allInvL_cyc : AllInvL (LinearMap.ker (cyc : (I3 L → K) →ₗ[K] _)) := allInvL_ker cyc_kr

omit [DecidableEq L] in
theorem allInvL_Gam : AllInvL (Gam : Submodule K (I3 L → K)) := allInvL_Tp.inf allInvL_RotK

omit [DecidableEq L] in
theorem allInvL_Zp : AllInvL (Zp : Submodule K (I3 L → K)) := allInvL_Tp.inf allInvL_cyc

omit [DecidableEq L] in
theorem allInvL_Zm : AllInvL (Zm : Submodule K (I3 L → K)) := allInvL_Tm.inf allInvL_cyc

omit [DecidableEq L] in
/-- **A quadratic form of an alternating matrix vanishes**, in every characteristic. -/
theorem sum_alt_zero (a : L → K) (B : L → L → K) (hB : ∀ v t, B t v = -B v t)
    (hB0 : ∀ v, B v v = 0) : ∑ v, ∑ t, a v * a t * B v t = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) (fun x _ => ?_) (fun x _ hx => ?_)
    (fun x _ => Finset.mem_univ _) (fun x _ => rfl)
  · simp only
    rw [hB x.1 x.2]
    ring
  · intro h
    apply hx
    have : x.1 = x.2 := congrArg Prod.snd h
    simp only [this, hB0, mul_zero]

omit [DecidableEq L] in
theorem allInvL_Alt : AllInvL (Alt : Submodule K (I3 L → K)) := by
  intro A f hf
  have h1 : kr A A A *ᵥ f ∈ Tm ⊓ RotK :=
    (allInvL_Tm.inf allInvL_RotK) A f ⟨hf.1.1, hf.1.2⟩
  refine ⟨h1, mem_ker_repL.2 fun i j => ?_⟩
  obtain ⟨hm, -, hr⟩ := mem_Alt.1 hf
  rw [kr_apply3L]
  refine Finset.sum_eq_zero fun u _ => ?_
  have := sum_alt_zero (A j) (fun v t => A i u * f (u, v, t))
    (fun v t => by simp only [hm u v t]; ring) (fun v => by simp [hr u v])
  rw [← this]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-! ## The layers -/

omit [Fintype L] [DecidableEq L] in
theorem cyc_mem_Gam {f : I3 L → K} (hf : f ∈ Tp) : cyc f ∈ Gam := by
  rw [mem_Tp] at hf
  rw [mem_Gam]
  refine ⟨fun i j k => ?_, fun i j k => ?_⟩
  · simp only [cyc_apply]
    rw [hf i j k, hf j i k, hf k j i]
    ring
  · simp only [cyc_apply]
    ring

omit [Fintype L] [DecidableEq L] in
theorem cyc_mem_TmRot {f : I3 L → K} (hf : f ∈ Tm) : cyc f ∈ Tm ⊓ RotK := by
  rw [mem_Tm] at hf
  refine ⟨mem_Tm.2 fun i j k => ?_, mem_RotK.2 fun i j k => ?_⟩
  · simp only [cyc_apply]
    rw [hf i j k, hf j i k, hf k j i]
    ring
  · simp only [cyc_apply]
    ring

omit [Fintype L] [DecidableEq L] in
theorem rot_of_psi {f : I3 L → K} (hf : psi f = 0) : ∀ i j k, f (k, i, j) = f (i, j, k) := by
  intro i j k
  have h1 := congrFun hf (i, j, k)
  have h2 := congrFun hf (j, k, i)
  simp only [psi_apply, Pi.zero_apply] at h1 h2
  linear_combination -h2

omit [Fintype L] [DecidableEq L] in
theorem pim_mem_Tm (f : I3 L → K) : pim f ∈ Tm :=
  mem_Tm.2 fun i j k => by simp only [pim_apply]; ring

omit [Fintype L] [DecidableEq L] in
theorem pim_ker {f : I3 L → K} (h : pim f = 0) : f ∈ Tp :=
  mem_Tp.2 fun i j k => by
    have := congrFun h (i, j, k)
    simp only [pim_apply, Pi.zero_apply] at this
    linear_combination -this

/-! ### Characteristic three -/

section Three

variable (h3 : (3 : K) = 0)
include h3

theorem two_ne_zero_of3 : (2 : K) ≠ 0 := by
  intro h
  have : (1 : K) = 0 := by linear_combination h3 - h
  exact one_ne_zero this

omit [Fintype L] [DecidableEq L] in
theorem cyc_of_rot3 {f : I3 L → K} (hf : ∀ i j k, f (k, i, j) = f (i, j, k)) : cyc f = 0 := by
  funext ⟨i, j, k⟩
  simp only [cyc_apply, Pi.zero_apply]
  rw [hf i j k, show f (j, k, i) = f (i, j, k) from (hf j k i).symm]
  linear_combination f (i, j, k) * h3

omit [Fintype L] [DecidableEq L] in
theorem cyc_diag3 (f : I3 L → K) (i : L) : cyc f (i, i, i) = 0 := by
  simp only [cyc_apply]
  linear_combination f (i, i, i) * h3

omit [Fintype L] [DecidableEq L] in
theorem cyc_mem_GamP {f : I3 L → K} (hf : f ∈ Tp) : cyc f ∈ GamP :=
  ⟨cyc_mem_Gam hf, mem_ker_diagL.2 fun i => cyc_diag3 h3 f i⟩

omit [Fintype L] [DecidableEq L] in
/-- In characteristic `≠ 2` an antisymmetric tensor vanishes at `(i, j, j)`. -/
theorem tm_rep {f : I3 L → K} (hf : f ∈ Tm) (i j : L) : f (i, j, j) = 0 := by
  have := (mem_Tm.1 hf) i j j
  have : (2 : K) * f (i, j, j) = 0 := by linear_combination this
  exact (mul_eq_zero.1 this).resolve_left (two_ne_zero_of3 h3)

omit [Fintype L] [DecidableEq L] in
theorem cyc_mem_Alt {f : I3 L → K} (hf : f ∈ Tm) : cyc f ∈ Alt := by
  have h := cyc_mem_TmRot hf
  exact ⟨h, mem_ker_repL.2 fun i j => tm_rep h3 h.1 i j⟩

omit [Fintype L] [DecidableEq L] in
theorem gam_le_zp : (Gam : Submodule K (I3 L → K)) ≤ Zp := fun _ hf =>
  ⟨hf.1, LinearMap.mem_ker.2 (cyc_of_rot3 h3 (mem_RotK.1 hf.2))⟩

omit [Fintype L] [DecidableEq L] in
theorem alt_le_zm : (Alt : Submodule K (I3 L → K)) ≤ Zm := fun _ hf =>
  ⟨hf.1.1, LinearMap.mem_ker.2 (cyc_of_rot3 h3 (mem_RotK.1 hf.1.2))⟩

omit [Fintype L] [DecidableEq L] in
theorem psi_mem_Alt {f : I3 L → K} (hf : f ∈ Zp) : psi f ∈ Alt := by
  have hp := mem_Tp.1 hf.1
  have hc := mem_ker_cyc.1 hf.2
  have h : psi f ∈ Tm ⊓ RotK := by
    refine ⟨mem_Tm.2 fun i j k => ?_, mem_RotK.2 fun i j k => ?_⟩
    · simp only [psi_apply]
      linear_combination hp j k i - hp k i j
    · simp only [psi_apply]
      linear_combination -(hc i j k) + f (j, k, i) * h3
  exact ⟨h, mem_ker_repL.2 fun i j => tm_rep h3 h.1 i j⟩

omit [Fintype L] [DecidableEq L] in
theorem psi_mem_GamP {f : I3 L → K} (hf : f ∈ Zm) : psi f ∈ GamP := by
  have hm := mem_Tm.1 hf.1
  have hc := mem_ker_cyc.1 hf.2
  refine ⟨mem_Gam.2 ⟨fun i j k => ?_, fun i j k => ?_⟩, mem_ker_diagL.2 fun i => ?_⟩
  · simp only [psi_apply]
    linear_combination hm j k i - hm k i j
  · simp only [psi_apply]
    linear_combination -(hc i j k) + f (j, k, i) * h3
  · simp

end Three

/-! ### Characteristic two -/

section Two

variable (h2 : (2 : K) = 0)
include h2

theorem neg_eq_self2 (x : K) : -x = x := by linear_combination -x * h2

omit [Fintype L] [DecidableEq L] in
/-- `cyc` is idempotent when `2 = 0` (`1 - e = cyc`, `cubic:binary-pure-powers`). -/
theorem cyc_cyc2 (f : I3 L → K) : cyc (cyc f) = cyc f := by
  funext ⟨i, j, k⟩
  simp only [cyc_apply]
  linear_combination (f (i, j, k) + f (k, i, j) + f (j, k, i)) * h2

omit h2 [Fintype L] [DecidableEq L] in
theorem cyc_mem_RotK (f : I3 L → K) : cyc f ∈ RotK :=
  mem_RotK.2 fun i j k => by simp only [cyc_apply]; ring

omit [Fintype L] [DecidableEq L] in
theorem cyc_eq_of_rotK2 {f : I3 L → K} (hf : f ∈ RotK) : cyc f = f := by
  have hf' := mem_RotK.1 hf
  funext ⟨i, j, k⟩
  simp only [cyc_apply]
  rw [hf' i j k, show f (j, k, i) = f (i, j, k) from (hf' j k i).symm]
  linear_combination f (i, j, k) * h2

omit h2 [Fintype L] [DecidableEq L] in
theorem om2_mem_Zp {f : I3 L → K} (hf : f ∈ LinearMap.ker cyc) : om2 f ∈ Zp := by
  have hc := mem_ker_cyc.1 hf
  refine ⟨mem_Tp.2 fun i j k => ?_, mem_ker_cyc.2 fun i j k => ?_⟩
  · simp only [om2_apply]; ring
  · simp only [om2_apply]
    linear_combination hc i j k + hc i k j

omit [Fintype L] [DecidableEq L] in
theorem om2_ker {f : I3 L → K} (h : om2 f = 0) : f ∈ Tp :=
  mem_Tp.2 fun i j k => by
    have := congrFun h (i, j, k)
    simp only [om2_apply, Pi.zero_apply] at this
    linear_combination this - f (i, j, k) * h2

omit [Fintype L] [DecidableEq L] in
theorem om2_mem_Alt {f : I3 L → K} (hf : f ∈ RotK) : om2 f ∈ Alt := by
  have hr := mem_RotK.1 hf
  refine mem_Alt.2 ⟨fun i j k => ?_, fun i j k => ?_, fun i j => ?_⟩
  · simp only [om2_apply]
    linear_combination (f (i, j, k) + f (i, k, j)) * h2
  · simp only [om2_apply]
    rw [hr i j k, hr k j i]
  · simp only [om2_apply]
    linear_combination f (i, j, j) * h2

end Two

/-! ## The diagonal in characteristic three -/

/-- The trilinear form of `f`: `T(u, v, w) = Σ u_a v_b w_c f(a, b, c)`. -/
def triL (f : I3 L → K) (u v w : L → K) : K :=
  ∑ a, u a * ∑ b, v b * ∑ c, w c * f (a, b, c)

omit [DecidableEq L] in
theorem triL_add1 (f : I3 L → K) (u u' v w : L → K) :
    triL f (u + u') v w = triL f u v w + triL f u' v w := by
  simp only [triL, Pi.add_apply, add_mul, Finset.sum_add_distrib]

omit [DecidableEq L] in
theorem triL_add2 (f : I3 L → K) (u v v' w : L → K) :
    triL f u (v + v') w = triL f u v w + triL f u v' w := by
  simp only [triL, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

omit [DecidableEq L] in
theorem triL_add3 (f : I3 L → K) (u v w w' : L → K) :
    triL f u v (w + w') = triL f u v w + triL f u v w' := by
  simp only [triL, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

omit [DecidableEq L] in
theorem triL_sw23 {f : I3 L → K} (hf : f ∈ Gam) (u v w : L → K) :
    triL f u v w = triL f u w v := by
  have h1 := (mem_Gam.1 hf).1
  simp only [triL]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [h1 a b c]
  ring

omit [DecidableEq L] in
theorem triL_sw12 {f : I3 L → K} (hf : f ∈ Gam) (u v w : L → K) :
    triL f u v w = triL f v u w := by
  have h1 := (mem_Gam.1 hf).1
  have h2 := (mem_Gam.1 hf).2
  simp only [triL, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => ?_
  have e : f (a, b, c) = f (b, a, c) := by
    rw [← h2 b a c, h1 c a b, h2 a b c]
  rw [e]
  ring

omit [DecidableEq L] in
theorem triL_cube_add (h3 : (3 : K) = 0) {f : I3 L → K} (hf : f ∈ Gam) (u v : L → K) :
    triL f (u + v) (u + v) (u + v) = triL f u u u + triL f v v v := by
  simp only [triL_add1, triL_add2, triL_add3]
  have e1 : triL f u v u = triL f u u v := triL_sw23 hf u v u
  have e2 : triL f v u u = triL f u u v := by rw [triL_sw12 hf, e1]
  have e3 : triL f v u v = triL f u v v := by rw [triL_sw12 hf]
  have e4 : triL f v v u = triL f u v v := by rw [triL_sw23 hf, e3]
  rw [e1, e2, e3, e4]
  linear_combination (triL f u u v + triL f u v v) * h3

theorem triL_single (f : I3 L → K) (k : L) (x : K) :
    triL f (Pi.single k x) (Pi.single k x) (Pi.single k x) = x ^ 3 * f (k, k, k) := by
  simp only [triL, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

theorem triL_cube_sum (h3 : (3 : K) = 0) {f : I3 L → K} (hf : f ∈ Gam) (u : L → K) :
    triL f u u u = ∑ k, u k ^ 3 * f (k, k, k) := by
  have key : ∀ s : Finset L, triL f (∑ k ∈ s, Pi.single k (u k))
      (∑ k ∈ s, Pi.single k (u k)) (∑ k ∈ s, Pi.single k (u k)) =
        ∑ k ∈ s, u k ^ 3 * f (k, k, k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [triL]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, triL_cube_add h3 hf, ih, triL_single]
  have := key Finset.univ
  rwa [Finset.univ_sum_single] at this

/-- **The diagonal of an invariant tensor is equivariant into `V^{[1]}`** (`3 = 0`). -/
theorem diagL_kr (h3 : (3 : K) = 0) {f : I3 L → K} (hf : f ∈ Gam) (A : Matrix L L K) :
    diagL (kr A A A *ᵥ f) = A.map (· ^ 3) *ᵥ diagL f := by
  funext i
  rw [diagL_apply, kr_apply3L]
  have := triL_cube_sum h3 hf (A i)
  simp only [triL] at this
  have e : ∑ u, ∑ v, ∑ t, A i u * (A i v * A i t) * f (u, v, t) =
      ∑ a, A i a * ∑ b, A i b * ∑ c, A i c * f (a, b, c) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [e, this]
  simp [mulVec, dotProduct]

theorem allInvL_GamP (h3 : (3 : K) = 0) : AllInvL (GamP : Submodule K (I3 L → K)) := by
  intro A f hf
  refine ⟨allInvL_Gam A f hf.1, mem_ker_diagL.2 fun i => ?_⟩
  have := congrFun (diagL_kr h3 hf.1 A) i
  have hd : diagL f = 0 := LinearMap.mem_ker.1 hf.2
  rw [hd, Matrix.mulVec_zero, diagL_apply] at this
  simpa using this

/-! ## The map `Γ³V → V^{[1]} ⊗ V` in characteristic two -/

/-- The bilinear form of `G`. -/
def biL (G : L → L → K) (u v : L → K) : K := ∑ a, u a * ∑ b, v b * G a b

omit [DecidableEq L] in
theorem biL_sq_add (h2 : (2 : K) = 0) {G : L → L → K} (hG : ∀ a b, G b a = G a b)
    (u v : L → K) : biL G (u + v) (u + v) = biL G u u + biL G v v := by
  have hs : biL G v u = biL G u v := by
    simp only [biL, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hG]; ring
  have e : biL G (u + v) (u + v) = biL G u u + biL G v v + biL G u v + biL G v u := by
    simp only [biL, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [e, hs]
  linear_combination biL G u v * h2

theorem biL_single (G : L → L → K) (k : L) (x : K) :
    biL G (Pi.single k x) (Pi.single k x) = x ^ 2 * G k k := by
  simp only [biL, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

theorem biL_sq_sum (h2 : (2 : K) = 0) {G : L → L → K} (hG : ∀ a b, G b a = G a b)
    (u : L → K) : biL G u u = ∑ k, u k ^ 2 * G k k := by
  have key : ∀ s : Finset L, biL G (∑ k ∈ s, Pi.single k (u k))
      (∑ k ∈ s, Pi.single k (u k)) = ∑ k ∈ s, u k ^ 2 * G k k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [biL]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, biL_sq_add h2 hG, ih, biL_single]
  have := key Finset.univ
  rwa [Finset.univ_sum_single] at this

/-- `f ↦ (f(i, i, j))_{i, j}`. -/
def phiL : (I3 L → K) →ₗ[K] (L × L → K) where
  toFun f ι := f (ι.1, ι.1, ι.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype L] [DecidableEq L] in
@[simp] theorem phiL_apply (f : I3 L → K) (i j : L) : phiL f (i, j) = f (i, i, j) := rfl

/-- **`(f(i, i, j))` transforms by `A^{[1]} ⊗ A`** (`2 = 0`, `f` symmetric in its first two
positions). -/
theorem phiL_kr (h2 : (2 : K) = 0) {f : I3 L → K} (hf : ∀ a b c, f (b, a, c) = f (a, b, c))
    (A : Matrix L L K) :
    phiL (kr A A A *ᵥ f) = (A.map (· ^ 2) ⊗ₖ A) *ᵥ phiL f := by
  funext ⟨i, j⟩
  rw [phiL_apply, kr_apply3L]
  have hG : ∀ a b, (∑ c, A j c * f (b, a, c)) = ∑ c, A j c * f (a, b, c) := fun a b => by
    simp only [hf]
  have := biL_sq_sum h2 (G := fun a b => ∑ c, A j c * f (a, b, c)) hG (A i)
  simp only [biL] at this
  have e : ∑ u, ∑ v, ∑ t, A i u * (A i v * A j t) * f (u, v, t) =
      ∑ a, A i a * ∑ b, A i b * ∑ c, A j c * f (a, b, c) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [e, this]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.map_apply,
    phiL_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end GroupIso.W18Ax
