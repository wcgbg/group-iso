import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Schur
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The balanced one-pair pattern: the scalar parts of the contraction operators

The algebra behind the extraction of the scalar pairing parameters in the balanced one-pair
pattern of `tensor:affine-reduction` (proof of `tensor:affine-reduction`) with
`tensor:balanced-pairing-contractions` (proof of `tensor:balanced-pairing-contractions`), in an abstract
setting.

A group `G` with a normal subgroup `D` acts on three spaces by `Cm : G → GL_m(K)` (the unpaired
argument), `A : G → GL_a(K)` and `B : G → GL_b(K)` (the paired arguments), both irreducible under
`D`. A tensor is the list of its slices `T k ∈ K^{a × b}` along the unpaired argument (`Ten`), and
`h ∈ G` acts by `(h·T)_k = Σ_{k'} Cm(h)_{k k'} A(h) T_{k'} B(h)ᵀ` (`act`). Its contraction with a
mark `ξ ∈ K^m` is `T(ξ) = Σ_k ξ_k T_k` (`con`); with the action `ξ ↦ Cm(h⁻¹)ᵀ ξ` on marks,
`(h·T)(h·ξ) = A(h) T(ξ) B(h)ᵀ` (`con_act`).

Let `N₀ ≠ 0` be an invariant pairing (`W16Jz.pairSp`) and `𝕂` the commutant of `A(D)`
(`W16Jz.commSub`, a field). The pairing submodule is the space of tensors whose slices are
invariant pairings, that is, lie in `𝕂 N₀` (`InJ`). In the paper the operator of a mark is
`T(ξ) N₀^{-1}` (`tensor:balanced-pairing-contractions`, with the
pairing `N₀` in place of the trace pairing `q₀`); adding an element of the pairing submodule
shifts it by a scalar of `𝕂` (`tensor:balanced-pairing-contractions`).

* `Good N₀ T ξ c`: `3 rank(T(ξ) - c N₀) < a`: the operator of `ξ` is the scalar `c` up to an
  operator of rank below `a/3`;
* `Om D A N₀`: the tensors for which every mark has such a scalar `c ∈ 𝕂`. This domain contains
  the explicitly tested domain of the paper (`tensor:balanced-pairing-contractions`, `tensor:affine-reduction`: all tested tuples
  have the field quotient `𝔽` with annihilator of `𝔽`-dimension at least `a - ⌊a/32⌋`, so the
  operator of `ξ` is its quotient value on a subspace of codimension at most `a/32`);
* `good_unique`, `cOf_add`, `cOf_smul`: the scalar is unique and linear in the mark, since three
  subspaces of codimension below `a/3` meet and a nonzero element of `𝕂` is invertible (the
  paper's "the compatible quotient values are `F_p`-linear", `tensor:balanced-pairing-contractions`);
* `piT`: the tensor with slices `c(e_k) N₀`, an element of the pairing submodule with
  contractions `c(ξ) N₀` (`con_piT`): the scalar pairing parameter `s(T)` of `tensor:balanced-pairing-contractions`;
* `om_act`, `piT_act`: the domain and `piT` are equivariant (`tensor:balanced-pairing-contractions`, where
  `𝓜_{ρ_h T}(ξ') = κ^{-1} g_X 𝓜_T(ξ) g_X^{-1}`; here
  `(h·T)(h·ξ) N₀^{-1} = A(h) (T(ξ) N₀^{-1}) A(h)⁻¹ κ_h` with `A(h) N₀ B(h)ᵀ = κ_h N₀`, `κ_h ∈ 𝕂`);
* `om_addJ`, `piT_addJ`, `piT_inJ`: the domain is preserved by the pairing submodule, `piT`
  shifts by it, and takes values in it (the laws `(tensor:g7-constructed-extraction)`, `tensor:g7-constructed-extraction`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Bal

open Matrix Module GroupIso.W16Jz

variable {K : Type*} [Field K] {G : Type*} [Group G] {m a b : ℕ}

/-! ### Ranks -/

/-- The rank of a sum is at most the sum of the ranks. -/
theorem rank_add_le' {p q : ℕ} (X Y : Matrix (Fin p) (Fin q) K) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  have h1 := Submodule.finrank_mono (LinearMap.range_add_le X.mulVecLin Y.mulVecLin)
  exact h1.trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Multiplying by a nonzero scalar keeps the rank. -/
theorem rank_smul' {p q : ℕ} {r : K} (hr : r ≠ 0) (X : Matrix (Fin p) (Fin q) K) :
    (r • X).rank = X.rank :=
  Matrix.rank_smul_of_mem_nonZeroDivisors X (mem_nonZeroDivisors_of_ne_zero hr)

theorem rank_sub_le' {p q : ℕ} (X Y : Matrix (Fin p) (Fin q) K) :
    (X - Y).rank ≤ X.rank + Y.rank := by
  rw [sub_eq_add_neg]
  refine (rank_add_le' X (-Y)).trans (Nat.add_le_add_left (le_of_eq ?_) _)
  rw [show -Y = (-1 : K) • Y by simp, rank_smul' (by simp)]

/-! ### Tensors as slices -/

/-- A tensor of `K^m ⊗ K^a ⊗ K^b`, as the list of its slices along the first factor. -/
abbrev Ten (K : Type*) (m a b : ℕ) := Fin m → Matrix (Fin a) (Fin b) K

/-- **The contraction** `T(ξ) = Σ_k ξ_k T_k` with a mark `ξ`. -/
def con (T : Ten K m a b) (ξ : Fin m → K) : Matrix (Fin a) (Fin b) K := ∑ k, ξ k • T k

/-- The action of three matrices: `(M·T)_k = Σ_{k'} M_{k k'} P T_{k'} Qᵀ`. -/
def actM (M : Matrix (Fin m) (Fin m) K) (P : Matrix (Fin a) (Fin a) K)
    (Q : Matrix (Fin b) (Fin b) K) (T : Ten K m a b) : Ten K m a b :=
  fun k => ∑ k', M k k' • (P * T k' * Qᵀ)

variable (Cm : G →* Matrix (Fin m) (Fin m) K) (A : G →* Matrix (Fin a) (Fin a) K)
  (B : G →* Matrix (Fin b) (Fin b) K)

/-- **The action** `(h·T)_k = Σ_{k'} Cm(h)_{k k'} A(h) T_{k'} B(h)ᵀ`. -/
def act (h : G) (T : Ten K m a b) : Ten K m a b := actM (Cm h) (A h) (B h) T

theorem con_add (T T' : Ten K m a b) (ξ : Fin m → K) : con (T + T') ξ = con T ξ + con T' ξ := by
  simp [con, smul_add, Finset.sum_add_distrib]

theorem con_add_left (T : Ten K m a b) (ξ ξ' : Fin m → K) :
    con T (ξ + ξ') = con T ξ + con T ξ' := by
  simp [con, add_smul, Finset.sum_add_distrib]

theorem con_smul_left (T : Ten K m a b) (r : K) (ξ : Fin m → K) :
    con T (r • ξ) = r • con T ξ := by
  simp [con, Finset.smul_sum, smul_smul]

theorem con_single (T : Ten K m a b) (k : Fin m) : con T (Pi.single k 1) = T k := by
  simp [con, Pi.single_apply]

/-- A tensor is determined by its contractions. -/
theorem ten_ext {T T' : Ten K m a b} (h : ∀ ξ, con T ξ = con T' ξ) : T = T' := by
  funext k
  rw [← con_single T k, ← con_single T' k, h]

/-- **Contraction is covariant**: `(h·T)(Cm(h⁻¹)ᵀ ξ) = A(h) T(ξ) B(h)ᵀ`. -/
theorem con_act (h : G) (T : Ten K m a b) (ξ : Fin m → K) :
    con (act Cm A B h T) ((Cm h⁻¹)ᵀ *ᵥ ξ) = A h * con T ξ * (B h)ᵀ := by
  have e : (Cm h)ᵀ *ᵥ ((Cm h⁻¹)ᵀ *ᵥ ξ) = ξ := by
    rw [mulVec_mulVec, ← transpose_mul, inv_mul_hom, transpose_one, one_mulVec]
  have key : ∀ k', ∑ k, ((Cm h⁻¹)ᵀ *ᵥ ξ) k * Cm h k k' = ξ k' := by
    intro k'
    have := congrFun e k'
    simp only [mulVec, dotProduct, transpose_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [con, act, actM, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, key, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- Every mark is the image of a mark. -/
theorem mark_surj (h : G) (ξ : Fin m → K) : (Cm h⁻¹)ᵀ *ᵥ ((Cm h)ᵀ *ᵥ ξ) = ξ := by
  rw [mulVec_mulVec, ← transpose_mul, mul_inv_hom, transpose_one, one_mulVec]

/-! ### The domain and the scalar parts -/

/-- **The operator of `ξ` is the scalar `c` up to rank below `a/3`**:
`3 rank(T(ξ) - c N₀) < a`. -/
def Good (N₀ : Matrix (Fin a) (Fin b) K) (T : Ten K m a b) (ξ : Fin m → K)
    (c : Matrix (Fin a) (Fin a) K) : Prop :=
  3 * (con T ξ - c * N₀).rank < a

variable (D : Subgroup G)

/-- **The domain**: every mark has a scalar of the commutant `𝕂`. -/
def Om (N₀ : Matrix (Fin a) (Fin b) K) : Set (Ten K m a b) :=
  {T | ∀ ξ, ∃ c ∈ commSub D A, Good N₀ T ξ c}

/-- **The pairing submodule**: the slices are invariant pairings. -/
def InJ (T : Ten K m a b) : Prop := ∀ k, T k ∈ pairSp D A B

variable {Cm A B D} {N₀ : Matrix (Fin a) (Fin b) K}

/-- The data of the setting: `D` normal, `A`, `B` irreducible under `D`, and a nonzero invariant
pairing `N₀`. -/
structure Setting (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K)
    (B : G →* Matrix (Fin b) (Fin b) K) (N₀ : Matrix (Fin a) (Fin b) K) : Prop where
  normal : ∀ (h : G), ∀ δ ∈ D, h⁻¹ * δ * h ∈ D
  irrA : IrrOn D A
  irrB : IrrOn D B
  mem : N₀ ∈ pairSp D A B
  ne : N₀ ≠ 0

variable (hS : Setting D A B N₀)
include hS

/-- `N₀` has rank `a`. -/
theorem rank_N₀ : N₀.rank = a := by
  have h := range_top hS.irrA hS.mem hS.ne
  unfold Matrix.rank
  rw [show N₀.mulVecLin = Matrix.toLin' N₀ from rfl, h, finrank_top, finrank_fin_fun]

/-- A nonzero element of `𝕂` times `N₀` has rank `a`. -/
theorem rank_mul_N₀ {c : Matrix (Fin a) (Fin a) K} (hc : c ∈ commSub D A) (h0 : c ≠ 0) :
    (c * N₀).rank = a := by
  have hu := isUnit_of_mem_comm hS.irrA ⟨c, hc⟩ (fun h => h0 (congrArg Subtype.val h))
  have hu' : IsUnit c := hu.map (commSub D A).val
  rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 hu'),
    rank_N₀ hS]

/-- An element of `𝕂` whose product with `N₀` has rank below `a` is zero. -/
theorem eq_zero_of_rank {c : Matrix (Fin a) (Fin a) K} (hc : c ∈ commSub D A)
    (h : (c * N₀).rank < a) : c = 0 := by
  by_contra h0
  exact absurd (rank_mul_N₀ hS hc h0) (ne_of_lt h)

/-- **The scalar is unique.** -/
theorem good_unique {T : Ten K m a b} {ξ : Fin m → K} {c c' : Matrix (Fin a) (Fin a) K}
    (hc : c ∈ commSub D A) (hc' : c' ∈ commSub D A) (h : Good N₀ T ξ c) (h' : Good N₀ T ξ c') :
    c = c' := by
  have hd : (c' - c) * N₀ = (con T ξ - c * N₀) - (con T ξ - c' * N₀) := by
    rw [Matrix.sub_mul]; abel
  have hr := rank_sub_le' (con T ξ - c * N₀) (con T ξ - c' * N₀)
  rw [← hd] at hr
  unfold Good at h h'
  exact (sub_eq_zero.1 (eq_zero_of_rank hS ((commSub D A).sub_mem hc' hc) (by omega))).symm

omit hS in
open Classical in
/-- **The scalar part** `c_T(ξ)` of the operator of `ξ` (zero if there is none). -/
noncomputable def cOf (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K)
    (N₀ : Matrix (Fin a) (Fin b) K) (T : Ten K m a b) (ξ : Fin m → K) :
    Matrix (Fin a) (Fin a) K :=
  if h : ∃ c ∈ commSub D A, Good N₀ T ξ c then Classical.choose h else 0

omit hS in
theorem cOf_spec {T : Ten K m a b} (hT : T ∈ Om A D N₀) (ξ : Fin m → K) :
    cOf D A N₀ T ξ ∈ commSub D A ∧ Good N₀ T ξ (cOf D A N₀ T ξ) := by
  unfold cOf
  rw [dite_eq_left (hT ξ)]
  exact Classical.choose_spec (hT ξ)

theorem cOf_eq {T : Ten K m a b} (hT : T ∈ Om A D N₀) {ξ : Fin m → K}
    {c : Matrix (Fin a) (Fin a) K} (hc : c ∈ commSub D A) (h : Good N₀ T ξ c) :
    cOf D A N₀ T ξ = c :=
  good_unique hS (cOf_spec hT ξ).1 hc (cOf_spec hT ξ).2 h

/-- **The scalar part is additive in the mark.** -/
theorem cOf_add {T : Ten K m a b} (hT : T ∈ Om A D N₀) (ξ ξ' : Fin m → K) :
    cOf D A N₀ T (ξ + ξ') = cOf D A N₀ T ξ + cOf D A N₀ T ξ' := by
  obtain ⟨h1, g1⟩ := cOf_spec hT (ξ + ξ')
  obtain ⟨h2, g2⟩ := cOf_spec hT ξ
  obtain ⟨h3, g3⟩ := cOf_spec hT ξ'
  set c1 := cOf D A N₀ T (ξ + ξ')
  set c2 := cOf D A N₀ T ξ
  set c3 := cOf D A N₀ T ξ'
  have hd : (c1 - (c2 + c3)) * N₀ =
      (con T ξ - c2 * N₀) + (con T ξ' - c3 * N₀) - (con T (ξ + ξ') - c1 * N₀) := by
    rw [con_add_left, Matrix.sub_mul, Matrix.add_mul]; abel
  have hr := rank_sub_le' ((con T ξ - c2 * N₀) + (con T ξ' - c3 * N₀))
    (con T (ξ + ξ') - c1 * N₀)
  have hr' := rank_add_le' (con T ξ - c2 * N₀) (con T ξ' - c3 * N₀)
  rw [← hd] at hr
  unfold Good at g1 g2 g3
  exact sub_eq_zero.1 (eq_zero_of_rank hS ((commSub D A).sub_mem h1 ((commSub D A).add_mem h2 h3))
    (by omega))

/-- **The scalar part is homogeneous in the mark.** -/
theorem cOf_smul {T : Ten K m a b} (hT : T ∈ Om A D N₀) (r : K) (ξ : Fin m → K) :
    cOf D A N₀ T (r • ξ) = r • cOf D A N₀ T ξ := by
  obtain ⟨h2, g2⟩ := cOf_spec hT ξ
  refine cOf_eq hS hT ((commSub D A).smul_mem h2 r) ?_
  unfold Good at g2 ⊢
  rw [con_smul_left, Matrix.smul_mul, ← smul_sub]
  by_cases hr : r = 0
  · subst hr; rw [zero_smul, Matrix.rank_zero]; omega
  · rw [rank_smul' hr]; exact g2

/-- The scalar part is the combination of the scalar parts of the unit marks. -/
theorem cOf_eq_sum {T : Ten K m a b} (hT : T ∈ Om A D N₀) (ξ : Fin m → K) :
    cOf D A N₀ T ξ = ∑ k, ξ k • cOf D A N₀ T (Pi.single k 1) := by
  have hξ : ξ = ∑ k, ξ k • (Pi.single k 1 : Fin m → K) := by
    funext j; simp [Pi.single_apply]
  conv_lhs => rw [hξ]
  have key : ∀ s : Finset (Fin m), cOf D A N₀ T (∑ k ∈ s, ξ k • (Pi.single k 1 : Fin m → K)) =
      ∑ k ∈ s, ξ k • cOf D A N₀ T (Pi.single k 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := cOf_smul hS hT 0 0
      rwa [zero_smul, zero_smul] at this
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, cOf_add hS hT, cOf_smul hS hT, ih]
  exact key Finset.univ

omit hS in
/-- **The scalar pairing parameter**: the tensor with slices `c_T(e_k) N₀`. -/
noncomputable def piT (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K)
    (N₀ : Matrix (Fin a) (Fin b) K) (T : Ten K m a b) : Ten K m a b :=
  fun k => cOf D A N₀ T (Pi.single k 1) * N₀

/-- The contractions of `piT T` are `c_T(ξ) N₀`. -/
theorem con_piT {T : Ten K m a b} (hT : T ∈ Om A D N₀) (ξ : Fin m → K) :
    con (piT D A N₀ T) ξ = cOf D A N₀ T ξ * N₀ := by
  rw [cOf_eq_sum hS hT ξ, Matrix.sum_mul]
  simp only [con, piT, Matrix.smul_mul]

/-- **`piT T` lies in the pairing submodule.** -/
theorem piT_inJ {T : Ten K m a b} (hT : T ∈ Om A D N₀) : InJ A B D (piT D A N₀ T) :=
  fun _ => mul_mem_pair hS.mem (cOf_spec hT _).1

/-! ### Equivariance -/

/-- The pairing `A(h) N₀ B(h)ᵀ` is invariant. -/
theorem conj_mem_pair (h : G) : A h * N₀ * (B h)ᵀ ∈ pairSp D A B := by
  intro δ hδ
  have hd := hS.normal h δ hδ
  have e := hS.mem _ hd
  have hA : A δ * A h = A h * A (h⁻¹ * δ * h) := by
    rw [← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have hB : B δ * B h = B h * B (h⁻¹ * δ * h) := by
    rw [← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  calc A δ * (A h * N₀ * (B h)ᵀ) * (B δ)ᵀ = (A δ * A h) * N₀ * (B δ * B h)ᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = A h * (A (h⁻¹ * δ * h) * N₀ * (B (h⁻¹ * δ * h))ᵀ) * (B h)ᵀ := by
        rw [hA, hB, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [e]

/-- **The multiplier** `κ_h ∈ 𝕂` with `A(h) N₀ B(h)ᵀ = κ_h N₀`. -/
theorem exists_kappa (h : G) : ∃ κ ∈ commSub D A, A h * N₀ * (B h)ᵀ = κ * N₀ := by
  obtain ⟨⟨κ, hκ⟩, e⟩ := (mulRight_bijective hS.irrA hS.irrB hS.mem hS.ne).2
    ⟨_, conj_mem_pair hS h⟩
  exact ⟨κ, hκ, (congrArg Subtype.val e).symm⟩

/-- `A(h) c A(h⁻¹)` lies in `𝕂` for `c ∈ 𝕂`. -/
theorem conj_mem_comm (h : G) {c : Matrix (Fin a) (Fin a) K} (hc : c ∈ commSub D A) :
    A h * c * A h⁻¹ ∈ commSub D A := by
  intro δ hδ
  have hd := hS.normal h δ hδ
  have e := hc _ hd
  have hA : A δ * A h = A h * A (h⁻¹ * δ * h) := by
    rw [← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have hA' : A h⁻¹ * A δ = A (h⁻¹ * δ * h) * A h⁻¹ := by
    rw [← map_mul, ← map_mul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  calc A δ * (A h * c * A h⁻¹) = A h * (A (h⁻¹ * δ * h) * c) * A h⁻¹ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]; simp only [Matrix.mul_assoc]
    _ = A h * (c * A (h⁻¹ * δ * h)) * A h⁻¹ := by rw [e]
    _ = A h * c * A h⁻¹ * A δ := by simp only [Matrix.mul_assoc]; rw [hA']

omit hS in
/-- The transported scalar. -/
theorem conj_good {T : Ten K m a b} {ξ : Fin m → K} {c κ : Matrix (Fin a) (Fin a) K}
    (h : G) (hκ : A h * N₀ * (B h)ᵀ = κ * N₀) (hg : Good N₀ T ξ c) :
    Good N₀ (act Cm A B h T) ((Cm h⁻¹)ᵀ *ᵥ ξ) (A h * c * A h⁻¹ * κ) := by
  unfold Good at hg ⊢
  have e : con (act Cm A B h T) ((Cm h⁻¹)ᵀ *ᵥ ξ) - A h * c * A h⁻¹ * κ * N₀ =
      A h * (con T ξ - c * N₀) * (B h)ᵀ := by
    rw [con_act, Matrix.mul_assoc (A h * c * A h⁻¹) κ N₀, ← hκ]
    have hAA : A h⁻¹ * A h = 1 := inv_mul_hom A h
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc A h * c * A h⁻¹ * (A h * N₀ * (B h)ᵀ) = A h * c * (A h⁻¹ * A h) * N₀ * (B h)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = A h * (c * N₀) * (B h)ᵀ := by rw [hAA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 3 ((rank_mul_le_left _ _).trans
    (rank_mul_le_right _ _))) hg

/-- **The domain is preserved by the action.** -/
theorem om_act {T : Ten K m a b} (hT : T ∈ Om A D N₀) (h : G) : act Cm A B h T ∈ Om A D N₀ := by
  intro ξ'
  obtain ⟨κ, hκ, e⟩ := exists_kappa hS h
  obtain ⟨c, hc, hg⟩ := hT ((Cm h)ᵀ *ᵥ ξ')
  refine ⟨A h * c * A h⁻¹ * κ, (commSub D A).mul_mem (conj_mem_comm hS h hc) hκ, ?_⟩
  have := conj_good (Cm := Cm) h e hg
  rwa [mark_surj] at this

/-- **`piT` is equivariant.** -/
theorem piT_act {T : Ten K m a b} (hT : T ∈ Om A D N₀) (h : G) :
    piT D A N₀ (act Cm A B h T) = act Cm A B h (piT D A N₀ T) := by
  obtain ⟨κ, hκ, e⟩ := exists_kappa hS h
  have hT' := om_act (Cm := Cm) hS hT h
  refine ten_ext fun ξ' => ?_
  obtain ⟨hc, hg⟩ := cOf_spec hT ((Cm h)ᵀ *ᵥ ξ')
  have hg' := conj_good (Cm := Cm) h e hg
  rw [mark_surj] at hg'
  rw [con_piT hS hT', cOf_eq hS hT' ((commSub D A).mul_mem (conj_mem_comm hS h hc) hκ) hg']
  conv_rhs => rw [← mark_surj Cm h ξ', con_act, con_piT hS hT]
  rw [Matrix.mul_assoc _ κ N₀, ← e]
  have hAA : A h⁻¹ * A h = 1 := inv_mul_hom A h
  calc A h * cOf D A N₀ T ((Cm h)ᵀ *ᵥ ξ') * A h⁻¹ * (A h * N₀ * (B h)ᵀ) =
        A h * cOf D A N₀ T ((Cm h)ᵀ *ᵥ ξ') * (A h⁻¹ * A h) * N₀ * (B h)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hAA, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-! ### The pairing submodule -/

omit hS in
/-- The contractions of an element of the pairing submodule are invariant pairings. -/
theorem con_mem_pair {j : Ten K m a b} (hj : InJ A B D j) (ξ : Fin m → K) :
    con j ξ ∈ pairSp D A B :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hj k)

/-- An invariant pairing is `s N₀` for some `s ∈ 𝕂`. -/
theorem exists_scalar {N : Matrix (Fin a) (Fin b) K} (hN : N ∈ pairSp D A B) :
    ∃ s ∈ commSub D A, N = s * N₀ := by
  obtain ⟨⟨s, hs⟩, e⟩ := (mulRight_bijective hS.irrA hS.irrB hS.mem hS.ne).2 ⟨N, hN⟩
  exact ⟨s, hs, (congrArg Subtype.val e).symm⟩

omit [Group G] hS in
/-- The shifted scalar. -/
theorem good_add {T j : Ten K m a b} {ξ : Fin m → K} {c s : Matrix (Fin a) (Fin a) K}
    (hs : con j ξ = s * N₀) (hg : Good N₀ T ξ c) : Good N₀ (T + j) ξ (c + s) := by
  unfold Good at hg ⊢
  rw [con_add, hs, Matrix.add_mul]
  rwa [show con T ξ + s * N₀ - (c * N₀ + s * N₀) = con T ξ - c * N₀ by abel]

/-- **The domain is preserved by the pairing submodule.** -/
theorem om_addJ {T j : Ten K m a b} (hT : T ∈ Om A D N₀) (hj : InJ A B D j) :
    T + j ∈ Om A D N₀ := by
  intro ξ
  obtain ⟨s, hs, e⟩ := exists_scalar hS (con_mem_pair hj ξ)
  obtain ⟨c, hc, hg⟩ := hT ξ
  exact ⟨c + s, (commSub D A).add_mem hc hs, good_add e hg⟩

/-- **`piT` shifts by the pairing submodule.** -/
theorem piT_addJ {T j : Ten K m a b} (hT : T ∈ Om A D N₀) (hj : InJ A B D j) :
    piT D A N₀ (T + j) = piT D A N₀ T + j := by
  have hT' := om_addJ hS hT hj
  refine ten_ext fun ξ => ?_
  obtain ⟨s, hs, e⟩ := exists_scalar hS (con_mem_pair hj ξ)
  obtain ⟨hc, hg⟩ := cOf_spec hT ξ
  rw [con_piT hS hT', cOf_eq hS hT' ((commSub D A).add_mem hc hs) (good_add e hg), con_add,
    con_piT hS hT, e, Matrix.add_mul]

omit hS in
/-- The pairing submodule is closed under negation. -/
theorem inJ_neg {j : Ten K m a b} (hj : InJ A B D j) : InJ A B D (-j) :=
  fun k => Submodule.neg_mem _ (hj k)

end GroupIso.W17Bal
