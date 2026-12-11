import GroupIso.Repr.LinAlg
import GroupIso.Repr.PermGroup
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.CharP.Frobenius

/-!
# Tensor modules

`def:tensor-module`, `prelim:representations-groups-algebras` (`def:natural-module`,
`def:contragredient-action`, `def:frobenius-twist`, `def:induced-tensor-quotient-action`).

A tensor module over argument spaces `V_i ≅ K^{d_i}` is a direct sum of components. Each component
is a tensor product of factors `V_i`, Frobenius twists `V_i^{[r]}` and duals `V_i^*`, with
repetitions allowed. In coordinates, the action of `h` on a component is the Kronecker product of
the factor matrices, where

* the natural module `V_i` uses `ρ_i(h)` (`def:natural-module`);
* the twist `V_i^{[r]}` raises every entry to the power `p^r` (`def:frobenius-twist`);
* the dual `V_i^*` uses `ρ_i(h)^{-t}` (`def:contragredient-action`).

The action on the whole module is block diagonal (`shapeMat`). `shapeMat_mul` proves that this is
an action: it is multiplicative whenever each `ρ_i` is (`def:induced-tensor-quotient-action`).
-/

namespace GroupIso

/-- A tensor factor: the argument space `V_idx`, dualised if `dual`, Frobenius-twisted by `twist`. -/
structure Factor where
  idx : ℕ
  dual : Bool
  twist : ℕ
deriving DecidableEq

/-- A component: a tensor product of factors. Its degree is its length. -/
abbrev Component := List Factor

/-- The shape of a tensor module: its list of components. -/
abbrev TensorShape := List Component

namespace TensorShape

/-- The degree of a tensor module: the maximum degree of its components (`def:tensor-module`). -/
def degree (Z : TensorShape) : ℕ := (Z.map List.length).foldr max 0

theorem length_le_degree {Z : TensorShape} {c : Component} (hc : c ∈ Z) : c.length ≤ Z.degree := by
  induction Z with
  | nil => simp at hc
  | cons a Z ih =>
    simp only [degree, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hc with rfl | hc
    · exact le_max_left _ _
    · exact (ih hc).trans (le_max_right _ _)

end TensorShape

section Matrices

open Matrix

noncomputable section

variable {K : Type*} [CommRing K]

/-- The Kronecker product of square matrices, indexed by `Fin (a * b)`. -/
def kron {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K) :
    Matrix (Fin (a * b)) (Fin (a * b)) K :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A B)

/-- The block-diagonal sum of square matrices, indexed by `Fin (a + b)`. -/
def blockSum {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K) :
    Matrix (Fin (a + b)) (Fin (a + b)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

theorem kron_mul {a b : ℕ} (A A' : Matrix (Fin a) (Fin a) K) (B B' : Matrix (Fin b) (Fin b) K) :
    kron (A * A') (B * B') = kron A B * kron A' B' := by
  simp only [kron, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

theorem kron_one {a b : ℕ} : kron (1 : Matrix (Fin a) (Fin a) K) (1 : Matrix (Fin b) (Fin b) K) = 1 := by
  simp only [kron, Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem blockSum_mul {a b : ℕ} (A A' : Matrix (Fin a) (Fin a) K) (B B' : Matrix (Fin b) (Fin b) K) :
    blockSum (A * A') (B * B') = blockSum A B * blockSum A' B' := by
  simp only [blockSum, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem blockSum_one {a b : ℕ} :
    blockSum (1 : Matrix (Fin a) (Fin a) K) (1 : Matrix (Fin b) (Fin b) K) = 1 := by
  simp only [blockSum, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

variable (p : ℕ) (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)

/-- The matrix of a factor (`def:frobenius-twist`, `def:contragredient-action`). -/
def factorMat (f : Factor) : Matrix (Fin (d f.idx)) (Fin (d f.idx)) K :=
  let T := (M f.idx).map (· ^ (p ^ f.twist))
  if f.dual then (T⁻¹)ᵀ else T

/-- The dimension of a component. -/
def compDim (c : Component) : ℕ := (c.map fun f => d f.idx).prod

/-- The dimension of a tensor module. -/
def shapeDim (Z : TensorShape) : ℕ := (Z.map (compDim d)).sum

/-- The matrix of a component: the Kronecker product of its factor matrices. -/
def compMat : (c : Component) → Matrix (Fin (compDim d c)) (Fin (compDim d c)) K
  | [] => 1
  | f :: c => kron (factorMat p d M f) (compMat c)

/-- The matrix of a tensor module: the block-diagonal sum of its component matrices. -/
def shapeMat : (Z : TensorShape) → Matrix (Fin (shapeDim d Z)) (Fin (shapeDim d Z)) K
  | [] => 1
  | c :: Z => blockSum (compMat p d M c) (shapeMat Z)

variable {p d}
variable [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
theorem compDim_cons (f : Factor) (c : Component) : compDim d (f :: c) = d f.idx * compDim d c :=
  rfl

/-- The factor matrix is multiplicative. -/
theorem factorMat_mul (M M' : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (f : Factor) :
    factorMat p d (fun i => M i * M' i) f = factorMat p d M f * factorMat p d M' f := by
  have e : (fun x : K => x ^ p ^ f.twist) = iterateFrobenius K p f.twist :=
    funext fun x => (iterateFrobenius_def p f.twist x).symm
  have hmap : (M f.idx * M' f.idx).map (· ^ (p ^ f.twist)) =
      (M f.idx).map (· ^ (p ^ f.twist)) * (M' f.idx).map (· ^ (p ^ f.twist)) := by
    rw [e]; exact map_mul (iterateFrobenius K p f.twist).mapMatrix _ _
  unfold factorMat
  simp only [hmap]
  split
  · rw [Matrix.mul_inv_rev, Matrix.transpose_mul]
  · rfl

theorem factorMat_one (f : Factor) :
    factorMat p d (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) K)) f = 1 := by
  have e : (fun x : K => x ^ p ^ f.twist) = iterateFrobenius K p f.twist :=
    funext fun x => (iterateFrobenius_def p f.twist x).symm
  have hmap : (1 : Matrix (Fin (d f.idx)) (Fin (d f.idx)) K).map (· ^ (p ^ f.twist)) = 1 := by
    rw [e]; exact map_one (iterateFrobenius K p f.twist).mapMatrix
  unfold factorMat
  simp only [hmap]
  split <;> simp

theorem compMat_mul (M M' : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (c : Component) :
    compMat p d (fun i => M i * M' i) c = compMat p d M c * compMat p d M' c := by
  induction c with
  | nil => simp [compMat]
  | cons f c ih => simp only [compMat, ih, factorMat_mul]; exact kron_mul _ _ _ _

theorem compMat_one (c : Component) :
    compMat p d (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) K)) c = 1 := by
  induction c with
  | nil => rfl
  | cons f c ih => simp only [compMat, ih, factorMat_one]; exact kron_one

/-- **`def:induced-tensor-quotient-action`** (`prelim:representations-groups-algebras`), multiplicativity: the tensor
module matrix of a product is the product of the tensor module matrices. -/
theorem shapeMat_mul (M M' : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (Z : TensorShape) :
    shapeMat p d (fun i => M i * M' i) Z = shapeMat p d M Z * shapeMat p d M' Z := by
  induction Z with
  | nil => simp [shapeMat]
  | cons c Z ih => simp only [shapeMat, ih, compMat_mul]; exact blockSum_mul _ _ _ _

theorem shapeMat_one (Z : TensorShape) :
    shapeMat p d (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) K)) Z = 1 := by
  induction Z with
  | nil => rfl
  | cons c Z ih => simp only [shapeMat, ih, compMat_one]; exact blockSum_one

/-- A family of representations `ρ_i : G → GL(d_i)` induces a representation on the tensor
module, as a monoid homomorphism into matrices (`def:induced-tensor-quotient-action`). -/
def tensorRep {G : Type*} [Monoid G] (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) K)
    (Z : TensorShape) : G →* Matrix (Fin (shapeDim d Z)) (Fin (shapeDim d Z)) K where
  toFun g := shapeMat p d (fun i => ρ i g) Z
  map_one' := by simp only [map_one]; exact shapeMat_one Z
  map_mul' g h := by simp only [map_mul]; exact shapeMat_mul _ _ Z

end

end Matrices

end GroupIso
