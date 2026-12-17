import GroupIso.ThreeTensor.Alg3.CubicHomDefs

/-!
# The detected equations: decoding the list arithmetic

The list operations of `Alg3/CubicHomDefs.lean`, decoded into `F_p`-linear algebra. A vector `f`
of length `n m` is the matrix `unflatM n m f` with entry `(a, b)` at `a m + b`.
-/

namespace GroupIso.ThreeTensor.W3Cubic

open GroupIso Matrix GroupIso.GroupIsoSec.CohomAlg2

/-- The `n × m` matrix of a vector of length `n m` (row-major). -/
def unflatM {K : Type*} (n m : ℕ) (f : Fin (n * m) → K) : Matrix (Fin n) (Fin m) K :=
  Matrix.of fun a b => f (finProdFinEquiv (a, b))

/-- The vector of length `n m` of an `n × m` matrix. -/
def flatM {K : Type*} (n m : ℕ) (F : Matrix (Fin n) (Fin m) K) : Fin (n * m) → K :=
  fun k => F (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem unflatM_flatM {K : Type*} (n m : ℕ) (F : Matrix (Fin n) (Fin m) K) :
    unflatM n m (flatM n m F) = F := by
  ext a b
  simp [unflatM, flatM]

/-- `unflatM` as a linear map. -/
def unflatLin (K : Type*) [CommRing K] (n m : ℕ) :
    (Fin (n * m) → K) →ₗ[K] Matrix (Fin n) (Fin m) K where
  toFun := unflatM n m
  map_add' _ _ := by ext; simp [unflatM]
  map_smul' _ _ := by ext; simp [unflatM]

theorem sum_finProd {M : Type*} [AddCommMonoid M] {n m : ℕ} (g : Fin (n * m) → M) :
    ∑ k, g k = ∑ a : Fin n, ∑ b : Fin m, g (finProdFinEquiv (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl).symm

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

theorem finProd_div {n m : ℕ} (a : Fin n) (b : Fin m) :
    ((finProdFinEquiv (a, b) : Fin (n * m)) : ℕ) / m = a :=
  Alg2.div_finProd a b

theorem finProd_mod {n m : ℕ} (a : Fin n) (b : Fin m) :
    ((finProdFinEquiv (a, b) : Fin (n * m)) : ℕ) % m = b :=
  Alg2.mod_finProd a b

theorem decVec_outerV (n m : ℕ) (u v : FVec) (a : Fin n) (b : Fin m) :
    (V[n * m] (outerV p n m u v)) (finProdFinEquiv (a, b)) = (V[n] u) a * (V[m] v) b := by
  simp only [decVec, outerV]
  rw [getD_map_range _ _ (finProdFinEquiv (a, b)).2, decFp_singleton, cast_md, Nat.cast_mul,
    finProd_div, finProd_mod]
  rfl

/-- `(u ⊗ v) · f = u · (F v)`. -/
theorem outerV_dot (n m : ℕ) (u v : FVec) (f : Fin (n * m) → ZMod p) :
    (V[n * m] (outerV p n m u v)) ⬝ᵥ f = (V[n] u) ⬝ᵥ (unflatM n m f *ᵥ V[m] v) := by
  simp only [dotProduct, mulVec, unflatM, Matrix.of_apply]
  rw [sum_finProd]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [decVec_outerV]
  ring

theorem decVec_vecSubP (D : ℕ) (u v : FVec) : (V[D] (vecSubP p D u v)) = (V[D] u) - V[D] v := by
  rw [vecSubP, decVec_vecAddP, decVec_vecNegP, sub_eq_add_neg]

theorem decVec_tmatVecP (D : ℕ) (A : FMat) (v : FVec) :
    (V[D] (tmatVecP p D A v)) = (M[D] A)ᵀ *ᵥ V[D] v := by
  funext a
  simp only [decVec, tmatVecP, mulVec, dotProduct, transpose_apply]
  rw [getD_map_range _ _ a.2, decFp_singleton, cast_dotP]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp only [vel, colL]
  rw [getD_map_range _ _ l.2]
  rfl

theorem vel_rowF (n m : ℕ) (f : FVec) (a : Fin n) (b : Fin m) :
    (vel (rowF m f a) b : ZMod p) = (V[n * m] f) (finProdFinEquiv (a, b)) := by
  simp only [vel, rowF, decVec]
  rw [getD_map_range _ _ b.2, Alg2.finProdFinEquiv_val]
  rfl

theorem vel_colF (n m : ℕ) (f : FVec) (a : Fin n) (b : Fin m) :
    (vel (colF n m f b) a : ZMod p) = (V[n * m] f) (finProdFinEquiv (a, b)) := by
  simp only [vel, colF, decVec]
  rw [getD_map_range _ _ a.2, Alg2.finProdFinEquiv_val]
  rfl

theorem decVec_fMV (n m : ℕ) (f v : FVec) :
    (V[n] (fMV p n m f v)) = unflatM n m (V[n * m] f) *ᵥ V[m] v := by
  funext a
  simp only [decVec, fMV, mulVec, dotProduct, unflatM, Matrix.of_apply]
  rw [getD_map_range _ _ a.2, decFp_singleton, cast_dotP]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [vel_rowF]
  rfl

theorem decVec_fTV (n m : ℕ) (f π : FVec) :
    (V[m] (fTV p n m f π)) = (unflatM n m (V[n * m] f))ᵀ *ᵥ V[n] π := by
  funext b
  simp only [decVec, fTV, mulVec, dotProduct, unflatM, Matrix.of_apply, transpose_apply]
  rw [getD_map_range _ _ b.2, decFp_singleton, cast_dotP]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vel_colF]
  rfl

/-- `(fᵀ π) · v = π · (F v)`. -/
theorem fTV_dot (n m : ℕ) (f π : FVec) (v : Fin m → ZMod p) :
    (V[m] (fTV p n m f π)) ⬝ᵥ v = (V[n] π) ⬝ᵥ (unflatM n m (V[n * m] f) *ᵥ v) := by
  rw [decVec_fTV, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

theorem coefRow_dot (D : ℕ) (Nb : List FVec) (z : FVec) (a : Fin Nb.length → ZMod p) :
    (V[Nb.length] ((List.range Nb.length).map fun i => [dotP p D z (Nb.getD i [])])) ⬝ᵥ a =
      (V[D] z) ⬝ᵥ (∑ i : Fin Nb.length, a i • (V[D] (Nb.getD i []))) := by
  rw [dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [decVec]
  rw [getD_map_range _ _ i.2, decFp_singleton, cast_dotP, mul_comm]
  rfl

/-- The rows of `coefRowsP` vanish on `a` iff every functional vanishes on `Σ_i a_i u_i`. -/
theorem coefRowsP_mulVec_eq_zero (D : ℕ) (Nb zs : List FVec) (a : Fin Nb.length → ZMod p) :
    decMat (decFp p) zs.length Nb.length (coefRowsP p D Nb zs) *ᵥ a = 0 ↔
      ∀ z ∈ zs, (V[D] z) ⬝ᵥ (∑ i : Fin Nb.length, a i • (V[D] (Nb.getD i []))) = 0 := by
  have hlen : (coefRowsP p D Nb zs).length = zs.length := by simp [coefRowsP]
  have h := Alg2.mulVec_eq_zero_iff_rows (p := p) Nb.length (coefRowsP p D Nb zs) a
  rw [hlen] at h
  rw [h]
  constructor
  · intro hr z hz
    rw [← coefRow_dot]
    exact hr _ (List.mem_map.2 ⟨z, hz, rfl⟩)
  · intro hz r hr
    obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hr
    rw [coefRow_dot]
    exact hz z hz'

end GroupIso.ThreeTensor.W3Cubic
