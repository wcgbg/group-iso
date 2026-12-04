import GroupIso.Classical.GroupCohom
import GroupIso.Classical.FlipDual
import GroupIso.Cited.Structural.PutmanTwisted

/-!
# The determinant subgroup acts trivially on the homology of `SL_n`

The homology half of the proof of `family:determinant-transfer` (`family:general-linear-cohomology-intertwining-maps`):

* `blkc A c = diag(A, c)` and its compatibility with the coordinate inclusion `padE` and with the
  transition maps of the coefficient systems of `PutmanTwisted.lean` (`shapeMat_blkc_pad`,
  `symSqPad_comm_blkc`, `symSqTrunc_comm_blkc`), generalizing the lemmas for `diag(A, 1)` there.
* `glStabDet g = diag(g, det(g)⁻¹) ∈ SL_{n+1}(K)` (`family:determinant-transfer`), with
  `slStab (g s g⁻¹) = h (slStab s) h⁻¹` and `j ∘ g = h ∘ j` for the transition maps `j`.
* `conjHom_glTensor_eq_id`, `conjHom_symSq_eq_id`, `conjHom_symSqDual_eq_id`: by
  [PutmanTwisted, Thm 12.1] (`Cited.putman23_sl_stabilization_injective`) and
  `conjHom_eq_id_of_stab`, every `g ∈ GL(n, K)` acts trivially on `H_i(SL_n(K), M_n)` for
  `n ≥ 2i + 2e + 2` (`family:determinant-transfer`).
* The identifications of coefficients used to pass to cohomology (`family:determinant-transfer`, `M_n = W_n^*`):
  `flipShape`, `glTensorRep_flip_dual` (the dual of a tensor module is the tensor module with every
  dual flag flipped; proved in `FlipDual.lean`) and `dual_dual_equiv` (double dual, proved).
-/

namespace GroupIso.Classical

open Matrix CategoryTheory GroupIso.Cited

instance slG_normal (K : Type*) [Field K] (n : ℕ) : (slG K n).Normal := MonoidHom.normal_ker _

/-! ## `diag(A, c)` -/

section Blkc

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The block matrix `diag(A, c)`. -/
def blkc (A : Matrix (Fin n) (Fin n) R) (c : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A 0 0 (Matrix.diagonal fun _ : Fin 1 => c))

theorem blk_eq_blkc (A : Matrix (Fin n) (Fin n) R) : blk A = blkc A 1 := by
  simp [blk, blkc]

theorem blkc_mul (A B : Matrix (Fin n) (Fin n) R) (c d : R) :
    blkc (A * B) (c * d) = blkc A c * blkc B d := by
  simp only [blkc, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal]

theorem blkc_one : blkc (1 : Matrix (Fin n) (Fin n) R) 1 = 1 := by
  rw [← blk_eq_blkc, blk_one]

theorem blkc_transpose (A : Matrix (Fin n) (Fin n) R) (c : R) : (blkc A c)ᵀ = blkc Aᵀ c := by
  simp [blkc, Matrix.fromBlocks_transpose]

theorem det_blkc (A : Matrix (Fin n) (Fin n) R) (c : R) : (blkc A c).det = A.det * c := by
  simp [blkc, Matrix.det_fromBlocks_zero₂₁]

theorem blkc_map {S : Type*} [CommRing S] (f : R → S) (h0 : f 0 = 0)
    (A : Matrix (Fin n) (Fin n) R) (c : R) : (blkc A c).map f = blkc (A.map f) (f c) := by
  simp [blkc, ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ h0,
    Matrix.diagonal_map h0]

theorem blkc_mul_padE (A : Matrix (Fin n) (Fin n) R) (c : R) :
    blkc A c * padE R n = padE R n * A := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    simp [Matrix.mul_apply, padE, blkc, finSumFinEquiv_symm_last, Fin.castSucc_ne_last,
      eq_comm (a := Fin.last n), Matrix.diagonal]
  | cast i =>
    simp [Matrix.mul_apply, padE, blkc, finSumFinEquiv_symm_apply_castSucc]

theorem padE_transpose_mul_blkc (A : Matrix (Fin n) (Fin n) R) (c : R) :
    (padE R n)ᵀ * blkc A c = A * (padE R n)ᵀ := by
  have := congrArg Matrix.transpose (blkc_mul_padE Aᵀ c)
  simpa [Matrix.transpose_mul, blkc_transpose] using this

end Blkc

/-! ## The tensor transition maps commute with `diag(X, c)` -/

section TensorBlkc

variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [CharP F p]

theorem blkc_inv {n : ℕ} (X : Matrix (Fin n) (Fin n) F) (hX : IsUnit X.det) {c : F}
    (hc : c ≠ 0) : (blkc X c)⁻¹ = blkc X⁻¹ c⁻¹ :=
  Matrix.inv_eq_left_inv (by
    rw [← blkc_mul, Matrix.nonsing_inv_mul X hX, inv_mul_cancel₀ hc, blkc_one])

theorem factorMat_blkc {n : ℕ} (X : Matrix (Fin n) (Fin n) F) (hX : IsUnit X) {c : F}
    (hc : c ≠ 0) (f : Factor) :
    ∃ d : F, factorMat p (fun _ => n + 1) (fun _ => blkc X c) f =
      blkc (factorMat p (fun _ => n) (fun _ => X) f) d := by
  have e : (fun x : F => x ^ p ^ f.twist) = iterateFrobenius F p f.twist :=
    funext fun x => (iterateFrobenius_def p f.twist x).symm
  have hT : IsUnit (X.map (· ^ (p ^ f.twist))) := by
    rw [e]; exact hX.map (iterateFrobenius F p f.twist).mapMatrix
  have h0 : (0 : F) ^ p ^ f.twist = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hc' : c ^ p ^ f.twist ≠ 0 := pow_ne_zero _ hc
  unfold factorMat
  simp only [blkc_map (fun x : F => x ^ p ^ f.twist) h0]
  split
  · exact ⟨(c ^ p ^ f.twist)⁻¹, by
      rw [blkc_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hT) hc', blkc_transpose]⟩
  · exact ⟨_, rfl⟩

theorem compMat_blkc_pad {n : ℕ} (X : Matrix (Fin n) (Fin n) F) (hX : IsUnit X) {c : F}
    (hc : c ≠ 0) (cc : Component) :
    compMat p (fun _ => n + 1) (fun _ => blkc X c) cc * compPad F n cc =
      compPad F n cc * compMat p (fun _ => n) (fun _ => X) cc := by
  induction cc with
  | nil =>
    show (1 : Matrix (Fin (compDim (fun _ => n + 1) [])) (Fin (compDim (fun _ => n + 1) [])) F) *
      compPad F n [] = compPad F n [] * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | cons f cc ih =>
    show kronR (factorMat p (fun _ => n + 1) (fun _ => blkc X c) f)
        (compMat p (fun _ => n + 1) (fun _ => blkc X c) cc) *
          kronR (padE F n) (compPad F n cc) =
      kronR (padE F n) (compPad F n cc) *
        kronR (factorMat p (fun _ => n) (fun _ => X) f) (compMat p (fun _ => n) (fun _ => X) cc)
    obtain ⟨d, hd⟩ := factorMat_blkc p X hX hc f
    rw [kronR_mul, kronR_mul, ih, hd, blkc_mul_padE]

theorem shapeMat_blkc_pad {n : ℕ} (X : Matrix (Fin n) (Fin n) F) (hX : IsUnit X) {c : F}
    (hc : c ≠ 0) (Z : TensorShape) :
    shapeMat p (fun _ => n + 1) (fun _ => blkc X c) Z * shapePad F n Z =
      shapePad F n Z * shapeMat p (fun _ => n) (fun _ => X) Z := by
  induction Z with
  | nil =>
    show (1 : Matrix (Fin (shapeDim (fun _ => n + 1) [])) (Fin (shapeDim (fun _ => n + 1) [])) F) *
      shapePad F n [] = shapePad F n [] * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | cons cc Z ih =>
    show blockSumR (compMat p (fun _ => n + 1) (fun _ => blkc X c) cc)
        (shapeMat p (fun _ => n + 1) (fun _ => blkc X c) Z) *
        blockSumR (compPad F n cc) (shapePad F n Z) =
      blockSumR (compPad F n cc) (shapePad F n Z) *
        blockSumR (compMat p (fun _ => n) (fun _ => X) cc) (shapeMat p (fun _ => n) (fun _ => X) Z)
    rw [blockSumR_mul, blockSumR_mul, ih, compMat_blkc_pad p X hX hc]

end TensorBlkc

/-! ## `h = diag(g, det(g)⁻¹)` -/

section StabDet

variable {K : Type} [Field K] {n : ℕ}

/-- The determinant of `g ∈ GL(n, K)`, as a nonzero scalar. -/
noncomputable abbrev detU (g : GL (Fin n) K) : K := (Matrix.GeneralLinearGroup.det g : K)

theorem detU_ne_zero (g : GL (Fin n) K) : detU g ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero

theorem detU_eq (g : GL (Fin n) K) : detU g = (g : Matrix (Fin n) (Fin n) K).det := rfl

/-- `h = diag(g, det(g)⁻¹)` (`family:determinant-transfer`). -/
noncomputable def glStabDet (g : GL (Fin n) K) : GL (Fin (n + 1)) K where
  val := blkc (g : Matrix (Fin n) (Fin n) K) (detU g)⁻¹
  inv := blkc ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) (detU g)
  val_inv := by
    rw [← blkc_mul, ← Units.val_mul, mul_inv_cancel, inv_mul_cancel₀ (detU_ne_zero g)]
    exact blkc_one
  inv_val := by
    rw [← blkc_mul, ← Units.val_mul, inv_mul_cancel, mul_inv_cancel₀ (detU_ne_zero g)]
    exact blkc_one

theorem glStabDet_coe (g : GL (Fin n) K) :
    ((glStabDet g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      blkc (g : Matrix (Fin n) (Fin n) K) (detU g)⁻¹ := rfl

theorem glStabDet_inv_coe (g : GL (Fin n) K) :
    (((glStabDet g)⁻¹ : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      blkc ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) (detU g) := rfl

theorem glStabDet_inv (g : GL (Fin n) K) : (glStabDet g)⁻¹ = glStabDet g⁻¹ := by
  ext : 1
  rw [glStabDet_inv_coe, glStabDet_coe]
  congr 1
  simp [detU]

theorem glStabDet_mem (g : GL (Fin n) K) : glStabDet g ∈ slG K (n + 1) := by
  refine MonoidHom.mem_ker.2 (Units.ext ?_)
  simp only [Matrix.GeneralLinearGroup.val_det_apply, glStabDet_coe, det_blkc, Units.val_one]
  rw [← detU_eq, mul_inv_cancel₀ (detU_ne_zero g)]

theorem slStab_coe (s : slG K n) :
    (((slStab K n s : slG K (n + 1)) : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      blk ((s : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := rfl

/-- `slStab (g s g⁻¹) = h (slStab s) h⁻¹` for `h = diag(g, det(g)⁻¹)` (`family:determinant-transfer`). -/
theorem slStab_conj (g : GL (Fin n) K) (s : slG K n) :
    ((slStab K n (conjNormal (slG K n) g⁻¹ s) : slG K (n + 1)) : GL (Fin (n + 1)) K) =
      glStabDet g * (slStab K n s : GL (Fin (n + 1)) K) * (glStabDet g)⁻¹ := by
  ext : 1
  rw [Units.val_mul, Units.val_mul, slStab_coe, slStab_coe, glStabDet_coe, glStabDet_inv_coe,
    blk_eq_blkc, blk_eq_blkc, ← blkc_mul, ← blkc_mul, mul_one, inv_mul_cancel₀ (detU_ne_zero g)]
  congr 1

end StabDet

/-! ## Equivariance of the transition maps -/

section Equivariance

variable (p : ℕ) [Fact p.Prime] {K F : Type} [Field K] [Field F] [Algebra K F] [CharP F p]

theorem glToF_glStabDet (n : ℕ) (g : GL (Fin n) K) :
    glToF (F := F) (n + 1) (glStabDet g) =
      blkc (glToF (F := F) n g) (algebraMap K F (detU g)⁻¹) := by
  show ((glStabDet g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K).map
      (algebraMap K F) = _
  rw [glStabDet_coe]
  exact blkc_map _ (map_zero _) _ _

/-- `j ∘ g = h ∘ j` for the tensor transition map `j` (`family:determinant-transfer`). -/
theorem glTensorStab_comm [CharP K p] (n : ℕ) (Z : TensorShape) (g : GL (Fin n) K) :
    (glTensorStab (K := K) (F := F) p n Z).toLinearMap ∘ₗ glTensorRep (K := K) (F := F) p n Z g =
      glTensorRep (K := K) (F := F) p (n + 1) Z (glStabDet g) ∘ₗ
        (glTensorStab (K := K) (F := F) p n Z).toLinearMap := by
  have hc : algebraMap K F (detU g)⁻¹ ≠ 0 :=
    (map_ne_zero _).2 (inv_ne_zero (detU_ne_zero g))
  have h := shapeMat_blkc_pad p (glToF (F := F) n g) (isUnit_glToF n _) hc Z
  refine LinearMap.ext fun v => ?_
  change shapePad F n Z *ᵥ (shapeMat p (fun _ => n) (fun _ => glToF (F := F) n g) Z *ᵥ v) =
    shapeMat p (fun _ => n + 1) (fun _ => glToF (F := F) (n + 1) (glStabDet g)) Z *ᵥ
      (shapePad F n Z *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, glToF_glStabDet, h]

variable [CharP K p]

omit [CharP F p] in
theorem glTwistF_glStabDet (n r : ℕ) (g : GL (Fin n) K) :
    ∃ d : F, glTwistF (F := F) p (n + 1) r (glStabDet g) = blkc (glTwistF (F := F) p n r g) d := by
  refine ⟨algebraMap K F (iterateFrobenius K p r (detU g)⁻¹), ?_⟩
  show (((glStabDet g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K).map
      (iterateFrobenius K p r)).map (algebraMap K F) =
    blkc ((((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K p r)).map
      (algebraMap K F)) _
  rw [glStabDet_coe, blkc_map _ (map_zero _), blkc_map _ (map_zero _)]

omit [CharP F p] in
theorem symSqPad_comm_blkc (n r : ℕ) (g : GL (Fin n) K) :
    symSqPad F n ∘ₗ symSqRep (K := K) (F := F) p n r g =
      symSqRep (K := K) (F := F) p (n + 1) r (glStabDet g) ∘ₗ symSqPad F n := by
  obtain ⟨d, hd⟩ := glTwistF_glStabDet (F := F) p n r g
  apply Submodule.linearMap_qext
  refine LinearMap.ext fun X => ?_
  change Submodule.Quotient.mk (padE F n * (glTwistF (F := F) p n r g * X *
      (glTwistF (F := F) p n r g)ᵀ) * (padE F n)ᵀ) = Submodule.Quotient.mk
      (glTwistF (F := F) p (n + 1) r (glStabDet g) * (padE F n * X * (padE F n)ᵀ) *
        (glTwistF (F := F) p (n + 1) r (glStabDet g))ᵀ)
  rw [hd, blkc_transpose]
  congr 1
  set T := glTwistF (F := F) p n r g
  calc padE F n * (T * X * Tᵀ) * (padE F n)ᵀ = (padE F n * T) * X * (Tᵀ * (padE F n)ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = (blkc T d * padE F n) * X * ((padE F n)ᵀ * blkc Tᵀ d) := by
        rw [blkc_mul_padE, padE_transpose_mul_blkc]
    _ = blkc T d * (padE F n * X * (padE F n)ᵀ) * blkc Tᵀ d := by simp only [Matrix.mul_assoc]

omit [CharP F p] in
theorem symSqTrunc_comm_blkc (n r : ℕ) (g : GL (Fin n) K) :
    symSqTrunc F n ∘ₗ symSqRep (K := K) (F := F) p (n + 1) r (glStabDet g) =
      symSqRep (K := K) (F := F) p n r g ∘ₗ symSqTrunc F n := by
  obtain ⟨d, hd⟩ := glTwistF_glStabDet (F := F) p n r g
  apply Submodule.linearMap_qext
  refine LinearMap.ext fun X => ?_
  change Submodule.Quotient.mk ((padE F n)ᵀ * (glTwistF (F := F) p (n + 1) r (glStabDet g) * X *
      (glTwistF (F := F) p (n + 1) r (glStabDet g))ᵀ) * padE F n) = Submodule.Quotient.mk
      (glTwistF (F := F) p n r g * ((padE F n)ᵀ * X * padE F n) * (glTwistF (F := F) p n r g)ᵀ)
  rw [hd, blkc_transpose]
  congr 1
  set T := glTwistF (F := F) p n r g
  calc (padE F n)ᵀ * (blkc T d * X * blkc Tᵀ d) * padE F n
        = ((padE F n)ᵀ * blkc T d) * X * (blkc Tᵀ d * padE F n) := by simp only [Matrix.mul_assoc]
    _ = (T * (padE F n)ᵀ) * X * (padE F n * Tᵀ) := by
        rw [blkc_mul_padE, padE_transpose_mul_blkc]
    _ = T * ((padE F n)ᵀ * X * padE F n) * Tᵀ := by simp only [Matrix.mul_assoc]

omit [CharP F p] in
theorem symSqDualStab_comm (n r : ℕ) (g : GL (Fin n) K) :
    (symSqDualStab (K := K) (F := F) p n r).toLinearMap ∘ₗ
        (symSqRep (K := K) (F := F) p n r).dual g =
      (symSqRep (K := K) (F := F) p (n + 1) r).dual (glStabDet g) ∘ₗ
        (symSqDualStab (K := K) (F := F) p n r).toLinearMap := by
  refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
  have h := congrArg (fun f => φ (f x)) (symSqTrunc_comm_blkc (K := K) (F := F) p n r g⁻¹)
  simp only [LinearMap.coe_comp, Function.comp_apply] at h
  change φ (symSqRep (K := K) (F := F) p n r g⁻¹ (symSqTrunc F n x)) =
    φ (symSqTrunc F n (symSqRep (K := K) (F := F) p (n + 1) r (glStabDet g)⁻¹ x))
  rw [glStabDet_inv]
  exact h.symm

end Equivariance

/-! ## Trivial action on the homology of `SL_n` -/

section Homology

variable (p : ℕ) [Fact p.Prime] {K F : Type} [Field K] [Field F] [Algebra K F]
  [CharP K p] [CharP F p]

/-- **`GL(n, K)` acts trivially on `H_i(SL_n(K), M_n)`** for a tensor coefficient system with
components of length between `1` and `e`, `n ≥ 2i + 2e + 2` (`family:determinant-transfer`): by
[PutmanTwisted, Thm 12.1] the stabilization `j_*` is injective, and `j_*(g z) = h j_*(z) = j_*(z)`
for `h = diag(g, det(g)⁻¹) ∈ SL_{n+1}(K)`. -/
theorem conjHom_glTensor_eq_id (n e i : ℕ) (he : 1 ≤ e) (hn : 2 * i + 2 * e + 2 ≤ n)
    (Z : TensorShape) (hZ : ∀ c ∈ Z, 1 ≤ c.length ∧ c.length ≤ e) (g : GL (Fin n) K) :
    conjHom (glTensorRep (K := K) (F := F) p n Z) (slG K n) g i = 𝟙 _ :=
  conjHom_eq_id_of_stab (glTensorRep (K := K) (F := F) p n Z) (slG K n)
    (glTensorRep (K := K) (F := F) p (n + 1) Z) (slG K (n + 1)) (slStab K n)
    (glTensorStab p n Z) i ((putman23_sl_stabilization_injective n e i he hn).1 Z hZ) g
    (glStabDet g) (glStabDet_mem g) (slStab_conj g) (glTensorStab_comm p n Z g)

/-- **`GL(n, K)` acts trivially on `H_i(SL_n(K), Sym²(V^{[r]}))`** for `n ≥ 2i + 6`
(`family:determinant-transfer`, `e = 2`). -/
theorem conjHom_symSq_eq_id (n e i : ℕ) (he : 2 ≤ e) (hn : 2 * i + 2 * e + 2 ≤ n) (r : ℕ)
    (g : GL (Fin n) K) :
    conjHom (symSqRep (K := K) (F := F) p n r) (slG K n) g i = 𝟙 _ :=
  conjHom_eq_id_of_stab (symSqRep (K := K) (F := F) p n r) (slG K n)
    (symSqRep (K := K) (F := F) p (n + 1) r) (slG K (n + 1)) (slStab K n)
    (symSqStab p n r) i
    ((putman23_sl_stabilization_injective n e i (by omega) hn).2 he r).1 g
    (glStabDet g) (glStabDet_mem g) (slStab_conj g) (symSqPad_comm_blkc p n r g)

/-- **`GL(n, K)` acts trivially on `H_i(SL_n(K), Sym²(V^{[r]})^*)`** for `n ≥ 2i + 6`
(`family:determinant-transfer`, `e = 2`). -/
theorem conjHom_symSqDual_eq_id (n e i : ℕ) (he : 2 ≤ e) (hn : 2 * i + 2 * e + 2 ≤ n) (r : ℕ)
    (g : GL (Fin n) K) :
    conjHom (symSqRep (K := K) (F := F) p n r).dual (slG K n) g i = 𝟙 _ :=
  conjHom_eq_id_of_stab (symSqRep (K := K) (F := F) p n r).dual (slG K n)
    (symSqRep (K := K) (F := F) p (n + 1) r).dual (slG K (n + 1)) (slStab K n)
    (symSqDualStab p n r) i
    ((putman23_sl_stabilization_injective n e i (by omega) hn).2 he r).2 g
    (glStabDet g) (glStabDet_mem g) (slStab_conj g) (symSqDualStab_comm p n r g)

end Homology

/-! ## Identifications of coefficients -/

section Dual

/-- The tensor shape with every dual flag flipped: `M_n = W_n^*` of `family:determinant-transfer`. -/
def flipShape (Z : TensorShape) : TensorShape :=
  Z.map (List.map fun f => { f with dual := !f.dual })

theorem flipShape_length {Z : TensorShape} {c : Component} (hc : c ∈ flipShape Z) :
    ∃ c' ∈ Z, c.length = c'.length := by
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  exact ⟨c', hc', List.length_map _⟩

variable (p : ℕ) [Fact p.Prime] {K F : Type} [Field K] [Field F] [Algebra K F] [CharP K p]
  [CharP F p]

-- The statement keeps the hypothesis `[CharP K p]` of `family:determinant-transfer`, although the
-- proof does not need it. It is a binder of the theorem rather than the section variable, which the
-- section-variable linter would report as unused.
omit [CharP K p] in
/-- **Dual of a tensor module** (`family:determinant-transfer`: `M_n = W_n^*`, "split injections act on
natural factors by inclusion and on dual factors by extension by zero"): the dual of the tensor
module of shape `flipShape Z` is `GL(n, K)`-equivariantly isomorphic to the tensor module of shape
`Z`.

The isomorphism takes a linear form to its coordinates in the dual basis of the standard basis
(`P6Flip.dualFinEquiv`). In these coordinates the contragredient of a matrix representation `A(g)`
is `A(g⁻¹)ᵀ`; the factor matrices of `flipShape Z` at `g⁻¹` are the transposes of those of `Z` at
`g` (`factorMat` with the dual flag flipped), and transposition commutes with Kronecker products
and block sums (`P6Flip.shapeMat_flip_transpose`, up to the identification
`Fin (shapeDim _ (flipShape Z)) = Fin (shapeDim _ Z)` by `Fin.cast`). Proved in `FlipDual.lean`
(`P6Flip.glTensorRep_flip_dual'`, where `flipShape Z` is written `Z.map P6Flip.flipComp`); the
hypothesis `[CharP K p]` of the statement is not used. -/
theorem glTensorRep_flip_dual [CharP K p] (n : ℕ) (Z : TensorShape) :
    ∃ e : Module.Dual F (Fin (shapeDim (fun _ => n) (flipShape Z)) → F) ≃ₗ[F]
        (Fin (shapeDim (fun _ => n) Z) → F),
      ∀ g, e.toLinearMap ∘ₗ (glTensorRep (K := K) (F := F) p n (flipShape Z)).dual g =
        glTensorRep (K := K) (F := F) p n Z g ∘ₗ e.toLinearMap :=
  P6Flip.glTensorRep_flip_dual' p n Z

end Dual

/-- The double dual of a finite-dimensional representation is equivariantly isomorphic to it. -/
theorem dual_dual_equiv {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) (g : G) :
    (Module.evalEquiv F V).symm.toLinearMap ∘ₗ ρ.dual.dual g =
      ρ g ∘ₗ (Module.evalEquiv F V).symm.toLinearMap := by
  refine LinearMap.ext fun x => (Module.evalEquiv F V).injective ?_
  obtain ⟨v, rfl⟩ := (Module.evalEquiv F V).surjective x
  have hv : (Module.evalEquiv F V).symm (Module.Dual.eval F V v) = v :=
    (Module.evalEquiv F V).symm_apply_apply v
  ext φ
  simp [Representation.dual_apply, Module.Dual.transpose_apply, hv]

end GroupIso.Classical
