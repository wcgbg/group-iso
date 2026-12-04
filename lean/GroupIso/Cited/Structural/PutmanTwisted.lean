import GroupIso.Classical.GLTensor
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Block

/-!
# [PutmanTwisted] Twisted homological stability for special linear groups (derived form)

Andrew Putman, *A new approach to twisted homological stability with applications to congruence
subgroups*, J. Topol. 16(4) (2023) 1315–1388 (arXiv:2109.14015). Cited at `family:general-linear-cohomology-intertwining-maps`, `family:determinant-transfer`
(proof of `family:determinant-transfer`), `family:general-linear-cohomology-intertwining-maps` (`family:finite-gl`), `family:vanishing-full-matrix-spaces-their-quotients`, `family:first-cohomology-characteristic-two`, `tensor:gl-cohomology`
(`tensor:gl-cohomology`).

**Status: cited (derived form).** Putman's Theorem 12.1 is stated for `VIC(R)`-modules that are
polynomial of degree `d` starting at `m` (Definitions 1.16–1.17), over the groups `GL_n^𝒦(R)`
defined through `K₁(R)` (§9). Lean has no `VIC(R)`-modules, no polynomiality of them and no
`K₁`. The axiom states the consequence the manuscript draws at `family:general-linear-cohomology-intertwining-maps`, for the concrete
coefficient systems it applies the theorem to, in terms of Mathlib's `groupHomology`.

The file also defines what the statement needs:

* `slStab K n : SL_n(K) →* SL_{n+1}(K)`, `g ↦ diag(g, 1)`;
* the transition maps `M(K^n) → M(K^{n+1})` of the coefficient systems along the split injection
  `(ι_n, 0 ⊕ K)` of [PutmanTwisted, §1.6]: `glTensorStab` for tensor modules (natural factors by
  the coordinate inclusion, dual factors by extension by zero as in Putman's Example 1.15, Frobenius
  twists entrywise), `symSqStab` for `Sym²(V^{[r]})` and `symSqDualStab` for its dual; each comes
  with its proof of `SL_n(K)`-equivariance, so the statement is not vacuous.
-/

namespace GroupIso.Cited

open Matrix CategoryTheory GroupIso.Classical

/-! ## The stabilization `GL(n) → GL(n + 1)`, `g ↦ diag(g, 1)` -/

section Block

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The block matrix `diag(A, 1)`. -/
def blk (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) R))

/-- The coordinate inclusion `R^n → R^{n+1}` (padding by a zero last coordinate), as a matrix. -/
def padE (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) R :=
  Matrix.of fun i j => if i = Fin.castSucc j then 1 else 0

theorem blk_mul (A B : Matrix (Fin n) (Fin n) R) : blk (A * B) = blk A * blk B := by
  simp only [blk, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]

theorem blk_one : blk (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  simp only [blk, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem blk_transpose (A : Matrix (Fin n) (Fin n) R) : (blk A)ᵀ = blk Aᵀ := by
  simp [blk, Matrix.fromBlocks_transpose]

theorem det_blk (A : Matrix (Fin n) (Fin n) R) : (blk A).det = A.det := by
  simp [blk]

theorem blk_map {S : Type*} [CommRing S] (f : R → S) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (A : Matrix (Fin n) (Fin n) R) : (blk A).map f = blk (A.map f) := by
  simp [blk, ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ h0,
    Matrix.map_one _ h0 h1]

theorem blk_inv (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) : (blk A)⁻¹ = blk A⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [← blk_mul, Matrix.nonsing_inv_mul A hA, blk_one])

theorem blk_mul_padE (A : Matrix (Fin n) (Fin n) R) : blk A * padE R n = padE R n * A := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    simp [Matrix.mul_apply, padE, blk, finSumFinEquiv_symm_last, Fin.castSucc_ne_last,
      eq_comm (a := Fin.last n)]
  | cast i =>
    simp [Matrix.mul_apply, padE, blk, finSumFinEquiv_symm_apply_castSucc]

theorem padE_transpose_mul_blk (A : Matrix (Fin n) (Fin n) R) :
    (padE R n)ᵀ * blk A = A * (padE R n)ᵀ := by
  have := congrArg Matrix.transpose (blk_mul_padE Aᵀ)
  simpa [Matrix.transpose_mul, blk_transpose] using this

/-- `A ↦ diag(A, 1)` as a monoid homomorphism. -/
def blkHom (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R →* Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun := blk
  map_one' := blk_one
  map_mul' := blk_mul

end Block

section Stab

variable (K : Type) [Field K] (n : ℕ)

/-- The stabilization `GL(n, K) → GL(n + 1, K)`, `g ↦ diag(g, 1)`. -/
def glStab : GL (Fin n) K →* GL (Fin (n + 1)) K := Units.map (blkHom K n)

theorem glStab_coe (g : GL (Fin n) K) :
    ((glStab K n g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      blk (g : Matrix (Fin n) (Fin n) K) := rfl

/-- The stabilization `SL_n(K) → SL_{n+1}(K)`, `g ↦ diag(g, 1)` (the inclusion of
[PutmanTwisted, §1.6 and Thm 12.1] for `R = K`). -/
def slStab : slG K n →* slG K (n + 1) :=
  ((glStab K n).comp (slG K n).subtype).codRestrict (slG K (n + 1)) fun g => by
    have hg : ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
      have := congrArg Units.val (MonoidHom.mem_ker.1 g.2)
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using this
    refine MonoidHom.mem_ker.2 (Units.ext ?_)
    simp [Matrix.GeneralLinearGroup.val_det_apply, glStab_coe, det_blk, hg]

end Stab

/-! ## The transition maps of the coefficient systems -/

section Kron

variable {R : Type*} [CommRing R]

/-- The Kronecker product of rectangular matrices, indexed by `Fin (a * c) × Fin (b * d)`. -/
def kronR {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) R) (B : Matrix (Fin c) (Fin d) R) :
    Matrix (Fin (a * c)) (Fin (b * d)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A B)

theorem kronR_mul {a b c d e f : ℕ} (A : Matrix (Fin a) (Fin b) R) (A' : Matrix (Fin b) (Fin c) R)
    (B : Matrix (Fin d) (Fin e) R) (B' : Matrix (Fin e) (Fin f) R) :
    kronR A B * kronR A' B' = kronR (A * A') (B * B') := by
  simp only [kronR, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

/-- The block-diagonal sum of rectangular matrices. -/
def blockSumR {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) R) (B : Matrix (Fin c) (Fin d) R) :
    Matrix (Fin (a + c)) (Fin (b + d)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

theorem blockSumR_mul {a b c d e f : ℕ} (A : Matrix (Fin a) (Fin b) R)
    (A' : Matrix (Fin b) (Fin c) R) (B : Matrix (Fin d) (Fin e) R) (B' : Matrix (Fin e) (Fin f) R) :
    blockSumR A B * blockSumR A' B' = blockSumR (A * A') (B * B') := by
  simp only [blockSumR, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

variable (R) (n : ℕ)

/-- The transition map of a component (tensor product of natural modules, duals and twists) for
the split injection `(ι_n, 0 ⊕ R)` of [PutmanTwisted, §1.6]: natural factors map by the coordinate
inclusion, dual factors by extension by zero on the last coordinate (Putman's Example 1.15); in
coordinates both pad by a zero last coordinate. -/
def compPad : (c : Component) →
    Matrix (Fin (compDim (fun _ => n + 1) c)) (Fin (compDim (fun _ => n) c)) R
  | [] => (1 : Matrix (Fin 1) (Fin 1) R)
  | _ :: c => kronR (padE R n) (compPad c)

/-- The transition map of a tensor module (a direct sum of components). -/
def shapePad : (Z : TensorShape) →
    Matrix (Fin (shapeDim (fun _ => n + 1) Z)) (Fin (shapeDim (fun _ => n) Z)) R
  | [] => 0
  | c :: Z => blockSumR (compPad R n c) (shapePad Z)

end Kron

section TensorStab

variable (p : ℕ) [Fact p.Prime] {K F : Type} [Field K] [Field F] [Algebra K F] [CharP F p]

theorem glToF_glStab (n : ℕ) (g : GL (Fin n) K) :
    glToF (F := F) (n + 1) (glStab K n g) = blk (glToF (F := F) n g) := by
  show ((glStab K n g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K).map
      (algebraMap K F) = blk (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (algebraMap K F))
  rw [glStab_coe]
  exact blk_map _ (map_zero _) (map_one _) _

theorem isUnit_glToF (n : ℕ) (g : GL (Fin n) K) : IsUnit (glToF (F := F) n g) :=
  (Group.isUnit g).map (glToF n)

theorem factorMat_blk {n : ℕ} (X : Matrix (Fin n) (Fin n) F) (hX : IsUnit X) (f : Factor) :
    factorMat p (fun _ => n + 1) (fun _ => blk X) f =
      blk (factorMat p (fun _ => n) (fun _ => X) f) := by
  have e : (fun x : F => x ^ p ^ f.twist) = iterateFrobenius F p f.twist :=
    funext fun x => (iterateFrobenius_def p f.twist x).symm
  have hT : IsUnit (X.map (· ^ (p ^ f.twist))) := by
    rw [e]; exact hX.map (iterateFrobenius F p f.twist).mapMatrix
  have h0 : (0 : F) ^ p ^ f.twist = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  unfold factorMat
  simp only [blk_map (fun x : F => x ^ p ^ f.twist) h0 (one_pow _)]
  split
  · rw [blk_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hT), blk_transpose]
  · rfl

theorem compMat_blk_pad {n : ℕ} (X : Matrix (Fin n) (Fin n) F) (hX : IsUnit X) (c : Component) :
    compMat p (fun _ => n + 1) (fun _ => blk X) c * compPad F n c =
      compPad F n c * compMat p (fun _ => n) (fun _ => X) c := by
  induction c with
  | nil =>
    show (1 : Matrix (Fin (compDim (fun _ => n + 1) [])) (Fin (compDim (fun _ => n + 1) [])) F) *
      compPad F n [] = compPad F n [] * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | cons f c ih =>
    show kronR (factorMat p (fun _ => n + 1) (fun _ => blk X) f)
        (compMat p (fun _ => n + 1) (fun _ => blk X) c) * kronR (padE F n) (compPad F n c) =
      kronR (padE F n) (compPad F n c) *
        kronR (factorMat p (fun _ => n) (fun _ => X) f) (compMat p (fun _ => n) (fun _ => X) c)
    rw [kronR_mul, kronR_mul, ih, factorMat_blk p X hX, blk_mul_padE]

theorem shapeMat_blk_pad {n : ℕ} (X : Matrix (Fin n) (Fin n) F) (hX : IsUnit X) (Z : TensorShape) :
    shapeMat p (fun _ => n + 1) (fun _ => blk X) Z * shapePad F n Z =
      shapePad F n Z * shapeMat p (fun _ => n) (fun _ => X) Z := by
  induction Z with
  | nil =>
    show (1 : Matrix (Fin (shapeDim (fun _ => n + 1) [])) (Fin (shapeDim (fun _ => n + 1) [])) F) *
      shapePad F n [] = shapePad F n [] * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | cons c Z ih =>
    show blockSumR (compMat p (fun _ => n + 1) (fun _ => blk X) c)
        (shapeMat p (fun _ => n + 1) (fun _ => blk X) Z) *
        blockSumR (compPad F n c) (shapePad F n Z) =
      blockSumR (compPad F n c) (shapePad F n Z) *
        blockSumR (compMat p (fun _ => n) (fun _ => X) c) (shapeMat p (fun _ => n) (fun _ => X) Z)
    rw [blockSumR_mul, blockSumR_mul, ih, compMat_blk_pad p X hX]

variable [CharP K p]

/-- The restriction of `glTensorRep p n Z` to `SL_n(K)`: the value at `K^n` of the coefficient
system `M` of [PutmanTwisted, Thm 12.1] (`family:general-linear-cohomology-intertwining-maps`). -/
noncomputable abbrev slTensorRep (n : ℕ) (Z : TensorShape) :
    Representation F (slG K n) (Fin (shapeDim (fun _ => n) Z) → F) :=
  (glTensorRep (K := K) (F := F) p n Z).comp (slG K n).subtype

/-- The transition map `M(K^n) → M(K^{n+1})` of the tensor coefficient system, as an
`SL_n(K)`-equivariant map (`family:determinant-transfer`). -/
noncomputable def glTensorStab (n : ℕ) (Z : TensorShape) :
    (slTensorRep (K := K) (F := F) p n Z).IntertwiningMap
      ((slTensorRep (K := K) (F := F) p (n + 1) Z).comp (slStab K n)) where
  toLinearMap := Matrix.toLin' (shapePad F n Z)
  isIntertwining' g := by
    have h := shapeMat_blk_pad p (glToF (F := F) n (g : GL (Fin n) K)) (isUnit_glToF n _) Z
    refine LinearMap.ext fun v => ?_
    change shapePad F n Z *ᵥ (shapeMat p (fun _ => n) (fun _ => glToF (F := F) n (g : GL (Fin n) K))
        Z *ᵥ v) = shapeMat p (fun _ => n + 1)
        (fun _ => glToF (F := F) (n + 1) (glStab K n (g : GL (Fin n) K))) Z *ᵥ (shapePad F n Z *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, glToF_glStab, h]

end TensorStab

section SymSqStab

variable (p : ℕ) [Fact p.Prime] {K F : Type} [Field K] [Field F] [Algebra K F] [CharP K p]

theorem twistHom_glStab (n r : ℕ) (g : GL (Fin n) K) :
    twistHom p (n + 1) r (glStab K n g) = glStab K n (twistHom p n r g) := by
  ext : 1
  change ((glStab K n g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K).map
      (iterateFrobenius K p r) = blk (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
      (iterateFrobenius K p r))
  rw [glStab_coe]
  exact blk_map _ (map_zero _) (map_one _) _

theorem glTwistF_glStab (n r : ℕ) (g : GL (Fin n) K) :
    glTwistF (F := F) p (n + 1) r (glStab K n g) = blk (glTwistF (F := F) p n r g) := by
  simp only [glTwistF, MonoidHom.coe_comp, Function.comp_apply, twistHom_glStab, glToF_glStab]

variable (F) in
/-- `X ↦ E X Eᵀ` on `V ⊗ V ≅ Mat(n, F)`: the tensor square of the coordinate inclusion. -/
def padSq (n : ℕ) : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin (n + 1)) (Fin (n + 1)) F where
  toFun X := padE F n * X * (padE F n)ᵀ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

variable (F) in
/-- `X ↦ Eᵀ X E` on `V ⊗ V ≅ Mat(n + 1, F)`: the tensor square of the coordinate retraction
`K^{n+1} → K^n` killing the last coordinate. -/
def truncSq (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) F →ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun X := (padE F n)ᵀ * X * padE F n
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

theorem padSq_antiSub (n : ℕ) :
    antiSub (F := F) n ≤ (antiSub (F := F) (n + 1)).comap (padSq F n) := by
  rintro _ ⟨Y, rfl⟩
  refine ⟨padSq F n Y, ?_⟩
  simp [padSq, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

theorem truncSq_antiSub (n : ℕ) :
    antiSub (F := F) (n + 1) ≤ (antiSub (F := F) n).comap (truncSq F n) := by
  rintro _ ⟨Y, rfl⟩
  refine ⟨truncSq F n Y, ?_⟩
  simp [truncSq, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

variable (F) in
/-- The transition map `Sym²(V_n) → Sym²(V_{n+1})` induced by the coordinate inclusion. -/
noncomputable def symSqPad (n : ℕ) :
    (Matrix (Fin n) (Fin n) F ⧸ antiSub (F := F) n) →ₗ[F]
      (Matrix (Fin (n + 1)) (Fin (n + 1)) F ⧸ antiSub (F := F) (n + 1)) :=
  Submodule.mapQ _ _ (padSq F n) (padSq_antiSub n)

variable (F) in
/-- The map `Sym²(V_{n+1}) → Sym²(V_n)` induced by the coordinate retraction; its transpose is the
transition map of the dual symmetric square (extension by zero). -/
noncomputable def symSqTrunc (n : ℕ) :
    (Matrix (Fin (n + 1)) (Fin (n + 1)) F ⧸ antiSub (F := F) (n + 1)) →ₗ[F]
      (Matrix (Fin n) (Fin n) F ⧸ antiSub (F := F) n) :=
  Submodule.mapQ _ _ (truncSq F n) (truncSq_antiSub n)

theorem symSqPad_comm (n r : ℕ) (g : GL (Fin n) K) :
    symSqPad F n ∘ₗ symSqRep (K := K) (F := F) p n r g =
      symSqRep (K := K) (F := F) p (n + 1) r (glStab K n g) ∘ₗ symSqPad F n := by
  apply Submodule.linearMap_qext
  refine LinearMap.ext fun X => ?_
  change Submodule.Quotient.mk (padE F n * (glTwistF (F := F) p n r g * X *
      (glTwistF (F := F) p n r g)ᵀ) * (padE F n)ᵀ) = Submodule.Quotient.mk
      (glTwistF (F := F) p (n + 1) r (glStab K n g) * (padE F n * X * (padE F n)ᵀ) *
        (glTwistF (F := F) p (n + 1) r (glStab K n g))ᵀ)
  rw [glTwistF_glStab, blk_transpose]
  congr 1
  set T := glTwistF (F := F) p n r g
  calc padE F n * (T * X * Tᵀ) * (padE F n)ᵀ = (padE F n * T) * X * (Tᵀ * (padE F n)ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = (blk T * padE F n) * X * ((padE F n)ᵀ * blk Tᵀ) := by
        rw [blk_mul_padE, padE_transpose_mul_blk]
    _ = blk T * (padE F n * X * (padE F n)ᵀ) * blk Tᵀ := by simp only [Matrix.mul_assoc]

theorem symSqTrunc_comm (n r : ℕ) (g : GL (Fin n) K) :
    symSqTrunc F n ∘ₗ symSqRep (K := K) (F := F) p (n + 1) r (glStab K n g) =
      symSqRep (K := K) (F := F) p n r g ∘ₗ symSqTrunc F n := by
  apply Submodule.linearMap_qext
  refine LinearMap.ext fun X => ?_
  change Submodule.Quotient.mk ((padE F n)ᵀ * (glTwistF (F := F) p (n + 1) r (glStab K n g) * X *
      (glTwistF (F := F) p (n + 1) r (glStab K n g))ᵀ) * padE F n) = Submodule.Quotient.mk
      (glTwistF (F := F) p n r g * ((padE F n)ᵀ * X * padE F n) * (glTwistF (F := F) p n r g)ᵀ)
  rw [glTwistF_glStab, blk_transpose]
  congr 1
  set T := glTwistF (F := F) p n r g
  calc (padE F n)ᵀ * (blk T * X * blk Tᵀ) * padE F n
        = ((padE F n)ᵀ * blk T) * X * (blk Tᵀ * padE F n) := by simp only [Matrix.mul_assoc]
    _ = (T * (padE F n)ᵀ) * X * (padE F n * Tᵀ) := by
        rw [blk_mul_padE, padE_transpose_mul_blk]
    _ = T * ((padE F n)ᵀ * X * padE F n) * Tᵀ := by simp only [Matrix.mul_assoc]

/-- The transition map of the symmetric-square coefficient system, as an `SL_n(K)`-equivariant
map (`family:determinant-transfer`). -/
noncomputable def symSqStab (n r : ℕ) :
    Representation.IntertwiningMap ((symSqRep (K := K) (F := F) p n r).comp (slG K n).subtype)
      (((symSqRep (K := K) (F := F) p (n + 1) r).comp (slG K (n + 1)).subtype).comp
        (slStab K n)) where
  toLinearMap := symSqPad F n
  isIntertwining' g := symSqPad_comm p n r (g : GL (Fin n) K)

/-- The transition map of the dual symmetric-square coefficient system (extension by zero, the
transpose of `symSqTrunc`), as an `SL_n(K)`-equivariant map (`family:determinant-transfer`). -/
noncomputable def symSqDualStab (n r : ℕ) :
    Representation.IntertwiningMap
      ((symSqRep (K := K) (F := F) p n r).dual.comp (slG K n).subtype)
      (((symSqRep (K := K) (F := F) p (n + 1) r).dual.comp (slG K (n + 1)).subtype).comp
        (slStab K n)) where
  toLinearMap := (symSqTrunc F n).dualMap
  isIntertwining' g := by
    refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    have h := congrArg (fun f => φ (f x))
      (symSqTrunc_comm (K := K) (F := F) p n r ((g : GL (Fin n) K)⁻¹))
    simp only [LinearMap.coe_comp, Function.comp_apply] at h
    simp only [LinearMap.coe_comp, Function.comp_apply, MonoidHom.coe_comp, Subgroup.coe_subtype,
      Representation.dual_apply, LinearMap.dualMap_apply, Module.Dual.transpose_apply]
    rw [← h, map_inv]
    rfl

end SymSqStab

/-! ## The axiom -/

section Axiom

variable {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime]
  [CharP K p] [CharP F p]

/-- **[PutmanTwisted, Thm 12.1 with Example 9.2]**, derived form (`family:general-linear-cohomology-intertwining-maps`), the only
consequence the manuscript draws from it.

Let `K` be a finite field of characteristic `p`, `F ⊇ K` a field, `e ≥ 1`, `i ≥ 0` and
`n ≥ 2i + 2e + 2`. The stabilization map
`H_i(SL_n(K), M(K^n)) → H_i(SL_{n+1}(K), M(K^{n+1}))`, induced by `g ↦ diag(g, 1)` and the
transition map `M(K^n) → M(K^{n+1})`, is injective for each of the following coefficient systems `M`
(as `F`-vector spaces):

1. a finite direct sum `Z` of tensor products, each of between `1` and `e` factors, every factor
   being the natural module `F ⊗_K K^n`, its dual, or a Frobenius twist of either
   (`glTensorRep`, transition `glTensorStab`);
2. if `e ≥ 2`: the symmetric square `Sym²(V^{[r]})` (`symSqStab`) and its dual (`symSqDualStab`).

*Why this is inside the source.* Putman's Thm 12.1: for a ring `R` satisfying `(SR_r)`, a subgroup
`𝒦 ⊆ K₁(R)`, a commutative ring `𝕜` and a `VIC(R)`-module `M` over `𝕜` polynomial of degree `d`
starting at `m ≥ 0`, the map `H_k(GL_n^𝒦(R); M(R^n)) → H_k(GL_{n+1}^𝒦(R); M(R^{n+1}))` is an
isomorphism for `n ≥ 2k + max(2d + r - 1, m, r) + 1`. Here `R = K` is a field, so `(SR_2)` holds
(§1.8); `𝒦 = ker(K₁(K) → K^×)` gives `GL_n^𝒦(K) = SL_n(K)` (Example 9.2); `𝕜 = F`. With
`d ≤ e`, `m = 0`, `r = 2` the bound is `n ≥ 2k + 2e + 2` (as `2e + 1 ≥ 2`), and the isomorphism is
in particular injective. Only injectivity is asserted, as in `family:determinant-transfer`.

*Trusted derivation (`family:determinant-transfer`, not Putman's).* That each coefficient system above is
polynomial of degree at most `e` starting at `0` is the manuscript's claim: a tensor product of `j`
natural, dual or twisted factors has degree `j`, a direct sum has the maximum degree of its
summands, and `Sym²(F^n ⊕ F) = Sym²(F^n) ⊕ F^n ⊕ F` gives degree `2` for `Sym²` and its dual.
Putman proves the pattern only in special cases (Example 1.14: `A ↦ A ⊗_R V`, which covers a twisted
natural module through the ring map `K → End_F(F)`, `t ↦ t^{p^a}`; Example 1.15: the dual over `ℤ`;
Example 1.18: a tensor power `M^{⊗d}` of one such module); the general claims follow from his
Definition 1.17 by the same argument.

*Not stated as in the source:* Putman's theorem quantifies over polynomial `VIC(R)`-modules and
the groups `GL_n^𝒦(R)` defined through `K₁(R)`; Lean has neither, so the axiom fixes the concrete
coefficient systems and `SL_n(K)`.

*What is not in the axiom.* The manuscript's further steps (`family:determinant-transfer`: conjugation by
`diag(g, det g⁻¹)`, duality between homology and cohomology, and `family:normal-restriction`) are
its own reasoning and are proved in Lean for `family_determinant_transfer`
(`GroupIso/Classical/Comparison.lean`, with the steps in `GroupIso/Classical/StabConj.lean` and
`GroupIso/Classical/GroupCohom.lean`).

*Note for using this axiom.* It is stated in homology (`groupHomology`), as in the source, while
`family_determinant_transfer` is stated in `groupCohomology`. Deriving the latter needs:
(a) the duality `H^i(G, M^*) ≅ H_i(G, M)^*` over a field for finite-dimensional `M` (not in
Mathlib); (b) an equivariant identification of `(glTensorRep p n Z).dual` with `glTensorRep` of the
shape with every dual flag flipped, compatible with the transition maps (for `Sym²` the axiom
already provides both `symSqRep` and its dual); (c) the equivariance `h ∘ j = j ∘ g` of the
transition map `j` for `g ∈ GL(n, K)` and `h = diag(g, det g⁻¹) ∈ SL_{n+1}(K)` (the lemmas
`blk_mul_padE`, `factorMat_blk` and `shapeMat_blk_pad` here treat `diag(X, 1)`, invertible `X`).
In the Lean derivation (a) is `conjCoh_dual_eq_id` (GroupCohom.lean); (b) is
`glTensorRep_flip_dual` (StabConj.lean), and since the axiom is applied to the flipped shape
directly, no compatibility with the transition maps is needed; (c) is `glTensorStab_comm`,
`symSqPad_comm_blkc`, `symSqDualStab_comm` and `slStab_conj` (StabConj.lean). -/
axiom putman23_sl_stabilization_injective (n e i : ℕ) (he : 1 ≤ e) (hn : 2 * i + 2 * e + 2 ≤ n) :
    (∀ Z : TensorShape, (∀ c ∈ Z, 1 ≤ c.length ∧ c.length ≤ e) →
      Function.Injective (groupHomology.map (A := Rep.of (slTensorRep (K := K) (F := F) p n Z))
        (B := Rep.of (slTensorRep (K := K) (F := F) p (n + 1) Z)) (slStab K n)
        (Rep.ofHom (glTensorStab p n Z)) i).hom) ∧
    (2 ≤ e → ∀ r : ℕ,
      Function.Injective (groupHomology.map
        (A := Rep.of ((symSqRep (K := K) (F := F) p n r).comp (slG K n).subtype))
        (B := Rep.of ((symSqRep (K := K) (F := F) p (n + 1) r).comp (slG K (n + 1)).subtype))
        (slStab K n) (Rep.ofHom (symSqStab p n r)) i).hom ∧
      Function.Injective (groupHomology.map
        (A := Rep.of ((symSqRep (K := K) (F := F) p n r).dual.comp (slG K n).subtype))
        (B := Rep.of ((symSqRep (K := K) (F := F) p (n + 1) r).dual.comp (slG K (n + 1)).subtype))
        (slStab K n) (Rep.ofHom (symSqDualStab p n r)) i).hom)

end Axiom

end GroupIso.Cited
