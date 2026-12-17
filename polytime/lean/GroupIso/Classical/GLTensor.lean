import GroupIso.Classical.Basic
import GroupIso.Prelim.TensorModule

/-!
# Tensor modules of finite general linear groups

Definitions shared by Appendix C.2 (`family:finite-field-tools`) and by the cited axioms on the cohomology
of finite general linear groups (`Cited/Structural/FFSS99.lean`,
`Cited/Structural/PutmanTwisted.lean`). They were moved here unchanged from `Comparison.lean`, so
that those axioms can import them without importing a module that consumes them.

* `glTensorRep p n Z`: the tensor module of shape `Z` over `F ⊗_K K^n` (natural modules, duals and
  Frobenius twists) as a representation of `GL(n, K)` (`family:determinant-transfer`).
* `symSqRep p n r`: the symmetric square `Sym²(V^{[r]})` (`family:determinant-transfer`).
-/

namespace GroupIso.Classical

open Matrix

section TensorReps

variable (p : ℕ) [Fact p.Prime] {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The natural matrices of `GL(n, K)` over a field `F ⊇ K`. -/
noncomputable def glToF (n : ℕ) : GL (Fin n) K →* Matrix (Fin n) (Fin n) F :=
  (RingHom.mapMatrix (algebraMap K F)).toMonoidHom.comp (Units.coeHom _)

/-- The tensor module of shape `Z` over `F ⊗_K K^n` (every factor is the natural module, its dual
or a Frobenius twist), as a representation of `GL(n, K)` (`family:determinant-transfer`). -/
noncomputable def glTensorRep [CharP F p] (n : ℕ) (Z : TensorShape) :
    Representation F (GL (Fin n) K) (Fin (shapeDim (fun _ => n) Z) → F) :=
  (Matrix.toLinAlgEquiv' (R := F)).toMonoidHom.comp
    (tensorRep (p := p) (d := fun _ => n) (fun _ => glToF n) Z)

variable [CharP K p]

/-- The twisted natural matrices `g ↦ (g^{[r]})` over `F`. -/
noncomputable def glTwistF (n r : ℕ) : GL (Fin n) K →* Matrix (Fin n) (Fin n) F :=
  (glToF n).comp (twistHom p n r)

/-- The tensor square `V^{[r]} ⊗ V^{[r]} ≅ Mat(n, F)`, `X ↦ M X Mᵀ`. -/
noncomputable def sqRepF (n r : ℕ) : Representation F (GL (Fin n) K) (Matrix (Fin n) (Fin n) F) where
  toFun g :=
    { toFun := fun X => glTwistF p n r g * X * (glTwistF p n r g)ᵀ
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  map_one' := by ext X : 1; simp
  map_mul' g h := by ext X : 1; simp [Matrix.mul_assoc, Matrix.transpose_mul]

/-- The antisymmetric tensors `{Y - Yᵀ}`, the kernel of `T → Sym²`. -/
def antiSub (n : ℕ) : Submodule F (Matrix (Fin n) (Fin n) F) :=
  LinearMap.range ((LinearMap.id : Matrix (Fin n) (Fin n) F →ₗ[F] _) - (Matrix.transposeLinearEquiv
    (Fin n) (Fin n) F F).toLinearMap)

theorem antiSub_invariant (n r : ℕ) (g : GL (Fin n) K) :
    antiSub (F := F) n ≤ (antiSub n).comap (sqRepF (K := K) p n r g) := by
  rintro _ ⟨Y, rfl⟩
  refine ⟨glTwistF p n r g * Y * (glTwistF p n r g)ᵀ, ?_⟩
  simp [sqRepF, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- The symmetric square `Sym²(V^{[r]}) = T / ⟨v ⊗ w - w ⊗ v⟩` (`family:determinant-transfer`). -/
noncomputable def symSqRep (n r : ℕ) :
    Representation F (GL (Fin n) K) (Matrix (Fin n) (Fin n) F ⧸ antiSub (F := F) n) :=
  Representation.quotient (sqRepF (K := K) (F := F) p n r) (antiSub (F := F) n)
    (fun g => antiSub_invariant (K := K) (F := F) p n r g)

end TensorReps

end GroupIso.Classical
