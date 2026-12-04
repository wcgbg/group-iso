import GroupIso.Classical.BinaryTools
import GroupIso.Classical.GLTensor
import GroupIso.Classical.Models
import GroupIso.Cited.Structural.SteinbergLectures
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Coordinate transport for `family:binary-acyclic`

The cited cohomology of finite general linear groups (`Cited.ffss99_gl_h1_short`) and
`family:finite-gl` are stated for the tensor modules `glTensorRep p n Z` of `GLTensor.lean`
(Kronecker coordinates on `K^{n·n}`) and for the symmetric squares `symSqRep`. The characteristic-two
lemmas use matrix coordinates `Mat(n, K)`, `X ↦ A X Bᵀ` (`Cited.matPairRep`), and the tensor
products `Representation.tprod`. This module transports first-cohomology vanishing between these
descriptions of the same modules (`family:binary-acyclic`, where the paper identifies them without
comment).

* `h1QuotZero_congr`, `h2QuotZero_congr`: the predicates depend only on the maps `ρ g`, not on the
  scalar ring (`Representation ℤ` against `Representation K`); proved.
* `h1QuotZero_comp_mulEquiv`: invariance under an isomorphism of the acting group; proved.
* `h1QuotZero_altSub_of_symSqRep`: `Sym² V = T/A` in characteristic 2 (`family:general-linear-symplectic-unitary-tensor-squares`); proved.
* `h1Zero_matPairRep_of_glTensorRep` and `h1Zero_tprod_of_matPairRep`: the Kronecker and the
  tensor-product coordinates of `V_A ⊗ V_B` (an equivariant linear isomorphism of coordinates);
  proved.
-/

namespace GroupIso.Classical

open Matrix
open scoped TensorProduct

section Congr

variable {k k' G W : Type*} [CommRing k] [CommRing k'] [Group G] [AddCommGroup W] [Module k W]
  [Module k' W]

/-- `H1QuotZero` depends only on the maps `ρ g`. -/
theorem h1QuotZero_congr (ρ : Representation k G W) (ρ' : Representation k' G W)
    (h : ∀ g x, ρ g x = ρ' g x) (N P : AddSubgroup W) :
    H1QuotZero ρ N P ↔ H1QuotZero ρ' N P := by
  simp only [H1QuotZero, h]

/-- `H2QuotZero` depends only on the maps `ρ g`. -/
theorem h2QuotZero_congr (ρ : Representation k G W) (ρ' : Representation k' G W)
    (h : ∀ g x, ρ g x = ρ' g x) (N P : AddSubgroup W) :
    H2QuotZero ρ N P ↔ H2QuotZero ρ' N P := by
  simp only [H2QuotZero, h]

/-- A representation viewed over `ℤ` (as an `F_p`-representation in characteristic `p`). -/
def toIntRep (ρ : Representation k G W) : Representation ℤ G W where
  toFun g := (ρ g).toAddMonoidHom.toIntLinearMap
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

@[simp] theorem toIntRep_apply (ρ : Representation k G W) (g : G) (x : W) :
    toIntRep ρ g x = ρ g x := rfl

/-- `H^1(G, N/P)` is invariant under an isomorphism of the acting group. -/
theorem h1QuotZero_comp_mulEquiv {G' : Type*} [Group G'] (ρ : Representation k G W) (e : G' ≃* G)
    {N P : AddSubgroup W} (h : H1QuotZero ρ N P) : H1QuotZero (ρ.comp e.toMonoidHom) N P := by
  intro c hcN hc
  obtain ⟨b, hbN, hb⟩ := h (fun g => c (e.symm g)) (fun g => hcN _) fun g h => by
    have := hc (e.symm g) (e.symm h)
    simpa [map_mul] using this
  refine ⟨b, hbN, fun g => ?_⟩
  have := hb (e g)
  simpa using this

end Congr

section Transport

variable {K : Type} [Field K] [CharP K 2] {n : ℕ} {D : Type*} [Group D]

omit [CharP K 2] in
/-- The factor matrix of `Factor ⟨0, d, a⟩` is the matrix of `twistDualHom p n a d`. -/
theorem twistDualHom_eq_factorMat (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ) (d : Bool)
    (h : GL (Fin n) K) :
    ((twistDualHom p n a d h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      factorMat p (fun _ => n) (fun _ => (h : Matrix (Fin n) (Fin n) K)) ⟨0, d, a⟩ := by
  have hmap : ((twistHom p n a h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (h : Matrix (Fin n) (Fin n) K).map (· ^ (p ^ a)) := by
    ext i j; simp [twistHom, iterateFrobenius_def]
  cases d
  · simpa [twistDualHom, factorMat] using hmap
  · simp only [twistDualHom, ↓reduceIte, factorMat, MonoidHom.coe_comp, Function.comp_apply]
    show (((twistHom p n a h)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = _
    rw [Matrix.coe_units_inv, hmap]

/-- The coordinates `Fin (n·(n·1) + 0) ≃ Fin n × Fin n` of a component of length two. -/
def pairIdx (n : ℕ) : Fin (n * (n * 1) + 0) ≃ Fin n × Fin n :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin n)) (finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin n) (Fin 1))))

omit [CharP K 2] in
/-- The Kronecker coordinates of `V_A ⊗ V_B` (`glTensorRep`, one component of length two) and
the matrix coordinates `X ↦ A X Bᵀ` (`Cited.matPairRep`) describe isomorphic modules, so
first-cohomology vanishing transfers: the coordinate isomorphism `pairIdx` intertwines the
component matrix `A ⊗ B` with `X ↦ A X Bᵀ`. -/
theorem h1Zero_matPairRep_of_glTensorRep {p : ℕ} [Fact p.Prime] [CharP K p]
    (ι : D →* GL (Fin n) K) (a b : ℕ) (d₁ d₂ : Bool)
    (h : H1Zero ((glTensorRep (K := K) (F := K) p n [[⟨0, d₁, a⟩, ⟨0, d₂, b⟩]]).comp ι)) :
    H1Zero (Cited.matPairRep ((twistDualHom p n a d₁).comp ι) ((twistDualHom p n b d₂).comp ι)) := by
  have hglToF : ∀ g : GL (Fin n) K, glToF (K := K) (F := K) n g = (g : Matrix (Fin n) (Fin n) K) := by
    intro g; ext i j; simp [glToF]
  -- the entries of the component matrix
  have hent : ∀ (g : D) (k l : Fin (n * (n * 1) + 0)),
      (tensorRep (p := p) (d := fun _ => n) (fun _ => glToF (K := K) (F := K) n)
        [[⟨0, d₁, a⟩, ⟨0, d₂, b⟩]] (ι g)) k l =
      ((twistDualHom p n a d₁ (ι g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
          (pairIdx n k).1 (pairIdx n l).1 *
        ((twistDualHom p n b d₂ (ι g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
          (pairIdx n k).2 (pairIdx n l).2 := by
    intro g k l
    rw [twistDualHom_eq_factorMat, twistDualHom_eq_factorMat]
    rw [show tensorRep (p := p) (d := fun _ => n) (fun _ => glToF (K := K) (F := K) n)
        [[⟨0, d₁, a⟩, ⟨0, d₂, b⟩]] (ι g) = shapeMat p (fun _ => n)
          (fun _ => glToF (K := K) (F := K) n (ι g)) [[⟨0, d₁, a⟩, ⟨0, d₂, b⟩]] from rfl]
    dsimp only [shapeMat, compMat, blockSum, kron]
    obtain ⟨k, rfl⟩ : ∃ k' : Fin (n * (n * 1)), Fin.castAdd 0 k' = k := ⟨k, rfl⟩
    obtain ⟨l, rfl⟩ : ∃ l' : Fin (n * (n * 1)), Fin.castAdd 0 l' = l := ⟨l, rfl⟩
    simp only [hglToF, Matrix.reindex_apply]
    erw [Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    have h1 : ∀ x y : Fin 1, (1 : Matrix (Fin 1) (Fin 1) K) x y = 1 := fun x y => by
      rw [Subsingleton.elim x y, Matrix.one_apply_eq]
    erw [h1, mul_one]
    rfl
  let e : (Fin (n * (n * 1) + 0) → K) ≃ₗ[K] Matrix (Fin n) (Fin n) K :=
    LinearEquiv.funCongrLeft K K (pairIdx n).symm ≪≫ₗ LinearEquiv.curry K K (Fin n) (Fin n)
  have he_apply : ∀ v i j, e v i j = v ((pairIdx n).symm (i, j)) := fun _ _ _ => rfl
  have key : ∀ (g : D) (v : Fin (n * (n * 1) + 0) → K),
      e ((glTensorRep (K := K) (F := K) p n [[⟨0, d₁, a⟩, ⟨0, d₂, b⟩]]).comp ι g v) =
        Cited.matPairRep ((twistDualHom p n a d₁).comp ι) ((twistDualHom p n b d₂).comp ι) g
          (e v) := by
    intro g v
    ext i j
    show e ((tensorRep (p := p) (d := fun _ => n) (fun _ => glToF (K := K) (F := K) n)
        [[⟨0, d₁, a⟩, ⟨0, d₂, b⟩]] (ι g)) *ᵥ v) i j = _
    rw [he_apply, Cited.matPairRep_apply]
    show ∑ x : Fin (n * (n * 1) + 0), (tensorRep (p := p) (d := fun _ => n)
        (fun _ => glToF (K := K) (F := K) n) [[⟨0, d₁, a⟩, ⟨0, d₂, b⟩]] (ι g))
          ((pairIdx n).symm (i, j)) x * v x = _
    rw [← (pairIdx n).symm.sum_comp]
    simp only [hent, Matrix.mul_apply, Matrix.transpose_apply, he_apply, MonoidHom.comp_apply]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  refine h1QuotZero_of_linearMap _ ((glTensorRep (K := K) (F := K) p n
      [[⟨0, d₁, a⟩, ⟨0, d₂, b⟩]]).comp ι) ⊤ ⊥ e.symm.toLinearMap.toAddMonoidHom
    (fun g X _ => ?_) (fun y => ⟨e y, AddSubgroup.mem_top _, e.symm_apply_apply y⟩)
    (fun x _ => by rw [AddSubgroup.mem_bot]; exact e.symm.map_eq_zero_iff)
    (fun _ _ _ => AddSubgroup.mem_top _) h
  show e.symm _ = _
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  refine ((key g (e.symm X)).trans ?_).symm
  rw [LinearEquiv.apply_symm_apply]

omit [CharP K 2] in
/-- The tensor product `V_A ⊗ V_B` (`Representation.tprod`) and its matrix coordinates
`X ↦ A X Bᵀ` are isomorphic through `v ⊗ w ↦ v wᵀ`, so first-cohomology vanishing transfers. -/
theorem h1Zero_tprod_of_matPairRep (A B : D →* GL (Fin n) K) (h : H1Zero (Cited.matPairRep A B)) :
    H1Zero (Representation.tprod (matRep A) (matRep B)) := by
  let e : (Fin n → K) ⊗[K] (Fin n → K) ≃ₗ[K] Matrix (Fin n) (Fin n) K :=
    TensorProduct.piScalarRight K K (Fin n → K) (Fin n) ≪≫ₗ
      Matrix.transposeLinearEquiv (Fin n) (Fin n) K K
  have he_tmul : ∀ v w : Fin n → K, e (v ⊗ₜ w) = Matrix.vecMulVec v w := by
    intro v w
    ext i j
    show TensorProduct.piScalarRight K K (Fin n → K) (Fin n) (v ⊗ₜ w) j i = v i * w j
    rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    show w j * v i = v i * w j
    exact mul_comm _ _
  have he : ∀ g x, e (Representation.tprod (matRep A) (matRep B) g x) =
      Cited.matPairRep A B g (e x) := by
    intro g x
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      show e ((matRep A g v) ⊗ₜ (matRep B g w)) = _
      rw [he_tmul, he_tmul]
      ext i j
      simp only [Cited.matPairRep_apply, matRep_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
  exact h1QuotZero_of_linearMap _ (Cited.matPairRep A B) ⊤ ⊥ e.toLinearMap.toAddMonoidHom
    (fun g x _ => he g x) (fun y => ⟨e.symm y, AddSubgroup.mem_top _, e.apply_symm_apply y⟩)
    (fun x _ => by rw [AddSubgroup.mem_bot]; exact e.map_eq_zero_iff)
    (fun _ _ _ => AddSubgroup.mem_top _) h

omit [CharP K 2] in
/-- The trivial twist is the identity. -/
theorem twistDualHom_zero_false (p : ℕ) [Fact p.Prime] [CharP K p] (g : GL (Fin n) K) :
    twistDualHom p n 0 false g = g := by
  ext i j
  simp [twistDualHom, twistHom]

/-- `Sym² V = T/A` in characteristic 2 (`family:general-linear-symplectic-unitary-tensor-squares`): `H^1` of the symmetric square
`symSqRep` (`T` modulo `{Y - Yᵀ}`) is `H^1(G, T/A)`. -/
theorem h1QuotZero_altSub_of_symSqRep (ι : D →* GL (Fin n) K)
    (h : H1Zero ((symSqRep (K := K) (F := K) 2 n 0).comp ι)) :
    H1QuotZero (Cited.matPairRep ι ι) ⊤ (altSub (K := K) (n := n)).toAddSubgroup := by
  have hsub : (antiSub (F := K) n : Set (Matrix (Fin n) (Fin n) K)) =
      ((altSub (K := K) (n := n)) : Set (Matrix (Fin n) (Fin n) K)) := by
    ext Y
    constructor
    · rintro ⟨Z, rfl⟩
      refine ⟨Z, ?_⟩
      show Z + Zᵀ = Z - Zᵀ
      ext i j
      simp [sub_eq_add_neg, CharTwo.neg_eq]
    · rintro ⟨Z, rfl⟩
      refine ⟨Z, ?_⟩
      show Z - Zᵀ = Z + Zᵀ
      ext i j
      simp [sub_eq_add_neg, CharTwo.neg_eq]
  have hglT : ∀ g : D, glTwistF (K := K) (F := K) 2 n 0 (ι g) = ((ι g : GL (Fin n) K) : Matrix _ _ K) := by
    intro g
    ext i j
    simp [glTwistF, glToF, twistHom]
  refine h1QuotZero_of_linearMap (Cited.matPairRep ι ι) ((symSqRep (K := K) (F := K) 2 n 0).comp ι)
    ⊤ (altSub (K := K) (n := n)).toAddSubgroup (antiSub (F := K) n).mkQ.toAddMonoidHom
    (fun g x _ => ?_) (fun y => ?_) (fun x _ => ?_) (fun _ _ _ => AddSubgroup.mem_top _) h
  · show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    simp only [Cited.matPairRep_apply]
    congr 1
    show _ = sqRepF (K := K) (F := K) 2 n 0 (ι g) x
    simp only [sqRepF, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hglT]
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨x, AddSubgroup.mem_top _, rfl⟩
  · show (antiSub (F := K) n).mkQ x = 0 ↔ x ∈ (altSub (K := K) (n := n))
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← SetLike.mem_coe, hsub]
    rfl

end Transport

end GroupIso.Classical
