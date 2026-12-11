import GroupIso.Classical.W6CubH1.SUOddPar
import GroupIso.Classical.W6CubH1.OddCore

/-!
# The odd unitary parabolic acting on the factors (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`), namespace
`GroupIso.W6CubH1`: block computations in the coordinates `(E ⊕ E^{\bar *}) ⊕ K t`:

* `ioE`, `ioD`: the identifications `K^{(m ⊕ m) ⊕ 1} ≅ K^m × K × K^m` ordering the blocks as
  `(E, t, E^{\bar *})` (natural factors) or `(E^{\bar *}, t, E)` (dual factors);
* `ioE_B3`, `ioD_B3`: a nine-block matrix in these coordinates;
* `B3_map`, `B3_transpose`: Frobenius twists and transposes of nine-block matrices.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical GroupIso.W4AdjR Matrix

variable {K : Type} [Field K] {m : ℕ}

/-- `K^{(m ⊕ m) ⊕ 1} ≅ K^m × K × K^m`, blocks `(E, t, E^{\bar *})`. -/
noncomputable def ioE : (Io m → K) ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)) where
  toFun y := (fun i => y (Sum.inl (Sum.inl i)), (y (Sum.inr 0), fun j => y (Sum.inl (Sum.inr j))))
  invFun x := Sum.elim (Sum.elim x.1 x.2.2) (fun _ => x.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by
    funext c
    rcases c with (i | j) | t
    · rfl
    · rfl
    · rw [Fin.fin_one_eq_zero t]; rfl
  right_inv _ := rfl

/-- `K^{(m ⊕ m) ⊕ 1} ≅ K^m × K × K^m`, blocks `(E^{\bar *}, t, E)`. -/
noncomputable def ioD : (Io m → K) ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)) where
  toFun y := (fun j => y (Sum.inl (Sum.inr j)), (y (Sum.inr 0), fun i => y (Sum.inl (Sum.inl i))))
  invFun x := Sum.elim (Sum.elim x.2.2 x.1) (fun _ => x.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by
    funext c
    rcases c with (i | j) | t
    · rfl
    · rfl
    · rw [Fin.fin_one_eq_zero t]; rfl
  right_inv _ := rfl

@[simp] theorem ioE_apply (y : Io m → K) : ioE y =
    (fun i => y (Sum.inl (Sum.inl i)), (y (Sum.inr 0), fun j => y (Sum.inl (Sum.inr j)))) := rfl
@[simp] theorem ioE_symm_apply (x : (Fin m → K) × (K × (Fin m → K))) :
    (ioE.symm x : Io m → K) = Sum.elim (Sum.elim x.1 x.2.2) (fun _ => x.2.1) := rfl
@[simp] theorem ioD_apply (y : Io m → K) : ioD y =
    (fun j => y (Sum.inl (Sum.inr j)), (y (Sum.inr 0), fun i => y (Sum.inl (Sum.inl i)))) := rfl
@[simp] theorem ioD_symm_apply (x : (Fin m → K) × (K × (Fin m → K))) :
    (ioD.symm x : Io m → K) = Sum.elim (Sum.elim x.2.2 x.1) (fun _ => x.2.1) := rfl

/-- A column vector `Fin m → K` of a matrix with one column. -/
abbrev colv (X : Matrix (Fin m) (Fin 1) K) : Fin m → K := fun i => X i 0
/-- A row vector of a matrix with one row. -/
abbrev rowv (X : Matrix (Fin 1) (Fin m) K) : Fin m → K := fun j => X 0 j

theorem ioE_B3 (a b c d : Matrix (Fin m) (Fin m) K) (e f : Matrix (Fin m) (Fin 1) K)
    (g h : Matrix (Fin 1) (Fin m) K) (k : Matrix (Fin 1) (Fin 1) K)
    (x : (Fin m → K) × (K × (Fin m → K))) :
    ioE (B3 a b c d e f g h k *ᵥ ioE.symm x) =
      (a *ᵥ x.1 + b *ᵥ x.2.2 + x.2.1 • colv e,
        (rowv g ⬝ᵥ x.1 + rowv h ⬝ᵥ x.2.2 + k 0 0 * x.2.1,
          c *ᵥ x.1 + d *ᵥ x.2.2 + x.2.1 • colv f)) := by
  obtain ⟨x, τ, z⟩ := x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp [B3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
  · simp [B3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
  · funext i
    simp [B3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]

theorem ioD_B3 (a b c d : Matrix (Fin m) (Fin m) K) (e f : Matrix (Fin m) (Fin 1) K)
    (g h : Matrix (Fin 1) (Fin m) K) (k : Matrix (Fin 1) (Fin 1) K)
    (x : (Fin m → K) × (K × (Fin m → K))) :
    ioD (B3 a b c d e f g h k *ᵥ ioD.symm x) =
      (d *ᵥ x.1 + c *ᵥ x.2.2 + x.2.1 • colv f,
        (rowv h ⬝ᵥ x.1 + rowv g ⬝ᵥ x.2.2 + k 0 0 * x.2.1,
          b *ᵥ x.1 + a *ᵥ x.2.2 + x.2.1 • colv e)) := by
  obtain ⟨x, τ, z⟩ := x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp [B3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
    ring
  · simp [B3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
    ring
  · funext i
    simp [B3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
    ring

theorem B3_map (φ : K →+* K) (a b c d : Matrix (Fin m) (Fin m) K) (e f : Matrix (Fin m) (Fin 1) K)
    (g h : Matrix (Fin 1) (Fin m) K) (k : Matrix (Fin 1) (Fin 1) K) :
    (B3 a b c d e f g h k).map φ =
      B3 (a.map φ) (b.map φ) (c.map φ) (d.map φ) (e.map φ) (f.map φ) (g.map φ) (h.map φ)
        (k.map φ) := by
  simp only [B3, fromBlocks_map, fromRows_map, fromCols_map]

omit [Field K] in
theorem B3_transpose (a b c d : Matrix (Fin m) (Fin m) K) (e f : Matrix (Fin m) (Fin 1) K)
    (g h : Matrix (Fin 1) (Fin m) K) (k : Matrix (Fin 1) (Fin 1) K) :
    (B3 a b c d e f g h k)ᵀ = B3 aᵀ cᵀ bᵀ dᵀ gᵀ hᵀ eᵀ fᵀ kᵀ := by
  simp only [B3, fromBlocks_transpose, transpose_fromRows, transpose_fromCols]

end GroupIso.W6CubH1
