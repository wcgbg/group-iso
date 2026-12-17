import GroupIso.MTC.Deg1
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin

/-!
# Block-diagonal matrices on concatenated coordinates

Supporting linear algebra for Step C5 of the classical solver (`transport:two-reductions-before-solving-matrices`, `prop:deg2-classical`): the degree-one presentation `ker π ≅ ⊕_λ U_λ ⊗ F_p^{m_λ}` is written in
coordinates in which every copy `U_λ ⊗ e_k` is a block of consecutive coordinates, so that the
action is block diagonal and the prefixes ending at the copies form an invariant flag with
factors of dimension `dim U_λ` (`family:embedding-projection-construction`).

* `bτ n hD`: the coordinate `Σ_{i < e} n_i + j` of the local coordinate `j` of block `e`, as an
  equivalence `(Σ e, Fin (n e)) ≃ Fin D`; `boff n e = Σ_{i < e} n_i`.
* `bdiag n hD B`: the block-diagonal matrix with blocks `B e`, multiplicative (`bdiag_mul`), with
  its action on vectors (`bdiag_mulVec`).
* `bdiag_kron_Zsub`: when every block is `1_{m_e} ⊗ C_e` (the copies of a module), the prefix
  subspaces ending at the copies are invariant.
-/

namespace GroupIso.Deg2.Cl

open Matrix GroupIso.MTC

section Blocks

variable {R : Type*} [CommRing R] {K : ℕ} (n : Fin K → ℕ) {D : ℕ} (hD : ∑ e, n e = D)

/-- The block sizes extended by zero to `ℕ`. -/
def nn (i : ℕ) : ℕ := if h : i < K then n ⟨i, h⟩ else 0

/-- The offset `Σ_{i < e} n_i` of the block `e`. -/
def boff (e : ℕ) : ℕ := ∑ i ∈ Finset.range e, nn n i

/-- The concatenated coordinates. -/
def bτ : ((e : Fin K) × Fin (n e)) ≃ Fin D := finSigmaFinEquiv.trans (finCongr hD)

theorem boff_eq (e : Fin K) : ∑ i : Fin e, n (Fin.castLE e.2.le i) = boff n e := by
  rw [boff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nn, dite_eq_left (by omega)]
  rfl

theorem bτ_val (a : (e : Fin K) × Fin (n e)) : (bτ n hD a : ℕ) = boff n a.1 + a.2 := by
  rw [bτ, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, boff_eq]

theorem boff_succ (e : Fin K) : boff n (e + 1) = boff n e + n e := by
  rw [boff, Finset.sum_range_succ, nn, dite_eq_left e.2]
  rfl

theorem boff_mono {a b : ℕ} (h : a ≤ b) : boff n a ≤ boff n b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- Blocks are disjoint and ordered: block `e` ends before block `e'` starts when `e < e'`. -/
theorem boff_add_le {e e' : Fin K} (h : e < e') : boff n e + n e ≤ boff n e' := by
  rw [← boff_succ]
  exact boff_mono n (by omega)

/-- The block-diagonal matrix with the blocks `B e`, on the concatenated coordinates. -/
def bdiag (B : ∀ e, Matrix (Fin (n e)) (Fin (n e)) R) : Matrix (Fin D) (Fin D) R :=
  reindex (bτ n hD) (bτ n hD) (blockDiagonal' B)

theorem bdiag_apply (B : ∀ e, Matrix (Fin (n e)) (Fin (n e)) R)
    (a b : (e : Fin K) × Fin (n e)) :
    bdiag n hD B (bτ n hD a) (bτ n hD b) = blockDiagonal' B a b := by
  simp [bdiag]

theorem bdiag_mul (B C : ∀ e, Matrix (Fin (n e)) (Fin (n e)) R) :
    bdiag n hD (fun e => B e * C e) = bdiag n hD B * bdiag n hD C := by
  rw [bdiag, bdiag, bdiag, blockDiagonal'_mul, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv]

theorem bdiag_one : bdiag n hD (fun e => (1 : Matrix (Fin (n e)) (Fin (n e)) R)) = 1 := by
  rw [bdiag]
  have : (blockDiagonal' fun e => (1 : Matrix (Fin (n e)) (Fin (n e)) R)) = 1 := blockDiagonal'_one
  rw [this, reindex_apply, submatrix_one_equiv]

/-- Sums over the concatenated coordinates, block by block. -/
theorem sum_bτ {M : Type*} [AddCommMonoid M] (f : Fin D → M) :
    ∑ r, f r = ∑ e, ∑ j, f (bτ n hD ⟨e, j⟩) := by
  rw [← Equiv.sum_comp (bτ n hD), Fintype.sum_sigma]

/-- The local coordinates of a vector in the block `e`. -/
def blk (z : Fin D → R) (e : Fin K) : Fin (n e) → R := fun j => z (bτ n hD ⟨e, j⟩)

/-- A block-diagonal matrix acts block by block. -/
theorem bdiag_mulVec (B : ∀ e, Matrix (Fin (n e)) (Fin (n e)) R) (z : Fin D → R) (e : Fin K) :
    blk n hD (bdiag n hD B *ᵥ z) e = B e *ᵥ blk n hD z e := by
  funext j
  simp only [blk, mulVec, dotProduct]
  rw [sum_bτ n hD, Finset.sum_eq_single e]
  · refine Finset.sum_congr rfl fun j' _ => ?_
    rw [bdiag_apply, blockDiagonal'_apply_eq]
  · intro e' _ he'
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [bdiag_apply, blockDiagonal'_apply_ne _ _ _ (Ne.symm he'), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Copies of a module -/

variable {mu ud : Fin K → ℕ} (hn : ∀ e, n e = mu e * ud e)

/-- The block `1_{m_e} ⊗ C_e`, cast to the size `n e`. -/
def copyBlk (C : ∀ e, Matrix (Fin (ud e)) (Fin (ud e)) R) (e : Fin K) :
    Matrix (Fin (n e)) (Fin (n e)) R :=
  reindex (finCongr (hn e).symm) (finCongr (hn e).symm)
    (kron (1 : Matrix (Fin (mu e)) (Fin (mu e)) R) (C e))

theorem copyBlk_mul (C C' : ∀ e, Matrix (Fin (ud e)) (Fin (ud e)) R) (e : Fin K) :
    copyBlk n hn (fun e => C e * C' e) e = copyBlk n hn C e * copyBlk n hn C' e := by
  rw [copyBlk, copyBlk, copyBlk, ← Matrix.mul_one (1 : Matrix (Fin (mu e)) (Fin (mu e)) R),
    kron_mul, Matrix.mul_one, reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv]

theorem copyBlk_one (e : Fin K) :
    copyBlk n hn (fun e => (1 : Matrix (Fin (ud e)) (Fin (ud e)) R)) e = 1 := by
  rw [copyBlk, kron_one, reindex_apply, submatrix_one_equiv]

/-- The entries of `1 ⊗ C` vanish between distinct copies. -/
theorem copyBlk_apply_ne (C : ∀ e, Matrix (Fin (ud e)) (Fin (ud e)) R) (e : Fin K)
    (j j' : Fin (n e)) (h : (j : ℕ) / ud e ≠ (j' : ℕ) / ud e) : copyBlk n hn C e j j' = 0 := by
  simp only [copyBlk, kron, reindex_apply, submatrix_apply,
    kroneckerMap_apply, finProdFinEquiv_symm_apply, Matrix.one_apply]
  rw [ite_eq_right, zero_mul]
  intro h'
  exact h (by simpa [Fin.ext_iff, Fin.divNat] using h')

/-- The entries of `1 ⊗ C`. -/
theorem copyBlk_apply (C : ∀ e, Matrix (Fin (ud e)) (Fin (ud e)) R) (e : Fin K)
    (j j' : Fin (n e)) (u u' : Fin (ud e)) (hu : (u : ℕ) = j % ud e)
    (hu' : (u' : ℕ) = j' % ud e) :
    copyBlk n hn C e j j' = if (j : ℕ) / ud e = (j' : ℕ) / ud e then C e u u' else 0 := by
  simp only [copyBlk, kron, reindex_apply, submatrix_apply,
    kroneckerMap_apply, finProdFinEquiv_symm_apply, Matrix.one_apply]
  have e1 : Fin.modNat ((finCongr (hn e).symm).symm j) = u := Fin.ext (by simp [Fin.modNat, hu])
  have e2 : Fin.modNat ((finCongr (hn e).symm).symm j') = u' :=
    Fin.ext (by simp [Fin.modNat, hu'])
  rw [e1, e2]
  by_cases h : (j : ℕ) / ud e = (j' : ℕ) / ud e
  · rw [ite_eq_left (Fin.ext (by simpa [Fin.divNat] using h)), ite_eq_left h, one_mul]
  · rw [ite_eq_right (fun h' => h (by simpa [Fin.ext_iff, Fin.divNat] using h')),
      ite_eq_right h, zero_mul]

/-- The swap `k ud + u ↦ k + m u` from the copy-major to the factor-major coordinates of
`F^{m} ⊗ U ≅ U ⊗ F^{m}`. -/
def swapIdx (e : Fin K) : Fin (n e) ≃ Fin (ud e * mu e) :=
  (finCongr (hn e)).trans (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv))

theorem swapIdx_val (e : Fin K) (j : Fin (n e)) :
    (swapIdx n hn e j : ℕ) = (j : ℕ) / ud e + mu e * ((j : ℕ) % ud e) := by
  simp [swapIdx, Fin.divNat, Fin.modNat, finProdFinEquiv]

/-- `1 ⊗ C` in the copy-major coordinates is `C ⊗ 1` in the factor-major coordinates. -/
theorem copyBlk_swap (C : ∀ e, Matrix (Fin (ud e)) (Fin (ud e)) R) (e : Fin K)
    (j j' : Fin (n e)) :
    copyBlk n hn C e j j' =
      kron (C e) (1 : Matrix (Fin (mu e)) (Fin (mu e)) R) (swapIdx n hn e j) (swapIdx n hn e j') := by
  simp only [copyBlk, kron, reindex_apply, submatrix_apply, kroneckerMap_apply, swapIdx,
    Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.fst_swap]
  exact mul_comm _ _

/-- **The flag of the copies is invariant**: the prefix ending at the `k`-th copy of block `e`
is invariant under a block-diagonal matrix whose blocks are `1 ⊗ C_e`. -/
theorem bdiag_copy_Zsub (C : ∀ e, Matrix (Fin (ud e)) (Fin (ud e)) R) (e₀ : Fin K) {k₀ : ℕ}
    (hk : k₀ ≤ mu e₀) :
    ∀ r c : Fin D, (c : ℕ) < boff n e₀ + k₀ * ud e₀ → boff n e₀ + k₀ * ud e₀ ≤ r →
      bdiag n hD (copyBlk n hn C) r c = 0 := by
  intro r c hc hr
  obtain ⟨⟨e, j⟩, rfl⟩ := (bτ n hD).surjective r
  obtain ⟨⟨e', j'⟩, rfl⟩ := (bτ n hD).surjective c
  rw [bτ_val] at hc hr
  simp only at hc hr
  rw [bdiag_apply]
  by_cases he : e = e'
  · subst he
    rw [blockDiagonal'_apply_eq]
    have hk' : k₀ * ud e₀ ≤ n e₀ := by rw [hn]; exact Nat.mul_le_mul_right _ hk
    have hj := j.2
    have hj' := j'.2
    rcases lt_trichotomy e e₀ with h | h | h
    · have := boff_add_le n h
      generalize k₀ * ud e₀ = t at *
      omega
    · subst h
      apply copyBlk_apply_ne
      have hpos : 0 < ud e := Nat.pos_of_ne_zero fun h0 => by
        have h2 := hn e; rw [h0, mul_zero] at h2; omega
      have h1 : (j' : ℕ) / ud e < k₀ := Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; omega)
      have h2 : k₀ ≤ (j : ℕ) / ud e := (Nat.le_div_iff_mul_le hpos).2 (by omega)
      omega
    · have := boff_add_le n h
      generalize k₀ * ud e₀ = t at *
      omega
  · exact blockDiagonal'_apply_ne _ _ _ he

end Blocks

end GroupIso.Deg2.Cl
