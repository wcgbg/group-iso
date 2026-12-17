import GroupIso.ThreeTensor.Problem

/-!
# Transport modulo pairing insertions: block matrices on the augmented spaces

The coordinate form of the identities of the proof of `cubic:pairing-transport` (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`). The augmented space `X̃_i = X_i ⊕ B_i` has coordinates `Fin d_i ⊕ Fin b_i`: the
original coordinates and the coordinates of `B_i` in a basis `β_i`. A 3-way array on these
coordinates is acted on by triples of matrices through `tAct` (the action `tensorAct` of
`def:3TI`, with arbitrary finite index types).

* `augS t β₀ β₁ β₂`: the augmented tensor `t̃`, with `t̃ = t` on the original coordinates,
  `t̃(e_l, x₂, x₃) = β₀_l(x₂, x₃)` (and similarly in the other two positions), and `0` where two
  or more coordinates lie in the `B_i`.
* `tAct_diag_augS`: block-diagonal matrices `X_i ⊕ Y_i` carry `t̃` to the augmented tensor of
  `(X₀, X₁, X₂)·t` with the forms `Σ_{l'} Y_{l l'} X_j β_{l'} X_kᵀ`.
* `tAct_shear_augS`: the matrices `[[1, Z_i], [0, 1]]` carry `t̃` to the augmented tensor of
  `t + insT Z β` with the same forms; with `Z_i = r_iᵀ` this is `s · t̃ = (t + φ(r))~`.
* `tensorAct_reindex`: the action on `Fin (d + b)`, through `finSumFinEquiv`, is `tAct`.
-/

namespace GroupIso.ThreeTensor.Alg3

open Matrix

section Block

variable {K : Type*} [CommRing K]

/-- The action of a triple of square matrices on 3-way arrays with arbitrary finite index types:
`(A₀, A₁, A₂)·F = (∑ A₀ i i' A₁ j j' A₂ k k' F i' j' k')_{i j k}`, as in `tensorAct`. -/
def tAct {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] (A₀ : Matrix ι₀ ι₀ K)
    (A₁ : Matrix ι₁ ι₁ K) (A₂ : Matrix ι₂ ι₂ K) (F : ι₀ → ι₁ → ι₂ → K) : ι₀ → ι₁ → ι₂ → K :=
  fun i j k => ∑ i', ∑ j', ∑ k', A₀ i i' * A₁ j j' * A₂ k k' * F i' j' k'

variable {d₀ d₁ d₂ b₀ b₁ b₂ : ℕ}

/-- The augmented tensor `t̃(x + β) = t(x) + Σ_i β_i(x_j, x_k)` on the coordinates
`Fin d_i ⊕ Fin b_i`: `β₀ l` is the `l`-th basis form of `B₁` (on `X₂ × X₃`), `β₁ l` of `B₂`
(on `X₁ × X₃`) and `β₂ l` of `B₃` (on `X₁ × X₂`). -/
def augS (t : Arr3 K d₀ d₁ d₂) (β₀ : Fin b₀ → Matrix (Fin d₁) (Fin d₂) K)
    (β₁ : Fin b₁ → Matrix (Fin d₀) (Fin d₂) K) (β₂ : Fin b₂ → Matrix (Fin d₀) (Fin d₁) K) :
    (Fin d₀ ⊕ Fin b₀) → (Fin d₁ ⊕ Fin b₁) → (Fin d₂ ⊕ Fin b₂) → K
  | .inl a, .inl b, .inl c => t a b c
  | .inr l, .inl b, .inl c => β₀ l b c
  | .inl a, .inr l, .inl c => β₁ l a c
  | .inl a, .inl b, .inr l => β₂ l a b
  | .inr _, .inr _, _ => 0
  | .inr _, .inl _, .inr _ => 0
  | .inl _, .inr _, .inr _ => 0

/-- The insertion term `Σ_l Z₀ a l β₀_l(b, c) + Σ_l Z₁ b l β₁_l(a, c) + Σ_l Z₂ c l β₂_l(a, b)`;
with `Z_i = r_iᵀ` it is `φ(r)` (`cubic:pairing-transport`). -/
def insT (Z₀ : Matrix (Fin d₀) (Fin b₀) K) (Z₁ : Matrix (Fin d₁) (Fin b₁) K)
    (Z₂ : Matrix (Fin d₂) (Fin b₂) K) (β₀ : Fin b₀ → Matrix (Fin d₁) (Fin d₂) K)
    (β₁ : Fin b₁ → Matrix (Fin d₀) (Fin d₂) K) (β₂ : Fin b₂ → Matrix (Fin d₀) (Fin d₁) K) :
    Arr3 K d₀ d₁ d₂ :=
  fun a b c => ∑ l, Z₀ a l * β₀ l b c + ∑ l, Z₁ b l * β₁ l a c + ∑ l, Z₂ c l * β₂ l a b

/-- **Shears on the augmented tensor** (`cubic:pairing-transport`): the matrices `[[1, Z_i], [0, 1]]`
carry `t̃` to the augmented tensor of `t + insT Z β`. -/
theorem tAct_shear_augS (Z₀ : Matrix (Fin d₀) (Fin b₀) K) (Z₁ : Matrix (Fin d₁) (Fin b₁) K)
    (Z₂ : Matrix (Fin d₂) (Fin b₂) K) (t : Arr3 K d₀ d₁ d₂)
    (β₀ : Fin b₀ → Matrix (Fin d₁) (Fin d₂) K) (β₁ : Fin b₁ → Matrix (Fin d₀) (Fin d₂) K)
    (β₂ : Fin b₂ → Matrix (Fin d₀) (Fin d₁) K) :
    tAct (fromBlocks 1 Z₀ 0 1) (fromBlocks 1 Z₁ 0 1) (fromBlocks 1 Z₂ 0 1) (augS t β₀ β₁ β₂) =
      augS (t + insT Z₀ Z₁ Z₂ β₀ β₁ β₂) β₀ β₁ β₂ := by
  funext i j k
  rcases i with a | l <;> rcases j with b | l' <;> rcases k with c | l'' <;>
    simp [tAct, Fintype.sum_sum_type, augS, insT, Matrix.one_apply, ite_mul, Finset.sum_ite_eq,
      Finset.sum_add_distrib, add_assoc]

theorem sum3_rot {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → K) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ z, ∑ x, ∑ y, f x y z := by
  calc ∑ x, ∑ y, ∑ z, f x y z = ∑ x, ∑ z, ∑ y, f x y z :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ z, ∑ x, ∑ y, f x y z := Finset.sum_comm

/-- The forms after a block-diagonal change of coordinates: `Σ_{l'} Y l l' • (X * β_{l'} * X'ᵀ)`. -/
def formAct {r c b : ℕ} (Y : Matrix (Fin b) (Fin b) K) (X : Matrix (Fin r) (Fin r) K)
    (X' : Matrix (Fin c) (Fin c) K) (β : Fin b → Matrix (Fin r) (Fin c) K) :
    Fin b → Matrix (Fin r) (Fin c) K :=
  fun l => ∑ l', Y l l' • (X * β l' * X'ᵀ)

theorem formAct_apply {r c b : ℕ} (Y : Matrix (Fin b) (Fin b) K) (X : Matrix (Fin r) (Fin r) K)
    (X' : Matrix (Fin c) (Fin c) K) (β : Fin b → Matrix (Fin r) (Fin c) K) (l : Fin b)
    (x : Fin r) (y : Fin c) :
    formAct Y X X' β l x y = ∑ l', ∑ x', ∑ y', Y l l' * X x x' * X' y y' * β l' x' y' := by
  simp only [formAct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro _ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro _ _
  apply Finset.sum_congr rfl; intro _ _
  ring

/-- **Block-diagonal matrices on the augmented tensor** (`cubic:pairing-transport`): `X_i ⊕ Y_i`
carry `t̃` to the augmented tensor of `(X₀, X₁, X₂)·t` with the forms `formAct`. -/
theorem tAct_diag_augS (X₀ : Matrix (Fin d₀) (Fin d₀) K) (X₁ : Matrix (Fin d₁) (Fin d₁) K)
    (X₂ : Matrix (Fin d₂) (Fin d₂) K) (Y₀ : Matrix (Fin b₀) (Fin b₀) K)
    (Y₁ : Matrix (Fin b₁) (Fin b₁) K) (Y₂ : Matrix (Fin b₂) (Fin b₂) K) (t : Arr3 K d₀ d₁ d₂)
    (β₀ : Fin b₀ → Matrix (Fin d₁) (Fin d₂) K) (β₁ : Fin b₁ → Matrix (Fin d₀) (Fin d₂) K)
    (β₂ : Fin b₂ → Matrix (Fin d₀) (Fin d₁) K) :
    tAct (fromBlocks X₀ 0 0 Y₀) (fromBlocks X₁ 0 0 Y₁) (fromBlocks X₂ 0 0 Y₂) (augS t β₀ β₁ β₂) =
      augS (tensorAct X₀ X₁ X₂ t) (formAct Y₀ X₁ X₂ β₀) (formAct Y₁ X₀ X₂ β₁)
        (formAct Y₂ X₀ X₁ β₂) := by
  funext i j k
  rcases i with a | l <;> rcases j with b | l' <;> rcases k with c | l'' <;>
    simp [tAct, Fintype.sum_sum_type, augS, formAct_apply, tensorAct]
  · rw [sum3_rot]
    apply Finset.sum_congr rfl; intro _ _
    apply Finset.sum_congr rfl; intro _ _
    apply Finset.sum_congr rfl; intro _ _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro _ _
    apply Finset.sum_congr rfl; intro _ _
    apply Finset.sum_congr rfl; intro _ _
    ring

/-- A sum-indexed array as an array on `Fin (d + b)`, through `finSumFinEquiv`. -/
def arrF (F : (Fin d₀ ⊕ Fin b₀) → (Fin d₁ ⊕ Fin b₁) → (Fin d₂ ⊕ Fin b₂) → K) :
    Arr3 K (d₀ + b₀) (d₁ + b₁) (d₂ + b₂) :=
  fun i j k => F (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) (finSumFinEquiv.symm k)

/-- A sum-indexed square matrix as a matrix on `Fin (d + b)`. -/
abbrev blk {d b : ℕ} (A : Matrix (Fin d ⊕ Fin b) (Fin d ⊕ Fin b) K) :
    Matrix (Fin (d + b)) (Fin (d + b)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv A

/-- **The action on `Fin (d + b)` is `tAct`** on the sum-indexed coordinates. -/
theorem tensorAct_blk (A₀ : Matrix (Fin d₀ ⊕ Fin b₀) (Fin d₀ ⊕ Fin b₀) K)
    (A₁ : Matrix (Fin d₁ ⊕ Fin b₁) (Fin d₁ ⊕ Fin b₁) K)
    (A₂ : Matrix (Fin d₂ ⊕ Fin b₂) (Fin d₂ ⊕ Fin b₂) K)
    (F : (Fin d₀ ⊕ Fin b₀) → (Fin d₁ ⊕ Fin b₁) → (Fin d₂ ⊕ Fin b₂) → K) :
    tensorAct (blk A₀) (blk A₁) (blk A₂) (arrF F) = arrF (tAct A₀ A₁ A₂ F) := by
  funext i j k
  simp only [tensorAct, tAct, arrF, blk, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  apply Finset.sum_congr rfl; intro _ _
  rw [← Equiv.sum_comp finSumFinEquiv]
  apply Finset.sum_congr rfl; intro _ _
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Equiv.symm_apply_apply]

omit [CommRing K] in
theorem arrF_injective :
    Function.Injective (arrF (K := K) (d₀ := d₀) (b₀ := b₀) (d₁ := d₁) (b₁ := b₁) (d₂ := d₂)
      (b₂ := b₂)) := by
  intro F G h
  funext i j k
  have := congrFun (congrFun (congrFun h (finSumFinEquiv i)) (finSumFinEquiv j))
    (finSumFinEquiv k)
  simpa [arrF] using this

/-- `t ↦ t̃` is injective in `t` (`cubic:pairing-transport`). -/
theorem augS_inj {t t' : Arr3 K d₀ d₁ d₂} {β₀ : Fin b₀ → Matrix (Fin d₁) (Fin d₂) K}
    {β₁ : Fin b₁ → Matrix (Fin d₀) (Fin d₂) K} {β₂ : Fin b₂ → Matrix (Fin d₀) (Fin d₁) K}
    (h : augS t β₀ β₁ β₂ = augS t' β₀ β₁ β₂) : t = t' := by
  funext a b c
  exact congrFun (congrFun (congrFun h (.inl a)) (.inl b)) (.inl c)

end Block

end GroupIso.ThreeTensor.Alg3
