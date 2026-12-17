import GroupIso.Prelim.TensorModule
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensor-module matrices at the level of indices

Supporting lemmas for the degree-3 instances of the proofs of `group:h1-transport` and
`group:h2-transport` (`group:h1-transport`). These instances append a factor `V^*` to every
component of a tensor module `Z` (`def:tensor-module`), giving `Z ⊗ V^*`. In
the coordinates of `shapeMat` (`GroupIso/Prelim/TensorModule.lean`), coordinate `R a + l` of
`Z ⊗ V^*` is the tensor of coordinate `a` of `Z` and coordinate `l` of `V^*`, `R = dim V`, and the
action is the Kronecker product (`mv_shapeMat_append`, `slice_mulVec_append`).

Matrices are compared through their entries at natural-number indices (`mv`), which avoids
casts between `Fin` types of propositionally equal sizes.
-/

namespace GroupIso.GroupIsoSec.CohomAlg

open Matrix

section Values

variable {K : Type*}

/-- The entry `(i, j)` of a square matrix, `0` outside its range. -/
def mv [Zero K] {a : ℕ} (A : Matrix (Fin a) (Fin a) K) (i j : ℕ) : K :=
  if h : i < a ∧ j < a then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The coordinate `k` of a vector, `0` outside its range. -/
def vv [Zero K] {N : ℕ} (v : Fin N → K) (k : ℕ) : K := if h : k < N then v ⟨k, h⟩ else 0

/-- The slice `a ↦ v (R a + l)` of a vector of `Z ⊗ V^*`. -/
def slice [Zero K] (R D : ℕ) {N : ℕ} (v : Fin N → K) (l : ℕ) : Fin D → K :=
  fun a => vv v (R * a + l)

section Zero

variable [Zero K]

@[simp] theorem mv_fin {a : ℕ} (A : Matrix (Fin a) (Fin a) K) (i j : Fin a) :
    mv A i j = A i j := by
  simp [mv]

theorem mv_of_le_left {a : ℕ} (A : Matrix (Fin a) (Fin a) K) {i : ℕ} (j : ℕ) (h : a ≤ i) :
    mv A i j = 0 := by
  simp only [mv]; rw [dite_eq_right (by omega)]

theorem mv_of_le_right {a : ℕ} (A : Matrix (Fin a) (Fin a) K) (i : ℕ) {j : ℕ} (h : a ≤ j) :
    mv A i j = 0 := by
  simp only [mv]; rw [dite_eq_right (by omega)]

@[simp] theorem vv_fin {N : ℕ} (v : Fin N → K) (k : Fin N) : vv v k = v k := by simp [vv]

theorem matrix_eq_of_mv {a : ℕ} {A B : Matrix (Fin a) (Fin a) K}
    (h : ∀ i j : ℕ, mv A i j = mv B i j) : A = B := by
  ext i j; simpa using h i j

theorem mv_reindex {a b : ℕ} (h : a = b) (A : Matrix (Fin a) (Fin a) K) :
    mv (reindex (finCongr h) (finCongr h) A) = mv A := by
  subst h
  rfl

end Zero

section Ring

variable [CommRing K]

theorem mv_one_one (i j : ℕ) :
    mv (1 : Matrix (Fin 1) (Fin 1) K) i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  unfold mv
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [ite_eq_right h, dite_eq_right (by omega)]

theorem mv_kron {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K) (i j : ℕ) :
    mv (kron A B) i j = mv A (i / b) (j / b) * mv B (i % b) (j % b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [mv]
  by_cases h : i < a * b ∧ j < a * b
  · have hi : i / b < a := (Nat.div_lt_iff_lt_mul hb).2 h.1
    have hj : j / b < a := (Nat.div_lt_iff_lt_mul hb).2 h.2
    simp only [mv, dite_eq_left h, dite_eq_left (And.intro hi hj),
      dite_eq_left (And.intro (Nat.mod_lt i hb) (Nat.mod_lt j hb)), kron, reindex_apply,
      submatrix_apply, kroneckerMap_apply, finProdFinEquiv_symm_apply]
    rfl
  · rw [mv, dite_eq_right h]
    rcases not_and_or.1 h with h | h
    · rw [mv_of_le_left A _ ((Nat.le_div_iff_mul_le hb).2 (by omega)), zero_mul]
    · rw [mv_of_le_right A _ ((Nat.le_div_iff_mul_le hb).2 (by omega)), zero_mul]

theorem mv_blockSum {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (i j : ℕ) : mv (blockSum A B) i j =
      if i < a then (if j < a then mv A i j else 0) else
        (if j < a then 0 else mv B (i - a) (j - a)) := by
  by_cases h : i < a + b ∧ j < a + b
  · obtain ⟨hi, hj⟩ := h
    simp only [mv, dite_eq_left (And.intro hi hj), blockSum, reindex_apply, submatrix_apply]
    by_cases ha : i < a
    · have e : (⟨i, hi⟩ : Fin (a + b)) = Fin.castAdd b ⟨i, ha⟩ := rfl
      rw [e, finSumFinEquiv_symm_apply_castAdd, ite_eq_left ha]
      by_cases hb : j < a
      · have e' : (⟨j, hj⟩ : Fin (a + b)) = Fin.castAdd b ⟨j, hb⟩ := rfl
        rw [e', finSumFinEquiv_symm_apply_castAdd, ite_eq_left hb, dite_eq_left (And.intro ha hb)]
        rfl
      · have e' : (⟨j, hj⟩ : Fin (a + b)) = Fin.natAdd a ⟨j - a, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [e', finSumFinEquiv_symm_apply_natAdd, ite_eq_right hb]
        rfl
    · have e : (⟨i, hi⟩ : Fin (a + b)) = Fin.natAdd a ⟨i - a, by omega⟩ := Fin.ext (by simp; omega)
      rw [e, finSumFinEquiv_symm_apply_natAdd, ite_eq_right ha]
      by_cases hb : j < a
      · have e' : (⟨j, hj⟩ : Fin (a + b)) = Fin.castAdd b ⟨j, hb⟩ := rfl
        rw [e', finSumFinEquiv_symm_apply_castAdd, ite_eq_left hb]
        rfl
      · have e' : (⟨j, hj⟩ : Fin (a + b)) = Fin.natAdd a ⟨j - a, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [e', finSumFinEquiv_symm_apply_natAdd, ite_eq_right hb, dite_eq_left (by omega)]
        rfl
  · rw [mv, dite_eq_right h]
    rcases not_and_or.1 h with h | h
    · split_ifs
      · exact (mv_of_le_left _ _ (by omega)).symm
      · rfl
      · rfl
      · exact (mv_of_le_left _ _ (by omega)).symm
    · split_ifs
      · exact (mv_of_le_right _ _ (by omega)).symm
      · rfl
      · rfl
      · exact (mv_of_le_right _ _ (by omega)).symm

/-- Reindexing a matrix along `finCongr` commutes with the factor operations. -/
theorem factorMat_reindex (p : ℕ) (d d' : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) K) (f : Factor) (h : d f.idx = d' f.idx)
    (hM : M' f.idx = reindex (finCongr h) (finCongr h) (M f.idx)) :
    factorMat p d' M' f = reindex (finCongr h) (finCongr h) (factorMat p d M f) := by
  unfold factorMat
  simp only [hM, ← reindex_map]
  split
  · rw [inv_reindex, transpose_reindex]
  · rfl

theorem mv_factorMat_congr (p : ℕ) (d d' : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) K) (f : Factor) (h : d f.idx = d' f.idx)
    (hM : M' f.idx = reindex (finCongr h) (finCongr h) (M f.idx)) :
    mv (factorMat p d' M' f) = mv (factorMat p d M f) := by
  rw [factorMat_reindex p d d' M M' f h hM, mv_reindex]

/-- The dimension of `Z ⊗ V^*`. -/
theorem compDim_append (d d' : ℕ → ℕ) (c : Component) (f0 : Factor)
    (hc : ∀ f ∈ c, d f.idx = d' f.idx) : compDim d' (c ++ [f0]) = compDim d c * d' f0.idx := by
  unfold compDim
  rw [List.map_append, List.prod_append, List.map_congr_left (fun f hf => (hc f hf).symm)]
  simp

theorem shapeDim_append (d d' : ℕ → ℕ) (Z : TensorShape) (f0 : Factor)
    (hZ : ∀ c ∈ Z, ∀ f ∈ c, d f.idx = d' f.idx) :
    shapeDim d' (Z.map (· ++ [f0])) = shapeDim d Z * d' f0.idx := by
  induction Z with
  | nil => simp [shapeDim]
  | cons c Z ih =>
    simp only [shapeDim, List.map_cons, List.sum_cons] at ih ⊢
    rw [compDim_append d d' c f0 (hZ c (List.mem_cons_self ..)),
      ih fun c' hc' => hZ c' (List.mem_cons_of_mem _ hc'), add_mul]

theorem div_mod_aux {R B a l : ℕ} (hl : l < R) (hB : 0 < B) :
    (R * a + l) / (B * R) = a / B ∧ (R * a + l) % (B * R) = R * (a % B) + l := by
  have hR : 0 < R := by omega
  have ha := Nat.div_add_mod a B
  have hlt : R * (a % B) + l < B * R := by
    have := Nat.mod_lt a hB
    nlinarith
  have e : R * a + l = R * (a % B) + l + B * R * (a / B) := by
    conv_lhs => rw [← ha]
    ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hlt]
  exact ⟨by omega, rfl⟩

theorem mv_compMat_append (p : ℕ) (d d' : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) K) (c : Component) (f0 : Factor)
    (hc : ∀ f ∈ c, ∃ h : d f.idx = d' f.idx,
      M' f.idx = reindex (finCongr h) (finCongr h) (M f.idx))
    (a b l l' : ℕ) (hl : l < d' f0.idx) (hl' : l' < d' f0.idx) :
    mv (compMat p d' M' (c ++ [f0])) (d' f0.idx * a + l) (d' f0.idx * b + l') =
      mv (compMat p d M c) a b * mv (factorMat p d' M' f0) l l' := by
  set R := d' f0.idx with hR
  induction c generalizing a b with
  | nil =>
    show mv (kron (factorMat p d' M' f0) (1 : Matrix (Fin 1) (Fin 1) K)) _ _ =
      mv (1 : Matrix (Fin 1) (Fin 1) K) a b * _
    rw [mv_kron, mv_one_one, mv_one_one]
    simp only [Nat.div_one, Nat.mod_one, and_self, ite_true, mul_one]
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab; simp
    · rw [ite_eq_right hab, zero_mul]
      rcases not_and_or.1 hab with h | h
      · exact mv_of_le_left _ _ (by nlinarith [Nat.pos_of_ne_zero h])
      · exact mv_of_le_right _ _ (by nlinarith [Nat.pos_of_ne_zero h])
  | cons f c ih =>
    obtain ⟨hf, hMf⟩ := hc f (List.mem_cons_self ..)
    have hc' : ∀ g ∈ c, d g.idx = d' g.idx := fun g hg => (hc g (List.mem_cons_of_mem _ hg)).1
    show mv (kron (factorMat p d' M' f) (compMat p d' M' (c ++ [f0]))) _ _ =
      mv (kron (factorMat p d M f) (compMat p d M c)) a b * _
    have hB' := compDim_append d d' c f0 hc'
    rw [mv_kron, mv_kron, mv_factorMat_congr p d d' M M' f hf hMf]
    rcases Nat.eq_zero_or_pos (compDim d c) with h0 | hB
    · have : ∀ x y : ℕ, mv (compMat p d M c) x y = 0 := fun x y =>
        mv_of_le_left _ _ (by rw [h0]; omega)
      have : ∀ x y : ℕ, mv (compMat p d' M' (c ++ [f0])) x y = 0 := fun x y =>
        mv_of_le_left _ _ (by rw [hB', h0]; simp)
      simp [*]
    · obtain ⟨e1, e2⟩ := div_mod_aux (a := a) hl hB
      obtain ⟨e3, e4⟩ := div_mod_aux (a := b) hl' hB
      rw [← hB'] at e1 e2 e3 e4
      rw [e1, e2, e3, e4, ih (fun g hg => hc g (List.mem_cons_of_mem _ hg)), mul_assoc]

theorem mv_shapeMat_append (p : ℕ) (d d' : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) K) (Z : TensorShape) (f0 : Factor)
    (hZ : ∀ c ∈ Z, ∀ f ∈ c, ∃ h : d f.idx = d' f.idx,
      M' f.idx = reindex (finCongr h) (finCongr h) (M f.idx))
    (a b l l' : ℕ) (hl : l < d' f0.idx) (hl' : l' < d' f0.idx) :
    mv (shapeMat p d' M' (Z.map (· ++ [f0]))) (d' f0.idx * a + l) (d' f0.idx * b + l') =
      mv (shapeMat p d M Z) a b * mv (factorMat p d' M' f0) l l' := by
  set R := d' f0.idx with hR
  induction Z generalizing a b with
  | nil =>
    show mv (1 : Matrix (Fin 0) (Fin 0) K) _ _ = mv (1 : Matrix (Fin 0) (Fin 0) K) _ _ * _
    rw [mv_of_le_left _ _ (Nat.zero_le _), mv_of_le_left _ _ (Nat.zero_le _), zero_mul]
  | cons c Z ih =>
    have hc := hZ c (List.mem_cons_self ..)
    have hc' : ∀ g ∈ c, d g.idx = d' g.idx := fun g hg => (hc g hg).1
    show mv (blockSum (compMat p d' M' (c ++ [f0])) (shapeMat p d' M' (Z.map (· ++ [f0])))) _ _ =
      mv (blockSum (compMat p d M c) (shapeMat p d M Z)) a b * _
    have hB' := compDim_append d d' c f0 hc'
    rw [← hR] at hB'
    rw [mv_blockSum, mv_blockSum]
    have hR0 : 0 < R := by omega
    have key : ∀ x y : ℕ, y < R → (R * x + y < compDim d' (c ++ [f0]) ↔ x < compDim d c) := by
      intro x y hy
      rw [hB']
      constructor
      · intro h; by_contra h'; have h'' := Nat.le_of_not_lt h'; nlinarith
      · intro h; nlinarith
    have sub : ∀ x y : ℕ, compDim d c ≤ x →
        R * x + y - compDim d' (c ++ [f0]) = R * (x - compDim d c) + y := by
      intro x y h
      have h1 : R * x = R * (x - compDim d c) + compDim d c * R := by
        rw [Nat.mul_comm (compDim d c) R, ← Nat.mul_add, Nat.sub_add_cancel h]
      rw [hB', h1]
      omega
    by_cases ha : a < compDim d c <;> by_cases hb : b < compDim d c
    · rw [ite_eq_left ((key a l hl).2 ha), ite_eq_left ((key b l' hl').2 hb), ite_eq_left ha,
        ite_eq_left hb, mv_compMat_append p d d' M M' c f0 hc a b l l' hl hl']
    · rw [ite_eq_left ((key a l hl).2 ha), ite_eq_right (fun h => hb ((key b l' hl').1 h)),
        ite_eq_left ha, ite_eq_right hb, zero_mul]
    · rw [ite_eq_right (fun h => ha ((key a l hl).1 h)), ite_eq_left ((key b l' hl').2 hb),
        ite_eq_right ha, ite_eq_left hb, zero_mul]
    · rw [ite_eq_right (fun h => ha ((key a l hl).1 h)),
        ite_eq_right (fun h => hb ((key b l' hl').1 h)), ite_eq_right ha, ite_eq_right hb,
        sub a l (by omega), sub b l' (by omega),
        ih (fun c' hc' => hZ c' (List.mem_cons_of_mem _ hc'))]

/-- `vv` of a product with a vector. -/
theorem vv_mulVec {N : ℕ} (L : Matrix (Fin N) (Fin N) K) (v : Fin N → K) (k : ℕ) :
    vv (L *ᵥ v) k = ∑ k' : Fin N, mv L k k' * v k' := by
  unfold vv
  split
  · next h => simp [mulVec, dotProduct, mv, h]
  · next h => simp [mv, h]

/-- A sum over `Fin N`, `N = D * R`, as a double sum over `R b + l`. -/
theorem sum_fin_mul {M : Type*} [AddCommMonoid M] {N : ℕ} (D R : ℕ) (hN : N = D * R)
    (g : ℕ → M) : ∑ k : Fin N, g k = ∑ b : Fin D, ∑ l : Fin R, g (R * b + l) := by
  subst hN
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  refine Fintype.sum_congr _ _ fun x => ?_
  simp [finProdFinEquiv_apply_val, add_comm]

/-- **The action on `Z ⊗ V^*` slice by slice.** For the tensor module `Z ⊗ V^*` (the factor `f0`
appended to every component of `Z`), slice `l` of `L' v` is `Σ_{l'} F(l, l') L (slice l' v)`,
where `L` is the matrix of `Z` and `F` that of the factor. -/
theorem slice_mulVec_append (p : ℕ) (d d' : ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) K) (Z : TensorShape) (f0 : Factor)
    (hZ : ∀ c ∈ Z, ∀ f ∈ c, ∃ h : d f.idx = d' f.idx,
      M' f.idx = reindex (finCongr h) (finCongr h) (M f.idx))
    (v : Fin (shapeDim d' (Z.map (· ++ [f0]))) → K) (l : ℕ) (hl : l < d' f0.idx) :
    slice (d' f0.idx) (shapeDim d Z) (shapeMat p d' M' (Z.map (· ++ [f0])) *ᵥ v) l =
      ∑ l' : Fin (d' f0.idx), mv (factorMat p d' M' f0) l l' •
        (shapeMat p d M Z *ᵥ slice (d' f0.idx) (shapeDim d Z) v l') := by
  have hdim := shapeDim_append d d' Z f0 fun c hc f hf => (hZ c hc f hf).1
  funext a
  show vv (shapeMat p d' M' (Z.map (· ++ [f0])) *ᵥ v) (d' f0.idx * a + l) = _
  rw [vv_mulVec]
  have e : ∀ k' : Fin (shapeDim d' (Z.map (· ++ [f0]))),
      mv (shapeMat p d' M' (Z.map (· ++ [f0]))) (d' f0.idx * a + l) k' * v k' =
        (fun k : ℕ => mv (shapeMat p d' M' (Z.map (· ++ [f0]))) (d' f0.idx * a + l) k * vv v k)
          k' := fun k' => by simp
  rw [Finset.sum_congr rfl (fun k' _ => e k')]
  refine (sum_fin_mul (M := K) (shapeDim d Z) (d' f0.idx) hdim
    (fun k : ℕ => mv (shapeMat p d' M' (Z.map (· ++ [f0]))) (d' f0.idx * a + l) k * vv v k)).trans ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, slice]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mv_shapeMat_append p d d' M M' Z f0 hZ a b l l' hl l'.2, mv_fin]
  ring

/-- `slice_mulVec_append` for a shape and a factor dimension given by equations. -/
theorem slice_mulVec_append' (p : ℕ) (d d' : ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) K) (Z Z' : TensorShape) (f0 : Factor) (R : ℕ)
    (hZ' : Z' = Z.map (· ++ [f0])) (hR : d' f0.idx = R)
    (hZ : ∀ c ∈ Z, ∀ f ∈ c, ∃ h : d f.idx = d' f.idx,
      M' f.idx = reindex (finCongr h) (finCongr h) (M f.idx))
    (v : Fin (shapeDim d' Z') → K) (l : ℕ) (hl : l < R) :
    slice R (shapeDim d Z) (shapeMat p d' M' Z' *ᵥ v) l =
      ∑ l' : Fin R, mv (factorMat p d' M' f0) l l' •
        (shapeMat p d M Z *ᵥ slice R (shapeDim d Z) v l') := by
  subst hZ' hR
  exact slice_mulVec_append p d d' M M' Z f0 hZ v l hl

theorem slice_sub {R D N : ℕ} (v w : Fin N → K) (l : ℕ) :
    slice R D (v - w) l = slice R D v l - slice R D w l := by
  funext a; simp only [slice, vv, Pi.sub_apply]; split_ifs <;> simp

/-- The matrix of a tensor module depends only on the matrices of the arguments that occur. -/
theorem shapeMat_congr (p : ℕ) (d : ℕ → ℕ) (M M' : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (Z : TensorShape) (h : ∀ c ∈ Z, ∀ f ∈ c, M f.idx = M' f.idx) :
    shapeMat p d M Z = shapeMat p d M' Z := by
  induction Z with
  | nil => rfl
  | cons c Z ih =>
    have hc : compMat p d M c = compMat p d M' c := by
      have := h c (List.mem_cons_self ..)
      clear h ih
      induction c with
      | nil => rfl
      | cons f c ihc =>
        simp only [compMat, factorMat, this f (List.mem_cons_self ..),
          ihc fun g hg => this g (List.mem_cons_of_mem _ hg)]
        rfl
    simp only [shapeMat, hc, ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]
    rfl

theorem mv_transpose {a : ℕ} (A : Matrix (Fin a) (Fin a) K) (i j : ℕ) : mv Aᵀ i j = mv A j i := by
  unfold mv
  by_cases h : i < a ∧ j < a
  · rw [dite_eq_left h, dite_eq_left ⟨h.2, h.1⟩]; rfl
  · rw [dite_eq_right h, dite_eq_right fun h' => h ⟨h'.2, h'.1⟩]

/-- The matrix of a dual factor without twist is the inverse transpose. -/
theorem mv_factorMat_dual (p : ℕ) (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (i l l' : ℕ) : mv (factorMat p d M ⟨i, true, 0⟩) l l' = mv (M i)⁻¹ l' l := by
  simp only [factorMat, ite_true, pow_zero, pow_one]
  rw [show ((M i).map fun x => x) = M i from rfl, mv_transpose]

theorem mv_inv_reindex {a b : ℕ} (h : a = b) (A : Matrix (Fin a) (Fin a) K) :
    mv (reindex (finCongr h) (finCongr h) A)⁻¹ = mv A⁻¹ := by
  rw [inv_reindex, mv_reindex]

end Ring

end Values

theorem degree_le_iff (Z : TensorShape) (k : ℕ) : Z.degree ≤ k ↔ ∀ c ∈ Z, c.length ≤ k := by
  induction Z with
  | nil => simp [TensorShape.degree]
  | cons c Z ih =>
    simp only [TensorShape.degree, List.map_cons, List.foldr_cons, max_le_iff,
      List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih]

end GroupIso.GroupIsoSec.CohomAlg
