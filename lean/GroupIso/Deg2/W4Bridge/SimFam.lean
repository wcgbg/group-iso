import GroupIso.Prelim.TensorModule

/-!
# Simultaneous similarity of matrix families and the expansion of tensor modules

Linear algebra for the fixed-copies form of the tensor module in the local step of the proof of
`thm:deg3` ("restricted to `D`, the current tensor presentation is a direct
sum of fixed copies of tensor products of at most three natural, dual, or recorded
twisted-natural factors"). Not a numbered environment; all proved.

* `SimFam A B`: the families of square matrices `A g`, `B g` are simultaneously similar (one
  invertible `P` with `P A g = B g P` for all `g`).
* Closure under Kronecker products and block sums, and the reindexing identities: associativity,
  distributivity of the Kronecker product over block sums, units.
* `prodC E F`: the tensor product of two tensor modules, distributed (components `a ++ b`);
  `kron_shapeMat_prodC`: `shapeMat E ⊗ shapeMat F` is similar to `shapeMat (prodC E F)`.
* `expShape`: if the matrix of every factor of a tensor module is similar to the matrix of a tensor
  module `Ef f` over other argument spaces, the whole module is similar to the expansion
  (`shapeMat_expShape`).
-/

namespace GroupIso.W4Bridge

open Matrix

section Sim

variable {K : Type*} [CommRing K] {G : Type*}

/-- **Simultaneous similarity**: one invertible `P` with `P A g = B g P` for all `g`. -/
def SimFam {n m : ℕ} (A : G → Matrix (Fin n) (Fin n) K) (B : G → Matrix (Fin m) (Fin m) K) :
    Prop :=
  ∃ (P : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin m) K),
    P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, P * A g = B g * P

theorem SimFam.refl {n : ℕ} (A : G → Matrix (Fin n) (Fin n) K) : SimFam A A :=
  ⟨1, 1, by simp, by simp, fun g => by simp⟩

theorem SimFam.symm {n m : ℕ} {A : G → Matrix (Fin n) (Fin n) K}
    {B : G → Matrix (Fin m) (Fin m) K} (h : SimFam A B) : SimFam B A := by
  obtain ⟨P, Q, hPQ, hQP, hA⟩ := h
  refine ⟨Q, P, hQP, hPQ, fun g => ?_⟩
  calc Q * B g = Q * B g * (P * Q) := by rw [hPQ, Matrix.mul_one]
    _ = Q * (B g * P) * Q := by simp only [Matrix.mul_assoc]
    _ = Q * (P * A g) * Q := by rw [hA]
    _ = A g * Q := by rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]

theorem SimFam.trans {n m k : ℕ} {A : G → Matrix (Fin n) (Fin n) K}
    {B : G → Matrix (Fin m) (Fin m) K} {C : G → Matrix (Fin k) (Fin k) K} (h₁ : SimFam A B)
    (h₂ : SimFam B C) : SimFam A C := by
  obtain ⟨P, Q, hPQ, hQP, hA⟩ := h₁
  obtain ⟨P', Q', hPQ', hQP', hB⟩ := h₂
  refine ⟨P' * P, Q * Q', ?_, ?_, fun g => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hPQ, Matrix.one_mul, hPQ']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q', hQP', Matrix.one_mul, hQP]
  · rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hB, Matrix.mul_assoc]

theorem SimFam.of_eq {n : ℕ} {A B : G → Matrix (Fin n) (Fin n) K} (h : ∀ g, A g = B g) :
    SimFam A B := by
  have : A = B := funext h
  subst this
  exact SimFam.refl A

/-- The permutation matrix of a reindexing. -/
def permMat {n m : ℕ} (e : Fin n ≃ Fin m) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => if e.symm i = j then 1 else 0

theorem permMat_mul_permMat {n m : ℕ} (e : Fin n ≃ Fin m) :
    (permMat e * permMat e.symm : Matrix (Fin m) (Fin m) K) = 1 := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Equiv.symm_symm, mul_ite, mul_one,
    mul_zero, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm i)]
  · by_cases h : i = j
    · subst h; simp
    · have h' : ¬ e (e.symm i) = j := by rwa [Equiv.apply_symm_apply]
      simp [h]
  · intro b _ hb
    have : ¬ e.symm i = b := fun h => hb h.symm
    simp [this]
  · simp

theorem permMat_mul {n m k : ℕ} (e : Fin n ≃ Fin m) (A : Matrix (Fin n) (Fin k) K) :
    permMat e * A = A.submatrix e.symm id := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem mul_permMat {n m k : ℕ} (e : Fin n ≃ Fin m) (A : Matrix (Fin k) (Fin m) K) :
    A * permMat e = A.submatrix id e := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single (e j)]
  · simp
  · intro b _ hb
    have : ¬ e.symm b = j := fun h => hb (by rw [← h, Equiv.apply_symm_apply])
    simp [this]
  · simp

/-- **Reindexing is a similarity.** -/
theorem SimFam.of_reindex {n m : ℕ} {A : G → Matrix (Fin n) (Fin n) K}
    {B : G → Matrix (Fin m) (Fin m) K} (e : Fin n ≃ Fin m)
    (h : ∀ g, B g = Matrix.reindex e e (A g)) : SimFam A B := by
  refine ⟨permMat e, permMat e.symm, permMat_mul_permMat e, ?_, fun g => ?_⟩
  · have := permMat_mul_permMat (K := K) e.symm
    rwa [Equiv.symm_symm] at this
  · rw [h, permMat_mul, mul_permMat, Matrix.reindex_apply]
    ext i j
    simp

/-- The Kronecker product of rectangular matrices, indexed by `Fin (a * c) × Fin (b * e)`. -/
def kronR {a b c e : ℕ} (A : Matrix (Fin a) (Fin b) K) (B : Matrix (Fin c) (Fin e) K) :
    Matrix (Fin (a * c)) (Fin (b * e)) K :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A B)

theorem kronR_eq_kron {a c : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin c) (Fin c) K) :
    kronR A B = kron A B := rfl

theorem kronR_mul {a b c d e f : ℕ} (A : Matrix (Fin a) (Fin b) K) (A' : Matrix (Fin b) (Fin c) K)
    (B : Matrix (Fin d) (Fin e) K) (B' : Matrix (Fin e) (Fin f) K) :
    kronR (A * A') (B * B') = kronR A B * kronR A' B' := by
  simp only [kronR, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

theorem kronR_one {a c : ℕ} :
    kronR (1 : Matrix (Fin a) (Fin a) K) (1 : Matrix (Fin c) (Fin c) K) = 1 := by
  simp only [kronR, Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- **The Kronecker product of similarities.** -/
theorem SimFam.kron {n n' m m' : ℕ} {A : G → Matrix (Fin n) (Fin n) K}
    {A' : G → Matrix (Fin n') (Fin n') K} {B : G → Matrix (Fin m) (Fin m) K}
    {B' : G → Matrix (Fin m') (Fin m') K} (h₁ : SimFam A A') (h₂ : SimFam B B') :
    SimFam (fun g => GroupIso.kron (A g) (B g)) (fun g => GroupIso.kron (A' g) (B' g)) := by
  obtain ⟨P, Q, hPQ, hQP, hA⟩ := h₁
  obtain ⟨P', Q', hPQ', hQP', hB⟩ := h₂
  refine ⟨kronR P P', kronR Q Q', ?_, ?_, fun g => ?_⟩
  · rw [← kronR_mul, hPQ, hPQ', kronR_one]
  · rw [← kronR_mul, hQP, hQP', kronR_one]
  · dsimp only
    rw [← kronR_eq_kron, ← kronR_eq_kron, ← kronR_mul, ← kronR_mul, hA, hB]

/-- The block sum of rectangular matrices. -/
def blockSumR {a b c e : ℕ} (A : Matrix (Fin a) (Fin b) K) (B : Matrix (Fin c) (Fin e) K) :
    Matrix (Fin (a + c)) (Fin (b + e)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

theorem blockSumR_eq {a c : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin c) (Fin c) K) :
    blockSumR A B = blockSum A B := rfl

theorem blockSumR_mul {a b c d e f : ℕ} (A : Matrix (Fin a) (Fin b) K)
    (A' : Matrix (Fin b) (Fin c) K) (B : Matrix (Fin d) (Fin e) K)
    (B' : Matrix (Fin e) (Fin f) K) :
    blockSumR (A * A') (B * B') = blockSumR A B * blockSumR A' B' := by
  simp only [blockSumR, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem blockSumR_one {a c : ℕ} :
    blockSumR (1 : Matrix (Fin a) (Fin a) K) (1 : Matrix (Fin c) (Fin c) K) = 1 := by
  simp only [blockSumR, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- **The block sum of similarities.** -/
theorem SimFam.blockSum {n n' m m' : ℕ} {A : G → Matrix (Fin n) (Fin n) K}
    {A' : G → Matrix (Fin n') (Fin n') K} {B : G → Matrix (Fin m) (Fin m) K}
    {B' : G → Matrix (Fin m') (Fin m') K} (h₁ : SimFam A A') (h₂ : SimFam B B') :
    SimFam (fun g => GroupIso.blockSum (A g) (B g))
      (fun g => GroupIso.blockSum (A' g) (B' g)) := by
  obtain ⟨P, Q, hPQ, hQP, hA⟩ := h₁
  obtain ⟨P', Q', hPQ', hQP', hB⟩ := h₂
  refine ⟨blockSumR P P', blockSumR Q Q', ?_, ?_, fun g => ?_⟩
  · rw [← blockSumR_mul, hPQ, hPQ', blockSumR_one]
  · rw [← blockSumR_mul, hQP, hQP', blockSumR_one]
  · dsimp only
    rw [← blockSumR_eq, ← blockSumR_eq, ← blockSumR_mul, ← blockSumR_mul, hA, hB]

end Sim

/-! ### Reindexing identities -/

section Reindex

variable {K : Type*} [CommRing K] {G : Type*}

omit [CommRing K] in
theorem eq_reindex_of {n m : ℕ} (e : Fin n ≃ Fin m) {A : Matrix (Fin n) (Fin n) K}
    {B : Matrix (Fin m) (Fin m) K} (h : ∀ i j, B (e i) (e j) = A i j) :
    B = Matrix.reindex e e A := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← h]
  simp

/-- A reindexing that holds for every member of the families is a similarity. -/
theorem SimFam.of_reindex' {n m : ℕ} {A : G → Matrix (Fin n) (Fin n) K}
    {B : G → Matrix (Fin m) (Fin m) K} (e : Fin n ≃ Fin m)
    (h : ∀ g i j, B g (e i) (e j) = A g i j) : SimFam A B :=
  SimFam.of_reindex e fun g => eq_reindex_of e (h g)

theorem kron_apply' {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (x x' : Fin a) (y y' : Fin b) :
    kron A B (finProdFinEquiv (x, y)) (finProdFinEquiv (x', y')) = A x x' * B y y' := by
  simp [kron, Matrix.reindex_apply, Matrix.kroneckerMap_apply]

theorem blockSum_inl {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (x x' : Fin a) :
    blockSum A B (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inl x')) = A x x' := by
  simp [blockSum, Matrix.reindex_apply]

theorem blockSum_inr {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (y y' : Fin b) :
    blockSum A B (finSumFinEquiv (Sum.inr y)) (finSumFinEquiv (Sum.inr y')) = B y y' := by
  simp [blockSum, Matrix.reindex_apply]

theorem blockSum_inl_inr {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (x : Fin a) (y : Fin b) :
    blockSum A B (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inr y)) = 0 := by
  simp [blockSum, Matrix.reindex_apply]

theorem blockSum_inr_inl {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (y : Fin b) (x : Fin a) :
    blockSum A B (finSumFinEquiv (Sum.inr y)) (finSumFinEquiv (Sum.inl x)) = 0 := by
  simp [blockSum, Matrix.reindex_apply]

/-- Associativity of the Kronecker product, up to reindexing. -/
theorem SimFam.kron_assoc {a b c : ℕ} (A : G → Matrix (Fin a) (Fin a) K)
    (B : G → Matrix (Fin b) (Fin b) K) (C : G → Matrix (Fin c) (Fin c) K) :
    SimFam (fun g => GroupIso.kron (GroupIso.kron (A g) (B g)) (C g)) (fun g => GroupIso.kron (A g) (GroupIso.kron (B g) (C g))) := by
  let e : Fin (a * b * c) ≃ Fin (a * (b * c)) :=
    finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr finProdFinEquiv).trans
        finProdFinEquiv)))
  refine SimFam.of_reindex' e fun g i j => ?_
  obtain ⟨⟨i1, z⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective i1
  obtain ⟨⟨j1, z'⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨x', y'⟩, rfl⟩ := finProdFinEquiv.surjective j1
  have he : ∀ (x : Fin a) (y : Fin b) (z : Fin c),
      e (finProdFinEquiv (finProdFinEquiv (x, y), z)) = finProdFinEquiv (x, finProdFinEquiv (y, z)) :=
    fun x y z => by simp [e]
  rw [he, he, kron_apply', kron_apply', kron_apply', kron_apply', mul_assoc]

/-- The Kronecker product distributes over a block sum on the left, up to reindexing. -/
theorem SimFam.kron_blockSum_left {a b c : ℕ} (A : G → Matrix (Fin a) (Fin a) K)
    (B : G → Matrix (Fin b) (Fin b) K) (C : G → Matrix (Fin c) (Fin c) K) :
    SimFam (fun g => GroupIso.kron (GroupIso.blockSum (A g) (B g)) (C g))
      (fun g => GroupIso.blockSum (GroupIso.kron (A g) (C g)) (GroupIso.kron (B g) (C g))) := by
  let e : Fin ((a + b) * c) ≃ Fin (a * c + b * c) :=
    finProdFinEquiv.symm.trans ((finSumFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.sumProdDistrib _ _ _).trans ((finProdFinEquiv.sumCongr finProdFinEquiv).trans
        finSumFinEquiv)))
  refine SimFam.of_reindex' e fun g i j => ?_
  obtain ⟨⟨i1, z⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i1
  obtain ⟨⟨j1, z'⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨s', rfl⟩ := finSumFinEquiv.surjective j1
  have hl : ∀ (x : Fin a) (z : Fin c), e (finProdFinEquiv (finSumFinEquiv (Sum.inl x), z)) =
      finSumFinEquiv (Sum.inl (finProdFinEquiv (x, z))) := fun x z => by simp [e]
  have hr : ∀ (y : Fin b) (z : Fin c), e (finProdFinEquiv (finSumFinEquiv (Sum.inr y), z)) =
      finSumFinEquiv (Sum.inr (finProdFinEquiv (y, z))) := fun y z => by simp [e]
  rcases s with x | y <;> rcases s' with x' | y'
  · rw [hl, hl, blockSum_inl, kron_apply', kron_apply', blockSum_inl]
  · rw [hl, hr, blockSum_inl_inr, kron_apply', blockSum_inl_inr, zero_mul]
  · rw [hr, hl, blockSum_inr_inl, kron_apply', blockSum_inr_inl, zero_mul]
  · rw [hr, hr, blockSum_inr, kron_apply', kron_apply', blockSum_inr]

/-- The Kronecker product distributes over a block sum on the right, up to reindexing. -/
theorem SimFam.kron_blockSum_right {a b c : ℕ} (A : G → Matrix (Fin a) (Fin a) K)
    (B : G → Matrix (Fin b) (Fin b) K) (C : G → Matrix (Fin c) (Fin c) K) :
    SimFam (fun g => GroupIso.kron (A g) (GroupIso.blockSum (B g) (C g)))
      (fun g => GroupIso.blockSum (GroupIso.kron (A g) (B g)) (GroupIso.kron (A g) (C g))) := by
  let e : Fin (a * (b + c)) ≃ Fin (a * b + a * c) :=
    finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr finSumFinEquiv.symm).trans
      ((Equiv.prodSumDistrib _ _ _).trans ((finProdFinEquiv.sumCongr finProdFinEquiv).trans
        finSumFinEquiv)))
  refine SimFam.of_reindex' e fun g i j => ?_
  obtain ⟨⟨x, i1⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i1
  obtain ⟨⟨x', j1⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨s', rfl⟩ := finSumFinEquiv.surjective j1
  have hl : ∀ (x : Fin a) (y : Fin b), e (finProdFinEquiv (x, finSumFinEquiv (Sum.inl y))) =
      finSumFinEquiv (Sum.inl (finProdFinEquiv (x, y))) := fun x y => by simp [e]
  have hr : ∀ (x : Fin a) (z : Fin c), e (finProdFinEquiv (x, finSumFinEquiv (Sum.inr z))) =
      finSumFinEquiv (Sum.inr (finProdFinEquiv (x, z))) := fun x z => by simp [e]
  rcases s with y | z <;> rcases s' with y' | z'
  · rw [hl, hl, blockSum_inl, kron_apply', kron_apply', blockSum_inl]
  · rw [hl, hr, blockSum_inl_inr, kron_apply', blockSum_inl_inr, mul_zero]
  · rw [hr, hl, blockSum_inr_inl, kron_apply', blockSum_inr_inl, mul_zero]
  · rw [hr, hr, blockSum_inr, kron_apply', kron_apply', blockSum_inr]

/-- Associativity of block sums, up to reindexing. -/
theorem SimFam.blockSum_assoc {a b c : ℕ} (A : G → Matrix (Fin a) (Fin a) K)
    (B : G → Matrix (Fin b) (Fin b) K) (C : G → Matrix (Fin c) (Fin c) K) :
    SimFam (fun g => GroupIso.blockSum (GroupIso.blockSum (A g) (B g)) (C g))
      (fun g => GroupIso.blockSum (A g) (GroupIso.blockSum (B g) (C g))) := by
  let e : Fin (a + b + c) ≃ Fin (a + (b + c)) :=
    finSumFinEquiv.symm.trans ((finSumFinEquiv.symm.sumCongr (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr finSumFinEquiv).trans
        finSumFinEquiv)))
  refine SimFam.of_reindex' e fun g i j => ?_
  have h1 : ∀ x : Fin a, e (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl x)))) =
      finSumFinEquiv (Sum.inl x) := fun x => by simp [e]
  have h2 : ∀ y : Fin b, e (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr y)))) =
      finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl y))) := fun y => by simp [e]
  have h3 : ∀ z : Fin c, e (finSumFinEquiv (Sum.inr z)) =
      finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr z))) := fun z => by simp [e]
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨s', rfl⟩ := finSumFinEquiv.surjective j
  rcases s with i1 | z <;> rcases s' with j1 | z'
  · obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective i1
    obtain ⟨t', rfl⟩ := finSumFinEquiv.surjective j1
    rcases t with x | y <;> rcases t' with x' | y'
    · rw [h1, h1, blockSum_inl, blockSum_inl, blockSum_inl]
    · rw [h1, h2, blockSum_inl_inr, blockSum_inl, blockSum_inl_inr]
    · rw [h2, h1, blockSum_inr_inl, blockSum_inl, blockSum_inr_inl]
    · rw [h2, h2, blockSum_inr, blockSum_inl, blockSum_inl, blockSum_inr]
  · obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective i1
    rcases t with x | y
    · rw [h1, h3, blockSum_inl_inr, blockSum_inl_inr]
    · rw [h2, h3, blockSum_inr, blockSum_inl_inr, blockSum_inl_inr]
  · obtain ⟨t', rfl⟩ := finSumFinEquiv.surjective j1
    rcases t' with x' | y'
    · rw [h3, h1, blockSum_inr_inl, blockSum_inr_inl]
    · rw [h3, h2, blockSum_inr, blockSum_inr_inl, blockSum_inr_inl]
  · rw [h3, h3, blockSum_inr, blockSum_inr, blockSum_inr]

/-- A Kronecker product with a `1 × 1` identity on the left. -/
theorem SimFam.kron_one_left {a : ℕ} (A : G → Matrix (Fin a) (Fin a) K) :
    SimFam (fun g => GroupIso.kron (1 : Matrix (Fin 1) (Fin 1) K) (A g)) A := by
  refine SimFam.of_reindex' (finCongr (one_mul a)) fun g i j => ?_
  obtain ⟨⟨u, x⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨u', x'⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hu : u = 0 := Subsingleton.elim _ _
  have hu' : u' = 0 := Subsingleton.elim _ _
  subst hu hu'
  rw [kron_apply', Matrix.one_apply_eq]
  simp only [one_mul]
  congr 1

/-- Families of empty matrices are similar. -/
theorem SimFam.of_empty {n m : ℕ} (hn : n = 0) (hm : m = 0) (A : G → Matrix (Fin n) (Fin n) K)
    (B : G → Matrix (Fin m) (Fin m) K) : SimFam A B := by
  subst hn hm
  exact SimFam.of_eq fun g => by ext i; exact i.elim0

/-- A block sum with an empty block on the left. -/
theorem SimFam.blockSum_empty_left {a : ℕ} (Z : G → Matrix (Fin 0) (Fin 0) K)
    (A : G → Matrix (Fin a) (Fin a) K) : SimFam (fun g => GroupIso.blockSum (Z g) (A g)) A := by
  refine SimFam.of_reindex' (finCongr (zero_add a)) fun g i j => ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨s', rfl⟩ := finSumFinEquiv.surjective j
  rcases s with x | y
  · exact x.elim0
  rcases s' with x' | y'
  · exact x'.elim0
  rw [blockSum_inr]
  congr 1 <;> ext <;> simp

/-- A block sum with an empty block on the right. -/
theorem SimFam.blockSum_empty_right {a : ℕ} (A : G → Matrix (Fin a) (Fin a) K)
    (Z : G → Matrix (Fin 0) (Fin 0) K) : SimFam (fun g => GroupIso.blockSum (A g) (Z g)) A := by
  refine SimFam.of_reindex' (finCongr (add_zero a)) fun g i j => ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨s', rfl⟩ := finSumFinEquiv.surjective j
  rcases s with x | y
  · rcases s' with x' | y'
    · rw [blockSum_inl]
      congr 1
    · exact y'.elim0
  · exact y.elim0

end Reindex

/-! ### Tensor modules -/

section Shape

variable {K : Type*} [CommRing K] {G : Type*} (p : ℕ) (nd : ℕ → ℕ)
  (N : (k : ℕ) → G → Matrix (Fin (nd k)) (Fin (nd k)) K)

/-- `shapeMat (E ++ F)` is the block sum of `shapeMat E` and `shapeMat F`. -/
theorem shapeMat_append_sim (E F : TensorShape) :
    SimFam (fun g => shapeMat p nd (fun k => N k g) (E ++ F))
      (fun g => GroupIso.blockSum (shapeMat p nd (fun k => N k g) E)
        (shapeMat p nd (fun k => N k g) F)) := by
  induction E with
  | nil =>
    exact (SimFam.blockSum_empty_left (fun g => (shapeMat p nd (fun k => N k g) [] :
      Matrix (Fin 0) (Fin 0) K)) _).symm
  | cons c E ih =>
    exact ((SimFam.refl _).blockSum ih).trans (SimFam.blockSum_assoc _ _ _).symm

/-- `compMat (a ++ b)` is the Kronecker product of `compMat a` and `compMat b`. -/
theorem compMat_append_sim (a b : Component) :
    SimFam (fun g => compMat p nd (fun k => N k g) (a ++ b))
      (fun g => GroupIso.kron (compMat p nd (fun k => N k g) a)
        (compMat p nd (fun k => N k g) b)) := by
  induction a with
  | nil => exact (SimFam.kron_one_left _).symm
  | cons f a ih =>
    exact ((SimFam.refl _).kron ih).trans (SimFam.kron_assoc _ _ _).symm

/-- The distributed tensor product of two tensor modules: the components `a ++ b`. -/
def prodC (E F : TensorShape) : TensorShape := E.flatMap fun a => F.map fun b => a ++ b

theorem kron_compMat_shapeMat (a : Component) (F : TensorShape) :
    SimFam (fun g => GroupIso.kron (compMat p nd (fun k => N k g) a)
        (shapeMat p nd (fun k => N k g) F))
      (fun g => shapeMat p nd (fun k => N k g) (F.map fun b => a ++ b)) := by
  induction F with
  | nil => exact SimFam.of_empty (mul_zero _) rfl _ _
  | cons b F ih =>
    exact (SimFam.kron_blockSum_right _ _ _).trans
      ((compMat_append_sim p nd N a b).symm.blockSum ih)

/-- **`shapeMat E ⊗ shapeMat F` is similar to `shapeMat (prodC E F)`.** -/
theorem kron_shapeMat_prodC (E F : TensorShape) :
    SimFam (fun g => GroupIso.kron (shapeMat p nd (fun k => N k g) E)
        (shapeMat p nd (fun k => N k g) F))
      (fun g => shapeMat p nd (fun k => N k g) (prodC E F)) := by
  induction E with
  | nil => exact SimFam.of_empty (zero_mul _) rfl _ _
  | cons a E ih =>
    have e : prodC (a :: E) F = F.map (fun b => a ++ b) ++ prodC E F := by
      simp [prodC, List.flatMap_cons]
    rw [e]
    exact (SimFam.kron_blockSum_left _ _ _).trans
      (((kron_compMat_shapeMat p nd N a F).blockSum ih).trans
        (shapeMat_append_sim p nd N _ _).symm)

/-- The expansion of a component, given an expansion `Ef f` of each factor. -/
def expC (Ef : Factor → TensorShape) : Component → TensorShape
  | [] => [[]]
  | f :: c => prodC (Ef f) (expC Ef c)

/-- The expansion of a tensor module. -/
def expShape (Ef : Factor → TensorShape) (Z : TensorShape) : TensorShape := Z.flatMap (expC Ef)

variable {d : ℕ → ℕ} (M : (i : ℕ) → G → Matrix (Fin (d i)) (Fin (d i)) K)

/-- **A component is similar to its expansion.** -/
theorem compMat_expC (Ef : Factor → TensorShape) (c : Component)
    (hE : ∀ f ∈ c, SimFam (fun g => factorMat p d (fun i => M i g) f)
      (fun g => shapeMat p nd (fun k => N k g) (Ef f))) :
    SimFam (fun g => compMat p d (fun i => M i g) c)
      (fun g => shapeMat p nd (fun k => N k g) (expC Ef c)) := by
  induction c with
  | nil => exact (SimFam.blockSum_empty_right _ _).symm
  | cons f c ih =>
    exact ((hE f (List.mem_cons_self ..)).kron
      (ih fun f' hf' => hE f' (List.mem_cons_of_mem _ hf'))).trans
      (kron_shapeMat_prodC p nd N _ _)

/-- **A tensor module is similar to its expansion.** -/
theorem shapeMat_expShape (Ef : Factor → TensorShape) (Z : TensorShape)
    (hE : ∀ c ∈ Z, ∀ f ∈ c, SimFam (fun g => factorMat p d (fun i => M i g) f)
      (fun g => shapeMat p nd (fun k => N k g) (Ef f))) :
    SimFam (fun g => shapeMat p d (fun i => M i g) Z)
      (fun g => shapeMat p nd (fun k => N k g) (expShape Ef Z)) := by
  induction Z with
  | nil => exact SimFam.of_empty rfl rfl _ _
  | cons c Z ih =>
    have e : expShape Ef (c :: Z) = expC Ef c ++ expShape Ef Z := by
      simp [expShape, List.flatMap_cons]
    rw [e]
    exact ((compMat_expC p nd N M Ef c (hE c (List.mem_cons_self ..))).blockSum
      (ih fun c' hc' => hE c' (List.mem_cons_of_mem _ hc'))).trans
      (shapeMat_append_sim p nd N _ _).symm

end Shape

/-! ### Degree and factor bounds of the expansion -/

section Bounds

theorem mem_prodC {E F : TensorShape} {x : Component} (hx : x ∈ prodC E F) :
    ∃ a ∈ E, ∃ b ∈ F, x = a ++ b := by
  simp only [prodC, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨a, ha, b, hb, rfl⟩

/-- Components of the expansion are no longer than the expanded component, when every factor
expands into components of length at most one. -/
theorem length_expC {Ef : Factor → TensorShape} :
    ∀ (c : Component), (∀ f ∈ c, ∀ x ∈ Ef f, x.length ≤ 1) →
      ∀ x ∈ expC Ef c, x.length ≤ c.length
  | [], _, x, hx => by simp [expC] at hx; simp [hx]
  | f :: c, h, x, hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prodC hx
    have h1 := h f (List.mem_cons_self ..) a ha
    have h2 := length_expC c (fun f' hf' => h f' (List.mem_cons_of_mem _ hf')) b hb
    simp only [List.length_append, List.length_cons]
    omega

/-- The factors of the expansion are among the factors of the expansions of the factors. -/
theorem idx_expC {Ef : Factor → TensorShape} {n : ℕ} :
    ∀ (c : Component), (∀ f ∈ c, ∀ x ∈ Ef f, ∀ y ∈ x, y.idx < n) →
      ∀ x ∈ expC Ef c, ∀ y ∈ x, y.idx < n
  | [], _, x, hx, y, hy => by simp [expC] at hx; simp [hx] at hy
  | f :: c, h, x, hx, y, hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prodC hx
    rcases List.mem_append.1 hy with hy | hy
    · exact h f (List.mem_cons_self ..) a ha y hy
    · exact idx_expC c (fun f' hf' => h f' (List.mem_cons_of_mem _ hf')) b hb y hy

theorem degree_le_of {Z : TensorShape} {k : ℕ} (h : ∀ c ∈ Z, c.length ≤ k) : Z.degree ≤ k := by
  induction Z with
  | nil => simp [TensorShape.degree]
  | cons c Z ih =>
    simp only [TensorShape.degree, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h c (List.mem_cons_self ..)) (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

/-- **The degree of the expansion** is at most the degree of the tensor module. -/
theorem degree_expShape {Ef : Factor → TensorShape} {Z : TensorShape}
    (h : ∀ c ∈ Z, ∀ f ∈ c, ∀ x ∈ Ef f, x.length ≤ 1) : (expShape Ef Z).degree ≤ Z.degree := by
  refine degree_le_of fun x hx => ?_
  simp only [expShape, List.mem_flatMap] at hx
  obtain ⟨c, hc, hx⟩ := hx
  exact (length_expC c (h c hc) x hx).trans (TensorShape.length_le_degree hc)

theorem idx_expShape {Ef : Factor → TensorShape} {Z : TensorShape} {n : ℕ}
    (h : ∀ c ∈ Z, ∀ f ∈ c, ∀ x ∈ Ef f, ∀ y ∈ x, y.idx < n) :
    ∀ x ∈ expShape Ef Z, ∀ y ∈ x, y.idx < n := by
  intro x hx
  simp only [expShape, List.mem_flatMap] at hx
  obtain ⟨c, hc, hx⟩ := hx
  exact idx_expC c (h c hc) x hx

end Bounds

end GroupIso.W4Bridge
