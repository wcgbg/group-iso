import GroupIso.Deg2.W4Bridge.SimFam
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A module that is a direct sum of invariant blocks, as a tensor module of degree one

Linear algebra for the natural coordinates of the active factors in the local step of the proof of
`thm:deg3`. Not a numbered environment; all proved.

If the columns of matrices `C k` (`k ∈ ks`) together form a basis of `K^a`, and each `C k`
intertwines `A g` with `N k g` (`A g C k = C k N k g`), then the family `A` is simultaneously
similar to the block-diagonal family of the `N k`, written as the tensor module with one
single-factor component `[⟨k, false, 0⟩]` for each `k` (`simFam_blocks`). Dual families are
similar to dual families (`SimFam.dual`), and the block-diagonal family of the duals is the tensor
module with the components `[⟨k, true, 0⟩]` (`shapeMat_dualSingles`).
-/

namespace GroupIso.W4Bridge

open Matrix

section Join

variable {K : Type*} [CommRing K]

/-- The matrix with the columns of `X` followed by the columns of `Y`. -/
def joinM {a b c : ℕ} (X : Matrix (Fin a) (Fin b) K) (Y : Matrix (Fin a) (Fin c) K) :
    Matrix (Fin a) (Fin (b + c)) K :=
  Matrix.of fun i j => Sum.elim (X i) (Y i) (finSumFinEquiv.symm j)

theorem mul_joinM {a b c : ℕ} (A : Matrix (Fin a) (Fin a) K) (X : Matrix (Fin a) (Fin b) K)
    (Y : Matrix (Fin a) (Fin c) K) : A * joinM X Y = joinM (A * X) (A * Y) := by
  ext i j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  rcases s with x | y <;> simp [joinM, Matrix.mul_apply]

theorem joinM_mul_blockSum {a b c : ℕ} (X : Matrix (Fin a) (Fin b) K)
    (Y : Matrix (Fin a) (Fin c) K) (U : Matrix (Fin b) (Fin b) K) (V : Matrix (Fin c) (Fin c) K) :
    joinM X Y * blockSum U V = joinM (X * U) (Y * V) := by
  ext i j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  simp only [joinM, blockSum, Matrix.mul_apply, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [← finSumFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rcases s with x | y <;> simp [Matrix.fromBlocks, Matrix.mul_apply]

theorem range_joinM {a b c : ℕ} (X : Matrix (Fin a) (Fin b) K) (Y : Matrix (Fin a) (Fin c) K) :
    LinearMap.range (Matrix.mulVecLin (joinM X Y)) =
      LinearMap.range (Matrix.mulVecLin X) ⊔ LinearMap.range (Matrix.mulVecLin Y) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have e : (joinM X Y) *ᵥ v = X *ᵥ (fun x => v (finSumFinEquiv (Sum.inl x))) +
        Y *ᵥ (fun y => v (finSumFinEquiv (Sum.inr y))) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, joinM, Matrix.of_apply, Pi.add_apply]
      rw [← finSumFinEquiv.sum_comp]
      simp [Fintype.sum_sum_type]
    rw [Matrix.mulVecLin_apply, e]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  · refine sup_le ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨fun j => Sum.elim v 0 (finSumFinEquiv.symm j), ?_⟩
      funext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, joinM, Matrix.of_apply]
      rw [← finSumFinEquiv.sum_comp]
      simp [Fintype.sum_sum_type]
    · rintro _ ⟨v, rfl⟩
      refine ⟨fun j => Sum.elim 0 v (finSumFinEquiv.symm j), ?_⟩
      funext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, joinM, Matrix.of_apply]
      rw [← finSumFinEquiv.sum_comp]
      simp [Fintype.sum_sum_type]

end Join

section Blocks

variable {K : Type*} [Field K] {G : Type*} (p : ℕ) (nd : ℕ → ℕ)
  (N : (k : ℕ) → G → Matrix (Fin (nd k)) (Fin (nd k)) K)

/-- The component with the single natural factor `X_k`. -/
def single (k : ℕ) : Component := [⟨k, false, 0⟩]

/-- The component with the single dual factor `X_k^*`. -/
def dualSingle (k : ℕ) : Component := [⟨k, true, 0⟩]

theorem compDim_single (k : ℕ) : compDim nd (single k) = nd k := mul_one (nd k)

theorem kron_one_apply {m : ℕ} (F : Matrix (Fin m) (Fin m) K) (i j : Fin (m * 1)) :
    kron F (1 : Matrix (Fin 1) (Fin 1) K) i j = F (finCongr (mul_one m) i) (finCongr (mul_one m) j) := by
  obtain ⟨⟨x, u⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨x', u'⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hu : u = 0 := Subsingleton.elim _ _
  have hu' : u' = 0 := Subsingleton.elim _ _
  subst hu hu'
  have e : ∀ y : Fin m, finCongr (mul_one m) (finProdFinEquiv (y, (0 : Fin 1))) = y := fun y => by
    ext; simp [finProdFinEquiv]
  rw [kron_apply', e, e, Matrix.one_apply_eq, mul_one]

/-- The matrix `C k` with its columns indexed by the coordinates of `[⟨k, false, 0⟩]`. -/
def liftC {a k : ℕ} (C : Matrix (Fin a) (Fin (nd k)) K) :
    Matrix (Fin a) (Fin (compDim nd (single k))) K :=
  Matrix.of fun i j => C i (finCongr (compDim_single nd k) j)

/-- The columns of the `C k`, `k ∈ ks`, in order. -/
def joinL {a : ℕ} (C : (k : ℕ) → Matrix (Fin a) (Fin (nd k)) K) :
    (ks : List ℕ) → Matrix (Fin a) (Fin (shapeDim nd (ks.map single))) K
  | [] => 0
  | k :: ks => joinM (liftC nd (C k)) (joinL C ks)

theorem range_liftC {a k : ℕ} (C : Matrix (Fin a) (Fin (nd k)) K) :
    LinearMap.range (Matrix.mulVecLin (liftC nd C)) = LinearMap.range (Matrix.mulVecLin C) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨fun j => v ((finCongr (compDim_single nd k)).symm j), ?_⟩
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, liftC, Matrix.of_apply]
    exact (Fintype.sum_equiv (finCongr (compDim_single nd k)) _ _ (fun j => by simp)).symm
  · rintro _ ⟨v, rfl⟩
    refine ⟨fun j => v (finCongr (compDim_single nd k) j), ?_⟩
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, liftC, Matrix.of_apply]
    exact Fintype.sum_equiv (finCongr (compDim_single nd k)) _ _ (fun j => by simp)

theorem range_joinL {a : ℕ} (C : (k : ℕ) → Matrix (Fin a) (Fin (nd k)) K) :
    ∀ ks : List ℕ, LinearMap.range (Matrix.mulVecLin (joinL nd C ks)) =
      ⨆ k ∈ ks, LinearMap.range (Matrix.mulVecLin (C k))
  | [] => by
    simp only [joinL, List.not_mem_nil, iSup_false, iSup_bot]
    rw [eq_bot_iff]
    rintro _ ⟨v, rfl⟩
    simp
  | k :: ks => by
    change LinearMap.range (Matrix.mulVecLin (joinM (liftC nd (C k)) (joinL nd C ks))) = _
    rw [range_joinM, range_joinL C ks, range_liftC]
    simp [List.mem_cons, iSup_or, iSup_sup_eq]

/-- The intertwining of the joined columns. -/
theorem mul_joinL {a : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (C : (k : ℕ) → Matrix (Fin a) (Fin (nd k)) K) (g : G) :
    ∀ ks : List ℕ, (∀ k ∈ ks, A * C k = C k * N k g) →
      A * joinL nd C ks = joinL nd C ks * shapeMat p nd (fun k => N k g) (ks.map single)
  | [], _ => by ext i j; exact j.elim0
  | k :: ks, h => by
    change A * joinM (liftC nd (C k)) (joinL nd C ks) =
      joinM (liftC nd (C k)) (joinL nd C ks) * GroupIso.blockSum
        (compMat p nd (fun k => N k g) (single k)) (shapeMat p nd (fun k => N k g) (ks.map single))
    rw [mul_joinM, joinM_mul_blockSum,
      mul_joinL A C g ks fun k' hk' => h k' (List.mem_cons_of_mem _ hk')]
    congr 1
    have hk := h k (List.mem_cons_self ..)
    ext i j
    have e := congrFun (congrFun hk i) (finCongr (compDim_single nd k) j)
    simp only [Matrix.mul_apply] at e
    change ∑ y, A i y * C k y (finCongr (compDim_single nd k) j) =
      ∑ y, C k i (finCongr (compDim_single nd k) y) *
        GroupIso.kron (factorMat p nd (fun k => N k g) ⟨k, false, 0⟩) 1 y j
    rw [e]
    refine (Fintype.sum_equiv (finCongr (compDim_single nd k)).symm _ _ (fun y => ?_))
    erw [kron_one_apply]
    simp only [factorMat, Bool.false_eq_true, ↓reduceIte, pow_zero, pow_one, Matrix.map_id']
    congr 2

/-- **A direct sum of invariant blocks is similar to the block-diagonal family.** If the columns
of the `C k` (`k ∈ ks`) span `K^a`, there are `a` of them, and `A g C k = C k N k g`, then `A` is
similar to the tensor module of the single-factor components `[⟨k, false, 0⟩]`. -/
theorem simFam_blocks {a : ℕ} (A : G → Matrix (Fin a) (Fin a) K)
    (C : (k : ℕ) → Matrix (Fin a) (Fin (nd k)) K) (ks : List ℕ)
    (hC : ∀ k ∈ ks, ∀ g, A g * C k = C k * N k g)
    (hspan : ⨆ k ∈ ks, LinearMap.range (Matrix.mulVecLin (C k)) = ⊤)
    (hdim : shapeDim nd (ks.map single) = a) :
    SimFam A (fun g => shapeMat p nd (fun k => N k g) (ks.map single)) := by
  set J := joinL nd C ks
  have hsurj : Function.Surjective (Matrix.mulVecLin J) := by
    rw [← LinearMap.range_eq_top, range_joinL nd C ks, hspan]
  have hinj : Function.Injective (Matrix.mulVecLin J) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])).2 hsurj
  let e := LinearEquiv.ofBijective (Matrix.mulVecLin J) ⟨hinj, hsurj⟩
  set P := LinearMap.toMatrix' e.symm.toLinearMap
  have hPJ : P * J = 1 := by
    rw [← LinearMap.toMatrix'_toLin' J, ← LinearMap.toMatrix'_comp]
    rw [show e.symm.toLinearMap.comp (Matrix.toLin' J) = LinearMap.id from
      LinearMap.ext fun v => e.symm_apply_apply v]
    exact LinearMap.toMatrix'_id
  have hJP : J * P = 1 := by
    rw [← LinearMap.toMatrix'_toLin' J, ← LinearMap.toMatrix'_comp]
    rw [show (Matrix.toLin' J).comp e.symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun v => e.apply_symm_apply v]
    exact LinearMap.toMatrix'_id
  refine ⟨P, J, hPJ, hJP, fun g => ?_⟩
  have h := mul_joinL p nd N (A g) C g ks fun k hk => hC k hk g
  calc P * A g = P * A g * (J * P) := by rw [hJP, Matrix.mul_one]
    _ = P * (A g * J) * P := by simp only [Matrix.mul_assoc]
    _ = P * (J * shapeMat p nd (fun k => N k g) (ks.map single)) * P := by rw [h]
    _ = shapeMat p nd (fun k => N k g) (ks.map single) * P := by
      rw [← Matrix.mul_assoc P J, hPJ, Matrix.one_mul]

/-- **Dual families of similar families are similar.** -/
theorem SimFam.dual {n m : ℕ} {A : G → Matrix (Fin n) (Fin n) K}
    {B : G → Matrix (Fin m) (Fin m) K} (hB : ∀ g, IsUnit (B g).det) (h : SimFam A B) :
    SimFam (fun g => ((A g)⁻¹)ᵀ) (fun g => ((B g)⁻¹)ᵀ) := by
  obtain ⟨P, Q, hPQ, hQP, hA⟩ := h
  have hAinv : ∀ g, (A g)⁻¹ = Q * (B g)⁻¹ * P := fun g => by
    refine Matrix.inv_eq_left_inv ?_
    have hAQ : A g = Q * B g * P := by
      rw [Matrix.mul_assoc, ← hA, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
    rw [hAQ]
    calc Q * (B g)⁻¹ * P * (Q * B g * P) = Q * (B g)⁻¹ * (P * Q) * B g * P := by
          simp only [Matrix.mul_assoc]
      _ = Q * P := by
          rw [hPQ, Matrix.mul_one, Matrix.mul_assoc Q, Matrix.nonsing_inv_mul _ (hB g),
            Matrix.mul_one]
      _ = 1 := hQP
  refine ⟨Qᵀ, Pᵀ, ?_, ?_, fun g => ?_⟩
  · rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  · simp only
    rw [hAinv, Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.transpose_mul, hPQ, Matrix.transpose_one, Matrix.one_mul]

theorem transpose_blockSum {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) : (GroupIso.blockSum A B)ᵀ = GroupIso.blockSum Aᵀ Bᵀ := by
  simp only [GroupIso.blockSum, Matrix.reindex_apply, Matrix.transpose_submatrix,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero]

theorem blockSum_inv {a b : ℕ} {X : Matrix (Fin a) (Fin a) K} {Y : Matrix (Fin b) (Fin b) K}
    (hX : X⁻¹ * X = 1) (hY : Y⁻¹ * Y = 1) :
    (GroupIso.blockSum X Y)⁻¹ = GroupIso.blockSum X⁻¹ Y⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [← GroupIso.blockSum_mul, hX, hY, GroupIso.blockSum_one])

theorem compMat_single (M : (k : ℕ) → Matrix (Fin (nd k)) (Fin (nd k)) K) (k : ℕ) :
    compMat p nd M (single k) = Matrix.reindex (finCongr (compDim_single nd k).symm)
      (finCongr (compDim_single nd k).symm) (M k) := by
  ext i j
  change GroupIso.kron (factorMat p nd M ⟨k, false, 0⟩) 1 i j = _
  erw [kron_one_apply]
  simp [factorMat]
  rfl

theorem compMat_dualSingle (M : (k : ℕ) → Matrix (Fin (nd k)) (Fin (nd k)) K) (k : ℕ) :
    compMat p nd M (dualSingle k) = Matrix.reindex (finCongr (compDim_single nd k).symm)
      (finCongr (compDim_single nd k).symm) ((M k)⁻¹)ᵀ := by
  ext i j
  change GroupIso.kron (factorMat p nd M ⟨k, true, 0⟩) 1 i j = _
  erw [kron_one_apply]
  simp [factorMat]
  rfl

theorem compMat_single_inv_mul (M : (k : ℕ) → Matrix (Fin (nd k)) (Fin (nd k)) K) (k : ℕ)
    (hM : (M k)⁻¹ * M k = 1) :
    (compMat p nd M (single k))⁻¹ * compMat p nd M (single k) = 1 := by
  rw [compMat_single, Matrix.inv_reindex]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hM, Matrix.submatrix_one_equiv]

theorem singles_inv_mul (ks : List ℕ) (g : G) (hN : ∀ k, (N k g)⁻¹ * N k g = 1) :
    (shapeMat p nd (fun k => N k g) (ks.map single))⁻¹ *
      shapeMat p nd (fun k => N k g) (ks.map single) = 1 := by
  induction ks with
  | nil => ext i; exact i.elim0
  | cons k ks ih =>
    change (GroupIso.blockSum (compMat p nd (fun k => N k g) (single k))
        (shapeMat p nd (fun k => N k g) (ks.map single)))⁻¹ *
      GroupIso.blockSum (compMat p nd (fun k => N k g) (single k))
        (shapeMat p nd (fun k => N k g) (ks.map single)) = 1
    have hc := compMat_single_inv_mul p nd (fun k => N k g) k (hN k)
    rw [blockSum_inv hc ih, ← GroupIso.blockSum_mul, hc, ih, GroupIso.blockSum_one]

/-- **The dual of the block-diagonal family** is similar to the tensor module of the dual
single-factor components. -/
theorem simFam_dualSingles (ks : List ℕ) (hN : ∀ k g, (N k g)⁻¹ * N k g = 1) :
    SimFam (fun g => ((shapeMat p nd (fun k => N k g) (ks.map single))⁻¹)ᵀ)
      (fun g => shapeMat p nd (fun k => N k g) (ks.map dualSingle)) := by
  induction ks with
  | nil => exact SimFam.of_empty rfl rfl _ _
  | cons k ks ih =>
    have e : ∀ g, ((shapeMat p nd (fun k => N k g) ((k :: ks).map single))⁻¹)ᵀ =
        GroupIso.blockSum ((compMat p nd (fun k => N k g) (single k))⁻¹)ᵀ
          ((shapeMat p nd (fun k => N k g) (ks.map single))⁻¹)ᵀ := fun g => by
      change ((GroupIso.blockSum (compMat p nd (fun k => N k g) (single k))
        (shapeMat p nd (fun k => N k g) (ks.map single)))⁻¹)ᵀ = _
      rw [blockSum_inv (compMat_single_inv_mul p nd (fun k => N k g) k (hN k g))
        (singles_inv_mul p nd N ks g fun k => hN k g), transpose_blockSum]
    refine (SimFam.of_eq e).trans (SimFam.blockSum ?_ ih)
    have h1 : SimFam (fun g => ((compMat p nd (fun k => N k g) (single k))⁻¹)ᵀ)
        (fun g => ((N k g)⁻¹)ᵀ) := by
      refine SimFam.symm (SimFam.of_reindex (A := fun g => ((N k g)⁻¹)ᵀ)
        (finCongr (compDim_single nd k).symm) fun g => ?_)
      rw [compMat_single, Matrix.inv_reindex, Matrix.transpose_reindex]
    have h2 : SimFam (fun g => ((N k g)⁻¹)ᵀ)
        (fun g => compMat p nd (fun k => N k g) (dualSingle k)) :=
      SimFam.of_reindex (finCongr (compDim_single nd k).symm) fun g => by
        rw [compMat_dualSingle]
        rfl
    exact h1.trans h2

theorem shapeMat_replicate_nil (n : ℕ) (g : G) :
    shapeMat p nd (fun k => N k g) (List.replicate n []) = 1 := by
  induction n with
  | zero => ext i; exact i.elim0
  | succ n ih =>
    change GroupIso.blockSum (compMat p nd (fun k => N k g) []) (shapeMat p nd (fun k => N k g)
      (List.replicate n [])) = 1
    rw [ih]
    exact GroupIso.blockSum_one

theorem shapeDim_replicate_nil (n : ℕ) : shapeDim nd (List.replicate n []) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change compDim nd [] + shapeDim nd (List.replicate n []) = n + 1
    rw [ih]
    simp [compDim]
    omega

/-- **A trivial family is the tensor module of `n` empty components** (fixed copies). -/
theorem simFam_one_replicate {n : ℕ} :
    SimFam (fun _ : G => (1 : Matrix (Fin n) (Fin n) K))
      (fun g => shapeMat p nd (fun k => N k g) (List.replicate n [])) :=
  SimFam.of_reindex (finCongr (shapeDim_replicate_nil nd n).symm) fun g => by
    rw [shapeMat_replicate_nil, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

end Blocks

end GroupIso.W4Bridge
