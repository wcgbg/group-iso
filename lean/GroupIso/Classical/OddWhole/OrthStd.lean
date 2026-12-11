import GroupIso.Classical.OddWhole.OrthBlock

/-!
# Orthogonal factors: standard coordinates and the elements of the proof

Helpers for `GroupIso.Classical.odd_whole_hom_orthogonal` (`family:odd-whole-hom`). In coordinates
`V = E ⊕ E^∨ ⊕ Z` (`OrthBlock.lean`) the standard polar Gram matrix is
`stdB = [[0, I, 0], [I, 0, 0], [0, 0, H]]` (`family:odd-whole-hom`). The elements used in the proof:

* the Levi `leviGL g = diag(g, g^{-t}, 1)`, `g ∈ GL(m, K)`;
* the radical `radM H Y C = [[1, C, YᵀH], [0, 1, 0], [0, -Y, 1]]` with `C + Cᵀ + YᵀHY = 0`
  (`family:odd-whole-hom`, where `X = YᵀH` and `C = B - ½ X H⁻¹ Xᵀ`, `B` alternating); its group law
  is `(Y, C)(Y', C') = (Y + Y', C + C' - YᵀHY')`, so the centre is `radM H 0 B`, `B` alternating;
* the opposite radical `oradM` (the same with `E` and `F` interchanged);
* `wM J = [[0, J, 0], [J, 0, 0], [0, 0, 1]]` with `Jᵀ = -J`, `J² = -1`, an isometry interchanging
  `E` and `E^∨` (`family:odd-whole-hom`), with `w² = diag(-1, -1, 1)` in the Levi.

All of them lie in `Ω(Q) = [O(Q), O(Q)]` for a form `Q` with polar Gram matrix `stdB`
(`leviGL_mem_omegaG`, `radGL_mem_omegaG`, `oradGL_mem_omegaG`, `wGL_mem_omegaG`): Levi elements of
determinant one are products of commutators in `GL(m, K)`, the radical elements are commutators
with `diag(-1, -1, 1)` and with diagonal Levi elements, and `w = u(0, J) v(0, J) u(0, J)`. All
proved.
-/

namespace GroupIso.Classical.P6Orth

open Matrix GroupIso.Classical
open scoped commutatorElement

/-! ## Membership in `O(Q)` and `Ω(Q)` -/

section Membership

variable {K : Type} [Field K] {n : ℕ}

/-- The polar form in terms of the polar Gram matrix. -/
theorem polar_eq_dot (Q : QuadraticForm K (Fin n → K)) (x y : Fin n → K) :
    QuadraticMap.polar Q x y = x ⬝ᵥ polarMat Q *ᵥ y := by
  rw [polarMat_eq, ← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']
  rfl

/-- An invertible matrix preserving the polar Gram matrix is an isometry (in characteristic not
two). -/
theorem mem_oG_of_gram (h2 : (2 : K) ≠ 0) (Q : QuadraticForm K (Fin n → K)) (g : GL (Fin n) K)
    (hg : ((g : Matrix (Fin n) (Fin n) K))ᵀ * polarMat Q * g = polarMat Q) : g ∈ oG Q := by
  intro v
  have key : ∀ x : Fin n → K, (2 : K) * Q x = x ⬝ᵥ polarMat Q *ᵥ x := fun x => by
    rw [← polar_eq_dot, QuadraticMap.polar_self, two_smul, two_mul]
  have hdot : ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) ⬝ᵥ polarMat Q *ᵥ
      ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) =
      v ⬝ᵥ (((g : Matrix (Fin n) (Fin n) K))ᵀ * polarMat Q * (g : Matrix (Fin n) (Fin n) K)) *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v,
      Matrix.vecMul_transpose]
  have h := key ((g : Matrix (Fin n) (Fin n) K) *ᵥ v)
  rw [hdot, hg, ← key] at h
  exact mul_left_cancel₀ h2 h

/-- `Ω(Q)` is normalized by `O(Q)`. -/
theorem conj_mem_omegaG (Q : QuadraticForm K (Fin n → K)) {s x : GL (Fin n) K} (hs : s ∈ oG Q)
    (hx : x ∈ omegaG Q) : s * x * s⁻¹ ∈ omegaG Q := by
  have hmap : (oG Q).map (MulAut.conj s).toMonoidHom = oG Q := by
    ext y
    constructor
    · rintro ⟨y', hy', rfl⟩
      exact (oG Q).mul_mem ((oG Q).mul_mem hs hy') ((oG Q).inv_mem hs)
    · intro hy
      refine ⟨s⁻¹ * y * s, (oG Q).mul_mem ((oG Q).mul_mem ((oG Q).inv_mem hs) hy) hs, ?_⟩
      simp [MulAut.conj_apply, mul_assoc]
  have hΩ : (omegaG Q).map (MulAut.conj s).toMonoidHom = omegaG Q := by
    rw [omegaG, Subgroup.map_commutator, hmap]
  rw [← hΩ]
  exact ⟨x, hx, by simp [MulAut.conj_apply]⟩

/-- A commutator of isometries lies in `Ω`. -/
theorem commutator_mem_omegaG (Q : QuadraticForm K (Fin n → K)) {a b : GL (Fin n) K}
    (ha : a ∈ oG Q) (hb : b ∈ oG Q) : ⁅a, b⁆ ∈ omegaG Q :=
  Subgroup.commutator_mem_commutator ha hb

end Membership

/-! ## `SL(m, K)` lies in the commutator subgroup of `GL(m, K)` -/

section SL

variable {K : Type} [Field K] {m : ℕ}

/-- A diagonal invertible matrix. -/
noncomputable def diagGL (d : Fin m → K) (hd : ∀ i, d i ≠ 0) : GL (Fin m) K :=
  ⟨Matrix.diagonal d, Matrix.diagonal fun i => (d i)⁻¹,
    by rw [Matrix.diagonal_mul_diagonal]; simp [hd],
    by rw [Matrix.diagonal_mul_diagonal]; simp [hd]⟩

@[simp] theorem diagGL_coe (d : Fin m → K) (hd : ∀ i, d i ≠ 0) :
    (diagGL d hd : Matrix (Fin m) (Fin m) K) = Matrix.diagonal d := rfl

@[simp] theorem diagGL_inv_coe (d : Fin m → K) (hd : ∀ i, d i ≠ 0) :
    ((diagGL d hd)⁻¹ : GL (Fin m) K) = Matrix.diagonal fun i => (d i)⁻¹ := rfl

/-- The permutation matrix of `π`, invertible. -/
noncomputable def permGL (π : Equiv.Perm (Fin m)) : GL (Fin m) K :=
  ⟨π.permMatrix K, π⁻¹.permMatrix K,
    by rw [← Matrix.permMatrix_mul]; simp,
    by rw [← Matrix.permMatrix_mul]; simp⟩

/-- The transvection `1 + c E_ij`, invertible. -/
noncomputable def tGL {i j : Fin m} (hij : i ≠ j) (c : K) : GL (Fin m) K :=
  ⟨Matrix.transvection i j c, Matrix.transvection i j (-c),
    by rw [Matrix.transvection_mul_transvection_same _ _ hij, add_neg_cancel,
      Matrix.transvection_zero],
    by rw [Matrix.transvection_mul_transvection_same _ _ hij, neg_add_cancel,
      Matrix.transvection_zero]⟩

/-- `D (1 + c E_ij) D⁻¹ = 1 + d_i c d_j⁻¹ E_ij` for diagonal `D`. -/
theorem diag_transvection_diag (d : Fin m → K) (i j : Fin m) (c : K) :
    Matrix.diagonal d * Matrix.transvection i j c * Matrix.diagonal (fun l => (d l)⁻¹) =
      Matrix.diagonal (fun l => d l * (d l)⁻¹) + Matrix.single i j (d i * c * (d j)⁻¹) := by
  rw [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext p q
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; ring
  · simp

theorem permMatrix_apply' (σ : Equiv.Perm (Fin m)) (p r : Fin m) :
    σ.permMatrix K p r = if σ p = r then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]

/-- `P_σ diag(v) P_σ⁻¹ = diag(v ∘ σ)`. -/
theorem perm_diag_perm (σ : Equiv.Perm (Fin m)) (v : Fin m → K) :
    σ.permMatrix K * Matrix.diagonal v * σ⁻¹.permMatrix K = Matrix.diagonal (v ∘ σ) := by
  ext p q
  simp only [Matrix.mul_apply, permMatrix_apply', Matrix.diagonal_apply, Function.comp_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : p = q <;> simp [h]

/-- A transvection lies in the commutator subgroup of `GL(m, K)` (characteristic not two). -/
theorem tGL_mem_commutator (h2 : (2 : K) ≠ 0) {i j : Fin m} (hij : i ≠ j) (c : K) :
    tGL hij c ∈ ⁅(⊤ : Subgroup (GL (Fin m) K)), (⊤ : Subgroup (GL (Fin m) K))⁆ := by
  set d : Fin m → K := Function.update 1 i (-1) with hd
  have hd0 : ∀ l, d l ≠ 0 := fun l => by
    by_cases h : l = i
    · subst h; simp [hd]
    · simp [hd, h]
  have hdi : d i = -1 := by simp [hd]
  have hdj : d j = 1 := by simp [hd, Ne.symm hij]
  have hmem := Subgroup.commutator_mem_commutator (Subgroup.mem_top (diagGL d hd0))
    (Subgroup.mem_top (tGL hij (-(c / 2))))
  convert hmem using 1
  apply Units.ext
  simp only [commutatorElement_def, Units.val_mul, diagGL_coe, diagGL_inv_coe]
  change Matrix.transvection i j c = Matrix.diagonal d * Matrix.transvection i j (-(c / 2)) *
    Matrix.diagonal (fun l => (d l)⁻¹) * Matrix.transvection i j (-(-(c / 2)))
  rw [diag_transvection_diag, hdi, hdj]
  have h1 : Matrix.diagonal (fun l => d l * (d l)⁻¹) = (1 : Matrix (Fin m) (Fin m) K) := by
    rw [← Matrix.diagonal_one]; congr 1; funext l; exact mul_inv_cancel₀ (hd0 l)
  rw [h1, show (1 : Matrix (Fin m) (Fin m) K) + Matrix.single i j (-1 * -(c / 2) * 1⁻¹) =
    Matrix.transvection i j (c / 2) by simp [Matrix.transvection],
    Matrix.transvection_mul_transvection_same _ _ hij]
  congr 1
  field_simp
  ring

/-- `diag(a at i, a⁻¹ at j)` lies in the commutator subgroup of `GL(m, K)`. -/
theorem diag2_mem_commutator {i j : Fin m} (hij : i ≠ j) {a : K} (ha : a ≠ 0) :
    Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.diag2n hij a ha) ∈
      ⁅(⊤ : Subgroup (GL (Fin m) K)), (⊤ : Subgroup (GL (Fin m) K))⁆ := by
  set d : Fin m → K := Function.update 1 i a with hd
  have hd0 : ∀ l, d l ≠ 0 := fun l => by
    by_cases h : l = i
    · subst h; simp [hd, ha]
    · simp [hd, h]
  have hmem := Subgroup.commutator_mem_commutator (Subgroup.mem_top (diagGL d hd0))
    (Subgroup.mem_top (permGL (K := K) (Equiv.swap i j)))
  convert hmem using 1
  apply Units.ext
  simp only [commutatorElement_def, Units.val_mul, diagGL_coe, diagGL_inv_coe]
  change Matrix.diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) =
    Matrix.diagonal d * (Equiv.swap i j).permMatrix K * Matrix.diagonal (fun l => (d l)⁻¹) *
      (Equiv.swap i j)⁻¹.permMatrix K
  rw [Matrix.mul_assoc (Matrix.diagonal d * _), Matrix.mul_assoc, ← Matrix.mul_assoc
    ((Equiv.swap i j).permMatrix K), perm_diag_perm, Matrix.diagonal_mul_diagonal]
  congr 1
  funext l
  simp only [Function.comp_apply, hd]
  by_cases hli : l = i
  · subst hli; simp [Equiv.swap_apply_left, Ne.symm hij]
  · by_cases hlj : l = j
    · subst hlj; simp [Equiv.swap_apply_right, hli]
    · simp [Equiv.swap_apply_of_ne_of_ne hli hlj, hli, hlj]

/-- `SL(m, K)` lies in the commutator subgroup of `GL(m, K)` (characteristic not two, `m ≥ 2`). -/
theorem slG_le_commutator (h2 : (2 : K) ≠ 0) (hm : 2 ≤ m) :
    slG K m ≤ ⁅(⊤ : Subgroup (GL (Fin m) K)), (⊤ : Subgroup (GL (Fin m) K))⁆ := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  intro g hg
  have hdet : (g : Matrix (Fin m) (Fin m) K).det = 1 := by
    have := (MonoidHom.mem_ker).1 hg
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val this
  set M : Matrix.SpecialLinearGroup (Fin m) K := ⟨g, hdet⟩
  have hgM : g = Matrix.SpecialLinearGroup.toGL M := Units.ext rfl
  rw [hgM]
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction'
    (fun M => Matrix.SpecialLinearGroup.toGL M ∈
      ⁅(⊤ : Subgroup (GL (Fin m) K)), (⊤ : Subgroup (GL (Fin m) K))⁆) M
    (fun i j hij c hc => diag2_mem_commutator hij hc) (fun i j hij a => ?_)
    (fun A B hA hB => by rw [map_mul]; exact Subgroup.mul_mem _ hA hB)
  convert tGL_mem_commutator h2 hij a using 1
  exact Units.ext (Matrix.SpecialLinearGroup.transvection_coe hij a)

end SL

/-! ## The standard form and its elements -/

section Elements

variable {K : Type} [Field K] {m k n : ℕ} (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

/-- The polar Gram matrix `[[0, I, 0], [I, 0, 0], [0, 0, H]]` of the standard form (`family:odd-whole-hom`). -/
def stdB (H : Matrix (Fin k) (Fin k) K) : Matrix (Fin n) (Fin n) K := mk9 σ 0 1 0 1 0 0 0 0 H

/-- The Levi element `diag(g, g^{-t}, 1)`. -/
def leviM (g : GL (Fin m) K) : Matrix (Fin n) (Fin n) K :=
  mk9 σ (g : Matrix (Fin m) (Fin m) K) 0 0 0 (((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀ
    0 0 0 1

theorem leviM_one : leviM σ (1 : GL (Fin m) K) = 1 := by
  rw [leviM, mk9_one (σ := σ)]
  simp

theorem leviM_mul (g h : GL (Fin m) K) : leviM σ (g * h) = leviM σ g * leviM σ h := by
  rw [leviM, leviM, leviM, mk9_mul]
  simp [Matrix.transpose_mul]

/-- The Levi `GL(m, K) → GL(n, K)`, `g ↦ diag(g, g^{-t}, 1)`. -/
def leviGL : GL (Fin m) K →* GL (Fin n) K where
  toFun g := ⟨leviM σ g, leviM σ g⁻¹, by rw [← leviM_mul, mul_inv_cancel, leviM_one],
    by rw [← leviM_mul, inv_mul_cancel, leviM_one]⟩
  map_one' := Units.ext (leviM_one σ)
  map_mul' g h := Units.ext (leviM_mul σ g h)

@[simp] theorem leviGL_coe (g : GL (Fin m) K) :
    (leviGL σ g : Matrix (Fin n) (Fin n) K) = leviM σ g := rfl

/-- The radical element `u(Y, C) = [[1, C, YᵀH], [0, 1, 0], [0, -Y, 1]]` (`family:odd-whole-hom`). -/
def radM (H : Matrix (Fin k) (Fin k) K) (Y : Matrix (Fin k) (Fin m) K)
    (C : Matrix (Fin m) (Fin m) K) : Matrix (Fin n) (Fin n) K :=
  mk9 σ 1 C (Yᵀ * H) 0 1 0 0 (-Y) 1

/-- The opposite radical element `v(Y, C)` (`E` and `F` interchanged). -/
def oradM (H : Matrix (Fin k) (Fin k) K) (Y : Matrix (Fin k) (Fin m) K)
    (C : Matrix (Fin m) (Fin m) K) : Matrix (Fin n) (Fin n) K :=
  mk9 σ 1 0 0 C 1 (Yᵀ * H) (-Y) 0 1

/-- The isometry interchanging `E` and `F`. -/
def sM : Matrix (Fin n) (Fin n) K := mk9 σ 0 1 0 1 0 0 0 0 1

/-- The element `w = [[0, J, 0], [J, 0, 0], [0, 0, 1]]`. -/
def wM (J : Matrix (Fin m) (Fin m) K) : Matrix (Fin n) (Fin n) K := mk9 σ 0 J 0 J 0 0 0 0 1

variable (H : Matrix (Fin k) (Fin k) K)

theorem radM_mul (Y Y' : Matrix (Fin k) (Fin m) K) (C C' : Matrix (Fin m) (Fin m) K) :
    radM σ H Y C * radM σ H Y' C' = radM σ H (Y + Y') (C + C' - Yᵀ * H * Y') := by
  rw [radM, radM, radM, mk9_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_neg, Matrix.transpose_add, Matrix.add_mul, neg_add_rev]
  congr 1 <;> abel

theorem oradM_mul (Y Y' : Matrix (Fin k) (Fin m) K) (C C' : Matrix (Fin m) (Fin m) K) :
    oradM σ H Y C * oradM σ H Y' C' = oradM σ H (Y + Y') (C + C' - Yᵀ * H * Y') := by
  rw [oradM, oradM, oradM, mk9_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_neg, Matrix.transpose_add, Matrix.add_mul, neg_add_rev]
  congr 1 <;> abel

theorem radM_zero : radM σ H (0 : Matrix (Fin k) (Fin m) K) 0 = 1 := by
  rw [radM, mk9_one (σ := σ)]; simp

theorem oradM_zero : oradM σ H (0 : Matrix (Fin k) (Fin m) K) 0 = 1 := by
  rw [oradM, mk9_one (σ := σ)]; simp

theorem sM_mul_sM : sM σ * sM σ = (1 : Matrix (Fin n) (Fin n) K) := by
  rw [sM, mk9_mul, mk9_one (σ := σ)]; simp

/-- The radical element as an invertible matrix. -/
def radGL (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K) : GL (Fin n) K :=
  ⟨radM σ H Y C, radM σ H (-Y) (-C - Yᵀ * H * Y),
    by rw [radM_mul]; convert radM_zero σ H using 2 <;> simp; abel,
    by rw [radM_mul]; convert radM_zero σ H using 2 <;> simp; abel⟩

/-- The opposite radical element as an invertible matrix. -/
def oradGL (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K) : GL (Fin n) K :=
  ⟨oradM σ H Y C, oradM σ H (-Y) (-C - Yᵀ * H * Y),
    by rw [oradM_mul]; convert oradM_zero σ H using 2 <;> simp; abel,
    by rw [oradM_mul]; convert oradM_zero σ H using 2 <;> simp; abel⟩

@[simp] theorem radGL_coe (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K) :
    (radGL σ H Y C : Matrix (Fin n) (Fin n) K) = radM σ H Y C := rfl

@[simp] theorem oradGL_coe (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K) :
    (oradGL σ H Y C : Matrix (Fin n) (Fin n) K) = oradM σ H Y C := rfl

theorem radGL_mul (Y Y' : Matrix (Fin k) (Fin m) K) (C C' : Matrix (Fin m) (Fin m) K) :
    radGL σ H Y C * radGL σ H Y' C' = radGL σ H (Y + Y') (C + C' - Yᵀ * H * Y') :=
  Units.ext (radM_mul σ H Y Y' C C')

theorem oradGL_mul (Y Y' : Matrix (Fin k) (Fin m) K) (C C' : Matrix (Fin m) (Fin m) K) :
    oradGL σ H Y C * oradGL σ H Y' C' = oradGL σ H (Y + Y') (C + C' - Yᵀ * H * Y') :=
  Units.ext (oradM_mul σ H Y Y' C C')

/-- The plain swap as an invertible matrix. -/
def sGL : GL (Fin n) K := ⟨sM σ, sM σ, sM_mul_sM σ, sM_mul_sM σ⟩

/-- The element `w`, invertible when `J² = -1`. -/
def wGL (J : Matrix (Fin m) (Fin m) K) (hJ2 : J * J = -1) : GL (Fin n) K :=
  ⟨wM σ J, wM σ (-J),
    by rw [wM, wM, mk9_mul, mk9_one (σ := σ)]; simp [hJ2],
    by rw [wM, wM, mk9_mul, mk9_one (σ := σ)]; simp [hJ2]⟩

@[simp] theorem wGL_coe (J : Matrix (Fin m) (Fin m) K) (hJ2 : J * J = -1) :
    (wGL σ J hJ2 : Matrix (Fin n) (Fin n) K) = wM σ J := rfl

/-! ### Isometries -/

theorem leviM_iso (g : GL (Fin m) K) : (leviM σ g)ᵀ * stdB σ H * leviM σ g = stdB σ H := by
  rw [leviM, stdB, mk9_transpose, mk9_mul, mk9_mul]
  have h1 : ((g : Matrix (Fin m) (Fin m) K))ᵀ * (((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀ
      = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  have h2 : (((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀᵀ * (g : Matrix (Fin m) (Fin m) K)
      = 1 := by
    rw [Matrix.transpose_transpose, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [Matrix.transpose_zero, Matrix.transpose_one, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.transpose_transpose] at h2 ⊢
  rw [h1, h2]

theorem radM_iso (hH : Hᵀ = H) (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K)
    (hC : Cᵀ + C + Yᵀ * H * Y = 0) :
    (radM σ H Y C)ᵀ * stdB σ H * radM σ H Y C = stdB σ H := by
  rw [radM, stdB, mk9_transpose, mk9_mul, mk9_mul]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_neg,
    Matrix.transpose_mul, hH, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_transpose]
  congr 1
  · simp
  · rw [neg_neg, add_comm C]; exact hC
  · exact add_neg_cancel _
  · exact add_neg_cancel _

theorem sM_iso : (sM σ)ᵀ * stdB σ H * sM σ = stdB σ H := by
  rw [sM, stdB, mk9_transpose, mk9_mul, mk9_mul]
  simp

theorem oradM_eq_conj (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K) :
    oradM σ H Y C = sM σ * radM σ H Y C * sM σ := by
  rw [oradM, sM, radM, mk9_mul, mk9_mul]
  simp

theorem wM_iso (J : Matrix (Fin m) (Fin m) K) (hJt : Jᵀ = -J) (hJ2 : J * J = -1) :
    (wM σ J)ᵀ * stdB σ H * wM σ J = stdB σ H := by
  rw [wM, stdB, mk9_transpose, mk9_mul, mk9_mul]
  simp [hJt, hJ2]

end Elements

/-! ## The elements lie in `Ω(Q)` -/

section Omega

variable {K : Type} [Field K] {m k n : ℕ} (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)
  (H : Matrix (Fin k) (Fin k) K) (Q : QuadraticForm K (Fin n → K))

/-- The diagonal sign change `diag(1, …, -1, …, 1)` at `i`. -/
noncomputable def signGL (i : Fin m) : GL (Fin m) K :=
  ⟨Matrix.diagonal (Function.update 1 i (-1)), Matrix.diagonal (Function.update 1 i (-1)),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext l
       by_cases h : l = i <;> simp [h],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext l
       by_cases h : l = i <;> simp [h]⟩

theorem signGL_inv (i : Fin m) : (signGL (K := K) i)⁻¹ = signGL i := by
  apply Units.ext; rfl

/-- `ℓ(g) u(Y, C) ℓ(g)⁻¹ = u(Y gᵀ, g C gᵀ)`. -/
theorem levi_conj_rad (g : GL (Fin m) K) (Y : Matrix (Fin k) (Fin m) K)
    (C : Matrix (Fin m) (Fin m) K) :
    leviGL σ g * radGL σ H Y C * (leviGL σ g)⁻¹ =
      radGL σ H (Y * ((g : Matrix (Fin m) (Fin m) K))ᵀ)
        ((g : Matrix (Fin m) (Fin m) K) * C * ((g : Matrix (Fin m) (Fin m) K))ᵀ) := by
  apply Units.ext
  rw [← map_inv]
  simp only [Units.val_mul, leviGL_coe, radGL_coe, leviM, radM, mk9_mul, inv_inv]
  have h1 : ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ * (g : Matrix (Fin m) (Fin m) K)ᵀ
      = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]
  have h2 : (g : Matrix (Fin m) (Fin m) K) * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
      = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, h1, h2, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.neg_mul]

variable {σ H Q}
variable (h2 : (2 : K) ≠ 0) (hQ : polarMat Q = stdB σ H)
include h2 hQ

theorem leviGL_mem_oG (g : GL (Fin m) K) : leviGL σ g ∈ oG Q :=
  mem_oG_of_gram h2 Q _ (by rw [hQ]; exact leviM_iso σ H g)

theorem radGL_mem_oG (hH : Hᵀ = H) {Y : Matrix (Fin k) (Fin m) K} {C : Matrix (Fin m) (Fin m) K}
    (hC : Cᵀ + C + Yᵀ * H * Y = 0) : radGL σ H Y C ∈ oG Q :=
  mem_oG_of_gram h2 Q _ (by rw [hQ]; exact radM_iso σ H hH Y C hC)

theorem sGL_mem_oG : sGL σ ∈ oG Q :=
  mem_oG_of_gram h2 Q _ (by rw [hQ]; exact sM_iso σ H)

omit h2 hQ in
theorem oradGL_eq_conj (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K) :
    oradGL σ H Y C = sGL σ * radGL σ H Y C * (sGL σ)⁻¹ :=
  Units.ext (oradM_eq_conj σ H Y C)

theorem oradGL_mem_oG (hH : Hᵀ = H) {Y : Matrix (Fin k) (Fin m) K} {C : Matrix (Fin m) (Fin m) K}
    (hC : Cᵀ + C + Yᵀ * H * Y = 0) : oradGL σ H Y C ∈ oG Q := by
  rw [oradGL_eq_conj]
  exact (oG Q).mul_mem ((oG Q).mul_mem (sGL_mem_oG h2 hQ) (radGL_mem_oG h2 hQ hH hC))
    ((oG Q).inv_mem (sGL_mem_oG h2 hQ))

/-- Levi elements of determinant one lie in `Ω(Q)`. -/
theorem leviGL_mem_omegaG (hm : 2 ≤ m) {g : GL (Fin m) K} (hg : g ∈ slG K m) :
    leviGL σ g ∈ omegaG Q := by
  have hle : (⁅(⊤ : Subgroup (GL (Fin m) K)), (⊤ : Subgroup (GL (Fin m) K))⁆).map (leviGL σ) ≤
      omegaG Q := by
    rw [Subgroup.map_commutator, omegaG]
    have : (⊤ : Subgroup (GL (Fin m) K)).map (leviGL σ) ≤ oG Q := by
      rintro _ ⟨g', -, rfl⟩
      exact leviGL_mem_oG h2 hQ g'
    exact Subgroup.commutator_mono this this
  exact hle ⟨g, slG_le_commutator h2 hm hg, rfl⟩

omit h2 hQ in
theorem radGL_inv (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K) :
    (radGL σ H Y C)⁻¹ = radGL σ H (-Y) (-C - Yᵀ * H * Y) := Units.ext rfl

omit h2 hQ in
theorem radGL_zero_mul (A A' : Matrix (Fin m) (Fin m) K) :
    radGL σ H 0 A * radGL σ H 0 A' = radGL σ H 0 (A + A') := by
  rw [radGL_mul]; simp

omit h2 hQ in
theorem radGL_zero_zero : radGL σ H (0 : Matrix (Fin k) (Fin m) K) 0 = 1 :=
  Units.ext (radM_zero σ H)

/-- `[u(Y', C'), ℓ(d)]`-type identity: `[u(0, A), ℓ(g)] = u(0, A - g A gᵀ)`. -/
theorem rad_comm_levi (hH : Hᵀ = H) {A : Matrix (Fin m) (Fin m) K} (hA : Aᵀ = -A)
    (g : GL (Fin m) K) :
    radGL σ H 0 (A - (g : Matrix (Fin m) (Fin m) K) * A * ((g : Matrix (Fin m) (Fin m) K))ᵀ) ∈
      omegaG Q := by
  have hu : radGL σ H 0 A ∈ oG Q := radGL_mem_oG h2 hQ hH (by simp [hA])
  have hmem := commutator_mem_omegaG Q hu (leviGL_mem_oG h2 hQ (σ := σ) g)
  convert hmem using 1
  rw [commutatorElement_def, mul_assoc (radGL σ H 0 A) (leviGL σ g),
    mul_assoc (radGL σ H 0 A), radGL_inv, levi_conj_rad, radGL_mul]
  congr 1
  · simp
  · simp [sub_eq_add_neg, Matrix.mul_assoc]

/-- `[diag(-1, -1, 1), u(Y', C')] = u(-2Y', C₁)`: radical elements with `Y = -2Y'` lie in `Ω`. -/
theorem rad_comm_t (hH : Hᵀ = H) (Y' : Matrix (Fin k) (Fin m) K) :
    ∃ C₁ : Matrix (Fin m) (Fin m) K, C₁ᵀ + C₁ + (-Y' + -Y')ᵀ * H * (-Y' + -Y') = 0 ∧
      radGL σ H (-Y' + -Y') C₁ ∈ omegaG Q := by
  set Z := Y'ᵀ * H * Y' with hZ
  have hZt : Zᵀ = Z := by
    rw [hZ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH,
      Matrix.mul_assoc]
  -- `C' = -Z` makes `u(Y', C')` an isometry only up to a factor; use `C' = -(2⁻¹ • Z)`
  set C' : Matrix (Fin m) (Fin m) K := -((2 : K)⁻¹ • Z)
  have hC' : C'ᵀ + C' + Y'ᵀ * H * Y' = 0 := by
    simp only [C', Matrix.transpose_neg, Matrix.transpose_smul, hZt, ← hZ]
    rw [← neg_add, ← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul, neg_add_cancel]
  have hmem := commutator_mem_omegaG Q (leviGL_mem_oG h2 hQ (σ := σ) (-1))
    (radGL_mem_oG h2 hQ hH hC')
  refine ⟨-(Z + Z), ?_, ?_⟩
  · simp only [Matrix.transpose_neg, Matrix.transpose_add, hZt, Matrix.transpose_add,
      Matrix.add_mul, Matrix.mul_add, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, ← hZ]
    abel
  · convert hmem using 1
    rw [commutatorElement_def, levi_conj_rad, radGL_inv, radGL_mul]
    simp only [Units.val_neg, Units.val_one, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul, neg_neg]
    congr 1
    simp only [← hZ]
    abel

omit hQ in
/-- `Σ_i (A - d_i A d_i) = 4 A` for an alternating `A`, `d_i = diag(1, …, -1, …, 1)`. -/
theorem sum_sign_conj {A : Matrix (Fin m) (Fin m) K} (hA : Aᵀ = -A) :
    ∑ i, (A - ((signGL (K := K) i : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * A *
      ((signGL (K := K) i : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) = (4 : K) • A := by
  ext p q
  have hdiag : ∀ l, A l l = 0 := fun l => by
    have := congrFun (congrFun hA l) l
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    have h22 : (2 : K) * A l l = 0 := by linear_combination this
    exact (mul_eq_zero.1 h22).resolve_left h2
  simp only [signGL, Matrix.sum_apply, Matrix.sub_apply, Matrix.diagonal_transpose,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq; simp [hdiag]
  · rw [Finset.sum_eq_add p q hpq]
    · simp [Function.update, hpq, Ne.symm hpq]; ring
    · intro c _ hc
      simp [Function.update, Ne.symm hc.1, Ne.symm hc.2]
    · simp
    · simp

/-- Alternating central radical elements lie in `Ω`. -/
theorem rad_zero_mem (hH : Hᵀ = H) {A : Matrix (Fin m) (Fin m) K} (hA : Aᵀ = -A) :
    radGL σ H 0 A ∈ omegaG Q := by
  set A' : Matrix (Fin m) (Fin m) K := ((2 : K)⁻¹ * (2 : K)⁻¹) • A
  have hA' : A'ᵀ = -A' := by simp [A', hA]
  have hsum := sum_sign_conj h2 hA'
  have h4 : (4 : K) • A' = A := by
    simp only [A', smul_smul]
    rw [show (4 : K) * ((2 : K)⁻¹ * (2 : K)⁻¹) = 1 by
      rw [show (4 : K) = 2 * 2 by norm_num]; field_simp]
    simp
  rw [← h4, ← hsum]
  refine Finset.sum_induction _ (fun X => radGL σ H 0 X ∈ omegaG Q)
    (fun X Y hX hY => by rw [← radGL_zero_mul]; exact (omegaG Q).mul_mem hX hY)
    (by rw [radGL_zero_zero]; exact (omegaG Q).one_mem) fun i _ => ?_
  exact rad_comm_levi h2 hQ hH hA' (signGL i)

/-- **The radical lies in `Ω`.** -/
theorem radGL_mem_omegaG (hH : Hᵀ = H) {Y : Matrix (Fin k) (Fin m) K}
    {C : Matrix (Fin m) (Fin m) K} (hC : Cᵀ + C + Yᵀ * H * Y = 0) :
    radGL σ H Y C ∈ omegaG Q := by
  set Y' : Matrix (Fin k) (Fin m) K := -((2 : K)⁻¹ • Y)
  have hY : -Y' + -Y' = Y := by
    simp only [Y', neg_neg, ← add_smul]
    rw [← two_mul, mul_inv_cancel₀ h2, one_smul]
  obtain ⟨C₁, hC₁, hmem⟩ := rad_comm_t h2 hQ hH Y'
  rw [hY] at hC₁ hmem
  have hA : (C - C₁)ᵀ = -(C - C₁) := by
    rw [Matrix.transpose_sub, ← sub_eq_zero]
    have : Cᵀ - C₁ᵀ - -(C - C₁) = (Cᵀ + C + Yᵀ * H * Y) - (C₁ᵀ + C₁ + Yᵀ * H * Y) := by abel
    rw [this, hC, hC₁, sub_zero]
  have := (omegaG Q).mul_mem hmem (rad_zero_mem h2 hQ hH hA)
  rw [radGL_mul] at this
  simpa using this

/-- **The opposite radical lies in `Ω`.** -/
theorem oradGL_mem_omegaG (hH : Hᵀ = H) {Y : Matrix (Fin k) (Fin m) K}
    {C : Matrix (Fin m) (Fin m) K} (hC : Cᵀ + C + Yᵀ * H * Y = 0) :
    oradGL σ H Y C ∈ omegaG Q := by
  rw [oradGL_eq_conj]
  exact conj_mem_omegaG Q (sGL_mem_oG h2 hQ) (radGL_mem_omegaG h2 hQ hH hC)

/-- **`w` lies in `Ω`**: `w = u(0, J) v(0, J) u(0, J)`. -/
theorem wGL_mem_omegaG (hH : Hᵀ = H) {J : Matrix (Fin m) (Fin m) K}
    (hJt : Jᵀ = -J) (hJ2 : J * J = -1) : wGL σ J hJ2 ∈ omegaG Q := by
  have hJ : Jᵀ + J + (0 : Matrix (Fin k) (Fin m) K)ᵀ * H * (0 : Matrix (Fin k) (Fin m) K) = 0 := by
    simp [hJt]
  have h := (omegaG Q).mul_mem ((omegaG Q).mul_mem (radGL_mem_omegaG h2 hQ hH hJ)
    (oradGL_mem_omegaG h2 hQ hH hJ)) (radGL_mem_omegaG h2 hQ hH hJ)
  convert h using 1
  apply Units.ext
  simp only [Units.val_mul, wGL_coe, radGL_coe, oradGL_coe, wM, radM, oradM, mk9_mul]
  simp [hJ2]

end Omega

/-! ## `w` normalizes the Levi -/

section Normalizer

variable {K : Type} [Field K] {m k n : ℕ} (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

/-- `J` as an invertible matrix (`J⁻¹ = -J`). -/
def JGL (J : Matrix (Fin m) (Fin m) K) (hJ2 : J * J = -1) : GL (Fin m) K :=
  ⟨J, -J, by simp [hJ2], by simp [hJ2]⟩

theorem dualHom_mem_slG {g : GL (Fin m) K} (hg : g ∈ slG K m) : dualHom m g ∈ slG K m := by
  have h1 : Matrix.GeneralLinearGroup.det (dualHom m g) = Matrix.GeneralLinearGroup.det g⁻¹ := by
    apply Units.ext
    simp [dualHom, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_transpose]
  rw [slG, MonoidHom.mem_ker] at hg ⊢
  rw [h1, map_inv, hg, inv_one]

theorem conj_mem_slG {a g : GL (Fin m) K} (hg : g ∈ slG K m) : a * g * a⁻¹ ∈ slG K m := by
  have : (slG K m).Normal := MonoidHom.normal_ker _
  exact this.conj_mem g hg a

/-- `w ℓ(g) w⁻¹ = ℓ(J g^{-t} J⁻¹)`. -/
theorem wGL_conj_levi (J : Matrix (Fin m) (Fin m) K) (hJt : Jᵀ = -J) (hJ2 : J * J = -1)
    (g : GL (Fin m) K) :
    wGL σ J hJ2 * leviGL σ g * (wGL σ J hJ2)⁻¹ =
      leviGL σ (JGL J hJ2 * dualHom m g * (JGL J hJ2)⁻¹) := by
  apply Units.ext
  change wM σ J * leviM σ g * wM σ (-J) = leviM σ (JGL J hJ2 * dualHom m g * (JGL J hJ2)⁻¹)
  rw [wM, wM, leviM, leviM, mk9_mul, mk9_mul]
  simp only [_root_.mul_inv_rev, Units.val_mul]
  simp [JGL, dualHom, Matrix.transpose_mul, hJt, Matrix.mul_assoc]

theorem wGL_mul_self (J : Matrix (Fin m) (Fin m) K) (hJ2 : J * J = -1) :
    wGL σ J hJ2 * wGL σ J hJ2 = leviGL σ (-1 : GL (Fin m) K) := by
  apply Units.ext
  change wM σ J * wM σ J = leviM σ (-1 : GL (Fin m) K)
  rw [wM, leviM, mk9_mul]
  simp [hJ2]

theorem neg_one_mem_slG (hm : Even m) : (-1 : GL (Fin m) K) ∈ slG K m := by
  rw [slG, MonoidHom.mem_ker]
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_neg, hm.neg_one_pow]

end Normalizer

end GroupIso.Classical.P6Orth
