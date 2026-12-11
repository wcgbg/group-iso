import GroupIso.Classical.W4SqR.LeviBlocks
import GroupIso.Classical.P6bDerTr.UnitFrame

/-!
# Hyperbolic coordinates for a Hermitian form in characteristic 2

Helpers (wave 4, key `SqR`) for `GroupIso.Classical.su_square_contains_sl` (`family:su-square`).
Let `σ` be an involutive automorphism of a finite field `K` of characteristic 2 and `H` a
nondegenerate `σ`-Hermitian Gram matrix on `K^n`, `n = 2m + r`.

* `ct σ M = (M^σ)ᵀ`, the conjugate transpose.
* `UCoords σ H m r`: coordinate matrices `Q_a, Q_b : K^m → K^n`, `Q_z : K^r → K^n` of a
  decomposition `V = E ⊕ E' ⊕ Z` with left inverses `P_a, P_b, P_z` and
  `H = ct(P_a) P_b + ct(P_b) P_a + ct(P_z) P_z`: `E`, `E'` are totally isotropic, in duality, and
  orthogonal to `Z`, on which the form is the standard one (`E' = E^{\bar *}`).
* `exists_uCoords`: such coordinates exist for every `m ≤ n / 2` (from an orthonormal basis,
  `P6bDerTr.unit_frame`, and an element `θ` with `θ + σ(θ) = 1`: the vectors `e + e'`,
  `θ e + (1 + θ) e'` span a hyperbolic plane for orthonormal `e`, `e'`).
* `mkU`: a matrix `g` with `ct(g) H g = H` as an element of `U(σ, H)`.

All proved.
-/

namespace GroupIso.W4SqR

open GroupIso.Classical Matrix

section CT

variable {K : Type} [Field K] (σ : K ≃+* K)

/-- The conjugate transpose `(M^σ)ᵀ`. -/
def ct {a b : Type*} (M : Matrix a b K) : Matrix b a K := (M.map σ)ᵀ

@[simp] theorem ct_apply {a b : Type*} (M : Matrix a b K) (i : b) (j : a) :
    ct σ M i j = σ (M j i) := rfl

theorem ct_mul {a b c : Type*} [Fintype b] (M : Matrix a b K) (N : Matrix b c K) :
    ct σ (M * N) = ct σ N * ct σ M := by
  ext i j
  simp [Matrix.mul_apply, map_sum, mul_comm]

theorem ct_add {a b : Type*} (M N : Matrix a b K) : ct σ (M + N) = ct σ M + ct σ N := by
  ext i j; simp

@[simp] theorem ct_zero {a b : Type*} : ct σ (0 : Matrix a b K) = 0 := by
  ext i j; simp

@[simp] theorem ct_one {a : Type*} [DecidableEq a] : ct σ (1 : Matrix a a K) = 1 := by
  ext i j; simp [Matrix.one_apply, eq_comm]

theorem ct_smul {a b : Type*} (c : K) (M : Matrix a b K) : ct σ (c • M) = σ c • ct σ M := by
  ext i j; simp

theorem ct_ct {a b : Type*} (hσ : ∀ x, σ (σ x) = x) (M : Matrix a b K) : ct σ (ct σ M) = M := by
  ext i j; simp [hσ]

end CT

section Coords

variable {K : Type} [Field K] {n : ℕ}

/-- Hyperbolic coordinates `V = E ⊕ E' ⊕ Z` for a `σ`-Hermitian Gram matrix `H`. -/
structure UCoords (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (m r : ℕ) where
  Qa : Matrix (Fin n) (Fin m) K
  Pa : Matrix (Fin m) (Fin n) K
  Qb : Matrix (Fin n) (Fin m) K
  Pb : Matrix (Fin m) (Fin n) K
  Qz : Matrix (Fin n) (Fin r) K
  Pz : Matrix (Fin r) (Fin n) K
  haa : Pa * Qa = 1
  hbb : Pb * Qb = 1
  hzz : Pz * Qz = 1
  hab : Pa * Qb = 0
  hba : Pb * Qa = 0
  haz : Pa * Qz = 0
  hza : Pz * Qa = 0
  hbz : Pb * Qz = 0
  hzb : Pz * Qb = 0
  hsum : Qa * Pa + Qb * Pb + Qz * Pz = 1
  hH : H = ct σ Pa * Pb + ct σ Pb * Pa + ct σ Pz * Pz

variable {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K} {m r : ℕ} (X : UCoords σ H m r)

theorem UCoords.ctQa_H : ct σ X.Qa * H = X.Pb := by
  rw [congrArg (ct σ X.Qa * ·) X.hH]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, ← ct_mul, X.haa, X.hba, X.hza, ct_one, ct_zero,
    Matrix.one_mul, Matrix.zero_mul, add_zero]

theorem UCoords.ctQb_H : ct σ X.Qb * H = X.Pa := by
  rw [congrArg (ct σ X.Qb * ·) X.hH]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, ← ct_mul, X.hab, X.hbb, X.hzb, ct_one, ct_zero,
    Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]

theorem UCoords.ctQz_H : ct σ X.Qz * H = X.Pz := by
  rw [congrArg (ct σ X.Qz * ·) X.hH]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, ← ct_mul, X.haz, X.hbz, X.hzz, ct_one, ct_zero,
    Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]

theorem UCoords.H_Qa : H * X.Qa = ct σ X.Pb := by
  rw [congrArg (· * X.Qa) X.hH]
  simp only [Matrix.add_mul, Matrix.mul_assoc, X.haa, X.hba, X.hza, Matrix.mul_one,
    Matrix.mul_zero, add_zero, zero_add]

theorem UCoords.H_Qb : H * X.Qb = ct σ X.Pa := by
  rw [congrArg (· * X.Qb) X.hH]
  simp only [Matrix.add_mul, Matrix.mul_assoc, X.hab, X.hbb, X.hzb, Matrix.mul_one,
    Matrix.mul_zero, add_zero]

theorem UCoords.H_Qz : H * X.Qz = ct σ X.Pz := by
  rw [congrArg (· * X.Qz) X.hH]
  simp only [Matrix.add_mul, Matrix.mul_assoc, X.haz, X.hbz, X.hzz, Matrix.mul_one,
    Matrix.mul_zero, add_zero, zero_add]

end Coords

section MkU

variable {K : Type} [Field K] {n : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

/-- A matrix `g` with `ct(g) H g = H` (`H` invertible) as an element of `U(σ, H)`. -/
noncomputable def mkU (hdet : IsUnit H.det) (g : Matrix (Fin n) (Fin n) K)
    (hg : ct σ g * H * g = H) : uG σ H :=
  ⟨⟨g, H⁻¹ * ct σ g * H, by
      have h1 : H⁻¹ * ct σ g * H * g = 1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (ct σ g), hg,
          Matrix.nonsing_inv_mul _ hdet]
      exact mul_eq_one_comm.1 h1, by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (ct σ g), hg,
        Matrix.nonsing_inv_mul _ hdet]⟩, hg⟩

@[simp] theorem mkU_coe (hdet : IsUnit H.det) (g : Matrix (Fin n) (Fin n) K)
    (hg : ct σ g * H * g = H) :
    (((mkU hdet g hg : uG σ H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = g := rfl

end MkU


section Blk

variable {K : Type} [Field K] {n : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K} {m r : ℕ}
  (X : UCoords σ H m r)

/-- The block-diagonal matrix `Q_a a P_a + Q_b b P_b + Q_z z P_z`. -/
def UCoords.blk (a b : Matrix (Fin m) (Fin m) K) (z : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin n) (Fin n) K :=
  X.Qa * a * X.Pa + X.Qb * b * X.Pb + X.Qz * z * X.Pz

theorem UCoords.blk_mul (a b a' b' : Matrix (Fin m) (Fin m) K) (z z' : Matrix (Fin r) (Fin r) K) :
    X.blk a b z * X.blk a' b' z' = X.blk (a * a') (b * b') (z * z') := by
  simp only [UCoords.blk, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc X.Pa, ← Matrix.mul_assoc X.Pb, ← Matrix.mul_assoc X.Pz, X.haa,
    X.hbb, X.hzz, X.hab, X.hba, X.haz, X.hza, X.hbz, X.hzb, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]

theorem UCoords.blk_one : X.blk 1 1 1 = 1 := by
  simp only [UCoords.blk, Matrix.mul_one, X.hsum]

theorem UCoords.blk_Qa (a b : Matrix (Fin m) (Fin m) K) (z : Matrix (Fin r) (Fin r) K) :
    X.blk a b z * X.Qa = X.Qa * a := by
  simp only [UCoords.blk, Matrix.add_mul, Matrix.mul_assoc, X.haa, X.hba, X.hza, Matrix.mul_one,
    Matrix.mul_zero, add_zero]

theorem UCoords.blk_Qb (a b : Matrix (Fin m) (Fin m) K) (z : Matrix (Fin r) (Fin r) K) :
    X.blk a b z * X.Qb = X.Qb * b := by
  simp only [UCoords.blk, Matrix.add_mul, Matrix.mul_assoc, X.hab, X.hbb, X.hzb, Matrix.mul_one,
    Matrix.mul_zero, add_zero, zero_add]

theorem UCoords.blk_Qz (a b : Matrix (Fin m) (Fin m) K) (z : Matrix (Fin r) (Fin r) K) :
    X.blk a b z * X.Qz = X.Qz * z := by
  simp only [UCoords.blk, Matrix.add_mul, Matrix.mul_assoc, X.haz, X.hbz, X.hzz, Matrix.mul_one,
    Matrix.mul_zero, zero_add]

theorem UCoords.Pa_blk (a b : Matrix (Fin m) (Fin m) K) (z : Matrix (Fin r) (Fin r) K) :
    X.Pa * X.blk a b z = a * X.Pa := by
  simp only [UCoords.blk, Matrix.mul_add, ← Matrix.mul_assoc, X.haa, X.hab, X.haz, Matrix.one_mul,
    Matrix.zero_mul, add_zero]

theorem UCoords.Pb_blk (a b : Matrix (Fin m) (Fin m) K) (z : Matrix (Fin r) (Fin r) K) :
    X.Pb * X.blk a b z = b * X.Pb := by
  simp only [UCoords.blk, Matrix.mul_add, ← Matrix.mul_assoc, X.hba, X.hbb, X.hbz, Matrix.one_mul,
    Matrix.zero_mul, add_zero, zero_add]

theorem UCoords.Pz_blk (a b : Matrix (Fin m) (Fin m) K) (z : Matrix (Fin r) (Fin r) K) :
    X.Pz * X.blk a b z = z * X.Pz := by
  simp only [UCoords.blk, Matrix.mul_add, ← Matrix.mul_assoc, X.hza, X.hzb, X.hzz, Matrix.one_mul,
    Matrix.zero_mul, zero_add]

/-- A block-diagonal matrix is an isometry when `ct(a) b = ct(b) a = 1` and `ct(z) z = 1`. -/
theorem UCoords.blk_unitary {a b : Matrix (Fin m) (Fin m) K} {z : Matrix (Fin r) (Fin r) K}
    (hab : ct σ a * b = 1) (hba : ct σ b * a = 1) (hz : ct σ z * z = 1) :
    ct σ (X.blk a b z) * H * X.blk a b z = H := by
  have h1 : ct σ (X.blk a b z) * H =
      ct σ X.Pa * ct σ a * X.Pb + ct σ X.Pb * ct σ b * X.Pa + ct σ X.Pz * ct σ z * X.Pz := by
    simp only [UCoords.blk, ct_add, ct_mul, Matrix.add_mul, Matrix.mul_assoc, X.ctQa_H, X.ctQb_H,
      X.ctQz_H]
  rw [h1]
  simp only [Matrix.add_mul, Matrix.mul_assoc, X.Pa_blk, X.Pb_blk, X.Pz_blk]
  simp only [← Matrix.mul_assoc (ct σ a), ← Matrix.mul_assoc (ct σ b), ← Matrix.mul_assoc (ct σ z),
    hab, hba, hz, Matrix.one_mul]
  exact X.hH.symm

end Blk

section Exists

variable {K : Type} [Field K] {m r : ℕ}

/-- Columns `c_t e_k` of a hyperbolic pair, `k < m`, on `(Fin m × Fin 2) ⊕ Fin r`. -/
def colM (c : Fin 2 → K) : Matrix ((Fin m × Fin 2) ⊕ Fin r) (Fin m) K :=
  Matrix.of fun x l => Sum.elim (fun p : Fin m × Fin 2 => if p.1 = l then c p.2 else 0)
    (fun _ => 0) x

/-- The coordinate columns of `Z`. -/
def zCol : Matrix ((Fin m × Fin 2) ⊕ Fin r) (Fin r) K :=
  Matrix.of fun x s => Sum.elim (fun _ => 0) (fun s' : Fin r => if s' = s then 1 else 0) x

theorem colM_mul (c d : Fin 2 → K) :
    (colM (m := m) (r := r) c)ᵀ * colM d =
      (c 0 * d 0 + c 1 * d 1) • (1 : Matrix (Fin m) (Fin m) K) := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, colM, Matrix.of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Fin.sum_univ_two,
    mul_zero, Finset.sum_const_zero, add_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
  by_cases h : k = l
  · simp [h]
  · simp [h, Ne.symm h]

theorem colM_mul_zCol (c : Fin 2 → K) :
    (colM (m := m) (r := r) c)ᵀ * zCol (m := m) (r := r) (K := K) = 0 := by
  ext k l
  simp [Matrix.mul_apply, colM, zCol, Fintype.sum_sum_type, Function.swap]

theorem zCol_mul_colM (c : Fin 2 → K) :
    (zCol (m := m) (r := r) (K := K))ᵀ * colM (m := m) (r := r) c = 0 := by
  ext k l
  simp [Matrix.mul_apply, colM, zCol, Fintype.sum_sum_type, Function.swap]

theorem zCol_mul_zCol :
    (zCol (m := m) (r := r) (K := K))ᵀ * zCol (m := m) (r := r) (K := K) = 1 := by
  ext k l
  simp [Matrix.mul_apply, zCol, Fintype.sum_sum_type, Matrix.one_apply, eq_comm, Function.swap]

/-- The partition of unity of a hyperbolic pair: `Σ_t a_t b_{t'} + c_t d_{t'} = δ_{t t'}`. -/
theorem colM_sum (a b c d : Fin 2 → K)
    (h : ∀ t t', a t * b t' + c t * d t' = if t = t' then 1 else 0) :
    colM (m := m) (r := r) a * (colM b)ᵀ + colM c * (colM d)ᵀ + zCol (m := m) (r := r) (K := K) *
      (zCol (m := m) (r := r) (K := K))ᵀ = 1 := by
  ext x y
  rcases x with ⟨k, t⟩ | s <;> rcases y with ⟨l, t'⟩ | s'
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, colM, zCol,
      Matrix.of_apply, Sum.elim_inl, mul_zero, Finset.sum_const_zero, add_zero,
      Matrix.one_apply, Sum.inl.injEq, Prod.mk.injEq]
    rw [← Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero]
    by_cases hk : k = l
    · subst hk
      rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp only [ite_true, h]
      by_cases ht : t = t' <;> simp [ht]
    · rw [Finset.sum_eq_zero (fun b _ => by
        by_cases hb : k = b
        · subst hb; simp [Ne.symm hk]
        · simp [hb])]
      simp [hk]
  · simp [Matrix.mul_apply, colM, zCol, Function.swap]
  · simp [Matrix.mul_apply, colM, zCol, Function.swap]
  · simp [Matrix.mul_apply, colM, zCol, Matrix.one_apply, eq_comm, Function.swap]

theorem ct_colMT (σ : K ≃+* K) (c : Fin 2 → K) :
    ct σ (colM (m := m) (r := r) c)ᵀ = colM (fun t => σ (c t)) := by
  ext x l
  rcases x with ⟨k, t⟩ | s
  · simp only [ct_apply, Matrix.transpose_apply, colM, Matrix.of_apply, Sum.elim_inl]
    split_ifs <;> simp
  · simp only [ct_apply, Matrix.transpose_apply, colM, Matrix.of_apply, Sum.elim_inr, map_zero]

theorem ct_zColT (σ : K ≃+* K) : ct σ (zCol (m := m) (r := r) (K := K))ᵀ = zCol := by
  ext x l
  rcases x with ⟨k, t⟩ | s
  · simp only [ct_apply, Matrix.transpose_apply, zCol, Matrix.of_apply, Sum.elim_inl, map_zero]
  · simp only [ct_apply, Matrix.transpose_apply, zCol, Matrix.of_apply, Sum.elim_inr]
    split_ifs <;> simp

variable {n : ℕ}

/-- Products of reindexed coordinate matrices. -/
theorem reidx_mul {α β ι : Type*} [Fintype ι] (e : ι ≃ Fin n) (P R : Matrix (Fin n) (Fin n) K)
    (hRP : R * P = 1) (A : Matrix α ι K) (B : Matrix ι β K) :
    A.submatrix id e.symm * R * (P * B.submatrix e.symm id) = A * B := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hRP, Matrix.one_mul, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

theorem sub_mul_sub {α ι : Type*} [Fintype α] (e : ι ≃ Fin n) (B : Matrix ι α K)
    (A : Matrix α ι K) :
    B.submatrix e.symm id * A.submatrix id e.symm = (B * A).submatrix e.symm e.symm := by
  ext i j; rfl

theorem sub_mul_sub_l {α ι : Type*} [Fintype α] (e : ι ≃ Fin n) (M : Matrix (Fin n) (Fin n) K)
    (B : Matrix ι α K) (A : Matrix α ι K) :
    M * B.submatrix e.symm id * A.submatrix id e.symm = M * (B * A).submatrix e.symm e.symm := by
  rw [Matrix.mul_assoc, sub_mul_sub]

theorem sub3 {ι : Type*} (f : Fin n → ι) (P R : Matrix (Fin n) (Fin n) K) (A B C : Matrix ι ι K) :
    P * A.submatrix f f * R + P * B.submatrix f f * R + P * C.submatrix f f * R =
      P * (A + B + C).submatrix f f * R := by
  rw [show (A + B + C).submatrix f f = A.submatrix f f + B.submatrix f f + C.submatrix f f from rfl]
  simp only [Matrix.mul_add, Matrix.add_mul]

theorem reidx_mul' {α ι : Type*} [Fintype α] [Fintype ι] (e : ι ≃ Fin n)
    (P R : Matrix (Fin n) (Fin n) K) (B : Matrix ι α K) (A : Matrix α ι K) :
    P * B.submatrix e.symm id * (A.submatrix id e.symm * R) =
      P * (B * A).submatrix e.symm e.symm * R := by
  have : B.submatrix e.symm id * A.submatrix id e.symm = (B * A).submatrix e.symm e.symm := by
    ext i j; rfl
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B.submatrix _ _), this, Matrix.mul_assoc]

theorem ct_reidx (σ : K ≃+* K) {α ι : Type*} (e : ι ≃ Fin n) (A : Matrix α ι K)
    (R : Matrix (Fin n) (Fin n) K) :
    ct σ (A.submatrix id e.symm * R) = ct σ R * (ct σ A).submatrix e.symm id := by
  rw [ct_mul]; rfl

/-- **Hyperbolic coordinates exist** for a nondegenerate `σ`-Hermitian form over a finite field of
characteristic 2, with `n = 2m + r`. -/
theorem exists_uCoords [Fintype K] [CharP K 2] {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}
    (hV : (ClForm.unitary σ H).Valid) (hmr : 2 * m + r = n) : Nonempty (UCoords σ H m r) := by
  classical
  obtain ⟨P, hP⟩ := P6bDerTr.unit_frame σ H hV
  obtain ⟨hσ1, hσ2, -, -⟩ := hV
  obtain ⟨d, hd⟩ := P6bDerTr.exists_trace_ne hσ1
  set θ := d / (d + σ d) with hθdef
  have hθ : θ + σ θ = 1 := by
    have : σ θ = σ d / (d + σ d) := by
      rw [hθdef, map_div₀, map_add, hσ2, add_comm (σ d)]
    rw [this, ← add_div, div_self hd]
  have h2 : ∀ a : K, a + a = 0 := fun a => CharTwo.add_self_eq_zero a
  have h2k : (2 : K) = 0 := CharTwo.two_eq_zero
  set Pm : Matrix (Fin n) (Fin n) K := ((P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  set R : Matrix (Fin n) (Fin n) K := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hPR : Pm * R = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hRP : R * Pm = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hP' : ct σ Pm * H * Pm = 1 := hP
  have hHR : H = ct σ R * R := by
    calc H = ct σ (Pm * R) * H * (Pm * R) := by rw [hPR, ct_one, Matrix.one_mul, Matrix.mul_one]
      _ = ct σ R * (ct σ Pm * H * Pm) * R := by rw [ct_mul]; simp only [Matrix.mul_assoc]
      _ = ct σ R * R := by rw [hP', Matrix.mul_one]
  let e : ((Fin m × Fin 2) ⊕ Fin r) ≃ Fin n :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin r))).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let ca : Fin 2 → K := ![1, 1]
  let cb : Fin 2 → K := ![θ, 1 + θ]
  let pa : Fin 2 → K := ![1 + θ, θ]
  let pb : Fin 2 → K := ![1, 1]
  refine ⟨⟨Pm * (colM ca).submatrix e.symm id, (colM pa)ᵀ.submatrix id e.symm * R,
    Pm * (colM cb).submatrix e.symm id, (colM pb)ᵀ.submatrix id e.symm * R,
    Pm * zCol.submatrix e.symm id, zColᵀ.submatrix id e.symm * R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩⟩
  · rw [reidx_mul e Pm R hRP, colM_mul]
    simp [pa, ca, add_assoc, h2]
  · rw [reidx_mul e Pm R hRP, colM_mul]
    simp only [pb, cb, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [← add_assoc, add_comm θ 1, add_assoc, h2, add_zero, one_smul]
  · rw [reidx_mul e Pm R hRP, zCol_mul_zCol]
  · rw [reidx_mul e Pm R hRP, colM_mul]
    simp only [pa, cb, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_comm θ (1 + θ), h2, zero_smul]
  · rw [reidx_mul e Pm R hRP, colM_mul]
    simp [pb, ca, h2]
  · rw [reidx_mul e Pm R hRP, colM_mul_zCol]
  · rw [reidx_mul e Pm R hRP, zCol_mul_colM]
  · rw [reidx_mul e Pm R hRP, colM_mul_zCol]
  · rw [reidx_mul e Pm R hRP, zCol_mul_colM]
  · rw [reidx_mul' e Pm R, reidx_mul' e Pm R, reidx_mul' e Pm R, sub3,
      colM_sum ca pa cb pb, Matrix.submatrix_one_equiv, Matrix.mul_one, hPR]
    intro t t'
    fin_cases t <;> fin_cases t' <;> simp [ca, pa, cb, pb] <;>
      first | linear_combination θ * h2k | linear_combination (1 + θ) * h2k
  · rw [ct_reidx, ct_reidx, ct_reidx]
    simp only [← Matrix.mul_assoc, sub_mul_sub_l]
    rw [sub3, ct_colMT, ct_colMT, ct_zColT, colM_sum, Matrix.submatrix_one_equiv, Matrix.mul_one,
      hHR]
    intro t t'
    have hs : σ θ = 1 + θ := by rw [← hθ, add_comm θ, add_assoc, h2, add_zero]
    fin_cases t <;> fin_cases t' <;> simp [pa, pb, hs] <;>
      first | linear_combination θ * h2k | linear_combination (1 + θ) * h2k

end Exists

end GroupIso.W4SqR
