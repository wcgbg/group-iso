import GroupIso.ThreeTensor.Alg3.W13Ax.Lie
import GroupIso.ThreeTensor.Alg3.W13Ax.UCoordsOdd

/-!
# Invariant subspaces of the cubic products of `SU_n` and `SL_n` agree (`p > 3`)

`sl_pres_of_su`: let `K` be a finite field in which `6 ≠ 0`, `H` a nondegenerate `σ`-Hermitian
Gram matrix on `K^n` (`n ≥ 4`), and `Y` a subspace of the pure cube `V ⊗ V ⊗ V` (`d = false`) or of
the mixed product `V ⊗ V ⊗ V^*` (`d = true`) of `V = K^n`, in coordinates. If `Y` is invariant
under the special unitary group `SU(σ, H)`, it is invariant under `SL_n(K)`.

Proof, in hyperbolic coordinates `V = E ⊕ E' ⊕ Z` (`exists_uCoords_odd`):

* for a skew-Hermitian `B` the matrix `N = Q_a B P_b` squares to zero and `1 + t N ∈ SU` for
  `t = ±1, ±2`; hence the derivation `sG d N` preserves `Y` (`Lie.lean`); skew-Hermitian matrices
  span all matrices over `K`, so `sG d (Q_a B P_b)` preserves `Y` for every `B`, and likewise
  `sG d (Q_b B P_a)`;
* the derivations preserving `Y` are stable under conjugation by `SU`; conjugating
  `Q_b E_{kl} P_a` by the root elements `1 + nm(x, -ct w, w)` through `Z` (`w = ±E_{sk}`) gives the
  elementary matrices `Q_z E_{sl} P_a` and `Q_b E_{ls} P_z`;
* the truncated exponentials of these square-zero matrices are the elementary transvections in
  hyperbolic coordinates, which generate `SL_n(K)` (`W4SqR.UCoords.sl_mem`).

This is the step "a single connected classical group" of `cubic:highest-weight-setup` for the unitary
groups: the twisted groups have the same invariant subspaces on the cubic products as `SL_n(K)`
when `p > 3`, which is the content of Steinberg's restriction theorem in its twisted form used at
`cubic:finite-restriction` for these restricted weights. All proved.
-/

namespace GroupIso.W13Ax

open GroupIso.Classical GroupIso.W4SqR GroupIso.W11Ax Matrix

section Unitary

variable {K : Type} [Field K] {n m r : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

theorem ct_one_add_smul (c : K) (N : Matrix (Fin n) (Fin n) K) :
    ct σ (1 + c • N) = 1 + σ c • ct σ N := by
  rw [ct_add, ct_one, ct_smul]

/-- A first-order isometry condition for `1 + t N` with `σ t = t`. -/
theorem unitary_one_add {N : Matrix (Fin n) (Fin n) K} (h1 : ct σ N * H + H * N = 0)
    (h2 : ct σ N * H * N = 0) {t : K} (ht : σ t = t) :
    ct σ (1 + t • N) * H * (1 + t • N) = H := by
  rw [ct_one_add_smul, ht]
  have e : (1 + t • ct σ N) * H * (1 + t • N) =
      H + t • (ct σ N * H + H * N) + (t * t) • (ct σ N * H * N) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul]
    abel
  rw [e, h1, h2, smul_zero, smul_zero, add_zero, add_zero]

/-- `SU` is closed under inverses (in the form needed for conjugation). -/
theorem su_right_inv {g g' : Matrix (Fin n) (Fin n) K} (hg : ct σ g * H * g = H) (hd : g.det = 1)
    (h : g * g' = 1) : ct σ g' * H * g' = H ∧ g'.det = 1 := by
  refine ⟨?_, ?_⟩
  · calc ct σ g' * H * g' = ct σ g' * (ct σ g * H * g) * g' := by rw [hg]
      _ = ct σ (g * g') * H * (g * g') := by rw [ct_mul]; simp only [Matrix.mul_assoc]
      _ = H := by rw [h, ct_one, Matrix.one_mul, Matrix.mul_one]
  · have := congrArg Matrix.det h
    rwa [Matrix.det_mul, hd, one_mul, Matrix.det_one] at this

variable (X : UCoords σ H m r)

theorem uc_qa_unitary_aux {B : Matrix (Fin m) (Fin m) K} (hB : ct σ B = -B) :
    ct σ (X.Qa * B * X.Pb) * H + H * (X.Qa * B * X.Pb) = 0 ∧
      ct σ (X.Qa * B * X.Pb) * H * (X.Qa * B * X.Pb) = 0 := by
  have e1 : ct σ (X.Qa * B * X.Pb) * H = ct σ X.Pb * ct σ B * X.Pb := by
    simp only [ct_mul, Matrix.mul_assoc, X.ctQa_H]
  have e2 : H * (X.Qa * B * X.Pb) = ct σ X.Pb * B * X.Pb := by
    simp only [← Matrix.mul_assoc, X.H_Qa]
  refine ⟨?_, ?_⟩
  · rw [e1, e2, hB, Matrix.mul_neg, Matrix.neg_mul, neg_add_cancel]
  · rw [e1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X.Pb X.Qa, X.hba, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]

theorem uc_qa_sq (B : Matrix (Fin m) (Fin m) K) :
    X.Qa * B * X.Pb * (X.Qa * B * X.Pb) = 0 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc X.Pb X.Qa, X.hba, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]

theorem uc_qa_det (B : Matrix (Fin m) (Fin m) K) (t : K) :
    (1 + t • (X.Qa * B * X.Pb)).det = 1 := by
  have e : t • (X.Qa * B * X.Pb) = (t • (X.Qa * B)) * X.Pb := by rw [Matrix.smul_mul]
  rw [e, Matrix.det_one_add_mul_comm, Matrix.mul_smul, ← Matrix.mul_assoc, X.hba,
    Matrix.zero_mul, smul_zero, add_zero, Matrix.det_one]

/-- The general root element `1 + nm(x, y, w)` through `Z` is an isometry when `y = -ct(w)` and
`x + ct(x) + ct(w) w = 0`. -/
theorem uc_nm_unitary' {x : Matrix (Fin m) (Fin m) K} {y : Matrix (Fin m) (Fin r) K}
    {w : Matrix (Fin r) (Fin m) K} (hy : y = -ct σ w) (hx : x + ct σ x + ct σ w * w = 0)
    (hσ2 : ∀ a, σ (σ a) = a) :
    ct σ (1 + X.nm x y w) * H * (1 + X.nm x y w) = H := by
  have hHN : H * X.nm x y w =
      ct σ X.Pb * x * X.Pb + ct σ X.Pb * y * X.Pz + ct σ X.Pz * w * X.Pb := by
    simp only [UCoords.nm, Matrix.mul_add, ← Matrix.mul_assoc, X.H_Qa, X.H_Qz]
  have hNH : ct σ (X.nm x y w) * H =
      ct σ X.Pb * ct σ x * X.Pb + ct σ X.Pz * ct σ y * X.Pb + ct σ X.Pb * ct σ w * X.Pz := by
    simp only [UCoords.nm, ct_add, ct_mul, Matrix.add_mul, Matrix.mul_assoc, X.ctQa_H, X.ctQz_H]
  have hPbN : X.Pb * X.nm x y w = 0 := by
    simp only [UCoords.nm, Matrix.mul_add, ← Matrix.mul_assoc, X.hba, X.hbz, Matrix.zero_mul,
      add_zero]
  have hPzN : X.Pz * X.nm x y w = w * X.Pb := by
    simp only [UCoords.nm, Matrix.mul_add, ← Matrix.mul_assoc, X.hza, X.hzz, Matrix.zero_mul,
      Matrix.one_mul, zero_add]
  have hNHN : ct σ (X.nm x y w) * H * X.nm x y w = ct σ X.Pb * (ct σ w * w) * X.Pb := by
    rw [hNH]
    simp only [Matrix.add_mul, Matrix.mul_assoc, hPbN, hPzN, Matrix.mul_zero, zero_add, add_zero]
  have hcty : ct σ y = -w := by
    rw [hy]
    ext i j
    simp [hσ2]
  calc ct σ (1 + X.nm x y w) * H * (1 + X.nm x y w)
      = H + H * X.nm x y w + ct σ (X.nm x y w) * H + ct σ (X.nm x y w) * H * X.nm x y w := by
        simp only [ct_add, ct_one, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
        abel
    _ = H + (ct σ X.Pb * (x + ct σ x + ct σ w * w) * X.Pb + ct σ X.Pb * (y + ct σ w) * X.Pz +
          ct σ X.Pz * (w + ct σ y) * X.Pb) := by
        rw [hNHN, hHN, hNH]
        simp only [Matrix.mul_add, Matrix.add_mul]
        abel
    _ = H := by rw [hx, hcty, hy]; simp

theorem uc_nm_det (x : Matrix (Fin m) (Fin m) K) (y : Matrix (Fin m) (Fin r) K)
    (w : Matrix (Fin r) (Fin m) K) : (1 + X.nm x y w).det = 1 := by
  have e : 1 + X.nm x y w = (1 + X.nm (x - y * w) y 0) * (1 + X.nm 0 0 w) := by
    rw [X.one_nm_mul]
    congr 1
    congr 1 <;> simp
  have d1 : (1 + X.nm (x - y * w) y 0).det = 1 := by
    have : X.nm (x - y * w) y 0 = X.Qa * ((x - y * w) * X.Pb + y * X.Pz) := by
      simp [UCoords.nm, Matrix.mul_add, Matrix.mul_assoc]
    rw [this, Matrix.det_one_add_mul_comm, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      X.hba, X.hza, Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero, Matrix.det_one]
  have d2 : (1 + X.nm 0 0 w).det = 1 := by
    have : X.nm 0 0 w = X.Qz * (w * X.Pb) := by
      simp [UCoords.nm, Matrix.mul_assoc]
    rw [this, Matrix.det_one_add_mul_comm, Matrix.mul_assoc, X.hbz, Matrix.mul_zero, add_zero,
      Matrix.det_one]
  rw [e, Matrix.det_mul, d1, d2, one_mul]

theorem uc_nm_inv (x : Matrix (Fin m) (Fin m) K) (y : Matrix (Fin m) (Fin r) K)
    (w : Matrix (Fin r) (Fin m) K) :
    (1 + X.nm x y w) * (1 - X.nm x y w + X.nm x y w * X.nm x y w) = 1 := by
  have hPaN : ∀ (x : Matrix (Fin m) (Fin m) K) (y : Matrix (Fin m) (Fin r) K)
      (w : Matrix (Fin r) (Fin m) K), X.nm x y w * X.nm x y w * X.nm x y w = 0 := by
    intro x y w
    have hNN : X.nm x y w * X.nm x y w = X.Qa * (y * w) * X.Pb := by
      simp only [UCoords.nm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc X.Pb, ← Matrix.mul_assoc X.Pz, X.hba, X.hbz, X.hza, X.hzz,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
    rw [hNN]
    simp only [UCoords.nm, Matrix.mul_add, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc X.Pb, X.hba, X.hbz, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have := hPaN x y w
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    ← Matrix.mul_assoc, this]
  abel

end Unitary

/-! ## Matrix identities -/

section Ident

variable {K : Type} [Field K]

theorem sms_same {a b c d : Type*} [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    [DecidableEq c] (i : a) (j : b) (l : c) (x y : K) (M : Matrix c d K) :
    Matrix.single i j x * (Matrix.single j l y * M) = Matrix.single i l (x * y) * M := by
  rw [← Matrix.mul_assoc, Matrix.single_mul_single_same]

theorem sms_ne {a b c d : Type*} [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    [DecidableEq c] (i : a) {j k : b} (hjk : j ≠ k) (l : c) (x y : K) (M : Matrix c d K) :
    Matrix.single i j x * (Matrix.single k l y * M) = 0 := by
  rw [← Matrix.mul_assoc, Matrix.single_mul_single_of_ne _ _ _ _ hjk, Matrix.zero_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conjugation by `1 + N` (inverse `1 - N + N²`) of a matrix killed by `N` on the right. -/
theorem conj_right_zero {N Z : Matrix ι ι K} (h : Z * N = 0) :
    (1 + N) * Z * (1 - N + N * N) = Z + N * Z := by
  have e : Z * (1 - N + N * N) = Z := by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h, Matrix.zero_mul,
      sub_zero, add_zero]
  rw [Matrix.mul_assoc, e, Matrix.add_mul, Matrix.one_mul]

/-- Conjugation by `1 + N` (inverse `1 - N + N²`) of a matrix killed by `N` on the left. -/
theorem conj_left_zero {N Z : Matrix ι ι K} (h : N * Z = 0) :
    (1 + N) * Z * (1 - N + N * N) - Z = -(Z * N) + Z * N * N := by
  rw [Matrix.add_mul, Matrix.one_mul, h, add_zero, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc]
  abel

end Ident

/-! ## The comparison -/

section Span

variable {K : Type} [Field K] {n m r : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

/-- Derivations preserving `Y`. -/
def LieP (d : Bool) (Y : Submodule K (Idx n → K)) (N : Matrix (Fin n) (Fin n) K) : Prop :=
  Pres Y (sG d N)

theorem lieP_add {d : Bool} {Y : Submodule K (Idx n → K)} {N N' : Matrix (Fin n) (Fin n) K}
    (h : LieP d Y N) (h' : LieP d Y N') : LieP d Y (N + N') := by
  unfold LieP; rw [sG_add]; exact pres_add h h'

theorem lieP_smul {d : Bool} {Y : Submodule K (Idx n → K)} (c : K) {N : Matrix (Fin n) (Fin n) K}
    (h : LieP d Y N) : LieP d Y (c • N) := by
  unfold LieP; rw [sG_smul]; exact pres_smul c h

theorem lieP_sub {d : Bool} {Y : Submodule K (Idx n → K)} {N N' : Matrix (Fin n) (Fin n) K}
    (h : LieP d Y N) (h' : LieP d Y N') : LieP d Y (N - N') := by
  rw [sub_eq_add_neg, ← neg_one_smul K N']; exact lieP_add h (lieP_smul _ h')

theorem lieP_of_smul {d : Bool} {Y : Submodule K (Idx n → K)} {c : K} (hc : c ≠ 0)
    {N : Matrix (Fin n) (Fin n) K} (h : LieP d Y (c • N)) : LieP d Y N := by
  have := lieP_smul c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

variable (d : Bool) {Y : Submodule K (Idx n → K)}
  (hY : ∀ k : Matrix (Fin n) (Fin n) K, ct σ k * H * k = H → k.det = 1 → Pres Y (actG d k))
include hY

theorem lieP_conj {N g g' : Matrix (Fin n) (Fin n) K} (hg : ct σ g * H * g = H) (hd : g.det = 1)
    (h : g * g' = 1) (hN : LieP d Y N) : LieP d Y (g * N * g') := by
  obtain ⟨hg', hd'⟩ := su_right_inv hg hd h
  unfold LieP
  rw [← kr_conj d h]
  exact pres_mul (pres_mul (hY g hg hd) hN) (hY g' hg' hd')

/-- **Step 1**: `sG d (Q_a B P_b)` preserves `Y` for every `B`. -/
theorem lieP_qa (h6 : (6 : K) ≠ 0) (hσ1 : σ ≠ RingEquiv.refl K) (hσ2 : ∀ a, σ (σ a) = a)
    (X : UCoords σ H m r) (B : Matrix (Fin m) (Fin m) K) :
    LieP d Y (X.Qa * B * X.Pb) := by
  have h2 : (2 : K) ≠ 0 := fun h => h6 (by rw [show (6 : K) = 2 * 3 by norm_num, h, zero_mul])
  have h3 : (3 : K) ≠ 0 := fun h => h6 (by rw [show (6 : K) = 2 * 3 by norm_num, h, mul_zero])
  have h12 : (12 : K) ≠ 0 := by
    rw [show (12 : K) = 2 * 2 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h3
  -- skew-Hermitian `B`
  have skew : ∀ B : Matrix (Fin m) (Fin m) K, ct σ B = -B → LieP d Y (X.Qa * B * X.Pb) := by
    intro B hB
    obtain ⟨u1, u2⟩ := uc_qa_unitary_aux X hB
    refine pres_sG_of_pres (uc_qa_sq X B) h12 fun t ht => hY _ (unitary_one_add u1 u2 ?_)
      (uc_qa_det X B t)
    rcases ht with rfl | rfl | rfl | rfl
    · exact map_one σ
    · rw [map_neg, map_one]
    · exact map_ofNat σ 2
    · rw [map_neg, map_ofNat]
  -- a skew element of `K`
  obtain ⟨μ, hμ⟩ : ∃ μ : K, σ μ ≠ μ := by
    by_contra h
    push Not at h
    exact hσ1 (RingEquiv.ext h)
  have hθ0 : μ - σ μ ≠ 0 := sub_ne_zero.2 (Ne.symm hμ)
  have hσθ : σ (μ - σ μ) = -(μ - σ μ) := by rw [map_sub, hσ2]; ring
  have hσ2' : σ 2⁻¹ = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  obtain ⟨S1, hS1d⟩ : ∃ S, S = (2 : K)⁻¹ • (B - ct σ B) := ⟨_, rfl⟩
  obtain ⟨S2, hS2d⟩ : ∃ S, S = (μ - σ μ)⁻¹ • ((2 : K)⁻¹ • (B + ct σ B)) := ⟨_, rfl⟩
  have hS1 : ct σ S1 = -S1 := by
    subst hS1d
    ext i j
    simp only [ct_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_mul, map_sub, hσ2,
      hσ2', Matrix.neg_apply]
    ring
  have hS2 : ct σ S2 = -S2 := by
    subst hS2d
    ext i j
    simp only [ct_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add, hσ2,
      hσ2', map_inv₀, hσθ, Matrix.neg_apply]
    rw [inv_neg]
    ring
  have hB : B = S1 + (μ - σ μ) • S2 := by
    rw [hS1d, hS2d, smul_smul, mul_inv_cancel₀ hθ0, one_smul, ← smul_add, sub_add_add_cancel,
      ← two_smul K B, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [hB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact lieP_add (skew S1 hS1) (lieP_smul _ (skew S2 hS2))

/-- **Step 2**: the elementary matrices through `Z`. If `sG d (Q_b B P_a)` preserves `Y` for every
`B`, then so do `sG d (Q_z E_{sl} P_a)` and `sG d (Q_b E_{ls} P_z)`. -/
theorem lieP_z (h2 : (2 : K) ≠ 0) (hσ2 : ∀ a, σ (σ a) = a) (X : UCoords σ H m r)
    (hL : ∀ B, LieP d Y (X.Qb * B * X.Pa)) (s : Fin r) {k l : Fin m} (hkl : k ≠ l) :
    LieP d Y (X.Qz * Matrix.single s l (1 : K) * X.Pa) ∧
      LieP d Y (X.Qb * Matrix.single l s (1 : K) * X.Pz) := by
  -- the root elements `g_t = 1 + N_t`, `t = ±1`, through `Z`
  obtain ⟨N, hNdef⟩ : ∃ N : K → Matrix (Fin n) (Fin n) K, N = fun t =>
      X.nm (Matrix.single k k (-(2⁻¹ * (t * t)))) (Matrix.single k s (-t)) (Matrix.single s k t) :=
    ⟨_, rfl⟩
  have hσ2' : σ 2⁻¹ = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  have hunit : ∀ t : K, σ t = t → ct σ (1 + N t) * H * (1 + N t) = H := by
    intro t ht
    rw [hNdef]
    refine uc_nm_unitary' X ?_ ?_ hσ2
    · rw [ct_single, ht, ← Matrix.single_neg]
    · rw [ct_single, ct_single, ht, Matrix.single_mul_single_same, ← Matrix.single_add,
        ← Matrix.single_add]
      simp only [map_neg, map_mul, hσ2', ht]
      rw [show -(2⁻¹ * (t * t)) + -(2⁻¹ * (t * t)) + t * t = 0 by field_simp; ring,
        Matrix.single_zero]
  have hconj : ∀ t : K, σ t = t → ∀ Z : Matrix (Fin n) (Fin n) K, LieP d Y Z →
      LieP d Y ((1 + N t) * Z * (1 - N t + N t * N t)) := fun t ht Z hZ => by
    refine lieP_conj d hY (hunit t ht) ?_ ?_ hZ
    · rw [hNdef]; exact uc_nm_det X _ _ _
    · rw [hNdef]; exact uc_nm_inv X _ _ _
  have hPaN : ∀ t, X.Pa * N t = Matrix.single k k (-(2⁻¹ * (t * t))) * X.Pb +
      Matrix.single k s (-t) * X.Pz := by
    intro t
    simp only [hNdef, UCoords.nm, Matrix.mul_add, ← Matrix.mul_assoc, X.haa, X.haz,
      Matrix.one_mul, Matrix.zero_mul, add_zero]
  have hPbN : ∀ t, X.Pb * N t = 0 := by
    intro t
    simp only [hNdef, UCoords.nm, Matrix.mul_add, ← Matrix.mul_assoc, X.hba, X.hbz,
      Matrix.zero_mul, add_zero]
  have hPzN : ∀ t, X.Pz * N t = Matrix.single s k t * X.Pb := by
    intro t
    simp only [hNdef, UCoords.nm, Matrix.mul_add, ← Matrix.mul_assoc, X.hza, X.hzz,
      Matrix.zero_mul, Matrix.one_mul, zero_add]
  have hNQb : ∀ t (B : Matrix (Fin m) (Fin m) K), N t * (X.Qb * B * X.Pa) =
      X.Qa * (Matrix.single k k (-(2⁻¹ * (t * t))) * B) * X.Pa +
        X.Qz * (Matrix.single s k t * B) * X.Pa := by
    intro t B
    simp only [hNdef, UCoords.nm, Matrix.add_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc X.Pb X.Qb, ← Matrix.mul_assoc X.Pz X.Qb, X.hbb, X.hzb,
      Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have hm1 : σ (-1 : K) = -1 := by rw [map_neg, map_one]
  refine ⟨?_, ?_⟩
  · -- `Y' = Q_b E_{kl} P_a`: `Y' N_t = 0`, so `g_t Y' g_t⁻¹ - Y' = N_t Y'`
    have key : ∀ t : K, σ t = t →
        LieP d Y (N t * (X.Qb * Matrix.single k l (1 : K) * X.Pa)) := by
      intro t ht
      have hYN : X.Qb * Matrix.single k l (1 : K) * X.Pa * N t = 0 := by
        rw [Matrix.mul_assoc, hPaN]
        simp only [Matrix.mul_add, Matrix.mul_assoc, sms_ne k hkl.symm, Matrix.mul_zero,
          add_zero]
      have := lieP_sub (hconj t ht _ (hL (Matrix.single k l 1))) (hL (Matrix.single k l 1))
      rwa [conj_right_zero hYN, add_sub_cancel_left] at this
    have hform : ∀ t : K, N t * (X.Qb * Matrix.single k l (1 : K) * X.Pa) =
        X.Qa * (Matrix.single k k (-(2⁻¹ * (t * t))) * Matrix.single k l 1) * X.Pa +
          t • (X.Qz * Matrix.single s l (1 : K) * X.Pa) := by
      intro t
      rw [hNQb, Matrix.single_mul_single_same (c := t) s k l (1 : K), mul_one,
        show Matrix.single s l t = t • Matrix.single s l (1 : K) by
          rw [Matrix.smul_single, smul_eq_mul, mul_one], Matrix.mul_smul, Matrix.smul_mul]
    have hd := lieP_sub (key 1 (map_one σ)) (key (-1) hm1)
    rw [hform, hform, show ((-1 : K) * -1) = 1 * 1 by ring] at hd
    refine lieP_of_smul h2 ?_
    convert hd using 1
    module
  · -- `Y'' = Q_b E_{lk} P_a`: `N_t Y'' = 0`, so `g_t Y'' g_t⁻¹ - Y'' = -Y'' N_t + Y'' N_t²`
    have hYN : ∀ t, X.Qb * Matrix.single l k (1 : K) * X.Pa * N t =
        X.Qb * Matrix.single l k (-(2⁻¹ * (t * t))) * X.Pb +
          X.Qb * Matrix.single l s (-t) * X.Pz := by
      intro t
      rw [Matrix.mul_assoc _ X.Pa, hPaN]
      simp only [Matrix.mul_add, Matrix.mul_assoc, sms_same, one_mul]
    have hYNN : ∀ t, X.Qb * Matrix.single l k (1 : K) * X.Pa * N t * N t =
        X.Qb * Matrix.single l k (-(t * t)) * X.Pb := by
      intro t
      rw [hYN, Matrix.add_mul]
      simp only [Matrix.mul_assoc, hPbN, hPzN, Matrix.mul_zero, zero_add, sms_same, neg_mul]
    have key : ∀ t : K, σ t = t →
        LieP d Y (-(X.Qb * Matrix.single l k (1 : K) * X.Pa * N t) +
          X.Qb * Matrix.single l k (1 : K) * X.Pa * N t * N t) := by
      intro t ht
      have hNY : N t * (X.Qb * Matrix.single l k (1 : K) * X.Pa) = 0 := by
        rw [hNQb, Matrix.single_mul_single_of_ne _ _ _ _ hkl,
          Matrix.single_mul_single_of_ne _ _ _ _ hkl]
        simp
      rw [← conj_left_zero hNY]
      exact lieP_sub (hconj t ht _ (hL (Matrix.single l k 1))) (hL (Matrix.single l k 1))
    have hCz : ∀ t : K, X.Qb * Matrix.single l s (-t) * X.Pz =
        (-t) • (X.Qb * Matrix.single l s (1 : K) * X.Pz) := by
      intro t
      rw [show Matrix.single l s (-t) = (-t) • Matrix.single l s (1 : K) by
          rw [Matrix.smul_single, smul_eq_mul, mul_one], Matrix.mul_smul, Matrix.smul_mul]
    have hd := lieP_sub (key 1 (map_one σ)) (key (-1) hm1)
    rw [hYNN, hYNN, hYN, hYN, hCz, hCz, show ((-1 : K) * -1) = 1 * 1 by ring] at hd
    refine lieP_of_smul h2 ?_
    convert hd using 1
    module

/-- **The comparison** (`cubic:highest-weight-setup`, `cubic:finite-restriction`, for `SU_n` and `p > 3`): a subspace of
the pure cube (`d = false`) or of the mixed product (`d = true`) that is invariant under
`SU(σ, H)` is invariant under `SL_n(K)`, when `6 ≠ 0` in `K` and `n ≥ 4`. -/
theorem sl_pres_of_su [Fintype K] (h6 : (6 : K) ≠ 0) (hV : (ClForm.unitary σ H).Valid)
    (hn : 4 ≤ n) (h : Matrix (Fin n) (Fin n) K) (hh : h.det = 1) : Pres Y (actG d h) := by
  have h2 : (2 : K) ≠ 0 := fun h => h6 (by rw [show (6 : K) = 2 * 3 by norm_num, h, zero_mul])
  obtain ⟨X⟩ := exists_uCoords_odd (m := n / 2) (r := n % 2) h2 hV (by omega)
  obtain ⟨hσ1, hσ2, -, -⟩ := hV
  obtain ⟨k₀, k₁, hk⟩ : ∃ a b : Fin (n / 2), b ≠ a :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  -- the monoid of matrices whose action preserves `Y`
  let S : Submonoid (Matrix (Fin n) (Fin n) K) :=
    { carrier := {g | Pres Y (actG d g)}
      mul_mem' := fun {a b} ha hb => by
        show Pres Y (actG d (a * b))
        rw [actG_mul]; exact pres_mul ha hb
      one_mem' := by show Pres Y (actG d 1); rw [actG_one]; exact pres_one }
  have hexp : ∀ N : Matrix (Fin n) (Fin n) K, N * N = 0 → LieP d Y N → 1 + N ∈ S := by
    intro N hN hL
    show Pres Y (actG d (1 + N))
    have := pres_actG_of_pres_sG hN h6 hL 1
    rwa [one_smul] at this
  have hU : ∀ B, LieP d Y (X.Qa * B * X.Pb) := lieP_qa d hY h6 hσ1 hσ2 X
  have hL : ∀ B, LieP d Y (X.Qb * B * X.Pa) := lieP_qa d hY h6 hσ1 hσ2 X.swap
  refine X.sl_mem (by omega) S k₀ (fun B => ?_) (fun B => ?_) (fun s c => ?_) (fun s c => ?_) h hh
  · have e : X.nm B 0 0 = X.Qa * B * X.Pb := by simp [UCoords.nm]
    rw [e]
    exact hexp _ (uc_qa_sq X B) (hU B)
  · have e : X.swap.nm B 0 0 = X.Qb * B * X.Pa := by simp [UCoords.nm, UCoords.swap]
    rw [e]
    exact hexp _ (uc_qa_sq X.swap B) (hL B)
  · have e : X.nm 0 0 (c • Matrix.single s k₀ (1 : K)) =
        c • (X.Qz * Matrix.single s k₀ (1 : K) * X.Pb) := by
      simp only [UCoords.nm, Matrix.mul_zero, Matrix.zero_mul, zero_add]
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [e]
    refine hexp _ ?_ (lieP_smul c (lieP_z d hY h2 hσ2 X.swap hU s hk).1)
    rw [Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X.Pb X.Qz, X.hbz, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero,
      smul_zero, smul_zero]
  · have e : X.nm 0 (c • Matrix.single k₀ s (1 : K)) 0 =
        c • (X.Qa * Matrix.single k₀ s (1 : K) * X.Pz) := by
      simp only [UCoords.nm, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [e]
    refine hexp _ ?_ (lieP_smul c (lieP_z d hY h2 hσ2 X.swap hU s hk).2)
    rw [Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X.Pz X.Qa, X.hza, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero,
      smul_zero, smul_zero]

end Span

end GroupIso.W13Ax
