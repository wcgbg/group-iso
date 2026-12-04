import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-!
# Unipotent radicals of totally isotropic families

Elementary tools for `classical_nonalternating` (`transport:structural-guarantees-recursive-data`). The setting is a form
`h(x, y) = σ(x)ᵀ G y` on `K^a` (`hf`), for a ring endomorphism `σ` of `K` (the identity for
bilinear forms, an involution for Hermitian forms), with `h(y, x) = ε σ(h(x, y))`, `ε = ±1`.

For a family `e_1, …, e_w` spanning a totally isotropic subspace and a `w × w` matrix `S`, the
matrix `N_S = E S R` (`radN`: `E` has columns `e_i`, `R` has rows `x ↦ h(e_j, x)`) satisfies
`N_S N_{S'} = 0`, so `X_S = 1 + N_S` (`radX`) is invertible and `X_S X_{S'} = X_{S + S'}`:
`S ↦ X_S` is a homomorphism from the additive group of matrices. If `S_ji = -ε σ(S_ij)`, then
`X_S` is an isometry of `h` (`radX_isometry`), and `det X_S = 1` (`det_radX`). If moreover
`h(e_i, f_j) = δ_ij` for a second family `f`, then `S ↦ X_S` is injective (`radN_eq_zero`), and if
`f` is totally isotropic, `X_S` commutes with `Y_R = 1 + N^f_R` only if `R S = 0`
(`radX_comm`).

* `skewS`: the matrices `S` with `S_ji = -ε σ(S_ij)` and zero diagonal, parametrised by their
  entries above the diagonal (`Pairs w`, with `card_pairs`).
-/

namespace GroupIso.Deg2.R2b

open Matrix

section Form

variable {K : Type*} [Field K] {a : ℕ} (σ : K →+* K) (G : Matrix (Fin a) (Fin a) K)

/-- The conjugate `σ(x)` of a vector. -/
def cv (x : Fin a → K) : Fin a → K := fun i => σ (x i)

/-- The form `h(x, y) = σ(x)ᵀ G y`. -/
def hf (x y : Fin a → K) : K := cv σ x ⬝ᵥ G *ᵥ y

variable {σ G}

@[simp] theorem cv_add (x y : Fin a → K) : cv σ (x + y) = cv σ x + cv σ y := by
  ext i; simp [cv]

@[simp] theorem cv_smul (c : K) (x : Fin a → K) : cv σ (c • x) = σ c • cv σ x := by
  ext i; simp [cv]

@[simp] theorem cv_zero : cv σ (0 : Fin a → K) = 0 := by ext i; simp [cv]

@[simp] theorem cv_neg (x : Fin a → K) : cv σ (-x) = -cv σ x := by ext i; simp [cv]

@[simp] theorem cv_sub (x y : Fin a → K) : cv σ (x - y) = cv σ x - cv σ y := by
  ext i; simp [cv]

@[simp] theorem cv_sum {ι : Type*} (s : Finset ι) (x : ι → Fin a → K) :
    cv σ (∑ i ∈ s, x i) = ∑ i ∈ s, cv σ (x i) := by
  ext r; simp [cv, Finset.sum_apply, map_sum]

theorem cv_mulVec (M : Matrix (Fin a) (Fin a) K) (x : Fin a → K) :
    cv σ (M *ᵥ x) = M.map σ *ᵥ cv σ x := by
  funext i; exact RingHom.map_mulVec σ M x i

@[simp] theorem hf_add_left (x y z : Fin a → K) : hf σ G (x + y) z = hf σ G x z + hf σ G y z := by
  simp [hf, add_dotProduct]

@[simp] theorem hf_add_right (x y z : Fin a → K) : hf σ G x (y + z) = hf σ G x y + hf σ G x z := by
  simp [hf, mulVec_add, dotProduct_add]

@[simp] theorem hf_sub_left (x y z : Fin a → K) : hf σ G (x - y) z = hf σ G x z - hf σ G y z := by
  simp [hf, sub_dotProduct]

@[simp] theorem hf_sub_right (x y z : Fin a → K) : hf σ G x (y - z) = hf σ G x y - hf σ G x z := by
  simp [hf, mulVec_sub, dotProduct_sub]

@[simp] theorem hf_smul_left (c : K) (x y : Fin a → K) : hf σ G (c • x) y = σ c * hf σ G x y := by
  simp [hf, smul_dotProduct]

@[simp] theorem hf_smul_right (c : K) (x y : Fin a → K) : hf σ G x (c • y) = c * hf σ G x y := by
  simp [hf, mulVec_smul, dotProduct_smul]

@[simp] theorem hf_zero_left (y : Fin a → K) : hf σ G 0 y = 0 := by simp [hf]

@[simp] theorem hf_zero_right (x : Fin a → K) : hf σ G x 0 = 0 := by simp [hf]

@[simp] theorem hf_neg_left (x y : Fin a → K) : hf σ G (-x) y = -hf σ G x y := by
  simp [hf, neg_dotProduct]

@[simp] theorem hf_neg_right (x y : Fin a → K) : hf σ G x (-y) = -hf σ G x y := by
  simp [hf, mulVec_neg, dotProduct_neg]

@[simp] theorem hf_sum_left {ι : Type*} (s : Finset ι) (x : ι → Fin a → K) (y : Fin a → K) :
    hf σ G (∑ i ∈ s, x i) y = ∑ i ∈ s, hf σ G (x i) y := by
  simp [hf, sum_dotProduct]

@[simp] theorem hf_sum_right {ι : Type*} (s : Finset ι) (x : Fin a → K) (y : ι → Fin a → K) :
    hf σ G x (∑ i ∈ s, y i) = ∑ i ∈ s, hf σ G x (y i) := by
  simp [hf, mulVec_sum, dotProduct_sum]

theorem hf_mulVec (M : Matrix (Fin a) (Fin a) K) (x y : Fin a → K) :
    hf σ G (M *ᵥ x) (M *ᵥ y) = cv σ x ⬝ᵥ ((M.map σ)ᵀ * G * M) *ᵥ y := by
  rw [hf, cv_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc]

theorem cv_single (i : Fin a) : cv σ (Pi.single i (1 : K)) = Pi.single i 1 := by
  ext r; by_cases h : r = i
  · subst h; simp [cv]
  · simp [cv, h]

/-- A matrix `M` is an isometry of `h` iff `(M^σ)ᵀ G M = G`. -/
theorem isometry_of_hf {M : Matrix (Fin a) (Fin a) K}
    (h : ∀ x y, hf σ G (M *ᵥ x) (M *ᵥ y) = hf σ G x y) : (M.map σ)ᵀ * G * M = G := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  rw [hf_mulVec, hf, cv_single] at this
  simpa [single_dotProduct, mulVec_single_one] using this

/-! ### The matrices of a family -/

variable (σ G)

/-- The `a × w` matrix with columns `e_i`. -/
def colM {w : ℕ} (e : Fin w → Fin a → K) : Matrix (Fin a) (Fin w) K := Matrix.of fun r i => e i r

/-- The `w × a` matrix with rows `x ↦ h(e_j, x)`. -/
def rowM {w : ℕ} (e : Fin w → Fin a → K) : Matrix (Fin w) (Fin a) K :=
  Matrix.of fun j r => (cv σ (e j) ᵥ* G) r

variable {σ G}

theorem colM_mulVec {w : ℕ} (e : Fin w → Fin a → K) (c : Fin w → K) :
    colM e *ᵥ c = ∑ i, c i • e i := by
  ext r; simp [colM, mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem rowM_mulVec {w : ℕ} (e : Fin w → Fin a → K) (x : Fin a → K) :
    rowM σ G e *ᵥ x = fun j => hf σ G (e j) x := by
  ext j; simp only [rowM, hf, dotProduct_mulVec]; rfl

theorem rowM_mul_colM {w w' : ℕ} (e : Fin w → Fin a → K) (e' : Fin w' → Fin a → K) :
    rowM σ G e * colM e' = Matrix.of fun j i => hf σ G (e j) (e' i) := by
  ext j i
  have := congrFun (rowM_mulVec (σ := σ) (G := G) e (e' i)) j
  simp only [Matrix.of_apply]
  rw [← this]
  simp only [Matrix.mul_apply, colM, Matrix.of_apply, mulVec, dotProduct]

variable (σ G)

/-- `N_S = E S R`: `x ↦ Σ_i (Σ_j S_ij h(e_j, x)) e_i`. -/
def radN {w : ℕ} (e : Fin w → Fin a → K) (S : Matrix (Fin w) (Fin w) K) :
    Matrix (Fin a) (Fin a) K :=
  colM e * S * rowM σ G e

variable {σ G}

theorem radN_mulVec {w : ℕ} (e : Fin w → Fin a → K) (S : Matrix (Fin w) (Fin w) K)
    (x : Fin a → K) :
    radN σ G e S *ᵥ x = ∑ i, (∑ j, S i j * hf σ G (e j) x) • e i := by
  rw [radN, ← mulVec_mulVec, ← mulVec_mulVec, rowM_mulVec, colM_mulVec]
  simp [mulVec, dotProduct]

theorem radN_add {w : ℕ} (e : Fin w → Fin a → K) (S S' : Matrix (Fin w) (Fin w) K) :
    radN σ G e (S + S') = radN σ G e S + radN σ G e S' := by
  simp [radN, Matrix.mul_add, Matrix.add_mul]

theorem radN_zero {w : ℕ} (e : Fin w → Fin a → K) : radN σ G e 0 = 0 := by
  simp [radN]

variable (σ G) in
/-- A totally isotropic family: `h(e_i, e_j) = 0`. -/
def IsoFam {w : ℕ} (e : Fin w → Fin a → K) : Prop := ∀ i j, hf σ G (e i) (e j) = 0

theorem rowM_mul_colM_eq_zero {w : ℕ} {e : Fin w → Fin a → K} (he : IsoFam σ G e) :
    rowM σ G e * colM e = 0 := by
  rw [rowM_mul_colM]; ext j i; simp [he j i]

theorem radN_mul_radN {w : ℕ} {e : Fin w → Fin a → K} (he : IsoFam σ G e)
    (S S' : Matrix (Fin w) (Fin w) K) : radN σ G e S * radN σ G e S' = 0 := by
  have h0 := rowM_mul_colM_eq_zero he
  simp only [radN, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rowM σ G e) (colM e), h0]
  simp

variable (σ G)

/-- `X_S = 1 + N_S`, invertible with inverse `1 - N_S`. -/
def radX {w : ℕ} (e : Fin w → Fin a → K) (he : IsoFam σ G e) (S : Matrix (Fin w) (Fin w) K) :
    GL (Fin a) K :=
  ⟨1 + radN σ G e S, 1 - radN σ G e S,
    by rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, radN_mul_radN he]; simp,
    by rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, radN_mul_radN he]; simp⟩

variable {σ G}

theorem radX_val {w : ℕ} {e : Fin w → Fin a → K} (he : IsoFam σ G e)
    (S : Matrix (Fin w) (Fin w) K) :
    ((radX σ G e he S : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) = 1 + radN σ G e S := rfl

theorem radX_mulVec {w : ℕ} {e : Fin w → Fin a → K} (he : IsoFam σ G e)
    (S : Matrix (Fin w) (Fin w) K) (x : Fin a → K) :
    ((radX σ G e he S : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ x =
      x + ∑ i, (∑ j, S i j * hf σ G (e j) x) • e i := by
  rw [radX_val, add_mulVec, one_mulVec, radN_mulVec]

theorem radX_mul {w : ℕ} {e : Fin w → Fin a → K} (he : IsoFam σ G e)
    (S S' : Matrix (Fin w) (Fin w) K) :
    radX σ G e he S * radX σ G e he S' = radX σ G e he (S + S') := by
  ext1
  simp only [Units.val_mul, radX_val, radN_add]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, radN_mul_radN he]
  simp only [Matrix.one_mul, Matrix.mul_one, add_zero]
  abel

theorem radX_zero {w : ℕ} {e : Fin w → Fin a → K} (he : IsoFam σ G e) :
    radX σ G e he 0 = 1 := by
  ext1; simp [radX_val, radN_zero]

/-- `det X_S = 1`: `det(1 + E (S R)) = det(1 + S R E) = det 1`. -/
theorem det_radX {w : ℕ} {e : Fin w → Fin a → K} (he : IsoFam σ G e)
    (S : Matrix (Fin w) (Fin w) K) :
    ((radX σ G e he S : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).det = 1 := by
  rw [radX_val, radN, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc,
    rowM_mul_colM_eq_zero he]
  simp

variable (σ) in
/-- The skew condition `S_ji = -ε σ(S_ij)`. -/
def IsSkew (ε : K) {w : ℕ} (S : Matrix (Fin w) (Fin w) K) : Prop :=
  ∀ i j, S j i = -(ε * σ (S i j))

/-- **`X_S` is an isometry of `h`** when `S` is skew: `h(N x, y) + h(x, N y) = 0` and
`h(N x, N y) = 0`. -/
theorem radX_isometry {ε : K} (hε : ε * ε = 1)
    (hsym : ∀ x y, hf σ G y x = ε * σ (hf σ G x y))
    {w : ℕ} {e : Fin w → Fin a → K} (he : IsoFam σ G e)
    {S : Matrix (Fin w) (Fin w) K} (hS : IsSkew σ ε S) (x y : Fin a → K) :
    hf σ G (((radX σ G e he S : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ x)
      (((radX σ G e he S : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ y) = hf σ G x y := by
  rw [radX_mulVec, radX_mulVec]
  have hconj : ∀ j, σ (hf σ G (e j) x) = ε * hf σ G x (e j) := fun j => by
    rw [hsym (e j) x, ← mul_assoc, hε, one_mul]
  simp only [hf_add_left, hf_add_right, hf_sum_left, hf_sum_right, hf_smul_left, hf_smul_right,
    he _ _, mul_zero, Finset.sum_const_zero, add_zero, map_sum, map_mul, hconj]
  -- the cross terms cancel
  have key : ∑ i, (∑ j, σ (S i j) * (ε * hf σ G x (e j))) * hf σ G (e i) y +
      ∑ i, (∑ j, S i j * hf σ G (e j) y) * hf σ G x (e i) = 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i j => S i j * hf σ G (e j) y * hf σ G x (e i)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hS i j]
    ring
  linear_combination key

/-- The matrix identity of an isometry of `h`. -/
theorem radX_isometry_mat {ε : K} (hε : ε * ε = 1)
    (hsym : ∀ x y, hf σ G y x = ε * σ (hf σ G x y))
    {w : ℕ} {e : Fin w → Fin a → K} (he : IsoFam σ G e)
    {S : Matrix (Fin w) (Fin w) K} (hS : IsSkew σ ε S) :
    ((((radX σ G e he S : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)).map σ)ᵀ * G *
      ((radX σ G e he S : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) = G :=
  isometry_of_hf (radX_isometry hε hsym he hS)

variable (σ G) in
/-- A dual pair of families: `h(e_i, f_j) = δ_ij`. -/
def IsDual {w : ℕ} (e f : Fin w → Fin a → K) : Prop :=
  ∀ i j, hf σ G (e i) (f j) = if i = j then 1 else 0

theorem radN_mulVec_dual {w : ℕ} {e f : Fin w → Fin a → K} (hd : IsDual σ G e f)
    (S : Matrix (Fin w) (Fin w) K) (k : Fin w) :
    radN σ G e S *ᵥ f k = ∑ i, S i k • e i := by
  have hd' : ∀ j, hf σ G (e j) (f k) = if j = k then 1 else 0 := fun j => hd j k
  rw [radN_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [hd']

theorem coeff_eq_zero_of_dual {w : ℕ} {e f : Fin w → Fin a → K} (hd : IsDual σ G e f)
    {c : Fin w → K} (hc : ∑ i, c i • e i = 0) (k : Fin w) : c k = 0 := by
  have hd' : ∀ j, hf σ G (e j) (f k) = if j = k then 1 else 0 := fun j => hd j k
  have := congrArg (fun v => hf σ G v (f k)) hc
  simp only [hf_sum_left, hf_smul_left, hd', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hf_zero_left] at this
  exact (map_eq_zero σ).1 this

/-- **Injectivity**: if `h(e_i, f_j) = δ_ij`, then `N_S = 0` only for `S = 0`. -/
theorem radN_eq_zero {w : ℕ} {e f : Fin w → Fin a → K} (hd : IsDual σ G e f)
    {S : Matrix (Fin w) (Fin w) K} (h : radN σ G e S = 0) : S = 0 := by
  ext i k
  have h1 := radN_mulVec_dual hd S k
  rw [h, zero_mulVec] at h1
  exact coeff_eq_zero_of_dual hd h1.symm i

theorem radX_injective {w : ℕ} {e f : Fin w → Fin a → K} (he : IsoFam σ G e)
    (hd : IsDual σ G e f) {S S' : Matrix (Fin w) (Fin w) K}
    (h : radX σ G e he S = radX σ G e he S') : S = S' := by
  have h1 := congrArg (fun g : GL (Fin a) K => (g : Matrix (Fin a) (Fin a) K)) h
  simp only [radX_val, add_right_inj] at h1
  have h2 : radN σ G e (S - S') = 0 := by
    rw [sub_eq_add_neg, radN_add, h1, ← radN_add, add_neg_cancel, radN_zero]
  exact sub_eq_zero.1 (radN_eq_zero hd h2)

theorem hf_sum_dual {w : ℕ} {e f : Fin w → Fin a → K} (hd : IsDual σ G e f) (x : Fin w → K)
    (m : Fin w) : hf σ G (e m) (∑ c, x c • f c) = x m := by
  have hd' : ∀ c, hf σ G (e m) (f c) = if m = c then 1 else 0 := fun c => hd m c
  simp [hd']

/-- **Non-commutation of opposite radicals**: if `X_S` commutes with `Y_R`, then `R S = 0`. -/
theorem radX_comm {ε : K} (hε : ε * ε = 1)
    (hsym : ∀ x y, hf σ G y x = ε * σ (hf σ G x y))
    {w : ℕ} {e f : Fin w → Fin a → K} (he : IsoFam σ G e) (hfi : IsoFam σ G f)
    (hd : IsDual σ G e f) {S R : Matrix (Fin w) (Fin w) K}
    (hc : radX σ G e he S * radX σ G f hfi R = radX σ G f hfi R * radX σ G e he S) :
    R * S = 0 := by
  have hε0 : ε ≠ 0 := fun h0 => by simp [h0] at hε
  have hfe : ∀ b i, hf σ G (f b) (e i) = if i = b then ε else 0 := fun b i => by
    rw [hsym (e i) (f b), hd i b]; split_ifs <;> simp
  ext m k
  have hYf : ((radX σ G f hfi R : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ f k = f k := by
    rw [radX_mulVec]
    have : ∀ j, hf σ G (f j) (f k) = 0 := fun j => hfi j k
    simp [this]
  have hXf : ((radX σ G e he S : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ f k =
      f k + ∑ i, S i k • e i := by
    rw [radX_val, add_mulVec, one_mulVec, radN_mulVec_dual hd]
  have hYe : ((radX σ G f hfi R : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ
      (∑ i, S i k • e i) = ∑ i, S i k • e i + ∑ c, (∑ b, R c b * (S b k * ε)) • f c := by
    rw [radX_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp [hfe]
  have h1 := congrArg (fun g : GL (Fin a) K => (g : Matrix (Fin a) (Fin a) K) *ᵥ f k) hc
  simp only [Units.val_mul, ← mulVec_mulVec] at h1
  rw [hYf, hXf, mulVec_add, hYf, hYe] at h1
  have h2 : ∑ c, (∑ b, R c b * (S b k * ε)) • f c = 0 := by
    have h3 : f k + ∑ i, S i k • e i + 0 =
        f k + ∑ i, S i k • e i + ∑ c, (∑ b, R c b * (S b k * ε)) • f c := by
      rw [add_zero]; exact h1.trans (add_assoc _ _ _).symm
    exact (add_left_cancel h3).symm
  have h4 := hf_sum_dual hd (fun c => ∑ b, R c b * (S b k * ε)) m
  rw [h2, hf_zero_right] at h4
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have h5 : (∑ b, R m b * S b k) * ε = 0 := by
    rw [Finset.sum_mul, h4]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  exact (mul_eq_zero.1 h5).resolve_right hε0

end Form

/-! ### Skew matrices parametrised by their entries above the diagonal -/

/-- The pairs `(i, j)` with `i < j`. -/
abbrev Pairs (w : ℕ) : Type := {p : Fin w × Fin w // p.1 < p.2}

section Skew

variable {K : Type*} [Field K] (σ : K →+* K) (ε : K)

/-- The skew matrix with the entries `U` above the diagonal: `S_ij = U_ij` for `i < j`,
`S_ji = -ε σ(U_ij)`, zero diagonal. -/
def skewS {w : ℕ} (U : Pairs w → K) : Matrix (Fin w) (Fin w) K := fun i j =>
  if h : i < j then U ⟨(i, j), h⟩ else if h' : j < i then -(ε * σ (U ⟨(j, i), h'⟩)) else 0

variable {σ ε}

theorem skewS_isSkew (hσε : σ ε = ε) (hε : ε * ε = 1) (hσ : ∀ c, σ (σ c) = c) {w : ℕ}
    (U : Pairs w → K) : IsSkew σ ε (skewS σ ε U) := by
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [skewS, h, h.not_gt]
  · simp [skewS]
  · simp only [skewS, h, h.not_gt, dite_true, dite_false, map_neg, map_mul, hσε, hσ]
    rw [mul_neg, neg_neg, ← mul_assoc, hε, one_mul]

theorem skewS_add {w : ℕ} (U U' : Pairs w → K) :
    skewS σ ε (U + U') = skewS σ ε U + skewS σ ε U' := by
  ext i j
  simp only [skewS, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> simp [mul_add, add_comm]

theorem skewS_zero {w : ℕ} : skewS σ ε (0 : Pairs w → K) = 0 := by
  ext i j; simp [skewS]

theorem skewS_apply_lt {w : ℕ} (U : Pairs w → K) {i j : Fin w} (h : i < j) :
    skewS σ ε U i j = U ⟨(i, j), h⟩ := by
  simp [skewS, h]

theorem skewS_injective {w : ℕ} : Function.Injective (skewS σ ε : (Pairs w → K) → _) := by
  intro U U' h
  funext ⟨⟨i, j⟩, hij⟩
  have := congrFun (congrFun h i) j
  rwa [skewS_apply_lt U hij, skewS_apply_lt U' hij] at this

theorem skewS_diag {w : ℕ} (U : Pairs w → K) (i : Fin w) : skewS σ ε U i i = 0 := by
  simp [skewS]

end Skew

/-- `|{(i, j) : i < j < w}| = w (w - 1) / 2`, as `2 |Pairs w| = w (w - 1)`. -/
theorem two_mul_card_pairs (w : ℕ) : 2 * Fintype.card (Pairs w) = w * (w - 1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    -- pairs in `Fin (w + 1)`: those with `j = last` and the others
    have e : Pairs (w + 1) ≃ Pairs w ⊕ Fin w :=
      { toFun := fun p =>
          if h : p.1.2 = Fin.last w then
            Sum.inr ⟨p.1.1, by
              have := p.2; rw [h] at this; exact Fin.lt_last_iff_ne_last.1 this |> fun h' =>
                Fin.val_lt_last h'⟩
          else
            Sum.inl ⟨(⟨p.1.1, by
              have h1 := p.2
              have h2 : p.1.2.val < w := Fin.val_lt_last h
              exact lt_trans (Fin.lt_def.1 h1) h2⟩, ⟨p.1.2, Fin.val_lt_last h⟩), by
                exact Fin.lt_def.2 (Fin.lt_def.1 p.2)⟩
        invFun := fun s => match s with
          | Sum.inl q => ⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.2 q.2⟩
          | Sum.inr i => ⟨(i.castSucc, Fin.last w), Fin.castSucc_lt_last i⟩
        left_inv := fun p => by
          by_cases h : p.1.2 = Fin.last w
          · simp only [h, dite_true]
            apply Subtype.ext; ext <;> simp [h]
          · simp only [h, dite_false]
            apply Subtype.ext; ext <;> simp
        right_inv := fun s => by
          rcases s with q | i
          · have : q.1.2.castSucc ≠ Fin.last w := Fin.castSucc_ne_last _
            simp [this]
          · simp }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, mul_add, ih]
    cases w with
    | zero => simp
    | succ w => simp only [Nat.add_sub_cancel]; ring

end GroupIso.Deg2.R2b
