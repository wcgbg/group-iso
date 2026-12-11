import GroupIso.ThreeTensor.Alg3.PairingInstMath
import GroupIso.ThreeTensor.Alg3.PairingField
import GroupIso.ThreeTensor.Alg2.Data

/-!
# Transport modulo pairing insertions: lifting through `θ`

`cubic:pairing-transport`: the recovery of the answer in `H` lifts each returned triple of matrices
through the joint action `θ : H → ∏_i GL(X_i)`. The lift is one call of
`GroupIso.MTC.prop_affine_transporter_flag` on the instance `atL I γ` (`PairingDefs.lean`): `H`
acts on `⊕_i Mat_{d_i}` (column-major coordinates) by left multiplication with `ρ_i`, from the
transposed blocks `γ_iᵀ` to the identity, with the flag of the leading columns.

* Index arithmetic: a coordinate `q` of `⊕_i Mat_{d_i}` is `offQ b + r + d_b c` with block
  `b = blkQ q`, row `r = rowQ q` and column `c = colQ q` (`idx_decomp`, `idx_encode`); it lies
  below the end of the global column `j` exactly when its global column is at most `j`
  (`lt_endQ_iff`).
* `lmulM`: the matrices of left multiplication, a homomorphism `H →* Matrix` (`lmulHom`), with
  the listed matrices on the generators (`lmulHom_linOK`).
* `atL_valid`: the instance is valid; `atL_trans`: its transporter is
  `{h : X_i(h) = X_i(h₀), i = 0, 1, 2}` when the blocks of `γ` are the `X_i(h₀)`.
-/

namespace GroupIso.ThreeTensor.Alg3

open Matrix GroupIso.GroupIsoSec.CohomAlg2

/-! ### Index arithmetic -/

section Index

variable (dims : List ℕ)

theorem offQ_zero : offQ dims 0 = 0 := rfl

theorem offQ_one : offQ dims 1 = dd dims 0 * dd dims 0 := rfl

theorem offQ_two : offQ dims 2 = dd dims 0 * dd dims 0 + dd dims 1 * dd dims 1 := rfl

theorem dimQ_eq : dimQ dims = dd dims 0 * dd dims 0 + dd dims 1 * dd dims 1 +
    dd dims 2 * dd dims 2 := rfl

/-- The block of a coordinate is `0`, `1` or `2`, and the coordinate lies in it. -/
theorem blkQ_spec {q : ℕ} (hq : q < dimQ dims) :
    blkQ dims q < 3 ∧ offQ dims (blkQ dims q) ≤ q ∧
      q < offQ dims (blkQ dims q) + dd dims (blkQ dims q) * dd dims (blkQ dims q) := by
  rw [dimQ_eq] at hq
  unfold blkQ
  rw [offQ_one, offQ_two]
  split_ifs with h1 h2
  · exact ⟨by norm_num, by rw [offQ_zero]; omega, by rw [offQ_zero]; omega⟩
  · exact ⟨by norm_num, by rw [offQ_one]; omega, by rw [offQ_one]; omega⟩
  · exact ⟨by norm_num, by rw [offQ_two]; omega, by rw [offQ_two]; omega⟩

/-- **Decomposition of a coordinate**: `q = offQ b + r + d_b c` with `r, c < d_b`. -/
theorem idx_decomp {q : ℕ} (hq : q < dimQ dims) :
    offQ dims (blkQ dims q) + rowQ dims q + dd dims (blkQ dims q) * colQ dims q = q ∧
      rowQ dims q < dd dims (blkQ dims q) ∧ colQ dims q < dd dims (blkQ dims q) := by
  obtain ⟨-, h1, h2⟩ := blkQ_spec dims hq
  set b := blkQ dims q
  set o := offQ dims b
  set d := dd dims b
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h] at h2; omega
    · exact h
  have hlt : q - o < d * d := by omega
  refine ⟨?_, Nat.mod_lt _ hd, (Nat.div_lt_iff_lt_mul hd).2 hlt⟩
  show o + (q - o) % d + d * ((q - o) / d) = q
  rw [add_assoc, Nat.mod_add_div]
  omega

/-- **Encoding of a coordinate**: `offQ b + r + d_b c` has block `b`, row `r` and column `c`. -/
theorem idx_encode {b r c : ℕ} (hb : b < 3) (hr : r < dd dims b) (hc : c < dd dims b) :
    offQ dims b + r + dd dims b * c < dimQ dims ∧ blkQ dims (offQ dims b + r + dd dims b * c) = b ∧
      rowQ dims (offQ dims b + r + dd dims b * c) = r ∧
      colQ dims (offQ dims b + r + dd dims b * c) = c := by
  have hrc : r + dd dims b * c < dd dims b * dd dims b := by
    have : dd dims b * c + dd dims b ≤ dd dims b * dd dims b := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
    omega
  have hblk : blkQ dims (offQ dims b + r + dd dims b * c) = b := by
    unfold blkQ
    rw [offQ_one, offQ_two]
    interval_cases b
    · rw [offQ_zero]; split_ifs <;> omega
    · rw [offQ_one]; split_ifs <;> omega
    · rw [offQ_two]; split_ifs <;> omega
  have hdim : offQ dims b + r + dd dims b * c < dimQ dims := by
    rw [dimQ_eq]
    interval_cases b
    · rw [offQ_zero]; omega
    · rw [offQ_one]; omega
    · rw [offQ_two]; omega
  have hd : 0 < dd dims b := by omega
  have hsub : offQ dims b + r + dd dims b * c - offQ dims b = r + dd dims b * c := by omega
  refine ⟨hdim, hblk, ?_, ?_⟩
  · unfold rowQ
    rw [hblk, hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · unfold colQ
    rw [hblk, hsub, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr, zero_add]

/-- Two coordinates with the same block, row and column are equal. -/
theorem idx_ext {q q' : ℕ} (hq : q < dimQ dims) (hq' : q' < dimQ dims)
    (hb : blkQ dims q = blkQ dims q') (hr : rowQ dims q = rowQ dims q')
    (hc : colQ dims q = colQ dims q') : q = q' := by
  rw [← (idx_decomp dims hq).1, ← (idx_decomp dims hq').1, hb, hr, hc]

/-- The global column of a coordinate. -/
def gcolQ (q : ℕ) : ℕ :=
  (if blkQ dims q = 0 then 0 else if blkQ dims q = 1 then dd dims 0 else dd dims 0 + dd dims 1) +
    colQ dims q

theorem lt_succ_mul_iff {d c c' r : ℕ} (hr : r < d) : r + d * c < (c' + 1) * d ↔ c ≤ c' := by
  have e1 : (c + 1) * d = d * c + d := by ring
  constructor
  · intro h
    by_contra hcc
    have : (c' + 1) * d ≤ c * d := Nat.mul_le_mul_right _ (by omega)
    have e2 : c * d = d * c := Nat.mul_comm _ _
    omega
  · intro h
    have : (c + 1) * d ≤ (c' + 1) * d := Nat.mul_le_mul_right _ (by omega)
    omega

theorem succ_mul_le_sq {d j : ℕ} (hj : j < d) : (j + 1) * d ≤ d * d := Nat.mul_le_mul_right _ hj

/-- **The leading columns**: a coordinate lies below the end of the global column `j` exactly
when its global column is at most `j`. -/
theorem endQ_of_lt0 {j : ℕ} (h : j < dd dims 0) : endQ dims j = (j + 1) * dd dims 0 := by
  simp only [endQ, h, ↓reduceIte]

theorem endQ_of_lt1 {j : ℕ} (h0 : dd dims 0 ≤ j) (h1 : j < dd dims 0 + dd dims 1) :
    endQ dims j = dd dims 0 * dd dims 0 + (j - dd dims 0 + 1) * dd dims 1 := by
  simp only [endQ, not_lt.2 h0, h1, ↓reduceIte, offQ_one]

theorem endQ_of_ge {j : ℕ} (h : dd dims 0 + dd dims 1 ≤ j) :
    endQ dims j = dd dims 0 * dd dims 0 + dd dims 1 * dd dims 1 +
      (j - dd dims 0 - dd dims 1 + 1) * dd dims 2 := by
  have h0 : ¬ j < dd dims 0 := by omega
  simp only [endQ, h0, not_lt.2 h, ↓reduceIte, offQ_two]

theorem lt_endQ_iff {q j : ℕ} (hq : q < dimQ dims) :
    q < endQ dims j ↔ gcolQ dims q ≤ j := by
  obtain ⟨hb3, -, -⟩ := blkQ_spec dims hq
  obtain ⟨he, hr, hc⟩ := idx_decomp dims hq
  unfold gcolQ
  generalize blkQ dims q = b at *
  generalize rowQ dims q = r at *
  generalize colQ dims q = c at *
  subst he
  have hq0 := (lt_succ_mul_iff (c' := c) hr).2 le_rfl
  have hsq := succ_mul_le_sq hc
  interval_cases b
  · simp only [offQ_zero, zero_add, ↓reduceIte]
    rcases lt_or_ge j (dd dims 0) with h0 | h0
    · rw [endQ_of_lt0 dims h0]; exact lt_succ_mul_iff hr
    rcases lt_or_ge j (dd dims 0 + dd dims 1) with h1 | h1
    · rw [endQ_of_lt1 dims h0 h1]; omega
    · rw [endQ_of_ge dims h1]; omega
  · simp only [offQ_one, one_ne_zero, ↓reduceIte]
    rcases lt_or_ge j (dd dims 0) with h0 | h0
    · rw [endQ_of_lt0 dims h0]; have := succ_mul_le_sq h0; omega
    rcases lt_or_ge j (dd dims 0 + dd dims 1) with h1 | h1
    · rw [endQ_of_lt1 dims h0 h1]
      have := lt_succ_mul_iff (c := c) (c' := j - dd dims 0) hr
      omega
    · rw [endQ_of_ge dims h1]; omega
  · simp only [offQ_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    rcases lt_or_ge j (dd dims 0) with h0 | h0
    · rw [endQ_of_lt0 dims h0]; have := succ_mul_le_sq h0; omega
    rcases lt_or_ge j (dd dims 0 + dd dims 1) with h1 | h1
    · rw [endQ_of_lt1 dims h0 h1]
      have := succ_mul_le_sq (d := dd dims 1) (j := j - dd dims 0) (by omega); omega
    · rw [endQ_of_ge dims h1]
      have := lt_succ_mul_iff (c := c) (c' := j - dd dims 0 - dd dims 1) hr
      omega

/-- **Sums over one column of one block**: the coordinates of block `b` and column `c` are the
`offQ b + r + d_b c`, `r < d_b`. -/
theorem colSum {K : Type*} [AddCommMonoid K] {b c : ℕ} (hb : b < 3) (hc : c < dd dims b)
    (F : Fin (dimQ dims) → K) :
    ∑ q : Fin (dimQ dims), (if blkQ dims q = b ∧ colQ dims q = c then F q else 0) =
      ∑ r : Fin (dd dims b),
        F ⟨offQ dims b + r + dd dims b * c, (idx_encode dims hb r.2 hc).1⟩ := by
  have hd : 0 < dd dims b := by omega
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q => (⟨rowQ dims q % dd dims b, Nat.mod_lt _ hd⟩ : Fin (dd dims b)))
    (fun r => ⟨offQ dims b + r + dd dims b * c, (idx_encode dims hb r.2 hc).1⟩)
    (fun _ _ => Finset.mem_univ _) (fun r _ => ?_) (fun q hq => ?_) (fun r _ => ?_) (fun q hq => ?_)
  · obtain ⟨-, h1, -, h3⟩ := idx_encode dims hb r.2 hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h1, h3⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨he, hr, -⟩ := idx_decomp dims q.2
    rw [hq.1] at he hr
    rw [hq.2] at he
    apply Fin.ext
    simp only
    rw [Nat.mod_eq_of_lt hr]
    exact he
  · obtain ⟨-, -, h2, -⟩ := idx_encode dims hb r.2 hc
    apply Fin.ext
    simp only
    rw [h2, Nat.mod_eq_of_lt r.2]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨he, hr, -⟩ := idx_decomp dims q.2
    rw [hq.1] at he hr
    rw [hq.2] at he
    congr 1
    apply Fin.ext
    simp only
    rw [Nat.mod_eq_of_lt hr]
    exact he.symm

theorem succ_succ_mul (k d : ℕ) : (k + 1 + 1) * d = (k + 1) * d + d := by ring

theorem one_mul' (d : ℕ) : (0 + 1) * d = d := by ring

/-- The ends of the columns increase strictly. -/
theorem endQ_lt_succ {j : ℕ} (hj : j + 1 < ncols dims) : endQ dims j < endQ dims (j + 1) := by
  unfold ncols at hj
  rcases lt_or_ge (j + 1) (dd dims 0) with h0 | h0
  · rw [endQ_of_lt0 dims (j := j) (by omega), endQ_of_lt0 dims (j := j + 1) h0, succ_succ_mul]
    omega
  rcases lt_or_ge j (dd dims 0) with h0' | h0'
  · have e : j + 1 = dd dims 0 := by omega
    rcases lt_or_ge (j + 1) (dd dims 0 + dd dims 1) with h1 | h1
    · rw [endQ_of_lt1 dims (j := j + 1) h0 h1, endQ_of_lt0 dims (j := j) h0',
        show j + 1 - dd dims 0 = 0 by omega, one_mul', e]
      omega
    · rw [endQ_of_ge dims (j := j + 1) h1, endQ_of_lt0 dims (j := j) h0',
        show j + 1 - dd dims 0 - dd dims 1 = 0 by omega, one_mul', e]
      have : 0 < dd dims 2 := by omega
      omega
  rcases lt_or_ge (j + 1) (dd dims 0 + dd dims 1) with h1 | h1
  · rw [endQ_of_lt1 dims (j := j) h0' (by omega), endQ_of_lt1 dims (j := j + 1) h0 h1,
      show j + 1 - dd dims 0 = j - dd dims 0 + 1 by omega, succ_succ_mul]
    omega
  rcases lt_or_ge j (dd dims 0 + dd dims 1) with h1' | h1'
  · have e : j - dd dims 0 + 1 = dd dims 1 := by omega
    rw [endQ_of_lt1 dims (j := j) h0' h1', e, endQ_of_ge dims (j := j + 1) h1,
      show j + 1 - dd dims 0 - dd dims 1 = 0 by omega, one_mul']
    omega
  · rw [endQ_of_ge dims (j := j) h1', endQ_of_ge dims (j := j + 1) h1,
      show j + 1 - dd dims 0 - dd dims 1 = j - dd dims 0 - dd dims 1 + 1 by omega, succ_succ_mul]
    omega

/-- Consecutive ends of columns differ by at most `ncols`. -/
theorem endQ_succ_le (j : ℕ) : endQ dims (j + 1) ≤ endQ dims j + ncols dims := by
  unfold ncols
  rcases lt_or_ge (j + 1) (dd dims 0) with h0 | h0
  · rw [endQ_of_lt0 dims (j := j) (by omega), endQ_of_lt0 dims (j := j + 1) h0, succ_succ_mul]
    omega
  rcases lt_or_ge j (dd dims 0) with h0' | h0'
  · have e : j + 1 = dd dims 0 := by omega
    rcases lt_or_ge (j + 1) (dd dims 0 + dd dims 1) with h1 | h1
    · rw [endQ_of_lt1 dims (j := j + 1) h0 h1, endQ_of_lt0 dims (j := j) h0',
        show j + 1 - dd dims 0 = 0 by omega, one_mul', e]
      omega
    · rw [endQ_of_ge dims (j := j + 1) h1, endQ_of_lt0 dims (j := j) h0',
        show j + 1 - dd dims 0 - dd dims 1 = 0 by omega, one_mul', e]
      have : dd dims 1 = 0 := by omega
      rw [this]; omega
  rcases lt_or_ge (j + 1) (dd dims 0 + dd dims 1) with h1 | h1
  · rw [endQ_of_lt1 dims (j := j) h0' (by omega), endQ_of_lt1 dims (j := j + 1) h0 h1,
      show j + 1 - dd dims 0 = j - dd dims 0 + 1 by omega, succ_succ_mul]
    omega
  rcases lt_or_ge j (dd dims 0 + dd dims 1) with h1' | h1'
  · have e : j - dd dims 0 + 1 = dd dims 1 := by omega
    rw [endQ_of_lt1 dims (j := j) h0' h1', e, endQ_of_ge dims (j := j + 1) h1,
      show j + 1 - dd dims 0 - dd dims 1 = 0 by omega, one_mul']
    omega
  · rw [endQ_of_ge dims (j := j) h1', endQ_of_ge dims (j := j + 1) h1,
      show j + 1 - dd dims 0 - dd dims 1 = j - dd dims 0 - dd dims 1 + 1 by omega, succ_succ_mul]
    omega

/-- The end of the first column. -/
theorem endQ_zero (h : 0 < ncols dims) : 0 < endQ dims 0 ∧ endQ dims 0 ≤ ncols dims := by
  unfold ncols at h ⊢
  rcases lt_or_ge 0 (dd dims 0) with h0 | h0
  · rw [endQ_of_lt0 dims h0, one_mul']; omega
  rcases lt_or_ge 0 (dd dims 0 + dd dims 1) with h1 | h1
  · rw [endQ_of_lt1 dims h0 h1, show 0 - dd dims 0 = 0 by omega, one_mul']
    have : dd dims 0 = 0 := by omega
    rw [this]; omega
  · rw [endQ_of_ge dims h1, show 0 - dd dims 0 - dd dims 1 = 0 by omega, one_mul']
    have h0e : dd dims 0 = 0 := by omega
    have h1e : dd dims 1 = 0 := by omega
    rw [h0e, h1e]; omega

/-- The end of the last column is the dimension. -/
theorem endQ_last (h : 0 < ncols dims) : endQ dims (ncols dims - 1) = dimQ dims := by
  rw [dimQ_eq]
  unfold ncols at h ⊢
  rcases lt_or_ge 0 (dd dims 2) with h2 | h2
  · rw [endQ_of_ge dims (by omega),
      show dd dims 0 + dd dims 1 + dd dims 2 - 1 - dd dims 0 - dd dims 1 + 1 = dd dims 2 by omega]
  have h2e : dd dims 2 = 0 := by omega
  rcases lt_or_ge 0 (dd dims 1) with h1 | h1
  · rw [endQ_of_lt1 dims (by omega) (by omega), h2e,
      show dd dims 0 + dd dims 1 + 0 - 1 - dd dims 0 + 1 = dd dims 1 by omega]
    simp
  · have h1e : dd dims 1 = 0 := by omega
    rw [endQ_of_lt0 dims (by omega), h1e, h2e,
      show dd dims 0 + 0 + 0 - 1 + 1 = dd dims 0 by omega]
    simp

/-- The ends of the columns are at most the dimension. -/
theorem endQ_le_dimQ {j : ℕ} (hj : j < ncols dims) : endQ dims j ≤ dimQ dims := by
  have key : ∀ k, k < ncols dims → endQ dims (ncols dims - 1 - k) ≤ dimQ dims := by
    intro k
    induction k with
    | zero => intro h; rw [Nat.sub_zero, endQ_last dims (by omega)]
    | succ k ih =>
      intro h
      have := endQ_lt_succ dims (j := ncols dims - 1 - (k + 1)) (by omega)
      rw [show ncols dims - 1 - (k + 1) + 1 = ncols dims - 1 - k by omega] at this
      have := ih (by omega)
      omega
  have := key (ncols dims - 1 - j) (by omega)
  rwa [show ncols dims - 1 - (ncols dims - 1 - j) = j by omega] at this

end Index

/-! ### Left multiplication on `⊕_i Mat_{d_i}` -/

section Lmul

variable {I : PairingInst}
  (rp : (i : ℕ) → I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) (ZMod I.p))

/-- The entry `(r, r')` of `ρ_i(h)`, and `0` outside the matrix. -/
def entR (i : ℕ) (h : I.base.H) (r r' : ℕ) : ZMod I.p :=
  if hr : r < I.base.d i ∧ r' < I.base.d i then rp i h ⟨r, hr.1⟩ ⟨r', hr.2⟩ else 0

/-- The matrix of left multiplication by `(ρ_i(h))_i` on `⊕_i Mat_{d_i}`, in column-major
coordinates. -/
def lmulM (h : I.base.H) : Matrix (Fin (dimQ I.base.dims)) (Fin (dimQ I.base.dims)) (ZMod I.p) :=
  fun q q' => if blkQ I.base.dims q = blkQ I.base.dims q' ∧ colQ I.base.dims q = colQ I.base.dims q'
    then entR rp (blkQ I.base.dims q) h (rowQ I.base.dims q) (rowQ I.base.dims q') else 0

theorem entR_mul (i : ℕ) (g h : I.base.H) {r r'' : ℕ} (hr : r < I.base.d i)
    (hr'' : r'' < I.base.d i) :
    ∑ r' : Fin (I.base.d i), entR rp i g r r' * entR rp i h r' r'' = entR rp i (g * h) r r'' := by
  simp only [entR, dite_eq_left (And.intro hr hr''), map_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [dite_eq_left ⟨hr, r'.2⟩, dite_eq_left ⟨r'.2, hr''⟩]

theorem lmulM_mul (g h : I.base.H) : lmulM rp (g * h) = lmulM rp g * lmulM rp h := by
  ext q q''
  obtain ⟨hb3, -, -⟩ := blkQ_spec I.base.dims q.2
  obtain ⟨-, hr, hc⟩ := idx_decomp I.base.dims q.2
  simp only [Matrix.mul_apply, lmulM]
  set b := blkQ I.base.dims q
  set c := colQ I.base.dims q
  set r := rowQ I.base.dims q
  have e : ∀ q' : Fin (dimQ I.base.dims),
      (if b = blkQ I.base.dims q' ∧ c = colQ I.base.dims q' then
        entR rp b g r (rowQ I.base.dims q') else 0) *
      (if blkQ I.base.dims q' = blkQ I.base.dims q'' ∧ colQ I.base.dims q' = colQ I.base.dims q''
        then entR rp (blkQ I.base.dims q') h (rowQ I.base.dims q') (rowQ I.base.dims q'') else 0) =
      if blkQ I.base.dims q' = b ∧ colQ I.base.dims q' = c then
        entR rp b g r (rowQ I.base.dims q') *
          (if b = blkQ I.base.dims q'' ∧ c = colQ I.base.dims q'' then
            entR rp b h (rowQ I.base.dims q') (rowQ I.base.dims q'') else 0) else 0 := by
    intro q'
    by_cases h1 : blkQ I.base.dims q' = b ∧ colQ I.base.dims q' = c
    · rw [ite_eq_left ⟨h1.1.symm, h1.2.symm⟩, ite_eq_left h1, h1.1, h1.2]
    · rw [ite_eq_right (fun h2 => h1 ⟨h2.1.symm, h2.2.symm⟩), ite_eq_right h1, zero_mul]
  simp only [e]
  rw [colSum I.base.dims hb3 hc]
  by_cases h2 : b = blkQ I.base.dims q'' ∧ c = colQ I.base.dims q''
  · rw [ite_eq_left h2]
    simp only [ite_eq_left h2]
    have hr'' : rowQ I.base.dims q'' < dd I.base.dims b := by
      rw [h2.1]; exact (idx_decomp I.base.dims q''.2).2.1
    have hrw : ∀ r' : Fin (dd I.base.dims b),
        rowQ I.base.dims (offQ I.base.dims b + r' + dd I.base.dims b * c) = r' := fun r' =>
      (idx_encode I.base.dims hb3 r'.2 hc).2.2.1
    simp only [hrw]
    exact (entR_mul rp b g h hr hr'').symm
  · rw [ite_eq_right h2]
    simp only [ite_eq_right h2, mul_zero, Finset.sum_const_zero]

theorem lmulM_one : lmulM rp 1 = 1 := by
  ext q q'
  obtain ⟨-, hr, -⟩ := idx_decomp I.base.dims q.2
  simp only [lmulM, Matrix.one_apply]
  by_cases h1 : blkQ I.base.dims q = blkQ I.base.dims q' ∧ colQ I.base.dims q = colQ I.base.dims q'
  · rw [ite_eq_left h1]
    have hr0 : rowQ I.base.dims q < I.base.d (blkQ I.base.dims q) := hr
    have hr' : rowQ I.base.dims q' < I.base.d (blkQ I.base.dims q) := by
      rw [h1.1]; exact (idx_decomp I.base.dims q'.2).2.1
    unfold entR
    rw [dite_eq_left ⟨hr0, hr'⟩, map_one, Matrix.one_apply]
    by_cases h2 : rowQ I.base.dims q = rowQ I.base.dims q'
    · rw [ite_eq_left (Fin.ext h2),
        ite_eq_left (Fin.ext (idx_ext I.base.dims q.2 q'.2 h1.1 h2 h1.2))]
    · rw [ite_eq_right (fun h3 => h2 (congrArg Fin.val h3)),
        ite_eq_right (fun h3 => h2 (by rw [h3]))]
  · rw [ite_eq_right h1, ite_eq_right (fun h3 => h1 (by rw [h3]; exact ⟨rfl, rfl⟩))]

/-- Left multiplication, as a homomorphism. -/
def lmulHom : I.base.H →* Matrix (Fin (dimQ I.base.dims)) (Fin (dimQ I.base.dims)) (ZMod I.p) where
  toFun := lmulM rp
  map_one' := lmulM_one rp
  map_mul' := lmulM_mul rp

end Lmul

/-! ### Spans of leading unit vectors -/

section Std

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The span of the unit vectors `e_s`, `s < e`. -/
def stdSub (n e : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (Set.range fun s : {s : Fin n // (s : ℕ) < e} => Pi.single (s : Fin n) (1 : K))

theorem mem_stdSub {e : ℕ} {v : Fin n → K} : v ∈ stdSub n e ↔ ∀ q : Fin n, e ≤ q → v q = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      intro q hq
      show (Pi.single (s : Fin n) (1 : K) : Fin n → K) q = 0
      rw [Pi.single_apply, ite_eq_right (fun h => by rw [h] at hq; exact absurd s.2 (by omega))]
    | zero => intro q _; rfl
    | add x y _ _ hx hy => intro q hq; simp [hx q hq, hy q hq]
    | smul a x _ hx => intro q hq; simp [hx q hq]
  · intro hv
    rw [pi_eq_sum_univ v]
    refine Submodule.sum_mem _ fun q _ => ?_
    by_cases hq : (q : ℕ) < e
    · have e1 : (fun j => if q = j then (1 : K) else 0) = (Pi.single q (1 : K) : Fin n → K) := by
        funext j; simp [Pi.single_apply, eq_comm]
      rw [e1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨q, hq⟩, rfl⟩)
    · rw [hv q (by omega), zero_smul]; exact zero_mem _

theorem stdSub_mono {e e' : ℕ} (h : e ≤ e') : stdSub (K := K) n e ≤ stdSub n e' := fun _ hv =>
  mem_stdSub.2 fun q hq => mem_stdSub.1 hv q (le_trans h hq)

theorem stdSub_top {e : ℕ} (h : n ≤ e) : stdSub (K := K) n e = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_stdSub.2 fun q hq => absurd q.2 (by omega)

theorem finrank_stdSub [Nontrivial K] {e : ℕ} (h : e ≤ n) :
    Module.finrank K (stdSub (K := K) n e) = e := by
  have hli : LinearIndependent K fun s : {s : Fin n // (s : ℕ) < e} =>
      (Pi.single (s : Fin n) (1 : K) : Fin n → K) := by
    have := (Pi.basisFun K (Fin n)).linearIndependent.comp (fun s : {s : Fin n // (s : ℕ) < e} =>
      (s : Fin n)) Subtype.val_injective
    simpa [Function.comp_def, Pi.basisFun_apply] using this
  rw [stdSub, finrank_span_eq_card hli]
  rw [Fintype.card_congr (show {s : Fin n // (s : ℕ) < e} ≃ Fin e from
    { toFun := fun s => ⟨s.1, s.2⟩
      invFun := fun i => ⟨⟨i, lt_of_lt_of_le i.2 h⟩, i.2⟩
      left_inv := fun s => rfl
      right_inv := fun i => rfl }), Fintype.card_fin]

end Std

/-! ### The lifting instance -/

instance factIrreducibleX (p : ℕ) [Fact p.Prime] :
    Fact (Irreducible (FieldPres.prime p).toPoly) :=
  ⟨(MTC.primePres_valid (Fact.out : p.Prime)).irreducible⟩

section AT

variable {I : PairingInst} [hp : Fact I.p.Prime]
  (rp : (i : ℕ) → I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) (ZMod I.p))

/-- Left multiplication over the presented prime field. -/
noncomputable def lmulK :
    I.base.H →* Matrix (Fin (dimQ I.base.dims)) (Fin (dimQ I.base.dims)) (KP I.p) :=
  (RingHom.mapMatrix (ιp I.p)).toMonoidHom.comp (lmulHom rp)

theorem decVec_unitN {n s : ℕ} (hs : s < n) :
    decVec (FieldPres.prime I.p).dec n (unitN I.p n s) = Pi.single (⟨s, hs⟩ : Fin n) 1 := by
  funext t
  simp only [decVec, unitN, dec_prime]
  rw [getD_map_range _ _ t.2, decFp_singleton, cast_md, Pi.single_apply]
  by_cases h : (t : ℕ) = s
  · rw [ite_eq_left (Fin.ext h), show ((t : ℕ) == s) = true from beq_iff_eq.2 h]; simp
  · rw [ite_eq_right (fun h' => h (congrArg Fin.val h')),
      show ((t : ℕ) == s) = false from beq_eq_false_iff_ne.2 h]; simp

theorem decVec_zeroN (n : ℕ) : decVec (FieldPres.prime I.p).dec n (zeroN I.p n) = 0 := by
  funext t
  simp only [decVec, zeroN, unitN, dec_prime]
  rw [getD_map_range _ _ t.2, decFp_singleton, cast_md,
    show ((t : ℕ) == n) = false from beq_eq_false_iff_ne.2 (by omega)]
  simp

variable (hI : I.Valid) (hrp : I.base.RepOK (decFp I.p) rp)

include hI hrp in
/-- **The listed matrices of the lifting instance** are those of left multiplication. -/
theorem lmulK_linOK (γ : MatTriple) :
    (atL I γ).LinOK (FieldPres.prime I.p).dec (lmulK rp) := by
  intro j hj σ hσ
  have hj' : j < I.base.reps.length := by rw [hI.base.2.2.reps_len]; exact hj
  show (lmulM rp ⟨σ, _⟩).map (ιp I.p) = ((I.base.reps.map fun R =>
    lmatL I.base.field.p I.base.dims R).map (decMat (FieldPres.prime I.p).dec (dimQ I.base.dims)
      (dimQ I.base.dims))).getD j 1
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map, List.getElem_map,
    decMat_prime]
  congr 1
  ext q q'
  obtain ⟨hb3, -, -⟩ := blkQ_spec I.base.dims q.2
  obtain ⟨-, hr, -⟩ := idx_decomp I.base.dims q.2
  simp only [decMat, lmatL]
  rw [getD_map_range _ _ q.2, getD_map_range _ _ q'.2, decFp_singleton, cast_md]
  simp only [lmulM, entL]
  by_cases h1 : blkQ I.base.dims q = blkQ I.base.dims q' ∧ colQ I.base.dims q = colQ I.base.dims q'
  · rw [ite_eq_left h1, ite_eq_left (by simp [h1.1, h1.2])]
    have hr0 : rowQ I.base.dims q < I.base.d (blkQ I.base.dims q) := hr
    have hr' : rowQ I.base.dims q' < I.base.d (blkQ I.base.dims q) := by
      rw [h1.1]; exact (idx_decomp I.base.dims q'.2).2.1
    unfold entR
    rw [dite_eq_left ⟨hr0, hr'⟩]
    have hb : blkQ I.base.dims q < I.base.dims.length := lt_of_lt_of_le hb3 hI.three
    have hσ' := hrp _ hb j hj σ hσ
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map] at hσ'
    exact congrFun (congrFun hσ' _) _
  · rw [ite_eq_right h1, ite_eq_right (by simpa using h1)]
    simp

/-- The end of the leading part of the flag after `j` columns. -/
def endP (dims : List ℕ) (j : ℕ) : ℕ := if j = 0 then 0 else endQ dims (j - 1)

theorem endP_le {dims : List ℕ} {j : ℕ} (hj : j ≤ ncols dims) : endP dims j ≤ dimQ dims := by
  unfold endP
  split_ifs with h
  · exact Nat.zero_le _
  · exact endQ_le_dimQ dims (by omega)

/-- **The flag of the lifting instance** consists of spans of leading unit vectors. -/
theorem atL_Qj (γ : MatTriple) {j : ℕ} (hj : j ≤ ncols I.base.dims) :
    (atL I γ).Qj (FieldPres.prime I.p).dec j = stdSub (atL I γ).D (endP I.base.dims j) := by
  rcases j with _ | j
  · show ⊥ = _
    refine (eq_bot_iff.2 fun v hv => ?_).symm
    rw [Submodule.mem_bot]
    funext q
    exact mem_stdSub.1 hv q (Nat.zero_le _)
  · have hle : endQ I.base.dims j ≤ dimQ I.base.dims := endQ_le_dimQ I.base.dims (by omega)
    show spanVecs (FieldPres.prime I.p).dec (dimQ I.base.dims)
      ((flagL I.base.field.p I.base.dims).getD j []) = stdSub _ (endQ I.base.dims j)
    rw [flagL, getD_map_range _ _ (by omega)]
    unfold spanVecs stdSub
    congr 1
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
      rw [List.mem_range] at hs
      exact ⟨⟨⟨s, by omega⟩, hs⟩, (decVec_unitN (I := I) (by omega)).symm⟩
    · rintro ⟨⟨s, hs⟩, rfl⟩
      exact ⟨unitN I.p (dimQ I.base.dims) s, List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩,
        decVec_unitN (I := I) s.2⟩

omit hp in
theorem atL_flag_length (γ : MatTriple) : (atL I γ).flag.length = ncols I.base.dims := by
  simp [atL, flagL]

theorem endP_lt_succ {dims : List ℕ} {j : ℕ} (hj : j < ncols dims) :
    endP dims j < endP dims (j + 1) := by
  unfold endP
  rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
  split_ifs with h
  · subst h; exact (endQ_zero dims hj).1
  · have := endQ_lt_succ dims (j := j - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this

theorem endP_succ_le {dims : List ℕ} {j : ℕ} (hj : j < ncols dims) :
    endP dims (j + 1) ≤ endP dims j + ncols dims := by
  unfold endP
  rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
  split_ifs with h
  · subst h; have := (endQ_zero dims hj).2; omega
  · have := endQ_succ_le dims (j - 1)
    rwa [Nat.sub_add_cancel (by omega)] at this

theorem dimQ_eq_zero {dims : List ℕ} (h : ncols dims = 0) : dimQ dims = 0 := by
  unfold ncols at h
  rw [dimQ_eq, show dd dims 0 = 0 by omega, show dd dims 1 = 0 by omega,
    show dd dims 2 = 0 by omega]

theorem endP_ncols {dims : List ℕ} : endP dims (ncols dims) = dimQ dims := by
  unfold endP
  split_ifs with h
  · exact (dimQ_eq_zero h).symm
  · exact endQ_last dims (by omega)

theorem sum3_le_sum {l : List ℕ} (h : 3 ≤ l.length) : dd l 0 + dd l 1 + dd l 2 ≤ l.sum := by
  match l, h with
  | a :: b :: c :: t, _ => simp [dd]; omega

/-- **Left multiplication preserves the leading columns.** -/
theorem lmulK_mem_stdSub (h : I.base.H) {j : ℕ} {v : Fin (dimQ I.base.dims) → KP I.p}
    (hv : v ∈ stdSub (dimQ I.base.dims) (endP I.base.dims j)) :
    (lmulK rp h).mulVec v ∈ stdSub (dimQ I.base.dims) (endP I.base.dims j) := by
  rw [mem_stdSub] at hv ⊢
  intro q hq
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun q' _ => ?_
  show ιp I.p (lmulM rp h q q') * v q' = 0
  by_cases h1 : blkQ I.base.dims q = blkQ I.base.dims q' ∧ colQ I.base.dims q = colQ I.base.dims q'
  · have hq' : endP I.base.dims j ≤ q' := by
      unfold endP at hq ⊢
      split_ifs with h0
      · exact Nat.zero_le _
      · rw [ite_eq_right h0] at hq
        have e1 := lt_endQ_iff I.base.dims (j := j - 1) q.2
        have e2 := lt_endQ_iff I.base.dims (j := j - 1) q'.2
        have hg : gcolQ I.base.dims q = gcolQ I.base.dims q' := by
          unfold gcolQ; rw [h1.1, h1.2]
        rw [hg] at e1
        by_contra hlt
        exact absurd (e1.2 (e2.1 (by omega))) (by omega)
    rw [hv q' hq', mul_zero]
  · simp only [lmulM, ite_eq_right h1, map_zero, zero_mul]

instance nontrivialKP : Nontrivial (KP I.p) := ιp_injective.nontrivial

include hI hrp in
/-- **The lifting instance is valid** (`prop:affine-transporter-flag`). -/
theorem atL_valid (γ : MatTriple) : (atL I γ).ValidFq := by
  have hI0 := hI.base
  have hdeg : (FieldPres.prime I.base.field.p).deg = 1 := rfl
  refine ⟨MTC.primePres_valid hI0.1, ?_⟩
  have hfl := atL_flag_length (I := I) γ
  have huniq : ∀ L, (atL I γ).LinOK (FieldPres.prime I.p).dec L → L = lmulK rp :=
    fun L hL => Alg2.homOnGens_unique' hL (lmulK_linOK rp hI hrp γ)
  refine
    { perms := hI0.2.2.perms
      Lmat_len := by simp [atL, hI0.2.2.reps_len]
      c_len := by simp [atL]
      Lmat_wf := ?_
      vecs_wf := ?_
      lin := ⟨_, lmulK_linOK rp hI hrp γ⟩
      coc := fun L _ => ⟨0, fun g h => by simp, fun j hj σ hσ => ?_⟩
      chain := fun j hj => ?_
      top := ?_
      invariant := fun L hL h j hj => ?_
      dims := fun j hj => ?_
      budget := ?_ }
  · intro M hM
    obtain ⟨R, -, rfl⟩ := List.mem_map.1 hM
    show WellFormedMat I.p 1 (dimQ I.base.dims) (dimQ I.base.dims) (lmatL I.p I.base.dims R)
    refine ⟨by simp [lmatL], fun r hr => ?_⟩
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 he
    exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact md_lt _⟩
  · intro w hw
    have hwf : ∀ (f : ℕ → ℕ), WellFormedVec I.p 1 (dimQ I.base.dims)
        ((List.range (dimQ I.base.dims)).map fun t => [md I.p (f t)]) := fun f =>
      ⟨by simp, fun e he => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
        exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact md_lt _⟩⟩
    show WellFormedVec I.p 1 (dimQ I.base.dims) w
    simp only [atL, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
      List.mem_flatten] at hw
    rcases hw with (hw | hw | hw) | ⟨l, hl, hw⟩
    · obtain ⟨-, -, rfl⟩ := List.mem_map.1 hw
      exact hwf _
    · rw [hw]; exact hwf _
    · rw [hw]; exact hwf _
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hw
      exact hwf _
  · show (0 : Fin (dimQ I.base.dims) → KP I.p) = decVec (FieldPres.prime I.p).dec
      (dimQ I.base.dims) ((I.base.gens.map fun _ => zeroN I.p (dimQ I.base.dims)).getD j [])
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
      decVec_zeroN]
  · rw [hfl] at hj
    show (atL I γ).Qj (FieldPres.prime I.p).dec j < (atL I γ).Qj (FieldPres.prime I.p).dec (j + 1)
    rw [atL_Qj γ (by omega), atL_Qj γ (by omega)]
    refine lt_of_le_of_ne (stdSub_mono (endP_lt_succ hj).le) fun heq => ?_
    have := congrArg (fun S : Submodule (KP I.p) (Fin (atL I γ).D → KP I.p) =>
      Module.finrank (KP I.p) S) heq
    rw [finrank_stdSub (n := (atL I γ).D) (e := endP I.base.dims j) (endP_le (by omega)),
      finrank_stdSub (n := (atL I γ).D) (e := endP I.base.dims (j + 1)) (endP_le (by omega))]
      at this
    exact absurd this (ne_of_lt (endP_lt_succ hj))
  · show (atL I γ).Qj (FieldPres.prime I.p).dec (atL I γ).flag.length = ⊤
    rw [hfl, atL_Qj γ le_rfl, endP_ncols]
    exact stdSub_top le_rfl
  · rw [hfl] at hj
    show ((atL I γ).Qj (FieldPres.prime I.p).dec j).map (Matrix.toLin' (L h)) ≤
      (atL I γ).Qj (FieldPres.prime I.p).dec j
    rw [huniq L hL, atL_Qj γ hj]
    rintro _ ⟨v, hv, rfl⟩
    exact lmulK_mem_stdSub rp h hv
  · rw [hfl] at hj
    show Module.finrank (KP I.p) ((atL I γ).Qj (FieldPres.prime I.p).dec (j + 1)) ≤
      Module.finrank (KP I.p) ((atL I γ).Qj (FieldPres.prime I.p).dec j) + ncols I.base.dims
    rw [atL_Qj γ (by omega), atL_Qj γ (by omega),
      finrank_stdSub (n := (atL I γ).D) (e := endP I.base.dims (j + 1)) (endP_le (by omega)),
      finrank_stdSub (n := (atL I γ).D) (e := endP I.base.dims j) (endP_le (by omega))]
    exact endP_succ_le hj
  · show I.p ^ (1 * ncols I.base.dims) ≤ I.base.budget
    rw [one_mul]
    refine le_trans (Nat.pow_le_pow_right hI0.1.pos ?_) hI.budget
    have := sum3_le_sum hI.three
    unfold ncols
    omega

/-- The zero translations form the cocycle of the lifting instance. -/
theorem atL_cocOK (γ : MatTriple) :
    (atL I γ).CocOK (FieldPres.prime I.p).dec (lmulK rp) 0 := by
  refine ⟨fun g h => by simp, fun j hj σ hσ => ?_⟩
  show (0 : Fin (dimQ I.base.dims) → KP I.p) = decVec (FieldPres.prime I.p).dec
    (dimQ I.base.dims) ((I.base.gens.map fun _ => zeroN I.p (dimQ I.base.dims)).getD j [])
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    decVec_zeroN]

/-- The blocks of the triple decode to the `X_i(h₀)`. -/
def BlocksOK (γ : MatTriple) (h₀ : I.base.H) : Prop :=
  ∀ b < 3, ∀ x y : Fin (I.base.d b),
    decFp I.p (((tripAt γ b).getD x []).getD y []) = Xc I rp b h₀ x y

/-- **Left multiplication of the source point**: block `b` of `ρ(h) γᵀ` is `ρ_b(h h₀⁻¹)`. -/
theorem lmulM_mulVec_src {γ : MatTriple} {h₀ : I.base.H} (hγ : BlocksOK rp γ h₀) (h : I.base.H)
    (q : Fin (dimQ I.base.dims)) :
    (lmulM rp h).mulVec (decVec (decFp I.p) (dimQ I.base.dims) (srcQ I.p I.base.dims γ)) q =
      entR rp (blkQ I.base.dims q) (h * h₀⁻¹) (rowQ I.base.dims q) (colQ I.base.dims q) := by
  obtain ⟨hb3, -, -⟩ := blkQ_spec I.base.dims q.2
  obtain ⟨-, hr, hc⟩ := idx_decomp I.base.dims q.2
  simp only [Matrix.mulVec, dotProduct, lmulM]
  set b := blkQ I.base.dims q
  set c := colQ I.base.dims q
  set r := rowQ I.base.dims q
  have e : ∀ q' : Fin (dimQ I.base.dims),
      (if b = blkQ I.base.dims q' ∧ c = colQ I.base.dims q' then
        entR rp b h r (rowQ I.base.dims q') else 0) *
        decVec (decFp I.p) (dimQ I.base.dims) (srcQ I.p I.base.dims γ) q' =
      if blkQ I.base.dims q' = b ∧ colQ I.base.dims q' = c then
        entR rp b h r (rowQ I.base.dims q') *
          decVec (decFp I.p) (dimQ I.base.dims) (srcQ I.p I.base.dims γ) q' else 0 := by
    intro q'
    by_cases h1 : blkQ I.base.dims q' = b ∧ colQ I.base.dims q' = c
    · rw [ite_eq_left ⟨h1.1.symm, h1.2.symm⟩, ite_eq_left h1]
    · rw [ite_eq_right (fun h2 => h1 ⟨h2.1.symm, h2.2.symm⟩), ite_eq_right h1, zero_mul]
  simp only [e]
  rw [colSum I.base.dims hb3 hc]
  have hu : ∀ r' : Fin (dd I.base.dims b),
      decVec (decFp I.p) (dimQ I.base.dims) (srcQ I.p I.base.dims γ)
        ⟨offQ I.base.dims b + r' + dd I.base.dims b * c, (idx_encode I.base.dims hb3 r'.2 hc).1⟩ =
      entR rp b h₀⁻¹ r' c := by
    intro r'
    obtain ⟨hlt, h1, h2, h3⟩ := idx_encode I.base.dims hb3 r'.2 hc
    simp only [decVec, srcQ]
    rw [getD_map_range _ _ hlt, decFp_singleton, cast_md, h1, h2, h3]
    have := hγ b hb3 ⟨c, hc⟩ r'
    unfold entR
    rw [dite_eq_left ⟨r'.2, hc⟩]
    exact this
  have hrw : ∀ r' : Fin (dd I.base.dims b),
      rowQ I.base.dims (offQ I.base.dims b + r' + dd I.base.dims b * c) = r' := fun r' =>
    (idx_encode I.base.dims hb3 r'.2 hc).2.2.1
  simp only [hrw, hu]
  exact entR_mul rp b h h₀⁻¹ hr hc

theorem decVec_tgtQ (q : Fin (dimQ I.base.dims)) :
    decVec (decFp I.p) (dimQ I.base.dims) (tgtQ I.p I.base.dims) q =
      if colQ I.base.dims q = rowQ I.base.dims q then 1 else 0 := by
  simp only [decVec, tgtQ]
  rw [getD_map_range _ _ q.2, decFp_singleton, cast_md]
  by_cases h : colQ I.base.dims q = rowQ I.base.dims q
  · rw [ite_eq_left (beq_iff_eq.2 h), ite_eq_left h]; simp
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]; simp

/-- **The transporter of the lifting instance**, over `F_p`: `ρ(h) γᵀ = 1` exactly when
`ρ_b(h) = ρ_b(h₀)` for `b = 0, 1, 2`. -/
theorem lmul_src_iff {γ : MatTriple} {h₀ : I.base.H} (hγ : BlocksOK rp γ h₀) (h : I.base.H) :
    (lmulM rp h).mulVec (decVec (decFp I.p) (dimQ I.base.dims) (srcQ I.p I.base.dims γ)) =
        decVec (decFp I.p) (dimQ I.base.dims) (tgtQ I.p I.base.dims) ↔
      ∀ b < 3, rp b h = rp b h₀ := by
  constructor
  · intro heq b hb
    have h1 : rp b (h * h₀⁻¹) = 1 := by
      ext r c
      obtain ⟨hlt, h1, h2, h3⟩ := idx_encode I.base.dims hb r.2 c.2
      have := congrFun heq ⟨_, hlt⟩
      rw [lmulM_mulVec_src rp hγ, decVec_tgtQ] at this
      simp only [h1, h2, h3] at this
      unfold entR at this
      rw [dite_eq_left ⟨r.2, c.2⟩] at this
      rw [this, Matrix.one_apply]
      by_cases hrc : r = c
      · rw [ite_eq_left (congrArg Fin.val hrc).symm, ite_eq_left hrc]
      · rw [ite_eq_right (fun h' => hrc (Fin.ext h'.symm)), ite_eq_right hrc]
    calc rp b h = rp b (h * h₀⁻¹ * h₀) := by rw [inv_mul_cancel_right]
      _ = rp b h₀ := by rw [map_mul, h1, one_mul]
  · intro hall
    funext q
    obtain ⟨hb3, -, -⟩ := blkQ_spec I.base.dims q.2
    obtain ⟨-, hr, hc⟩ := idx_decomp I.base.dims q.2
    rw [lmulM_mulVec_src rp hγ, decVec_tgtQ]
    have h1 : rp (blkQ I.base.dims q) (h * h₀⁻¹) = 1 := by
      rw [map_mul, hall _ hb3, ← map_mul, mul_inv_cancel, map_one]
    unfold entR
    rw [dite_eq_left ⟨hr, hc⟩, h1, Matrix.one_apply]
    by_cases hrc : rowQ I.base.dims q = colQ I.base.dims q
    · rw [ite_eq_left (Fin.ext hrc), ite_eq_left hrc.symm]
    · rw [ite_eq_right (fun h' => hrc (congrArg Fin.val h')), ite_eq_right (Ne.symm hrc)]

theorem Xc_eq_iff (b : ℕ) (h h₀ : I.base.H) : Xc I rp b h = Xc I rp b h₀ ↔ rp b h = rp b h₀ := by
  rw [contra_apply, contra_apply]
  constructor
  · intro e
    have e' : rp b h⁻¹ = rp b h₀⁻¹ := by
      have := congrArg Matrix.transpose e; simpa using this
    calc rp b h = rp b h * (rp b h₀⁻¹ * rp b h₀) := by rw [← map_mul, inv_mul_cancel, map_one,
          mul_one]
      _ = rp b h * rp b h⁻¹ * rp b h₀ := by rw [e', mul_assoc]
      _ = rp b h₀ := by rw [← map_mul, mul_inv_cancel, map_one, one_mul]
  · intro e
    congr 1
    calc rp b h⁻¹ = rp b h⁻¹ * (rp b h₀ * rp b h₀⁻¹) := by
          rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = rp b h⁻¹ * rp b h * rp b h₀⁻¹ := by rw [e, mul_assoc]
      _ = rp b h₀⁻¹ := by rw [← map_mul, inv_mul_cancel, map_one, one_mul]

include hI hrp in
/-- **Lifting through `θ`** (`cubic:pairing-transport`): if the leading blocks of `γ` decode to the
`X_i(h₀)`, a correct solver of `prop:affine-transporter-flag` returns, on the lifting instance,
the coset `{h ∈ H : X_i(h) = X_i(h₀), i = 0, 1, 2}`. -/
theorem lift_spec_aux {atA : MTC.ATInst → TransOut}
    (hat : ∀ x : MTC.ATInst, x.ValidFq → x.SpecFq (atA x)) (γ : MatTriple) (h₀ : I.base.H)
    (hγ : BlocksOK rp γ h₀) :
    TransOutSpec I.base.H {σ | ∃ h : I.base.H, h.1 = σ ∧ Xc I rp 0 h = Xc I rp 0 h₀ ∧
      Xc I rp 1 h = Xc I rp 1 h₀ ∧ Xc I rp 2 h = Xc I rp 2 h₀} (atA (atL I γ)) := by
  have hS := hat _ (atL_valid rp hI hrp γ) (lmulK rp) (lmulK_linOK rp hI hrp γ) 0
    (atL_cocOK rp γ)
  have e : (atL I γ).Trans (FieldPres.prime I.p).dec (lmulK rp) 0 =
      {σ | ∃ h : I.base.H, h.1 = σ ∧ Xc I rp 0 h = Xc I rp 0 h₀ ∧
        Xc I rp 1 h = Xc I rp 1 h₀ ∧ Xc I rp 2 h = Xc I rp 2 h₀} := by
    ext σ
    have key : ∀ h : I.base.H, ((lmulK rp h).mulVec (decVec (FieldPres.prime I.p).dec
        (dimQ I.base.dims) (srcQ I.p I.base.dims γ)) + 0 =
        decVec (FieldPres.prime I.p).dec (dimQ I.base.dims) (tgtQ I.p I.base.dims)) ↔
        (Xc I rp 0 h = Xc I rp 0 h₀ ∧ Xc I rp 1 h = Xc I rp 1 h₀ ∧
          Xc I rp 2 h = Xc I rp 2 h₀) := by
      intro h
      have hdv : ∀ v : FVec, decVec (FieldPres.prime I.p).dec (dimQ I.base.dims) v =
          fun q => ιp I.p (decVec (decFp I.p) (dimQ I.base.dims) v q) := fun v => by
        funext q; simp [decVec, dec_prime]
      rw [add_zero, hdv, hdv]
      have hmv : (lmulK rp h).mulVec (fun q => ιp I.p (decVec (decFp I.p) (dimQ I.base.dims)
          (srcQ I.p I.base.dims γ) q)) = fun q => ιp I.p ((lmulM rp h).mulVec
            (decVec (decFp I.p) (dimQ I.base.dims) (srcQ I.p I.base.dims γ)) q) := by
        funext q
        rw [RingHom.map_mulVec]
        rfl
      rw [hmv]
      constructor
      · intro heq
        have heq' := (lmul_src_iff rp hγ h).1 (funext fun q => ιp_injective (congrFun heq q))
        exact ⟨(Xc_eq_iff rp 0 h h₀).2 (heq' 0 (by norm_num)),
          (Xc_eq_iff rp 1 h h₀).2 (heq' 1 (by norm_num)),
          (Xc_eq_iff rp 2 h h₀).2 (heq' 2 (by norm_num))⟩
      · rintro ⟨e0, e1, e2⟩
        have hall : ∀ b < 3, rp b h = rp b h₀ := by
          intro b hb
          interval_cases b
          · exact (Xc_eq_iff rp 0 h h₀).1 e0
          · exact (Xc_eq_iff rp 1 h h₀).1 e1
          · exact (Xc_eq_iff rp 2 h h₀).1 e2
        rw [(lmul_src_iff rp hγ h).2 hall]
    constructor
    · rintro ⟨h, rfl, hm⟩
      exact ⟨h, rfl, (key h).1 hm⟩
    · rintro ⟨h, rfl, hm⟩
      exact ⟨h, rfl, (key h).2 hm⟩
  have keyT : ∀ {S T : Set (Equiv.Perm (Fin I.base.m))}, S = T →
      TransOutSpec I.base.H S (atA (atL I γ)) → TransOutSpec I.base.H T (atA (atL I γ)) :=
    fun hST hS => hST ▸ hS
  exact keyT e hS

end AT

end GroupIso.ThreeTensor.Alg3
