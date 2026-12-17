import GroupIso.MTC.Leaves.W8.GenStep

/-!
# Isometry groups of the normal forms in coordinates

For `GroupIso.W8MTC.normal_gens` (`lem:semisimple-quotient`). On `K^r`:

* `hypT r`: the orthogonal sum of hyperbolic planes on `(2k, 2k + 1)`, plus the line `⟨e_{r-1}⟩`
  of norm `1` when `r` is odd (`hypMat r` for even `r`); `hypE r`: `hypMat r` plus the entry
  `(1, 1)` (the form `[[0, 1], [1, 1]] ⊕ hypMat (r - 2)` of `lem:semisimple-quotient`);
* the generators at level `k` (acting on the coordinates `≥ 2k`, with `e = e_{2k}`,
  `f = e_{2k+1}`): `swA r k` (swap), `dgA r k a b` (scaling by `a` and `σ(b)`), `uA r k j c t`
  (`u_{c e_j, t}`), and `bsA r a b` (the scalar `a σ(b)` on the line `e_{r-1}`);
* `eR n : Fin 2 ⊕ Fin n ≃ Fin (n + 2)`, and the reindexing `rx`: `hypT (n + 2)` is
  `[[0, 1], [1, 0]] ⊕ hypT n`, the level-`0` generators are those of `GenBlock.lean`, and the
  generators at level `k + 1` are those of `K^n` at level `k`, extended by the identity.
-/

namespace GroupIso.W8MTC

open Matrix

/-! ### Index relations -/

/-- The entries of `hypT r`: `j, i` are the two members of a pair `(2k, 2k + 1)`, or `i = j = r - 1`
with `r` odd. -/
def hTN (r j i : ℕ) : Prop := (j / 2 = i / 2 ∧ j ≠ i) ∨ (j = i ∧ j + 1 = r ∧ r % 2 = 1)

instance (r j i : ℕ) : Decidable (hTN r j i) := by unfold hTN; infer_instance

theorem hTN_symm {r j i : ℕ} : hTN r j i ↔ hTN r i j := by
  unfold hTN; omega

theorem hTN_shift {r j i : ℕ} : hTN (r + 2) (j + 2) (i + 2) ↔ hTN r j i := by
  unfold hTN; omega

/-- `e_j` with coefficient `c`. -/
def cvec {n : Type*} [DecidableEq n] {K : Type*} [Zero K] (j : n) (c : K) : n → K :=
  fun i => if i = j then c else 0

section Defs

variable {K : Type*} [CommRing K] (σ : K →+* K)

/-- The normal form `hypT r`. -/
def hypT (r : ℕ) : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => if hTN r i j then 1 else 0

/-- `hypMat r` plus the entry `(1, 1)`. -/
def hypE (r : ℕ) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => if hTN r i j ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 1) then 1 else 0

/-- The swap `e_{2k} ↔ e_{2k+1}`. -/
def swA (r k : ℕ) : Matrix (Fin r) (Fin r) K := Matrix.of fun i j =>
  if (i : ℕ) / 2 = k ∧ (j : ℕ) / 2 = k then (if i = j then 0 else 1) else (if i = j then 1 else 0)

/-- The scaling `e_{2k} ↦ a e_{2k}`, `e_{2k+1} ↦ σ(b) e_{2k+1}`. -/
def dgA (r k : ℕ) (a b : K) : Matrix (Fin r) (Fin r) K := Matrix.of fun i j =>
  if i = j then (if (i : ℕ) = 2 * k then a else if (i : ℕ) = 2 * k + 1 then σ b else 1) else 0

/-- `u_{c e_j, t}` at level `k`: `e_{2k+1} ↦ e_{2k+1} + c e_j + t e_{2k}` and
`e_{i'} ↦ e_{i'} - σ(c) hypT_{j i'} e_{2k}`. -/
def uA (r k j : ℕ) (c t : K) : Matrix (Fin r) (Fin r) K := Matrix.of fun i i' =>
  (if i = i' then 1 else 0) + (if (i : ℕ) = 2 * k ∧ (i' : ℕ) = 2 * k + 1 then t else 0) +
    (if (i : ℕ) = j ∧ (i' : ℕ) = 2 * k + 1 then c else 0) +
    (if (i : ℕ) = 2 * k ∧ hTN r j i' then -σ c else 0)

/-- The scalar `a σ(b)` on the line `e_{r-1}`. -/
def bsA (r : ℕ) (a b : K) : Matrix (Fin r) (Fin r) K := Matrix.of fun i j =>
  if i = j then (if (i : ℕ) + 1 = r then a * σ b else 1) else 0

end Defs

/-! ### Reindexing -/

/-- `Fin 2 ⊕ Fin n ≃ Fin (n + 2)`: `inl i ↦ i`, `inr j ↦ j + 2`. -/
def eR (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))

@[simp] theorem eR_inl (n : ℕ) (i : Fin 2) : ((eR n (.inl i) : Fin (n + 2)) : ℕ) = i := by
  simp [eR]

@[simp] theorem eR_inr (n : ℕ) (j : Fin n) : ((eR n (.inr j) : Fin (n + 2)) : ℕ) = j + 2 := by
  simp [eR]

section Reindex

variable {K : Type*} [Field K] {σ : K →+* K}

/-- Reindexing along `eR n`. -/
def rx {n : ℕ} (M : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K) : Matrix (Fin (n + 2)) (Fin (n + 2)) K :=
  Matrix.reindex (eR n) (eR n) M

omit [Field K] in
theorem rx_apply {n : ℕ} (M : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K) (a b : Fin 2 ⊕ Fin n) :
    rx M (eR n a) (eR n b) = M a b := by
  simp [rx]

omit [Field K] in
/-- To identify `rx M`, it suffices to compare the entries at `eR a`, `eR b`. -/
theorem rx_eq {n : ℕ} {M : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K}
    {X : Matrix (Fin (n + 2)) (Fin (n + 2)) K} (h : ∀ a b, X (eR n a) (eR n b) = M a b) :
    rx M = X := by
  ext k l
  rw [← (eR n).apply_symm_apply k, ← (eR n).apply_symm_apply l, rx_apply, h]

theorem rx_mul {n : ℕ} (M M' : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K) :
    rx (M * M') = rx M * rx M' := by
  simp [rx, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem conjT_rx {n : ℕ} (M : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K) :
    conjT σ (rx M) = rx (conjT σ M) := by
  ext k l
  rfl

theorem isIsom_rx_iff {n : ℕ} {N g : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K} :
    IsIsom σ (rx N) (rx g) ↔ IsIsom σ N g := by
  unfold IsIsom
  rw [conjT_rx, ← rx_mul, ← rx_mul]
  exact (Matrix.reindex (eR n) (eR n)).injective.eq_iff

/-- Reindexing on units. -/
noncomputable def rxU (n : ℕ) :
    (Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K)ˣ ≃* (Matrix (Fin (n + 2)) (Fin (n + 2)) K)ˣ :=
  Units.mapEquiv (Matrix.reindexAlgEquiv K K (eR n)).toMulEquiv

theorem rxU_val (n : ℕ) (u : (Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K)ˣ) :
    ((rxU n u : (Matrix (Fin (n + 2)) (Fin (n + 2)) K)ˣ) : Matrix (Fin (n + 2)) (Fin (n + 2)) K) =
      rx (u : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K) :=
  rfl

end Reindex

/-! ### The form and the generators under reindexing -/

section Shift

variable {K : Type*} [Field K] {σ : K →+* K}

theorem rx_bigN_hypT (n : ℕ) : rx (bigN 0 (hypT (K := K) n)) = hypT (n + 2) := by
  refine rx_eq fun a b => ?_
  rcases a with a | a <;> rcases b with b | b
  · fin_cases a <;> fin_cases b <;> simp [hypT, bigN, J2, hTN]
    omega
  · simp only [hypT, bigN, of_apply, eR_inl, eR_inr, fromBlocks_apply₁₂, Matrix.zero_apply]
    rw [ite_eq_right_iff.2 fun h => absurd h (by unfold hTN; omega)]
  · simp only [hypT, bigN, of_apply, eR_inl, eR_inr, fromBlocks_apply₂₁, Matrix.zero_apply]
    rw [ite_eq_right_iff.2 fun h => absurd h (by unfold hTN; omega)]
  · simp only [hypT, bigN, of_apply, eR_inr, fromBlocks_apply₂₂, hTN_shift]

theorem rx_bigN_hypE {n : ℕ} (hn : n % 2 = 0) : rx (bigN 1 (hypT (K := K) n)) = hypE (n + 2) := by
  refine rx_eq fun a b => ?_
  rcases a with a | a <;> rcases b with b | b
  · fin_cases a <;> fin_cases b <;> simp [hypE, bigN, J2, hTN]
  · simp only [hypE, bigN, of_apply, eR_inl, eR_inr, fromBlocks_apply₁₂, Matrix.zero_apply]
    rw [ite_eq_right_iff.2 fun h => absurd h (by unfold hTN; omega)]
  · simp only [hypE, bigN, of_apply, eR_inl, eR_inr, fromBlocks_apply₂₁, Matrix.zero_apply]
    rw [ite_eq_right_iff.2 fun h => absurd h (by unfold hTN; omega)]
  · have : ¬((a : ℕ) + 2 = 1 ∧ (b : ℕ) + 2 = 1) := by omega
    simp only [hypE, hypT, bigN, of_apply, eR_inr, fromBlocks_apply₂₂, hTN_shift, this, or_false]

theorem rx_swM2 (n : ℕ) : rx (swM2 (K := K) (ι := Fin n)) = swA (n + 2) 0 := by
  refine rx_eq fun a b => ?_
  rcases a with a | a <;> rcases b with b | b
  · fin_cases a <;> fin_cases b <;> simp [swA, swM2]
  · simp only [swA, swM2, of_apply, eR_inl, eR_inr, fromBlocks_apply₁₂, Matrix.zero_apply]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; omega) | simp at *
  · simp only [swA, swM2, of_apply, eR_inl, eR_inr, fromBlocks_apply₂₁, Matrix.zero_apply]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; omega) | simp at *
  · simp only [swA, swM2, of_apply, eR_inr, fromBlocks_apply₂₂, Matrix.one_apply]
    split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; omega) | (simp [Fin.ext_iff] at *; omega)

theorem rx_dgM2 (n : ℕ) (a : K) : rx (dgM2 σ (ι := Fin n) a) = dgA σ (n + 2) 0 a a⁻¹ := by
  refine rx_eq fun x y => ?_
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [dgA, dgM2, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Fin.ext_iff, eR_inl, eR_inr]
  all_goals (try fin_cases x) <;> (try fin_cases y)
  all_goals simp [map_inv₀]

theorem bRow_cvec {n : ℕ} (j : Fin n) (c : K) (i' : Fin n) :
    bRow σ (hypT n) (cvec j c) i' = -σ c * (if hTN n j i' then 1 else 0) := by
  simp only [bRow, cvec, hypT, of_apply]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  split_ifs <;> simp_all

theorem rx_uM (n : ℕ) (j : Fin n) (c t : K) :
    rx (uM σ (hypT n) (cvec j c) t) = uA σ (n + 2) 0 (j + 2) c t := by
  refine rx_eq fun x y => ?_
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [uA, uM, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.one_apply, Fin.ext_iff, eR_inl, eR_inr,
      bRow_cvec, hTN_shift, cvec]
  all_goals (try fin_cases x) <;> (try fin_cases y)
  all_goals simp [hTN]

theorem rx_embM_swA (n k : ℕ) : rx (embM (swA (K := K) n k)) = swA (n + 2) (k + 1) := by
  refine rx_eq fun x y => ?_
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [swA, embM, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Fin.ext_iff, eR_inl, eR_inr]
  all_goals (try fin_cases x) <;> (try fin_cases y)
  all_goals simp

theorem rx_embM_dgA (n k : ℕ) (a b : K) :
    rx (embM (dgA σ n k a b)) = dgA σ (n + 2) (k + 1) a b := by
  refine rx_eq fun x y => ?_
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [dgA, embM, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Fin.ext_iff, eR_inl, eR_inr]
  all_goals (try fin_cases x) <;> (try fin_cases y)
  all_goals simp
  all_goals (try split_ifs)
  all_goals (try simp_all)
  all_goals omega

theorem rx_embM_uA (n k j : ℕ) (c t : K) :
    rx (embM (uA σ n k j c t)) = uA σ (n + 2) (k + 1) (j + 2) c t := by
  refine rx_eq fun x y => ?_
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [uA, embM, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Fin.ext_iff, eR_inl, eR_inr,
      hTN_shift]
  all_goals (try fin_cases x) <;> (try fin_cases y)
  all_goals simp
  all_goals (try intros)
  all_goals (try split_ifs)
  all_goals first | (exfalso; unfold hTN at *; omega) | simp

theorem rx_embM_bsA {n : ℕ} (hn : n % 2 = 1) (a b : K) :
    rx (embM (bsA σ n a b)) = bsA σ (n + 2) a b := by
  refine rx_eq fun x y => ?_
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [bsA, embM, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Fin.ext_iff, eR_inl, eR_inr]
  all_goals (try fin_cases x) <;> (try fin_cases y)
  all_goals simp
  omega

theorem rx_uM_zero (n : ℕ) (t : K) :
    rx (uM σ (hypT n) 0 t) = uA σ (n + 2) 0 2 0 t := by
  refine rx_eq fun x y => ?_
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [uA, uM, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.one_apply, Fin.ext_iff, eR_inl, eR_inr, bRow,
      Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, neg_zero]
  all_goals (try fin_cases x) <;> (try fin_cases y)
  all_goals simp

end Shift

/-! ### The form `hypT` -/

section HypT

variable {K : Type*} [Field K] {σ : K →+* K}

theorem conjT_hypT (r : ℕ) : conjT σ (hypT (K := K) r) = hypT r := by
  ext i j
  simp only [conjT_apply, hypT, of_apply]
  by_cases h : hTN r i j
  · rw [ite_eq_left (hTN_symm.1 h), ite_eq_left h, map_one]
  · rw [ite_eq_right (fun h' => h (hTN_symm.1 h')), ite_eq_right h, map_zero]

theorem hypT_mulVec (r : ℕ) (w : Fin r → K) (i : Fin r) :
    (hypT r *ᵥ w) i = ∑ d : Fin r, if hTN r i d then w d else 0 := by
  simp [hypT, Matrix.mulVec, dotProduct]

theorem hypT_last {n : ℕ} (hn : n % 2 = 1) (i : Fin n) (hi : (i : ℕ) + 1 = n) (d : Fin n) :
    hTN n i d ↔ d = i := by
  unfold hTN
  constructor
  · intro h; ext; omega
  · intro h; subst h; omega

theorem hTN_self {n : ℕ} (i : ℕ) : hTN n i i ↔ (i + 1 = n ∧ n % 2 = 1) := by
  unfold hTN; omega

theorem bF_cvec (n : ℕ) (j : Fin n) (c : K) :
    bF σ (hypT n) (cvec j c) (cvec j c) = σ c * c * (if hTN n j j then 1 else 0) := by
  simp only [bF, cvec, hypT, of_apply]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- For `σ = 1` in characteristic two, `b(w, w) = Σ_c N_{cc} w_c²` for a symmetric `N`. -/
theorem bF_self_of_id (hσ : ∀ a, σ a = a) (h2 : (2 : K) = 0) {n : ℕ} {N : Matrix (Fin n) (Fin n) K}
    (hN : ∀ i j, N i j = N j i) (w : Fin n → K) :
    bF σ N w w = ∑ c, N c c * w c * w c := by
  set U : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => if a < b then w a * N a b * w b else 0
  have key : ∀ a b, w a * N a b * w b = U a b + U b a + (if a = b then N a a * w a * w a else 0) := by
    intro a b
    simp only [U, of_apply]
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp; left; ring
    · simp only [h, ite_true, not_lt.2 h.le, ite_false, h.ne', zero_add, add_zero]
      rw [hN]; ring
  simp only [bF, hσ, key, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => U b a)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← two_mul, h2, zero_mul, zero_add]

theorem bF_hypT_of_id (hσ : ∀ a, σ a = a) (h2 : (2 : K) = 0) {n : ℕ} (w : Fin n → K) :
    bF σ (hypT n) w w = ∑ c : Fin n, if (c : ℕ) + 1 = n ∧ n % 2 = 1 then w c * w c else 0 := by
  rw [bF_self_of_id hσ h2 (fun i j => by simp only [hypT, of_apply, hTN_symm])]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [hypT, of_apply, hTN_self]
  split_ifs <;> simp

end HypT

end GroupIso.W8MTC
