import GroupIso.ThreeTensor.Alg4.LowShape

/-!
# The maps `ι` and `ψ` of `cubic:low-presentation`, over a commutative ring `K`, for block matrices `b` on `W₂ ⊕ Z`
(`dim W₂ = s`, `dim Z = D`) and `r` slots:

* `topM b`, `botM b`: the `W₂`-block and the `Z`-block of `b`; on block-diagonal left factors
  they are multiplicative (`topM_blockSum_mul`, `botM_blockSum_mul`).
* `iotaL`: `ι : (β_j)_{j < r} ↦ (β_j w_i)_{j,i}`, the `W₂`-blocks of the `β_j` read column by column
  into `r s` copies of `W₂` (coordinate `(j s + i) s + l` is the entry `(l, i)` of the `W₂`-block
  of `β_j`); `iotaL_blockSum_mul`: the matrix of `r s` fixed copies of a shape `Z` intertwines
  `ι` with left multiplication by `diag(ρ_Z(g), Y)`.
* `psiL u`: `ψ : (β_j) ↦ Σ_j (Z-block of β_j) u_j`; `psiL_blockSum_mul`: it intertwines left
  multiplication by `diag(X, Y)` with `Y`.
* `topM_eq_zero_of_iotaL`: `ι β = 0` forces every `W₂`-block to vanish.
* `iotaF_smul_one`: `ι` of scalar multiples of the identity.
-/

namespace GroupIso.ThreeTensor.Alg4

open GroupIso.GroupIsoSec.CohomAlg Matrix

section Values

variable {K : Type*} [CommRing K]

theorem mv_add {a : ℕ} (A B : Matrix (Fin a) (Fin a) K) (i j : ℕ) :
    mv (A + B) i j = mv A i j + mv B i j := by
  unfold mv; split_ifs <;> simp

theorem mv_smul {a : ℕ} (c : K) (A : Matrix (Fin a) (Fin a) K) (i j : ℕ) :
    mv (c • A) i j = c * mv A i j := by
  unfold mv; split_ifs <;> simp

theorem mv_zero {a : ℕ} (i j : ℕ) : mv (0 : Matrix (Fin a) (Fin a) K) i j = 0 := by
  unfold mv; split_ifs <;> rfl

theorem mv_one {a : ℕ} {i j : ℕ} (hi : i < a) (hj : j < a) :
    mv (1 : Matrix (Fin a) (Fin a) K) i j = if i = j then 1 else 0 := by
  rw [mv, dite_eq_left (And.intro hi hj), Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right (fun e => h (congrArg Fin.val e)), ite_eq_right h]

/-- **The entries of a product.** -/
theorem mv_mul {a : ℕ} (A B : Matrix (Fin a) (Fin a) K) (i k : ℕ) :
    mv (A * B) i k = ∑ j ∈ Finset.range a, mv A i j * mv B j k := by
  by_cases h : i < a ∧ k < a
  · rw [mv, dite_eq_left h, Matrix.mul_apply,
      ← Fin.sum_univ_eq_sum_range (fun j => mv A i j * mv B j k) a]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show mv A i j = A ⟨i, h.1⟩ j from by rw [mv, dite_eq_left (And.intro h.1 j.2)],
      show mv B j k = B j ⟨k, h.2⟩ from by rw [mv, dite_eq_left (And.intro j.2 h.2)]]
  · rw [mv, dite_eq_right h]
    refine (Finset.sum_eq_zero fun j hj => ?_).symm
    rcases not_and_or.1 h with h | h
    · rw [mv_of_le_left A j (by omega : a ≤ i), zero_mul]
    · rw [mv_of_le_right B j (by omega : a ≤ k), mul_zero]

end Values

/-! ### The blocks -/

section Blocks

variable {K : Type*} [CommRing K] {s D : ℕ}

/-- The `W₂`-block of a matrix on `W₂ ⊕ Z`. -/
def topM (b : Matrix (Fin (s + D)) (Fin (s + D)) K) : Matrix (Fin s) (Fin s) K :=
  fun l i => b (Fin.castAdd D l) (Fin.castAdd D i)

/-- The `Z`-block of a matrix on `W₂ ⊕ Z`. -/
def botM (b : Matrix (Fin (s + D)) (Fin (s + D)) K) : Matrix (Fin D) (Fin D) K :=
  fun i l => b (Fin.natAdd s i) (Fin.natAdd s l)

theorem topM_add (b b' : Matrix (Fin (s + D)) (Fin (s + D)) K) :
    topM (b + b') = topM b + topM b' := rfl

theorem topM_smul (c : K) (b : Matrix (Fin (s + D)) (Fin (s + D)) K) :
    topM (c • b) = c • topM b := rfl

theorem botM_add (b b' : Matrix (Fin (s + D)) (Fin (s + D)) K) :
    botM (b + b') = botM b + botM b' := rfl

theorem botM_smul (c : K) (b : Matrix (Fin (s + D)) (Fin (s + D)) K) :
    botM (c • b) = c • botM b := rfl

theorem topM_zero : topM (0 : Matrix (Fin (s + D)) (Fin (s + D)) K) = 0 := rfl

theorem topM_one : topM (1 : Matrix (Fin (s + D)) (Fin (s + D)) K) = 1 := by
  ext l i
  simp only [topM, Matrix.one_apply, Fin.castAdd_inj]

theorem botM_one : botM (1 : Matrix (Fin (s + D)) (Fin (s + D)) K) = 1 := by
  ext l i
  simp only [botM, Matrix.one_apply, Fin.natAdd_inj]

theorem topM_blockSum (X : Matrix (Fin s) (Fin s) K) (Y : Matrix (Fin D) (Fin D) K) :
    topM (blockSum X Y) = X := by
  ext l i
  simp [topM, blockSum]

theorem botM_blockSum (X : Matrix (Fin s) (Fin s) K) (Y : Matrix (Fin D) (Fin D) K) :
    botM (blockSum X Y) = Y := by
  ext l i
  simp [botM, blockSum]

theorem topM_blockSum_mul (X : Matrix (Fin s) (Fin s) K) (Y : Matrix (Fin D) (Fin D) K)
    (b : Matrix (Fin (s + D)) (Fin (s + D)) K) : topM (blockSum X Y * b) = X * topM b := by
  ext l i
  simp only [topM, Matrix.mul_apply]
  rw [Fin.sum_univ_add]
  simp [blockSum]

theorem botM_blockSum_mul (X : Matrix (Fin s) (Fin s) K) (Y : Matrix (Fin D) (Fin D) K)
    (b : Matrix (Fin (s + D)) (Fin (s + D)) K) : botM (blockSum X Y * b) = Y * botM b := by
  ext l i
  simp only [botM, Matrix.mul_apply]
  rw [Fin.sum_univ_add]
  simp [blockSum]

end Blocks

/-! ### The map `ι` -/

section Iota

variable {K : Type*} [CommRing K] (s D r : ℕ)

/-- The slot `j` of a family indexed by `Fin r`, and `0` past the end. -/
def slot {A : Type*} [Zero A] (β : Fin r → A) (j : ℕ) : A := if h : j < r then β ⟨j, h⟩ else 0

/-- The coordinate `x = (j s + i) s + l` of `ι β`: the entry `(l, i)` of the `W₂`-block of
`β_j`. -/
def iotaF (β : Fin r → Matrix (Fin (s + D)) (Fin (s + D)) K) (x : ℕ) : K :=
  mv (topM (slot r β (x / s / s))) (x % s) (x / s % s)

/-- **The map `ι`** into a space of dimension `N` (`cubic:low-presentation`). -/
def iotaL (N : ℕ) : (Fin r → Matrix (Fin (s + D)) (Fin (s + D)) K) →ₗ[K] (Fin N → K) where
  toFun β idx := iotaF s D r β idx
  map_add' β β' := by
    funext idx
    simp only [iotaF, slot, Pi.add_apply]
    split_ifs
    · rw [topM_add, mv_add]
    · rw [topM_zero, mv_zero, add_zero]
  map_smul' c β := by
    funext idx
    simp only [iotaF, slot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [topM_smul, mv_smul]
    · rw [topM_zero, mv_zero, mul_zero]

variable {s D r}

theorem iotaL_apply (N : ℕ) (β : Fin r → Matrix (Fin (s + D)) (Fin (s + D)) K) (idx : Fin N) :
    iotaL s D r N β idx = iotaF s D r β idx := rfl

theorem iotaF_of_le {x : ℕ} (hx : r * s * s ≤ x) (β : Fin r → Matrix (Fin (s + D)) (Fin (s + D)) K) :
    iotaF s D r β x = 0 := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · simp only [iotaF]
    exact mv_of_le_left _ _ (by rw [hs]; exact Nat.zero_le _)
  · have hx' : r ≤ x / s / s :=
      (Nat.le_div_iff_mul_le hs).2 ((Nat.le_div_iff_mul_le hs).2 hx)
    simp only [iotaF, slot, dite_eq_right (show ¬ x / s / s < r by omega), topM_zero, mv_zero]

theorem vv_iotaL {N : ℕ} (hN : r * s * s ≤ N) (β : Fin r → Matrix (Fin (s + D)) (Fin (s + D)) K)
    (x : ℕ) : vv (iotaL s D r N β) x = iotaF s D r β x := by
  unfold vv
  split_ifs with h
  · rfl
  · exact (iotaF_of_le (by omega) β).symm

/-- The coordinates of `ι β` at `(j s + i) s + l`. -/
theorem iotaF_coord (β : Fin r → Matrix (Fin (s + D)) (Fin (s + D)) K) (j : Fin r) (i l : Fin s) :
    iotaF s D r β ((j * s + i) * s + l) = topM (β j) l i := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have h1 : ((j * s + i) * s + l : ℕ) / s = j * s + i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt l.2, zero_add]
  have h2 : ((j * s + i) * s + l : ℕ) % s = l := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.2]
  have h3 : ((j * s + i : ℕ)) / s = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt i.2, zero_add]
  have h4 : ((j * s + i : ℕ)) % s = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
  simp only [iotaF, h1, h2, h3, h4, slot, dite_eq_left j.2]
  rw [mv, dite_eq_left (And.intro l.2 i.2)]

/-- **`ι β = 0` forces every `W₂`-block to vanish.** -/
theorem topM_eq_zero_of_iotaL {N : ℕ} (hN : N = r * s * s)
    {β : Fin r → Matrix (Fin (s + D)) (Fin (s + D)) K} (h : iotaL s D r N β = 0) (j : Fin r) :
    topM (β j) = 0 := by
  ext l i
  have hlt : (j * s + i) * s + l < N := by
    rw [hN]
    have hj := j.2
    have hi := i.2
    have hl := l.2
    calc ((j : ℕ) * s + i) * s + l < ((j : ℕ) * s + i) * s + s := by omega
      _ = ((j : ℕ) * s + i + 1) * s := by ring
      _ ≤ ((j : ℕ) * s + s) * s := Nat.mul_le_mul_right _ (by omega)
      _ = ((j : ℕ) + 1) * s * s := by ring
      _ ≤ r * s * s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have := congrFun h ⟨_, hlt⟩
  rw [iotaL_apply, iotaF_coord] at this
  exact this

/-- `ι` of the family `(c_j · 1)_j`. -/
theorem iotaF_smul_one (c : Fin r → K) {x : ℕ} (hx : x < r * s * s) :
    iotaF s D r (fun j => c j • (1 : Matrix (Fin (s + D)) (Fin (s + D)) K)) x =
      if x % s = x / s % s then c ⟨x / s / s, by
        have hs : 0 < s := by
          rcases Nat.eq_zero_or_pos s with h | h
          · subst h; simp at hx
          · exact h
        exact (Nat.div_lt_iff_lt_mul hs).2 ((Nat.div_lt_iff_lt_mul hs).2 hx)⟩ else 0 := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hx
    · exact h
  have hj : x / s / s < r := (Nat.div_lt_iff_lt_mul hs).2 ((Nat.div_lt_iff_lt_mul hs).2 hx)
  simp only [iotaF, slot, dite_eq_left hj, topM_smul, topM_one, mv_smul]
  rw [mv_one (Nat.mod_lt _ hs) (Nat.mod_lt _ hs)]
  split_ifs <;> simp

/-- **Fixed copies intertwine `ι`** (`cubic:low-presentation`): the matrix of `r s` copies of a
shape `Z` with `dim Z = s`, applied to `ι β`, is `ι` of the left products by `diag(ρ_Z, Y)`. -/
theorem iotaL_blockSum_mul {p : ℕ} {d : ℕ → ℕ} {M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K}
    (Z : TensorShape) {Z' : TensorShape} {r : ℕ}
    (hZ' : Z' = (List.replicate (r * shapeDim d Z) Z).flatten) (Y : Matrix (Fin D) (Fin D) K)
    (β : Fin r → Matrix (Fin (shapeDim d Z + D)) (Fin (shapeDim d Z + D)) K) :
    shapeMat p d M Z' *ᵥ iotaL (shapeDim d Z) D r (shapeDim d Z') β =
      iotaL (shapeDim d Z) D r (shapeDim d Z') (fun j => blockSum (shapeMat p d M Z) Y * β j) := by
  have hN : shapeDim d Z' = r * shapeDim d Z * shapeDim d Z := by rw [hZ', shapeDim_rep]
  funext idx
  rw [mulVec_shapeMat_rep p d M Z hZ', iotaL_apply]
  have hidx : (idx : ℕ) < r * shapeDim d Z * shapeDim d Z := hN ▸ idx.2
  have hs : 0 < shapeDim d Z := by
    rcases Nat.eq_zero_or_pos (shapeDim d Z) with h | h
    · rw [h] at hidx; simp at hidx
    · exact h
  unfold rowSum
  have hterm : ∀ l ∈ Finset.range (shapeDim d Z),
      vv (iotaL (shapeDim d Z) D r (shapeDim d Z') β) (idx / shapeDim d Z * shapeDim d Z + l) =
        mv (topM (slot r β (idx / shapeDim d Z / shapeDim d Z))) l
          (idx / shapeDim d Z % shapeDim d Z) := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    rw [vv_iotaL hN.ge, iotaF]
    have h1 : (idx / shapeDim d Z * shapeDim d Z + l) / shapeDim d Z = idx / shapeDim d Z := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hl', zero_add]
    have h2 : (idx / shapeDim d Z * shapeDim d Z + l) % shapeDim d Z = l := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl']
    rw [h1, h2]
  simp only [iotaF]
  have hslot : slot r (fun j => blockSum (shapeMat p d M Z) Y * β j)
      (idx / shapeDim d Z / shapeDim d Z) =
      blockSum (shapeMat p d M Z) Y * slot r β (idx / shapeDim d Z / shapeDim d Z) := by
    simp only [slot]
    split_ifs
    · rfl
    · rw [mul_zero]
  rw [hslot, topM_blockSum_mul, mv_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hterm l hl]

end Iota

/-! ### The map `ψ` -/

section Psi

variable {K : Type*} [CommRing K] {s D r : ℕ}

/-- **The map `ψ`** (`cubic:low-presentation`): `(β_j)_j ↦ Σ_j (Z-block of β_j) u_j`. -/
def psiL (u : Fin r → Fin D → K) :
    (Fin r → Matrix (Fin (s + D)) (Fin (s + D)) K) →ₗ[K] (Fin D → K) where
  toFun β := ∑ j, botM (β j) *ᵥ u j
  map_add' β β' := by
    simp only [Pi.add_apply, botM_add, Matrix.add_mulVec, Finset.sum_add_distrib]
  map_smul' c β := by
    simp only [Pi.smul_apply, botM_smul, Matrix.smul_mulVec, Finset.smul_sum,
      RingHom.id_apply]

theorem psiL_apply (u : Fin r → Fin D → K) (β : Fin r → Matrix (Fin (s + D)) (Fin (s + D)) K) :
    psiL u β = ∑ j, botM (β j) *ᵥ u j := rfl

/-- **`ψ` intertwines left multiplication by `diag(X, Y)` with `Y`.** -/
theorem psiL_blockSum_mul (u : Fin r → Fin D → K) (X : Matrix (Fin s) (Fin s) K)
    (Y : Matrix (Fin D) (Fin D) K) (β : Fin r → Matrix (Fin (s + D)) (Fin (s + D)) K) :
    psiL u (fun j => blockSum X Y * β j) = Y *ᵥ psiL u β := by
  simp only [psiL_apply, botM_blockSum_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_sum]

theorem psiL_smul_one (u : Fin r → Fin D → K) (c : Fin r → K) :
    psiL u (fun j => c j • (1 : Matrix (Fin (s + D)) (Fin (s + D)) K)) = ∑ j, c j • u j := by
  simp only [psiL_apply, botM_smul, botM_one, Matrix.smul_mulVec, Matrix.one_mulVec]

end Psi

end GroupIso.ThreeTensor.Alg4
