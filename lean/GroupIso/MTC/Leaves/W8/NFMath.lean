import GroupIso.MTC.Leaves.W8.FormInst

/-!
# Normal forms of `σt`-symmetric matrices: congruences by elementary matrices

For `GroupIso.W8MTC.form_normal` (`lem:semisimple-quotient`). Over a field `K` with an endomorphism `σ`,
`cg σ E G = E^{σt} G E` is the Gram matrix of the form `G` in the basis of the columns of `E`.
The normal form is reached by congruences by three kinds of elementary matrices:

* `swM a b`: the transposition of the basis vectors `a`, `b` (`cg_swM_apply`);
* `dgM a c`: the scaling of the basis vector `a` by `c` (`cg_dgM_apply`);
* `elM a v`: the basis vectors `e_j ↦ e_j + v_j e_a` (`cg_elM_apply`), a projection along `e_a`
  when `v_j = -b(e_a, e_j) / b(e_a, e_a)`, and a transvection when `v` is a unit vector.

`Inv N G k`: the rows and columns of `G` below `k` are those of the normal form `N`; it is
preserved by the elementary congruences on indices `≥ k` (`inv_cg_swM`, `inv_cg_dgM`,
`inv_cg_elM`). The steps of the reduction (`lem:semisimple-quotient`):

* `caseD_row`: a basis vector of nonzero norm `a` is moved to position `k`, divided by `√a` and
  split off (`lem:semisimple-quotient`);
* `caseH_norm`: if all remaining basis vectors have norm zero in the Hermitian case,
  `e_k + t e_j` has norm `t d + (t d)^σ` (`lem:semisimple-quotient`);
* `pair_block`: a hyperbolic pair `u, v` is split off (`σ = 1`; `lem:semisimple-quotient`);
* `absorb_block`: with a normalized `e`, the vectors `e + u, e + u + v, e + v` are orthonormal
  (`lem:semisimple-quotient`).
-/

namespace GroupIso.W8MTC

open Matrix

section Elem

variable {K : Type*} [CommRing K] {r : ℕ} (σ : K →+* K)

/-- The permutation matrix of the transposition `(a b)`: its column `j` is `e_{(a b) j}`. -/
def swM (a b : Fin r) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => if i = Equiv.swap a b j then 1 else 0

/-- The diagonal of `dgM a c`. -/
def dgV (a : Fin r) (c : K) : Fin r → K := fun i => if i = a then c else 1

/-- The scaling of the basis vector `a` by `c`. -/
def dgM (a : Fin r) (c : K) : Matrix (Fin r) (Fin r) K := Matrix.diagonal (dgV a c)

/-- The matrix with columns `e_j + v_j e_a`. -/
def elM (a : Fin r) (v : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  1 + Matrix.of fun i j => if i = a then v j else 0

/-- The congruence `E^{σt} G E`. -/
def cg (E G : Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin r) K := conjT σ E * G * E

theorem cg_mul (E E' G : Matrix (Fin r) (Fin r) K) : cg σ (E * E') G = cg σ E' (cg σ E G) := by
  unfold cg
  rw [conjT_mul]
  simp only [Matrix.mul_assoc]

theorem cg_symm (hσ : ∀ a, σ (σ a) = a) {G : Matrix (Fin r) (Fin r) K} (hG : conjT σ G = G)
    (E : Matrix (Fin r) (Fin r) K) : conjT σ (cg σ E G) = cg σ E G := by
  unfold cg
  rw [conjT_mul, conjT_mul, conjT_conjT σ hσ, hG, Matrix.mul_assoc]

theorem cg_swM_apply (a b : Fin r) (G : Matrix (Fin r) (Fin r) K) (i j : Fin r) :
    cg σ (swM a b) G i j = G (Equiv.swap a b i) (Equiv.swap a b j) := by
  unfold cg
  have h1 : ∀ c, (conjT σ (swM a b) * G) i c = G (Equiv.swap a b i) c := by
    intro c
    rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap a b i)]
    · simp [conjT_apply, swM]
    · intro d _ hd
      simp [conjT_apply, swM, hd]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap a b j)]
  · rw [h1]; simp [swM]
  · intro d _ hd
    have : ¬ d = Equiv.swap a b j := hd
    simp [swM, this]
  · simp

theorem conjT_diagonal (d : Fin r → K) : conjT σ (Matrix.diagonal d) = Matrix.diagonal (σ ∘ d) := by
  ext i j
  rw [conjT_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]

theorem cg_dgM_apply (a : Fin r) (c : K) (G : Matrix (Fin r) (Fin r) K) (i j : Fin r) :
    cg σ (dgM a c) G i j = σ (dgV a c i) * G i j * dgV a c j := by
  unfold cg dgM
  rw [conjT_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

theorem conjT_elX_mul (a : Fin r) (v : Fin r → K) (M : Matrix (Fin r) (Fin r) K) (i j : Fin r) :
    (conjT σ (Matrix.of fun i j => if i = a then v j else 0) * M) i j = σ (v i) * M a j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [conjT_apply]
  · intro d _ hd
    simp [conjT_apply, hd]
  · simp

theorem mul_elX (a : Fin r) (v : Fin r → K) (M : Matrix (Fin r) (Fin r) K) (i j : Fin r) :
    (M * Matrix.of fun i j => if i = a then v j else 0) i j = M i a * v j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp
  · intro d _ hd
    simp [hd]
  · simp

theorem cg_elM_apply (a : Fin r) (v : Fin r → K) (G : Matrix (Fin r) (Fin r) K) (i j : Fin r) :
    cg σ (elM a v) G i j =
      G i j + σ (v i) * G a j + G i a * v j + σ (v i) * G a a * v j := by
  unfold cg elM
  set X : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => if i = a then v j else 0
  have e : conjT σ (1 + X) * G * (1 + X) = G + conjT σ X * G + G * X + conjT σ X * G * X := by
    rw [conjT_add, conjT_one]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [e]
  simp only [Matrix.add_apply]
  rw [conjT_elX_mul, mul_elX, mul_elX a v (conjT σ X * G), conjT_elX_mul]

theorem swM_mul_self (a b : Fin r) : swM (K := K) a b * swM a b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap a b j)]
  · simp [swM, Matrix.one_apply]
  · intro d _ hd
    simp [swM, hd]
  · simp

theorem isUnit_det_swM (a b : Fin r) : IsUnit (swM (K := K) a b).det :=
  IsUnit.of_mul_eq_one (swM a b).det (by rw [← Matrix.det_mul, swM_mul_self, Matrix.det_one])

theorem isUnit_det_dgM (a : Fin r) {c : K} (hc : IsUnit c) : IsUnit (dgM a c).det := by
  rw [dgM, Matrix.det_diagonal, Finset.prod_eq_single a]
  · simpa [dgV] using hc
  · intro b _ hb
    simp [dgV, hb]
  · simp

theorem isUnit_det_elM (a : Fin r) {v : Fin r → K} (hv : v a = 0) : IsUnit (elM a v).det := by
  refine IsUnit.of_mul_eq_one (elM a (-v)).det ?_
  rw [← Matrix.det_mul]
  have : elM a v * elM a (-v) = 1 := by
    unfold elM
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, mul_elX, Matrix.of_apply, Pi.neg_apply]
    by_cases h : i = a
    · subst h; simp [hv]
    · simp [h]
  rw [this, Matrix.det_one]

end Elem

/-! ### The invariant -/

section Inv

variable {K : Type*} [CommRing K] {r : ℕ} {σ : K →+* K}

/-- The rows and columns of `G` with index below `k` are those of `N`. -/
def Inv (N G : Matrix (Fin r) (Fin r) K) (k : ℕ) : Prop :=
  ∀ i j : Fin r, ((i : ℕ) < k ∨ (j : ℕ) < k) → G i j = N i j

/-- `N` is block diagonal at `k`. -/
def Blk (N : Matrix (Fin r) (Fin r) K) (k : ℕ) : Prop :=
  ∀ i j : Fin r, (i : ℕ) < k → k ≤ (j : ℕ) → N i j = 0 ∧ N j i = 0

omit [CommRing K] in
theorem inv_zero (N G : Matrix (Fin r) (Fin r) K) : Inv N G 0 := fun _ _ h => by omega

omit [CommRing K] in
theorem Inv.mono {N G : Matrix (Fin r) (Fin r) K} {k k' : ℕ} (h : Inv N G k) (hk : k' ≤ k) :
    Inv N G k' := fun i j hij => h i j (by omega)

theorem blk_one (k : ℕ) : Blk (1 : Matrix (Fin r) (Fin r) K) k := fun i j hi hj => by
  have : i ≠ j := fun h => by subst h; omega
  exact ⟨Matrix.one_apply_ne this, Matrix.one_apply_ne (Ne.symm this)⟩

theorem hypMat_apply (i j : Fin r) :
    hypMat (K := K) r i j = if (i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j then 1 else 0 := rfl

theorem blk_hyp {k : ℕ} (hk : Even k) : Blk (hypMat (K := K) r) k := fun i j hi hj => by
  obtain ⟨m, rfl⟩ := hk
  have h1 : (i : ℕ) / 2 ≠ (j : ℕ) / 2 := by omega
  exact ⟨by rw [hypMat_apply, ite_eq_right (fun h => h1 h.1)],
    by rw [hypMat_apply, ite_eq_right (fun h => h1 h.1.symm)]⟩

theorem conjT_hyp : conjT σ (hypMat (K := K) r) = hypMat r := by
  ext i j
  rw [conjT_apply, hypMat_apply, hypMat_apply]
  by_cases h : (j : ℕ) / 2 = (i : ℕ) / 2 ∧ j ≠ i
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, Ne.symm h.2⟩, map_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1.symm, Ne.symm h'.2⟩), map_zero]

theorem inv_cg_swM {N G : Matrix (Fin r) (Fin r) K} {k : ℕ} (hI : Inv N G k) (hB : Blk N k)
    {a b : Fin r} (ha : k ≤ (a : ℕ)) (hb : k ≤ (b : ℕ)) : Inv N (cg σ (swM a b) G) k := by
  have hfix : ∀ i : Fin r, (i : ℕ) < k → Equiv.swap a b i = i := fun i hi =>
    Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega) (fun h => by subst h; omega)
  have hhi : ∀ j : Fin r, k ≤ (j : ℕ) → k ≤ (Equiv.swap a b j : ℕ) := fun j hj => by
    by_cases h1 : j = a
    · subst h1; rw [Equiv.swap_apply_left]; exact hb
    by_cases h2 : j = b
    · subst h2; rw [Equiv.swap_apply_right]; exact ha
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hj
  intro i j hij
  rw [cg_swM_apply]
  rcases hij with hi | hj
  · rw [hfix i hi]
    by_cases hj : (j : ℕ) < k
    · rw [hfix j hj]; exact hI i j (Or.inl hi)
    · rw [hI i _ (Or.inl hi), (hB i _ hi (hhi j (by omega))).1, (hB i j hi (by omega)).1]
  · rw [hfix j hj]
    by_cases hi : (i : ℕ) < k
    · rw [hfix i hi]; exact hI i j (Or.inr hj)
    · rw [hI _ j (Or.inr hj), (hB j _ hj (hhi i (by omega))).2, (hB j i hj (by omega)).2]

theorem inv_cg_dgM {N G : Matrix (Fin r) (Fin r) K} {k : ℕ} (hI : Inv N G k) (hB : Blk N k)
    {a : Fin r} (ha : k ≤ (a : ℕ)) (c : K) : Inv N (cg σ (dgM a c) G) k := by
  have hd : ∀ i : Fin r, (i : ℕ) < k → dgV a c i = 1 := fun i hi => by
    rw [dgV, ite_eq_right (fun h => by subst h; omega)]
  intro i j hij
  rw [cg_dgM_apply]
  rcases hij with hi | hj
  · rw [hd i hi, map_one, one_mul, hI i j (Or.inl hi)]
    by_cases hj : (j : ℕ) < k
    · rw [hd j hj, mul_one]
    · rw [(hB i j hi (by omega)).1, zero_mul]
  · rw [hd j hj, mul_one, hI i j (Or.inr hj)]
    by_cases hi : (i : ℕ) < k
    · rw [hd i hi, map_one, one_mul]
    · rw [(hB j i hj (by omega)).2, mul_zero]

theorem inv_cg_elM {N G : Matrix (Fin r) (Fin r) K} {k : ℕ} (hI : Inv N G k) (hB : Blk N k)
    {a : Fin r} (ha : k ≤ (a : ℕ)) {v : Fin r → K} (hv : ∀ i : Fin r, (i : ℕ) < k → v i = 0) :
    Inv N (cg σ (elM a v) G) k := by
  intro i j hij
  rw [cg_elM_apply]
  rcases hij with hi | hj
  · rw [hv i hi, map_zero, hI i a (Or.inl hi), (hB i a hi ha).1, hI i j (Or.inl hi)]
    ring
  · rw [hv j hj, hI a j (Or.inr hj), (hB j a hj ha).2, hI i j (Or.inr hj)]
    ring

/-- One more row and column: the row `k` of `G` is that of `N`, and the column follows by
symmetry. -/
theorem inv_succ {N G : Matrix (Fin r) (Fin r) K} {k : ℕ} (hI : Inv N G k) (hk : k < r)
    (hrow : ∀ j, G ⟨k, hk⟩ j = N ⟨k, hk⟩ j) (hG : conjT σ G = G) (hN : conjT σ N = N) :
    Inv N G (k + 1) := by
  intro i j hij
  by_cases h : (i : ℕ) < k ∨ (j : ℕ) < k
  · exact hI i j h
  · simp only [not_or, not_lt] at h
    by_cases hi : (i : ℕ) = k
    · have : i = ⟨k, hk⟩ := Fin.ext hi
      subst this
      exact hrow j
    · have hj : j = ⟨k, hk⟩ := Fin.ext (show (j : ℕ) = k by omega)
      subst hj
      rw [← hG, conjT_apply, hrow i, ← conjT_apply, hN]

end Inv

end GroupIso.W8MTC
