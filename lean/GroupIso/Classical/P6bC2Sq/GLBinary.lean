import GroupIso.Classical.CharTwo.Common

/-!
# The general linear group spans the swap centralizer on the tensor square

Helpers for `GroupIso.Classical.gl_square_envAlg_binary` (`family:gl-square`). In matrix coordinates `T = V ⊗ V ≅ Mat(n, K)`, `M ⊗ N` acts by `X ↦ M X Nᵀ`
(`opp M N`), and `g ⊗ g` is `sqRep`.

* `eq_sum_opp`, `coeff_symm`, `mem_span_of_commutant`: an operator commuting with the transpose
  is `Σ_{p,q} c_{pq} E_p ⊗ E_q` with `c` symmetric, hence lies in every subspace containing the
  symmetrized units `E_p ⊗ E_q + E_q ⊗ E_p` (`p ≠ q`) and the squares `E_p ⊗ E_p`. This is the
  dimension count `n²(n² + 1)/2 = dim End_{K[x]}(T)` of `family:gl-square`.
* `crs_eq_polar`: `M ⊗ N + N ⊗ M` is the alternating sum of the four squares
  `(P + sM + tN)^{⊗2}`, `s, t ∈ {0, 1}` ("summing their polynomial values isolates the indicated
  mixed coefficient", `family:gl-square`).
* `crs_single_mem`, `opp_single_mem`: every symmetrized pair of matrix units and every square of
  a matrix unit is in the enveloping algebra of `GL_n(K)`, `n ≥ 3`: the pairs are moved by
  permutation matrices to three representatives for which `P = I` and the four matrices
  `I + sE_a + tE_b` are unipotent (`family:gl-square`); the squares follow from `I + E_ij`
  (`family:gl-square`).
* `commutant_le_envAlg_gl`: `End_{K[x]}(T) ≤ Span_K{g ⊗ g : g ∈ GL_n(K)}` for `n ≥ 3`, over any
  field (the paper's binary argument does not use `|K| = 2`).
-/

namespace GroupIso.Classical.P6bC2Sq

open GroupIso.Classical Matrix

section Opp

variable {K : Type} [Field K] {n : ℕ}

/-- The operator `M ⊗ N : X ↦ M X Nᵀ` on `T = V ⊗ V ≅ Mat(n, K)`. -/
def opp (M N : Matrix (Fin n) (Fin n) K) : Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun X := M * X * Nᵀ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

@[simp] theorem opp_apply (M N X : Matrix (Fin n) (Fin n) K) : opp M N X = M * X * Nᵀ := rfl

theorem opp_mul (A B C D : Matrix (Fin n) (Fin n) K) :
    opp A B * opp C D = opp (A * C) (B * D) := by
  ext X : 1
  simp [Matrix.mul_assoc, Matrix.transpose_mul]

/-- The symmetrized operator `M ⊗ N + N ⊗ M`. -/
def crs (M N : Matrix (Fin n) (Fin n) K) : Module.End K (Matrix (Fin n) (Fin n) K) :=
  opp M N + opp N M

theorem crs_comm (M N : Matrix (Fin n) (Fin n) K) : crs M N = crs N M := add_comm _ _

/-- **Polarization** (`family:gl-square`): `M ⊗ N + N ⊗ M` is the alternating sum of the squares
of `P + M + N`, `P + M`, `P + N` and `P`. -/
theorem crs_eq_polar (P M N : Matrix (Fin n) (Fin n) K) :
    crs M N = opp (P + M + N) (P + M + N) - opp (P + M) (P + M) - opp (P + N) (P + N) +
      opp P P := by
  ext X : 1
  simp only [crs, LinearMap.add_apply, LinearMap.sub_apply, opp_apply, Matrix.transpose_add]
  noncomm_ring

/-- The square of `I + N`: `N ⊗ N = (I + N)^{⊗2} - I^{⊗2} - (I ⊗ N + N ⊗ I)`. -/
theorem opp_eq_one_add (N : Matrix (Fin n) (Fin n) K) :
    opp N N = opp (1 + N) (1 + N) - opp 1 1 - crs 1 N := by
  ext X : 1
  simp only [crs, LinearMap.add_apply, LinearMap.sub_apply, opp_apply, Matrix.transpose_add]
  noncomm_ring

theorem crs_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin n) (Fin n) K)
    (N : Matrix (Fin n) (Fin n) K) : crs (∑ k ∈ s, A k) N = ∑ k ∈ s, crs (A k) N := by
  classical
  induction s using Finset.induction_on with
  | empty => ext X : 1; simp [crs]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext X : 1
    simp only [crs, LinearMap.add_apply, opp_apply, Matrix.transpose_add, Matrix.add_mul,
      Matrix.mul_add]
    abel

/-! ### Operators commuting with the transpose -/

/-- The matrix unit `E_{ij}`. -/
abbrev unitM (i j : Fin n) : Matrix (Fin n) (Fin n) K := Matrix.single i j 1

theorem opp_unitM_apply (i j k l : Fin n) (X : Matrix (Fin n) (Fin n) K) :
    opp (unitM i j) (unitM k l) X = Matrix.single i k (X j l) := by
  rw [opp_apply, Matrix.transpose_single, Matrix.single_mul_mul_single, one_mul, mul_one]

/-- Every operator on `Mat(n, K)` is `Σ_{p,q} c_{pq} E_p ⊗ E_q`, with
`c_{(i,j),(k,l)} = a(E_{jl})_{ik}`. -/
theorem eq_sum_opp (a : Module.End K (Matrix (Fin n) (Fin n) K)) :
    a = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      a (unitM p.2 q.2) p.1 q.1 • opp (unitM p.1 p.2) (unitM q.1 q.2) := by
  refine LinearMap.ext fun X => ?_
  ext i k
  have hX : X = ∑ j : Fin n, ∑ l : Fin n, X j l • (unitM j l : Matrix (Fin n) (Fin n) K) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp [Matrix.smul_single]
  conv_lhs => rw [hX]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    LinearMap.sum_apply, LinearMap.smul_apply, opp_unitM_apply,
    Matrix.single_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, ite_and]
  simp [Finset.sum_ite_eq', mul_comm]
  exact Finset.sum_comm

/-- The coefficients of an operator commuting with the transpose are symmetric. -/
theorem coeff_symm (a : Module.End K (Matrix (Fin n) (Fin n) K))
    (ha : a * Cited.transposeEnd = Cited.transposeEnd * a) (p q : Fin n × Fin n) :
    a (unitM q.2 p.2) q.1 p.1 = a (unitM p.2 q.2) p.1 q.1 := by
  have h := congrArg (fun b : Module.End K (Matrix (Fin n) (Fin n) K) => b (unitM p.2 q.2)) ha
  change a (unitM p.2 q.2)ᵀ = (a (unitM p.2 q.2))ᵀ at h
  rw [Matrix.transpose_single] at h
  rw [h, Matrix.transpose_apply]

/-- A symmetric double sum lies in a subspace containing the symmetrized off-diagonal terms and
the diagonal terms. -/
theorem sym_sum_mem {ι R M : Type*} [DecidableEq ι] [CommSemiring R] [AddCommMonoid M]
    [Module R M]
    (W : Submodule R M) (s : Finset ι) (c : ι → ι → R) (hc : ∀ p q, c q p = c p q)
    (F : ι → ι → M) (hF : ∀ p q, p ≠ q → F p q + F q p ∈ W) (hF' : ∀ p, F p p ∈ W) :
    ∑ p ∈ s, ∑ q ∈ s, c p q • F p q ∈ W := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert z s hz ih =>
    rw [Finset.sum_insert hz, Finset.sum_insert hz]
    simp only [Finset.sum_insert hz]
    have : c z z • F z z + ∑ q ∈ s, c z q • F z q +
        ∑ p ∈ s, (c p z • F p z + ∑ q ∈ s, c p q • F p q) =
        c z z • F z z + ∑ q ∈ s, c z q • (F z q + F q z) + ∑ p ∈ s, ∑ q ∈ s, c p q • F p q := by
      rw [Finset.sum_add_distrib]
      simp only [smul_add, Finset.sum_add_distrib]
      have : ∑ p ∈ s, c p z • F p z = ∑ q ∈ s, c z q • F q z :=
        Finset.sum_congr rfl fun q _ => by rw [hc]
      rw [this]
      abel
    rw [this]
    refine add_mem (add_mem (W.smul_mem _ (hF' z)) (sum_mem fun q hq => W.smul_mem _ ?_)) ih
    exact hF z q (fun h => hz (h ▸ hq))

/-- **The swap centralizer is spanned by symmetrized units and squares** (`family:gl-square`):
an operator commuting with `x = 1 + τ` lies in every subspace containing `E_p ⊗ E_q + E_q ⊗ E_p`
for `p ≠ q` and `E_p ⊗ E_p` for every `p`. -/
theorem mem_span_of_commutant (W : Submodule K (Module.End K (Matrix (Fin n) (Fin n) K)))
    (hcross : ∀ p q : Fin n × Fin n, p ≠ q → crs (unitM p.1 p.2) (unitM q.1 q.2) ∈ W)
    (hdiag : ∀ p : Fin n × Fin n, opp (unitM p.1 p.2) (unitM p.1 p.2) ∈ W)
    (a : Module.End K (Matrix (Fin n) (Fin n) K))
    (ha : a ∈ commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K)))) : a ∈ W := by
  have hx : (sqX : Module.End K (Matrix (Fin n) (Fin n) K)) = 1 + Cited.transposeEnd := by
    ext X : 1; rfl
  have hτ : a * Cited.transposeEnd = Cited.transposeEnd * a := by
    have := ha sqX rfl
    rw [hx, mul_add, add_mul, mul_one, one_mul] at this
    exact add_left_cancel this
  have key := sym_sum_mem (R := K) W (Finset.univ : Finset (Fin n × Fin n))
    (fun p q => a (unitM p.2 q.2) p.1 q.1) (fun p q => coeff_symm a hτ p q)
    (fun p q => opp (unitM p.1 p.2) (unitM q.1 q.2)) (fun p q h => hcross p q h) hdiag
  rw [eq_sum_opp a]
  exact key

/-! ### The enveloping algebra of `GL_n(K)` -/

/-- The enveloping algebra is closed under products. -/
theorem envAlg_mul_mem {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
    (ρ : Representation k G W) {a b : Module.End k W} (ha : a ∈ envAlg ρ) (hb : b ∈ envAlg ρ) :
    a * b ∈ envAlg ρ := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hx
      obtain ⟨h, rfl⟩ := hy
      exact Submodule.subset_span ⟨g * h, map_mul ρ g h⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- The enveloping algebra of `GL_n(K)` on `T`. -/
noncomputable abbrev glEnv (K : Type) [Field K] (n : ℕ) : Submodule K (Module.End K (Matrix (Fin n) (Fin n) K)) :=
  envAlg (sqRep (⊤ : Subgroup (GL (Fin n) K)))

theorem opp_mem_of_isUnit {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A.det) :
    opp A A ∈ glEnv K n := by
  refine Submodule.subset_span ⟨⟨Matrix.nonsingInvUnit A hA, Subgroup.mem_top _⟩, ?_⟩
  ext X : 1
  rfl

/-- If `P`, `P + M`, `P + N`, `P + M + N` are invertible, `M ⊗ N + N ⊗ M` is in the enveloping
algebra. -/
theorem crs_mem_of_units {P M N : Matrix (Fin n) (Fin n) K} (h0 : IsUnit P.det)
    (h1 : IsUnit (P + M).det) (h2 : IsUnit (P + N).det) (h3 : IsUnit (P + M + N).det) :
    crs M N ∈ glEnv K n := by
  rw [crs_eq_polar P M N]
  exact add_mem (sub_mem (sub_mem (opp_mem_of_isUnit h3) (opp_mem_of_isUnit h1))
    (opp_mem_of_isUnit h2)) (opp_mem_of_isUnit h0)

/-- Transport by invertible matrices on both sides. -/
theorem crs_transport {M N P Q : Matrix (Fin n) (Fin n) K} (h : crs M N ∈ glEnv K n)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) : crs (P * M * Q) (P * N * Q) ∈ glEnv K n := by
  have : crs (P * M * Q) (P * N * Q) = opp P P * crs M N * opp Q Q := by
    simp only [crs, mul_add, add_mul, opp_mul]
  rw [this]
  exact envAlg_mul_mem _ (envAlg_mul_mem _ (opp_mem_of_isUnit hP) h) (opp_mem_of_isUnit hQ)

theorem opp_transport {M P Q : Matrix (Fin n) (Fin n) K} (h : opp M M ∈ glEnv K n)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) : opp (P * M * Q) (P * M * Q) ∈ glEnv K n := by
  have : opp (P * M * Q) (P * M * Q) = opp P P * opp M M * opp Q Q := by
    simp only [opp_mul]
  rw [this]
  exact envAlg_mul_mem _ (envAlg_mul_mem _ (opp_mem_of_isUnit hP) h) (opp_mem_of_isUnit hQ)

/-- `I + N` is invertible when `N³ = 0`. -/
theorem isUnit_det_one_add {N : Matrix (Fin n) (Fin n) K} (h : N * N * N = 0) :
    IsUnit (1 + N).det := by
  refine Matrix.isUnit_det_of_right_inverse (B := 1 - N + N * N) ?_
  calc (1 + N) * (1 - N + N * N) = 1 + N * N * N := by noncomm_ring
    _ = 1 := by rw [h, add_zero]

theorem isUnit_det_perm (σ : Equiv.Perm (Fin n)) : IsUnit (σ.permMatrix K).det := by
  rw [Matrix.det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Row and column permutations of a matrix unit. -/
theorem perm_mul_unitM_mul (π σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    Equiv.Perm.permMatrix K π⁻¹ * unitM i j * σ.permMatrix K = unitM (π i) (σ j) := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext a b
  simp only [Matrix.submatrix_apply, id, Matrix.single_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨rfl, rfl⟩; simp
  · rintro ⟨rfl, rfl⟩; simp

/-- Two distinct points can be moved to any two distinct points. -/
theorem exists_perm_two {a b x y : Fin n} (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ π : Equiv.Perm (Fin n), π a = x ∧ π b = y := by
  refine ⟨Equiv.swap (Equiv.swap a x b) y * Equiv.swap a x, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hxy
    intro h
    apply hab
    have := congrArg (Equiv.swap a x) h
    simpa using this
  · simp [Equiv.Perm.mul_apply]

theorem crs_perm_mem {i j k l : Fin n} (h : crs (unitM i j) (unitM k l) ∈ glEnv K n)
    (π σ : Equiv.Perm (Fin n)) :
    crs (unitM (π i) (σ j)) (unitM (π k) (σ l) : Matrix (Fin n) (Fin n) K) ∈ glEnv K n := by
  rw [← perm_mul_unitM_mul (K := K) π σ i j, ← perm_mul_unitM_mul (K := K) π σ k l]
  exact crs_transport h (isUnit_det_perm _) (isUnit_det_perm _)

/-- **Symmetrized pairs of matrix units** (`family:gl-square`): for `n ≥ 3` and `p ≠ q`,
`E_p ⊗ E_q + E_q ⊗ E_p` is in the enveloping algebra of `GL_n(K)`. -/
theorem crs_single_mem (hn : 3 ≤ n) (p q : Fin n × Fin n) (hpq : p ≠ q) :
    crs (unitM p.1 p.2) (unitM q.1 q.2 : Matrix (Fin n) (Fin n) K) ∈ glEnv K n := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hone : IsUnit (1 : Matrix (Fin n) (Fin n) K).det := by simp
  -- the three representatives, with `P = I`
  have rep : ∀ a b c d : Fin n, (unitM a b + unitM c d : Matrix (Fin n) (Fin n) K) *
      (unitM a b + unitM c d) * (unitM a b + unitM c d) = 0 →
      (unitM a b : Matrix (Fin n) (Fin n) K) * unitM a b * unitM a b = 0 →
      (unitM c d : Matrix (Fin n) (Fin n) K) * unitM c d * unitM c d = 0 →
      crs (unitM a b) (unitM c d : Matrix (Fin n) (Fin n) K) ∈ glEnv K n := by
    intro a b c d h3 h1 h2
    refine crs_mem_of_units hone (isUnit_det_one_add h1) (isUnit_det_one_add h2) ?_
    rw [add_assoc]
    exact isUnit_det_one_add h3
  have hrow : crs (unitM i0 i1) (unitM i0 i2 : Matrix (Fin n) (Fin n) K) ∈ glEnv K n :=
    rep _ _ _ _ (by simp [add_mul, mul_add, h01.symm, h02.symm])
      (by simp [h01.symm]) (by simp [h02.symm])
  have hcol : crs (unitM i0 i2) (unitM i1 i2 : Matrix (Fin n) (Fin n) K) ∈ glEnv K n :=
    rep _ _ _ _ (by simp [add_mul, mul_add, h02.symm, h12.symm])
      (by simp [h02.symm]) (by simp [h12.symm])
  have hpath : crs (unitM i0 i1) (unitM i1 i2 : Matrix (Fin n) (Fin n) K) ∈ glEnv K n :=
    rep _ _ _ _ (by simp [add_mul, mul_add, h01.symm, h02.symm, h12.symm])
      (by simp [h01.symm]) (by simp [h12.symm])
  obtain ⟨⟨i, j⟩, ⟨k, l⟩⟩ := (p, q)
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  simp only [ne_eq, Prod.mk.injEq] at hpq ⊢
  by_cases hik : i = k
  · subst hik
    have hjl : j ≠ l := fun h => hpq ⟨rfl, h⟩
    obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_two h12 hjl
    have := crs_perm_mem hrow (Equiv.swap i0 i) σ
    simpa [Equiv.swap_apply_left, hσ1, hσ2] using this
  · obtain ⟨π, hπ0, hπ1⟩ := exists_perm_two h01 hik
    by_cases hjl : j = l
    · subst hjl
      have := crs_perm_mem hcol π (Equiv.swap i2 j)
      simpa [Equiv.swap_apply_left, hπ0, hπ1] using this
    · obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_two h12 hjl
      have := crs_perm_mem hpath π σ
      simpa [hπ0, hπ1, hσ1, hσ2] using this

/-- **Squares of matrix units** (`family:gl-square`): for `n ≥ 3`, `E_p ⊗ E_p` is in the
enveloping algebra of `GL_n(K)`: `E_{01} ⊗ E_{01} = (I + E_{01})^{⊗2} - I^{⊗2} -
Σ_k (E_{kk} ⊗ E_{01} + E_{01} ⊗ E_{kk})`, then permute rows and columns. -/
theorem opp_single_mem (hn : 3 ≤ n) (p : Fin n × Fin n) :
    opp (unitM p.1 p.2) (unitM p.1 p.2 : Matrix (Fin n) (Fin n) K) ∈ glEnv K n := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hbase : opp (unitM i0 i1) (unitM i0 i1 : Matrix (Fin n) (Fin n) K) ∈ glEnv K n := by
    rw [opp_eq_one_add]
    refine sub_mem (sub_mem (opp_mem_of_isUnit (isUnit_det_one_add (by simp [h01.symm])))
      (opp_mem_of_isUnit (by simp))) ?_
    rw [← Matrix.sum_single_one, crs_sum]
    refine sum_mem fun k _ => crs_single_mem hn (k, k) (i0, i1) ?_
    intro h
    simp only [Prod.mk.injEq] at h
    exact h01 (h.1.symm.trans h.2)
  have := opp_transport hbase (isUnit_det_perm (K := K) (Equiv.swap i0 p.1)⁻¹)
    (isUnit_det_perm (K := K) (Equiv.swap i1 p.2))
  rwa [perm_mul_unitM_mul, Equiv.swap_apply_left, Equiv.swap_apply_left] at this

/-- **`End_{K[x]}(T)` is spanned by `GL_n(K)`** (`family:gl-square`), `n ≥ 3`, any field. -/
theorem commutant_le_envAlg_gl (hn : 3 ≤ n) :
    commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) ≤ glEnv K n :=
  fun a ha => mem_span_of_commutant _ (fun p q h => crs_single_mem hn p q h)
    (fun p => opp_single_mem hn p) a ha

end Opp

end GroupIso.Classical.P6bC2Sq
