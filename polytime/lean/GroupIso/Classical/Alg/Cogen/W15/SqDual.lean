import GroupIso.Classical.P6bC2Sq.InjGL

/-!
# The dual of `End_{K[x]}(T)` embeds in copies of `T` and `T/A`

A helper for `W14Cogen.factorEnvCover_alg` (`family:cogenerators`, `family:general-linear-symplectic-unitary-tensor-squares`, `family:representation-reduction`), namespace
`GroupIso.W15Cogen`. For `T = V ⊗ V ≅ Mat(n, K)` in characteristic two, `x = 1 + τ`, the enveloping
algebra of `GL(n, K)`, of `SL_n(K)` and of `SU_n` on `T` is `𝒜 = End_{K[x]}(T)`, the commutant of
the transpose (`family:gl-square`, `W15Cogen.sl_square_envAlg`, `family:su-square`). Its injective
cogenerator is `D(𝒜) = Hom_K(𝒜, K)` with `(a f)(b) = f(b a)` (`family:cogenerators`), and the
indecomposable injectives are `T` and `T/A` (`family:general-linear-symplectic-unitary-tensor-squares`). Here this is made explicit:
`D(𝒜)` embeds `𝒜`-linearly in `T^{n²} ⊕ (T/A)^n` (`sqDual_jointKer`), by the maps

* `piT M f = (f(aOp X_{ij} M))_{ij} ∈ T`, with `aOp φ M : X ↦ φ(X) M + φ(Xᵀ) Mᵀ` (`piT_equivariant`:
  `piT M (a f) = a (piT M f)`);
* `piS S f ∈ T/A`, the class with `ψ(piS S f) = f(sOp ψ S)` for every functional `ψ` vanishing on
  `A`, `sOp ψ S : X ↦ ψ(X) S` (`piS_equivariant`: `piS S (a f) - a (piS S f) ∈ A`),

for `M` the matrix units and `S` the diagonal matrix units. The joint kernel is zero because `𝒜` is
spanned by the `aOp` and `sOp` (`commutant_decomp`: every `b` commuting with the transpose is
`Σ_{i<j} aOp X_{ij} b(E_{ij}) + Σ_i aOp X_{ii} U_i + Σ_i sOp X_{ii} D_i`, where `b(E_{ii}) =
U_i + U_iᵀ + D_i` with `U_i` strictly upper triangular and `D_i` diagonal). This is the dual form
of the injective models of `sqX_injective_models` (the paper's primitive idempotents of the two
diagonal blocks, `family:gl-square`, and `D(𝒜) = ⊕ D(e_i 𝒜)`, `family:cogenerators`).

* `entryF`, `upT`, `dgT`: the coordinate functionals, the strictly upper and the diagonal part.
* `commutant_decomp`: the spanning identity.
* `piT`, `piS`, `piT_apply_functional`, `piS_apply_functional`, `piT_equivariant`,
  `piS_equivariant`, `sqDual_jointKer`.

All proved; no citation.
-/

namespace GroupIso.W15Cogen

open GroupIso.Classical GroupIso.Classical.P6bC2Sq Matrix

variable {K : Type} [Field K] {n : ℕ}

/-- The coordinate functional `X ↦ X_{ij}`. -/
def entryF (i j : Fin n) : Module.Dual K (Matrix (Fin n) (Fin n) K) where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem entryF_apply (i j : Fin n) (X : Matrix (Fin n) (Fin n) K) : entryF i j X = X i j :=
  rfl

/-- The strictly upper triangular part. -/
def upT (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if a < b then M a b else 0

/-- The diagonal part. -/
def dgT (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if a = b then M a b else 0

theorem dgT_transpose (M : Matrix (Fin n) (Fin n) K) : (dgT M)ᵀ = dgT M := by
  ext a b
  simp only [dgT, transpose_apply, Matrix.of_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

/-- A symmetric matrix is the sum of its strictly upper part, the transpose of that, and its
diagonal part. -/
theorem sym_eq_up (M : Matrix (Fin n) (Fin n) K) (hM : Mᵀ = M) :
    M = upT M + (upT M)ᵀ + dgT M := by
  ext a b
  simp only [upT, dgT]
  have hs : M b a = M a b := by rw [← transpose_apply M a b, hM]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, not_lt.2 h.le, h.ne]
  · simp
  · simp [not_lt.2 h.le, h.ne', Function.swap, h, hs]

/-- A matrix is the sum of its entries times the matrix units. -/
theorem eq_sum_single (X : Matrix (Fin n) (Fin n) K) :
    X = ∑ p : Fin n × Fin n, X p.1 p.2 • Matrix.single p.1 p.2 (1 : K) := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (a, b)]
  · simp
  · rintro ⟨i, j⟩ - hne
    simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact absurd rfl hne
    · simp
  · simp

omit [Field K] in
/-- Splitting a sum over pairs into `i < j` (with the swapped pair) and `i = j`. -/
theorem sum_pairs {M : Type*} [AddCommMonoid M] (F : Fin n × Fin n → M) :
    ∑ p, F p = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (F p + F p.swap) +
      ∑ i : Fin n, F (i, i) := by
  have h1 : ∑ p, F p = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), F p +
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2), F p :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2), F p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), F p +
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), F p := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_lt]
      constructor
      · intro h; rcases h.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact h.le
        · exact h.ge
    · rw [Finset.disjoint_filter]
      rintro ⟨i, j⟩ - h h'
      simp only at h h'
      exact absurd h' h.ne'
  have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), F p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), F p.swap := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp
  have h4 : Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) =
      Finset.univ.image fun i : Fin n => (i, i) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro rfl; exact ⟨i, rfl, rfl⟩
    · rintro ⟨k, rfl, rfl⟩; rfl
  rw [h1, h2, h3, h4, Finset.sum_image (fun i _ j _ h => (Prod.mk.inj h).1),
    Finset.sum_add_distrib, add_assoc]

variable [CharP K 2]

omit [CharP K 2] in
/-- **`End_{K[x]}(T)` is spanned by the `aOp` and the `sOp`**: if `b` commutes with the transpose,
then `b = Σ_{i<j} aOp X_{ij} b(E_{ij}) + Σ_i aOp X_{ii} U_i + Σ_i sOp X_{ii} D_i` with
`U_i = upT b(E_{ii})` and `D_i = dgT b(E_{ii})`. -/
theorem commutant_decomp (b : Module.End K (Matrix (Fin n) (Fin n) K)) (hb : ∀ X, b Xᵀ = (b X)ᵀ) :
    b = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          aOp (entryF p.1 p.2) (b (Matrix.single p.1 p.2 1)) +
        ∑ i : Fin n, aOp (entryF i i) (upT (b (Matrix.single i i 1))) +
        ∑ i : Fin n, sOp (entryF i i) (dgT (b (Matrix.single i i 1))) := by
  set B : Fin n → Fin n → Matrix (Fin n) (Fin n) K := fun i j => b (Matrix.single i j 1) with hB
  have hBt : ∀ i j, (B i j)ᵀ = B j i := by
    intro i j
    simp only [hB, ← hb, Matrix.transpose_single]
  ext1 X
  -- `b X = Σ_{i,j} X_{ij} B_{ij}`
  have hbX : b X = ∑ p : Fin n × Fin n, X p.1 p.2 • B p.1 p.2 := by
    conv_lhs => rw [eq_sum_single X]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul]
  have hsplit := sum_pairs (n := n) (M := Matrix (Fin n) (Fin n) K)
  rw [hbX, hsplit]
  have hdiag : ∀ i : Fin n, X i i • B i i =
      (X i i • upT (B i i) + X i i • (upT (B i i))ᵀ) + X i i • dgT (B i i) := by
    intro i
    conv_lhs => rw [sym_eq_up (B i i) (hBt i i)]
    simp only [smul_add]
  have hoff : ∀ p : Fin n × Fin n, X p.1 p.2 • B p.1 p.2 + X p.swap.1 p.swap.2 • B p.swap.1 p.swap.2 =
      X p.1 p.2 • B p.1 p.2 + X p.2 p.1 • (B p.1 p.2)ᵀ := by
    intro p; rw [hBt]; rfl
  simp only [hoff, hdiag, Finset.sum_add_distrib, LinearMap.add_apply, LinearMap.sum_apply,
    aOp_apply, sOp_apply, entryF_apply, Matrix.transpose_apply]
  simp only [hB]
  abel

variable (K)

/-- `End_{K[x]}(T)`, the commutant of `x = 1 + τ`. -/
abbrev sqC (n : ℕ) : Submodule K (Module.End K (Matrix (Fin n) (Fin n) K)) :=
  commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K)))

variable {K}

omit [CharP K 2] in
theorem mem_sqC {b : Module.End K (Matrix (Fin n) (Fin n) K)} :
    b ∈ sqC K n ↔ ∀ X, b Xᵀ = (b X)ᵀ := mem_commutant_sqX_iff' b

omit [CharP K 2] in
theorem mul_mem_sqC {b a : Module.End K (Matrix (Fin n) (Fin n) K)} (hb : b ∈ sqC K n)
    (ha : a ∈ sqC K n) : b * a ∈ sqC K n := by
  rw [mem_sqC] at hb ha ⊢
  intro X
  simp only [mul_apply_eq_comp, ha, hb]

/-- **The map `D(𝒜) → T` for the matrix `M`**: `f ↦ (f(aOp X_{ij} M))_{ij}`. -/
def piT (M : Matrix (Fin n) (Fin n) K) (f : Module.Dual K (sqC K n)) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => f ⟨aOp (entryF i j) M, aOp_mem _ _⟩

omit [CharP K 2] in
/-- A functional on `T` is `Σ_{ij} ψ(E_{ij}) X_{ij}`. -/
theorem functional_eq_sum (ψ : Module.Dual K (Matrix (Fin n) (Fin n) K)) :
    ψ = ∑ p : Fin n × Fin n, ψ (Matrix.single p.1 p.2 1) • entryF p.1 p.2 := by
  ext1 X
  conv_lhs => rw [eq_sum_single X]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, LinearMap.smul_apply, entryF_apply, smul_eq_mul, smul_eq_mul, mul_comm]

omit [CharP K 2] in
/-- `ψ(piT M f) = f(aOp ψ M)` for every functional `ψ`. -/
theorem piT_apply_functional (M : Matrix (Fin n) (Fin n) K) (f : Module.Dual K (sqC K n))
    (ψ : Module.Dual K (Matrix (Fin n) (Fin n) K)) :
    ψ (piT M f) = f ⟨aOp ψ M, aOp_mem _ _⟩ := by
  have e : (⟨aOp ψ M, aOp_mem _ _⟩ : sqC K n) =
      ∑ p : Fin n × Fin n, ψ (Matrix.single p.1 p.2 1) • ⟨aOp (entryF p.1 p.2) M, aOp_mem _ _⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    conv_lhs => rw [functional_eq_sum ψ]
    rw [show aOp (∑ p : Fin n × Fin n, ψ (Matrix.single p.1 p.2 1) • entryF p.1 p.2) M =
      aOpL M (∑ p : Fin n × Fin n, ψ (Matrix.single p.1 p.2 1) • entryF p.1 p.2) from rfl]
    simp only [map_sum, map_smul]
    rfl
  rw [e, map_sum]
  conv_lhs => rw [eq_sum_single (piT M f), map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  simp [piT]

omit [CharP K 2] in
/-- `aOp φ M ∘ a = aOp (φ ∘ a) M` for `a` commuting with the transpose. -/
theorem aOp_mul {a : Module.End K (Matrix (Fin n) (Fin n) K)} (ha : a ∈ sqC K n)
    (φ : Module.Dual K (Matrix (Fin n) (Fin n) K)) (M : Matrix (Fin n) (Fin n) K) :
    aOp φ M * a = aOp (φ ∘ₗ a) M := by
  ext1 X
  simp only [mul_apply_eq_comp, aOp_apply, LinearMap.comp_apply, (mem_sqC.1 ha) X]

omit [CharP K 2] in
/-- **`piT` is `𝒜`-linear**: if `g(b) = f(b a)` for all `b ∈ 𝒜` (`g = a f`), then
`piT M g = a (piT M f)`. -/
theorem piT_equivariant (M : Matrix (Fin n) (Fin n) K) (f g : Module.Dual K (sqC K n))
    {a : Module.End K (Matrix (Fin n) (Fin n) K)} (ha : a ∈ sqC K n)
    (hg : ∀ (b : Module.End K (Matrix (Fin n) (Fin n) K)) (hb : b ∈ sqC K n),
      g ⟨b, hb⟩ = f ⟨b * a, mul_mem_sqC hb ha⟩) :
    piT M g = a (piT M f) := by
  ext i j
  have h := piT_apply_functional M f (entryF i j ∘ₗ a)
  simp only [LinearMap.comp_apply, entryF_apply] at h
  rw [h]
  simp only [piT, Matrix.of_apply]
  rw [hg]
  congr 1
  exact Subtype.ext (aOp_mul ha _ _)

omit [CharP K 2] in
/-- A symmetric functional is `Σ_{i<j} ψ(E_{ij}) (X_{ij} + X_{ji}) + Σ_i ψ(E_{ii}) X_{ii}`. -/
theorem symFunctional_eq (ψ : Module.Dual K (Matrix (Fin n) (Fin n) K)) (hψ : ∀ X, ψ Xᵀ = ψ X) :
    ψ = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        ψ (Matrix.single p.1 p.2 1) • (entryF p.1 p.2 + entryF p.2 p.1) +
      ∑ i : Fin n, ψ (Matrix.single i i 1) • entryF i i := by
  conv_lhs => rw [functional_eq_sum ψ, sum_pairs]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have : ψ (Matrix.single p.2 p.1 1) = ψ (Matrix.single p.1 p.2 1) := by
    rw [← hψ, Matrix.transpose_single]
  simp only [Prod.fst_swap, Prod.snd_swap, this, smul_add]

/-- **The map `D(𝒜) → T/A` for the symmetric matrix `S`** (a representative of the class): the
upper triangular matrix with diagonal entries `f(sOp X_{ii} S)` and entries `f(sOp (X_{ij} + X_{ji}) S)`
above the diagonal. -/
def piS (S : Matrix (Fin n) (Fin n) K) (hS : Sᵀ = S) (f : Module.Dual K (sqC K n)) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if i < j then f ⟨sOp (entryF i j + entryF j i) S, sOp_mem (fun X => by simp [add_comm]) hS⟩
    else if i = j then f ⟨sOp (entryF i i) S, sOp_mem (fun X => by simp) hS⟩ else 0

omit [CharP K 2] in
/-- `ψ(piS S f) = f(sOp ψ S)` for every symmetric functional `ψ`. -/
theorem piS_apply_functional (S : Matrix (Fin n) (Fin n) K) (hS : Sᵀ = S)
    (f : Module.Dual K (sqC K n)) (ψ : Module.Dual K (Matrix (Fin n) (Fin n) K))
    (hψ : ∀ X, ψ Xᵀ = ψ X) :
    ψ (piS S hS f) = f ⟨sOp ψ S, sOp_mem hψ hS⟩ := by
  have e : (⟨sOp ψ S, sOp_mem hψ hS⟩ : sqC K n) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          ψ (Matrix.single p.1 p.2 1) • (⟨sOp (entryF p.1 p.2 + entryF p.2 p.1) S,
            sOp_mem (fun X => by simp [add_comm]) hS⟩ : sqC K n) +
        ∑ i : Fin n, ψ (Matrix.single i i 1) •
          (⟨sOp (entryF i i) S, sOp_mem (fun X => by simp) hS⟩ : sqC K n) := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul]
    rw [show sOp ψ S = sOpL S ψ from rfl]
    conv_lhs => rw [symFunctional_eq ψ hψ]
    rw [map_add, map_sum, map_sum]
    simp only [map_smul]
    rfl
  rw [e, map_add, map_sum, map_sum]
  conv_lhs => rw [eq_sum_single (piS S hS f), map_sum, sum_pairs]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    simp only [map_smul, smul_eq_mul, piS, Matrix.of_apply, Prod.fst_swap, Prod.snd_swap, hlt,
      ite_true, not_lt.2 hlt.le, hlt.ne', ite_false, zero_mul, add_zero]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, smul_eq_mul, piS, Matrix.of_apply, lt_irrefl, ite_false, ite_true]
    ring

omit [CharP K 2] in
/-- `sOp ψ S ∘ a = sOp (ψ ∘ a) S`. -/
theorem sOp_mul (a : Module.End K (Matrix (Fin n) (Fin n) K))
    (ψ : Module.Dual K (Matrix (Fin n) (Fin n) K)) (S : Matrix (Fin n) (Fin n) K) :
    sOp ψ S * a = sOp (ψ ∘ₗ a) S := by
  ext1 X
  simp only [mul_apply_eq_comp, sOp_apply, LinearMap.comp_apply]

/-- A matrix killed by every symmetric functional lies in `A`. -/
theorem mem_altSub_of_sym (Y : Matrix (Fin n) (Fin n) K)
    (hY : ∀ ψ : Module.Dual K (Matrix (Fin n) (Fin n) K), (∀ X, ψ Xᵀ = ψ X) → ψ Y = 0) :
    Y ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
  have hd : ∀ i, Y i i = 0 := fun i => hY (entryF i i) (fun X => by simp)
  have ho : ∀ i j, Y i j + Y j i = 0 := fun i j =>
    hY (entryF i j + entryF j i) (fun X => by simp [add_comm])
  have hs : Yᵀ = Y := by
    ext i j
    have := ho i j
    rw [transpose_apply, ← sub_eq_zero, sub_eq_add_neg, CharTwo.neg_eq, add_comm]
    exact this
  refine ⟨upT Y, ?_⟩
  show upT Y + (upT Y)ᵀ = Y
  conv_rhs => rw [sym_eq_up Y hs]
  have : dgT Y = 0 := by
    ext a b
    simp only [dgT, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with h
    · subst h; exact hd a
    · rfl
  rw [this, add_zero]

/-- **`piS` is `𝒜`-linear modulo `A`**: if `g(b) = f(b a)` for all `b ∈ 𝒜` (`g = a f`), then
`piS S g - a (piS S f) ∈ A`. -/
theorem piS_equivariant (S : Matrix (Fin n) (Fin n) K) (hS : Sᵀ = S) (f g : Module.Dual K (sqC K n))
    {a : Module.End K (Matrix (Fin n) (Fin n) K)} (ha : a ∈ sqC K n)
    (hg : ∀ (b : Module.End K (Matrix (Fin n) (Fin n) K)) (hb : b ∈ sqC K n),
      g ⟨b, hb⟩ = f ⟨b * a, mul_mem_sqC hb ha⟩) :
    piS S hS g - a (piS S hS f) ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
  refine mem_altSub_of_sym _ fun ψ hψ => ?_
  have hψa : ∀ X, (ψ ∘ₗ a) Xᵀ = (ψ ∘ₗ a) X := fun X => by
    simp only [LinearMap.comp_apply, (mem_sqC.1 ha) X, hψ]
  rw [map_sub, piS_apply_functional S hS g ψ hψ, hg]
  have := piS_apply_functional S hS f (ψ ∘ₗ a) hψa
  rw [LinearMap.comp_apply] at this
  rw [this, sub_eq_zero]
  congr 1

/-- **`D(𝒜)` embeds in `T^{n²} ⊕ (T/A)^n`** (`family:cogenerators`, `family:general-linear-symplectic-unitary-tensor-squares`): a functional `f` on
`𝒜 = End_{K[x]}(T)` with `piT E_{kl} f = 0` for all matrix units and `piS E_{kk} f ∈ A` for all
diagonal matrix units is zero, since `𝒜` is spanned by the `aOp` and the `sOp`
(`commutant_decomp`). -/
theorem sqDual_jointKer (f : Module.Dual K (sqC K n))
    (hT : ∀ k l : Fin n, piT (Matrix.single k l 1) f = 0)
    (hS : ∀ k : Fin n, piS (Matrix.single k k 1) (Matrix.transpose_single k k (1 : K)) f ∈
      (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) :
    f = 0 := by
  -- `f` vanishes on every `aOp X_{ij} M`
  have haOp : ∀ (i j : Fin n) (M : Matrix (Fin n) (Fin n) K),
      f ⟨aOp (entryF i j) M, aOp_mem _ _⟩ = 0 := by
    intro i j M
    have e : (⟨aOp (entryF i j) M, aOp_mem _ _⟩ : sqC K n) = ∑ q : Fin n × Fin n,
        M q.1 q.2 • (⟨aOp (entryF i j) (Matrix.single q.1 q.2 1), aOp_mem _ _⟩ : sqC K n) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      ext1 X
      conv_lhs => rw [aOp_apply, eq_sum_single M]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, aOp_apply, Finset.smul_sum,
        Matrix.transpose_sum, Matrix.transpose_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [smul_add, smul_comm (M q.1 q.2)]
    rw [e, map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [map_smul]
    have := congrFun (congrFun (hT q.1 q.2) i) j
    simp only [piT, Matrix.of_apply, Matrix.zero_apply] at this
    rw [this, smul_zero]
  -- `f` vanishes on every `sOp X_{ii} D` with `D` diagonal
  have hsOp : ∀ (i : Fin n) (D : Matrix (Fin n) (Fin n) K) (hD : (dgT D)ᵀ = dgT D),
      f ⟨sOp (entryF i i) (dgT D), sOp_mem (fun X => by simp) hD⟩ = 0 := by
    intro i D hD
    have e : (⟨sOp (entryF i i) (dgT D), sOp_mem (fun X => by simp) hD⟩ : sqC K n) =
        ∑ k : Fin n, D k k • (⟨sOp (entryF i i) (Matrix.single k k 1),
          sOp_mem (fun X => by simp) (Matrix.transpose_single k k 1)⟩ : sqC K n) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      ext1 X
      simp only [sOp_apply, LinearMap.sum_apply, LinearMap.smul_apply, entryF_apply]
      have hdg : dgT D = ∑ k : Fin n, D k k • Matrix.single k k (1 : K) := by
        ext a b
        simp only [dgT, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
          smul_eq_mul]
        split_ifs with h
        · subst h
          rw [Finset.sum_eq_single a]
          · simp
          · intro k _ hk; simp [hk]
          · simp
        · refine (Finset.sum_eq_zero fun k _ => ?_).symm
          split_ifs with h'
          · exact absurd (h'.1.symm.trans h'.2) h
          · simp
      rw [hdg, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    rw [e, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul]
    obtain ⟨Z, hZ⟩ := hS k
    have h1 : (piS (Matrix.single k k 1) (Matrix.transpose_single k k (1 : K)) f) i i = 0 := by
      rw [← hZ]
      show Z i i + Zᵀ i i = 0
      rw [transpose_apply]
      exact CharTwo.add_self_eq_zero _
    have h2 : (piS (Matrix.single k k 1) (Matrix.transpose_single k k (1 : K)) f) i i =
        f ⟨sOp (entryF i i) (Matrix.single k k 1),
          sOp_mem (fun X => by simp) (Matrix.transpose_single k k 1)⟩ := by
      simp only [piS, Matrix.of_apply, lt_irrefl, ite_false, ite_true]
    rw [← h2, h1, smul_zero]
  ext ⟨b, hb⟩
  rw [LinearMap.zero_apply]
  have hdec := commutant_decomp b (mem_sqC.1 hb)
  have e : (⟨b, hb⟩ : sqC K n) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          (⟨aOp (entryF p.1 p.2) (b (Matrix.single p.1 p.2 1)), aOp_mem _ _⟩ : sqC K n) +
        ∑ i : Fin n, (⟨aOp (entryF i i) (upT (b (Matrix.single i i 1))), aOp_mem _ _⟩ : sqC K n) +
        ∑ i : Fin n, (⟨sOp (entryF i i) (dgT (b (Matrix.single i i 1))),
          sOp_mem (fun X => by simp) (dgT_transpose _)⟩ : sqC K n) := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_sum]
    exact hdec
  rw [e, map_add, map_add, map_sum, map_sum, map_sum]
  rw [Finset.sum_eq_zero fun p _ => haOp _ _ _, Finset.sum_eq_zero fun i _ => haOp _ _ _,
    Finset.sum_eq_zero fun i _ => hsOp _ _ (dgT_transpose _), add_zero, add_zero]

end GroupIso.W15Cogen
