import GroupIso.Classical.C2BA.SpSquare

/-!
# The symplectic symmetric square in characteristic two: alternating matrices and the Levi

Helpers for the `T/A = Sym² V` part of `GroupIso.Classical.sp_square_h1` (`family:binary-acyclic`), namespace `GroupIso.Classical.P6bC2BA`. The module `T/A` is handled through
cocycles modulo the alternating matrices `altM` (`Xᵀ = X`, zero diagonal; in characteristic `2`
the image of `X ↦ X + Xᵀ`, `mem_altM_iff_exists`).

* `sandwich_mem_altM`, `mem_altM_blocks`: `altM` is invariant under `X ↦ P X Pᵀ`, and its
  membership block by block for `V = E ⊕ E^*`;
* `gl_sym_quot`: `H^1(GL_m(K), Sym²(E)) = 0` and `H^1(GL_m(K), Sym²(E^*)) = 0` from the vanishing
  for the tensor products `E ⊗ E`, `E^{[1]}` (and their duals), i.e. from `hGL` of
  `sp_square_h1`: apply `1 + τ` to land in `E ⊗ E`, and then the diagonal `Γ²/A ≅ E^{[1]}`;
  there are no nonzero invariants (`inv_mat_zero`, `inv_vec_zero`, transvections);
* `levi_quot`: the Levi normalization of a cocycle modulo `altM` for `Sp(J0)` ("Levi `GL(E)`",
  `family:binary-acyclic`); the Levi blocks of `T/A` are `Sym²(E)`, `E ⊗ E^*` and `Sym²(E^*)`.
-/

namespace GroupIso.Classical.P6bC2BA

open GroupIso.Classical GroupIso.Classical.P6Sym Matrix

/-! ## Alternating matrices -/

section Alt

variable {K : Type} [Field K] {ι : Type*}

/-- The alternating matrices `{X : Xᵀ = X, X_ii = 0}`; in characteristic `2` the image of
`X ↦ X + Xᵀ` (`mem_altM_iff_exists`). -/
def altM (K : Type) [Field K] (ι : Type*) : Submodule K (Matrix ι ι K) where
  carrier := {X | Xᵀ = X ∧ ∀ i, X i i = 0}
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    exact ⟨by rw [Matrix.transpose_add, hX, hY], fun i => by simp [hX', hY']⟩
  zero_mem' := ⟨Matrix.transpose_zero, fun _ => rfl⟩
  smul_mem' := by
    rintro c X ⟨hX, hX'⟩
    exact ⟨by rw [Matrix.transpose_smul, hX], fun i => by simp [hX']⟩

theorem mem_altM {X : Matrix ι ι K} : X ∈ altM K ι ↔ Xᵀ = X ∧ ∀ i, X i i = 0 := Iff.rfl

variable [CharP K 2]

/-- `X + Xᵀ` is alternating in characteristic `2`. -/
theorem add_transpose_mem_altM (X : Matrix ι ι K) : X + Xᵀ ∈ altM K ι :=
  ⟨by rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm],
    fun i => by simp [Matrix.transpose_apply, CharTwo.add_self_eq_zero]⟩

/-- `1 + τ` kills the alternating matrices. -/
theorem add_transpose_eq_zero {X : Matrix ι ι K} (hX : X ∈ altM K ι) : X + Xᵀ = 0 := by
  rw [hX.1]
  ext i j
  exact CharTwo.add_self_eq_zero _

/-- In characteristic `2`, `x + y = 0` means `x = y`. -/
theorem eq_of_add_eq_zero₂ {M : Type*} [AddCommGroup M] [Module K M] {x y : M} (h : x + y = 0) :
    x = y := by
  have h2 : y + y = 0 := by rw [← two_smul K y, CharTwo.two_eq_zero, zero_smul]
  calc x = x + y - y := by abel
    _ = -y := by rw [h, zero_sub]
    _ = y := by rw [neg_eq_iff_add_eq_zero, h2]

/-- In characteristic `2`, `-x = x`. -/
theorem neg_eq₂ {M : Type*} [AddCommGroup M] [Module K M] (x : M) : -x = x :=
  (eq_of_add_eq_zero₂ (K := K) (neg_add_cancel x)).trans rfl

/-- `altM` is invariant under `X ↦ P X Pᵀ` (characteristic `2`): the off-diagonal terms of
`(P X Pᵀ)_ii` cancel in pairs. -/
theorem sandwich_mem_altM {ι' : Type*} [Fintype ι] (P : Matrix ι' ι K) {X : Matrix ι ι K}
    (hX : X ∈ altM K ι) : P * X * Pᵀ ∈ altM K ι' := by
  classical
  refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX.1,
    Matrix.mul_assoc], fun i => ?_⟩
  have e : (P * X * Pᵀ) i i = ∑ q : ι × ι, P i q.1 * X q.1 q.2 * P i q.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [e]
  refine Finset.sum_ninvolution Prod.swap (fun q => ?_) (fun q hq hs => hq ?_)
    (fun q => Finset.mem_univ _) (fun q => Prod.swap_swap q)
  · have hs : X q.2 q.1 = X q.1 q.2 := by rw [← Matrix.transpose_apply X q.1 q.2, hX.1]
    simp only [Prod.fst_swap, Prod.snd_swap, hs]
    rw [show P i q.2 * X q.1 q.2 * P i q.1 = P i q.1 * X q.1 q.2 * P i q.2 by ring]
    exact CharTwo.add_self_eq_zero _
  · obtain ⟨a, b⟩ := q
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    simp [hX.2]

/-- In characteristic `2` the alternating matrices are the image of `1 + τ`. -/
theorem mem_altM_iff_exists {n : ℕ} (X : Matrix (Fin n) (Fin n) K) :
    X ∈ altM K (Fin n) ↔ ∃ Z, Z + Zᵀ = X := by
  constructor
  · rintro ⟨hX, hd⟩
    refine ⟨Matrix.of fun i j => if i < j then X i j else 0, ?_⟩
    ext i j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [hd]
    · have hji : X j i = X i j := by rw [← Matrix.transpose_apply X i j, hX]
      simp [h, not_lt_of_gt h, hji]
  · rintro ⟨Z, rfl⟩
    exact add_transpose_mem_altM Z

/-- `A = im(1 + τ)` (`altSub`) is `altM` in characteristic `2`. -/
theorem mem_altSub_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) K) :
    X ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ↔ X ∈ altM K (Fin n) := by
  rw [mem_altM_iff_exists]
  rfl

/-- `antiSub = {Y - Yᵀ}` is `altM` in characteristic `2`. -/
theorem mem_antiSub_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) K) :
    X ∈ antiSub (F := K) n ↔ X ∈ altM K (Fin n) := by
  constructor
  · intro h
    obtain ⟨hd, ho⟩ := coords_of_mem_antiSub h
    refine ⟨?_, hd⟩
    ext i j
    exact (eq_of_add_eq_zero₂ (K := K) (ho j i)).symm.trans rfl |>.symm
  · intro h
    exact mem_antiSub_of_diag_zero X h.1 h.2

omit [CharP K 2] in
/-- Membership in `altM` block by block, `V = E ⊕ E^*`. -/
theorem mem_altM_blocks {m : ℕ} (X : Matrix (Ix m) (Ix m) K) :
    X ∈ altM K (Ix m) ↔ X.toBlocks₁₁ ∈ altM K (Fin m) ∧ X.toBlocks₂₂ ∈ altM K (Fin m) ∧
      X.toBlocks₂₁ = X.toBlocks₁₂ᵀ := by
  constructor
  · rintro ⟨hX, hd⟩
    have hs : ∀ a b, X b a = X a b := fun a b => by rw [← Matrix.transpose_apply X a b, hX]
    refine ⟨⟨?_, fun i => hd _⟩, ⟨?_, fun i => hd _⟩, ?_⟩ <;> ext i j <;>
      simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, hs]
  · rintro ⟨⟨h1, d1⟩, ⟨h2, d2⟩, h3⟩
    refine ⟨?_, fun i => ?_⟩
    · ext (i | i) (j | j)
      · exact congrFun (congrFun h1 i) j
      · exact congrFun (congrFun h3 j) i
      · exact (congrFun (congrFun h3 i) j).symm
      · exact congrFun (congrFun h2 i) j
    · rcases i with i | i
      · exact d1 i
      · exact d2 i

/-- The diagonal of `L Y Lᵀ` for a symmetric `Y`: `Σ_k L_ik² Y_kk` (characteristic `2`). -/
theorem diag_sandwich_sym {m : ℕ} (L Y : Matrix (Fin m) (Fin m) K) (hY : Yᵀ = Y) (i : Fin m) :
    (L * Y * Lᵀ) i i = ∑ k, L i k ^ 2 * Y k k := by
  have hmem : Y - Matrix.diagonal (fun k => Y k k) ∈ altM K (Fin m) :=
    ⟨by rw [Matrix.transpose_sub, hY, Matrix.diagonal_transpose], fun k => by simp⟩
  have h0 := (sandwich_mem_altM L hmem).2 i
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, sub_eq_zero] at h0
  rw [h0, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

end Alt

/-! ## Transvections in characteristic two -/

section Transv

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

/-- The transvection `e_i ↦ e_i + e_j` is an involution in characteristic `2`. -/
theorem transvection_mul_self {i j : Fin m} (hij : i ≠ j) :
    transvection j i (1 : K) * transvection j i 1 = 1 := by
  rw [transvection_mul_transvection_same j i (Ne.symm hij), CharTwo.add_self_eq_zero,
    transvection_zero]

/-- The transvection `e_i ↦ e_i + e_j` as an element of `GL_m(K)`. -/
def tvGL {i j : Fin m} (hij : i ≠ j) : GL (Fin m) K :=
  ⟨transvection j i 1, transvection j i 1, transvection_mul_self hij, transvection_mul_self hij⟩

omit [CharP K 2] in
theorem transvection_map (i j : Fin m) (f : K →+* K) :
    (transvection j i (1 : K)).map f = transvection j i 1 := by
  ext a b
  simp only [Matrix.map_apply, transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  split_ifs <;> simp

/-- The natural factor action of a transvection is the transvection. -/
theorem twistDualHom_tvGL_false {i j : Fin m} (hij : i ≠ j) (r : ℕ) :
    ((twistDualHom 2 m r false (tvGL (K := K) hij) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      transvection j i 1 := by
  rw [twistDualHom_false_coe]
  exact transvection_map i j _

/-- The dual factor action of a transvection `T` is `(T⁻¹)ᵀ = Tᵀ`, the opposite transvection. -/
theorem twistDualHom_tvGL_true {i j : Fin m} (hij : i ≠ j) (r : ℕ) :
    ((twistDualHom 2 m r true (tvGL (K := K) hij) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      transvection i j 1 := by
  rw [twistDualHom_true_coe]
  change ((transvection j i (1 : K)).map _)ᵀ = _
  rw [transvection_map, transvection, transvection, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_single]

omit [CharP K 2] in
/-- Matrices fixed by all transvection sandwiches vanish (`m ≥ 3`). -/
theorem inv_mat_zero (hm : 3 ≤ m) (Y : Matrix (Fin m) (Fin m) K)
    (h : ∀ i j : Fin m, i ≠ j → transvection j i (1 : K) * Y * (transvection j i 1)ᵀ = Y) :
    Y = 0 := by
  ext i b
  have hcard : ({i, b} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
    refine lt_of_le_of_lt Finset.card_le_two ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  have := congrFun (congrFun (h i j (Ne.symm hj.1)) j) b
  rw [transvection_sandwich_apply] at this
  simp only [↓reduceIte, Ne.symm hj.2, add_zero] at this
  simpa using this

omit [CharP K 2] in
/-- Vectors fixed by all transvections vanish (`m ≥ 2`). -/
theorem inv_vec_zero (hm : 2 ≤ m) (v : Fin m → K)
    (h : ∀ i j : Fin m, i ≠ j → transvection j i (1 : K) *ᵥ v = v) : v = 0 := by
  funext i
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i := by
    by_cases hi : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => hi (by rw [← e])⟩
  have := congrFun (h i j (Ne.symm hj)) j
  rw [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, add_eq_left] at this
  simpa [Matrix.mulVec, dotProduct, Matrix.single_apply] using this

end Transv

/-! ## The Levi `GL(E)` on `T/A` -/

section Levi

variable {K : Type} [Field K] [Fintype K] [CharP K 2] (m : ℕ)

omit [Fintype K] in
/-- `H^1(GL_m(K), E_d^{[r]}) = 0` from `hGL` (a tensor product of length one), in the basis
`tensorVec1`. -/
theorem gl_vec_h1₂ (hGL : ∀ c : Component, 1 ≤ c.length → c.length ≤ 2 →
      H1Zero (glTensorRep (K := K) (F := K) 2 m [c])) (r : ℕ) (d : Bool) :
    H1Zero (matRep (twistDualHom (K := K) 2 m r d)) := by
  have h := hGL [⟨0, d, r⟩] (by simp) (by simp)
  refine GroupIso.Classical.h1Zero_of_addEquiv _ _ (tensorVec1 m) (fun g v => ?_) h
  rw [matRep_apply, tensorVec1_mulVec]
  change _ = blockSum (kron (factorMat 2 (fun _ => m) (fun _ => glToF (K := K) (F := K) m g)
    ⟨0, d, r⟩) (1 : Matrix (Fin 1) (Fin 1) K)) (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ tensorVec1 m v
  rw [factorMat_glToF]

omit [Fintype K] in
/-- The entries of the twist `E_d^{[1]}` are the squares of those of `E_d`. -/
theorem twistDualHom_one_apply (d : Bool) (A : GL (Fin m) K) (i k : Fin m) :
    ((twistDualHom 2 m 1 d A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i k =
      (((twistDualHom 2 m 0 d A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i k) ^ 2 := by
  cases d
  · rw [twistDualHom_false_coe, twistDualHom_false_coe]
    simp [frobenius_def]
  · rw [twistDualHom_true_coe, twistDualHom_true_coe]
    simp [frobenius_def]

omit [Fintype K] in
/-- **`H^1(GL_m(K), Sym²(E_d)) = 0`** given `hGL` (`d = false`: `E`; `d = true`: `E^*`), for
cocycles modulo `altM`. With `L = E_d`: `X ↦ X + Xᵀ` turns the cocycle into one of `E_d ⊗ E_d`,
a coboundary of some `β₁` by `hGL`; `β₁ + β₁ᵀ` is invariant, hence `0`, and after subtracting
the coboundary of `U` (`β₁ = U + Uᵀ + diag`) the diagonal part is invariant in `E_d^{[1]}`,
hence `0`; then the cocycle is symmetric, its diagonal is a cocycle of `E_d^{[1]}`, a coboundary
of some `w` by `hGL`, and `U + diag(w)` is a primitive modulo `altM`. -/
theorem gl_sym_quot (hm : 3 ≤ m) (hGL : ∀ c : Component, 1 ≤ c.length → c.length ≤ 2 →
      H1Zero (glTensorRep (K := K) (F := K) 2 m [c])) (d : Bool)
    (c : GL (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hc : ∀ A B, c (A * B) - (c A + sideRep (twistDualHom 2 m 0 d) (twistDualHom 2 m 0 d) A (c B))
      ∈ altM K (Fin m)) :
    ∃ β, ∀ A, c A - (sideRep (twistDualHom 2 m 0 d) (twistDualHom 2 m 0 d) A β - β) ∈
      altM K (Fin m) := by
  set L : GL (Fin m) K → Matrix (Fin m) (Fin m) K :=
    fun A => ((twistDualHom 2 m 0 d A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) with hLdef
  set L1 : GL (Fin m) K → Matrix (Fin m) (Fin m) K :=
    fun A => ((twistDualHom 2 m 1 d A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) with hL1def
  have hside : ∀ A X, sideRep (twistDualHom 2 m 0 d) (twistDualHom 2 m 0 d) A X =
      L A * X * (L A)ᵀ := fun _ _ => rfl
  simp only [hside] at hc ⊢
  have hL1 : ∀ A i k, L1 A i k = L A i k ^ 2 := twistDualHom_one_apply m d
  -- the transvections: `L(T)` runs over all transvections, and so does `L1(T)`
  have hinvM : ∀ Y : Matrix (Fin m) (Fin m) K, (∀ A, L A * Y * (L A)ᵀ = Y) → Y = 0 := by
    intro Y hY
    refine inv_mat_zero hm Y fun i j hij => ?_
    cases d
    · have := hY (tvGL hij)
      simp only [hLdef, twistDualHom_tvGL_false] at this
      exact this
    · have := hY (tvGL (Ne.symm hij))
      simp only [hLdef, twistDualHom_tvGL_true] at this
      exact this
  have hinvV : ∀ v : Fin m → K, (∀ A, L1 A *ᵥ v = v) → v = 0 := by
    intro v hv
    refine inv_vec_zero (by omega) v fun i j hij => ?_
    cases d
    · have := hv (tvGL hij)
      simp only [hL1def, twistDualHom_tvGL_false] at this
      exact this
    · have := hv (tvGL (Ne.symm hij))
      simp only [hL1def, twistDualHom_tvGL_true] at this
      exact this
  have hsT : ∀ A X, (L A * X * (L A)ᵀ)ᵀ = L A * Xᵀ * (L A)ᵀ := fun A X => by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  -- Step 1: `c + cᵀ` is a cocycle of `E_d ⊗ E_d`
  set s : GL (Fin m) K → Matrix (Fin m) (Fin m) K := fun A => c A + (c A)ᵀ with hsdef
  have hs : AffCocycle (sideRep (twistDualHom 2 m 0 d) (twistDualHom 2 m 0 d)) s := by
    intro A B
    have h0 := add_transpose_eq_zero (hc A B)
    rw [hside]
    simp only [hsdef]
    rw [← sub_eq_zero, ← h0]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, hsT, Matrix.mul_add, Matrix.add_mul]
    abel
  obtain ⟨β₁, hβ₁⟩ := (h1Zero_iff _).1 (gl_block_h1₂ m hGL 0 0 d d) s hs
  simp only [hside] at hβ₁
  -- Step 2: `β₁` is symmetric
  have hβsym : β₁ᵀ = β₁ := by
    have h0 : β₁ + β₁ᵀ = 0 := hinvM _ fun A => by
      have e1 : s A + (s A)ᵀ = 0 := add_transpose_eq_zero (add_transpose_mem_altM (c A))
      rw [hβ₁ A, Matrix.transpose_sub, hsT] at e1
      rw [Matrix.mul_add, Matrix.add_mul, ← sub_eq_zero, ← e1]
      abel
    exact eq_of_add_eq_zero₂ (K := K) (by rw [add_comm]; exact h0)
  -- Step 3: `β₁ = U + Uᵀ + D`, and the diagonal `D` vanishes
  obtain ⟨U, hU⟩ := (mem_altM_iff_exists _).1 (show β₁ - Matrix.diagonal (fun k => β₁ k k) ∈
    altM K (Fin m) from ⟨by rw [Matrix.transpose_sub, hβsym, Matrix.diagonal_transpose],
      fun k => by simp⟩)
  set D := Matrix.diagonal (fun k => β₁ k k) with hD
  set c' : GL (Fin m) K → Matrix (Fin m) (Fin m) K := fun A => c A - (L A * U * (L A)ᵀ - U)
    with hc'def
  have hc'T : ∀ A, c' A + (c' A)ᵀ = L A * D * (L A)ᵀ - D := fun A => by
    have e := hβ₁ A
    have hβ : β₁ = U + Uᵀ + D := by rw [hU, sub_add_cancel]
    rw [hβ] at e
    simp only [hc'def, Matrix.transpose_sub, hsT]
    rw [show c A - (L A * U * (L A)ᵀ - U) + ((c A)ᵀ - (L A * Uᵀ * (L A)ᵀ - Uᵀ)) =
      s A - (L A * (U + Uᵀ) * (L A)ᵀ - (U + Uᵀ)) by
        simp only [hsdef, Matrix.mul_add, Matrix.add_mul]; abel, e]
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  have hD0 : D = 0 := by
    have hv : (fun k => β₁ k k) = 0 := hinvV _ fun A => by
      funext i
      have e := congrFun (congrFun (hc'T A) i) i
      rw [(add_transpose_mem_altM (c' A)).2 i, Matrix.sub_apply,
        diag_sandwich_sym _ _ (Matrix.diagonal_transpose _) i] at e
      simp only [hD, Matrix.diagonal_apply_eq] at e
      show (L1 A *ᵥ fun k => β₁ k k) i = β₁ i i
      rw [Matrix.mulVec, dotProduct]
      simp only [hL1]
      exact sub_eq_zero.1 e.symm
    rw [hD, hv]
    exact Matrix.diagonal_zero
  have hc'sym : ∀ A, (c' A)ᵀ = c' A := fun A => by
    have := hc'T A
    rw [hD0, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at this
    exact (eq_of_add_eq_zero₂ (K := K) this).symm
  -- Step 4: the diagonal of `c'` is a cocycle of `E_d^{[1]}`
  have hc'coc : ∀ A B, c' (A * B) - (c' A + L A * c' B * (L A)ᵀ) ∈ altM K (Fin m) := by
    intro A B
    have hLm : L (A * B) = L A * L B := by simp only [hLdef, map_mul, Units.val_mul]
    convert hc A B using 1
    simp only [hc'def, hLm, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  set v : GL (Fin m) K → (Fin m → K) := fun A i => c' A i i with hvdef
  have hvcoc : AffCocycle (matRep (twistDualHom (K := K) 2 m 1 d)) v := by
    intro A B
    funext i
    have e := (hc'coc A B).2 i
    rw [Matrix.sub_apply, Matrix.add_apply, sub_eq_zero, diag_sandwich_sym _ _ (hc'sym B)] at e
    show c' (A * B) i i = c' A i i + (L1 A *ᵥ fun k => c' B k k) i
    rw [e, Matrix.mulVec, dotProduct]
    simp only [hL1]
  obtain ⟨w, hw⟩ := (h1Zero_iff _).1 (gl_vec_h1₂ m hGL 1 d) v hvcoc
  -- Step 5: the primitive `U + diag(w)`
  refine ⟨U + Matrix.diagonal w, fun A => ?_⟩
  have e : c A - (L A * (U + Matrix.diagonal w) * (L A)ᵀ - (U + Matrix.diagonal w)) =
      c' A - (L A * Matrix.diagonal w * (L A)ᵀ - Matrix.diagonal w) := by
    simp only [hc'def, Matrix.mul_add, Matrix.add_mul]
    abel
  rw [e]
  refine ⟨?_, fun i => ?_⟩
  · rw [Matrix.transpose_sub, hc'sym, Matrix.transpose_sub, hsT, Matrix.diagonal_transpose]
  · rw [Matrix.sub_apply, Matrix.sub_apply, diag_sandwich_sym _ _ (Matrix.diagonal_transpose _)]
    have := congrFun (hw A) i
    simp only [hvdef, matRep_apply, Pi.sub_apply, Matrix.mulVec, dotProduct] at this
    rw [this]
    simp only [Matrix.diagonal_apply_eq, show ∀ x, ((twistDualHom 2 m 1 d A : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) i x = L A i x ^ 2 from hL1 A i]
    ring

omit [Fintype K] in
/-- **The Levi normalization on `T/A`** (`family:binary-acyclic`): a cocycle of `Sp(J0)` modulo
`altM`, restricted to the Levi `GL(E)`, is a coboundary modulo `altM`. The blocks of `T/A` are
`Sym²(E)`, `E ⊗ E^*` (the coordinate `X₁₂ + X₂₁ᵀ`) and `Sym²(E^*)`; `gl_sym_quot` and
`gl_block_h1₂`. -/
theorem levi_quot (hm : 3 ≤ m) (hGL : ∀ c : Component, 1 ≤ c.length → c.length ≤ 2 →
      H1Zero (glTensorRep (K := K) (F := K) 2 m [c]))
    (c : GL (Fin m) K → Matrix (Ix m) (Ix m) K)
    (hc : ∀ A B, c (A * B) - (c A + pairRep 2 m 0 0 (lev m A) (c B)) ∈ altM K (Ix m)) :
    ∃ β, ∀ A, c A - (pairRep 2 m 0 0 (lev m A) β - β) ∈ altM K (Ix m) := by
  set S : Bool → GL (Fin m) K → Matrix (Fin m) (Fin m) K :=
    fun d A => ((twistDualHom 2 m 0 d A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) with hSdef
  have hlev : ∀ A X, pairRep 2 m 0 0 (lev m A) X =
      fromBlocks (S false A * X.toBlocks₁₁ * (S false A)ᵀ) (S false A * X.toBlocks₁₂ * (S true A)ᵀ)
        (S true A * X.toBlocks₂₁ * (S false A)ᵀ) (S true A * X.toBlocks₂₂ * (S true A)ᵀ) :=
    fun A X => pairRep_lev' 2 m 0 0 A X
  have hblk := fun A B => (mem_altM_blocks _).1 (hc A B)
  simp only [hlev] at hblk
  -- the three Levi blocks
  obtain ⟨β₁₁, h₁₁⟩ := gl_sym_quot m hm hGL false (fun A => (c A).toBlocks₁₁) fun A B => by
    exact (hblk A B).1
  obtain ⟨β₂₂, h₂₂⟩ := gl_sym_quot m hm hGL true (fun A => (c A).toBlocks₂₂) fun A B => by
    exact (hblk A B).2.1
  have hy : AffCocycle (sideRep (twistDualHom (K := K) 2 m 0 false) (twistDualHom 2 m 0 true))
      (fun A => (c A).toBlocks₁₂ + ((c A).toBlocks₂₁)ᵀ) := by
    intro A B
    have e := (hblk A B).2.2
    rw [sideRep_apply]
    change (c (A * B) - (c A + fromBlocks _ _ _ _)).toBlocks₂₁ =
      ((c (A * B) - (c A + fromBlocks _ _ _ _)).toBlocks₁₂)ᵀ at e
    have e21 : (c (A * B)).toBlocks₂₁ - ((c A).toBlocks₂₁ + S true A * (c B).toBlocks₂₁ *
        (S false A)ᵀ) = ((c (A * B)).toBlocks₁₂ - ((c A).toBlocks₁₂ + S false A *
        (c B).toBlocks₁₂ * (S true A)ᵀ))ᵀ := e
    have e' := congrArg Matrix.transpose e21
    rw [Matrix.transpose_transpose] at e'
    rw [← sub_eq_zero]
    have h2 : ((c (A * B)).toBlocks₂₁ - ((c A).toBlocks₂₁ + S true A * (c B).toBlocks₂₁ *
        (S false A)ᵀ))ᵀ + ((c (A * B)).toBlocks₁₂ - ((c A).toBlocks₁₂ + S false A *
        (c B).toBlocks₁₂ * (S true A)ᵀ)) = 0 := by
      rw [e', ← two_smul K, CharTwo.two_eq_zero, zero_smul]
    rw [← h2]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    change _ = _ + ((c (A * B)).toBlocks₁₂ - ((c A).toBlocks₁₂ + S false A * ((c B).toBlocks₁₂ *
      (S true A)ᵀ)))
    abel
  obtain ⟨β₁₂, h₁₂⟩ := (h1Zero_iff _).1 (gl_block_h1₂ m hGL 0 0 false true) _ hy
  refine ⟨fromBlocks β₁₁ β₁₂ 0 β₂₂, fun A => ?_⟩
  rw [mem_altM_blocks, hlev]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  refine ⟨?_, ?_, ?_⟩
  · exact h₁₁ A
  · exact h₂₂ A
  · have e' : S false A * β₁₂ * (S true A)ᵀ - β₁₂ =
        (c A).toBlocks₁₂ + ((c A).toBlocks₂₁)ᵀ := (h₁₂ A).symm
    show (c A).toBlocks₂₁ - (S true A * 0 * (S false A)ᵀ - 0) =
      ((c A).toBlocks₁₂ - (S false A * β₁₂ * (S true A)ᵀ - β₁₂))ᵀ
    rw [e', Matrix.mul_zero, Matrix.zero_mul, sub_zero, sub_zero, sub_add_cancel_left,
      Matrix.transpose_neg, Matrix.transpose_transpose, neg_eq₂ (K := K)]

end Levi

end GroupIso.Classical.P6bC2BA
