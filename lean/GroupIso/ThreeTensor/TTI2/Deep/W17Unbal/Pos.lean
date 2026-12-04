import GroupIso.ThreeTensor.TTI2.Deep.G6.JInv

/-!
# The unbalanced one-pair pattern: contractions at the unpaired position

Supporting definitions for `W16Pair.unbalanced_alt` (`tensor:g7-unbalanced-pairing`, `tensor:paired-pair-larger-unpaired-argument`). With `{i, j, l} = {0, 1, 2}`, `j = othJ i < l = othL i` (`W9Deep.othJ`,
`W9Deep.othL`), the paired arguments are `X = A_j`, `Y = A_l` and the unpaired one is
`C = V_i = A_i^*` (`tensor:paired-pair-larger-unpaired-argument`: "By reorienting the trilinear map, write the tensor space
as `Z ≅ Hom(X ⊗ Y, C ⊗ M)`"; in the recursion `M = F_p`, `tensor:writing-pairing-maps-coordinates`). In the coordinates
`W4Deep.eG` of `Z = V_0 ⊗ V_1 ⊗ V_2`:

* `triE d i`: the coordinates `(s, r, c)` of `V_j × V_i × V_l` as triples of indices of `Z`;
* `prod3`: the product of the entries of three matrices along `triE`;
* `con d i v T`: the contraction `y ↦ T(v, y)` of `T ∈ Z` at `v ∈ X`, as a `d_i × d_l` matrix
  (the curried map `X × Y → C` of `tensor:paired-pair-larger-unpaired-argument`); `con_cov`: it is covariant
  (`con_{h v}(ρ_h T) = ρ_i(h) con_v(T) ρ_l(h)^T`);
* `insI d i a η`: the insertion `κ_i(e_a ⊗ η)` of `tensor:pairing-submodule` (`W10Deep.ins0`, `ins1`,
  `ins2` at the three positions, `insI_eq0` etc.); `con_insI`: its contractions are the values
  `e_a · η(v, -)` (`tensor:paired-pair-larger-unpaired-argument`: `κ(u)(v, w) = u(Q(v, w))`);
* `qrow d i η v`: the functional `y ↦ η(v, y)` on `Y` of a pairing `η ∈ V_j ⊗ V_l`;
  `qrow_kron`: its covariance;
* `eq_of_con`: a tensor is determined by its contractions.

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Unbal

open Matrix
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.W4Deep (Tri eG eG_val eG_apply mulVec_root)
open GroupIso.W9Deep (othJ othL)

/-! ### The positions -/

theorem othJ_lt (i : ℕ) : othJ i < 3 := by unfold othJ; split_ifs <;> omega
theorem othL_lt (i : ℕ) : othL i < 3 := by unfold othL; split_ifs <;> omega

theorem othJ_ne (i : ℕ) : othJ i ≠ i := by
  unfold othJ; split_ifs <;> omega

theorem othL_ne (i : ℕ) : othL i ≠ i := by
  unfold othL; split_ifs <;> omega

theorem othJ_ne_othL (i : ℕ) : othJ i ≠ othL i := by
  unfold othJ othL; split_ifs <;> omega

/-- The other position of `k ≠ i, othJ i` is `othL i`. -/
theorem eq_othL {i k : ℕ} (hi : i < 3) (hk : k < 3) (h1 : k ≠ i) (h2 : k ≠ othJ i) :
    k = othL i := by
  unfold othJ at h2; unfold othL; split_ifs at h2 ⊢ <;> omega

variable (d : ℕ → ℕ)

/-- The value at the position `k` of the triple with `s` at `othJ i`, `r` at `i`, `c` at
`othL i`. -/
def pv (i s r c k : ℕ) : ℕ := if k = i then r else if k = othJ i then s else c

variable {d}

theorem pv_lt {i : ℕ} (hi : i < 3) {k : ℕ} (hk : k < 3) (s : Fin (d (othJ i))) (r : Fin (d i))
    (c : Fin (d (othL i))) : pv i s r c k < d k := by
  unfold pv
  split_ifs with h1 h2
  · subst h1; exact r.2
  · subst h2; exact s.2
  · rw [eq_othL hi hk h1 h2]; exact c.2

variable (d)

/-- **The coordinates `(s, r, c)` of `V_j × V_i × V_l` as a triple of indices of `Z`.** -/
def triOf {i : ℕ} (hi : i < 3) (s : Fin (d (othJ i))) (r : Fin (d i)) (c : Fin (d (othL i))) :
    Tri d :=
  (⟨pv i s r c 0, pv_lt hi (by norm_num) s r c⟩, ⟨pv i s r c 1, pv_lt hi (by norm_num) s r c⟩,
    ⟨pv i s r c 2, pv_lt hi (by norm_num) s r c⟩)

/-- The entry at the position `k < 3` of a triple, as a natural number. -/
def tk (t : Tri d) (k : ℕ) : ℕ := if k = 0 then t.1 else if k = 1 then t.2.1 else t.2.2

variable {d}

theorem tk_triOf {i : ℕ} (hi : i < 3) (s : Fin (d (othJ i))) (r : Fin (d i))
    (c : Fin (d (othL i))) {k : ℕ} (hk : k < 3) : tk d (triOf d hi s r c) k = pv i s r c k := by
  unfold tk triOf
  split_ifs with h0 h1
  · subst h0; rfl
  · subst h1; rfl
  · have : k = 2 := by omega
    subst this; rfl

theorem pv_i {i : ℕ} (s r c : ℕ) : pv i s r c i = r := by simp [pv]

theorem pv_j {i : ℕ} (s r c : ℕ) : pv i s r c (othJ i) = s := by
  simp [pv, othJ_ne i]

theorem pv_l {i : ℕ} (s r c : ℕ) : pv i s r c (othL i) = c := by
  simp [pv, othL_ne i, (othJ_ne_othL i).symm]

theorem triOf_injective {i : ℕ} (hi : i < 3) :
    Function.Injective (fun x : Fin (d (othJ i)) × Fin (d i) × Fin (d (othL i)) =>
      triOf d hi x.1 x.2.1 x.2.2) := by
  rintro ⟨s, r, c⟩ ⟨s', r', c'⟩ h
  simp only at h
  have e : ∀ k < 3, pv i s r c k = pv i s' r' c' k := fun k hk => by
    rw [← tk_triOf hi s r c hk, ← tk_triOf hi s' r' c' hk, h]
  have hr := e i hi
  have hs := e (othJ i) (othJ_lt i)
  have hc := e (othL i) (othL_lt i)
  rw [pv_i, pv_i] at hr
  rw [pv_j, pv_j] at hs
  rw [pv_l, pv_l] at hc
  exact Prod.ext (Fin.ext hs) (Prod.ext (Fin.ext hr) (Fin.ext hc))

theorem card_tri3 {i : ℕ} (hi : i < 3) : d (othJ i) * (d i * d (othL i)) = d 0 * (d 1 * d 2) := by
  interval_cases i
  · show d 1 * (d 0 * d 2) = _; ring
  · show d 0 * (d 1 * d 2) = _; ring
  · show d 0 * (d 2 * d 1) = _; ring

variable (d)

/-- **The coordinates `(s, r, c)` of `V_j × V_i × V_l` as triples of indices of `Z`**, as an
equivalence. -/
noncomputable def triE {i : ℕ} (hi : i < 3) :
    Fin (d (othJ i)) × Fin (d i) × Fin (d (othL i)) ≃ Tri d :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨triOf_injective hi, by simp [Fintype.card_prod, card_tri3 hi]⟩)

variable {d}

@[simp] theorem triE_apply {i : ℕ} (hi : i < 3) (x : Fin (d (othJ i)) × Fin (d i) × Fin (d (othL i))) :
    triE d hi x = triOf d hi x.1 x.2.1 x.2.2 := rfl

/-! ### Products of matrix entries along the coordinates -/

section Prod

variable {K : Type*} [CommRing K]

theorem triOf_0 (hi : 0 < 3) (s : Fin (d (othJ 0))) (r : Fin (d 0)) (c : Fin (d (othL 0))) :
    triOf d hi s r c = (r, s, c) := rfl

theorem triOf_1 (hi : 1 < 3) (s : Fin (d (othJ 1))) (r : Fin (d 1)) (c : Fin (d (othL 1))) :
    triOf d hi s r c = (s, r, c) := rfl

theorem triOf_2 (hi : 2 < 3) (s : Fin (d (othJ 2))) (r : Fin (d 2)) (c : Fin (d (othL 2))) :
    triOf d hi s r c = (s, c, r) := rfl

/-- **The product of the entries of three matrices along `triOf`.** -/
theorem prod3 {i : ℕ} (hi : i < 3) (M : (k : ℕ) → Matrix (Fin (d k)) (Fin (d k)) K)
    (s s' : Fin (d (othJ i))) (r r' : Fin (d i)) (c c' : Fin (d (othL i))) :
    M 0 (triOf d hi s r c).1 (triOf d hi s' r' c').1 *
        (M 1 (triOf d hi s r c).2.1 (triOf d hi s' r' c').2.1 *
          M 2 (triOf d hi s r c).2.2 (triOf d hi s' r' c').2.2) =
      M (othJ i) s s' * M i r r' * M (othL i) c c' := by
  interval_cases i
  · rw [triOf_0, triOf_0]
    show M 0 r r' * (M 1 s s' * M 2 c c') = M 1 s s' * M 0 r r' * M 2 c c'
    ring
  · rw [triOf_1, triOf_1]
    show M 0 s s' * (M 1 r r' * M 2 c c') = M 0 s s' * M 1 r r' * M 2 c c'
    ring
  · rw [triOf_2, triOf_2]
    show M 0 s s' * (M 1 c c' * M 2 r r') = M 0 s s' * M 2 r r' * M 1 c c'
    ring

end Prod

/-! ### Contractions at the unpaired position -/

section Con

variable {K : Type*} [CommRing K] (d)

/-- **The contraction at `v ∈ X = A_j`** of `T ∈ Z`, as a `d_i × d_l` matrix:
`con_v(T)_{r c} = Σ_s v_s T(s, r, c)` (the curried map `X × Y → C`, `tensor:paired-pair-larger-unpaired-argument`). -/
noncomputable def con {i : ℕ} (hi : i < 3) (v : Fin (d (othJ i)) → K)
    (T : Fin (shapeDim d rootShape) → K) : Matrix (Fin (d i)) (Fin (d (othL i))) K :=
  fun r c => ∑ s, v s * T (eG d (triOf d hi s r c))

variable {d}

theorem con_add_left {i : ℕ} (hi : i < 3) (v v' : Fin (d (othJ i)) → K)
    (T : Fin (shapeDim d rootShape) → K) : con d hi (v + v') T = con d hi v T + con d hi v' T := by
  ext r c
  simp [con, add_mul, Finset.sum_add_distrib]

theorem con_smul_left {i : ℕ} (hi : i < 3) (a : K) (v : Fin (d (othJ i)) → K)
    (T : Fin (shapeDim d rootShape) → K) : con d hi (a • v) T = a • con d hi v T := by
  ext r c
  simp [con, Finset.mul_sum, mul_assoc]

theorem con_zero_left {i : ℕ} (hi : i < 3) (T : Fin (shapeDim d rootShape) → K) :
    con d hi 0 T = 0 := by
  ext r c
  simp [con]

theorem con_add_right {i : ℕ} (hi : i < 3) (v : Fin (d (othJ i)) → K)
    (T T' : Fin (shapeDim d rootShape) → K) : con d hi v (T + T') = con d hi v T + con d hi v T' := by
  ext r c
  simp [con, mul_add, Finset.sum_add_distrib]

theorem con_smul_right {i : ℕ} (hi : i < 3) (a : K) (v : Fin (d (othJ i)) → K)
    (T : Fin (shapeDim d rootShape) → K) : con d hi v (a • T) = a • con d hi v T := by
  ext r c
  simp only [con, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem con_sum_right {i : ℕ} (hi : i < 3) (v : Fin (d (othJ i)) → K) {ι : Type*}
    (S : Finset ι) (T : ι → Fin (shapeDim d rootShape) → K) :
    con d hi v (∑ t ∈ S, T t) = ∑ t ∈ S, con d hi v (T t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext r c
    simp [con]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, con_add_right, ih]

/-- The contraction at a unit vector is a slice of the tensor. -/
theorem con_single {i : ℕ} (hi : i < 3) (s : Fin (d (othJ i))) (T : Fin (shapeDim d rootShape) → K)
    (r : Fin (d i)) (c : Fin (d (othL i))) :
    con d hi (Pi.single s 1) T r c = T (eG d (triOf d hi s r c)) := by
  simp only [con, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **A tensor is determined by its contractions.** -/
theorem eq_of_con {i : ℕ} (hi : i < 3) {T T' : Fin (shapeDim d rootShape) → K}
    (h : ∀ v, con d hi v T = con d hi v T') : T = T' := by
  funext z
  obtain ⟨t, rfl⟩ := (eG d).surjective z
  obtain ⟨⟨s, r, c⟩, rfl⟩ := (triE d hi).surjective t
  have := congrFun (congrFun (h (Pi.single s 1)) r) c
  rwa [con_single, con_single] at this

/-- **Contraction is covariant** (`tensor:ordinary-contraction`, at the unpaired position): with `M_k`
the matrices of `h` on `V_k` and `(M_j^{-1})^T` its matrix on `X = A_j = V_j^*`,
`con_{(M_j^{-1})^T v}(M T) = M_i con_v(T) M_l^T`. -/
theorem con_cov (p : ℕ) {i : ℕ} (hi : i < 3) (M : (k : ℕ) → Matrix (Fin (d k)) (Fin (d k)) K)
    (hM : (M (othJ i))⁻¹ * M (othJ i) = 1) (v : Fin (d (othJ i)) → K)
    (T : Fin (shapeDim d rootShape) → K) :
    con d hi ((M (othJ i))⁻¹ᵀ *ᵥ v) (shapeMat p d M rootShape *ᵥ T) =
      M i * con d hi v T * (M (othL i))ᵀ := by
  ext r c
  have e : (M (othJ i))ᵀ *ᵥ ((M (othJ i))⁻¹ᵀ *ᵥ v) = v := by
    rw [mulVec_mulVec, ← transpose_mul, hM, transpose_one, one_mulVec]
  have key : ∀ s' : Fin (d (othJ i)), ∑ s, ((M (othJ i))⁻¹ᵀ *ᵥ v) s * M (othJ i) s s' = v s' := by
    intro s'
    have := congrFun e s'
    simp only [mulVec, dotProduct, transpose_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have lhs : con d hi ((M (othJ i))⁻¹ᵀ *ᵥ v) (shapeMat p d M rootShape *ᵥ T) r c =
      ∑ x : Fin (d (othJ i)) × Fin (d i) × Fin (d (othL i)),
        v x.1 * (M i r x.2.1 * M (othL i) c x.2.2) * T (eG d (triE d hi x)) := by
    simp only [con, mulVec_root]
    simp only [← (triE d hi).sum_comp (fun t => M 0 _ t.1 * (M 1 _ t.2.1 * M 2 _ t.2.2) *
      T (eG d t)), triE_apply, prod3, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← key x.1, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [lhs]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, con, Finset.sum_mul, Finset.mul_sum,
    Fintype.sum_prod_type, triE_apply]
  calc _ = ∑ a : Fin (d (othJ i)), ∑ b' : Fin (d i), ∑ c' : Fin (d (othL i)),
        M i r b' * (v a * T (eG d (triOf d hi a b' c'))) * M (othL i) c c' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun c' _ => by ring
    _ = ∑ b' : Fin (d i), ∑ a : Fin (d (othJ i)), ∑ c' : Fin (d (othL i)),
        M i r b' * (v a * T (eG d (triOf d hi a b' c'))) * M (othL i) c c' := Finset.sum_comm
    _ = ∑ b' : Fin (d i), ∑ c' : Fin (d (othL i)), ∑ a : Fin (d (othJ i)),
        M i r b' * (v a * T (eG d (triOf d hi a b' c'))) * M (othL i) c c' :=
        Finset.sum_congr rfl fun b' _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-! ### Insertions and pairing functionals -/

variable (d)

/-- **The insertion `κ_i(e_a ⊗ η)`** of `e_a ∈ V_i` and `η ∈ V_j ⊗ V_l` (coordinates
`a_j d_l + a_l`) in `Z` (Definition `tensor:pairing-submodule`). -/
noncomputable def insI {i : ℕ} (hi : i < 3) (a : Fin (d i)) (η : Fin (d (othJ i) * d (othL i)) → K) :
    Fin (shapeDim d rootShape) → K :=
  fun z => if ((triE d hi).symm ((eG d).symm z)).2.1 = a then
    η (finProdFinEquiv (((triE d hi).symm ((eG d).symm z)).1,
      ((triE d hi).symm ((eG d).symm z)).2.2)) else 0

/-- **The pairing functional** `y ↦ η(v, y)` on `Y = A_l` of `η ∈ V_j ⊗ V_l` at `v ∈ X = A_j`. -/
noncomputable def qrow {i : ℕ} (η : Fin (d (othJ i) * d (othL i)) → K) (v : Fin (d (othJ i)) → K) :
    Fin (d (othL i)) → K :=
  fun c => ∑ s, v s * η (finProdFinEquiv (s, c))

variable {d}

theorem insI_triOf {i : ℕ} (hi : i < 3) (a : Fin (d i)) (η : Fin (d (othJ i) * d (othL i)) → K)
    (s : Fin (d (othJ i))) (r : Fin (d i)) (c : Fin (d (othL i))) :
    insI d hi a η (eG d (triOf d hi s r c)) = if r = a then η (finProdFinEquiv (s, c)) else 0 := by
  have e : (triE d hi).symm ((eG d).symm (eG d (triOf d hi s r c))) = (s, r, c) := by
    rw [Equiv.symm_apply_apply, ← triE_apply hi (s, r, c), Equiv.symm_apply_apply]
  simp only [insI, e]

/-- **The contractions of an insertion** (`tensor:paired-pair-larger-unpaired-argument`: `κ(u)(v, w) = u(Q(v, w))`):
`con_v(κ_i(e_a ⊗ η)) = e_a · η(v, -)`. -/
theorem con_insI {i : ℕ} (hi : i < 3) (v : Fin (d (othJ i)) → K) (a : Fin (d i))
    (η : Fin (d (othJ i) * d (othL i)) → K) (r : Fin (d i)) (c : Fin (d (othL i))) :
    con d hi v (insI d hi a η) r c = if r = a then qrow d η v c else 0 := by
  simp only [con, insI_triOf, qrow]
  split_ifs <;> simp

theorem qrow_add_left {i : ℕ} (η : Fin (d (othJ i) * d (othL i)) → K) (v v' : Fin (d (othJ i)) → K) :
    qrow d η (v + v') = qrow d η v + qrow d η v' := by
  funext c
  simp [qrow, add_mul, Finset.sum_add_distrib]

theorem qrow_smul_left {i : ℕ} (η : Fin (d (othJ i) * d (othL i)) → K) (a : K)
    (v : Fin (d (othJ i)) → K) : qrow d η (a • v) = a • qrow d η v := by
  funext c
  simp [qrow, Finset.mul_sum, mul_assoc]

theorem qrow_add_right {i : ℕ} (η η' : Fin (d (othJ i) * d (othL i)) → K) (v : Fin (d (othJ i)) → K) :
    qrow d (η + η') v = qrow d η v + qrow d η' v := by
  funext c
  simp [qrow, mul_add, Finset.sum_add_distrib]

theorem qrow_smul_right {i : ℕ} (η : Fin (d (othJ i) * d (othL i)) → K) (a : K)
    (v : Fin (d (othJ i)) → K) : qrow d (a • η) v = a • qrow d η v := by
  funext c
  simp only [qrow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Covariance of the pairing functionals**: for `A⁻¹ A = 1`,
`(A ⊗ B) η` at `(A^{-1})^T v` is `B · η(v, -)`. -/
theorem qrow_kron {i : ℕ} (A : Matrix (Fin (d (othJ i))) (Fin (d (othJ i))) K)
    (B : Matrix (Fin (d (othL i))) (Fin (d (othL i))) K) (hA : A⁻¹ * A = 1)
    (η : Fin (d (othJ i) * d (othL i)) → K) (v : Fin (d (othJ i)) → K) :
    qrow d (GroupIso.kron A B *ᵥ η) (A⁻¹ᵀ *ᵥ v) = B *ᵥ qrow d η v := by
  have e : Aᵀ *ᵥ (A⁻¹ᵀ *ᵥ v) = v := by
    rw [mulVec_mulVec, ← transpose_mul, hA, transpose_one, one_mulVec]
  have key : ∀ s', ∑ s, (A⁻¹ᵀ *ᵥ v) s * A s s' = v s' := by
    intro s'
    have := congrFun e s'
    simp only [mulVec, dotProduct, transpose_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  funext c
  simp only [qrow, GroupIso.W10Deep.kron_mulVec_apply, Finset.mul_sum]
  rw [show (B *ᵥ qrow d η v) c = ∑ w, ∑ u, B c w * (v u * η (finProdFinEquiv (u, w))) by
    simp only [qrow, mulVec, dotProduct, Finset.mul_sum]]
  calc _ = ∑ u, ∑ s, ∑ w, (A⁻¹ᵀ *ᵥ v) s * A s u * (B c w * η (finProdFinEquiv (u, w))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ u, ∑ w, (∑ s, (A⁻¹ᵀ *ᵥ v) s * A s u) * (B c w * η (finProdFinEquiv (u, w))) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul]
    _ = _ := by
        simp only [key]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => by ring

end Con

/-! ### The insertions at the three positions -/

section Ins

variable {K : Type*} [CommRing K]

theorem insI_eq0 (hi : 0 < 3) (a : Fin (d 0)) (η : Fin (d (othJ 0) * d (othL 0)) → K) :
    insI d hi a η = GroupIso.W10Deep.ins0 d a η := by
  funext z
  obtain ⟨t, rfl⟩ := (eG d).surjective z
  obtain ⟨⟨s, r, c⟩, rfl⟩ := (triE d hi).surjective t
  rw [triE_apply, insI_triOf]
  simp only [GroupIso.W10Deep.ins0]
  rw [Equiv.symm_apply_apply, triOf_0]
  rfl

theorem insI_eq1 (hi : 1 < 3) (a : Fin (d 1)) (η : Fin (d (othJ 1) * d (othL 1)) → K) :
    insI d hi a η = GroupIso.W10Deep.ins1 d a η := by
  funext z
  obtain ⟨t, rfl⟩ := (eG d).surjective z
  obtain ⟨⟨s, r, c⟩, rfl⟩ := (triE d hi).surjective t
  rw [triE_apply, insI_triOf]
  simp only [GroupIso.W10Deep.ins1]
  rw [Equiv.symm_apply_apply, triOf_1]
  rfl

theorem insI_eq2 (hi : 2 < 3) (a : Fin (d 2)) (η : Fin (d (othJ 2) * d (othL 2)) → K) :
    insI d hi a η = GroupIso.W10Deep.ins2 d a η := by
  funext z
  obtain ⟨t, rfl⟩ := (eG d).surjective z
  obtain ⟨⟨s, r, c⟩, rfl⟩ := (triE d hi).surjective t
  rw [triE_apply, insI_triOf]
  simp only [GroupIso.W10Deep.ins2]
  rw [Equiv.symm_apply_apply, triOf_2]
  rfl

end Ins

end GroupIso.W17Unbal
