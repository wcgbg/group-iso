import GroupIso.Classical.P6bC2Adj.Weights
import GroupIso.Classical.Cocycles
import GroupIso.Classical.OddWhole.UnitaryGen

/-!
# The torus-weight step of `family:unitary-h1-transfer`

A helper for `unitary_h1_conj_invariant` (`family:unitary-h1-transfer`). Let `U = U_n(K/K₀)` (orthonormal
basis) act on `M` and let `L ⊴ U` be `SU_n(K/K₀)`. If every weight of the diagonal torus `T` on `M`
is supported on at most `r` coordinates and `n > r + 3`, then `U` acts trivially on `H^1(L, M)`
(`unitary_h1_conj_invariant_aux`).

The argument follows the paper. `U = L T`, and `L` acts trivially on `H^1(L, M)`
(`conjOp_sub_mem_cob`), so only the coordinate tori `c_i(λ) = diag(1, …, λ, …, 1)` matter. Decompose
a cocycle `d` into simultaneous eigenvectors `d_α` of the coordinate tori (`exists_weight_decomp`;
the torus has order prime to the characteristic). If the character `α` is nontrivial on
`S = T ∩ L`, then `d_α` is a coboundary because `S` acts trivially on `H^1`. Otherwise `α` takes the
same value `α(c_j(λ)) ≠ 1` at every coordinate `j`; but `d_α` is determined by its values on the
coordinate `SU_3` subgroups (`family_unitary_coordinate_generators`), and a nonzero value
`d_α(ℓ)`, `ℓ` supported on a triple `J`, has a weight component whose character agrees with `α` on
the coordinate tori outside `J` and, by the support hypothesis, is trivial outside `J ∪ S`,
`|S| ≤ r`; since `n > r + 3` some coordinate `j` lies outside `J ∪ S`, a contradiction. (The paper
normalizes `d` on `S` first; this is not needed here.)
-/

namespace GroupIso.Classical.P6bC2Adj

open GroupIso GroupIso.Classical Matrix

/-! ## The conjugation action on cochains -/

section Cochains

variable {K G M : Type*} [Field K] [Group G] [AddCommGroup M] [Module K M]
  (ρ : Representation K G M) (L : Subgroup G) [L.Normal]

/-- The conjugation action `g · d = g d(g⁻¹ · g)` on `L`-cochains, as a monoid homomorphism. -/
noncomputable def conjOp : G →* Module.End K (L → M) where
  toFun g :=
    { toFun := conjCochain ρ L g
      map_add' := fun d d' => by funext ℓ; simp [conjCochain]
      map_smul' := fun c d => by funext ℓ; simp [conjCochain] }
  map_one' := by
    ext d ℓ
    show ρ 1 (d _) = d ℓ
    rw [map_one, one_apply_eq_self]
    congr 1
    exact Subtype.ext (by simp)
  map_mul' g h := by
    ext d ℓ
    show ρ (g * h) (d _) = ρ g (ρ h (d _))
    rw [← mul_apply_eq_comp, ← map_mul]
    congr 2
    exact Subtype.ext (by simp [mul_assoc])

theorem conjOp_apply (g : G) (d : L → M) : conjOp ρ L g d = conjCochain ρ L g d := rfl

theorem conjL_mem (g : G) (z : L) : g⁻¹ * (z : G) * g ∈ L := by
  simpa using (inferInstance : L.Normal).conj_mem _ z.2 g⁻¹

theorem conjOp_apply' (g : G) (d : L → M) (z : L) :
    conjOp ρ L g d z = ρ g (d ⟨g⁻¹ * (z : G) * g, conjL_mem L g z⟩) := rfl

/-- The `1`-cocycles of `L`, a subspace. -/
def cocSub : Submodule K (L → M) where
  carrier := {d | AffCocycle (ρ.comp L.subtype) d}
  add_mem' {d d'} hd hd' x y := by
    simp only [Pi.add_apply, map_add, hd x y, hd' x y]; abel
  zero_mem' x y := by simp
  smul_mem' c d hd x y := by simp [hd x y, smul_add]

/-- The `1`-coboundaries of `L`, a subspace. -/
def cobSub : Submodule K (L → M) where
  carrier := {d | AffCoboundary (ρ.comp L.subtype) d}
  add_mem' {d d'} := by
    rintro ⟨b, hb⟩ ⟨b', hb'⟩
    exact ⟨b + b', fun h => by simp only [Pi.add_apply, hb h, hb' h, map_add]; abel⟩
  zero_mem' := ⟨0, fun h => by simp⟩
  smul_mem' c d := by
    rintro ⟨b, hb⟩
    exact ⟨c • b, fun h => by simp [hb h, smul_sub]⟩

/-- Conjugation preserves cocycles. -/
theorem conjOp_mem_coc (g : G) {d : L → M} (hd : d ∈ cocSub ρ L) : conjOp ρ L g d ∈ cocSub ρ L := by
  have hd' : AffCocycle (ρ.comp L.subtype) d := hd
  intro x y
  show conjOp ρ L g d (x * y) = conjOp ρ L g d x + ρ (x : G) (conjOp ρ L g d y)
  rw [conjOp_apply', conjOp_apply', conjOp_apply']
  have e : (⟨g⁻¹ * ((x * y : L) : G) * g, conjL_mem L g (x * y)⟩ : L) =
      ⟨g⁻¹ * (x : G) * g, conjL_mem L g x⟩ * ⟨g⁻¹ * (y : G) * g, conjL_mem L g y⟩ :=
    Subtype.ext (by simp [mul_assoc])
  rw [e, hd', map_add]
  congr 1
  show ρ g (ρ (g⁻¹ * (x : G) * g) _) = ρ (x : G) (ρ g _)
  rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
  congr 2
  group

/-- The inner action of `L` on `H^1(L, M)` is trivial: `s · d - d` is the coboundary of `d(s)`. -/
theorem conjOp_sub_mem_cob (s : L) {d : L → M} (hd : d ∈ cocSub ρ L) :
    conjOp ρ L s d - d ∈ cobSub ρ L := by
  have hd' : AffCocycle (ρ.comp L.subtype) d := hd
  refine ⟨d s, fun ℓ => ?_⟩
  show conjOp ρ L s d ℓ - d ℓ = ρ (ℓ : G) (d s) - d s
  rw [conjOp_apply']
  have e : (⟨(s : G)⁻¹ * (ℓ : G) * s, conjL_mem L s ℓ⟩ : L) = s⁻¹ * (ℓ * s) :=
    Subtype.ext (by simp [mul_assoc])
  have hs : d s + ρ (s : G) (d s⁻¹) = 0 := by
    have := hd' s s⁻¹
    rw [mul_inv_cancel, hd'.map_one] at this
    exact this.symm
  have hss : ∀ v, ρ (s : G) (ρ ((s : G)⁻¹) v) = v := fun v => by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [e, hd' s⁻¹ (ℓ * s), hd' ℓ s, map_add]
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.coe_inv, map_add, hss]
  rw [eq_neg_of_add_eq_zero_right hs]
  abel

omit [L.Normal] in
/-- A cocycle vanishing on a generating set of `L` vanishes. -/
theorem coc_eq_zero_of_closure {d : L → M} (hd : d ∈ cocSub ρ L) (S : Set L)
    (hS : Subgroup.closure S = ⊤) (h0 : ∀ s ∈ S, d s = 0) : d = 0 := by
  have hd' : AffCocycle (ρ.comp L.subtype) d := hd
  let Z : Subgroup L :=
    { carrier := {ℓ | d ℓ = 0}
      mul_mem' := fun {x y} (hx : d x = 0) (hy : d y = 0) => by
        show d (x * y) = 0
        rw [hd' x y, hx, hy, map_zero, add_zero]
      one_mem' := hd'.map_one
      inv_mem' := fun {x} (hx : d x = 0) => by
        show d x⁻¹ = 0
        have := hd' x x⁻¹
        rw [mul_inv_cancel, hd'.map_one, hx, zero_add] at this
        have h2 := congrArg (ρ.comp L.subtype x⁻¹) this
        rw [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
          one_apply_eq_self] at h2
        exact h2.symm }
  have : Subgroup.closure S ≤ Z := (Subgroup.closure_le Z).2 h0
  rw [hS] at this
  funext ℓ
  exact this (Subgroup.mem_top ℓ)

end Cochains

/-! ## Diagonal elements of `U_n(K/K₀)` -/

section Diagonal

variable {K : Type*} [Field K] {n : ℕ} (σ : K ≃+* K)

/-- The diagonal matrix with entries `d k` of norm one, as an element of `U_n(K/K₀)`. -/
noncomputable def diagElt (d : Fin n → K) (hd : ∀ k, σ (d k) * d k = 1) :
    uG σ (1 : Matrix (Fin n) (Fin n) K) :=
  ⟨⟨Matrix.diagonal d, Matrix.diagonal fun k => σ (d k),
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext k
         rw [mul_comm]; exact hd k,
      by rw [Matrix.diagonal_mul_diagonal]; simp [hd]⟩, by
    show ((Matrix.diagonal d).map σ)ᵀ * 1 * Matrix.diagonal d = 1
    rw [Matrix.diagonal_map (map_zero σ), Matrix.diagonal_transpose, Matrix.mul_one,
      Matrix.diagonal_mul_diagonal]
    simp [hd]⟩

theorem diagElt_val (d : Fin n → K) (hd : ∀ k, σ (d k) * d k = 1) :
    (((diagElt σ d hd : uG σ 1) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = Matrix.diagonal d :=
  rfl

theorem diagElt_mul (d d' : Fin n → K) (hd : ∀ k, σ (d k) * d k = 1)
    (hd' : ∀ k, σ (d' k) * d' k = 1) (hdd : ∀ k, σ ((d * d') k) * (d * d') k = 1) :
    diagElt σ d hd * diagElt σ d' hd' = diagElt σ (d * d') hdd :=
  Subtype.ext (Units.ext (by
    simp only [Subgroup.coe_mul, Units.val_mul, diagElt_val]
    exact Matrix.diagonal_mul_diagonal d d'))

theorem diagElt_one (hd : ∀ k : Fin n, σ ((1 : Fin n → K) k) * (1 : Fin n → K) k = 1) :
    diagElt σ (1 : Fin n → K) hd = 1 :=
  Subtype.ext (Units.ext (by rw [diagElt_val]; exact Matrix.diagonal_one))

/-- The norm-one scalars. -/
abbrev NormOne : Type _ := {x : K // x * σ x = 1}

/-- A scalar, made of norm one (`1` if it is not). -/
noncomputable def nrm (x : K) : NormOne σ :=
  open _root_.Classical in if h : x * σ x = 1 then ⟨x, h⟩ else ⟨1, by simp⟩

theorem nrm_val {x : K} (h : x * σ x = 1) : (nrm σ x : K) = x := by
  simp [nrm, h]

theorem update_norm (i : Fin n) (x : NormOne σ) :
    ∀ k, σ (Function.update (1 : Fin n → K) i x.1 k) * Function.update (1 : Fin n → K) i x.1 k = 1 := by
  intro k
  by_cases hk : k = i
  · subst hk; rw [Function.update_self, mul_comm]; exact x.2
  · rw [Function.update_of_ne hk]; simp

/-- The coordinate torus element `c_i(x) = diag(1, …, x, …, 1)`. -/
noncomputable def coordElt (i : Fin n) (x : NormOne σ) : uG σ (1 : Matrix (Fin n) (Fin n) K) :=
  diagElt σ (Function.update 1 i x.1) (update_norm σ i x)

theorem coordElt_val (i : Fin n) (x : NormOne σ) :
    (((coordElt σ i x : uG σ 1) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal (Function.update 1 i x.1) := rfl

theorem coordElt_commute (i j : Fin n) (x y : NormOne σ) :
    Commute (coordElt σ i x) (coordElt σ j y) := by
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, coordElt_val, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  exact mul_comm _ _

theorem coordElt_pow (i : Fin n) (x : NormOne σ) (m : ℕ) :
    ((coordElt σ i x) ^ m : uG σ 1) =
      diagElt σ (Function.update 1 i (x.1 ^ m)) (fun k => by
        by_cases hk : k = i
        · subst hk; rw [Function.update_self, map_pow, ← mul_pow, mul_comm, x.2, one_pow]
        · rw [Function.update_of_ne hk]; simp) := by
  induction m with
  | zero =>
    refine Subtype.ext (Units.ext ?_)
    rw [pow_zero, diagElt_val, pow_zero]
    have : Function.update (1 : Fin n → K) i 1 = 1 := Function.update_eq_self_iff.2 rfl
    rw [this]
    exact Matrix.diagonal_one.symm
  | succ m ih =>
    rw [pow_succ, ih]
    refine Subtype.ext (Units.ext ?_)
    simp only [Subgroup.coe_mul, Units.val_mul, diagElt_val, coordElt_val,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp [pow_succ]
    · simp [Function.update_of_ne hk]

theorem coordElt_pow_card [Fintype K] (i : Fin n) (x : NormOne σ) :
    ((coordElt σ i x) ^ Fintype.card K : uG σ 1) = coordElt σ i x := by
  rw [coordElt_pow]
  unfold coordElt
  congr 2
  rw [FiniteField.pow_card]

theorem coordElt_mul_inv (i : Fin n) (x : NormOne σ) (hinv : ∀ y, σ (σ y) = y) :
    coordElt σ i x * coordElt σ i ⟨σ x.1, by rw [hinv, mul_comm]; exact x.2⟩ = 1 := by
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, coordElt_val, Matrix.diagonal_mul_diagonal,
    OneMemClass.coe_one, Units.val_one]
  rw [← Matrix.diagonal_one]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk; simp [x.2]
  · simp [Function.update_of_ne hk]

theorem det_coordElt (i : Fin n) (x : NormOne σ) :
    Matrix.det (((coordElt σ i x : uG σ 1) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = x.1 := by
  rw [coordElt_val, Matrix.det_diagonal, Finset.prod_eq_single i (fun k _ hk => by
    rw [Function.update_of_ne hk]; rfl) (by simp), Function.update_self]

/-- A coordinate torus element outside the support `J` of `ℓ` commutes with `ℓ`. -/
theorem coordElt_commute_of_support (J : Finset (Fin n)) {j : Fin n} (hj : j ∉ J) (x : NormOne σ)
    (ℓ : uG σ (1 : Matrix (Fin n) (Fin n) K))
    (hℓ : ∀ a b, (a ∉ J ∨ b ∉ J) →
      (((ℓ : uG σ 1) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b = (1 : Matrix (Fin n) (Fin n) K) a b) :
    Commute (coordElt σ j x) ℓ := by
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, coordElt_val]
  ext a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hab : a = b
  · subst hab; rw [mul_comm]
  by_cases ha : a = j
  · subst ha
    rw [hℓ a b (Or.inl hj), Matrix.one_apply_ne hab, mul_zero, zero_mul]
  by_cases hb : b = j
  · subst hb
    rw [hℓ a b (Or.inr hj), Matrix.one_apply_ne hab, mul_zero, zero_mul]
  rw [Function.update_of_ne ha, Function.update_of_ne hb]
  simp

end Diagonal

/-! ## The torus-weight argument -/

section Main

variable {K : Type} [Field K] [Fintype K] {n : ℕ} (σ : K ≃+* K)

omit [Fintype K] in
/-- On a common eigenvector `w` of the coordinate tori (`c_k(x) w = β(k, x) w`), a diagonal element
`diag(d)` with `d_k = 1` off `s` acts by `∏_{k ∈ s} β(k, d_k)`. -/
theorem rep_diagElt {M : Type} [AddCommGroup M] [Module K M]
    (ρ : Representation K (uG σ (1 : Matrix (Fin n) (Fin n) K)) M) (β : Fin n × NormOne σ → K)
    (w : M) (hw : ∀ k x, ρ (coordElt σ k x) w = β (k, x) • w) :
    ∀ (s : Finset (Fin n)) (d : Fin n → K) (hd : ∀ k, σ (d k) * d k = 1), (∀ k ∉ s, d k = 1) →
      ρ (diagElt σ d hd) w = (∏ k ∈ s, β (k, nrm σ (d k))) • w := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro d hd h1
    have : d = 1 := funext fun k => h1 k (Finset.notMem_empty k)
    subst this
    rw [diagElt_one, map_one, one_apply_eq_self, Finset.prod_empty, one_smul]
  | insert a s has ih =>
    intro d hd h1
    have hd' : ∀ k, σ (Function.update d a 1 k) * Function.update d a 1 k = 1 := fun k => by
      by_cases hk : k = a
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact hd k
    have h1' : ∀ k ∉ s, Function.update d a 1 k = 1 := fun k hk => by
      by_cases hka : k = a
      · subst hka; simp
      · rw [Function.update_of_ne hka]; exact h1 k (by simp [hka, hk])
    have hna : d a * σ (d a) = 1 := by rw [mul_comm]; exact hd a
    have e : diagElt σ d hd = coordElt σ a (nrm σ (d a)) * diagElt σ (Function.update d a 1) hd' := by
      refine Subtype.ext (Units.ext ?_)
      simp only [Subgroup.coe_mul, Units.val_mul, diagElt_val, coordElt_val,
        Matrix.diagonal_mul_diagonal, nrm_val σ hna]
      congr 1
      funext k
      by_cases hk : k = a
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    rw [e, map_mul, mul_apply_eq_comp, ih _ hd' h1', map_smul, hw, smul_smul,
      Finset.prod_insert has, mul_comm]
    congr 2
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (by rintro rfl; exact has hk)]

/-- **The torus-weight step** (`family:unitary-h1-transfer`), for `L = SU_n(K/K₀)` inside `U = U_n(K/K₀)`
(any finite field). Proved. -/
theorem unitary_h1_conj_invariant_aux
    (hσ : (ClForm.unitary σ (1 : Matrix (Fin n) (Fin n) K)).Valid)
    (L : Subgroup (uG σ (1 : Matrix (Fin n) (Fin n) K))) [L.Normal]
    (hL : ∀ u : uG σ (1 : Matrix (Fin n) (Fin n) K), u ∈ L ↔ (u : GL (Fin n) K) ∈ suG σ (1 : Matrix (Fin n) (Fin n) K))
    {M : Type} [AddCommGroup M] [Module K M]
    (ρ : Representation K (uG σ (1 : Matrix (Fin n) (Fin n) K)) M) (r : ℕ)
    (hwt : ∀ (v : M) (χ : uG σ (1 : Matrix (Fin n) (Fin n) K) → K), v ≠ 0 →
      (∀ t : uG σ (1 : Matrix (Fin n) (Fin n) K), (∀ i j, i ≠ j →
        ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0) → ρ t v = χ t • v) →
      ∃ S : Finset (Fin n), S.card ≤ r ∧ ∀ t : uG σ (1 : Matrix (Fin n) (Fin n) K),
        (∀ i j, i ≠ j → ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0) →
        (∀ i ∈ S, ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i i = 1) → χ t = 1)
    (hn : r + 3 < n) :
    ∀ d : L → M, AffCocycle (ρ.comp L.subtype) d →
      ∀ g : uG σ (1 : Matrix (Fin n) (Fin n) K),
        AffCoboundary (ρ.comp L.subtype) (fun ℓ => conjCochain ρ L g d ℓ - d ℓ) := by
  classical
  have hinv := hσ.2.1
  have hn3 : 3 ≤ n := by omega
  let i0 : Fin n := ⟨0, by omega⟩
  -- membership in `L` by the determinant
  have hmemL : ∀ u : uG σ (1 : Matrix (Fin n) (Fin n) K),
      Matrix.det ((u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 → u ∈ L := fun u h =>
    (hL u).2 ⟨u.2, MonoidHom.mem_ker.2
      (Units.ext (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact h))⟩
  -- the commuting families of coordinate tori
  let τM : Fin n × NormOne σ → Module.End K M := fun q => ρ (coordElt σ q.1 q.2)
  have hτM_comm : ∀ q q', Commute (τM q) (τM q') := fun q q' =>
    (coordElt_commute σ _ _ _ _).map ρ
  have hτM_pow : ∀ q, τM q ^ Fintype.card K = τM q := fun q => by
    simp only [τM]; rw [← map_pow, coordElt_pow_card]
  let τV : Fin n × NormOne σ → Module.End K (L → M) := fun q => conjOp ρ L (coordElt σ q.1 q.2)
  have hτV_comm : ∀ q q', Commute (τV q) (τV q') := fun q q' =>
    (coordElt_commute σ _ _ _ _).map (conjOp ρ L)
  have hτV_pow : ∀ q, τV q ^ Fintype.card K = τV q := fun q => by
    simp only [τV]; rw [← map_pow, coordElt_pow_card]
  -- the coordinate `SU_3` subgroups generate `L`
  let Sgen : Set L := {ℓ | ∃ J : Finset (Fin n), J.card = 3 ∧ ∀ a b, (a ∉ J ∨ b ∉ J) →
    (((ℓ : uG σ (1 : Matrix (Fin n) (Fin n) K)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b =
      (1 : Matrix (Fin n) (Fin n) K) a b}
  have hSgen : Subgroup.closure Sgen = ⊤ := by
    rw [eq_top_iff]
    intro ℓ _
    have hle : Subgroup.closure (⋃ I : Finset (Fin n), ⋃ (_ : I.card = 3),
        {g : GL (Fin n) K | g ∈ suG σ 1 ∧ ∀ i j, (i ∉ I ∨ j ∉ I) →
          (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j}) ≤
        ((Subgroup.closure Sgen).map L.subtype).map (uG σ (1 : Matrix (Fin n) (Fin n) K)).subtype := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_iUnion] at hg
      obtain ⟨I, hI, hgsu, hgI⟩ := hg
      have hgU : g ∈ uG σ (1 : Matrix (Fin n) (Fin n) K) := hgsu.1
      have hgL : (⟨g, hgU⟩ : uG σ (1 : Matrix (Fin n) (Fin n) K)) ∈ L := (hL _).2 hgsu
      exact ⟨⟨g, hgU⟩, ⟨⟨⟨g, hgU⟩, hgL⟩, Subgroup.subset_closure ⟨I, hI, hgI⟩, rfl⟩, rfl⟩
    rw [family_unitary_coordinate_generators hn3 σ hσ] at hle
    obtain ⟨u, ⟨z, hz, rfl⟩, hu⟩ := hle ((hL _).1 ℓ.2)
    have : z = ℓ := Subtype.ext (Subtype.ext hu)
    rwa [← this]
  -- **the torus step**: `c_i(x)` acts trivially on `H^1(L, M)`
  have htorus : ∀ (i : Fin n) (x : NormOne σ) (d : L → M), d ∈ cocSub ρ L →
      conjOp ρ L (coordElt σ i x) d - d ∈ cobSub ρ L := by
    intro i x d hd
    let xinv : NormOne σ := ⟨σ x.1, by rw [hinv, mul_comm]; exact x.2⟩
    -- a weight vector with `α(c_i(x)) ≠ 1` is a coboundary
    have key : ∀ (α : Fin n × NormOne σ → K) (e : L → M), e ∈ cocSub ρ L →
        (∀ q, τV q e = α q • e) → α (i, x) ≠ 1 → e ∈ cobSub ρ L := by
      intro α e he heα hα1
      by_cases he0 : e = 0
      · rw [he0]; exact zero_mem _
      have hinvα : ∀ j, α (j, xinv) * α (j, x) = 1 := by
        intro j
        have h := congrArg (fun g => conjOp ρ L g e) (coordElt_mul_inv σ j x hinv)
        simp only [map_mul, mul_apply_eq_comp, map_one, one_apply_eq_self] at h
        have h2 : τV (j, x) (τV (j, xinv) e) = e := h
        rw [heα (j, xinv), map_smul, heα (j, x), smul_smul] at h2
        by_contra hne
        apply he0
        have h3 : (α (j, xinv) * α (j, x) - 1) • e = 0 := by rw [sub_smul, h2, one_smul, sub_self]
        exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
      by_cases hS : ∃ j, j ≠ i ∧ α (j, xinv) * α (i, x) ≠ 1
      · -- `α` is nontrivial on `S = T ∩ L`: inner action
        obtain ⟨j, -, hne⟩ := hS
        have hsL : coordElt σ i x * coordElt σ j xinv ∈ L := by
          refine hmemL _ ?_
          rw [Subgroup.coe_mul, Units.val_mul, Matrix.det_mul, det_coordElt, det_coordElt]
          exact x.2
        have h := conjOp_sub_mem_cob ρ L ⟨_, hsL⟩ he
        have hse : conjOp ρ L (coordElt σ i x * coordElt σ j xinv) e =
            (α (j, xinv) * α (i, x)) • e := by
          rw [map_mul, mul_apply_eq_comp]
          change τV (i, x) (τV (j, xinv) e) = _
          rw [heα (j, xinv), map_smul, heα (i, x), smul_smul]
        change conjOp ρ L (coordElt σ i x * coordElt σ j xinv) e - e ∈ cobSub ρ L at h
        have e3 : (α (j, xinv) * α (i, x)) • e - e = (α (j, xinv) * α (i, x) - 1) • e := by
          rw [sub_smul, one_smul]
        rw [hse, e3] at h
        have := (cobSub ρ L).smul_mem (α (j, xinv) * α (i, x) - 1)⁻¹ h
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at this
      · push Not at hS
        -- `α` takes the value `α(c_i(x)) ≠ 1` at every coordinate
        have hall : ∀ j, α (j, x) ≠ 1 := by
          intro j
          by_cases hji : j = i
          · rw [hji]; exact hα1
          · have h1 := hS j hji
            have h2 := hinvα j
            have hne : α (j, xinv) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h2; exact zero_ne_one h2
            rw [mul_left_cancel₀ hne (h2.trans h1.symm)]
            exact hα1
        exfalso
        apply he0
        refine coc_eq_zero_of_closure ρ L he Sgen hSgen ?_
        rintro ℓ ⟨J, hJ, hℓJ⟩
        by_contra hℓ0
        -- `c_j(x)` acts on `e(ℓ)` by `α(j, x)` for `j ∉ J`
        have hv : ∀ j, j ∉ J → ρ (coordElt σ j x) (e ℓ) = α (j, x) • e ℓ := by
          intro j hj
          have h := congrFun (heα (j, x)) ℓ
          change conjOp ρ L (coordElt σ j x) e ℓ = α (j, x) • e ℓ at h
          rw [conjOp_apply'] at h
          have hc := coordElt_commute_of_support σ J hj x (ℓ : uG σ (1 : Matrix (Fin n) (Fin n) K)) hℓJ
          have e1 : (⟨(coordElt σ j x)⁻¹ * (ℓ : uG σ (1 : Matrix (Fin n) (Fin n) K)) * coordElt σ j x,
              conjL_mem L (coordElt σ j x) ℓ⟩ : L) = ℓ :=
            Subtype.ext (by
              show (coordElt σ j x)⁻¹ * (ℓ : uG σ (1 : Matrix (Fin n) (Fin n) K)) *
                coordElt σ j x = ℓ
              rw [mul_assoc, ← hc.eq, inv_mul_cancel_left])
          rwa [e1] at h
        -- a weight component of `e(ℓ)`
        obtain ⟨u, hvu, huτ, huW⟩ := exists_weight_decomp τM hτM_comm hτM_pow (e ℓ)
        obtain ⟨β, hβ⟩ : ∃ β, u β ≠ 0 := by
          by_contra h
          push Not at h
          apply hℓ0
          rw [hvu]
          exact Finset.sum_eq_zero fun β _ => h β
        have hu : ∀ j, j ∉ J → ρ (coordElt σ j x) (u β) = α (j, x) • u β := by
          intro j hj
          have hW : ∀ q, ∀ z ∈ LinearMap.ker (ρ (coordElt σ j x) - α (j, x) • 1),
              τM q z ∈ LinearMap.ker (ρ (coordElt σ j x) - α (j, x) • 1) := by
            intro q z hz
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
              sub_eq_zero] at hz ⊢
            have hc : Commute (ρ (coordElt σ j x)) (τM q) := hτM_comm (j, x) q
            rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, hz, map_smul]
          have hmem := huW _ hW (by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
              hv j hj, sub_self]) β
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
            sub_eq_zero] at hmem
          exact hmem
        -- the support hypothesis on the weight of `u β`
        let χ : uG σ (1 : Matrix (Fin n) (Fin n) K) → K := fun t =>
          ∏ k, β (k, nrm σ ((((t : uG σ (1 : Matrix (Fin n) (Fin n) K)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k k))
        have hχ : ∀ t : uG σ (1 : Matrix (Fin n) (Fin n) K), (∀ a b, a ≠ b →
            ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b = 0) → ρ t (u β) = χ t • u β := by
          intro t ht
          set T : Matrix (Fin n) (Fin n) K := ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
          have hT : (T.map σ)ᵀ * 1 * T = 1 := t.2
          have hd : ∀ k, σ (T k k) * T k k = 1 := by
            intro k
            have := congrFun (congrFun hT k) k
            rw [Matrix.mul_one, Matrix.mul_apply, Finset.sum_eq_single k (fun l _ hl => by
              rw [ht l k hl, mul_zero]) (by simp)] at this
            simpa using this
          have et : t = diagElt σ (fun k => T k k) hd := by
            refine Subtype.ext (Units.ext ?_)
            rw [diagElt_val]
            ext a b
            by_cases hab : a = b
            · subst hab; simp [T]
            · rw [Matrix.diagonal_apply_ne _ hab]; exact ht a b hab
          have h := rep_diagElt σ ρ β (u β) (fun k y => huτ β (k, y)) Finset.univ _ hd
            (fun k hk => absurd (Finset.mem_univ k) hk)
          rw [← et] at h
          exact h
        obtain ⟨S, hScard, hSχ⟩ := hwt (u β) χ hβ hχ
        obtain ⟨j, hj⟩ : ∃ j, j ∉ J ∪ S := by
          by_contra h
          push Not at h
          have h1 : (Finset.univ : Finset (Fin n)) ⊆ J ∪ S := fun k _ => h k
          have h2 := Finset.card_le_card h1
          rw [Finset.card_univ, Fintype.card_fin] at h2
          have h3 := Finset.card_union_le J S
          omega
        rw [Finset.mem_union, not_or] at hj
        have hcd : ∀ a b, a ≠ b →
            (((coordElt σ j x : uG σ (1 : Matrix (Fin n) (Fin n) K)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b = 0 :=
          fun a b hab => by rw [coordElt_val, Matrix.diagonal_apply_ne _ hab]
        have h1 := hSχ (coordElt σ j x) hcd (fun k hk => by
          rw [coordElt_val, Matrix.diagonal_apply_eq,
            Function.update_of_ne (by rintro rfl; exact hj.2 hk)]
          rfl)
        have h2 := hχ _ hcd
        rw [h1, one_smul, hu j hj.1] at h2
        apply hall j
        by_contra hne
        apply hβ
        have h3 : (α (j, x) - 1) • u β = 0 := by rw [sub_smul, h2, one_smul, sub_self]
        exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
    -- decompose `d` into weight vectors
    obtain ⟨w, hdw, hwτ, hwW⟩ := exists_weight_decomp τV hτV_comm hτV_pow d
    have hwc : ∀ α, w α ∈ cocSub ρ L :=
      hwW (cocSub ρ L) (fun q z hz => conjOp_mem_coc ρ L _ hz) hd
    have hsum : conjOp ρ L (coordElt σ i x) d - d = ∑ α, (α (i, x) - 1) • w α := by
      conv_lhs => rw [hdw]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      change τV (i, x) (w α) - w α = _
      rw [hwτ, sub_smul, one_smul]
    rw [hsum]
    refine sum_mem fun α _ => ?_
    by_cases h1 : α (i, x) = 1
    · rw [h1, sub_self, zero_smul]; exact zero_mem _
    exact Submodule.smul_mem _ _ (key α (w α) (hwc α) (hwτ α) h1)
  -- reduce to a coordinate torus element: `g = (g c⁻¹) c` with `c = c_{i₀}(det g)`
  intro d hd g
  have hdc : d ∈ cocSub ρ L := hd
  set δ : K := Matrix.det ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hδ : δ * σ δ = 1 := by
    have hg : (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ * 1 *
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := g.2
    have := congrArg Matrix.det hg
    rw [Matrix.mul_one, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    rw [mul_comm]
    have e : Matrix.det ((((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).map σ) = σ δ := by
      rw [RingEquiv.map_det]
      rfl
    rwa [e] at this
  let c0 := coordElt σ i0 ⟨δ, hδ⟩
  have hgL : g * c0⁻¹ ∈ L := by
    refine hmemL _ ?_
    have hc0 : Matrix.det ((c0 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = δ := det_coordElt σ _ _
    have hinv0 : Matrix.det (((c0⁻¹ : uG σ (1 : Matrix (Fin n) (Fin n) K)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        Matrix.det ((c0 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]
      simp
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.det_mul]
    rw [hc0] at hinv0
    rw [mul_comm]
    exact hinv0
  have e : (fun ℓ => conjCochain ρ L g d ℓ - d ℓ) =
      (conjOp ρ L (g * c0⁻¹) (conjOp ρ L c0 d) - conjOp ρ L c0 d) +
        (conjOp ρ L c0 d - d) := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right]
    funext ℓ
    simp [conjOp_apply]
  have := add_mem (conjOp_sub_mem_cob ρ L ⟨_, hgL⟩ (conjOp_mem_coc ρ L c0 hdc))
    (htorus i0 ⟨δ, hδ⟩ d hdc)
  rw [← e] at this
  exact this

end Main

end GroupIso.Classical.P6bC2Adj
