import GroupIso.GroupIsoSec.ModuleTransport.SocleTheory

/-!
# Generators of `Aut_Q(M)` for a sum of simple modules: the elimination

`group:matching-sums-simple-modules`, in the proof of `group:module-transport`. Let `M = S_1 ⊕ ⋯ ⊕ S_n` be a
decomposition into simple submodules, given by the projections `e_i` (`Idem`). The maps between
the summands are `H i j = {Y : e_i Y e_j = Y, Y θ(q) = θ(q) Y}`. The units `1 + Y` with
`Y ∈ H i j` include the transvections (`i ≠ j`) and, with `Y = Z - e_i`, the scalings of one
summand by an automorphism `Z` of it. They generate `Aut_Q(M)` (`elim_closure`): pivot elimination
over the summands, as in `group:matching-sums-simple-modules`, using Schur's lemma (`schur`): a nonzero map between
simple summands is invertible, with an inverse that is again a map of modules.
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Module

variable {K : Type*} [Field K] {G : Type*} [Monoid G] {a n : ℕ}

/-- A decomposition into simple submodules, by projections. -/
structure Idem (θ : G →* Matrix (Fin a) (Fin a) K) (e : Fin n → Matrix (Fin a) (Fin a) K) :
    Prop where
  mul : ∀ i j, e i * e j = if i = j then e i else 0
  sum : ∑ i, e i = 1
  comm : ∀ i q, e i * θ q = θ q * e i
  simple : ∀ i, IsSimpleSub θ (LinearMap.range (Matrix.toLin' (e i)))

/-- The maps from the `j`-th summand to the `i`-th one. -/
def Hom (θ : G →* Matrix (Fin a) (Fin a) K) (e : Fin n → Matrix (Fin a) (Fin a) K) (i j : Fin n) :
    Set (Matrix (Fin a) (Fin a) K) :=
  {Y | e i * Y * e j = Y ∧ ∀ q, Y * θ q = θ q * Y}

/-- The generators: units `1 + Y` with `Y` a map between two summands. -/
def elimGens (θ : G →* Matrix (Fin a) (Fin a) K) (e : Fin n → Matrix (Fin a) (Fin a) K) :
    Set (GL (Fin a) K) :=
  {u | ∃ i j, u.val - 1 ∈ Hom θ e i j}

/-- The units commuting with `θ`. -/
def centGL (θ : G →* Matrix (Fin a) (Fin a) K) : Subgroup (GL (Fin a) K) where
  carrier := {u | ∀ q, u.val * θ q = θ q * u.val}
  one_mem' := fun q => by simp
  mul_mem' := fun {x y} hx hy q => by
    simp only [Units.val_mul]
    rw [Matrix.mul_assoc, hy q, ← Matrix.mul_assoc, hx q, Matrix.mul_assoc]
  inv_mem' := fun {x} hx q => by
    have h1 : (x⁻¹).val * x.val = 1 := by simp
    have h2 : x.val * (x⁻¹).val = 1 := by simp
    calc (x⁻¹).val * θ q = (x⁻¹).val * (θ q * x.val) * (x⁻¹).val := by
          simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
      _ = (x⁻¹).val * (x.val * θ q) * (x⁻¹).val := by rw [hx q]
      _ = θ q * (x⁻¹).val := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

section Idem

variable {θ : G →* Matrix (Fin a) (Fin a) K} {e : Fin n → Matrix (Fin a) (Fin a) K}
  (he : Idem θ e)
include he

theorem Idem.idem (i : Fin n) : e i * e i = e i := by simp [he.mul]

theorem Idem.orth {i j : Fin n} (h : i ≠ j) : e i * e j = 0 := by simp [he.mul, h]

theorem Idem.ne_zero (i : Fin n) : e i ≠ 0 := by
  intro h
  apply (he.simple i).2.1
  rw [h, map_zero, LinearMap.range_zero]

theorem Idem.mem_hom_self (i : Fin n) : e i ∈ Hom θ e i i :=
  ⟨by rw [he.idem, he.idem], he.comm i⟩

theorem Idem.hom_mul_left {i j : Fin n} {Y : Matrix (Fin a) (Fin a) K} (hY : Y ∈ Hom θ e i j)
    (k : Fin n) : e k * Y = if k = i then Y else 0 := by
  rw [← hY.1]
  split_ifs with h
  · subst h; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he.idem]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he.orth h, Matrix.zero_mul, Matrix.zero_mul]

theorem Idem.hom_mul_right {i j : Fin n} {Y : Matrix (Fin a) (Fin a) K} (hY : Y ∈ Hom θ e i j)
    (k : Fin n) : Y * e k = if j = k then Y else 0 := by
  rw [← hY.1]
  split_ifs with h
  · subst h; rw [Matrix.mul_assoc, he.idem]
  · rw [Matrix.mul_assoc, he.orth h, Matrix.mul_zero]

omit he in
theorem hom_sub {i j : Fin n} {Y Z : Matrix (Fin a) (Fin a) K} (hY : Y ∈ Hom θ e i j)
    (hZ : Z ∈ Hom θ e i j) : Y - Z ∈ Hom θ e i j :=
  ⟨by rw [Matrix.mul_sub, Matrix.sub_mul, hY.1, hZ.1], fun q => by
    rw [Matrix.sub_mul, Matrix.mul_sub, hY.2 q, hZ.2 q]⟩

omit he in
theorem hom_neg {i j : Fin n} {Y : Matrix (Fin a) (Fin a) K} (hY : Y ∈ Hom θ e i j) :
    -Y ∈ Hom θ e i j :=
  ⟨by rw [Matrix.mul_neg, Matrix.neg_mul, hY.1], fun q => by
    rw [Matrix.neg_mul, Matrix.mul_neg, hY.2 q]⟩

omit he in
/-- Products of maps commuting with `θ` commute with `θ`. -/
theorem comm_mul {X Y : Matrix (Fin a) (Fin a) K} (hX : ∀ q, X * θ q = θ q * X)
    (hY : ∀ q, Y * θ q = θ q * Y) : ∀ q, X * Y * θ q = θ q * (X * Y) := fun q => by
  rw [Matrix.mul_assoc, hY q, ← Matrix.mul_assoc, hX q, Matrix.mul_assoc]

omit he in
theorem matrix_eq_of_mulVec {A B : Matrix (Fin a) (Fin a) K} (h : ∀ v, A *ᵥ v = B *ᵥ v) :
    A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa only [Matrix.toLin'_apply] using h v)

/-- **Schur's lemma** for the summands: a nonzero map from the `i`-th summand to the `j`-th one
has an inverse map of modules. -/
theorem Idem.schur {i j : Fin n} {X : Matrix (Fin a) (Fin a) K} (hX : X ∈ Hom θ e j i)
    (h0 : X ≠ 0) : ∃ Y ∈ Hom θ e i j, Y * X = e i ∧ X * Y = e j := by
  set Si := LinearMap.range (Matrix.toLin' (e i))
  set Sj := LinearMap.range (Matrix.toLin' (e j))
  have hei : ∀ v, e i *ᵥ (e i *ᵥ v) = e i *ᵥ v := fun v => by
    rw [Matrix.mulVec_mulVec, he.idem]
  have hej : ∀ v, e j *ᵥ (e j *ᵥ v) = e j *ᵥ v := fun v => by
    rw [Matrix.mulVec_mulVec, he.idem]
  have hXi : X * e i = X := by rw [he.hom_mul_right hX, ite_eq_left rfl]
  have hjX : e j * X = X := by rw [he.hom_mul_left hX, ite_eq_left rfl]
  -- membership in the summands
  have memSi : ∀ v, v ∈ Si ↔ e i *ᵥ v = v := fun v => ⟨fun ⟨w, hw⟩ => by
    rw [← hw, Matrix.toLin'_apply, hei], fun h => ⟨v, by rw [Matrix.toLin'_apply, h]⟩⟩
  have memSj : ∀ v, v ∈ Sj ↔ e j *ᵥ v = v := fun v => ⟨fun ⟨w, hw⟩ => by
    rw [← hw, Matrix.toLin'_apply, hej], fun h => ⟨v, by rw [Matrix.toLin'_apply, h]⟩⟩
  have hXSj : ∀ v, X *ᵥ v ∈ Sj := fun v => (memSj _).2 (by rw [Matrix.mulVec_mulVec, hjX])
  -- injectivity on `S_i`
  have hinj : ∀ v ∈ Si, X *ᵥ v = 0 → v = 0 := by
    let W : Submodule K (Fin a → K) := Si ⊓ LinearMap.ker (Matrix.toLin' X)
    have hW : Invariant θ W := by
      intro q v ⟨hv1, hv2⟩
      have hv2' : X *ᵥ v = 0 := hv2
      refine ⟨(memSi _).2 ?_, ?_⟩
      · rw [Matrix.mulVec_mulVec, he.comm i q, ← Matrix.mulVec_mulVec, (memSi v).1 hv1]
      · change X *ᵥ (θ q *ᵥ v) = 0
        rw [Matrix.mulVec_mulVec, hX.2 q, ← Matrix.mulVec_mulVec, hv2', Matrix.mulVec_zero]
    rcases (he.simple i).2.2 W hW inf_le_left with h | h
    · intro v hv hXv
      have : v ∈ W := ⟨hv, hXv⟩
      rw [h] at this
      exact (Submodule.mem_bot K).1 this
    · exfalso
      apply h0
      have hz : X * e i = 0 := matrix_eq_of_mulVec fun v => by
        have hv : e i *ᵥ v ∈ W := by rw [h]; exact ⟨v, rfl⟩
        have : X *ᵥ (e i *ᵥ v) = 0 := hv.2
        rw [← Matrix.mulVec_mulVec, this, Matrix.zero_mulVec]
      rw [← hXi, hz]
  -- surjectivity onto `S_j`
  have hsurj : ∀ w ∈ Sj, ∃ v ∈ Si, X *ᵥ v = w := by
    let R : Submodule K (Fin a → K) := LinearMap.range (Matrix.toLin' X)
    have hR : Invariant θ R := by
      intro q v ⟨u, hu⟩
      refine ⟨θ q *ᵥ u, ?_⟩
      rw [Matrix.toLin'_apply] at hu ⊢
      rw [Matrix.mulVec_mulVec, hX.2 q, ← Matrix.mulVec_mulVec, hu]
    have hRle : R ≤ Sj := by
      rintro _ ⟨u, rfl⟩
      rw [Matrix.toLin'_apply]
      exact hXSj u
    rcases (he.simple j).2.2 R hR hRle with h | h
    · exfalso
      apply h0
      exact matrix_eq_of_mulVec fun v => by
        have : X *ᵥ v ∈ R := ⟨v, rfl⟩
        rw [h, Submodule.mem_bot] at this
        rw [this, Matrix.zero_mulVec]
    · intro w hw
      have hw' : w ∈ R := by rw [h]; exact hw
      obtain ⟨u, hu⟩ := hw'
      refine ⟨e i *ᵥ u, ⟨u, rfl⟩, ?_⟩
      rw [Matrix.mulVec_mulVec, hXi, ← hu, Matrix.toLin'_apply]
  -- the restriction `S_i → S_j` and its inverse
  let f : Si →ₗ[K] Sj :=
    { toFun := fun v => ⟨X *ᵥ (v : Fin a → K), hXSj _⟩
      map_add' := fun v w => Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun c v => Subtype.ext (by simp [Matrix.mulVec_smul]) }
  have hbij : Function.Bijective f := by
    constructor
    · intro v w hvw
      have := congrArg Subtype.val hvw
      have h2 := hinj ((v : Fin a → K) - w) (Submodule.sub_mem _ v.2 w.2) (by
        rw [Matrix.mulVec_sub]
        exact sub_eq_zero.2 this)
      exact Subtype.ext (sub_eq_zero.1 h2)
    · intro w
      obtain ⟨v, hv, hXv⟩ := hsurj w w.2
      exact ⟨⟨v, hv⟩, Subtype.ext hXv⟩
  let φ : Si ≃ₗ[K] Sj := LinearEquiv.ofBijective f hbij
  have hφ : ∀ v : Si, ((φ v : Sj) : Fin a → K) = X *ᵥ (v : Fin a → K) := fun v => rfl
  have hφsymm : ∀ w : Sj, X *ᵥ ((φ.symm w : Si) : Fin a → K) = w := fun w => by
    rw [← hφ, LinearEquiv.apply_symm_apply]
  let pj : (Fin a → K) →ₗ[K] Sj := LinearMap.codRestrict Sj (Matrix.toLin' (e j))
    (fun v => ⟨v, rfl⟩)
  have hpj : ∀ v, ((pj v : Sj) : Fin a → K) = e j *ᵥ v := fun v => rfl
  let Ylin : (Fin a → K) →ₗ[K] (Fin a → K) := Si.subtype ∘ₗ (φ.symm : Sj →ₗ[K] Si) ∘ₗ pj
  set Y := LinearMap.toMatrix' Ylin
  have hYv : ∀ v, Y *ᵥ v = ((φ.symm (pj v) : Si) : Fin a → K) := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  refine ⟨Y, ⟨matrix_eq_of_mulVec fun v => ?_, fun q => matrix_eq_of_mulVec fun v => ?_⟩,
    matrix_eq_of_mulVec fun v => ?_, matrix_eq_of_mulVec fun v => ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hYv, hYv]
    have h1 : pj (e j *ᵥ v) = pj v := Subtype.ext (by rw [hpj, hpj, hej])
    rw [h1]
    exact (memSi _).1 (φ.symm (pj v)).2
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hYv, hYv]
    have hθSi : θ q *ᵥ ((φ.symm (pj v) : Si) : Fin a → K) ∈ Si := by
      rw [memSi, Matrix.mulVec_mulVec, he.comm i q, ← Matrix.mulVec_mulVec,
        (memSi _).1 (φ.symm (pj v)).2]
    have key : φ.symm (pj (θ q *ᵥ v)) = ⟨_, hθSi⟩ := by
      apply φ.injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      show e j *ᵥ (θ q *ᵥ v) = X *ᵥ (θ q *ᵥ ((φ.symm (pj v) : Si) : Fin a → K))
      have e1 : X *ᵥ (θ q *ᵥ ((φ.symm (pj v) : Si) : Fin a → K)) = θ q *ᵥ (e j *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, hX.2 q, ← Matrix.mulVec_mulVec, hφsymm, hpj]
      have e2 : e j *ᵥ (θ q *ᵥ v) = θ q *ᵥ (e j *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, he.comm j q]
      rw [e1, e2]
    rw [key]
  · rw [← Matrix.mulVec_mulVec, hYv]
    have h1 : pj (X *ᵥ v) = φ ⟨e i *ᵥ v, ⟨v, rfl⟩⟩ := by
      apply Subtype.ext
      rw [hpj, hφ, Matrix.mulVec_mulVec, hjX, Matrix.mulVec_mulVec, hXi]
    rw [h1, LinearEquiv.symm_apply_apply]
  · rw [← Matrix.mulVec_mulVec, hYv, hφsymm, hpj]

omit he in
/-- A square-zero perturbation of the identity is a unit. -/
def unitSqZero (X : Matrix (Fin a) (Fin a) K) (hX : X * X = 0) : GL (Fin a) K :=
  ⟨1 + X, 1 - X, by rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hX]; simp,
    by rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hX]; simp⟩

omit he in
@[simp] theorem unitSqZero_val (X : Matrix (Fin a) (Fin a) K) (hX : X * X = 0) :
    (unitSqZero X hX).val = 1 + X := rfl

theorem Idem.sq_zero {i j : Fin n} (hij : i ≠ j) {Y : Matrix (Fin a) (Fin a) K}
    (hY : Y ∈ Hom θ e i j) : Y * Y = 0 := by
  have h1 : Y * e j = Y := by rw [he.hom_mul_right hY, ite_eq_left rfl]
  have h2 : e j * Y = 0 := by rw [he.hom_mul_left hY]; exact ite_eq_right (Ne.symm hij)
  calc Y * Y = Y * e j * Y := by rw [h1]
    _ = Y * (e j * Y) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [h2, Matrix.mul_zero]

omit he in
theorem elimGens_closure_le : Subgroup.closure (elimGens θ e) ≤ centGL θ := by
  rw [Subgroup.closure_le]
  rintro u ⟨i, j, hu⟩ q
  have h := hu.2 q
  have : u.val = 1 + (u.val - 1) := by abel
  rw [this, Matrix.add_mul, Matrix.mul_add, h]
  simp

omit he in
/-- `u` fixes the `i`-th summand pointwise. -/
def Fixes (e : Fin n → Matrix (Fin a) (Fin a) K) (u : GL (Fin a) K) (i : Fin n) : Prop :=
  u.val * e i = e i

omit he in
theorem fixes_of_mul {u v : GL (Fin a) K} {i : Fin n} (hu : u.val * e i = e i)
    (hv : Fixes e v i) : Fixes e (u * v) i := by
  unfold Fixes at *
  rw [Units.val_mul, Matrix.mul_assoc, hv, hu]

/-- Pivoting: a transvection makes the diagonal block of the `k`-th column nonzero. -/
theorem Idem.pivot (k : Fin n) (β : GL (Fin a) K) (hβ : β ∈ centGL θ)
    (hfix : ∀ i : Fin n, i < k → Fixes e β i) :
    ∃ τ ∈ Subgroup.closure (elimGens θ e), (∀ i : Fin n, i < k → Fixes e (τ * β) i) ∧
      e k * (τ * β).val * e k ≠ 0 := by
  by_cases h0 : e k * β.val * e k = 0
  swap
  · exact ⟨1, Subgroup.one_mem _, by simpa using hfix, by simpa using h0⟩
  -- some later block of the column is nonzero
  have hex : ∃ j : Fin n, k < j ∧ e j * β.val * e k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hW : β.val * e k = ∑ j ∈ Finset.univ.filter (· < k), e j * β.val * e k := by
      calc β.val * e k = (∑ j, e j) * β.val * e k := by rw [he.sum, Matrix.one_mul]
        _ = ∑ j, e j * β.val * e k := by rw [Finset.sum_mul, Finset.sum_mul]
        _ = _ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < k)]
          have : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < k), e j * β.val * e k = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
            rcases hj.lt_or_eq with hj | hj
            · exact hcon j hj
            · rw [← hj]; exact h0
          rw [this, add_zero]
    set W := ∑ j ∈ Finset.univ.filter (· < k), e j
    have hβW : β.val * W = W := by
      simp only [W, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => hfix j (by simpa using hj)
    have hβW' : (β⁻¹).val * W = W := by
      conv_lhs => rw [← hβW]
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hW2 : β.val * e k = W * β.val * e k := by
      rw [hW]; simp only [W, Finset.sum_mul]
    have hek : e k = W * β.val * e k := by
      calc e k = (β⁻¹).val * (β.val * e k) := by
            rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
              Matrix.one_mul]
        _ = (β⁻¹).val * W * β.val * e k := by rw [hW2]; simp only [Matrix.mul_assoc]
        _ = W * β.val * e k := by rw [hβW']
    have hkW : e k * W = 0 := by
      simp only [W, Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => he.orth (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact ne_of_gt hj)
    apply he.ne_zero k
    calc e k = e k * e k := (he.idem k).symm
      _ = e k * (W * β.val * e k) := by rw [← hek]
      _ = 0 := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hkW]; simp
  obtain ⟨j, hkj, hX0⟩ := hex
  have hX : e j * β.val * e k ∈ Hom θ e j k := by
    refine ⟨?_, comm_mul (comm_mul (he.comm j) hβ) (he.comm k)⟩
    simp only [Matrix.mul_assoc]
    rw [he.idem, ← Matrix.mul_assoc (e j), he.idem]
  obtain ⟨Y, hY, hYX, -⟩ := he.schur hX hX0
  have hjk : k ≠ j := ne_of_lt hkj
  let τ := unitSqZero Y (he.sq_zero hjk hY)
  have hτ : τ ∈ elimGens θ e := ⟨k, j, by simp [τ, hY]⟩
  refine ⟨τ, Subgroup.subset_closure hτ, fun i hi => ?_, ?_⟩
  · apply fixes_of_mul _ (hfix i hi)
    simp only [τ, unitSqZero_val, Matrix.add_mul, Matrix.one_mul]
    rw [he.hom_mul_right hY, ite_eq_right (ne_of_gt (hi.trans hkj))]
    simp
  · simp only [τ, Units.val_mul, unitSqZero_val, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
      Matrix.add_mul, h0, zero_add]
    have hkY : e k * Y = Y := by rw [he.hom_mul_left hY]; exact ite_eq_left rfl
    have hYj : Y * e j = Y := by rw [he.hom_mul_right hY]; exact ite_eq_left rfl
    have : e k * (Y * β.val) * e k = e k := by
      calc e k * (Y * β.val) * e k = (e k * Y) * β.val * e k := by
            simp only [Matrix.mul_assoc]
        _ = (Y * e j) * β.val * e k := by rw [hkY, hYj]
        _ = Y * (e j * β.val * e k) := by simp only [Matrix.mul_assoc]
        _ = e k := hYX
    rw [this]
    exact he.ne_zero k

/-- Scaling: an automorphism of the `k`-th summand makes its diagonal block the identity. -/
theorem Idem.scale (k : Fin n) (β : GL (Fin a) K) (hβ : β ∈ centGL θ)
    (hfix : ∀ i : Fin n, i < k → Fixes e β i) (h0 : e k * β.val * e k ≠ 0) :
    ∃ σ ∈ Subgroup.closure (elimGens θ e), (∀ i : Fin n, i < k → Fixes e (σ * β) i) ∧
      e k * (σ * β).val * e k = e k := by
  set X := e k * β.val * e k
  have hX : X ∈ Hom θ e k k := by
    refine ⟨?_, comm_mul (comm_mul (he.comm k) hβ) (he.comm k)⟩
    simp only [X, Matrix.mul_assoc]
    rw [he.idem, ← Matrix.mul_assoc (e k) (e k), he.idem]
  obtain ⟨Z, hZ, hZX, hXZ⟩ := he.schur hX h0
  have hZe : Z * e k = Z := by rw [he.hom_mul_right hZ, ite_eq_left rfl]
  have heZ : e k * Z = Z := by rw [he.hom_mul_left hZ, ite_eq_left rfl]
  have hXe : X * e k = X := by rw [he.hom_mul_right hX, ite_eq_left rfl]
  have heX : e k * X = X := by rw [he.hom_mul_left hX, ite_eq_left rfl]
  let σ : GL (Fin a) K := ⟨1 + (Z - e k), 1 + (X - e k), by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, hZX, hZe, heX, he.idem]
      abel, by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, hXZ, hXe, heZ, he.idem]
      abel⟩
  have hσ : σ ∈ elimGens θ e := ⟨k, k, by
    simp only [σ, add_sub_cancel_left]; exact hom_sub hZ (he.mem_hom_self k)⟩
  refine ⟨σ, Subgroup.subset_closure hσ, fun i hi => ?_, ?_⟩
  · apply fixes_of_mul _ (hfix i hi)
    simp only [σ, Matrix.add_mul, Matrix.one_mul, Matrix.sub_mul]
    rw [he.hom_mul_right hZ, ite_eq_right (ne_of_gt hi), he.orth (ne_of_gt hi)]
    simp
  · simp only [σ, Units.val_mul]
    calc e k * ((1 + (Z - e k)) * β.val) * e k
        = (e k + (Z - e k)) * β.val * e k := by
          rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sub, heZ, he.idem]
      _ = Z * X := by
          rw [add_sub_cancel]
          conv_lhs => rw [← hZe]
          simp only [X, Matrix.mul_assoc]
      _ = e k := hZX

/-- Clearing: transvections make the `k`-th column the `k`-th unit column. -/
theorem Idem.clear (k : Fin n) (β : GL (Fin a) K) (hβ : β ∈ centGL θ)
    (hfix : ∀ i : Fin n, i < k → Fixes e β i) (h1 : e k * β.val * e k = e k) :
    ∃ τ ∈ Subgroup.closure (elimGens θ e), ∀ i : Fin n, i ≤ k → Fixes e (τ * β) i := by
  let X : Fin n → Matrix (Fin a) (Fin a) K := fun j => -(e j * β.val * e k)
  have hX : ∀ j, X j ∈ Hom θ e j k := fun j => by
    refine hom_neg ⟨?_, comm_mul (comm_mul (he.comm j) hβ) (he.comm k)⟩
    simp only [Matrix.mul_assoc]
    rw [he.idem, ← Matrix.mul_assoc (e j) (e j), he.idem]
  have hXX : ∀ i j, i ≠ k → X j * X i = 0 := fun i j hik => by
    have h1 : X j * e k = X j := by rw [he.hom_mul_right (hX j), ite_eq_left rfl]
    rw [← h1, Matrix.mul_assoc, he.hom_mul_left (hX i), ite_eq_right (Ne.symm hik), Matrix.mul_zero]
  -- products of the transvections over a set of indices avoiding `k`
  have hprod : ∀ s : Finset (Fin n), k ∉ s → ∃ u ∈ Subgroup.closure (elimGens θ e),
      u.val = 1 + ∑ j ∈ s, X j := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨1, Subgroup.one_mem _, by simp⟩
    | @insert j s hjs ih =>
      intro hk
      have hjk : j ≠ k := fun h => hk (h ▸ Finset.mem_insert_self j s)
      obtain ⟨u, hu, huv⟩ := ih (fun h => hk (Finset.mem_insert_of_mem h))
      let t := unitSqZero (X j) (he.sq_zero hjk (hX j))
      have ht : t ∈ elimGens θ e := ⟨j, k, by simp [t, hX j]⟩
      refine ⟨t * u, Subgroup.mul_mem _ (Subgroup.subset_closure ht) hu, ?_⟩
      rw [Units.val_mul, huv, unitSqZero_val, Finset.sum_insert hjs, Matrix.add_mul,
        Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Finset.mul_sum,
        Finset.sum_eq_zero (fun i hi => hXX i j (fun h => hk (h ▸ Finset.mem_insert_of_mem hi)))]
      abel
  obtain ⟨τ, hτ, hτv⟩ := hprod (Finset.univ.erase k) (Finset.notMem_erase k _)
  set N := (1 - e k) * β.val * e k with hNdef
  have hN : ∑ j ∈ Finset.univ.erase k, X j = -N := by
    have h1e : 1 - e k = ∑ j ∈ Finset.univ.erase k, e j := by
      rw [← he.sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      abel
    rw [hNdef, h1e, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [hN, ← sub_eq_add_neg] at hτv
  have hNe : N * e k = N := by rw [hNdef, Matrix.mul_assoc, he.idem]
  have hNN : N * N = 0 := by
    have : e k * (1 - e k) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, he.idem, sub_self]
    rw [hNdef]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (e k) (1 - e k), this]
    simp
  refine ⟨τ, hτ, fun i hi => ?_⟩
  rcases lt_or_eq_of_le hi with hi | rfl
  · apply fixes_of_mul _ (hfix i hi)
    rw [hτv, Matrix.sub_mul, Matrix.one_mul, ← hNe, Matrix.mul_assoc, he.orth (ne_of_gt hi),
      Matrix.mul_zero, sub_zero]
  · unfold Fixes
    have hβe : β.val * e i = e i + N := by
      rw [hNdef]
      calc β.val * e i = e i * β.val * e i + (1 - e i) * β.val * e i := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]; abel
        _ = e i + (1 - e i) * β.val * e i := by rw [h1]
    rw [Units.val_mul, Matrix.mul_assoc, hβe, hτv, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_add, hNe, hNN]
    abel

/-- **The elimination** (`group:matching-sums-simple-modules`): the units `1 + Y`, `Y` a map between two summands,
generate the units commuting with `θ`. -/
theorem Idem.elim_closure : Subgroup.closure (elimGens θ e) = centGL θ := by
  refine le_antisymm elimGens_closure_le fun α hα => ?_
  -- after `k` columns, the first `k` summands are fixed
  have key : ∀ k ≤ n, ∃ γ ∈ Subgroup.closure (elimGens θ e),
      ∀ i : Fin n, (i : ℕ) < k → Fixes e (γ * α) i := by
    intro k
    induction k with
    | zero => intro _; exact ⟨1, Subgroup.one_mem _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨γ, hγ, hfix⟩ := ih (by omega)
      let kk : Fin n := ⟨k, by omega⟩
      have hβ : γ * α ∈ centGL θ := (centGL θ).mul_mem (elimGens_closure_le hγ) hα
      have hfix' : ∀ i : Fin n, i < kk → Fixes e (γ * α) i := fun i hi => hfix i hi
      obtain ⟨τ, hτ, hτfix, hτ0⟩ := he.pivot kk (γ * α) hβ hfix'
      have hβ2 : τ * (γ * α) ∈ centGL θ := (centGL θ).mul_mem (elimGens_closure_le hτ) hβ
      obtain ⟨σ, hσ, hσfix, hσ1⟩ := he.scale kk _ hβ2 hτfix hτ0
      have hβ3 : σ * (τ * (γ * α)) ∈ centGL θ := (centGL θ).mul_mem (elimGens_closure_le hσ) hβ2
      obtain ⟨ρ, hρ, hρfix⟩ := he.clear kk _ hβ3 hσfix hσ1
      refine ⟨ρ * (σ * (τ * γ)), ?_, fun i hi => ?_⟩
      · exact Subgroup.mul_mem _ hρ (Subgroup.mul_mem _ hσ (Subgroup.mul_mem _ hτ hγ))
      · have := hρfix i (by
          show (i : ℕ) ≤ k
          omega)
        simpa [mul_assoc] using this
  obtain ⟨γ, hγ, hfix⟩ := key n le_rfl
  have hone : γ * α = 1 := by
    apply Units.ext
    rw [Units.val_one]
    calc (γ * α).val = (γ * α).val * ∑ i, e i := by rw [he.sum, Matrix.mul_one]
      _ = ∑ i, e i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hfix i i.2
      _ = 1 := he.sum
  have : α = γ⁻¹ := eq_inv_of_mul_eq_one_right hone
  rw [this]
  exact Subgroup.inv_mem _ hγ

end Idem

end GroupIso.GroupIsoSec.ModAlg
