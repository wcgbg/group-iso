import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Trace-dual bases and semilinear parts of additive maps

Elementary tools for the count of the scalar-shift tuples in odd characteristic (`family:projected-equation-construction`, with `family:scalar-shifts`), used in `W6Cl/Count.lean`.

For a finite separable extension `K / k` with a `k`-basis `b` of `K` and its trace-dual basis
`b'` (`Tr(b'_i b_j) = δ_{ij}`), and a ring endomorphism `σ` of `K` fixing `k`, the
`σ`-part of a `k`-linear additive map `X : V → W` of `K`-modules is
`semiPart b σ X v = Σ_i σ(b'_i) • X(b_i • v)`. It is `σ`-semilinear (`semiPart_smul`); for
`σ = id` it is the identity on `K`-linear maps (`semiPart_id_of_linear`) and commutes with
composition by `K`-linear maps (`semiPart_comp`); for `k = F_p` the parts for the Frobenius powers
sum to `X` (`sum_semiPart_frob`).
-/

namespace GroupIso.W6Cl

open Module

/-- `X` commutes with the scalars of `k ⊆ K`. -/
def KLin (k K : Type*) {V W : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (X : V →+ W) : Prop :=
  ∀ (c : k) (v : V), X (algebraMap k K c • v) = algebraMap k K c • X v

section Dual

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
  [Algebra.IsSeparable k K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace-dual basis: `Tr(b'_i b_j) = δ_{ij}`. -/
noncomputable def tdual (b : Basis ι k K) : Basis ι k K :=
  (Algebra.traceForm k K).dualBasis (traceForm_nondegenerate k K) b

theorem trace_tdual_mul (b : Basis ι k K) (i j : ι) :
    Algebra.trace k K (tdual b i * b j) = if j = i then 1 else 0 := by
  have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate k K) b i j
  rwa [Algebra.traceForm_apply] at this

/-- The coordinates in `b` are traces against `b'`. -/
theorem repr_eq_trace (b : Basis ι k K) (y : K) (i : ι) :
    b.repr y i = Algebra.trace k K (tdual b i * y) := by
  conv_rhs => rw [← b.sum_repr y]
  rw [Finset.mul_sum, map_sum]
  simp_rw [mul_smul_comm, map_smul, trace_tdual_mul, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

/-- The coordinates in `b'` are traces against `b`. -/
theorem tdual_repr_eq_trace (b : Basis ι k K) (y : K) (i : ι) :
    (tdual b).repr y i = Algebra.trace k K (y * b i) := by
  rw [tdual, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]

theorem sum_trace_smul (b : Basis ι k K) (y : K) :
    ∑ i, Algebra.trace k K (tdual b i * y) • b i = y := by
  conv_rhs => rw [← b.sum_repr y]
  simp_rw [repr_eq_trace]

theorem sum_trace_smul_tdual (b : Basis ι k K) (y : K) :
    ∑ i, Algebra.trace k K (y * b i) • tdual b i = y := by
  conv_rhs => rw [← (tdual b).sum_repr y]
  simp_rw [tdual_repr_eq_trace]

/-- `Σ_i b'_i b_i = 1`. -/
theorem sum_tdual_mul (b : Basis ι k K) : ∑ i, tdual b i * b i = 1 := by
  set c := ∑ i, tdual b i * b i
  have h : ∀ x : K, Algebra.trace k K (x * c) = Algebra.trace k K x := by
    intro x
    rw [Algebra.trace_eq_matrix_trace b x, Matrix.trace]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, repr_eq_trace, c,
      Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ring
  have hnd := traceForm_nondegenerate k K
  have : c - 1 = 0 := hnd.1 (c - 1) fun x => by
    rw [Algebra.traceForm_apply, sub_mul, one_mul, map_sub, mul_comm, h, sub_self]
  exact sub_eq_zero.1 this


/-! ### Semilinear parts -/

section Semi

variable {V W V' W' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']


/-- **The `σ`-part** `v ↦ Σ_i σ(b'_i) • X(b_i • v)` of an additive map `X`. -/
noncomputable def semiPart (b : Basis ι k K) (σ : K →+* K) (X : V →+ W) (v : V) : W :=
  ∑ i, σ (tdual b i) • X (b i • v)

theorem semiPart_add (b : Basis ι k K) (σ : K →+* K) (X : V →+ W) (v w : V) :
    semiPart b σ X (v + w) = semiPart b σ X v + semiPart b σ X w := by
  simp only [semiPart, smul_add, map_add, ← Finset.sum_add_distrib]

theorem semiPart_zero (b : Basis ι k K) (σ : K →+* K) (X : V →+ W) : semiPart b σ X 0 = 0 := by
  simp [semiPart]

theorem semiPart_add_map (b : Basis ι k K) (σ : K →+* K) (X₁ X₂ : V →+ W) (v : V) :
    semiPart b σ (X₁ + X₂) v = semiPart b σ X₁ v + semiPart b σ X₂ v := by
  simp only [semiPart, AddMonoidHom.add_apply, smul_add, Finset.sum_add_distrib]

/-- The `σ`-part as an additive map. -/
noncomputable def semiHom (b : Basis ι k K) (σ : K →+* K) (X : V →+ W) : V →+ W where
  toFun := semiPart b σ X
  map_zero' := semiPart_zero b σ X
  map_add' := semiPart_add b σ X

@[simp] theorem semiHom_apply (b : Basis ι k K) (σ : K →+* K) (X : V →+ W) (v : V) :
    semiHom b σ X v = semiPart b σ X v := rfl

/-- The `σ`-part is `σ`-semilinear. -/
theorem semiPart_smul (b : Basis ι k K) {σ : K →+* K} (hσ : ∀ c : k, σ (algebraMap k K c) =
    algebraMap k K c) {X : V →+ W} (hX : KLin k K X) (κ : K) (v : V) :
    semiPart b σ X (κ • v) = σ κ • semiPart b σ X v := by
  have hexp : ∀ i, X (b i • κ • v) =
      ∑ l, algebraMap k K (Algebra.trace k K ((κ * tdual b l) * b i)) • X (b l • v) := by
    intro i
    have e := sum_trace_smul b (b i * κ)
    rw [smul_smul, ← e, Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, mul_smul, hX]
    congr 3
    ring
  unfold semiPart
  simp_rw [hexp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, ← map_mul]
  congr 1
  have e := congrArg σ (sum_trace_smul_tdual b (κ * tdual b l))
  rw [map_sum] at e
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul σ, hσ, mul_comm]

/-- The identity part of a `K`-linear map is the map itself. -/
theorem semiPart_id_of_linear (b : Basis ι k K) {X : V →+ W} (hX : ∀ (κ : K) v, X (κ • v) = κ • X v)
    (v : V) : semiPart b (RingHom.id K) X v = X v := by
  simp only [semiPart, RingHom.id_apply, hX, smul_smul, ← Finset.sum_smul, sum_tdual_mul, one_smul]

/-- The parts commute with composition by `K`-linear maps. -/
theorem semiPart_comp (b : Basis ι k K) (σ : K →+* K) (X : V →+ W) {Y : W →+ W'}
    (hY : ∀ (κ : K) w, Y (κ • w) = κ • Y w) {Y' : V' →+ V} (hY' : ∀ (κ : K) v, Y' (κ • v) = κ • Y' v)
    (v : V') : semiPart b σ (Y.comp (X.comp Y')) v = Y (semiPart b σ X (Y' v)) := by
  simp only [semiPart, AddMonoidHom.comp_apply, hY', map_sum, hY]

theorem semiPart_comp_left (b : Basis ι k K) (σ : K →+* K) (X : V →+ W) {Y : W →+ W'}
    (hY : ∀ (κ : K) w, Y (κ • w) = κ • Y w) (v : V) :
    semiPart b σ (Y.comp X) v = Y (semiPart b σ X v) := by
  simp only [semiPart, AddMonoidHom.comp_apply, map_sum, hY]

theorem semiPart_comp_right (b : Basis ι k K) (σ : K →+* K) (X : V →+ W) {Y' : V' →+ V}
    (hY' : ∀ (κ : K) v, Y' (κ • v) = κ • Y' v) (v : V') :
    semiPart b σ (X.comp Y') v = semiPart b σ X (Y' v) := by
  simp only [semiPart, AddMonoidHom.comp_apply, hY']

end Semi

end Dual

/-! ### The Frobenius parts over the prime field -/

section Frob

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K] [CharP K p]
  [Algebra (ZMod p) K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

omit [Fintype K] in
theorem frob_fix (s : ℕ) (c : ZMod p) :
    iterateFrobenius K p s (algebraMap (ZMod p) K c) = algebraMap (ZMod p) K c := by
  rw [iterateFrobenius_def, ← map_pow, ZMod.pow_card_pow]

/-- **The Frobenius parts sum to the map** (over `F_p`). -/
theorem sum_semiPart_frob (b : Basis ι (ZMod p) K) {X : V →+ W} (hX : KLin (ZMod p) K X)
    (v : V) : ∑ s ∈ Finset.range (finrank (ZMod p) K), semiPart b (iterateFrobenius K p s) X v =
      X v := by
  simp only [semiPart, iterateFrobenius_def]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h := fun i => FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) K (tdual b i)
  simp only [Nat.card_zmod] at h
  simp_rw [← h]
  rw [Finset.sum_congr rfl fun i _ => (hX _ _).symm, ← map_sum]
  congr 1
  simp_rw [smul_smul, ← Finset.sum_smul]
  conv_rhs => rw [← one_smul K v]
  congr 1
  conv_rhs => rw [← sum_trace_smul b 1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_one, Algebra.smul_def]

end Frob

end GroupIso.W6Cl
