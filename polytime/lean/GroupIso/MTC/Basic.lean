import GroupIso.MTC.Lifting
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Matrix tuples, quadratic forms, and the `*`-algebra `F`

`def:quadratic-form-isometry`, `def:matrix-tuple-eq`, `def:quadratic-form-tuple-isometry` (the unlabelled
definition "Quadratic form isomorphism problem"), and the reduction of §4.2 (`linear:framework-reduction`).

* `MatTupleEquivalent`, `MatTupleConjugate`, `MatTupleCongruent` (**`def:matrix-tuple-eq`**);
  congruence is an equivalence relation, preserved by ring homomorphisms.
* `polyComp g A = g ∘ A` and `QFTupleIsometric` (`def:quadratic-form-tuple-isometry`, over any field);
  `def_quadratic_form_isometry` (**`def:quadratic-form-isometry`**) is its case `K = F_2`.
* `E n K = M(n, K) × M(n, K)` with the exchange-transpose involution `estar`, and
  `FAlg B = {(U, V) : U B_i = B_i V, U B_iᵗ = B_iᵗ V}` (main.tex (4.2)), a `*`-stable unital
  subalgebra; `radF B = rad F` (the Jacobson radical).
* The reduction of §4.2: a congruence `G` gives the augmented equivalence `(G, G^{-t})`
  (`augEquiv_of_congruent`); for an augmented equivalence `c = (L, R)`, the congruences are the
  `G` with `c⁻¹ (G, G^{-t}) ∈ F` (`congruent_iff_mem_FAlg`), and `h = c^* c` is a `*`-symmetric
  element of `F` (`starMul_mem_FAlg`).
-/

namespace GroupIso.MTC

open Matrix

section Tuples

variable {K : Type*} [CommRing K] {n : ℕ} {ι : Type*}

theorem GL_mul_inv (G : GL (Fin n) K) :
    (G : Matrix (Fin n) (Fin n) K) * ((G⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem GL_inv_mul (G : GL (Fin n) K) :
    ((G⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (G : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- **`def:matrix-tuple-eq`**, item 1: `A` and `B` are equivalent if
`A_i = L B_i R⁻¹` for some `L, R ∈ GL(n)`. -/
def MatTupleEquivalent (A B : ι → Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ L R : GL (Fin n) K, ∀ i,
    A i = (L : Matrix (Fin n) (Fin n) K) * B i * ((R⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)

/-- **`def:matrix-tuple-eq`**, item 2: `A` and `B` are conjugate if
`A_i = L B_i L⁻¹` for some `L ∈ GL(n)`. -/
def MatTupleConjugate (A B : ι → Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ L : GL (Fin n) K, ∀ i,
    A i = (L : Matrix (Fin n) (Fin n) K) * B i * ((L⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)

/-- **`def:matrix-tuple-eq`**, item 3: `A` and `B` are congruent if
`A_i = L B_i Lᵗ` for some `L ∈ GL(n)`. -/
def MatTupleCongruent (A B : ι → Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ L : GL (Fin n) K, ∀ i, A i = (L : Matrix (Fin n) (Fin n) K) * B i * (L : Matrix _ _ K)ᵀ

theorem MatTupleCongruent.refl (A : ι → Matrix (Fin n) (Fin n) K) : MatTupleCongruent A A :=
  ⟨1, fun i => by simp⟩

theorem MatTupleCongruent.symm {A B : ι → Matrix (Fin n) (Fin n) K}
    (h : MatTupleCongruent A B) : MatTupleCongruent B A := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L⁻¹, fun i => ?_⟩
  have h2 : (L : Matrix (Fin n) (Fin n) K)ᵀ *
      ((L⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = 1 := by
    rw [← transpose_mul, GL_inv_mul, transpose_one]
  rw [hL i]
  calc B i = (((L⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * L) * B i *
        ((L : Matrix (Fin n) (Fin n) K)ᵀ * ((L⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ) := by
        rw [GL_inv_mul, h2, one_mul, mul_one]
    _ = _ := by simp only [mul_assoc]

theorem MatTupleCongruent.trans {A B C : ι → Matrix (Fin n) (Fin n) K}
    (h₁ : MatTupleCongruent A B) (h₂ : MatTupleCongruent B C) : MatTupleCongruent A C := by
  obtain ⟨L, hL⟩ := h₁
  obtain ⟨M, hM⟩ := h₂
  exact ⟨L * M, fun i => by rw [hL i, hM i]; simp [transpose_mul, mul_assoc]⟩

/-- Matrix tuple congruence is an equivalence relation. -/
theorem matTupleCongruent_equivalence :
    Equivalence (MatTupleCongruent (K := K) (n := n) (ι := ι)) :=
  ⟨MatTupleCongruent.refl, MatTupleCongruent.symm, MatTupleCongruent.trans⟩

/-- Ring homomorphisms preserve congruence. -/
theorem MatTupleCongruent.map {K' : Type*} [CommRing K'] (φ : K →+* K')
    {A B : ι → Matrix (Fin n) (Fin n) K} (h : MatTupleCongruent A B) :
    MatTupleCongruent (fun i => (A i).map φ) (fun i => (B i).map φ) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨Matrix.GeneralLinearGroup.map φ L, fun i => ?_⟩
  dsimp only
  rw [hL i, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  rfl

end Tuples

section QuadraticForms

open MvPolynomial

variable {K : Type*} [CommRing K] {n : ℕ} {ι : Type*}

/-- `g ∘ A`: the polynomial `x ↦ g(A x)`, i.e. `x_i ↦ ∑_j a_{ij} x_j` (main.tex (1.1)). -/
noncomputable def polyComp (g : MvPolynomial (Fin n) K) (A : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (Fin n) K :=
  bind₁ (fun i => ∑ j, C (A i j) * X j) g

theorem polyComp_one (g : MvPolynomial (Fin n) K) : polyComp g 1 = g := by
  have : (fun i : Fin n => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply]
  rw [polyComp, this, bind₁_X_left, AlgHom.id_apply]

/-- `(g ∘ A) ∘ B = g ∘ (A B)`. -/
theorem polyComp_polyComp (g : MvPolynomial (Fin n) K) (A B : Matrix (Fin n) (Fin n) K) :
    polyComp (polyComp g A) B = polyComp g (A * B) := by
  have e : (fun i => bind₁ (fun j => ∑ k, C (B j k) * X k) (∑ j, C (A i j) * X j)) =
      fun i => ∑ k, C ((A * B) i k) * (X k : MvPolynomial (Fin n) K) := by
    funext i
    simp only [map_sum, map_mul, bind₁_C_right, bind₁_X_right, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp only [polyComp, bind₁_bind₁, e]

/-- Ring homomorphisms commute with `polyComp`. -/
theorem map_polyComp {K' : Type*} [CommRing K'] (φ : K →+* K') (g : MvPolynomial (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) :
    MvPolynomial.map φ (polyComp g A) = polyComp (MvPolynomial.map φ g) (A.map φ) := by
  simp only [polyComp, map_bind₁, map_sum, map_mul, map_C, map_X, Matrix.map_apply]

/-- Isometry of quadratic form tuples (`def:quadratic-form-tuple-isometry`, the unlabelled definition "Quadratic form
isomorphism problem", over a field `K = F_q`): `f_i = g_i ∘ A` for some `A ∈ GL(n)`. The paper
defines the relation on tuples of quadratic forms (homogeneous quadratic polynomials); the
predicate is stated for all polynomials, and quadratic forms are the instances of interest
(`IsQuadraticForm`). -/
def QFTupleIsometric (f g : ι → MvPolynomial (Fin n) K) : Prop :=
  ∃ A : GL (Fin n) K, ∀ i, f i = polyComp (g i) A

/-- A quadratic form: a homogeneous polynomial of degree `2`. -/
def IsQuadraticForm (f : MvPolynomial (Fin n) K) : Prop := MvPolynomial.IsHomogeneous f 2

/-- **`def:quadratic-form-isometry`**: isometry of tuples of quadratic forms over
`F_2`, `f_i = g_i ∘ A` for some `A ∈ GL(n, 2)`. -/
abbrev def_quadratic_form_isometry {n : ℕ} {ι : Type*} (f g : ι → MvPolynomial (Fin n) (ZMod 2)) :
    Prop :=
  QFTupleIsometric f g

theorem QFTupleIsometric.refl (f : ι → MvPolynomial (Fin n) K) : QFTupleIsometric f f :=
  ⟨1, fun i => (polyComp_one (f i)).symm⟩

theorem QFTupleIsometric.symm {f g : ι → MvPolynomial (Fin n) K} (h : QFTupleIsometric f g) :
    QFTupleIsometric g f := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A⁻¹, fun i => ?_⟩
  rw [hA i, polyComp_polyComp, ← Units.val_mul, mul_inv_cancel, Units.val_one, polyComp_one]

theorem QFTupleIsometric.trans {f g k : ι → MvPolynomial (Fin n) K} (h₁ : QFTupleIsometric f g)
    (h₂ : QFTupleIsometric g k) : QFTupleIsometric f k := by
  obtain ⟨A, hA⟩ := h₁
  obtain ⟨B, hB⟩ := h₂
  exact ⟨B * A, fun i => by rw [hA i, hB i, polyComp_polyComp, Units.val_mul]⟩

/-- Ring homomorphisms preserve isometry. -/
theorem QFTupleIsometric.map {K' : Type*} [CommRing K'] (φ : K →+* K')
    {f g : ι → MvPolynomial (Fin n) K} (h : QFTupleIsometric f g) :
    QFTupleIsometric (fun i => MvPolynomial.map φ (f i)) (fun i => MvPolynomial.map φ (g i)) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨Matrix.GeneralLinearGroup.map φ A, fun i => by
    dsimp only; rw [hA i, map_polyComp]; rfl⟩

end QuadraticForms

section StarAlgebra

variable (n : ℕ) (K : Type*) [CommRing K]

/-- The algebra `E = M(n, K) × M(n, K)` with componentwise operations (`linear:framework-reduction`). -/
abbrev E : Type _ := Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K

/-- The exchange-transpose involution `(U, V)^* = (Vᵗ, Uᵗ)` of `E` (`linear:framework-reduction`). -/
def estar : KInvolution K (E n K) where
  toLin :=
    { toFun := fun x => (x.2ᵀ, x.1ᵀ)
      map_add' := fun x y => by simp [transpose_add]
      map_smul' := fun r x => Prod.ext (transpose_smul r x.2) (transpose_smul r x.1) }
  map_mul' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul, Prod.snd_mul, transpose_mul,
      Prod.mk_mul_mk]
  invol' x := by simp

variable {n K}

@[simp] theorem estar_apply (x : E n K) : estar n K x = (x.2ᵀ, x.1ᵀ) := rfl

variable {ι : Type*}

/-- `F = {(U, V) ∈ E : U B_i = B_i V, U B_iᵗ = B_iᵗ V for every i}` (main.tex (4.2)), a unital
subalgebra of `E`. -/
def FAlg (B : ι → Matrix (Fin n) (Fin n) K) : Subalgebra K (E n K) where
  carrier := {x | ∀ i, x.1 * B i = B i * x.2 ∧ x.1 * (B i)ᵀ = (B i)ᵀ * x.2}
  mul_mem' {x y} hx hy i := by
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.snd_mul]
      rw [mul_assoc, (hy i).1, ← mul_assoc, (hx i).1, mul_assoc]
    · simp only [Prod.fst_mul, Prod.snd_mul]
      rw [mul_assoc, (hy i).2, ← mul_assoc, (hx i).2, mul_assoc]
  one_mem' i := by simp
  add_mem' {x y} hx hy i := by
    simp only [Prod.fst_add, Prod.snd_add, add_mul, mul_add, (hx i).1, (hy i).1, (hx i).2,
      (hy i).2, and_self]
  zero_mem' i := by simp
  algebraMap_mem' r i := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one,
      Prod.snd_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, and_self]

theorem mem_FAlg {B : ι → Matrix (Fin n) (Fin n) K} {x : E n K} :
    x ∈ FAlg B ↔ ∀ i, x.1 * B i = B i * x.2 ∧ x.1 * (B i)ᵀ = (B i)ᵀ * x.2 := Iff.rfl

/-- `F^* = F` (`linear:framework-reduction`). -/
theorem estar_mem_FAlg {B : ι → Matrix (Fin n) (Fin n) K} {x : E n K} (hx : x ∈ FAlg B) :
    estar n K x ∈ FAlg B := by
  intro i
  obtain ⟨h1, h2⟩ := hx i
  refine ⟨?_, ?_⟩
  · have := congrArg transpose h2
    simp only [transpose_mul, transpose_transpose] at this
    simpa using this.symm
  · have := congrArg transpose h1
    simp only [transpose_mul] at this
    simpa using this.symm

/-- `rad F`, the Jacobson radical of `F`, as a subspace of `E`. -/
def radF (B : ι → Matrix (Fin n) (Fin n) K) : Submodule K (E n K) :=
  ((Ring.jacobson (FAlg B)).restrictScalars K).map (FAlg B).val.toLinearMap

end StarAlgebra

section Reduction

variable {K : Type*} [CommRing K] {n : ℕ} {ι : Type*}

local notation "M" => Matrix (Fin n) (Fin n) K

/-- A congruence `A_i = G B_i Gᵗ` gives the solution `(L, R) = (G, G^{-t})` of the augmented
equivalence `L B_i = A_i R`, `L B_iᵗ = A_iᵗ R` (main.tex (4.1) at `linear:augmented-equivalence`, and `linear:framework-reduction`). -/
theorem augEquiv_of_congruent {A B : ι → M} {G : GL (Fin n) K}
    (hG : ∀ i, A i = (G : M) * B i * (G : M)ᵀ) (i : ι) :
    (G : M) * B i = A i * ((((G⁻¹ : GL (Fin n) K)) : M))ᵀ ∧ (G : M) * (B i)ᵀ = (A i)ᵀ * ((((G⁻¹ : GL (Fin n) K)) : M))ᵀ := by
  have h : (G : M)ᵀ * ((((G⁻¹ : GL (Fin n) K)) : M))ᵀ = 1 := by rw [← transpose_mul, GL_inv_mul, transpose_one]
  refine ⟨?_, ?_⟩
  · rw [hG i, mul_assoc, h, mul_one]
  · rw [hG i, transpose_mul, transpose_mul, transpose_transpose, mul_assoc, mul_assoc, h,
      mul_one]

/-- For a solution `c = (L, R)` of the augmented equivalence (main.tex (4.1)), the congruences
`A_i = G B_i Gᵗ` are exactly the `G ∈ GL(n)` with `c⁻¹ (G, G^{-t}) ∈ F` (`linear:framework-reduction`). -/
theorem congruent_iff_mem_FAlg {A B : ι → M} {L R : GL (Fin n) K}
    (hc : ∀ i, (L : M) * B i = A i * R ∧ (L : M) * (B i)ᵀ = (A i)ᵀ * R) (G : GL (Fin n) K) :
    (∀ i, A i = (G : M) * B i * (G : M)ᵀ) ↔
      ((((((L⁻¹ : GL (Fin n) K)) : M)) * G, ((((R⁻¹ : GL (Fin n) K)) : M)) * ((((G⁻¹ : GL (Fin n) K)) : M))ᵀ) : E n K) ∈ FAlg B := by
  have hB1 : ∀ i, B i * ((((R⁻¹ : GL (Fin n) K)) : M)) = ((((L⁻¹ : GL (Fin n) K)) : M)) * A i := fun i => by
    calc B i * ((((R⁻¹ : GL (Fin n) K)) : M)) = (((((L⁻¹ : GL (Fin n) K)) : M)) * (L : M)) * B i * ((((R⁻¹ : GL (Fin n) K)) : M)) := by rw [GL_inv_mul, one_mul]
      _ = ((((L⁻¹ : GL (Fin n) K)) : M)) * ((L : M) * B i) * ((((R⁻¹ : GL (Fin n) K)) : M)) := by simp only [mul_assoc]
      _ = ((((L⁻¹ : GL (Fin n) K)) : M)) * A i := by rw [(hc i).1, mul_assoc, mul_assoc, GL_mul_inv, mul_one]
  have hB2 : ∀ i, (B i)ᵀ * ((((R⁻¹ : GL (Fin n) K)) : M)) = ((((L⁻¹ : GL (Fin n) K)) : M)) * (A i)ᵀ := fun i => by
    calc (B i)ᵀ * ((((R⁻¹ : GL (Fin n) K)) : M)) = (((((L⁻¹ : GL (Fin n) K)) : M)) * (L : M)) * (B i)ᵀ * ((((R⁻¹ : GL (Fin n) K)) : M)) := by rw [GL_inv_mul, one_mul]
      _ = ((((L⁻¹ : GL (Fin n) K)) : M)) * ((L : M) * (B i)ᵀ) * ((((R⁻¹ : GL (Fin n) K)) : M)) := by simp only [mul_assoc]
      _ = ((((L⁻¹ : GL (Fin n) K)) : M)) * (A i)ᵀ := by rw [(hc i).2, mul_assoc, mul_assoc, GL_mul_inv, mul_one]
  have hT : (G : M)ᵀ * ((((G⁻¹ : GL (Fin n) K)) : M))ᵀ = 1 := by rw [← transpose_mul, GL_inv_mul, transpose_one]
  constructor
  · intro hG i
    obtain ⟨e1, e2⟩ := augEquiv_of_congruent hG i
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc, hB1, mul_assoc, mul_assoc, ← e1]
    · rw [← mul_assoc, hB2, mul_assoc, mul_assoc, ← e2]
  · intro hF i
    have e := (hF i).1
    simp only at e
    rw [← mul_assoc, hB1, mul_assoc, mul_assoc] at e
    -- `e : L⁻¹ (G B_i) = L⁻¹ (A_i G^{-t})`
    have e' : (G : M) * B i = A i * ((((G⁻¹ : GL (Fin n) K)) : M))ᵀ := by
      have := congrArg (fun X => (L : M) * X) e
      simpa only [← mul_assoc, GL_mul_inv, one_mul] using this
    calc A i = A i * (((((G⁻¹ : GL (Fin n) K)) : M))ᵀ * (G : M)ᵀ) := by
          rw [← transpose_mul, GL_mul_inv, transpose_one, mul_one]
      _ = (G : M) * B i * (G : M)ᵀ := by rw [e', mul_assoc]

/-- For a solution `c = (L, R)` of the augmented equivalence, `h = c^* c = (Rᵗ L, Lᵗ R)` lies in
`F` and satisfies `h^* = h` (`linear:framework-reduction`). -/
theorem starMul_mem_FAlg {A B : ι → M} {L R : M}
    (hc : ∀ i, L * B i = A i * R ∧ L * (B i)ᵀ = (A i)ᵀ * R) :
    estar n K (L, R) * (L, R) ∈ FAlg B ∧
      estar n K (estar n K (L, R) * (L, R)) = estar n K (L, R) * (L, R) := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hc i
    have h1' : (B i)ᵀ * Lᵀ = Rᵀ * (A i)ᵀ := by
      have := congrArg transpose h1; simpa [transpose_mul] using this
    have h2' : B i * Lᵀ = Rᵀ * A i := by
      have := congrArg transpose h2; simpa [transpose_mul] using this
    simp only [estar_apply, Prod.mk_mul_mk]
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, h1, ← mul_assoc, ← h2', mul_assoc]
    · rw [mul_assoc, h2, ← mul_assoc, ← h1', mul_assoc]
  · simp [transpose_mul]

end Reduction

end GroupIso.MTC
