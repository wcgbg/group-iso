import GroupIso.Classical.Duality
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Tactic.NoncommRing

/-!
# Dual right ideals, primitive idempotents and indecomposable injectives

The duality paragraph of the §6 preliminaries (`family:cogenerators`) in full generality; the
special case `e = 1` and the cogenerator consequence are in `Duality.lean`.

* **Equation `family:dual-right-evaluation`** (`family:cogenerators`) for an arbitrary idempotent
  `e`: `DualIdeal F A e` is `D(eA) = Hom_F(eA, F)` with `(a f)(b) = f(b a)`;
  `family_dual_right_evaluation_idem : Hom_A(M, D(eA)) ≅ D(eM)`, `f ↦ (x ↦ f(x)(e))`, with inverse
  `ℓ ↦ (m ↦ (b ↦ ℓ(b m)))`; `dualIdeal_injective`: `D(eA)` is injective.
* **Lifting idempotents** (`family:cogenerators`): `idem_lift_identities` (`y = 3x² - 2x³` satisfies
  `y - x = -(2x - 1)(x² - x)` and `y² - y = (x² - x)²(4x² - 4x - 3)`) and `idem_lift_iterate`
  (iterating `x ↦ 3x² - 2x³` from `x` with `x² - x` in a nil left ideal `J` reaches an idempotent
  congruent to `x` modulo `J`).
* **Primitive decomposition** (`family:cogenerators`): `exists_primitive_decomposition`, a complete
  family of orthogonal primitive idempotents, and `dualReg_equiv_pi : D(A) ≅ ⊕_i D(e_i A)`.
* **Indecomposable injectives** (`family:cogenerators`): `dualIdeal_indecomposable` (`D(eA)` is
  indecomposable for `e` primitive); `uniform_of_injective_indecomposable` and
  `socle_of_injective_indecomposable` (an indecomposable finite-dimensional injective module has a
  simple essential socle; in particular `dualIdeal_socle`); `simple_embeds_dualIdeal` (each simple
  module is the socle of some `D(e_i A)`); `injective_indecomposable_classification` (every
  indecomposable injective module is isomorphic to some `D(e_i A)`).

The paper obtains the primitive decomposition by lifting the diagonal matrix units of
`A / rad A`; we obtain it by splitting non-primitive idempotents, by induction on `dim eA`, which
needs neither Wedderburn's theorem nor the radical. The paper proves essentiality of the socle of
`D(e_i A)` from the dual description of `e_i A / e_i rad A`; we prove that every finite-dimensional
indecomposable injective module is uniform (Fitting's lemma applied to an extended projection),
which gives the simple essential socle of `D(e_i A)` and of every indecomposable injective. The
comparison argument of `family:cogenerators` extends `S → D(e_i A)` to `I` and uses uniformity
of `I`. `F4Inj/Socle.lean` identifies the socle with the annihilator of `e_i rad A`
(`dualIdeal_socle_eq_ann`). `F4Inj/Lifting.lean` lifts a family of diagonal matrix units from
the quotient to primitive idempotents.
-/

namespace GroupIso.Classical

open Module

/-! ## Dual right ideals -/

section DualIdeal

variable (F : Type*) {A : Type*} [Field F] [Ring A] [Algebra F A]

/-- The right ideal `eA`, as an `F`-subspace of `A`. -/
def rightIdeal (e : A) : Submodule F A := LinearMap.range (LinearMap.mulLeft F e)

variable {F}

theorem mem_rightIdeal_iff {e : A} (he : IsIdempotentElem e) {b : A} :
    b ∈ rightIdeal F e ↔ e * b = b := by
  constructor
  · rintro ⟨c, rfl⟩
    show e * (e * c) = e * c
    rw [← mul_assoc, he.eq]
  · intro h
    exact ⟨b, h⟩

theorem mul_mem_rightIdeal (e : A) (b : A) : e * b ∈ rightIdeal F e := ⟨b, rfl⟩

theorem mem_rightIdeal_mul {e b : A} (hb : b ∈ rightIdeal F e) (a : A) :
    b * a ∈ rightIdeal F e := by
  obtain ⟨c, rfl⟩ := hb
  exact ⟨c * a, by simp [mul_assoc]⟩

/-- Right multiplication by `a` on `eA`. -/
def rightIdealMulRight (e a : A) : rightIdeal F e →ₗ[F] rightIdeal F e where
  toFun b := ⟨b * a, mem_rightIdeal_mul b.2 a⟩
  map_add' b c := Subtype.ext (add_mul _ _ _)
  map_smul' c b := Subtype.ext (by simp)

variable (F)

/-- `D(eA) = Hom_F(eA, F)` (`family:cogenerators`), carrying the left `A`-action `(a f)(b) = f(b a)`. -/
def DualIdeal (e : A) : Type _ := Module.Dual F (rightIdeal F e)

instance (e : A) : AddCommGroup (DualIdeal F e) :=
  inferInstanceAs (AddCommGroup (Module.Dual F (rightIdeal F e)))

instance (e : A) : Module F (DualIdeal F e) :=
  inferInstanceAs (Module F (Module.Dual F (rightIdeal F e)))

variable {F}

/-- The functional underlying an element of `D(eA)`. -/
def DualIdeal.toDual {e : A} (f : DualIdeal F e) : Module.Dual F (rightIdeal F e) := f

/-- A functional on `eA`, viewed in `D(eA)`. -/
def DualIdeal.ofDual {e : A} (f : Module.Dual F (rightIdeal F e)) : DualIdeal F e := f

@[simp] theorem DualIdeal.toDual_ofDual {e : A} (f : Module.Dual F (rightIdeal F e)) :
    (DualIdeal.ofDual f).toDual = f := rfl

theorem DualIdeal.ext {e : A} {f g : DualIdeal F e} (h : ∀ b, f.toDual b = g.toDual b) : f = g := by
  change f.toDual = g.toDual
  exact LinearMap.ext h

@[simp] theorem DualIdeal.add_apply {e : A} (f g : DualIdeal F e) (b : rightIdeal F e) :
    (f + g).toDual b = f.toDual b + g.toDual b := rfl

@[simp] theorem DualIdeal.zero_apply {e : A} (b : rightIdeal F e) :
    (0 : DualIdeal F e).toDual b = 0 := rfl

@[simp] theorem DualIdeal.fsmul_apply {e : A} (c : F) (f : DualIdeal F e) (b : rightIdeal F e) :
    (c • f).toDual b = c * f.toDual b := rfl

instance (e : A) : SMul A (DualIdeal F e) :=
  ⟨fun a f => DualIdeal.ofDual (f.toDual ∘ₗ rightIdealMulRight e a)⟩

/-- `(a f)(b) = f(b a)` (`family:cogenerators`). -/
@[simp] theorem DualIdeal.smul_apply {e : A} (a : A) (f : DualIdeal F e) (b : rightIdeal F e) :
    (a • f).toDual b = f.toDual ⟨b * a, mem_rightIdeal_mul b.2 a⟩ := rfl

instance (e : A) : Module A (DualIdeal F e) where
  one_smul f := DualIdeal.ext fun b => by simp
  mul_smul x y f := DualIdeal.ext fun b => by simp [mul_assoc]
  smul_zero a := DualIdeal.ext fun b => by simp
  smul_add a f g := DualIdeal.ext fun b => by simp
  add_smul x y f := DualIdeal.ext fun b => by
    simp only [DualIdeal.smul_apply, DualIdeal.add_apply]
    rw [← map_add]; congr 1; exact Subtype.ext (mul_add _ _ _)
  zero_smul f := DualIdeal.ext fun b => by
    simp only [DualIdeal.smul_apply, DualIdeal.zero_apply]
    rw [show (⟨(b : A) * 0, _⟩ : rightIdeal F e) = 0 from Subtype.ext (mul_zero _), map_zero]

instance (e : A) : IsScalarTower F A (DualIdeal F e) where
  smul_assoc c a f := DualIdeal.ext fun b => by
    simp only [DualIdeal.smul_apply, DualIdeal.fsmul_apply]
    have h : (⟨(b : A) * (c • a), mem_rightIdeal_mul b.2 (c • a)⟩ : rightIdeal F e) =
        c • ⟨(b : A) * a, mem_rightIdeal_mul b.2 a⟩ :=
      Subtype.ext (by simp [Algebra.mul_smul_comm])
    rw [h, map_smul, smul_eq_mul]

variable {M : Type*} [AddCommGroup M] [Module A M] [Module F M] [IsScalarTower F A M]

variable (F) in
/-- `m ↦ e m`, as an `F`-linear map. -/
def smulLin (e : A) : M →ₗ[F] M where
  toFun m := e • m
  map_add' := smul_add e
  map_smul' c m := smul_comm e c m

variable (F) in
/-- The subspace `eM` of `M`. -/
def idemPart (e : A) : Submodule F M := LinearMap.range (smulLin (M := M) F e)

theorem smul_mem_idemPart (e : A) (m : M) : e • m ∈ idemPart F e := ⟨m, rfl⟩

theorem idem_smul_of_mem {e : A} (he : IsIdempotentElem e) {x : M} (hx : x ∈ idemPart F e) :
    e • x = x := by
  obtain ⟨m, rfl⟩ := hx
  show e • e • m = e • m
  rw [← mul_smul, he.eq]

theorem smul_mem_idemPart_of_mem {e b : A} (hb : b ∈ rightIdeal F e) (m : M) :
    b • m ∈ idemPart F e := by
  obtain ⟨c, rfl⟩ := hb
  exact ⟨c • m, by simp [smulLin, mul_smul]⟩

/-- The map `m ↦ (b ↦ ℓ(b m))`, `b ∈ eA` (`family:dual-right-evaluation`). -/
def dualIdealLift (e : A) (ℓ : Module.Dual F (idemPart F e : Submodule F M)) :
    M →ₗ[A] DualIdeal F e where
  toFun m := DualIdeal.ofDual
    { toFun := fun b => ℓ ⟨(b : A) • m, smul_mem_idemPart_of_mem b.2 m⟩
      map_add' := fun b b' => by rw [← map_add]; congr 1; exact Subtype.ext (add_smul _ _ _)
      map_smul' := fun c b => by
        rw [RingHom.id_apply, ← map_smul]; congr 1
        exact Subtype.ext (by simp [smul_assoc]) }
  map_add' m m' := DualIdeal.ext fun b => by
    simp only [DualIdeal.toDual_ofDual, LinearMap.coe_mk, AddHom.coe_mk, DualIdeal.add_apply]
    rw [← map_add]; congr 1; exact Subtype.ext (smul_add _ _ _)
  map_smul' a m := DualIdeal.ext fun b => by
    simp only [DualIdeal.toDual_ofDual, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      DualIdeal.smul_apply]
    congr 1; exact Subtype.ext (by simp [mul_smul])

@[simp] theorem dualIdealLift_apply (e : A) (ℓ : Module.Dual F (idemPart F e : Submodule F M))
    (m : M) (b : rightIdeal F e) :
    (dualIdealLift e ℓ m).toDual b = ℓ ⟨(b : A) • m, smul_mem_idemPart_of_mem b.2 m⟩ := rfl

/-- The evaluation `f ↦ (x ↦ f(x)(e))` of equation `family:dual-right-evaluation`. -/
def dualIdealEval {e : A} (f : M →ₗ[A] DualIdeal F e) : Module.Dual F (idemPart F e : Submodule F M)
    where
  toFun x := (f x).toDual ⟨e, ⟨1, mul_one e⟩⟩
  map_add' x y := by simp
  map_smul' c x := by
    simp only [SetLike.val_smul, LinearMap.map_smul_of_tower, DualIdeal.fsmul_apply,
      RingHom.id_apply, smul_eq_mul]

@[simp] theorem dualIdealEval_apply {e : A} (f : M →ₗ[A] DualIdeal F e)
    (x : idemPart F e) : dualIdealEval f x = (f x).toDual ⟨e, ⟨1, mul_one e⟩⟩ := rfl

/-- **Equation `family:dual-right-evaluation`** (`family:cogenerators`) for an arbitrary idempotent
`e` of a (unital) algebra `A` over a field `F`: `Hom_A(M, D(eA)) ≅ D(eM)` by `f ↦ (x ↦ f(x)(e))`,
with inverse `ℓ ↦ (m ↦ (b ↦ ℓ(b m)))` for `b ∈ eA`. (`family_dual_right_evaluation` is the case
`e = 1`.) -/
def family_dual_right_evaluation_idem {e : A} (he : IsIdempotentElem e) :
    (M →ₗ[A] DualIdeal F e) ≃ₗ[F] Module.Dual F (idemPart F e : Submodule F M) where
  toFun := dualIdealEval
  invFun := dualIdealLift e
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp
  left_inv f := by
    ext m
    refine DualIdeal.ext fun b => ?_
    simp only [dualIdealLift_apply, dualIdealEval_apply, map_smul, DualIdeal.smul_apply]
    congr 1
    exact Subtype.ext ((mem_rightIdeal_iff he).1 b.2)
  right_inv ℓ := by
    ext x
    simp only [dualIdealEval_apply, dualIdealLift_apply]
    congr 1
    exact Subtype.ext (idem_smul_of_mem he x.2)

@[simp] theorem family_dual_right_evaluation_idem_apply {e : A} (he : IsIdempotentElem e)
    (f : M →ₗ[A] DualIdeal F e) (x : idemPart F e) :
    family_dual_right_evaluation_idem he f x = (f x).toDual ⟨e, ⟨1, mul_one e⟩⟩ := rfl

@[simp] theorem family_dual_right_evaluation_idem_symm_apply {e : A} (he : IsIdempotentElem e)
    (ℓ : Module.Dual F (idemPart F e : Submodule F M)) (m : M) (b : rightIdeal F e) :
    ((family_dual_right_evaluation_idem he).symm ℓ m).toDual b =
      ℓ ⟨(b : A) • m, smul_mem_idemPart_of_mem b.2 m⟩ := rfl

/-- Restriction `D(A) → D(eA)`, `f ↦ f|_{eA}`. -/
def dualRegRestrict (e : A) : DualReg F A →ₗ[A] DualIdeal F e where
  toFun f := DualIdeal.ofDual (f.toDual ∘ₗ (rightIdeal F e).subtype)
  map_add' _ _ := DualIdeal.ext fun _ => rfl
  map_smul' _ _ := DualIdeal.ext fun _ => rfl

@[simp] theorem dualRegRestrict_apply (e : A) (f : DualReg F A) (b : rightIdeal F e) :
    (dualRegRestrict e f).toDual b = f.toDual b := rfl

/-- `D(eA) → D(A)`, `g ↦ (b ↦ g(e b))`. -/
def dualIdealInclude (e : A) : DualIdeal F e →ₗ[A] DualReg F A where
  toFun g := DualReg.ofDual
    { toFun := fun b => g.toDual ⟨e * b, mul_mem_rightIdeal e b⟩
      map_add' := fun b b' => by rw [← map_add]; congr 1; exact Subtype.ext (mul_add _ _ _)
      map_smul' := fun c b => by
        have h : (⟨e * (c • b), mul_mem_rightIdeal e (c • b)⟩ : rightIdeal F e) =
            c • ⟨e * b, mul_mem_rightIdeal e b⟩ := Subtype.ext (by simp)
        rw [RingHom.id_apply, h, map_smul, smul_eq_mul] }
  map_add' _ _ := DualReg.ext fun _ => rfl
  map_smul' a g := DualReg.ext fun b => by
    simp only [DualReg.toDual_ofDual, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      DualIdeal.smul_apply, DualReg.smul_apply]
    congr 1; exact Subtype.ext (mul_assoc _ _ _)

@[simp] theorem dualIdealInclude_apply (e : A) (g : DualIdeal F e) (b : A) :
    (dualIdealInclude e g).toDual b = g.toDual ⟨e * b, mul_mem_rightIdeal e b⟩ := rfl

theorem dualRegRestrict_include {e : A} (he : IsIdempotentElem e) (g : DualIdeal F e) :
    dualRegRestrict e (dualIdealInclude e g) = g := by
  refine DualIdeal.ext fun b => ?_
  simp only [dualRegRestrict_apply, dualIdealInclude_apply]
  congr 1
  exact Subtype.ext ((mem_rightIdeal_iff he).1 b.2)

end DualIdeal

section DualIdealInj

variable {F A : Type} [Field F] [Ring A] [Algebra F A]

/-- **`D(eA)` is injective** (`family:cogenerators`), for every idempotent `e`. (The paper extends a
functional from `eM` to `eM'` through equation `family:dual-right-evaluation`; here `D(eA)` is a
retract of the injective module `D(A)`.) -/
theorem dualIdeal_injective {e : A} (he : IsIdempotentElem e) :
    Module.Injective A (DualIdeal F e) := by
  have : Module.Injective A (DualReg F A) := dualReg_injective
  exact injective_of_retract (dualIdealInclude e) (dualRegRestrict e) (dualRegRestrict_include he)

end DualIdealInj

/-! ## Lifting idempotents (`family:cogenerators`) -/

section Lifting

variable {R : Type*} [Ring R]

/-- The lifting step `y = 3x² - 2x³` of `family:cogenerators`. -/
def idemLiftStep (x : R) : R := 3 * x ^ 2 - 2 * x ^ 3

/-- **The lifting identities** (`family:cogenerators`): for `y = 3x² - 2x³`,
`y - x = -(2x - 1)(x² - x)` (so `y - x ∈ J` when `x² - x ∈ J`) and
`y² - y = (x² - x)²(4x² - 4x - 3)`. -/
theorem idem_lift_identities (x : R) :
    idemLiftStep x - x = -((2 * x - 1) * (x ^ 2 - x)) ∧
      idemLiftStep x ^ 2 - idemLiftStep x = (x ^ 2 - x) ^ 2 * (4 * x ^ 2 - 4 * x - 3) := by
  constructor <;> (simp only [idemLiftStep]; noncomm_ring)

/-- The integer polynomial computing the `k`-th iterate of `idemLiftStep`. -/
noncomputable def idemLiftPoly : ℕ → Polynomial ℤ
  | 0 => Polynomial.X
  | k + 1 => 3 * idemLiftPoly k ^ 2 - 2 * idemLiftPoly k ^ 3

theorem aeval_idemLiftPoly (x : R) (k : ℕ) :
    Polynomial.aeval x (idemLiftPoly k) = idemLiftStep^[k] x := by
  induction k with
  | zero => simp [idemLiftPoly]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, idemLiftPoly]
    simp only [idemLiftStep, map_sub, map_mul, map_pow, map_ofNat]

theorem idemLiftPoly_dvd (k : ℕ) :
    (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ) ^ (2 ^ k) ∣
        idemLiftPoly k ^ 2 - idemLiftPoly k ∧
      (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ) ∣ idemLiftPoly k - Polynomial.X := by
  induction k with
  | zero => exact ⟨by simp [idemLiftPoly], by simp [idemLiftPoly]⟩
  | succ k ih =>
    obtain ⟨⟨q, hq⟩, ⟨r, hr⟩⟩ := ih
    set P := idemLiftPoly k
    have e1 : idemLiftPoly (k + 1) ^ 2 - idemLiftPoly (k + 1) =
        (P ^ 2 - P) ^ 2 * (4 * P ^ 2 - 4 * P - 3) := by simp only [idemLiftPoly, P]; ring
    have e2 : idemLiftPoly (k + 1) - Polynomial.X =
        (P - Polynomial.X) - (2 * P - 1) * (P ^ 2 - P) := by simp only [idemLiftPoly, P]; ring
    refine ⟨?_, ?_⟩
    · rw [e1, hq]
      exact ⟨q ^ 2 * (4 * P ^ 2 - 4 * P - 3), by ring⟩
    · rw [e2, hr, hq]
      exact ⟨r - (2 * P - 1) * (Polynomial.X ^ 2 - Polynomial.X) ^ (2 ^ k - 1) * q, by
        have : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ) ^ 2 ^ k =
            (Polynomial.X ^ 2 - Polynomial.X) * (Polynomial.X ^ 2 - Polynomial.X) ^ (2 ^ k - 1) := by
          rw [← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := k); omega
        rw [this]; ring⟩

/-- **Lifting idempotents** (`family:cogenerators`): if `J` is a left ideal of a ring consisting of
nilpotent elements (e.g. the nilpotent radical of a finite-dimensional algebra) and `x² - x ∈ J`,
then iterating `x ↦ 3x² - 2x³` reaches, after finitely many steps, an idempotent `y` with
`y - x ∈ J`. -/
theorem idem_lift_iterate (J : Submodule R R) (hJ : ∀ a ∈ J, IsNilpotent a) (x : R)
    (hx : x ^ 2 - x ∈ J) :
    ∃ k : ℕ, IsIdempotentElem (idemLiftStep^[k] x) ∧ idemLiftStep^[k] x - x ∈ J := by
  obtain ⟨N, hN⟩ := hJ _ hx
  refine ⟨N, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := (idemLiftPoly_dvd N).1
    have h := congrArg (Polynomial.aeval x) hq
    simp only [map_sub, map_pow, map_mul, aeval_idemLiftPoly, Polynomial.aeval_X] at h
    have hle : N ≤ 2 ^ N := (Nat.lt_two_pow_self).le
    rw [← Nat.sub_add_cancel hle, pow_add, hN, mul_zero, zero_mul] at h
    rw [IsIdempotentElem, ← sub_eq_zero, ← pow_two, h]
  · obtain ⟨r, hr⟩ := (idemLiftPoly_dvd N).2
    have h := congrArg (Polynomial.aeval x) hr
    simp only [map_sub, map_pow, map_mul, aeval_idemLiftPoly, Polynomial.aeval_X] at h
    have hc := (Commute.all (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ) r).map
      (Polynomial.aeval x)
    rw [map_sub, map_pow, Polynomial.aeval_X] at hc
    rw [h, hc.eq]
    exact J.smul_mem _ hx

end Lifting

/-! ## Primitive idempotents and the decomposition of `D(A)` (`family:cogenerators`) -/

section Primitive

/-- A **primitive idempotent**: a nonzero idempotent `e` such that the only idempotents of the
corner `eAe` are `0` and `e` (equivalently, `e` is not a sum of two nonzero orthogonal
idempotents). -/
def IsPrimitiveIdem {A : Type*} [Ring A] (e : A) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ f : A, IsIdempotentElem f → e * f = f → f * e = f → f = 0 ∨ f = e

theorem OrthogonalIdempotents.sum_mul_self' {A ι : Type*} [Ring A] [Fintype ι] {f : ι → A}
    (ho : OrthogonalIdempotents f) (i : ι) : (∑ j, f j) * f i = f i := by
  classical
  simp [Finset.sum_mul, ho.mul_eq]

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- Every idempotent of a finite-dimensional algebra is a sum of finitely many pairwise orthogonal
primitive idempotents (by induction on `dim eA`, splitting a non-primitive idempotent). -/
theorem exists_primitive_sum [FiniteDimensional F A] (e : A) (he : IsIdempotentElem e) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → A), OrthogonalIdempotents f ∧ ∑ i, f i = e ∧
      ∀ i, IsPrimitiveIdem (f i) := by
  classical
  suffices h : ∀ n : ℕ, ∀ e : A, IsIdempotentElem e → finrank F (rightIdeal F e) = n →
      ∃ (ι : Type) (_ : Fintype ι) (f : ι → A), OrthogonalIdempotents f ∧ ∑ i, f i = e ∧
        ∀ i, IsPrimitiveIdem (f i) from h _ e he rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e he hn
  by_cases h0 : e = 0
  · exact ⟨Empty, inferInstance, Empty.elim, ⟨fun i => i.elim, fun i => i.elim⟩, by simp [h0],
      fun i => i.elim⟩
  by_cases hp : IsPrimitiveIdem e
  · exact ⟨Unit, inferInstance, fun _ => e,
      ⟨fun _ => he, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩, by simp, fun _ => hp⟩
  have hsplit : ∃ f : A, IsIdempotentElem f ∧ e * f = f ∧ f * e = f ∧ f ≠ 0 ∧ f ≠ e := by
    by_contra hno
    push Not at hno
    exact hp ⟨he, h0, fun f hf hef hfe => by
      by_cases hf0 : f = 0
      · exact Or.inl hf0
      · exact Or.inr (hno f hf hef hfe hf0)⟩
  obtain ⟨f, hf, hef, hfe, hf0, hfe'⟩ := hsplit
  set g := e - f with hgdef
  have hg : IsIdempotentElem g := by
    simp only [IsIdempotentElem, hgdef, sub_mul, mul_sub, he.eq, hef, hfe, hf.eq]; abel
  have heg : e * g = g := by simp only [hgdef, mul_sub, he.eq, hef]
  have hge : g * e = g := by simp only [hgdef, sub_mul, he.eq, hfe]
  have hfg : f * g = 0 := by simp only [hgdef, mul_sub, hfe, hf.eq, sub_self]
  have hgf : g * f = 0 := by simp only [hgdef, sub_mul, hef, hf.eq, sub_self]
  have hg0 : g ≠ e := fun h => hf0 (by
    have : e - f = e := h
    have := congrArg (fun z => e - z) this
    simpa using this)
  have hg1 : g ≠ 0 := fun h => hfe' (sub_eq_zero.1 h).symm
  have hlt : ∀ c : A, IsIdempotentElem c → e * c = c → c * e = c → c ≠ e →
      finrank F (rightIdeal F c) < n := by
    intro c hc hec hce hne
    rw [← hn]
    apply Submodule.finrank_lt_finrank_of_lt
    rw [IsConcreteLE.lt_iff_le_and_exists]
    refine ⟨?_, e, ⟨1, mul_one e⟩, ?_⟩
    · rintro _ ⟨b, rfl⟩
      exact ⟨c * b, by simp [LinearMap.mulLeft_apply, ← mul_assoc, hec]⟩
    · rintro ⟨b, hb⟩
      simp only [LinearMap.mulLeft_apply] at hb
      apply hne
      calc c = c * e := hce.symm
        _ = c * (c * b) := by rw [hb]
        _ = c * b := by rw [← mul_assoc, hc.eq]
        _ = e := hb
  obtain ⟨ι₁, _, f₁, ho₁, hs₁, hp₁⟩ := ih _ (hlt f hf hef hfe hfe') f hf rfl
  obtain ⟨ι₂, _, f₂, ho₂, hs₂, hp₂⟩ := ih _ (hlt g hg heg hge hg0) g hg rfl
  have h1 : ∀ i, f₁ i * f = f₁ i := fun i => by
    rw [← hs₁]; exact ho₁.mul_sum_of_mem (Finset.mem_univ i)
  have h1' : ∀ i, f * f₁ i = f₁ i := fun i => by
    rw [← hs₁]; exact OrthogonalIdempotents.sum_mul_self' ho₁ i
  have h2 : ∀ i, f₂ i * g = f₂ i := fun i => by
    rw [← hs₂]; exact ho₂.mul_sum_of_mem (Finset.mem_univ i)
  have h2' : ∀ i, g * f₂ i = f₂ i := fun i => by
    rw [← hs₂]; exact OrthogonalIdempotents.sum_mul_self' ho₂ i
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim f₁ f₂, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro (i | i)
    exacts [ho₁.idem i, ho₂.idem i]
  · rintro (i | i) (j | j) hij
    · exact ho₁.ortho fun h => hij (congrArg _ h)
    · show f₁ i * f₂ j = 0
      rw [← h1 i, ← h2' j, mul_assoc, ← mul_assoc f, hfg, zero_mul, mul_zero]
    · show f₂ i * f₁ j = 0
      rw [← h2 i, ← h1' j, mul_assoc, ← mul_assoc g, hgf, zero_mul, mul_zero]
    · exact ho₂.ortho fun h => hij (congrArg _ h)
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hs₁, hs₂, hgdef]
    abel
  · rintro (i | i)
    exacts [hp₁ i, hp₂ i]

/-- **Primitive decomposition** (`family:cogenerators`): a finite-dimensional algebra has a complete
family `1 = e_1 + ⋯ + e_n` of pairwise orthogonal primitive idempotents. (The paper lifts the
diagonal matrix units of `A / rad A`; here non-primitive idempotents are split by induction.) -/
theorem exists_primitive_decomposition [FiniteDimensional F A] :
    ∃ (n : ℕ) (e : Fin n → A), CompleteOrthogonalIdempotents e ∧ ∀ i, IsPrimitiveIdem (e i) := by
  obtain ⟨ι, _, f, ho, hs, hp⟩ := exists_primitive_sum (F := F) (1 : A) IsIdempotentElem.one
  let σ := Fintype.equivFin ι
  refine ⟨Fintype.card ι, f ∘ σ.symm, ⟨(OrthogonalIdempotents.equiv σ.symm).2 ho, ?_⟩,
    fun i => hp _⟩
  rw [← hs]
  exact Equiv.sum_comp σ.symm f

theorem DualReg.sum_apply {ι : Type*} (s : Finset ι) (h : ι → DualReg F A) (b : A) :
    (∑ i ∈ s, h i).toDual b = ∑ i ∈ s, (h i).toDual b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **`D(A) = ⊕_i D(e_i A)`** (`family:cogenerators`) for a complete family of orthogonal idempotents:
`f ↦ (f|_{e_i A})_i`, with inverse `(g_i)_i ↦ (b ↦ Σ_i g_i(e_i b))`. -/
def dualRegEquivPi {ι : Type*} [Fintype ι] (e : ι → A) (he : CompleteOrthogonalIdempotents e) :
    DualReg F A ≃ₗ[A] ((i : ι) → DualIdeal F (e i)) where
  toFun f i := dualRegRestrict (e i) f
  invFun g := ∑ i, dualIdealInclude (e i) (g i)
  map_add' f g := funext fun i => map_add _ _ _
  map_smul' a f := funext fun i => map_smul _ _ _
  left_inv f := DualReg.ext fun b => by
    rw [DualReg.sum_apply]
    simp only [dualIdealInclude_apply, dualRegRestrict_apply]
    rw [← map_sum, ← Finset.sum_mul, he.complete, one_mul]
  right_inv g := by
    classical
    funext j
    refine DualIdeal.ext fun b => ?_
    simp only [dualRegRestrict_apply]
    rw [DualReg.sum_apply, Finset.sum_eq_single j]
    · simp only [dualIdealInclude_apply]
      congr 1
      exact Subtype.ext ((mem_rightIdeal_iff (he.idem j)).1 b.2)
    · intro i _ hij
      simp only [dualIdealInclude_apply]
      have hb : (e i) * (b : A) = 0 := by
        rw [← (mem_rightIdeal_iff (he.idem j)).1 b.2, ← mul_assoc, he.ortho hij, zero_mul]
      rw [show (⟨e i * b, mul_mem_rightIdeal (e i) b⟩ : rightIdeal F (e i)) = 0 from
        Subtype.ext hb, map_zero]
    · intro h; exact absurd (Finset.mem_univ j) h

end Primitive

/-! ## Indecomposable injective modules (`family:cogenerators`) -/

section Injectives

variable {F A : Type} [Field F] [Ring A] [Algebra F A]

/-- **`D(eA)` is indecomposable for a primitive idempotent `e`** (`family:cogenerators`). An
idempotent endomorphism `φ` of `D(eA)` is `g ↦ (b ↦ g(c b))` for the element `c ∈ eA` with
`g(c) = (φ g)(e)`; then `c` is an idempotent of `eAe`, so `c = 0` or `c = e`. -/
theorem dualIdeal_indecomposable [FiniteDimensional F A] {e : A} (he : IsPrimitiveIdem e) :
    IsIndecomposable A (DualIdeal F e) := by
  obtain ⟨hidem, hne, hprim⟩ := he
  set eE : rightIdeal F e := ⟨e, ⟨1, mul_one e⟩⟩
  have sep : ∀ u v : rightIdeal F e, (∀ g : DualIdeal F e, g.toDual u = g.toDual v) → u = v := by
    intro u v h
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff F (u - v)).1 fun g => ?_
    rw [map_sub, sub_eq_zero]
    exact h g
  refine ⟨?_, fun X Y hc => ?_⟩
  · obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual F (rightIdeal F e), ℓ eE ≠ 0 := by
      by_contra h
      push Not at h
      have := (Module.forall_dual_apply_eq_zero_iff F eE).1 h
      exact hne (congrArg Subtype.val this)
    exact nontrivial_of_ne (DualIdeal.ofDual ℓ) 0 fun h => hℓ (by rw [← DualIdeal.toDual_ofDual ℓ, h]; rfl)
  set φ := X.projection Y hc
  let ev : DualIdeal F e →ₗ[F] F :=
    { toFun := fun f => f.toDual eE
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  let Λ : Module.Dual F (Module.Dual F (rightIdeal F e)) := ev ∘ₗ φ.restrictScalars F
  set c := (Module.evalEquiv F (rightIdeal F e)).symm Λ
  have hΛ : ∀ g : DualIdeal F e, (φ g).toDual eE = g.toDual c := by
    intro g
    have h := congrArg (fun L : Module.Dual F (Module.Dual F (rightIdeal F e)) => L g)
      ((Module.evalEquiv F (rightIdeal F e)).apply_symm_apply Λ)
    simp only [Module.evalEquiv_apply] at h
    exact h.symm
  have hform : ∀ (g : DualIdeal F e) (b : rightIdeal F e),
      (φ g).toDual b = g.toDual ⟨(c : A) * b, mem_rightIdeal_mul c.2 b⟩ := by
    intro g b
    have h1 : (φ g).toDual b = ((b : A) • φ g).toDual eE := by
      rw [DualIdeal.smul_apply]; congr 1
      exact Subtype.ext ((mem_rightIdeal_iff hidem).1 b.2).symm
    rw [h1, ← map_smul, hΛ, DualIdeal.smul_apply]
  have hce : (c : A) * e = c := by
    have := sep c ⟨(c : A) * e, mem_rightIdeal_mul c.2 e⟩ fun g => by rw [← hΛ, hform]
    exact (congrArg Subtype.val this).symm
  have hcc : (c : A) * c = c := by
    have hφφ : ∀ g, φ (φ g) = φ g := fun g =>
      LinearMap.congr_fun (Submodule.isIdempotentElem_projection hc) g
    have := sep ⟨(c : A) * ((c : A) * e), mem_rightIdeal_mul c.2 _⟩
      ⟨(c : A) * e, mem_rightIdeal_mul c.2 e⟩ fun g => by
        have h := congrArg (fun f : DualIdeal F e => f.toDual eE) (hφφ g)
        simp only [hform] at h
        exact h
    have h2 := congrArg Subtype.val this
    simp only [hce] at h2
    exact h2
  have hec : e * (c : A) = c := (mem_rightIdeal_iff hidem).1 c.2
  rcases hprim c hcc hec hce with h0 | h1
  · left
    rw [← Submodule.range_projection hc, LinearMap.range_eq_bot]
    ext g
    refine DualIdeal.ext fun b => ?_
    rw [hform]
    simp only [LinearMap.zero_apply, DualIdeal.zero_apply]
    rw [show (⟨(c : A) * b, mem_rightIdeal_mul c.2 b⟩ : rightIdeal F e) = 0 from
      Subtype.ext (by simp [h0]), map_zero]
  · right
    rw [← Submodule.ker_projection hc, LinearMap.ker_eq_bot']
    intro g hg
    refine DualIdeal.ext fun b => ?_
    have := hform g b
    rw [hg, show (⟨(c : A) * b, mem_rightIdeal_mul c.2 b⟩ : rightIdeal F e) = b from
      Subtype.ext (by show (c : A) * b = b; rw [h1]; exact (mem_rightIdeal_iff hidem).1 b.2)] at this
    exact this.symm

variable (I : Type) [AddCommGroup I] [Module A I] [Module F I] [IsScalarTower F A I]
  [FiniteDimensional F I]

include F in
/-- **A finite-dimensional indecomposable injective module is uniform** (the essentiality of the
socle, `family:cogenerators`): two nonzero submodules meet. If `X ⊓ Y = 0`, extend the projection
`X ⊕ Y → X ⊆ I` to an endomorphism `φ` of `I` by injectivity; by Fitting's lemma `I` is the direct
sum of `ker φᵏ ⊇ Y` and `im φᵏ ⊇ X`, contradicting indecomposability. -/
theorem uniform_of_injective_indecomposable [Module.Injective A I] (hI : IsIndecomposable A I)
    (X Y : Submodule A I) (hX : X ≠ ⊥) (hY : Y ≠ ⊥) : X ⊓ Y ≠ ⊥ := by
  intro hXY
  set Z := X ⊔ Y
  set X' := X.comap Z.subtype
  set Y' := Y.comap Z.subtype
  have hc : IsCompl X' Y' := by
    constructor
    · rw [Submodule.disjoint_def]
      intro z hzX hzY
      have : (z : I) ∈ X ⊓ Y := ⟨hzX, hzY⟩
      rw [hXY, Submodule.mem_bot] at this
      exact Subtype.ext this
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨z, hz⟩ -
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
      have hxZ : x ∈ Z := Submodule.mem_sup_left hx
      have hyZ : y ∈ Z := Submodule.mem_sup_right hy
      have : (⟨x + y, hz⟩ : Z) = ⟨x, hxZ⟩ + ⟨y, hyZ⟩ := rfl
      rw [this]
      exact Submodule.add_mem_sup (show (⟨x, hxZ⟩ : Z) ∈ X' from hx)
        (show (⟨y, hyZ⟩ : Z) ∈ Y' from hy)
  obtain ⟨φ, hφ⟩ := Module.Injective.out (R := A) (Q := I) Z.subtype Subtype.val_injective
    (Z.subtype ∘ₗ X'.projection Y' hc)
  have hφX : ∀ x ∈ X, φ x = x := fun x hx => by
    have := hφ ⟨x, Submodule.mem_sup_left hx⟩
    rw [Submodule.subtype_apply] at this
    rw [this, LinearMap.comp_apply,
      Submodule.projection_apply_of_mem_left hc (show (⟨x, _⟩ : Z) ∈ X' from hx)]
    rfl
  have hφY : ∀ y ∈ Y, φ y = 0 := fun y hy => by
    have := hφ ⟨y, Submodule.mem_sup_right hy⟩
    rw [Submodule.subtype_apply] at this
    rw [this, LinearMap.comp_apply, (Submodule.projection_apply_eq_zero_iff hc).2
      (show (⟨y, _⟩ : Z) ∈ Y' from hy)]
    rfl
  have : IsArtinian A I := isArtinian_of_tower F inferInstance
  have : IsNoetherian A I := isNoetherian_of_tower F inferInstance
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (LinearMap.eventually_isCompl_ker_pow_range_pow φ)
  have hcompl := hN (N + 1) (Nat.le_succ N)
  have hpowX : ∀ k : ℕ, ∀ x ∈ X, (φ ^ k) x = x := by
    intro k; induction k with
    | zero => intro x _; rfl
    | succ k ih => intro x hx; rw [pow_succ, mul_apply_eq_comp, hφX x hx, ih x hx]
  rcases hI.2 _ _ hcompl with hk | hr
  · apply hY
    rw [eq_bot_iff]
    intro y hy
    have : y ∈ LinearMap.ker (φ ^ (N + 1)) := by
      rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp, hφY y hy, map_zero]
    rw [hk] at this
    exact this
  · apply hX
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ LinearMap.range (φ ^ (N + 1)) := ⟨x, hpowX _ x hx⟩
    rw [hr] at this
    exact this

include F in
/-- **Simple essential socle** (`family:cogenerators`): a finite-dimensional indecomposable injective
module `I` has a simple submodule `S` contained in every nonzero submodule; `S` is the socle, it
is simple, and the inclusion `S ≤ I` is essential. -/
theorem socle_of_injective_indecomposable [Module.Injective A I] (hI : IsIndecomposable A I) :
    ∃ S : Submodule A I, IsAtom S ∧ ∀ X : Submodule A I, X ≠ ⊥ → S ≤ X := by
  have : IsArtinian A I := isArtinian_of_tower F inferInstance
  have := hI.1
  obtain ⟨S, hS⟩ : ∃ S : Submodule A I, IsAtom S := by
    rcases IsAtomic.eq_bot_or_exists_atom_le (⊤ : Submodule A I) with h | ⟨S, hS, -⟩
    · exact absurd h top_ne_bot
    · exact ⟨S, hS⟩
  refine ⟨S, hS, fun X hX => ?_⟩
  have h := uniform_of_injective_indecomposable (F := F) I hI S X hS.1 hX
  rcases hS.le_iff.1 (inf_le_left : S ⊓ X ≤ S) with h0 | hS'
  · exact absurd h0 h
  · rw [← hS']; exact inf_le_right

/-- **The socle of `D(eA)`** (`family:cogenerators`): for a primitive idempotent `e`, `D(eA)` is
injective and indecomposable, with a simple essential socle. -/
theorem dualIdeal_socle [FiniteDimensional F A] {e : A} (he : IsPrimitiveIdem e) :
    Module.Injective A (DualIdeal F e) ∧ IsIndecomposable A (DualIdeal F e) ∧
      ∃ S : Submodule A (DualIdeal F e), IsAtom S ∧ ∀ X, X ≠ ⊥ → S ≤ X := by
  have := dualIdeal_injective (F := F) he.1
  have : FiniteDimensional F (DualIdeal F e) :=
    inferInstanceAs (FiniteDimensional F (Module.Dual F (rightIdeal F e)))
  have hind := dualIdeal_indecomposable (F := F) he
  exact ⟨inferInstance, hind, socle_of_injective_indecomposable (F := F) _ hind⟩

/-- **Each simple module is a socle of some `D(e_i A)`** (`family:cogenerators`): for a complete family
of orthogonal idempotents, every simple module embeds in some `D(e_i A)`. Some `e_i S ≠ 0`, and
a functional nonzero on `e_i S` gives, through equation `family:dual-right-evaluation`, a nonzero,
hence injective, map `S → D(e_i A)`. -/
theorem simple_embeds_dualIdeal {ι : Type*} [Fintype ι] (e : ι → A)
    (he : CompleteOrthogonalIdempotents e) (S : Type) [AddCommGroup S] [Module A S] [Module F S]
    [IsScalarTower F A S] [IsSimpleModule A S] :
    ∃ i, ∃ f : S →ₗ[A] DualIdeal F (e i), Function.Injective f := by
  have := IsSimpleModule.nontrivial A S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, e i • s ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero
    rw [← Finset.sum_smul, he.complete, one_smul]
    exact hs
  set x : idemPart F (e i) := ⟨e i • s, smul_mem_idemPart (e i) s⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual F (idemPart F (e i) : Submodule F S), ℓ x ≠ 0 := by
    by_contra h
    push Not at h
    have := (Module.forall_dual_apply_eq_zero_iff F x).1 h
    exact hi (congrArg Subtype.val this)
  set f := (family_dual_right_evaluation_idem (he.idem i)).symm ℓ
  have hfs : f s ≠ 0 := fun h => hℓ (by
    have := congrArg (fun g : DualIdeal F (e i) => g.toDual ⟨e i, ⟨1, mul_one _⟩⟩) h
    simpa [f, x] using this)
  refine ⟨i, f, ?_⟩
  rw [← LinearMap.ker_eq_bot]
  rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker f) with h | h
  · exact h
  · exact absurd (by rw [← LinearMap.mem_ker, h]; trivial) hfs

/-- **Classification of indecomposable injective modules** (`family:cogenerators`): for a complete
family `1 = Σ_i e_i` of orthogonal primitive idempotents of a finite-dimensional algebra, every
finite-dimensional indecomposable injective module `I` is isomorphic to some `D(e_i A)`. Choose
the simple socle `S ≤ I` and an embedding `S → D(e_i A)`; extend it to `I` by injectivity of
`D(e_i A)`; uniformity of `I` makes the extension injective, injectivity of `I` gives a
retraction, and indecomposability of `D(e_i A)` makes it an isomorphism. -/
theorem injective_indecomposable_classification [FiniteDimensional F A] {ι : Type*} [Fintype ι]
    (e : ι → A) (he : CompleteOrthogonalIdempotents e) (hprim : ∀ i, IsPrimitiveIdem (e i))
    [Module.Injective A I] (hI : IsIndecomposable A I) :
    ∃ i, Nonempty (I ≃ₗ[A] DualIdeal F (e i)) := by
  obtain ⟨S, hS, hSle⟩ := socle_of_injective_indecomposable (F := F) I hI
  have : IsSimpleModule A S := isSimpleModule_iff_isAtom.2 hS
  obtain ⟨i, f, hf⟩ := simple_embeds_dualIdeal (F := F) e he S
  have := dualIdeal_injective (F := F) (he.idem i)
  obtain ⟨ψ, hψ⟩ := Module.Injective.out (R := A) (Q := DualIdeal F (e i)) S.subtype
    Subtype.val_injective f
  have hker : LinearMap.ker ψ = ⊥ := by
    by_contra hne
    have hSk := hSle _ hne
    apply hS.1
    rw [eq_bot_iff]
    intro x hx
    have h0 : ψ x = 0 := hSk hx
    have : f ⟨x, hx⟩ = 0 := by rw [← hψ]; exact h0
    have := hf (this.trans (map_zero f).symm)
    exact (Submodule.mem_bot A).2 (congrArg Subtype.val this)
  have hψinj : Function.Injective ψ := LinearMap.ker_eq_bot.1 hker
  obtain ⟨r, hr⟩ := Module.Injective.out (R := A) (Q := I) ψ hψinj LinearMap.id
  set p : Module.End A (DualIdeal F (e i)) := ψ ∘ₗ r
  have hp : IsIdempotentElem p := by
    ext y
    simp only [p, mul_apply_eq_comp, LinearMap.comp_apply, hr, LinearMap.id_apply]
  have hpe : ∀ y, p (ψ (r y)) = ψ (r y) := fun y => by
    simp only [p, LinearMap.comp_apply, hr, LinearMap.id_apply]
  rcases (dualIdeal_indecomposable (F := F) (hprim i)).2 _ _
      (LinearMap.IsIdempotentElem.isCompl hp) with h | h
  · exfalso
    have := hI.1
    obtain ⟨x, hx⟩ := exists_ne (0 : I)
    apply hx
    apply hψinj
    have : ψ x ∈ LinearMap.range p := ⟨ψ x, by simp [p, hr]⟩
    rw [h] at this
    rw [(Submodule.mem_bot A).1 this, map_zero]
  · have hpinj : Function.Injective p := LinearMap.ker_eq_bot.1 h
    have hsurj : Function.Surjective ψ := fun y => ⟨r y, hpinj (hpe y)⟩
    exact ⟨i, ⟨LinearEquiv.ofBijective ψ ⟨hψinj, hsurj⟩⟩⟩

/-- **Decomposition of `D(A)` and the indecomposable injective modules** (`family:cogenerators`),
assembled: a finite-dimensional algebra `A` has a complete family `1 = e_1 + ⋯ + e_n` of
orthogonal primitive idempotents; `D(A) ≅ ⊕_i D(e_i A)`; each `D(e_i A)` is injective and
indecomposable with a simple essential socle; every simple module is (isomorphic to) the socle of
some `D(e_i A)`; and every finite-dimensional indecomposable injective module is isomorphic to some
`D(e_i A)`. -/
theorem family_injective_modules [FiniteDimensional F A] :
    ∃ (n : ℕ) (e : Fin n → A), CompleteOrthogonalIdempotents e ∧ (∀ i, IsPrimitiveIdem (e i)) ∧
      Nonempty (DualReg F A ≃ₗ[A] ((i : Fin n) → DualIdeal F (e i))) ∧
      (∀ i, Module.Injective A (DualIdeal F (e i)) ∧ IsIndecomposable A (DualIdeal F (e i)) ∧
        ∃ S : Submodule A (DualIdeal F (e i)), IsAtom S ∧ ∀ X, X ≠ ⊥ → S ≤ X) ∧
      (∀ (S : Type) [AddCommGroup S] [Module A S] [Module F S] [IsScalarTower F A S]
        [IsSimpleModule A S], ∃ i, ∃ f : S →ₗ[A] DualIdeal F (e i), Function.Injective f) ∧
      (∀ (I : Type) [AddCommGroup I] [Module A I] [Module F I] [IsScalarTower F A I]
        [FiniteDimensional F I], Module.Injective A I → IsIndecomposable A I →
          ∃ i, Nonempty (I ≃ₗ[A] DualIdeal F (e i))) := by
  obtain ⟨n, e, he, hp⟩ := exists_primitive_decomposition (F := F) (A := A)
  refine ⟨n, e, he, hp, ⟨dualRegEquivPi e he⟩, fun i => dualIdeal_socle (hp i),
    fun S _ _ _ _ _ => simple_embeds_dualIdeal e he S, fun I _ _ _ _ _ hinj hI => ?_⟩
  exact injective_indecomposable_classification (F := F) I e he hp hI

end Injectives

end GroupIso.Classical
