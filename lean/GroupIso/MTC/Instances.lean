import GroupIso.MTC.Basic
import GroupIso.Prelim.QTMT
import Mathlib.Algebra.Field.ZMod

/-!
# Instances of matrix tuple congruence and quadratic form isometry

The input formats of `thm:matrix-tuple-congruence`, `thm:matrix-tuple-now`
(`thm:matrix-tuple-now`), `cor:q-form-tuples-char2-basic` and `cor:form-tuples-char2`.

* A matrix is an `FMat` (`prelim:notation`); a tuple of matrices is a list.
* A quadratic form in `x_1, …, x_n` is given by an `n × n` matrix `M`, and stands for
  `xᵗ M x = ∑_{i,j} M_{ij} x_i x_j` (`decQF`). Every quadratic form arises this way (from an
  upper-triangular `M`).
* The field is presented by a `FieldPres` (`F_q`, `q = 2^f`), or is `F_2` decoded into `ZMod 2`.
* `n` is encoded in unary, so `poly(n, m)` is polynomial in the encoded length. The bound
  `2^{O(fn)} = q^{O(n)}` is expressed by a unary budget: valid instances have
  `q ^ n = p ^ (f n) ≤ budget`.

The instance types are

* `MTCInst`: two matrix tuples (`thm:matrix-tuple-now`, `thm:matrix-tuple-congruence`);
* `QFInst`: two quadratic form tuples (`cor:q-form-tuples-char2-basic`,
  `thm:matrix-tuple-congruence`);
* `FormInst`: two matrix tuples and two quadratic form tuples (`cor:form-tuples-char2`), with
  output `MatCosetOut`, a coset of `GL(n, q)`.
-/

namespace GroupIso.MTC

open Turing.MultiTapeTM Matrix MvPolynomial

/-- The encoding of a field presentation `(p, poly)`. -/
abbrev encField : (ℕ × List ℕ) ↪ List Bool := encPair encUnary (encList encUnary)

/-- The encoding of a matrix. -/
abbrev encFMat : FMat ↪ List Bool := QTMTInst.encFMat

section Decode

variable {K : Type*} [CommRing K] (dec : FElt → K) (n : ℕ)

/-- The `i`-th matrix of a list, decoded as an `n × n` matrix. -/
def decTuple (As : List FMat) (m : ℕ) : Fin m → Matrix (Fin n) (Fin n) K :=
  fun i => decMat dec n n (As.getD i [])

/-- The quadratic form `xᵗ M x = ∑_{i,j} M_{ij} x_i x_j`. -/
noncomputable def decQF (Mt : FMat) : MvPolynomial (Fin n) K :=
  ∑ i, ∑ j, C (decMat dec n n Mt i j) * X i * X j

/-- The `i`-th quadratic form of a list. -/
noncomputable def decQFTuple (fs : List FMat) (m : ℕ) : Fin m → MvPolynomial (Fin n) K :=
  fun i => decQF dec n (fs.getD i [])

theorem decQF_isQuadraticForm (Mt : FMat) : IsQuadraticForm (decQF dec n Mt) := by
  unfold IsQuadraticForm decQF
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  have h := ((MvPolynomial.isHomogeneous_C (Fin n) (decMat dec n n Mt i j)).mul
    (MvPolynomial.isHomogeneous_X K i)).mul (MvPolynomial.isHomogeneous_X K j)
  simpa using h

variable {K' : Type*} [CommRing K'] {dec} {dec' : FElt → K'}

theorem decMat_map (φ : K →+* K') (hφ : ∀ e, φ (dec e) = dec' e) (a b : ℕ) (Mt : FMat) :
    (decMat dec a b Mt).map φ = decMat dec' a b Mt := by
  ext i j; simp [decMat, hφ]

theorem decQF_map (φ : K →+* K') (hφ : ∀ e, φ (dec e) = dec' e) (Mt : FMat) :
    MvPolynomial.map φ (decQF dec n Mt) = decQF dec' n Mt := by
  simp only [decQF, map_sum, map_mul, map_C, map_X, ← decMat_map φ hφ, Matrix.map_apply]

end Decode

/-! ### Matrix tuple congruence -/

/-- An instance of matrix tuple congruence: tuples `A, B ∈ M(n, q)^m`. -/
structure MTCInst where
  /-- The field `F_q`. -/
  field : FieldPres
  /-- The matrix size `n`. -/
  n : ℕ
  /-- The tuple `A`. -/
  A : List FMat
  /-- The tuple `B`. -/
  B : List FMat
  /-- A unary budget of at least `q ^ n`. -/
  budget : ℕ

namespace MTCInst

/-- Instances as tuples. -/
abbrev Tuple : Type := (ℕ × List ℕ) × ℕ × List FMat × List FMat × ℕ

/-- Instances as tuples. -/
def equivTuple : MTCInst ≃ Tuple where
  toFun I := ((I.field.p, I.field.poly), I.n, I.A, I.B, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of tuples. -/
abbrev encTuple : Tuple ↪ List Bool :=
  encPair encField (encPair encUnary (encPair (encList encFMat) (encPair (encList encFMat)
    encUnary)))

/-- The encoding of instances. -/
noncomputable def enc : MTCInst ↪ List Bool := encOfEquiv equivTuple encTuple

variable (x : MTCInst)

/-- Well-formedness: two tuples of the same length `m` of `n × n` matrices over `F_{p^f}`. -/
def WF (p f : ℕ) : Prop :=
  x.A.length = x.B.length ∧ ∀ M ∈ x.A ++ x.B, WellFormedMat p f x.n x.n M

/-- The decoded tuples are congruent. -/
def Congruent {K : Type*} [CommRing K] (dec : FElt → K) : Prop :=
  MatTupleCongruent (decTuple dec x.n x.A x.A.length) (decTuple dec x.n x.B x.A.length)

/-- Validity over `F_q`, `q = 2^f` (`thm:matrix-tuple-now`). -/
def ValidFq : Prop :=
  x.field.Valid ∧ x.field.p = 2 ∧ x.WF x.field.p x.field.deg ∧
    x.field.p ^ (x.field.deg * x.n) ≤ x.budget

/-- Validity over `F_2` (`thm:matrix-tuple-congruence`): the field is presented as `F_2`. -/
def ValidF2 : Prop := x.field = FieldPres.prime 2 ∧ x.WF 2 1 ∧ 2 ^ x.n ≤ x.budget

end MTCInst

/-! ### Quadratic form tuple isometry -/

/-- An instance of quadratic form tuple isometry: tuples `f, g` of quadratic forms in
`x_1, …, x_n` over `F_q`. -/
structure QFInst where
  /-- The field `F_q`. -/
  field : FieldPres
  /-- The number of variables `n`. -/
  n : ℕ
  /-- The tuple `f`, each form `xᵗ M x` given by `M`. -/
  f : List FMat
  /-- The tuple `g`. -/
  g : List FMat
  /-- A unary budget of at least `q ^ n`. -/
  budget : ℕ

namespace QFInst

/-- Instances as tuples. -/
abbrev Tuple : Type := (ℕ × List ℕ) × ℕ × List FMat × List FMat × ℕ

/-- Instances as tuples. -/
def equivTuple : QFInst ≃ Tuple where
  toFun I := ((I.field.p, I.field.poly), I.n, I.f, I.g, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of tuples. -/
abbrev encTuple : Tuple ↪ List Bool :=
  encPair encField (encPair encUnary (encPair (encList encFMat) (encPair (encList encFMat)
    encUnary)))

/-- The encoding of instances. -/
noncomputable def enc : QFInst ↪ List Bool := encOfEquiv equivTuple encTuple

variable (x : QFInst)

/-- Well-formedness: two tuples of the same length of `n × n` coefficient matrices. -/
def WF (p f : ℕ) : Prop :=
  x.f.length = x.g.length ∧ ∀ M ∈ x.f ++ x.g, WellFormedMat p f x.n x.n M

/-- The decoded tuples are isometric. -/
def Isometric {K : Type*} [CommRing K] (dec : FElt → K) : Prop :=
  QFTupleIsometric (decQFTuple dec x.n x.f x.f.length) (decQFTuple dec x.n x.g x.f.length)

/-- Validity over `F_q`, `q = 2^f` (`cor:q-form-tuples-char2-basic`). -/
def ValidFq : Prop :=
  x.field.Valid ∧ x.field.p = 2 ∧ x.WF x.field.p x.field.deg ∧
    x.field.p ^ (x.field.deg * x.n) ≤ x.budget

/-- Validity over `F_2` (`thm:matrix-tuple-congruence`). -/
def ValidF2 : Prop := x.field = FieldPres.prime 2 ∧ x.WF 2 1 ∧ 2 ^ x.n ≤ x.budget

end QFInst

/-! ### Simultaneous isometry of bilinear and quadratic forms -/

/-- An instance of `cor:form-tuples-char2`: matrix tuples `A, B ∈ M(n, q)^m` and quadratic form
tuples `f, g` of length `r`. -/
structure FormInst where
  /-- The field `F_q`. -/
  field : FieldPres
  /-- The size `n`. -/
  n : ℕ
  /-- The matrix tuple `A`. -/
  A : List FMat
  /-- The matrix tuple `B`. -/
  B : List FMat
  /-- The quadratic form tuple `f`. -/
  f : List FMat
  /-- The quadratic form tuple `g`. -/
  g : List FMat
  /-- A unary budget of at least `q ^ n`. -/
  budget : ℕ

/-- A coset `L₀ K` of `GL(n, q)`: `none`, or a witness and generators of `K`, as matrices. -/
abbrev MatCosetOut := Option (FMat × List FMat)

/-- The encoding of coset answers. -/
abbrev encMatCosetOut : MatCosetOut ↪ List Bool := encOption (encPair encFMat (encList encFMat))

namespace FormInst

/-- Instances as tuples. -/
abbrev Tuple : Type :=
  (ℕ × List ℕ) × ℕ × List FMat × List FMat × List FMat × List FMat × ℕ

/-- Instances as tuples. -/
def equivTuple : FormInst ≃ Tuple where
  toFun I := ((I.field.p, I.field.poly), I.n, I.A, I.B, I.f, I.g, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of tuples. -/
abbrev encTuple : Tuple ↪ List Bool :=
  encPair encField (encPair encUnary (encPair (encList encFMat) (encPair (encList encFMat)
    (encPair (encList encFMat) (encPair (encList encFMat) encUnary)))))

/-- The encoding of instances. -/
noncomputable def enc : FormInst ↪ List Bool := encOfEquiv equivTuple encTuple

variable (x : FormInst)

/-- Well-formedness. -/
def WF (p f : ℕ) : Prop :=
  x.A.length = x.B.length ∧ x.f.length = x.g.length ∧
    ∀ M ∈ x.A ++ x.B ++ x.f ++ x.g, WellFormedMat p f x.n x.n M

/-- Validity over `F_q`, `q = 2^f` (`cor:form-tuples-char2`). -/
def ValidFq : Prop :=
  x.field.Valid ∧ x.field.p = 2 ∧ x.WF x.field.p x.field.deg ∧
    x.field.p ^ (x.field.deg * x.n) ≤ x.budget

section Semantics

variable {K : Type*} [CommRing K] (dec : FElt → K)

/-- The solution set `{L ∈ GL(n, q) : A_i = L B_i Lᵗ, f_j = g_j ∘ Lᵗ}` (`cor:form-tuples-char2`). -/
def SolSet : Set (GL (Fin x.n) K) :=
  {L | (∀ i, decTuple dec x.n x.A x.A.length i =
      (L : Matrix (Fin x.n) (Fin x.n) K) * decTuple dec x.n x.B x.A.length i * (L : Matrix _ _ K)ᵀ) ∧
    ∀ j, decQFTuple dec x.n x.f x.f.length j =
      polyComp (decQFTuple dec x.n x.g x.f.length j) (L : Matrix (Fin x.n) (Fin x.n) K)ᵀ}

/-- The automorphism group `K = {U : U B_i Uᵗ = B_i, g_j ∘ Uᵗ = g_j}` (`cor:form-tuples-char2`), as a
set. -/
def AutSet : Set (GL (Fin x.n) K) :=
  {U | (∀ i, (U : Matrix (Fin x.n) (Fin x.n) K) * decTuple dec x.n x.B x.A.length i *
      (U : Matrix _ _ K)ᵀ = decTuple dec x.n x.B x.A.length i) ∧
    ∀ j, polyComp (decQFTuple dec x.n x.g x.f.length j) (U : Matrix (Fin x.n) (Fin x.n) K)ᵀ =
      decQFTuple dec x.n x.g x.f.length j}

/-- The output is the complete solution set: empty, or a solution `L₀` together with generators
of the automorphism group `K`, so that the solution set is `L₀ K`. -/
def SpecOver : MatCosetOut → Prop
  | none => ∀ L, L ∉ x.SolSet dec
  | some (w, gs) =>
    ∃ L₀ : GL (Fin x.n) K, decMat dec x.n x.n w = L₀ ∧ L₀ ∈ x.SolSet dec ∧
      ∃ gs' : List (GL (Fin x.n) K),
        List.Forall₂ (fun l (U : GL (Fin x.n) K) => decMat dec x.n x.n l = U) gs gs' ∧
        ∀ U, U ∈ Subgroup.closure {U | U ∈ gs'} ↔ U ∈ x.AutSet dec

variable {x dec}

theorem SpecOver.isSome_iff {out : MatCosetOut} (h : x.SpecOver dec out) :
    out.isSome = true ↔ ∃ L, L ∈ x.SolSet dec := by
  match out, h with
  | none, h => simpa [SpecOver] using h
  | some _, h => simpa using ⟨_, h.choose_spec.2.1⟩

end Semantics

/-- The specification over `F_q`. -/
def SpecFq (out : MatCosetOut) : Prop := x.SpecOver x.field.dec out

end FormInst

/-! ### Conversions -/

/-- A matrix tuple congruence instance, with no quadratic forms. -/
def MTCInst.toForm (x : MTCInst) : FormInst := ⟨x.field, x.n, x.A, x.B, [], [], x.budget⟩

/-- A quadratic form instance, with no matrices. -/
def QFInst.toForm (x : QFInst) : FormInst := ⟨x.field, x.n, [], [], x.f, x.g, x.budget⟩

theorem MTCInst.equivTuple_polyTime :
    ComputableInPolyTime MTCInst.equivTuple MTCInst.enc MTCInst.encTuple :=
  ComputableInPolyTime.of_eq fun _ => by rw [MTCInst.enc, encOfEquiv_apply]

theorem QFInst.equivTuple_polyTime :
    ComputableInPolyTime QFInst.equivTuple QFInst.enc QFInst.encTuple :=
  ComputableInPolyTime.of_eq fun _ => by rw [QFInst.enc, encOfEquiv_apply]

theorem FormInst.equivTuple_symm_polyTime :
    ComputableInPolyTime FormInst.equivTuple.symm FormInst.encTuple FormInst.enc :=
  ComputableInPolyTime.of_eq fun _ => by
    rw [FormInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem MTCInst.toFormTuple_polyTime : ComputableInPolyTime (fun t : MTCInst.Tuple =>
    ((t.1, t.2.1, t.2.2.1, t.2.2.2.1, ([] : List FMat), ([] : List FMat), t.2.2.2.2) :
      FormInst.Tuple)) MTCInst.encTuple FormInst.encTuple := by
  fun_prop

theorem QFInst.toFormTuple_polyTime : ComputableInPolyTime (fun t : QFInst.Tuple =>
    ((t.1, t.2.1, ([] : List FMat), ([] : List FMat), t.2.2.1, t.2.2.2.1, t.2.2.2.2) :
      FormInst.Tuple)) QFInst.encTuple FormInst.encTuple := by
  fun_prop

theorem MTCInst.toForm_polyTime :
    ComputableInPolyTime MTCInst.toForm MTCInst.enc FormInst.enc := by
  have h := FormInst.equivTuple_symm_polyTime.comp
    (MTCInst.toFormTuple_polyTime.comp MTCInst.equivTuple_polyTime)
  exact h

theorem QFInst.toForm_polyTime :
    ComputableInPolyTime QFInst.toForm QFInst.enc FormInst.enc := by
  have h := FormInst.equivTuple_symm_polyTime.comp
    (QFInst.toFormTuple_polyTime.comp QFInst.equivTuple_polyTime)
  exact h

/-! ### The prime field `F_2` -/

section F2

theorem primePres_toPoly (p : ℕ) : (⟨p, [0, 1]⟩ : FieldPres).toPoly = Polynomial.X := by
  simp [FieldPres.toPoly, Fin.sum_univ_two]

theorem primePres_root (p : ℕ) : AdjoinRoot.root (⟨p, [0, 1]⟩ : FieldPres).toPoly = 0 := by
  rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_zero, primePres_toPoly]

/-- The isomorphism `F_p[X]/(X) → F_p`. -/
noncomputable def toFp (p : ℕ) : (⟨p, [0, 1]⟩ : FieldPres).K →+* ZMod p :=
  AdjoinRoot.lift (RingHom.id _) 0 (by rw [primePres_toPoly]; exact Polynomial.eval₂_X _ _)

/-- The presented prime field decodes a coefficient list to its first coefficient. -/
theorem primePres_dec (p : ℕ) (e : FElt) :
    (⟨p, [0, 1]⟩ : FieldPres).dec e = AdjoinRoot.of _ (decFp p e) := by
  cases e with
  | nil => simp [FieldPres.dec, decFp]
  | cons a t =>
    rw [FieldPres.dec, primePres_root]
    simp [Fin.sum_univ_succ, decFp]

theorem toFp_dec (p : ℕ) (e : FElt) : toFp p ((⟨p, [0, 1]⟩ : FieldPres).dec e) = decFp p e := by
  rw [primePres_dec, toFp, AdjoinRoot.lift_of, RingHom.id_apply]

theorem primePres_valid {p : ℕ} (hp : p.Prime) : (⟨p, [0, 1]⟩ : FieldPres).Valid where
  prime := hp
  deg_pos := by simp [FieldPres.deg]
  monic := rfl
  reduced := by simp [hp.pos, hp.one_lt]
  irreducible := by
    have := Fact.mk hp
    rw [primePres_toPoly]; exact Polynomial.irreducible_X

end F2

end GroupIso.MTC
