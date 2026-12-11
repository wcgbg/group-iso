import GroupIso.MTC.Leaves.SSQInst

/-!
# The norm equation `x^* x = h` in `F`, with all its solutions

`linear:framework-reduction` reduce matrix tuple congruence to the `*`-symmetric decomposition problem:
find `x ∈ F^×` with `x^* x = h`, where `F` is the `*`-algebra of eq. (4.2) and `h ∈ F^×`,
`h^* = h`; the solution set is `U(F) x₀` with `U(F) = {u ∈ F^× : u^* u = 1}` (`linear:framework-reduction`).
The algorithm of the proof of `thm:matrix-tuple-now` computes `x₀` and
generators of `U(F)`: `lem:semisimple-quotient` modulo `J = rad F`, then one point affine
transporter per radical layer (`lem:lifting-to-affine-transport`,
`lem:obstruction-space-structure`, `prop:affine-transporter-flag`), with the translations of
`R_i = 1 + J^i`.

* `NormInst`: an instance of `lem:semisimple-quotient` (`SSQInst`: the tuple `B`, a basis of `F`,
  the element `h`) with a unary budget of at least `q^n`.
* `NormInst.Spec`: a solution `x₀` of `x^* x = h` in `F^×`, or `none` when there is none, and
  generators of `U(F)`.
* The algorithm (`norm_coset`, `MTC/Alg/W6/Lift.lean`) is proved from `lem:semisimple-quotient`
  and the one-layer step `layer_step` (`MTC/Alg/W6/Layer.lean`, proved).
-/

namespace GroupIso.W6MTC

open Turing.MultiTapeTM GroupIso.MTC

/-- An instance of the norm equation in `F`: the tuple `B` defining `F` (eq. (4.2)), an
`F_q`-basis of `F`, an element `h ∈ F^×` with `h^* = h`, and a unary budget. -/
structure NormInst where
  /-- The field `F_q`, `q = 2^f`. -/
  field : FieldPres
  /-- The matrix size `n`. -/
  n : ℕ
  /-- The tuple `B` defining `F`. -/
  B : List FMat
  /-- An `F_q`-basis of `F`. -/
  basis : List FPair
  /-- The element `h`. -/
  h : FPair
  /-- A unary budget of at least `q^n`. -/
  budget : ℕ

namespace NormInst

/-- Instances as tuples. -/
abbrev Tuple : Type := (ℕ × List ℕ) × ℕ × List FMat × List FPair × FPair × ℕ

/-- Instances as tuples. -/
def equivTuple : NormInst ≃ Tuple where
  toFun I := ((I.field.p, I.field.poly), I.n, I.B, I.basis, I.h, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of tuples. -/
abbrev encTuple : Tuple ↪ List Bool :=
  encPair encField (encPair encUnary (encPair (encList encFMat) (encPair (encList encFPair)
    (encPair encFPair encUnary))))

/-- The encoding of instances. -/
noncomputable def enc : NormInst ↪ List Bool := encOfEquiv equivTuple encTuple

variable (x : NormInst)

/-- The underlying instance of `lem:semisimple-quotient`. -/
def toSSQ : SSQInst := ⟨x.field, x.n, x.B, x.basis, x.h⟩

/-- Validity over `F_q`, `q = 2^f`: the data of `lem:semisimple-quotient` (a basis of `F`, and
`h ∈ F^×` with `h^* = h`) and `q^n ≤ budget`. -/
def Valid : Prop :=
  x.field.Valid ∧ x.field.p = 2 ∧ x.toSSQ.ValidOver x.field.dec x.field.p x.field.deg ∧
    x.field.p ^ (x.field.deg * x.n) ≤ x.budget

/-- The specification (`linear:framework-reduction`): (1) a solution `x₀ ∈ F^×` of `x^* x = h`, or `none`
when there is none; (2) units of `E` generating `U(F) = {u ∈ F^× : u^* u = 1}`. -/
def Spec (out : Option FPair × List FPair) : Prop :=
  (match out.1 with
    | none => ¬∃ y : (E x.n x.field.K)ˣ, (y : E x.n x.field.K) ∈ x.toSSQ.F x.field.dec ∧
        estar x.n x.field.K y * y = x.toSSQ.hE x.field.dec
    | some w => ∃ y : (E x.n x.field.K)ˣ, (y : E x.n x.field.K) = decPair x.field.dec x.n w ∧
        (y : E x.n x.field.K) ∈ x.toSSQ.F x.field.dec ∧
        estar x.n x.field.K y * y = x.toSSQ.hE x.field.dec) ∧
  ∃ gs : List (E x.n x.field.K)ˣ,
    List.Forall₂ (fun (l : FPair) (u : (E x.n x.field.K)ˣ) => decPair x.field.dec x.n l = u)
      out.2 gs ∧
    ∀ u : (E x.n x.field.K)ˣ, u ∈ Subgroup.closure {v | v ∈ gs} ↔
      ((u : E x.n x.field.K) ∈ x.toSSQ.F x.field.dec ∧ estar x.n x.field.K u * u = 1)

end NormInst

end GroupIso.W6MTC
