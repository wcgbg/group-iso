import GroupIso.MTC.Instances

/-!
# The instance format of `lem:semisimple-quotient`. The definitions below were moved unchanged from
`MTC/Semisimple.lean`, so that the algorithm of the lemma (`MTC/Leaves/`) can use them while
`MTC/Semisimple.lean` imports the algorithm.

* `FPair`, `encFPair`, `decPair`: pairs of matrices, elements of `E = M(n) × M(n)`.
* `SSQInst`, `SSQOut`: the instances and outputs of `lem:semisimple-quotient`, with
  `SSQInst.ValidFq` and `SSQInst.SpecFq`.
-/

namespace GroupIso.MTC

open Turing.MultiTapeTM Matrix

/-- A pair of matrices, an element of `E = M(n) × M(n)`. -/
abbrev FPair := FMat × FMat

/-- The encoding of pairs of matrices. -/
abbrev encFPair : FPair ↪ List Bool := encPair encFMat encFMat

/-- Decode a pair of `n × n` matrices. -/
def decPair {K : Type*} [CommRing K] (dec : FElt → K) (n : ℕ) (x : FPair) : E n K :=
  (decMat dec n n x.1, decMat dec n n x.2)

/-- An instance of `lem:semisimple-quotient`: the tuple `B` defining `F` (eq. (4.2)), an
`F_q`-basis of `F`, and an element `h ∈ F^×` with `h^* = h`. -/
structure SSQInst where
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

/-- The output of `lem:semisimple-quotient`: a solution of the quotient equation or `none`, and
generators of `U(F/J)`, all represented by lifts in `F`. -/
abbrev SSQOut := Option FPair × List FPair

namespace SSQInst

/-- Instances as tuples. -/
abbrev Tuple : Type := (ℕ × List ℕ) × ℕ × List FMat × List FPair × FPair

/-- Instances as tuples. -/
def equivTuple : SSQInst ≃ Tuple where
  toFun I := ((I.field.p, I.field.poly), I.n, I.B, I.basis, I.h)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
noncomputable def enc : SSQInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair encField (encPair encUnary (encPair (encList encFMat) (encPair (encList encFPair)
      encFPair))))

/-- The encoding of outputs. -/
abbrev encOut : SSQOut ↪ List Bool := encPair (encOption encFPair) (encList encFPair)

variable (x : SSQInst)

section Semantics

variable {K : Type*} [CommRing K] (dec : FElt → K)

/-- The algebra `F`. -/
def F : Subalgebra K (E x.n K) := FAlg (decTuple dec x.n x.B x.B.length)

/-- Its radical `J`. -/
def J : Submodule K (E x.n K) := radF (decTuple dec x.n x.B x.B.length)

/-- The decoded `h`. -/
def hE : E x.n K := decPair dec x.n x.h

/-- Validity over a decoding, with field parameters `p, f`: well-formedness, the listed elements
form a basis of `F`, and `h ∈ F^×` with `h^* = h`. -/
structure ValidOver (p f : ℕ) : Prop where
  wf : ∀ M ∈ x.B ++ x.basis.map Prod.fst ++ x.basis.map Prod.snd ++ [x.h.1, x.h.2],
    WellFormedMat p f x.n x.n M
  basis_li : LinearIndependent K fun j : Fin x.basis.length => decPair dec x.n x.basis[j]
  basis_span : Submodule.span K (Set.range fun j : Fin x.basis.length => decPair dec x.n x.basis[j])
    = Subalgebra.toSubmodule (x.F dec)
  h_mem : x.hE dec ∈ x.F dec
  h_unit : IsUnit (x.hE dec)
  h_sym : estar x.n K (x.hE dec) = x.hE dec

/-- The specification: (1) the quotient equation `x̄^* x̄ = h + J` is solved in `F^×` or shown
unsolvable; (2) the listed elements of `F^×` are unitary modulo `J` and their classes generate
`U(F/J)`. -/
def SpecOver (out : SSQOut) : Prop :=
  (match out.1 with
    | none => ¬∃ y : (E x.n K)ˣ, (y : E x.n K) ∈ x.F dec ∧
        estar x.n K y * y - x.hE dec ∈ x.J dec
    | some w => ∃ y : (E x.n K)ˣ, (y : E x.n K) = decPair dec x.n w ∧ (y : E x.n K) ∈ x.F dec ∧
        estar x.n K y * y - x.hE dec ∈ x.J dec) ∧
  ∃ gs : List (E x.n K)ˣ,
    List.Forall₂ (fun (l : FPair) (u : (E x.n K)ˣ) => decPair dec x.n l = u) out.2 gs ∧
    (∀ u ∈ gs, (u : E x.n K) ∈ x.F dec ∧ estar x.n K u * u - 1 ∈ x.J dec) ∧
    ∀ g : (E x.n K)ˣ, (g : E x.n K) ∈ x.F dec → estar x.n K g * g - 1 ∈ x.J dec →
      ∃ w ∈ Subgroup.closure {u | u ∈ gs}, (g : E x.n K) - w ∈ x.J dec

end Semantics

/-- Validity over `F_q`, `q = 2^f`. -/
def ValidFq : Prop :=
  x.field.Valid ∧ x.field.p = 2 ∧ x.ValidOver x.field.dec x.field.p x.field.deg

/-- The specification over `F_q`. -/
def SpecFq (out : SSQOut) : Prop := x.SpecOver x.field.dec out

end SSQInst

end GroupIso.MTC
