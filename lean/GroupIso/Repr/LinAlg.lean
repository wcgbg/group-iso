import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.List.GetD

/-!
# Finite fields, vectors and matrices as lists

The input model follows `prelim:notation` and `prelim:group-encoding`.

* A field element is a list of naturals: its coefficients in a fixed power basis. Over `F_p`
  this is a one-element list.
* A vector is a list of field elements. A matrix is a list of rows.
* `FieldPres` presents `F_q`, `q = p^f`, by a monic polynomial over `F_p` of degree `f`.
  `FieldPres.K` is `AdjoinRoot` of that polynomial: a field when the polynomial is irreducible.
  Most of the paper works over `F_p` (`sec:matrix-group`), and `decFp` decodes into `ZMod p`.

The interpretation functions take a decoding `dec : List ℕ → K` of field elements, so that the
same list-level instance format serves `F_p` and `F_q`.
-/

namespace GroupIso

/-- A field element: coefficients in a power basis. -/
abbrev FElt := List ℕ
/-- A vector. -/
abbrev FVec := List FElt
/-- A matrix, as a list of rows. -/
abbrev FMat := List FVec

section Decode

variable {K : Type*} [Zero K] (dec : FElt → K)

/-- Decode a vector of length `n`. -/
def decVec (n : ℕ) (v : FVec) : Fin n → K := fun i => dec (v.getD i [])

/-- Decode an `n × m` matrix. -/
def decMat (n m : ℕ) (A : FMat) : Matrix (Fin n) (Fin m) K :=
  fun i j => dec ((A.getD i []).getD j [])

/-- Well-formed vector of length `n` whose entries have at most `f` coefficients below `p`. -/
def WellFormedVec (p f n : ℕ) (v : FVec) : Prop :=
  v.length = n ∧ ∀ e ∈ v, e.length = f ∧ ∀ a ∈ e, a < p

/-- Well-formed `n × m` matrix. -/
def WellFormedMat (p f n m : ℕ) (A : FMat) : Prop :=
  A.length = n ∧ ∀ r ∈ A, WellFormedVec p f m r

end Decode

/-- The span of decoded vectors. -/
def spanVecs {K : Type*} [Semiring K] (dec : FElt → K) (n : ℕ) (vs : List FVec) :
    Submodule K (Fin n → K) :=
  Submodule.span K {w | ∃ v ∈ vs, decVec dec n v = w}

/-- Decoding into the prime field: the first coefficient. -/
def decFp (p : ℕ) (e : FElt) : ZMod p := (e.headD 0 : ZMod p)

/-- A presentation of `F_q`, `q = p^f`: the prime `p` and the coefficients `c₀, …, c_f` of a monic
polynomial of degree `f` over `F_p`. -/
structure FieldPres where
  p : ℕ
  poly : List ℕ

namespace FieldPres

variable (F : FieldPres)

/-- The degree `f` of the field over `F_p`. -/
def deg : ℕ := F.poly.length - 1

/-- The field order `q = p ^ f`. -/
def q : ℕ := F.p ^ F.deg

/-- The defining polynomial over `F_p`. -/
noncomputable def toPoly : Polynomial (ZMod F.p) :=
  ∑ i : Fin F.poly.length, Polynomial.C (F.poly[i] : ZMod F.p) * Polynomial.X ^ (i : ℕ)

/-- The presented field `F_p[X]/(poly)`. -/
abbrev K : Type := AdjoinRoot F.toPoly

/-- Decode coefficients in the power basis `1, θ, …, θ^{f-1}`. -/
noncomputable def dec (e : FElt) : F.K :=
  ∑ i : Fin e.length, ((e[i] : ZMod F.p) : F.K) * AdjoinRoot.root F.toPoly ^ (i : ℕ)

/-- A valid presentation: `p` prime, the polynomial monic of degree at least one, coefficients
reduced, and irreducible. Then `F.K` is the field with `F.q` elements. -/
structure Valid : Prop where
  prime : F.p.Prime
  deg_pos : 1 ≤ F.deg
  monic : F.poly.getLast? = some 1
  reduced : ∀ a ∈ F.poly, a < F.p
  irreducible : Irreducible F.toPoly

/-- The prime field `F_p`, presented by the polynomial `X`. -/
def prime (p : ℕ) : FieldPres := ⟨p, [0, 1]⟩

end FieldPres

end GroupIso
