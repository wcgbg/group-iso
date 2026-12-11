import GroupIso.Classical.Pairing.Base
import GroupIso.Deg2.Classical

/-!
# Prime-field natural modules of a central product and occurrence in degree at most two

Definitions for the partition `2 + 1` of `cubic:detection` (`tensor:cubic-targets-semisimple-comparison`, `cubic:detection`):
the prime-field natural or dual modules of the factors of an explicit central product
(`natMatC`, `IsNatFp`) and occurrence in degree at most two over `F_p` (`OccursDeg2Fp`).

**History.** Until wave 10 this file also held the derived-form axiom
`steinberg_cubic_witness_two_one` (actual submodules with one composition type outside degree
two, for two positions on one factor and the third on another, stated over `F_p`). A review found
that its derivation included the formalizer's own steps (the descent to `F_p` through
`E = End(B)`), not only the cited sources. It was removed: the same statement is now the theorem
`GroupIso.W10Ax.cubic_witness_two_one` (`ThreeTensor/Alg3/W10Ax/Final.lean`), proved from the
square axiom `steinberg_square_witness`, since restricted to equal twists as
`steinberg_square_witness_eqTwist` (`Structural/SteinbergSquare.lean`: the square
constituents of [GuralnickTiep2005, §3.2] with [SteinbergLectures, Thms 41 and 43], over the
defining field), with the descent of `cubic:field-descent` and the simple layers of `cubic:detection` proved in Lean. The definitions stay here, unchanged, because their consumers refer to
them as `Cited.IsNatFp` and `Cited.OccursDeg2Fp`.

**Imports.** `GroupIso.Classical.Pairing.Base` (simple subquotients and their isomorphisms) and
`GroupIso.Deg2.Classical` (explicit central products of classical groups).

**Formalization status.** Definitions only; no axiom.
-/

namespace GroupIso.Cited

open GroupIso.Classical GroupIso.Deg2 Matrix
open scoped TensorProduct

/-- The matrix of `x ∈ ∏ G_i` on the natural module (`b = false`) or on the dual module
(`b = true`) of the factor `j`. This is `Deg2.Alg.natActD` (by definition), repeated here so that
this file need not import the degree-two algorithm. -/
noncomputable def natMatC (cp : CentralProductPres) (j : cp.ι) (b : Bool) (x : cp.Cover) :
    Matrix (Fin (cp.factors[j]).n) (Fin (cp.factors[j]).n) (cp.factors[j]).K :=
  if b then Matrix.transpose ((x j).1⁻¹).1 else (x j).1.1

/-- A prime-field representation `ρX` of the cover `∏ G_i` is, through an additive (hence
`F_p`-linear) isomorphism, the natural (`b = false`) or dual (`b = true`) module `K_j^{n_j}` of
the factor `j`. -/
def IsNatFp {p : ℕ} (cp : CentralProductPres) (j : cp.ι) (b : Bool) {X : Type} [AddCommGroup X]
    [Module (ZMod p) X] (ρX : Representation (ZMod p) cp.Cover X) : Prop :=
  ∃ eX : X ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K),
    ∀ x v, eX (ρX x v) = natMatC cp j b x *ᵥ eX v

/-- **Occurrence in degree at most two, over the prime field** (`tensor:cubic-targets-semisimple-comparison`, the set
`𝓛₂`, for the factors `js`). A simple subquotient `N/P` of a prime-field representation of the
cover occurs in degree at most two if the cover acts trivially on it (the trivial module), or it
is isomorphic to a simple subquotient of a natural or dual module of a factor in `js`, or of a
prime-field tensor product of two such modules. Frobenius twists need not be listed: over `F_p`
a twisted natural module is isomorphic to the natural module (by the Frobenius map of the
coordinates). -/
def OccursDeg2Fp {p : ℕ} [Fact p.Prime] (cp : CentralProductPres) (js : List cp.ι) {W : Type}
    [AddCommGroup W] [Module (ZMod p) W] (ρ : Representation (ZMod p) cp.Cover W)
    (N P : Submodule (ZMod p) W) : Prop :=
  (∀ g, ∀ x ∈ N, ρ g x - x ∈ P) ∨
  (∃ j ∈ js, ∃ (b : Bool) (X : Type) (_ : AddCommGroup X) (_ : Module (ZMod p) X)
      (ρX : Representation (ZMod p) cp.Cover X), IsNatFp cp j b ρX ∧
      ∃ N' P' : Submodule (ZMod p) X, IsSimpleSubquot ρX N' P' ∧ SubquotIso ρ N P ρX N' P') ∨
  (∃ j ∈ js, ∃ j' ∈ js, ∃ (b b' : Bool) (X Y : Type) (_ : AddCommGroup X)
      (_ : Module (ZMod p) X) (_ : AddCommGroup Y) (_ : Module (ZMod p) Y)
      (ρX : Representation (ZMod p) cp.Cover X) (ρY : Representation (ZMod p) cp.Cover Y),
      IsNatFp cp j b ρX ∧ IsNatFp cp j' b' ρY ∧
      ∃ N' P' : Submodule (ZMod p) (X ⊗[ZMod p] Y), IsSimpleSubquot (ρX.tprod ρY) N' P' ∧
        SubquotIso ρ N P (ρX.tprod ρY) N' P')

end GroupIso.Cited
