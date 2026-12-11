import GroupIso.GroupIsoSec.Problems
import GroupIso.Algo.FpLinAlg.PolyTime
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod

/-!
# `group:module-transport`: definitions for the algorithm

`group:module-transport` (the proof of `group:module-transport`). The proof inducts on `a = dim M`: it
finds the socle `U` of `M` (`group:finding-the-socle`), matches sums of simple modules (`group:matching-sums-simple-modules`), recurses on
`M/U` (`group:matching-socle-its-quotient`) and lifts the triples (`group:lifting-the-triples`). This file holds the semantic notions and the
list-level data that the steps of the recursion exchange.

* `Invariant θ W`, `IsSimpleSub θ W`, `socle θ`: invariant subspaces of a matrix representation
  `θ : G → Mat_a(K)`, the simple ones, and their sum, the socle (`group:finding-the-socle`).
* `colSpan s P`: the span of the first `s` columns of `P`; `lowerRight s X`: the lower right
  `(a - s) × (a - s)` block of `X`. If the first `s` columns of an invertible `P` span an invariant
  subspace `U`, then `P⁻¹ θ(q) P` is block upper triangular and `lowerRight s (P⁻¹ θ(q) P)` is the
  action on `M / U` in the basis given by the remaining columns.
* `SocleOut`, `SocleSpec`: the list-level output of the socle computation for one module (a basis
  adapted to the socle, its dimension, and the action on the quotient on the generators of `Q`)
  and its specification. `InstSocleSpec` asks it for both modules of an instance.
* `Semisimple I`: both modules of `I` are sums of simple modules (`group:matching-sums-simple-modules`).
* `cleanMat`, `cleanInst`: reshape matrices to the stated dimensions with entries at most `p`.
  This is the identity on valid instances (`cleanInst_eq_of_valid`), and it bounds the size of
  every frame of the recursion.
* `quotInst I d`: the instance on `M / U` and `M' / U'` (`group:matching-socle-its-quotient`).
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Turing.MultiTapeTM GroupIso.CayleyTable Matrix

/-! ### Invariant subspaces and the socle -/

section Socle

variable {K : Type*} [CommRing K] {G : Type*} [Monoid G] {a : ℕ}

/-- `W` is invariant under the matrices `θ q`. -/
def Invariant (θ : G →* Matrix (Fin a) (Fin a) K) (W : Submodule K (Fin a → K)) : Prop :=
  ∀ q, ∀ v ∈ W, θ q *ᵥ v ∈ W

/-- `W` is a simple submodule: invariant, nonzero, and with no invariant subspace strictly
between `0` and `W`. -/
def IsSimpleSub (θ : G →* Matrix (Fin a) (Fin a) K) (W : Submodule K (Fin a → K)) : Prop :=
  Invariant θ W ∧ W ≠ ⊥ ∧ ∀ W', Invariant θ W' → W' ≤ W → W' = ⊥ ∨ W' = W

/-- The socle: the sum of all simple submodules (`group:finding-the-socle`). -/
def socle (θ : G →* Matrix (Fin a) (Fin a) K) : Submodule K (Fin a → K) :=
  sSup {W | IsSimpleSub θ W}

/-- The span of the first `s` columns of `P`. -/
def colSpan (s : ℕ) (P : Matrix (Fin a) (Fin a) K) : Submodule K (Fin a → K) :=
  Submodule.span K {v | ∃ j : Fin a, (j : ℕ) < s ∧ v = fun i => P i j}

/-- The lower right `(a - s) × (a - s)` block of an `a × a` matrix. -/
def lowerRight (s : ℕ) (X : Matrix (Fin a) (Fin a) K) : Matrix (Fin (a - s)) (Fin (a - s)) K :=
  fun i j => X ⟨s + i, by omega⟩ ⟨s + j, by omega⟩

end Socle

/-! ### The output of the socle computation -/

/-- The socle data of one module, as lists: a change of basis `P` whose first `s` columns span the
socle, the dimension `s`, and the action on the quotient, `θV[r] = lowerRight s (P⁻¹ θ(q_r) P)`,
on the listed generators `q_r` of `Q`. -/
structure SocleOut where
  P : FMat
  s : ℕ
  θV : List FMat

namespace SocleOut

/-- Socle data as tuples. -/
def equivTuple : SocleOut ≃ FMat × ℕ × List FMat where
  toFun o := (o.P, o.s, o.θV)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of socle data. -/
noncomputable def enc : SocleOut ↪ List Bool :=
  encOfEquiv equivTuple (encPair encFMat (encPair encUnary (encList encFMat)))

/-- The encoding of the socle data of both modules. -/
noncomputable abbrev encPair' : SocleOut × SocleOut ↪ List Bool := encPair enc enc

end SocleOut

/-- **The specification of the socle data** of a module `θ : Q → Mat_a(F_p)` given on the listed
generators of `Q` (`group:finding-the-socle`, `group:matching-socle-its-quotient`): `P` is invertible, its first `s` columns span
the socle, and `θV` lists the action on the quotient by the socle, in the basis given by the
remaining columns, on the listed generators. -/
def SocleSpec (A : ActedTable) (hQ : IsGroupTable A.Q) (a : ℕ)
    (θ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p))
    (o : SocleOut) : Prop :=
  letI := hQ.group
  WellFormedMat A.p 1 a a o.P ∧ IsUnit (decMat (decFp A.p) a a o.P) ∧ o.s ≤ a ∧
    colSpan o.s (decMat (decFp A.p) a a o.P) = socle θ ∧ o.θV.length = A.qgens.length ∧
    ∀ (r : ℕ) (hr : r < A.qgens.length) (h : A.qgens[r] < A.Q.length),
      WellFormedMat A.p 1 (a - o.s) (a - o.s) (o.θV.getD r []) ∧
      decMat (decFp A.p) (a - o.s) (a - o.s) (o.θV.getD r []) =
        lowerRight o.s ((decMat (decFp A.p) a a o.P)⁻¹ * θ ⟨A.qgens[r], h⟩ *
          decMat (decFp A.p) a a o.P)

/-- The socle data of both modules of an instance. -/
def InstSocleSpec (I : ModuleCompatInst) (d : SocleOut × SocleOut) : Prop :=
  ∀ (hQ : IsGroupTable I.base.Q) θ θ',
    I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
    I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
    SocleSpec I.base hQ I.a θ d.1 ∧ SocleSpec I.base hQ I.a θ' d.2

/-- **Sums of simple modules** (`group:matching-sums-simple-modules`): both modules are equal to their socles. -/
def Semisimple (I : ModuleCompatInst) : Prop :=
  ∀ (hQ : IsGroupTable I.base.Q) θ θ',
    I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
    I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
    letI := hQ.group; socle θ = ⊤ ∧ socle θ' = ⊤

/-! ### Cleaning and the quotient instance -/

/-- Reshape a matrix to `k × k`, with entries `[x % (p + 1)]`. On well-formed matrices over `F_p`
this is the identity (`cleanMat_eq_of_wf`); its entries are always at most `p`. -/
def cleanMat (p k : ℕ) (A : FMat) : FMat :=
  (List.range k).map fun i => (List.range k).map fun j => [FpLA.entry (p + 1) A i j]

/-- Clean the matrices of an instance: at most one per generator of `Q`, each reshaped by
`cleanMat`. -/
def cleanList (I : ModuleCompatInst) (ts : List FMat) : List FMat :=
  (ts.take I.base.qgens.length).map (cleanMat I.base.p I.a)

/-- Clean both lists of matrices of an instance. -/
def cleanInst (I : ModuleCompatInst) : ModuleCompatInst :=
  ⟨I.base, I.a, cleanList I I.θ, cleanList I I.θ', I.budget⟩

/-- **The quotient instance** (`group:matching-socle-its-quotient`): the actions on `V = M/U` and `V' = M'/U'` on
the generators of `Q`, with the same group `Γ`. -/
def quotInst (I : ModuleCompatInst) (d : SocleOut × SocleOut) : ModuleCompatInst :=
  cleanInst ⟨I.base, I.a - d.1.s, d.1.θV, d.2.θV, I.budget⟩

end GroupIso.GroupIsoSec.ModAlg
