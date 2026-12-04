import GroupIso.ThreeTensor.TTI2.Deep.T.T0
import GroupIso.ThreeTensor.TTI2.Deep.T.T0Type
import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.T

/-!
# Steps T2 and T3: the contraction algebras and the charges of the tensor reductions

Definitions for Steps T2 and T3 of Algorithm `tensor:algorithm` (`tensor:tensor-reductions`) and for the
charges of the outputs of the tensor reductions in the cost argument `tensor:g7-image-budget`
(`tensor:paying-repeated-choices-marked-images`).

On an ordinary comparison `g` with `A_i = V_i^*` (the modules `0, 1, 2` of the call), after Step T0
found the actions of the selected classical product `D` (preimage `D̂ = W12Cubic.Dh C g ρ`) on
`A₂` and `A₃^*` of the same type, with the recorded pairing `η` (`W13T.sameType`, a nondegenerate
`D`-invariant `N = matOf η ∈ V₂ ⊗ V₃`, i.e. an equivariant bijection `ι : A₂ → A₃^* = V₃`,
`λ ↦ Nᵀ λ`):

* `actA2 ρ h`: the action `(ρ₁(h)^{-1})^T` of `h` on `A₂` (coordinates of `V₂^*`);
* `endD C g ρ`: `𝔽 = End_D(A₂)` (`tensor:T2`), the matrices on `A₂` commuting with `D̂`;
* `opO N C`: the operator `O(v) = ι^{-1} C_v(T)` on `A₂` (`tensor:T2`), for the matrix `C` of the
  contraction `C_v(T) : A₂ → A₃^*` (`W11DeepT.contr`; as a map `λ ↦ Cᵀ λ`);
* `algB C g ρ N T S`: the unital algebra `𝓑_S = ⟨𝔽, O(v) : v ∈ S⟩` of a tuple `S` of three vectors
  of `A₁` (`tensor:T2`; a tuple of at most three vectors is a triple padded with zeros,
  since `O(0) = 0`);
* `Passes C g ρ N T S`: `𝓑_S` has a field quotient whose kernel annihilates a subspace of
  `𝔽`-dimension at least `a - r`, `a = dim_𝔽 A₂`, `r = ⌊a/32⌋` (`tensor:T2`), with the
  prime-field dimension `f (a - r)`, `f = [𝔽 : F_p]`;
* the charges of the outputs (`Charge23`, `ChargeOut`) and the specification `T23OK` of Steps T2
  and T3 (with Step T4 after Step T3(c)).

Not a numbered environment.
-/

namespace GroupIso.W14T23

open Matrix
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (TCore encTCore CoreOK contr actA actC)
open GroupIso.W12Glue (TIn)
open GroupIso.W13T (sameType matOf)

/-! ### The contraction algebras -/

section Alg

variable {C : ℕ} (g : CallSt) [Fact (pOf g).Prime]
  (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g)))

/-- The action of `h ∈ H` on `A₂ = V₂^*`: `(ρ₁(h)^{-1})^T`. -/
noncomputable def actA2 (h : g.1.H) : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g)) :=
  (ρ 1 h)⁻¹ᵀ

/-- **`𝔽 = End_D(A₂)`** (`tensor:T2`, `tensor:T2-proof`): the matrices on `A₂` commuting with the action of
the preimage `D̂` of the selected classical product `D`. -/
noncomputable def endD (C : ℕ) : Subalgebra (ZMod (pOf g)) (Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1))
    (ZMod (pOf g))) :=
  Subalgebra.centralizer (ZMod (pOf g)) {X | ∃ h ∈ GroupIso.W12Cubic.Dh C g ρ, X = actA2 g ρ h}

/-- A `d₁ × d₂` matrix as a square matrix, when `d₁ = d₂`. -/
def sqM {K : Type*} {d1 d2 : ℕ} (h : d1 = d2) (M : Matrix (Fin d1) (Fin d2) K) :
    Matrix (Fin d1) (Fin d1) K :=
  M.submatrix id (Fin.cast h)

/-- **The operator `O(v) = ι^{-1} C_v(T)` on `A₂`** (`tensor:T2`), for the matrix `N` of the
recorded pairing `ι : A₂ → A₃^*`, `λ ↦ Nᵀ λ`, and the matrix `Cv` of the contraction
`C_v(T) : A₂ → A₃^*`, `λ ↦ Cvᵀ λ`. -/
noncomputable def opO {K : Type*} [Field K] {d1 d2 : ℕ} (N Cv : Matrix (Fin d1) (Fin d2) K) :
    Matrix (Fin d1) (Fin d1) K :=
  if h : d1 = d2 then ((sqM h N)ᵀ)⁻¹ * (sqM h Cv)ᵀ else 0

/-- **The algebra `𝓑_S = ⟨𝔽, O(v) : v ∈ S⟩`** (`tensor:T2`) of a triple `S` of vectors of
`A₁`, for the pairing matrix `N` and the tensor `T`. -/
noncomputable def algB (C : ℕ) (N : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 2)) (ZMod (pOf g)))
    (T : Fin (shapeDim g.1.d rootShape) → ZMod (pOf g)) (S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g)) :
    Subalgebra (ZMod (pOf g)) (Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) :=
  Algebra.adjoin (ZMod (pOf g)) ((endD g ρ C : Set _) ∪ Set.range fun i => opO N (contr g.1.d (S i) T))

/-- `f = [𝔽 : F_p]`. -/
noncomputable def fDeg (C : ℕ) : ℕ := Module.finrank (ZMod (pOf g)) (endD g ρ C)

/-- `a = dim_𝔽 A₂`. -/
noncomputable def aDim (C : ℕ) : ℕ := g.1.d 1 / fDeg g ρ C

/-- `r = ⌊a/32⌋` (`tensor:T2`). -/
noncomputable def rDef (C : ℕ) : ℕ := aDim g ρ C / 32

/-- The annihilator `{u ∈ A₂ : x u = 0 for all x ∈ B with φ(x) = 0}` of the kernel of `φ`. -/
def annKer {K : Type*} [Field K] {n : ℕ} {L : Type*} [Semiring L]
    (B : Subalgebra K (Matrix (Fin n) (Fin n) K)) (φ : B →+* L) : Submodule K (Fin n → K) where
  carrier := {u | ∀ x : B, φ x = 0 → (x : Matrix (Fin n) (Fin n) K) *ᵥ u = 0}
  add_mem' := fun ha hb x hx => by rw [mulVec_add, ha x hx, hb x hx, add_zero]
  zero_mem' := fun x _ => mulVec_zero _
  smul_mem' := fun c u hu x hx => by rw [mulVec_smul, hu x hx, smul_zero]

/-- **The triple `S` passes the test of Step T2** (`tensor:T2`): `𝓑_S` has a field
quotient `φ : 𝓑_S → 𝕂` whose kernel annihilates a subspace of `A₂` of `𝔽`-dimension at least
`a - r`, i.e. of prime-field dimension at least `f (a - r)`. -/
def Passes (C : ℕ) (N : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 2)) (ZMod (pOf g)))
    (T : Fin (shapeDim g.1.d rootShape) → ZMod (pOf g)) (S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g)) :
    Prop :=
  ∃ (K : Type) (_ : Field K) (φ : algB g ρ C N T S →+* K),
    fDeg g ρ C * (aDim g ρ C - rDef g ρ C) ≤ Module.finrank (ZMod (pOf g)) (annKer _ φ)

end Alg

/-! ### The charges of the outputs -/

/-- The decoded tensor `T` of a call. -/
noncomputable abbrev dT (g : CallSt) : Fin (shapeDim g.1.d rootShape) → ZMod (pOf g) :=
  decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) g.1.x

/-- The decoded tensor `T'` of a call. -/
noncomputable abbrev dT' (g : CallSt) : Fin (shapeDim g.1.d rootShape) → ZMod (pOf g) :=
  decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) g.1.y

/-- The pairing matrix `N` recorded by Step T0 (the first nondegenerate listed basis vector of
`(V₂ ⊗ V₃)^D`, `W13T.sameType`). -/
noncomputable def pairN (C : ℕ) (g : CallSt) : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 2)) (ZMod (pOf g)) :=
  matOf (decVec (decFp (pOf g)) (g.1.d 1 * g.1.d 2) ((sameType C g.1).getD []))

/-- **The charge of a same-type tuple choice** (`tensor:T2`, `tensor:ordinary-tuples`
`tensor:T2-proof`, and the charge in the proof of `tensor:g7-image-budget`): the outcome
is a family of at most `p^{3 dim A₁}` candidate cosets (at most three marks in the smallest
argument) of one group `K = ⟨gs⟩` that fixes a triple `S` of vectors of `A₁` failing the test of
Step T2 for `T` and the contractions `C_v(T)`, `v ∈ S`. The consumer derives from the failed test
(the bad-tuple alternative (ii) of `tensor:field-quotient-alternative`) that the
new natural constituents of `A₂` under `K` have dimension at most `63 dim A₂ / 64`, so the tuple
choice is a final charge of at most `6 c₀` (`tensor:g7-image-budget`). -/
structure TupleCharge (R : TRoot) (C : ℕ) (g : CallSt) (o : TCore) : Prop where
  none : o.1 = none
  len : o.2.1.length ≤ pOf g ^ (3 * g.1.d 0)
  tuple : ∃ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g),
    ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
      (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ →
      ¬ Passes g ρ C (pairN C g) (dT g) S ∧
      ∀ σ ∈ genGroup g.1.m o.2.2, ∃ h : g.1.H, h.1 = σ ∧
        ∀ i, actA ρ h (S i) = S i ∧ actC ρ h (contr g.1.d (S i) (dT g)) = contr g.1.d (S i) (dT g)

/-- **The charges of an outcome of Steps T2 and T3** (with Step T4 after Step T3(c)), as used by
`tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`): a complete answer (rejection, or the degree-2
completion of Step T3(b): "field cases completed locally", `tensor:paying-repeated-choices-marked-images`, `tensor:tensor-reduction-proof`), at
most one coset (Step T3(a) and Step T4: "unbranched proper subspace restrictions ... add no
persistent list", `tensor:paying-repeated-choices-marked-images`), or a same-type tuple choice (`TupleCharge`). -/
def Charge23 (R : TRoot) (C : ℕ) (g : CallSt) (o : TCore) : Prop :=
  o.1 ≠ none ∨ o.2.1.length ≤ 1 ∨ TupleCharge R C g o

/-- **The specification of Steps T2 and T3** for an outcome function `t23` (`tensor:tensor-reductions`,
`tensor:ordinary-tuples`, `tensor:ordinary-field-maps`, `tensor:ordinary-kernel-reduction`,
`tensor:tensor-details`): on an input of the tensor reductions whose first argument has the least dimension,
with nonzero tensors, on which Step T0 found the same type (`sameType C g.1 ≠ none`), an outcome
`t23 g = some o` is correct (`CoreOK`) and carries its charge (`Charge23`); and `t23 g = none`
(Step T3(c): continue at Step T4) only when every contraction of either tensor has rank at most
`dim A₂ / 32` (`(tensor:T3-zero-rank)`, `tensor:ordinary-field-maps`: rank at most `f r ≤ n / 32`). -/
def T23OK (R : TRoot) (C : ℕ) (t23 : CallSt → Option TCore) : Prop :=
  ∀ g, TIn R C g → g.1.d 0 ≤ g.1.d 1 → g.1.d 0 ≤ g.1.d 2 →
    decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
    sameType C g.1 ≠ none →
    (∀ o, t23 g = some o → CoreOK R g o ∧ Charge23 R C g o) ∧
    (t23 g = none → ∀ a : Fin (g.1.d 0) → ZMod (pOf g),
      32 * (contr g.1.d a (dT g)).rank ≤ g.1.d 1 ∧ 32 * (contr g.1.d a (dT' g)).rank ≤ g.1.d 1)

/-- **The call after the permutation of the positions of Step T0** (`tensor:T0`): the call
itself if `dim A₁` is least, otherwise the call rotated once (`dim A₂` least) or twice
(`W13T.reord`). -/
def permC (f : CallSt) : CallSt :=
  if f.1.d 0 ≤ f.1.d 1 ∧ f.1.d 0 ≤ f.1.d 2 then f
  else if f.1.d 1 ≤ f.1.d 2 then GroupIso.W13T.rotC f else GroupIso.W13T.rotC (GroupIso.W13T.rotC f)

/-- **The charges of an outcome of Step T0 with Steps T1–T4** at the permuted call `g'`
(`permC`), as used by `tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`): `g'` is an input of the
tensor reductions with `dim A₁` least, and the outcome is

* the outcome of Step T1 for different types (`sameType C g'.1 = none`; with `A₂` irreducible
  under `D`, there is no equivariant bijection `A₂ → A₃^*`, `W13T.sameType_none`): at most
  `p^{dim A₁}` cosets of the stabilizer of a mark of rank at least `dim A₁ / 64` (`tensor:T1`; its loss in `ν` is `tensor:g7-offdiagonal-progress`); or
* an outcome of Steps T2–T3 with its charge, after Step T0 found the same type (`Charge23`); or
* at most one coset (Step T4 after Step T1). -/
def ChargeOut (R : TRoot) (C : ℕ) (alg2 : EvalQTMTInst → TransOut) (g' : CallSt) (o : TCore) :
    Prop :=
  TIn R C g' ∧ g'.1.d 0 ≤ g'.1.d 1 ∧ g'.1.d 0 ≤ g'.1.d 2 ∧
    ((sameType C g'.1 = none ∧ GroupIso.W11DeepT.t1With alg2 g' = some o ∧
        o.2.1.length ≤ pOf g' ^ g'.1.d 0) ∨
      (sameType C g'.1 ≠ none ∧ Charge23 R C g' o) ∨
      o.2.1.length ≤ 1)

/-- **The charges of Step T0** (with Steps T1–T4) at the comparison `g`, for the outcome function
`t0` of `W13Glue.T0Spec`: when both tensors are nonzero, `t0 g = none` (the dispatcher continues
with Step T1, `W11DeepT.t1With alg2`, and Step T4) only when `dim A₁` is least and Step T0 found
different types, and every outcome `t0 g = some o` carries its charge at the permuted call
(`ChargeOut`). -/
def T0Charge (R : TRoot) (C : ℕ) (alg2 : EvalQTMTInst → TransOut) (t0 : CallSt → Option TCore)
    (g : CallSt) : Prop :=
  decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
    (t0 g = none → g.1.d 0 ≤ g.1.d 1 ∧ g.1.d 0 ≤ g.1.d 2 ∧ sameType C g.1 = none) ∧
    ∀ o, t0 g = some o → ChargeOut R C alg2 (permC g) o

end GroupIso.W14T23
