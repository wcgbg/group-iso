import GroupIso.ThreeTensor.TTI2.Deep.G7P.Charge
import GroupIso.ThreeTensor.TTI2.Deep.G7.ExitC

/-!
# Step G7: the direct exit (i), the parameter stage, and the outcome of the remaining alternatives

Definitions for the proof of `W14G7P.g7_alt_paper` (`tensor:affine-reduction`,
proof of `tensor:affine-reduction`).

* `deltaL`, `wVec`: `δ_s = ρ_s(x) + c_s - x` on the listed generators `s` and `w = y - x`
  (`tensor:affine-direct-exits`);
* `exitIB`, `wInB`: the test (i) of `tensor:affine-direct-exits`:
  every `δ_s` lies in `J(Z)`; and the test `w ∈ J(Z)` (`tensor:affine-direct-exits`);
* `callI g`: the comparison inside `J(Z)` of exit (i): the call `g` with translations `δ_s`,
  source `0` and target `w` (`tensor:affine-direct-exits`, with `𝒮/ker 𝒥 ≅ J(Z)`);
* `callP g a b`: the parameter comparison of `tensor:affine-parameter-separation`, transported to `J(Z)` by `J̄`: the call `g` with its translations,
  source `a = J̄(s(x))` and target `b = J̄(s(y))`;
* `PairOut`, `ParamOK`: the outcome of the remaining alternatives of the case analysis
  (`tensor:affine-reduction`): an outcome of `AltOut`, or the scalar pairing parameters
  `J̄(s(x)), J̄(s(y))` of a map `s` with the laws `(tensor:parameter-separation-laws)` (`tensor:parameter-separation-laws`) on a domain `Ω ∋ x, y` (`tensor:affine-reduction`);
* `altOf C algJ alg2`: the algorithm of the case analysis from an algorithm `algJ` of the
  comparisons inside `J(Z)` and an algorithm `alg2` of the remaining alternatives.

Not a numbered environment.
-/

namespace GroupIso.W15Alt

open Matrix Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr pOf instM)
open GroupIso.Deg2.Alg2 (affSub parQ)
open GroupIso.Deg2.Alg2.FpA (vecAddP vecNegP normVecP)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (gData jBasis zeroZ tCall)
open GroupIso.W10Deep (jSpan)
open GroupIso.W12G7 (withPts)
open GroupIso.W14G7P (AltOut encAlt)

/-- **The pairing submodule `J(Z)` of a call `g`**: the span of the listed vectors
`W9Deep.jBasis C g.1` (`tensor:pairing-map-its-parameters`). At the comparison produced by Step G6 it is
`W10Deep.jSpan C f`. -/
noncomputable def jz (C : ℕ) (g : CallSt) : Submodule (ZMod (pOf g)) (Fin g.1.D → ZMod (pOf g)) :=
  spanVecs (decFp (pOf g)) g.1.D (jBasis C g.1)

/-! ### The direct test (i) -/

/-- **The listed values `δ_s = ρ_s(x) + c_s - x`** on the generators `s` (`tensor:affine-direct-exits`). -/
noncomputable def deltaL (I : QTMTInst) : List FVec :=
  (List.range I.gens.length).map fun s => affSub (parQ I) (gData I s) I.x I.x

/-- **`w = y - x`** (`tensor:affine-direct-exits`). -/
def wVec (I : QTMTInst) : FVec :=
  vecAddP I.field.p I.x.length I.y (vecNegP I.field.p I.x.length I.x)

/-- **The test (i) of `tensor:affine-direct-exits`**: every listed `δ_s`
lies in `J(Z)`, the span of `W9Deep.jBasis C`. -/
noncomputable def exitIB (C : ℕ) (I : QTMTInst) : Bool :=
  (deltaL I).all fun v => FpLA.memSpan I.field.p I.x.length (jBasis C I) v

/-- **The test `w ∈ J(Z)`** (`tensor:affine-direct-exits`). -/
noncomputable def wInB (C : ℕ) (I : QTMTInst) : Bool :=
  FpLA.memSpan I.field.p I.x.length (jBasis C I) (wVec I)

/-- **The comparison inside `J(Z)` of exit (i)** (`tensor:affine-direct-exits`): the call `g` with
translations `δ_s`, source `0` and target `w`. Its transporter `{h : δ_h = w}` is that of `g`. -/
noncomputable def callI (g : CallSt) : CallSt :=
  withPts g g.1.N (deltaL g.1) (zeroZ g.1) (wVec g.1)

/-! ### The parameter stage -/

/-- **The parameter comparison** (`tensor:affine-parameter-separation`, transported to `J(Z)` by the isomorphism `J̄ : 𝒮/ker 𝒥 → J(Z)`): the call `g` with
its translations, source `a` and target `b` (normalized). Its transporter is
`{h : ρ_h(a) + c_h = b}`. -/
noncomputable def callP (g : CallSt) (a b : FVec) : CallSt :=
  withPts g g.1.N g.1.c (normVecP g.1.field.p g.1.x.length a) (normVecP g.1.field.p g.1.x.length b)

/-- **The outcome of the remaining alternatives of the case analysis** (`tensor:affine-reduction`):
`(some o, -)` an outcome `o` of `AltOut`, or `(none, a, b)` the scalar pairing parameters
`a = J̄(s(x))`, `b = J̄(s(y))`. -/
abbrev PairOut : Type := Option AltOut × FVec × FVec

/-- The encoding of `PairOut`. -/
noncomputable abbrev encPairOut : PairOut ↪ List Bool :=
  encPair (encOption encAlt) (encPair QTMTInst.encFVec QTMTInst.encFVec)

/-- **The scalar pairing parameters** at the comparison `tCall C f` (`tensor:affine-reduction`, with the
hypotheses of `tensor:affine-parameter-separation`, transported to `J(Z)` by `J̄`):
there are a set `Ω` containing the source and the target, preserved by every `ρ_h` and by addition
of `J(Z)`, and a map `π = J̄ ∘ s : Ω → J(Z)` with `π(ρ_h t) = ρ_h π(t)` and `π(t + j) = π(t) + j`
(`j ∈ J(Z)`), such that `a`, `b` represent `π(x)`, `π(y)`. -/
def ParamOK (C : ℕ) (f : CallSt) (a b : FVec) : Prop :=
  ∃ (Ω : Set (Fin f.1.D → ZMod (pOf f)))
    (π : (Fin f.1.D → ZMod (pOf f)) → Fin f.1.D → ZMod (pOf f)),
    decVec (decFp (pOf f)) f.1.D (tCall C f).1.x ∈ Ω ∧
    decVec (decFp (pOf f)) f.1.D (tCall C f).1.y ∈ Ω ∧
    (∀ ρ, f.1.RepOK (decFp (pOf f)) ρ → ∀ h, ∀ t ∈ Ω,
      (f.1.L ρ h) *ᵥ t ∈ Ω ∧ π ((f.1.L ρ h) *ᵥ t) = (f.1.L ρ h) *ᵥ π t) ∧
    (∀ j ∈ jSpan C f, ∀ t ∈ Ω, t + j ∈ Ω ∧ π (t + j) = π t + j) ∧
    (∀ t ∈ Ω, π t ∈ jSpan C f) ∧
    decVec (decFp (pOf f)) f.1.D a = π (decVec (decFp (pOf f)) f.1.D (tCall C f).1.x) ∧
    decVec (decFp (pOf f)) f.1.D b = π (decVec (decFp (pOf f)) f.1.D (tCall C f).1.y)

/-! ### Outcomes -/

/-- Emptiness (a complete answer). -/
def emptyOut : AltOut := (none, (some none, [], []))

/-- A complete answer `a`. -/
def ansOut (a : GroupIso.TransOut) : AltOut := (none, (some a, [], []))

/-- **The outcome of the parameter comparison** (`tensor:affine-reduction`): emptiness for an empty
answer; for an answer `u K`, the single candidate coset `u K` of exit (b). Its subgroup is proper after direct test (ii) fails (`W15Alt.param_half`). -/
def paramOut : GroupIso.TransOut → AltOut
  | none => emptyOut
  | some (u, gs) => (none, (none, [u], gs))

/-- **The case analysis of `tensor:affine-reduction`**, from an algorithm
`algJ` of the comparisons inside `J(Z)` and an algorithm `alg2` of the remaining alternatives:
if the test (i) of `tensor:affine-direct-exits` holds, emptiness when `w ∉ J(Z)` and otherwise
the complete answer of the comparison inside `J(Z)` (exit (a)); otherwise the outcome of `alg2`,
or, when `alg2` returns the scalar pairing parameters, the outcome of the parameter comparison. -/
noncomputable def altOf (C : ℕ) (algJ : CallSt → GroupIso.TransOut) (alg2 : CallSt → PairOut)
    (g : CallSt) : AltOut :=
  if exitIB C g.1 then (if wInB C g.1 then ansOut (algJ (callI g)) else emptyOut)
  else (alg2 g).1.elim (paramOut (algJ (callP g (alg2 g).2.1 (alg2 g).2.2))) id

end GroupIso.W15Alt
