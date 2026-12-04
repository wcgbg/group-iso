import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Defs

/-!
# Step G7: the pairing patterns and the outcome of the pairing alternatives

Definitions for the case analysis of `tensor:affine-reduction` (proof of `tensor:affine-reduction`) between the direct tests and the parameter comparison (`tensor:affine-reduction`).

* `pairB C I i`: the computed invariant-pairing space `B_i = (V_j ⊗ V_l)^D` of Step G6
  (`W9Deep.bSp`, `{i, j, l} = {0, 1, 2}`, `j < l`) is nonzero, that is, the arguments `j` and `l`
  are paired (Definition `tensor:pairing-submodule`; `tensor:affine-reduction`:
  "Compute the pairing spaces"). The patterns are selected from these computed spaces (`tensor:what-failed-scalar-test-returns`: "The pairing cases are selected from the computed invariant-pairing spaces, not
  solely from names of defining-field twists").
* `noPairB`: no pairing at all, so `J(Z) = 0` (`tensor:affine-reduction`, `tensor:what-failed-scalar-test-returns`);
  `onePairB`: exactly one paired pair (`tensor:pairing-coordinate-formulas`(iii)); `unbalB`: one paired pair and the unpaired argument has greater prime-field
  dimension than both paired arguments (`tensor:g7-unbalanced-pairing`, `tensor:affine-reduction`);
  `balB`: one paired pair, otherwise (`tensor:balanced-pairing-contractions`, `tensor:affine-reduction`); `manyB`: at least two paired pairs, the self-dual and mixed general-linear
  patterns (`tensor:pairing-coordinate-formulas`(i), (ii), `tensor:pairing-coordinate-formulas`; `tensor:affine-reduction`).
* `ExtOut`, `DomOK`, `ExtOK`: the outcome of the pairing alternatives in the self-dual,
  mixed general-linear and balanced one-pair patterns, before the target test (`tensor:affine-reduction`): an outcome of `AltOut`; or the result of the test `y ∈ Ω` of the target, for a
  domain `Ω ∋ x` preserved by every `ρ_h` and by addition of `J(Z)` with a map `π = J̄ ∘ s`
  satisfying `(tensor:parameter-separation-laws)` (`tensor:parameter-separation-laws`), together with the
  scalar pairing parameters `π(x)`, `π(y)` when the test succeeds.
* `extFin`: the target test (`tensor:affine-reduction`: "Test the target as well. The domain is
  preserved by the whole `H`-action and by all `J(Z)`-translations, so failure of the target test
  proves emptiness"): emptiness when it fails, otherwise the scalar pairing parameters.
* `pairOf C algU algB algM`: the pairing alternatives, from algorithms for the unbalanced
  one-pair pattern, the balanced one-pair pattern and the patterns with at least two pairs.

Not a numbered environment.
-/

namespace GroupIso.W16Pair

open Matrix Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (bSp othJ othL tCall)
open GroupIso.W10Deep (jSpan)
open GroupIso.W11DeepT (locOf)
open GroupIso.W14G7P (AltOut encAlt AltOK G7Charge)
open GroupIso.W15Alt (PairOut emptyOut)

/-! ### The pairing patterns -/

/-- **The arguments other than `i` are paired**: the computed basis of
`B_i = (V_j ⊗ V_l)^D` (`W9Deep.bSp`, `tensor:pairing-map-its-parameters`) is not empty. -/
noncomputable def pairB (C : ℕ) (I : QTMTInst) (i : ℕ) : Bool :=
  decide (0 < (bSp C I (othJ i) (othL i)).length)

/-- **No pairing at all** (`tensor:affine-reduction`): every `B_i` is zero, so `J(Z) = 0`. -/
noncomputable def noPairB (C : ℕ) (I : QTMTInst) : Bool :=
  !(pairB C I 0 || pairB C I 1 || pairB C I 2)

/-- **Exactly one paired pair** (`tensor:pairing-coordinate-formulas`(iii)). -/
noncomputable def onePairB (C : ℕ) (I : QTMTInst) : Bool :=
  (pairB C I 0 && !pairB C I 1 && !pairB C I 2) || (!pairB C I 0 && pairB C I 1 && !pairB C I 2) ||
    (!pairB C I 0 && !pairB C I 1 && pairB C I 2)

/-- The arguments other than `i` are paired and the argument `i` has greater prime-field
dimension than both of them. -/
noncomputable def unbalAt (C : ℕ) (I : QTMTInst) (i : ℕ) : Bool :=
  pairB C I i && decide (I.d (othJ i) < I.d i) && decide (I.d (othL i) < I.d i)

/-- **The unbalanced one-pair pattern** (`tensor:affine-reduction`: "If there is exactly one paired
pair and the unpaired argument has greater prime-field dimension, apply Lemma
`tensor:g7-unbalanced-pairing`"). -/
noncomputable def unbalB (C : ℕ) (I : QTMTInst) : Bool :=
  onePairB C I && (unbalAt C I 0 || unbalAt C I 1 || unbalAt C I 2)

/-- **The balanced one-pair pattern** (`tensor:affine-reduction`: "For a single pair with a smaller or
equal unpaired argument, use Lemma `tensor:balanced-pairing-contractions`"). -/
noncomputable def balB (C : ℕ) (I : QTMTInst) : Bool := onePairB C I && !unbalB C I

/-- **At least two paired pairs**: the self-dual and mixed general-linear patterns
(`tensor:pairing-coordinate-formulas`(i), (ii), `tensor:pairing-coordinate-formulas`; `tensor:affine-reduction`). -/
noncomputable def manyB (C : ℕ) (I : QTMTInst) : Bool := !noPairB C I && !onePairB C I

/-! ### The outcome before the target test -/

/-- **The outcome of the pairing alternatives before the target test**: `(some o, -)` an outcome
of `AltOut`; `(none, t, a, b)` the result `t` of the target test `y ∈ Ω` and, when `t` holds, the
scalar pairing parameters `a = J̄(s(x))`, `b = J̄(s(y))`. -/
abbrev ExtOut : Type := Option AltOut × Bool × FVec × FVec

/-- The encoding of `ExtOut`. -/
noncomputable abbrev encExtOut : ExtOut ↪ List Bool :=
  encPair (encOption encAlt) (encPair encBool (encPair QTMTInst.encFVec QTMTInst.encFVec))

/-- **A domain with a separating map** at the comparison `tCall C f` (the hypotheses of
`tensor:affine-parameter-separation`, transported to `J(Z)` by `J̄`, with
the source and target left out): `Ω` is preserved by every `ρ_h` and by addition of `J(Z)`, and
`π = J̄ ∘ s : Ω → J(Z)` satisfies `π(ρ_h t) = ρ_h π(t)` and `π(t + j) = π(t) + j` (`j ∈ J(Z)`). -/
def DomOK (C : ℕ) (f : CallSt) (Ω : Set (Fin f.1.D → ZMod (pOf f)))
    (π : (Fin f.1.D → ZMod (pOf f)) → Fin f.1.D → ZMod (pOf f)) : Prop :=
  (∀ ρ, f.1.RepOK (decFp (pOf f)) ρ → ∀ h, ∀ t ∈ Ω,
      (f.1.L ρ h) *ᵥ t ∈ Ω ∧ π ((f.1.L ρ h) *ᵥ t) = (f.1.L ρ h) *ᵥ π t) ∧
    (∀ j ∈ jSpan C f, ∀ t ∈ Ω, t + j ∈ Ω ∧ π (t + j) = π t + j) ∧
    (∀ t ∈ Ω, π t ∈ jSpan C f)

/-- **A correct outcome before the target test** at the comparison `tCall C f` (`tensor:affine-reduction`): an outcome `o` of `AltOut` is correct (`W14G7P.AltOK`) and, in the format of exits
(a), (b), has the charge of the paper (`W14G7P.G7Charge`); otherwise there are a domain `Ω`
containing the source with a separating map `π` (`DomOK`) such that the returned test result
holds exactly when the target lies in `Ω`, and then the returned vectors represent `π(x)` and
`π(y)` (`tensor:affine-reduction`: "The source belongs to the explicitly tested domain `Ω` ... Test the
target as well ... Otherwise compute `s(x)` and `s(y)`"). -/
def ExtOK (R : TRoot) (C : ℕ) (f : CallSt) (e : ExtOut) : Prop :=
  (∀ o, e.1 = some o →
      AltOK R (tCall C f) o ∧ (o.1 = none → G7Charge C (tCall C f) (locOf (tCall C f) o.2))) ∧
    (e.1 = none → ∃ (Ω : Set (Fin f.1.D → ZMod (pOf f)))
      (π : (Fin f.1.D → ZMod (pOf f)) → Fin f.1.D → ZMod (pOf f)),
      DomOK C f Ω π ∧
      decVec (decFp (pOf f)) f.1.D (tCall C f).1.x ∈ Ω ∧
      (e.2.1 = true ↔ decVec (decFp (pOf f)) f.1.D (tCall C f).1.y ∈ Ω) ∧
      (e.2.1 = true →
        decVec (decFp (pOf f)) f.1.D e.2.2.1 = π (decVec (decFp (pOf f)) f.1.D (tCall C f).1.x) ∧
        decVec (decFp (pOf f)) f.1.D e.2.2.2 = π (decVec (decFp (pOf f)) f.1.D (tCall C f).1.y)))

/-! ### The algorithm of the pairing alternatives -/

/-- **The target test** (`tensor:affine-reduction`): an outcome of `AltOut` is returned as it is;
otherwise emptiness when the target test fails, and the scalar pairing parameters when it
succeeds. -/
def extFin (e : ExtOut) : PairOut :=
  e.1.elim (if e.2.1 then (none, e.2.2.1, e.2.2.2) else (some emptyOut, [], [])) fun o =>
    (some o, [], [])

/-- **The pairing alternatives** (`tensor:affine-reduction`), from an algorithm `algU` for the
unbalanced one-pair pattern (`tensor:g7-unbalanced-pairing`), an algorithm `algB` for the balanced
one-pair pattern and an algorithm `algM` for the patterns with at least two pairs (the last two
before the target test). The case without pairing does not reach this point
(`W16Pair.noPairB_false`). -/
noncomputable def pairOf (C : ℕ) (algU : CallSt → AltOut) (algB algM : CallSt → ExtOut)
    (g : CallSt) : PairOut :=
  if unbalB C g.1 then (some (algU g), [], [])
  else if balB C g.1 then extFin (algB g) else extFin (algM g)

end GroupIso.W16Pair
