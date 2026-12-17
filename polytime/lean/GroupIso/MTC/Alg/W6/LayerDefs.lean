import GroupIso.MTC.Alg.W6.Norm

/-!
# One radical layer of the lifting algorithm: the states and the specification

`thm:matrix-tuple-now`, the step of the proof of `thm:matrix-tuple-now` from layer `i` to layer
`i + 1`. Write `J = rad F` and `H_i = {g ∈ F^× : g^* g ≡ 1 (mod J^i)}` (`subsec:lifting`).
The state at layer `i` is a solution `x_i ∈ F^×` of `x^* x ≡ h (mod J^i)` and units of `H_i`
that generate `H_i` modulo the normal subgroup `1 + J^i` (`SolMod`, `GensMod`); at `i = 1` this
is the output of `lem:semisimple-quotient`. The paper adjoins generators of `1 + J^i`
(`thm:matrix-tuple-now`) and keeps all of `H_i`; generation modulo `1 + J^i` is the same datum, since
an algorithm with access to `J` can add those generators itself.

* `NormInst.SolMod`, `NormInst.GensMod`, `NormInst.LayerSpec`: the states and the specification
  of one layer, with at most `genBound = 2 n² f` generators (a subgroup of
  `(M(n, q) × M(n, q))^×`, of order at most `q^{2n²} = 2^{2n² f}`, has a generating set of that
  size).
* `encLayerIn`: the encoding of the inputs of one layer.

These definitions were moved unchanged from `MTC/Alg/W6/Layer.lean`, which holds `layer_step`, so
that the algorithm of one layer (`MTC/Alg/W7/`) can use them.
-/

namespace GroupIso.W6MTC

open Turing.MultiTapeTM GroupIso.MTC

namespace NormInst

variable (x : NormInst)

/-- The algebra `F` of the instance (`x.toSSQ.F`). -/
noncomputable abbrev FF : Subalgebra x.field.K (E x.n x.field.K) :=
  FAlg (decTuple x.field.dec x.n x.B x.B.length)

/-- The radical `J = rad F` (`x.toSSQ.J`). -/
noncomputable abbrev JJ : Submodule x.field.K (E x.n x.field.K) := radF (decTuple x.field.dec x.n x.B x.B.length)

/-- The element `h` (`x.toSSQ.hE`). -/
noncomputable abbrev hh : E x.n x.field.K := decPair x.field.dec x.n x.h

/-- `w` solves the norm equation modulo `J^i`: `w ∈ F^×` and `w^* w - h ∈ J^i`. -/
def SolMod (i : ℕ) (w : FPair) : Prop :=
  ∃ y : (E x.n x.field.K)ˣ, (y : E x.n x.field.K) = decPair x.field.dec x.n w ∧
    (y : E x.n x.field.K) ∈ x.FF ∧
    estar x.n x.field.K y * y - x.hh ∈ x.JJ ^ i

/-- The listed units lie in `H_i = {g ∈ F^× : g^* g - 1 ∈ J^i}` and generate it modulo
`1 + J^i`: every `g ∈ H_i` differs from an element of the generated group by an element of
`J^i`. -/
def GensMod (i : ℕ) (S : List FPair) : Prop :=
  ∃ gs : List (E x.n x.field.K)ˣ,
    List.Forall₂ (fun (l : FPair) (u : (E x.n x.field.K)ˣ) => decPair x.field.dec x.n l = u) S gs ∧
    (∀ u ∈ gs, (u : E x.n x.field.K) ∈ x.FF ∧
      estar x.n x.field.K u * u - 1 ∈ x.JJ ^ i) ∧
    ∀ g : (E x.n x.field.K)ˣ, (g : E x.n x.field.K) ∈ x.FF →
      estar x.n x.field.K g * g - 1 ∈ x.JJ ^ i →
      ∃ w ∈ Subgroup.closure {v | v ∈ gs}, (g : E x.n x.field.K) - w ∈ x.JJ ^ i

/-- The bound `2 n² f` on the number of generators. -/
def genBound : ℕ := 2 * x.n * x.n * x.field.deg

/-- The specification of one layer, from layer `i` to layer `i + 1`: `none` when no element of
`F^×` solves the norm equation modulo `J^{i+1}`; otherwise a solution modulo `J^{i+1}` and at
most `2 n² f` units generating `H_{i+1}` modulo `1 + J^{i+1}`. -/
def LayerSpec (i : ℕ) (out : Option FPair × List FPair) : Prop :=
  match out.1 with
  | none => ¬∃ y : (E x.n x.field.K)ˣ, (y : E x.n x.field.K) ∈ x.FF ∧
      estar x.n x.field.K y * y - x.hh ∈ x.JJ ^ (i + 1)
  | some w => x.SolMod (i + 1) w ∧ x.GensMod (i + 1) out.2 ∧ out.2.length ≤ x.genBound

end NormInst

/-- The encoding of the inputs of one layer: the instance, the layer `i`, the solution `x_i` and
the generators of `H_i`. -/
noncomputable abbrev encLayerIn : NormInst × ℕ × FPair × List FPair ↪ List Bool :=
  encPair NormInst.enc (encPair encUnary (encPair encFPair (encList encFPair)))

end GroupIso.W6MTC
