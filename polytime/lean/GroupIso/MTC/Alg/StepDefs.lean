import GroupIso.MTC.Alg.SLPEval
import GroupIso.MTC.Alg.DigitsPolyTime
import GroupIso.MTC.Alg.LayerList
import GroupIso.GroupIsoSec.SmallSubset.Defs

/-!
# The point affine transporter along a flag: the algorithm

The algorithm of the proof of `prop:affine-transporter-flag` (`subsec:lifting`), on lists.

The action is first moved so that the source point is `0` (`AffAct.shift`): the generator
matrices become `T⁻¹ A_s T` with `T` the translation by `u`, and the target becomes `t = v - u`.
Then the flag `0 = Q_0 < ⋯ < Q_r = Q` is processed from the top (`stepL` for `j = r - 1, …, 0`).
Before the step for `j`, the state is the coset of the `g ∈ H` with `α_g(0) ∈ t + Q_{j+1}`: a
witness `a` and generators of the stabilizer `K` of `0 + Q_{j+1}`, each with its affine matrix.
The step applies `transport:fiber` to the layer `Q_{j+1}/Q_j`:

* the layer gets coordinates (`cplL`, `lamL`) and its `M = q^e ≤ q^d` points are numbered
  (`ptL`, `idxL`); every generator of `K` gets its permutation of the points (`lpL`);
* the target point is the class of `α_{a⁻¹}(t)` (`tgtL`);
* one point transporter `sims71_transporter` in the action of `K` on `Fin m ⊔ Fin M`, from the
  class of `0` to the target, gives the next coset (`postL`): the new witness `a w`, and the
  stabilizer generators restricted to `Fin m`, reduced to a succinct generating set
  (`sims71_succinctGens`, `prelim:permutation-model`); their matrices are the program of the transporter
  evaluated on the matrices of the generators (`evalL`, `prop:affine-transporter-flag`).

The black boxes, the point transporter with its program `tr` and the succinct generating set
`sg`, are parameters. Every element of the state is normalized (`normL`, matrices in normal
form, at most `m²` generators), which changes nothing on valid inputs and bounds the state on
every input.
-/

namespace GroupIso.MTC.Alg

open GroupIso.FqLA GroupIso.GroupIsoSec.SmallSubsetAlg

/-- The point transporter with its program, on tuples `((n, gens), u, v)`. -/
abbrev TrPAlg := (ℕ × List (List ℕ)) × ℕ × ℕ → TransOut × SLP

/-- The succinct generating set, on tuples `(n, gens)`: indices into `gens`. -/
abbrev SgPAlg := ℕ × List (List ℕ) → List ℕ

/-- An element: a permutation listed by images, and its affine matrix. -/
abbrev Elt := List ℕ × FMat

/-- The state: empty, or a witness and generators of the stabilizer. -/
abbrev St := Option (Elt × List Elt)

/-- The spanning vectors of `Q_j`: `flag[j-1]`, and none for `j = 0`. -/
def wsOf (flag : List (List FVec)) (j : ℕ) : List FVec :=
  if 0 < j then flag.getD (j - 1) [] else []

variable (F : FieldPres)

/-- The permutation of the `M` numbered points of the layer by the element with matrix `A`,
shifted by `m`. The layer has the basis `CpM` (`D × e`) modulo `Q_j`, and `Mx` (`D × nb`) is the
basis of `Q_{j+1}`. -/
def lpL (D e nb M cap m : ℕ) (CpM Mx A : FMat) : List ℕ :=
  (List.range M).map fun i => m + idxL F.p cap (lamL F D nb e Mx
    ((mulVecR F (D + 1) (D + 1) A (extL D (mulVecR F D e CpM (ptL F e i)))).take D))

/-- The number of the target point: the class of `α_{a⁻¹}(t)`, where `Aa` is the matrix of `a`. -/
def tgtL (D e nb cap : ℕ) (Mx Aa : FMat) (t : FVec) : ℕ :=
  idxL F.p cap (lamL F D nb e Mx
    ((mulVecR F (D + 1) (D + 1) (invMat F (D + 1) Aa) (extL D t)).take D))

/-- The next state, from the current one and the answer `r` of the point transporter: the new
witness `a w`, and a succinct subset of the restricted stabilizer generators, with matrices from
the program of `r`. -/
def postL (sg : SgPAlg) (D m : ℕ) (s : Elt × List Elt) (r : TransOut × SLP) : St :=
  r.1.elim none fun ws' =>
    some ((normL m (mulL m s.1.1 (ws'.1.take m)),
        matMul F (D + 1) s.1.2 (getM F (D + 1) (evalL F (D + 1) (s.2.map Prod.snd) r.2) 0)),
      ((sg (m, ws'.2.map (List.take m))).take (m * m)).map fun i =>
        (normL m ((ws'.2.map (List.take m)).getD i []),
          normMat F (D + 1) (getM F (D + 1) (evalL F (D + 1) (s.2.map Prod.snd) r.2) (i + 1))))

/-- The parameters of the loop: the field, `m`, `D`, the flag, the target `t` and the cap on the
number of points of a layer. -/
abbrev Par := (ℕ × List ℕ) × ℕ × ℕ × List (List FVec) × FVec × ℕ

/-- The data of a layer: `e`, `nb`, the number `M` of points, and the matrices `CpM` (the basis
modulo `Q_j`, as columns) and `Mx` (the basis of `Q_{j+1}`, as columns). -/
abbrev LRec := ℕ × ℕ × ℕ × FMat × FMat

/-- The data of a layer with the basis `cp` modulo `Q_j` and the basis `bw` of `Q_j`. -/
def layerOf' (D cap : ℕ) (cp bw : List FVec) : LRec :=
  (cp.length, (cp ++ bw).length, capPow F.p (cp.length * F.deg) cap, colsToMat D cp,
    colsToMat D (cp ++ bw))

/-- The data of the layer `Q_{j+1}/Q_j`. -/
def layerOf (par : Par) (j : ℕ) : LRec :=
  layerOf' ⟨par.1.1, par.1.2⟩ par.2.2.1 par.2.2.2.2.2
    (cplL ⟨par.1.1, par.1.2⟩ par.2.2.1 (par.2.2.2.1.getD j []) (wsOf par.2.2.2.1 j))
    (spanBasis ⟨par.1.1, par.1.2⟩ par.2.2.1 (wsOf par.2.2.2.1 j))

/-- The combined generator for an element: its permutation, then its permutation of the points of
the layer, shifted by `m`. -/
def combL (D cap m : ℕ) (L : LRec) (g : Elt) : List ℕ :=
  g.1 ++ lpL F D L.1 L.2.1 L.2.2.1 cap m L.2.2.2.1 L.2.2.2.2 g.2

/-- The step for a layer with data `L`, from a nonempty state. -/
def stepR (tr : TrPAlg) (sg : SgPAlg) (par : Par) (L : LRec) (s : Elt × List Elt) : St :=
  postL ⟨par.1.1, par.1.2⟩ sg par.2.2.1 par.2.1 s
    (tr ((par.2.1 + L.2.2.1, s.2.map (combL ⟨par.1.1, par.1.2⟩ par.2.2.1 par.2.2.2.2.2 par.2.1 L)),
      par.2.1,
      par.2.1 + tgtL ⟨par.1.1, par.1.2⟩ par.2.2.1 L.1 L.2.1 par.2.2.2.2.2 L.2.2.2.2 s.1.2
        par.2.2.2.2.1))

/-- The step for the layer `Q_{j+1}/Q_j`. -/
def stepL (tr : TrPAlg) (sg : SgPAlg) (par : Par) (st : St) (j : ℕ) : St :=
  st.elim none (stepR tr sg par (layerOf par j))

/-- The loop over the layers, from the top: `j = r - 1, …, 0`. -/
def loopL (tr : TrPAlg) (sg : SgPAlg) (par : Par) (st : St) : St :=
  (List.range par.2.2.2.1.length).reverse.foldl (stepL tr sg par) st

end GroupIso.MTC.Alg
