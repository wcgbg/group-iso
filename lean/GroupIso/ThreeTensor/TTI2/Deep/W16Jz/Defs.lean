import GroupIso.ThreeTensor.TTI2.Deep.G6.JInv
import GroupIso.ThreeTensor.TTI2.Deep.G2.Defs
import GroupIso.Deg2.Controlled

/-!
# The controlled degree-2 presentation of the comparisons inside `J(Z)`: the instance

The construction of `tensor:pairing-map-its-parameters` (the proof of `tensor:affine-normalization`): the
parameter space `𝒮 = ⊕_i V_i ⊗ B_i` with the invariant pairings `B_i = (V_j ⊗ V_ℓ)^D` as
catalogue modules, the map `𝒥 : 𝒮 → Z` inserting the `B_i` coordinate in positions `j, ℓ` and the
`V_i` coordinate in position `i`, and the comparison inside `J(Z) = im 𝒥` pulled back through
`𝒥̄ : 𝒮/ker 𝒥 ≅ J(Z)` (`tensor:affine-direct-exits`, `tensor:affine-parameter-separation`: "is a subquotient of the controlled
degree-`2` presentation of `𝒮`").

For a call `I` (`Z = V_0 ⊗ V_1 ⊗ V_2`, `P = 0`) and a threshold constant `C`:

* `bB C I i`: the listed basis `W9Deep.bSp` of `B_i` (`{i, j, l} = {0, 1, 2}`, `j < l`), of length
  `eB C I i`;
* `bRep C I i r`: the matrix of the element with the listed matrices `r` on `B_i` in this basis
  (each column solves one linear system, `solN`);
* `sShape`: the tensor module `⊕_i B_i ⊗ V_i` (modules `3 + i` and `i`); its coordinates follow
  the listed spanning vectors `W9Deep.jBasis C I` of `J(Z)` (`κ_i(e_a ⊗ η_k)` at
  `k · dim V_i + a`), so `𝒥` is the matrix whose columns are these vectors (`jCols`);
* `liftJ C I v`: a preimage of `v ∈ J(Z)` under `𝒥` (`FpLA.solve`);
* `jzInst C I`: the instance with the group of `I`, the modules `V_0, V_1, V_2, B_0, B_1, B_2`,
  `P = ker 𝒥` (`FpLA.kernel`), `N = 𝒮`, and the lifts of the translations and of the two points;
  the budget is the fourth power of that of `I` (`dim 𝒮 ≤ 3 dim(V_0 ⊕ V_1 ⊕ V_2)`);
* `jzCat C I`: the catalogue: the three modules `B_i`, each one summand (none if `B_i = 0`), fixed
  by every generator, and no semilinear line (`tensor:pairing-map-its-parameters` present `B_i` as a semilinear
  line; the weaker conditions of a catalogue module with one summand suffice here, with the bound
  of `W16Jz.card_range_le`);
* `jzPres C g`: the instance of `quadratic:evaluation-problem` for the comparison `g`.
-/

namespace GroupIso.W16Jz

open GroupIso.W9Deep (bSp othJ othL jBasis kronJ jMat zDim insV)
open GroupIso.Deg2.Alg2.FpA (vel matVecP)
open GroupIso.W10DeepG2 (unitRows)
open GroupIso.Deg2 (EvalQTMTInst CataloguePres)
open GroupIso.Deg2.Alg (CallSt)

/-- The matrix with `n` rows whose columns are the listed vectors. -/
def colsOf (n : ℕ) (vs : List FVec) : FMat :=
  (List.range n).map fun z => vs.map fun v => [vel v z]

/-- A solution of `A x = v` (`A` with `n` rows and `m` columns), normalized to length `m`
(zero if there is none). -/
noncomputable def solN (p n m : ℕ) (A : FMat) (v : FVec) : FVec :=
  FpLA.toFVec (FpLA.vecN p m ((FpLA.solve p n m A v).getD []))

/-- **The listed basis of the invariant pairing `B_i = (V_j ⊗ V_l)^D`.** -/
noncomputable def bB (C : ℕ) (I : QTMTInst) (i : ℕ) : List FVec := bSp C I (othJ i) (othL i)

/-- `dim B_i`. -/
noncomputable def eB (C : ℕ) (I : QTMTInst) (i : ℕ) : ℕ := (bB C I i).length

/-- `dim (V_j ⊗ V_l)`. -/
abbrev nB (I : QTMTInst) (i : ℕ) : ℕ := I.d (othJ i) * I.d (othL i)

/-- The coordinates in the listed basis of `B_i` of a vector of `B_i`. -/
noncomputable def bCoord (C : ℕ) (I : QTMTInst) (i : ℕ) (w : FVec) : FVec :=
  solN I.field.p (nB I i) (eB C I i) (colsOf (nB I i) (bB C I i)) w

/-- The columns of the matrix on `B_i` of the element with the listed matrices `r`. -/
noncomputable def bColsR (C : ℕ) (I : QTMTInst) (i : ℕ) (r : List FMat) : List FVec :=
  (bB C I i).map fun η =>
    bCoord C I i (matVecP I.field.p (nB I i) (kronJ I (othJ i) (othL i) (jMat I r)) η)

/-- **The matrix on `B_i`** of the element with the listed matrices `r`, in the listed basis. -/
noncomputable def bRep (C : ℕ) (I : QTMTInst) (i : ℕ) (r : List FMat) : FMat :=
  (List.range (eB C I i)).map fun row => (bColsR C I i r).map fun col => [vel col row]

/-- **The tensor module `𝒮 = ⊕_i B_i ⊗ V_i`** (`tensor:pairing-map-its-parameters`). -/
def sShape : TensorShape :=
  [[⟨3, false, 0⟩, ⟨0, false, 0⟩], [⟨4, false, 0⟩, ⟨1, false, 0⟩], [⟨5, false, 0⟩, ⟨2, false, 0⟩]]

/-- The number of listed spanning vectors of `J(Z)`, `dim 𝒮`. -/
noncomputable def nJ (C : ℕ) (I : QTMTInst) : ℕ := (jBasis C I).length

/-- **The matrix of `𝒥 : 𝒮 → Z`**: its columns are the listed spanning vectors of `J(Z)`. -/
noncomputable def jCols (C : ℕ) (I : QTMTInst) : FMat := colsOf (zDim I) (jBasis C I)

/-- **A preimage under `𝒥`** of a vector of `J(Z)`. -/
noncomputable def liftJ (C : ℕ) (I : QTMTInst) (v : FVec) : FVec :=
  solN I.field.p (zDim I) (nJ C I) (jCols C I) v

/-- The matrices of an element on `V_0, V_1, V_2, B_0, B_1, B_2`. -/
noncomputable def repJ (C : ℕ) (I : QTMTInst) (r : List FMat) : List FMat :=
  [r.getD 0 [], r.getD 1 [], r.getD 2 [], bRep C I 0 r, bRep C I 1 r, bRep C I 2 r]

/-- **The comparison inside `J(Z)` pulled back to `𝒮`** (`tensor:affine-direct-exits`, `tensor:affine-parameter-separation`):
the group of `I`, the modules `V_0, V_1, V_2, B_0, B_1, B_2`, the tensor module `𝒮`, `P = ker 𝒥`,
`N = 𝒮`, the lifted translations and points. -/
noncomputable def jzInst (C : ℕ) (I : QTMTInst) : QTMTInst where
  field := I.field
  m := I.m
  gens := I.gens
  dims := [I.d 0, I.d 1, I.d 2, eB C I 0, eB C I 1, eB C I 2]
  reps := I.reps.map (repJ C I)
  shape := sShape
  P := FpLA.kernel I.field.p (zDim I) (nJ C I) (jCols C I)
  N := unitRows (nJ C I)
  c := I.c.map (liftJ C I)
  x := liftJ C I I.x
  y := liftJ C I I.y
  budget := I.budget * I.budget * I.budget * I.budget

/-- The summands of the catalogue module `B_i`: one summand, or none if `B_i = 0`. -/
noncomputable def catSum (C : ℕ) (I : QTMTInst) (i : ℕ) : List (List FVec) :=
  if eB C I i = 0 then [] else [unitRows (eB C I i)]

/-- The permutation of the summands of `B_i` induced by a generator: the identity. -/
noncomputable def catPerm (C : ℕ) (I : QTMTInst) (i : ℕ) : List ℕ :=
  if eB C I i = 0 then [] else [0]

/-- **The catalogue** `B_0, B_1, B_2`, without semilinear lines. -/
noncomputable def jzCat (C : ℕ) (I : QTMTInst) : CataloguePres :=
  ⟨3, [catSum C I 0, catSum C I 1, catSum C I 2],
    I.gens.map fun _ => [catPerm C I 0, catPerm C I 1, catPerm C I 2], []⟩

/-- **The controlled degree-`2` presentation of the comparison `g` inside `J(Z)`.** -/
noncomputable def jzPres (C : ℕ) (g : CallSt) : EvalQTMTInst := ⟨jzInst C g.1, 3, jzCat C g.1⟩

end GroupIso.W16Jz
