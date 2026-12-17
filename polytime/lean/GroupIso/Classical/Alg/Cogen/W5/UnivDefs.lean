import GroupIso.Classical.Alg.Cogen.W5.Glue
import GroupIso.Classical.Alg.Cogen.W4.FieldAlg
import GroupIso.Classical.Alg.Cogen.W4.FieldCoord
import GroupIso.Classical.Alg.EmbedPolyTime

/-!
# The odd-characteristic cogenerator: the universal model as lists

The construction of `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`, with the models of
`family:odd-target-models`, and the chain injectives of
`family:chain-injectives`), namespace `GroupIso.Classical.W5Cogen`.

The module `I` is the tensor module over `F_p` with the components of `M` followed by `2t`
components `V_i ⊗ V_i^*` (`chainZ`), `i = m mod t` for the `m`-th one: its generator matrices are
`genMatsL` of the extended shape. A component `c = Mat(a × b, F_p)` (in its Kronecker coordinates,
`A ↦ ρ_Y(g) A ρ_Z(g)ᵀ`) carries the numerator of the solutions of `Θ₁ A = A Θ₂` (`interBasis`),
with `Θ₁ = Θ₂ = 1` on the components of `M` (the whole component) and `Θ₁ = Θ₂ = θ_i` on the
chain components (the `θ_i`-linear maps `Hom_{L_i}(V_i, V_i)`, `θ_i` the primitive element of the
field data, `W4Cogen.fθ`). The denominator is spanned by

* `θ_m^s`, `s < d_m`, in the `m`-th chain component, `m < t` (the scalars `L_m I`, for the chain
  injective `M_m / K_m I`);
* `θ_i^s - (θ_i^s)_{00} I`, `s < d_i`, and `I_{d_i} - I_{d_0}`, `i ≥ 1`, in the chain components
  `t + i` (the scalars `(c_i I)_i` with `Σ_i (c_i)_{00} = 0`, for the chain injective
  `(⊕_i M_i)/P_*`).

The model has one summand per component: `Mat(a × b, F_p)` over the presented prime field for a
component of `M` (`Hom(X, Y)` with `ρ₁ = ρ_Y`, `ρ₂ = ρ_Z`), and `Mat(n_i × n_i, L_i)` with the
natural and dual coordinates `E_i`, `E_i^*` of the field data for a chain component. The matrix
`toModel` is block diagonal: the identity (first copy) on the components of `M`, and on a chain
component the map `A ↦ E_i A E_i⁻¹` read in the columns `(y, 0)`, which is the matrix over `L_i`
of `A` in the coordinates `presCoord E_i` (`W4Cogen.CoordOK.linMat`). The relations of the model
are the images of the listed denominator vectors.

* `chainZ`, `chainT`, `extShape`: the extended shape.
* `cAL`, `cBL`, `src1L`, `src2L`, `compDimL`: component data on tuples.
* `shapeSumL`, `chainSumL`, `shapeTL`, `chainTL`, `pairsL`: the summand and the block of
  `toModel` of a component.
* `numVecsL`, `denVecsL`, `toModelL`, `univOut`: the answer.
-/

namespace GroupIso.Classical.W5Cogen

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg GroupIso.MatrixGroup.W3Coords
  GroupIso.GroupIsoSec.CohomAlg2 Matrix

/-! ### The extended shape -/

/-- The `2t` chain components `V_i ⊗ V_i^*`, `i = m mod t`. -/
def chainZ (t : ℕ) : TensorShape :=
  (List.range (2 * t)).map fun m => [⟨m % t, false, 0⟩, ⟨m % t, true, 0⟩]

/-- The chain components in tuple form. -/
def chainT (t : ℕ) : List (List (ℕ × Bool × ℕ)) :=
  (List.range (2 * t)).map fun m => [(m % t, false, 0), (m % t, true, 0)]

/-- The extended shape `M ⊕ ⊕_m (V_{m mod t} ⊗ V_{m mod t}^*)` in tuple form. -/
def extShape (t : ℕ) (sh : List (List (ℕ × Bool × ℕ))) : List (List (ℕ × Bool × ℕ)) :=
  sh ++ chainT t

/-! ### Components on tuples -/

/-- The index of the factor `k` of a component (`0` out of range). -/
def idxL (c : List (ℕ × Bool × ℕ)) (k : ℕ) : ℕ := (c.map fun f => f.1).getD k 0

/-- The dual flag of the factor `k` of a component. -/
def dualL (c : List (ℕ × Bool × ℕ)) (k : ℕ) : Bool := (c.map fun f => f.2.1).getD k false

/-- `a = dim Y` of a component. -/
def cAL (dims : List ℕ) (c : List (ℕ × Bool × ℕ)) : ℕ :=
  if 0 < c.length then dims.getD (idxL c 0) 0 else 1

/-- `b = dim Z` of a component. -/
def cBL (dims : List ℕ) (c : List (ℕ × Bool × ℕ)) : ℕ :=
  if 1 < c.length then dims.getD (idxL c 1) 0 else 1

/-- The source of `ρ₁` of a component. -/
def src1L (c : List (ℕ × Bool × ℕ)) : Option (ℕ × Bool) :=
  if 0 < c.length then some (idxL c 0, dualL c 0) else none

/-- The source of `ρ₂` of a component. -/
def src2L (c : List (ℕ × Bool × ℕ)) : Option (ℕ × Bool) :=
  if 1 < c.length then some (idxL c 1, dualL c 1) else none

/-- The dimension `a b` of a component. -/
def compDimL (dims : List ℕ) (c : List (ℕ × Bool × ℕ)) : ℕ := cAL dims c * cBL dims c

/-- The first coordinate of the component `j`. -/
def colOffL (dims : List ℕ) (Z : List (List (ℕ × Bool × ℕ))) (j : ℕ) : ℕ :=
  Alg.sumNat ((Z.take j).map (compDimL dims))

/-- A vector placed at the coordinate `off`. -/
def placeL (off : ℕ) (w : FVec) : FVec := List.replicate off [] ++ w

/-! ### Summands and blocks -/

/-- The field data entry of the factor `i`. -/
def fdE (fd : W4Cogen.FieldData) (i : ℕ) : List ℕ × ℕ × FMat × FMat := W4Cogen.fdAt fd i

/-- The summand of a component of `M`: `Mat(a × b, F_p)` with the identity coordinates. -/
def shapeSumL (p : ℕ) (dims : List ℕ) (c : List (ℕ × Bool × ℕ)) : SumPres :=
  ⟨FieldPres.prime p, cAL dims c, cBL dims c, src1L c, idMatL (cAL dims c), src2L c,
    idMatL (cBL dims c), 0, []⟩

/-- The summand of a chain component of the factor `i`: `Mat(n_i × n_i, L_i)` with the natural and
dual coordinates. -/
def chainSumL (p : ℕ) (fd : W4Cogen.FieldData) (i : ℕ) : SumPres :=
  ⟨⟨p, (fdE fd i).1⟩, (fdE fd i).2.1, (fdE fd i).2.1, some (i, false), (fdE fd i).2.2.1,
    some (i, true), (fdE fd i).2.2.2, 0, []⟩

/-- The block of `toModel` of a component of `M`: the identity on the first copy. -/
def shapeTL (dims : List ℕ) (c : List (ℕ × Bool × ℕ)) : FMat :=
  idMatL (compDimL dims c) ++ List.replicate (compDimL dims c) []

/-- The entry `E_{(x,t),u} (E⁻¹)_{v,(y,0)}` of the block of a chain component, row
`r = (x n + y) f + t`, column `k = u d + v`. -/
def chainEntry (p n f d : ℕ) (E Einv : FMat) (r k : ℕ) : ℕ :=
  (FpLA.entry p E (r / f / n * f + r % f) (k / d) * FpLA.entry p Einv (k % d) (r / f % n * f)) % p

/-- The row `r` of the block of a chain component: the entries `k < d²`. -/
def chainRow (p n f d : ℕ) (E Einv : FMat) (r : ℕ) : FVec :=
  (List.range (d * d)).map fun k => [chainEntry p n f d E Einv r k]

/-- The block of `toModel` of a chain component of the factor `i`. -/
def chainTL (p : ℕ) (dims : List ℕ) (fd : W4Cogen.FieldData) (i : ℕ) : FMat :=
  (List.range ((fdE fd i).2.1 * (fdE fd i).2.1 * ((fdE fd i).1.length - 1))).map (fun r =>
      chainRow p (fdE fd i).2.1 ((fdE fd i).1.length - 1) (dims.getD i 0) (fdE fd i).2.2.1
        (invL p (dims.getD i 0) (fdE fd i).2.2.1) r) ++
    List.replicate ((fdE fd i).2.1 * (fdE fd i).2.1 * ((fdE fd i).1.length - 1)) []

/-- The primitive element `θ_i` of the factor `i`. -/
def thetaL (p : ℕ) (dims : List ℕ) (gens : List (List FMat)) (budget i : ℕ) : FMat :=
  W4Cogen.fθ p (dims.getD i 0) budget (W4Cogen.facMats gens i)

/-! ### The answer -/

section Out

variable (p : ℕ) (dims : List ℕ) (gens : List (List FMat)) (sh : List (List (ℕ × Bool × ℕ)))
  (budget : ℕ) (fd : W4Cogen.FieldData)

/-- The summands. -/
def sumsL : List SumPres :=
  sh.map (shapeSumL p dims) ++ (List.range (2 * dims.length)).map fun m =>
    chainSumL p fd (m % dims.length)

/-- The blocks of `toModel`. -/
def tblksL : List FMat :=
  sh.map (shapeTL dims) ++ (List.range (2 * dims.length)).map fun m =>
    chainTL p dims fd (m % dims.length)

/-- The commutation pairs of the numerators. -/
def pairsL : List (List (FMat × FMat)) :=
  sh.map (fun _ => []) ++ (List.range (2 * dims.length)).map fun m =>
    [(thetaL p dims gens budget (m % dims.length), thetaL p dims gens budget (m % dims.length))]

/-- The dimension of `I`. -/
def dimIL : ℕ := colOffL dims (extShape dims.length sh) (extShape dims.length sh).length

/-- The spanning vectors of the numerator. -/
def numVecsL : List FVec :=
  (List.range (extShape dims.length sh).length).flatMap fun j =>
    (interBasis p (cAL dims ((extShape dims.length sh).getD j []))
      (cBL dims ((extShape dims.length sh).getD j [])) ((pairsL p dims gens sh budget).getD j [])).map
      (placeL (colOffL dims (extShape dims.length sh) j))

/-- `vec(Θ^s)`: entry `u d + v` is `(Θ^s e_v)_u`. -/
def vecPowL (d : ℕ) (Θ : FMat) (s : ℕ) : FVec :=
  (List.range (d * d)).map fun k => [velt (powVec p d Θ (unitVec d (k % d)) s) (k / d)]

/-- `vec(Θ^s - (Θ^s)_{00} I)`. -/
def vecPowCL (d : ℕ) (Θ : FMat) (s : ℕ) : FVec :=
  (List.range (d * d)).map fun k =>
    [(velt (powVec p d Θ (unitVec d (k % d)) s) (k / d) +
      (p - 1) * (if k / d = k % d then velt (powVec p d Θ (unitVec d 0) s) 0 else 0)) % p]

/-- `vec(c I)` for `c < p`. -/
def vecScalL (d c : ℕ) : FVec :=
  (List.range (d * d)).map fun k => if k / d = k % d then [c] else [0]

/-- The entrywise sum of two vectors of length `N`. -/
def addVL (N : ℕ) (u v : FVec) : FVec :=
  (List.range N).map fun k => [(velt u k + velt v k) % p]

/-- The vectors `vec(Θ^s)` (`c = false`) or `vec(Θ^s - (Θ^s)_{00} I)` (`c = true`), `s < d`,
placed at the coordinate `off`. -/
def powVecsL (d : ℕ) (Θ : FMat) (off : ℕ) (c : Bool) : List FVec :=
  (List.range d).map fun s => placeL off (if c then vecPowCL p d Θ s else vecPowL p d Θ s)

/-- The denominator vectors `θ_m^s`, `s < d_m`, of the chain component `m < t`. -/
def den1L (m : ℕ) : List FVec :=
  powVecsL p (dims.getD m 0) (thetaL p dims gens budget m)
    (colOffL dims (extShape dims.length sh) (sh.length + m)) false

/-- The denominator vectors `θ_i^s - (θ_i^s)_{00} I`, `s < d_i`, of the chain component
`t + i`. -/
def den2L (i : ℕ) : List FVec :=
  powVecsL p (dims.getD i 0) (thetaL p dims gens budget i)
    (colOffL dims (extShape dims.length sh) (sh.length + dims.length + i)) true

/-- The denominator vector `I_{d_{i+1}} - I_{d_0}` in the chain components `t + i + 1`, `t`. -/
def den3L (i : ℕ) : FVec :=
  addVL p (dimIL dims sh)
    (placeL (colOffL dims (extShape dims.length sh) (sh.length + dims.length + (i + 1)))
      (vecScalL (dims.getD (i + 1) 0) 1))
    (placeL (colOffL dims (extShape dims.length sh) (sh.length + dims.length))
      (vecScalL (dims.getD 0 0) (p - 1)))

/-- The spanning vectors of the denominator. -/
def denVecsL : List FVec :=
  (List.range dims.length).flatMap (den1L p dims gens sh budget) ++
    (List.range dims.length).flatMap (den2L p dims gens sh budget) ++
    (List.range (dims.length - 1)).map (den3L p dims sh)

/-- The rows of a block placed at the coordinate `off`. -/
def placeRowsL (off : ℕ) (T : FMat) : FMat := T.map (placeL off)

/-- The matrix `toModel`: the blocks placed at the coordinates of their components. -/
def toModelL : FMat :=
  (List.range (extShape dims.length sh).length).flatMap fun j =>
    placeRowsL (colOffL dims (extShape dims.length sh) j) ((tblksL p dims sh fd).getD j [])

/-- `A v` for an `m × n` matrix `A`. -/
def mulVecRL (m n : ℕ) (A : FMat) (v : FVec) : FVec :=
  (List.range m).map fun i => [dotRow p A i v n]

/-- The model. -/
def modelL : ModelPres :=
  ⟨sumsL p dims sh fd, (denVecsL p dims gens sh budget).map
    (mulVecRL p (Alg.sumNat ((sumsL p dims sh fd).map SumPres.size)) (dimIL dims sh)
      (toModelL p dims sh fd))⟩

/-- The module `I`. -/
def modIL : QuotPres :=
  ⟨dimIL dims sh, Alg.genMatsL p (dimIL dims sh) dims gens (extShape dims.length sh),
    numVecsL p dims gens sh budget, denVecsL p dims gens sh budget⟩

end Out

/-- **The universal model** of an instance: `E = I`, `π = id`, no kernel, the model and
`toModel`. The field data are recomputed (`W4Cogen.fieldData`). -/
def univOut (I : ReprRedInst) : ReprRedOut :=
  ⟨modIL I.p I.dims I.gens (shapeT I.shape) I.budget,
    modIL I.p I.dims I.gens (shapeT I.shape) I.budget, [],
    idMatL (dimIL I.dims (shapeT I.shape)), [],
    modelL I.p I.dims I.gens (shapeT I.shape) I.budget (W4Cogen.fieldData I),
    toModelL I.p I.dims (shapeT I.shape) (W4Cogen.fieldData I)⟩

end GroupIso.Classical.W5Cogen
