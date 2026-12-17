import GroupIso.Deg2.W10Shifts.UAlg

/-!
# The scalar-shift tuples in characteristic two: the algorithm

The algorithm of `W8ClTwo.two_shifts` (`family:projected-equation-construction`: "For a tensor square modulo its
invariant pairing line, or an adjoint module modulo scalars, equality after applying `g` is a matrix
equation modulo a scalar … Collect all scalar shifts at once using Lemma `family:scalar-shifts`, and
select exactly the complete tuples belonging to the specified correlated scalar subspace";
`family:scalar-shifts`), on lists over `F_p`. It is the characteristic-two analogue of
`W6Cl.shiftAlg`. For an instance `J`, the answer `o` of `family:representation-reduction` and two
points `x, y` in the flattened coordinates of its target model:

* `denGens`: a basis of `⊕_j den_j` (the common kernel of the condition rows `phiRows` of
  `condDen` and the rows `psiRows` of `Psi`, `W10Shifts/UAlg.lean`); `relA = rel ++ denGens`
  spans `⊕_j den_j + C`;
* the *tracked copy* of a summand (`trk`, `cOff`): the first copy for the kinds `0`, `1`, `2`, `4`
  (full, Hermitian, `T`, `T/Kω`), the second copy for `I_0` with even `m`; the other copies of
  `⊕_j den_j + C` lie in `locDenA` (`T/A` and the first copies of `I_0`) or vanish. On a tracked
  copy, `locDenA` is zero, so the class of `g·x - y` modulo `locDenA` is its component there;
* the candidates of a summand: the `F_p`-span of the projections of `relA` to its tracked copy
  (`basisS`, at most the budget elements by the count, `allVecs`); a summand is *active* when this
  span is nonzero (`actS`). Its elements are `D`-fixed: the shifts are fixed vectors `c`;
* an active summand with a trivial first basic module has the forced shift `x - y` on its tracked
  copy (`forced2`, collected in `trivVec2`);
* for each factor `i`, `factorSearch2` runs over the active summands whose first basic module is
  `V_i` or its dual. With the first basis vector `c₀` of the candidate span (an invertible fixed
  matrix), the equation `ρ₁(g) x ρ₂(g)ᵀ = y + c` becomes `ρ₁(g) (x c₀⁻¹) = ((y + c) c₀⁻¹) ρ₁(g)`,
  a matrix equation modulo the scalar `c c₀⁻¹`: `N U = (W + M_c) N` with
  `U = E⁻¹ (x c₀⁻¹) E`, `W = E⁻¹ (y c₀⁻¹) E`, `M_c = E⁻¹ (c c₀⁻¹) E` (`uMatC`, transposed for a dual
  module); the search keeps the tuples with a nonzero common solution in the double commutant, at
  most `d_i²` (the count of `family:scalar-shifts`);
* `combineL2` adds one tuple of every factor to the forced shifts (at most `budget²` sums), and
  `repOf` replaces each sum `v` by an element `c` of `span relA ⊆ ⊕_j den_j + C` with
  `v - c ∈ locDenA` (the rows `phiA` of `locDenA`, a linear system), dropping `v` when there is
  none ("select exactly the complete tuples belonging to the specified correlated scalar
  subspace").
-/

namespace GroupIso.W10Shifts

open GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms GroupIso.W6Cl Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg

/-! ### The denominator -/

/-- **A basis of `⊕_j den_j`**: the common kernel of the condition rows of `condDen` and of the rows
of `Psi`. -/
def denGens (p : ℕ) (summ : List SumPres) : List FVec :=
  FpLA.kernel p (phiRows summ ++ psiRows p summ).length (mdimS summ) (phiRows summ ++ psiRows p summ)

/-- The relations together with the basis of `⊕_j den_j`: they span `⊕_j den_j + C`. -/
def relA (p : ℕ) (summ : List SumPres) (rel : List FVec) : List FVec := rel ++ denGens p summ

/-! ### Tracked copies and candidates -/

/-- Whether the summand has a tracked copy: kinds `0`, `1`, `2`, `4` (first copy), and `I_0` with
even `m = a / 2` (second copy). -/
def trk (S : SumPres) : Bool :=
  S.kind == 0 || S.kind == 1 || S.kind == 2 || S.kind == 4 ||
    (S.kind == 5 && S.a == S.b && S.a / 2 % 2 == 0)

/-- The offset of the tracked copy inside the summand. -/
def cOff (S : SumPres) : ℕ := if S.kind == 5 then mS S else 0

/-- The offset of the tracked copy of the summand `j` in the flattened model. -/
def tOff (summ : List SumPres) (j : ℕ) : ℕ := offM summ j + cOff (summ.getD j defS)

/-- The projections of the vectors `rel` to the tracked copy of the summand `j`. -/
def projS (summ : List SumPres) (rel : List FVec) (j : ℕ) : List FVec :=
  rel.map fun r => sliceL r (tOff summ j) (mS (summ.getD j defS))

/-- **A basis of the candidate span** of the summand `j`: the span of the projections, on a tracked
copy. -/
def basisS (p : ℕ) (summ : List SumPres) (rel : List FVec) (j : ℕ) : List FVec :=
  if trk (summ.getD j defS) then FpLA.spanBasis p (mS (summ.getD j defS)) (projS summ rel j)
  else []

/-- Whether the summand `j` is active: its candidate span is nonzero. -/
def actS (p : ℕ) (summ : List SumPres) (rel : List FVec) (j : ℕ) : Bool :=
  0 < (basisS p summ rel j).length

/-- Whether the summand `j` is active with first basic module `V_i` or its dual. -/
def isJob2 (p : ℕ) (summ : List SumPres) (rel : List FVec) (i j : ℕ) : Bool :=
  actS p summ rel j && (summ.getD j defS).src₁.isSome &&
    ((summ.getD j defS).src₁.getD (0, false)).1 == i

/-! ### The equations of an active summand -/

/-- **The equation matrix** `E⁻¹ (X C⁻¹) E` over `F_p`, for matrices `X`, `C` over the summand
field (`C` invertible), `E` the coordinates of the first basic module. -/
def uMatC (p D : ℕ) (S : SumPres) (X C : FMat) : FMat :=
  matMulP p D (matMulP p D (matInvP p D S.coord₁)
    (matMulP p D (lmulMat S.field.p S.field.poly D (degL S) X)
      (matInvP p D (lmulMat S.field.p S.field.poly D (degL S) C)))) S.coord₁

/-- The pivot `c₀` of the summand `j`: the first basis vector of its candidate span, as a matrix. -/
def c0L (p : ℕ) (summ : List SumPres) (rel : List FVec) (j : ℕ) : FMat :=
  xMat ((basisS p summ rel j).getD 0 []) 0 (summ.getD j defS).a (summ.getD j defS).b
    (degL (summ.getD j defS))

/-- The candidate of the summand `j` with coefficients `co` over its basis: the vector on the
tracked copy. -/
def candV (p : ℕ) (summ : List SumPres) (rel : List FVec) (j : ℕ) (co : FVec) : FVec :=
  combo p (mS (summ.getD j defS)) co (basisS p summ rel j)

/-- **The candidates of the summand `j`**: the shift vector in the flattened model and the equation
matrix `M_c` of every element `c` of the candidate span. -/
def cands2 (p D mdim budget : ℕ) (summ : List SumPres) (rel : List FVec) (j : ℕ) :
    List (FVec × FMat) :=
  (allVecs p (basisS p summ rel j).length budget).map fun co =>
    (padRow mdim (tOff summ j) (mS (summ.getD j defS)) (candV p summ rel j co),
      trIf p D ((summ.getD j defS).src₁.getD (0, false)).2
        (uMatC p D (summ.getD j defS)
          (xMat (candV p summ rel j co) 0 (summ.getD j defS).a (summ.getD j defS).b
            (degL (summ.getD j defS)))
          (c0L p summ rel j)))

/-- The candidate of the summand `j` with coefficients `co` (an entry of `cands2`). -/
def qOf (p D mdim : ℕ) (summ : List SumPres) (rel : List FVec) (j : ℕ) (co : FVec) :
    FVec × FMat :=
  (padRow mdim (tOff summ j) (mS (summ.getD j defS)) (candV p summ rel j co),
    trIf p D ((summ.getD j defS).src₁.getD (0, false)).2
      (uMatC p D (summ.getD j defS)
        (xMat (candV p summ rel j co) 0 (summ.getD j defS).a (summ.getD j defS).b
          (degL (summ.getD j defS)))
        (c0L p summ rel j)))

theorem cands2_eq (p D mdim budget : ℕ) (summ : List SumPres) (rel : List FVec) (j : ℕ) :
    cands2 p D mdim budget summ rel j =
      (allVecs p (basisS p summ rel j).length budget).map (qOf p D mdim summ rel j) := rfl

/-- The equation matrix `U` (from `x`) or `W` (from `y`) of the summand `j`. -/
def eqM (p D : ℕ) (summ : List SumPres) (rel : List FVec) (x : FVec) (j : ℕ) : FMat :=
  trIf p D ((summ.getD j defS).src₁.getD (0, false)).2
    (uMatC p D (summ.getD j defS)
      (xMat x (tOff summ j) (summ.getD j defS).a (summ.getD j defS).b (degL (summ.getD j defS)))
      (c0L p summ rel j))

/-! ### The search -/

/-- **The step of the factor search** at the summand `j`. -/
def searchStep2 (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec) (i : ℕ)
    (st : List (FVec × List FVec)) (j : ℕ) : List (FVec × List FVec) :=
  if isJob2 J.field.p summ rel i j then
    stepS J.field.p (dN J.dims i) (mdimS summ) (dN J.dims i * dN J.dims i)
      (eqM J.field.p (dN J.dims i) summ rel x j) (eqM J.field.p (dN J.dims i) summ rel y j)
      (cands2 J.field.p (dN J.dims i) (mdimS summ) J.budget summ rel j) st
  else st

/-- **The factor search** for factor `i`: the shift vectors of the surviving tuples. -/
def factorSearch2 (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec) (i : ℕ) :
    List FVec :=
  ((List.range summ.length).foldl (searchStep2 J summ rel x y i)
    [(zeroV (mdimS summ), (dcommVecs J.field.p (dN J.dims i) (J.reps.map fun gk => gk.getD i [])).map
      (normVecP J.field.p (dN J.dims i * dN J.dims i)))]).map Prod.fst

/-- The forced shift `x - y` on the tracked copy of the summand `j`. -/
def forced2 (p : ℕ) (summ : List SumPres) (x y : FVec) (j : ℕ) : FVec :=
  padRow (mdimS summ) (tOff summ j) (mS (summ.getD j defS))
    ((List.range (mS (summ.getD j defS))).map fun k =>
      [md p (vel x (tOff summ j + k) + (p - md p (vel y (tOff summ j + k))))])

/-- The step of `trivVec2` at the summand `j`. -/
def trivStep2 (p : ℕ) (summ : List SumPres) (rel : List FVec) (x y : FVec) (acc : FVec) (j : ℕ) :
    FVec :=
  if actS p summ rel j then
    (if (summ.getD j defS).src₁.isSome then acc else vecAddP p (mdimS summ) acc (forced2 p summ x y j))
  else acc

/-- The forced shifts of the active summands with trivial first basic modules. -/
def trivVec2 (p : ℕ) (summ : List SumPres) (rel : List FVec) (x y : FVec) : FVec :=
  (List.range summ.length).foldl (trivStep2 p summ rel x y) (zeroV (mdimS summ))

/-- The step of `combineL2` at factor `i`: add every surviving tuple of factor `i`. -/
def combStep2 (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec)
    (acc : List FVec) (i : ℕ) : List FVec :=
  (acc.flatMap fun u => (factorSearch2 J summ rel x y i).map (vecAddP J.field.p (mdimS summ) u)).take
    (J.budget * J.budget)

/-- **All combinations** of the tuples of the factors with the forced shifts. -/
def combineL2 (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec) : List FVec :=
  (List.range J.dims.length).foldl (combStep2 J summ rel x y) [trivVec2 J.field.p summ rel x y]

/-! ### Representatives in the denominator -/

/-- The condition on the first copy for `locDenA`: `A` for `T/A` and `I_0` (square), `0`
otherwise. -/
def codeA (S : SumPres) : ℕ := if S.a == S.b && (S.kind == 3 || S.kind == 5) then 1 else 0

/-- The rows of `locDenA` for the summand `j`: both copies. -/
def phiAS (summ : List SumPres) (j : ℕ) : FMat :=
  (condF (summ.getD j defS) (codeA (summ.getD j defS))).map
      (fun row => padRow (mdimS summ) (offM summ j) (mS (summ.getD j defS)) row) ++
    (condF (summ.getD j defS) 0).map
      (fun row => padRow (mdimS summ) (offM summ j + mS (summ.getD j defS))
        (mS (summ.getD j defS)) row)

/-- **The rows of `locDenA`**: their common kernel is `locDenA`. -/
def phiA (summ : List SumPres) : FMat := (List.range summ.length).flatMap (phiAS summ)

/-- The system `Φ_A (Σ_k α_k r_k) = Φ_A v` on the coefficients `α`. -/
def sysA (p : ℕ) (summ : List SumPres) (rel : List FVec) : FMat :=
  (phiA summ).map fun row => rel.map fun r => [dotP p (mdimS summ) row r]

/-- The right-hand side `Φ_A v`. -/
def rhsA (p : ℕ) (summ : List SumPres) (v : FVec) : FVec :=
  (phiA summ).map fun row => [dotP p (mdimS summ) row v]

/-- **The representative of `v`**: `Σ_k α_k r_k` with `v - Σ_k α_k r_k ∈ locDenA`, if any. -/
def repOf (p : ℕ) (summ : List SumPres) (rel : List FVec) (v : FVec) : List FVec :=
  if (FpLA.solve p (phiA summ).length rel.length (sysA p summ rel) (rhsA p summ v)).isSome then
    [combo p (mdimS summ)
      ((FpLA.solve p (phiA summ).length rel.length (sysA p summ rel) (rhsA p summ v)).getD []) rel]
  else []

/-- **The scalar-shift tuples in characteristic two** (`family:projected-equation-construction`): the representatives
of the combinations. -/
def shiftAlg2 (q : QTMTInst × ReprRedOut × FVec × FVec) : List FVec :=
  (combineL2 q.1 q.2.1.model.summands (relA q.1.field.p q.2.1.model.summands q.2.1.model.rel)
      q.2.2.1 q.2.2.2).flatMap
    (repOf q.1.field.p q.2.1.model.summands (relA q.1.field.p q.2.1.model.summands q.2.1.model.rel))

end GroupIso.W10Shifts
