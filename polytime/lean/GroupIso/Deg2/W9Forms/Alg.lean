import GroupIso.Deg2.W5Cl.FixedAlg
import GroupIso.Algo.FqLinAlg.Defs
import GroupIso.MTC.Instances

/-!
# The form equations of one characteristic-two branch: the algorithm

The algorithm of `W8ClTwo.two_forms` (Steps C3–C4 of the classical solver in characteristic `2`,
Subsubsection `family:projected-equation-construction`), on lists over `F_p`.
It extends the odd-characteristic branch `W5Cl.fixedAlg` (`family:projected-equation-construction`), whose
coordinates of `W⁺` (`W5Cl.wN`, `W5Cl.gamL`), forms (`W5Cl.invForms`), summand actions
(`W5Cl.ractL`) and equivariant maps (`W5Cl.homKer`) it reuses. For an instance `J`, the answer `o`
of `family:representation-reduction` and two points `x, z` in the flattened coordinates of the
target model:

* `invQuad`: a basis of the quadratic forms on `W⁺` (matrices `M`, the form `vᵀ M v`) preserved
  by the generators, the kernel of `sysQ` ("`G M Gᵀ - M` has zero quadratic form": zero diagonal
  and `N_rc + N_cr = 0`);
* `homKerT`: a basis of the equivariant maps `Φ` from the first copy of a square summand to the
  matrices on `W⁺` with `Φ(Yᵀ) = Φ(Y)ᵀ` (the kernel of `sysHom` and `sysTr`); in characteristic
  `2` such a map sends `A = im(1 + τ)` to alternating matrices, so the quadratic forms of the
  images of `Y` depend only on the class of `Y` in `T/A` (`family:projected-equation-construction`: "The
  class in `T/A` is a quadratic-form coordinate");
* `exactS`: the data of the coordinates matched exactly: the second copies of all summands, and
  the first copies of the summands other than `T/A` and `I_0`; `quadS`: the quadratic data of the
  first copies of the `T/A` and `I_0` summands;
* `formInst`: the instance of `cor:form-tuples-char2` on `W⁺` (`family:projected-equation-construction`: the matrix and polar-form equations together with the quadratic tuple);
* `ellL S`: the `F_p`-matrix of the invariant linear map `ℓ(X) = Σ_{x<y} X_xy J_xy` of an `I_0`
  summand (`family:sp-square`), through `FqLA.expandMat`; `deltaL s`, `tL a`: the values
  `δ(s) = ℓ(sY - Y)` on a generator and the target `ℓ(Y' - aY)`, over all
  `I_0` summands, of total length `m_B = mBL`;
* `formsAlg alg`: the answer, from an algorithm `alg` for `cor:form-tuples-char2`.
-/

namespace GroupIso.W9Forms

open GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA

/-! ### The quadratic forms preserved by the generators -/

/-- `v` if `c = d`, else `0`. -/
def eqInd (c d v : ℕ) : ℕ := if c == d then v else 0

/-- `0` if `c = d`, else `v`. -/
def neqInd (c d v : ℕ) : ℕ := if c == d then 0 else v

/-- The row `k w² + c w + r` of the transposed entry, for `row = k w² + r w + c`. -/
def qSwap (w row : ℕ) : ℕ := row / (w * w) * (w * w) + row % (w * w) % w * w + row % (w * w) / w

/-- An entry of `sysQ`: the coefficient of `M_{u'}` in `N_rc + N_cr` (`r ≠ c`) or in `N_rr`, for
`N = G_k M G_kᵀ - M` and `row = k w² + r w + c`. -/
def sysQEnt (p w : ℕ) (gams : List FMat) (row u' : ℕ) : ℕ :=
  md p (sysInvEnt p w gams row u' +
    neqInd (row % (w * w) / w) (row % (w * w) % w) (sysInvEnt p w gams (qSwap w row) u'))

/-- The equations of the quadratic forms preserved by the generators `G = gams[k]`: zero diagonal
and `N_rc + N_cr = 0` for `N = G M Gᵀ - M`. -/
def sysQ (p w : ℕ) (gams : List FMat) : FMat :=
  (List.range (gams.length * (w * w))).map fun row =>
    (List.range (w * w)).map fun u' => [sysQEnt p w gams row u']

/-- **The quadratic forms preserved by the generators** (`family:projected-equation-construction`): a
basis, as matrices. -/
def invQuad (p w : ℕ) (gams : List FMat) : List FMat :=
  (FpLA.kernel p (gams.length * (w * w)) (w * w) (sysQ p w gams)).map (reshapeL p w)

/-! ### Transposition-compatible equivariant maps -/

/-- The transposed index of a coordinate of the first copy of an `b × b` summand over a field of
degree `f`: `(x b + y) f + t ↦ (y b + x) f + t`. -/
def trI (b f mm : ℕ) : ℕ := (mm / f % b * b + mm / f / b) * f + mm % f

/-- The column `u m + trI mm` of `Φ[u][τ mm]`, for `row = u m + mm`. -/
def colSrc (m b f row : ℕ) : ℕ := row / m * m + trI b f (row % m)

/-- The column `uᵀ m + mm` of `Φ[uᵀ][mm]`, for `row = u m + mm` and `u = r w + c`,
`uᵀ = c w + r`. -/
def colTr (w m row : ℕ) : ℕ := (row / m % w * w + row / m / w) * m + row % m

/-- An entry of `sysTr`: `Φ[u][τ mm] - Φ[uᵀ][mm]`, for `row = u m + mm`. -/
def sysTrEnt (p w m b f row col : ℕ) : ℕ :=
  md p (eqInd col (colSrc m b f row) 1 + eqInd col (colTr w m row) (p - 1))

/-- The equations `Φ(Yᵀ) = Φ(Y)ᵀ`, with unknowns `Φ[u][mm]` at `u m + mm`. -/
def sysTr (p w m b f : ℕ) : FMat :=
  (List.range (w * w * m)).map fun row => (List.range (w * w * m)).map fun col =>
    [sysTrEnt p w m b f row col]

/-- **A basis of the transposition-compatible equivariant maps** from the first copy of a square
summand to the matrices on `W⁺` (`family:projected-equation-construction`). -/
def homKerT (p w m b f : ℕ) (gams racts : List FMat) : List FVec :=
  FpLA.kernel p (gams.length * (w * w) * m + w * w * m) (w * w * m)
    (sysHom p w m gams racts ++ sysTr p w m b f)

/-! ### The data -/

/-- The summands of kinds `T/A` and `I_0` (quadratic-form coordinates in the first copy). -/
def isQ (S : Classical.SumPres) : Bool := S.kind == 3 || S.kind == 5

/-- The number `a b f` of `F_p`-coordinates of one copy of a summand. -/
def mS (S : Classical.SumPres) : ℕ := S.a * S.b * degL S

/-- **The exactly matched data of one summand** (`family:projected-equation-construction`): the pairs `(Φ(z), Φ(x))`
for the maps `Φ` of `homKer`, on the second copy, and on the first copy unless the summand is
`T/A` or `I_0`. -/
def exactS (p : ℕ) (dims : List ℕ) (reps : List (List FMat)) (summ : List Classical.SumPres)
    (x z : FVec) (j : ℕ) : List (FMat × FMat) :=
  (if isQ (summ.getD j defS) then [] else
    (homKer p (wN dims) (mS (summ.getD j defS)) (reps.map (gamL p dims))
      (reps.map (ractL p (summ.getD j defS)))).map
      (dataPair p (wN dims) (mS (summ.getD j defS)) (offM summ j) x z)) ++
  (homKer p (wN dims) (mS (summ.getD j defS)) (reps.map (gamL p dims))
      (reps.map (ractL p (summ.getD j defS)))).map
    (dataPair p (wN dims) (mS (summ.getD j defS)) (offM summ j + mS (summ.getD j defS)) x z)

/-- **The quadratic data of one summand** (`family:projected-equation-construction`): for `T/A` and
`I_0`, the pairs `(Φ(z), Φ(x))` on the first copy for the maps `Φ` of `homKerT`, compared as
quadratic forms. -/
def quadS (p : ℕ) (dims : List ℕ) (reps : List (List FMat)) (summ : List Classical.SumPres)
    (x z : FVec) (j : ℕ) : List (FMat × FMat) :=
  if isQ (summ.getD j defS) then
    (homKerT p (wN dims) (mS (summ.getD j defS)) (summ.getD j defS).b (degL (summ.getD j defS))
      (reps.map (gamL p dims)) (reps.map (ractL p (summ.getD j defS)))).map
      (dataPair p (wN dims) (mS (summ.getD j defS)) (offM summ j) x z)
  else []

/-- The exactly matched data of all summands. -/
def exactL (J : QTMTInst) (o : ReprRedOut) (x z : FVec) : List (FMat × FMat) :=
  (List.range o.model.summands.length).flatMap (exactS J.field.p J.dims J.reps o.model.summands x z)

/-- The quadratic data of all summands. -/
def quadL (J : QTMTInst) (o : ReprRedOut) (x z : FVec) : List (FMat × FMat) :=
  (List.range o.model.summands.length).flatMap (quadS J.field.p J.dims J.reps o.model.summands x z)

/-- **The instance of `cor:form-tuples-char2`** (`family:projected-equation-construction`): the forms
preserved by the generators and the exactly matched data as the matrix tuples, the quadratic forms
preserved by the generators and the quadratic data as the quadratic tuples, over the presented
prime field, of size `dim W⁺ = 2 Σ_i d_i + 1`. -/
def formInst (J : QTMTInst) (o : ReprRedOut) (x z : FVec) : MTC.FormInst :=
  ⟨⟨J.field.p, [0, 1]⟩, wN J.dims,
    invForms J.field.p (wN J.dims) (J.reps.map (gamL J.field.p J.dims)) ++
      (exactL J o x z).map Prod.fst,
    invForms J.field.p (wN J.dims) (J.reps.map (gamL J.field.p J.dims)) ++
      (exactL J o x z).map Prod.snd,
    invQuad J.field.p (wN J.dims) (J.reps.map (gamL J.field.p J.dims)) ++
      (quadL J o x z).map Prod.fst,
    invQuad J.field.p (wN J.dims) (J.reps.map (gamL J.field.p J.dims)) ++
      (quadL J o x z).map Prod.snd,
    J.field.p * J.budget * J.budget⟩

/-! ### The additive data of the `I_0` summands -/

/-- The coefficients `J_xy` (`x < y`, else `0`) of `ℓ(X) = Σ_{x<y} X_xy J_xy`, as a row of length
`a²` over the summand field. -/
def ellRow (S : Classical.SumPres) : FVec :=
  (List.range (S.a * S.a)).map fun q =>
    if 0 < q % S.a - q / S.a then ent S.form (q / S.a) (q % S.a) else []

/-- **The `F_p`-matrix of `ℓ`** (`family:sp-square`): `f × a² f`, from the row `ellRow` over the
summand field. -/
def ellL (S : Classical.SumPres) : FMat := FqLA.expandMat S.field 1 (S.a * S.a) [ellRow S]

/-- The product of an `r × c` matrix and a vector of length `c`, over `F_p`. -/
def rectVecP (p r c : ℕ) (A : FMat) (v : FVec) : FVec :=
  (List.range r).map fun i => [dotP p c (A.getD i []) v]

/-- The `I_0` summands. -/
def idx5 (summ : List Classical.SumPres) : List ℕ :=
  (List.range summ.length).filter fun j => (summ.getD j defS).kind == 5

/-- The number `m_B` of `F_p`-coordinates of the additive data: `Σ f_j` over the `I_0`
summands. -/
def mBL (summ : List Classical.SumPres) : ℕ :=
  sumN ((idx5 summ).map fun j => degL (summ.getD j defS))

/-- `ℓ(sY - Y)` on the summand `j`, for the matrices `s` of an element on the argument spaces. -/
def deltaJ (p : ℕ) (summ : List Classical.SumPres) (x : FVec) (s : List FMat) (j : ℕ) : FVec :=
  rectVecP p (degL (summ.getD j defS)) (mS (summ.getD j defS)) (ellL (summ.getD j defS))
    (vecAddP p (mS (summ.getD j defS))
      (matVecP p (mS (summ.getD j defS)) (ractL p (summ.getD j defS) s)
        (sliceL x (offM summ j) (mS (summ.getD j defS))))
      (vecNegP p (mS (summ.getD j defS)) (sliceL x (offM summ j) (mS (summ.getD j defS)))))

/-- **The values `δ(s) = ℓ(sY - Y)`** over all `I_0` summands. -/
def deltaL (p : ℕ) (summ : List Classical.SumPres) (x : FVec) (s : List FMat) : FVec :=
  (idx5 summ).flatMap (deltaJ p summ x s)

/-- `ℓ(Y' - aY)` on the summand `j`. -/
def tJ (p : ℕ) (summ : List Classical.SumPres) (x z : FVec) (a : List FMat) (j : ℕ) : FVec :=
  rectVecP p (degL (summ.getD j defS)) (mS (summ.getD j defS)) (ellL (summ.getD j defS))
    (vecAddP p (mS (summ.getD j defS)) (sliceL z (offM summ j) (mS (summ.getD j defS)))
      (vecNegP p (mS (summ.getD j defS))
        (matVecP p (mS (summ.getD j defS)) (ractL p (summ.getD j defS) a)
          (sliceL x (offM summ j) (mS (summ.getD j defS))))))

/-- **The target `-ℓ(aY - Y')`** over all `I_0` summands. -/
def tL (p : ℕ) (summ : List Classical.SumPres) (x z : FVec) (a : List FMat) : FVec :=
  (idx5 summ).flatMap (tJ p summ x z a)

/-! ### The answer -/

/-- The answer from a coset answer `r = (L₀, gens)` of the instance. -/
def answer (J : QTMTInst) (o : ReprRedOut) (x z : FVec) (r : FMat × List FMat) :
    List FMat × List (List FMat) × ℕ × List FVec × FVec :=
  (prL J.field.p J.dims r.1, r.2.map (prL J.field.p J.dims), mBL o.model.summands,
    (r.2.map (prL J.field.p J.dims)).map (deltaL J.field.p o.model.summands x),
    tL J.field.p o.model.summands x z (prL J.field.p J.dims r.1))

/-- **The form step of one branch** (`family:projected-equation-construction`), from an algorithm `alg` for
`cor:form-tuples-char2`, on the projected input `(I, o, x, z)`. -/
def formsCore (alg : MTC.FormInst → MTC.MatCosetOut) (q : QTMTInst × ReprRedOut × FVec × FVec) :
    Option (List FMat × List (List FMat) × ℕ × List FVec × FVec) :=
  (alg (formInst q.1 q.2.1 q.2.2.1 q.2.2.2)).map (answer q.1 q.2.1 q.2.2.1 q.2.2.2)

end GroupIso.W9Forms
