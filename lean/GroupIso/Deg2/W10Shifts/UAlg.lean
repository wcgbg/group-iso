import GroupIso.Deg2.W9Forms.Alg
import GroupIso.Deg2.W6Cl.ShiftAlg

/-!
# The affine target of the `ℓ`-values in a characteristic-two branch: the algorithm

Inside a scalar-shift branch of Steps C3–C4 of the classical solver in characteristic `2`
the tuple of `ℓ`-values of the `I_0` coordinates of `g·x - z` must
lie in the `F_p`-subspace `Psi (C ∩ condDen)` (`W10Shifts.den_iff_psi`). This file computes it,
on lists over `F_p`, from the listed relations `r_k` of `C` (flattened coordinates of length
`dim`), and a matrix `P` whose kernel is that subspace:

* `condF S code`: the `F_p`-matrix (through `FqLA.expandMat`) of the condition on one copy of a
  summand: `code = 0`: the copy vanishes; `code = 1`: the copy lies in `A` (in characteristic
  `2`: `Y_xx = 0` and `Y_xy + Y_yx = 0`); `code = 2`: the copy lies in `Kω` (`(Y J)_xy = 0` for
  `x ≠ y` and `(Y J)_xx = (Y J)_00`);
* `phiRows`: these conditions on all summands, as rows of length `dim` (`padRow`): their common
  kernel is `condDen` (`W10Shifts.condDen`);
* `sysL`: the system `Φ (Σ_k μ_k r_k) = 0` on the coefficients `μ`, and `csL`: the vectors
  `Σ_k μ_k r_k` for a basis of its solutions, spanning `C ∩ condDen`;
* `psiRows`: the rows of the `F_p`-matrix of `Psi` (`ℓ` on the first copy, minus the corner
  `(Z J)_00` on the second copy, for each `I_0` summand, in the order of `W9Forms.idx5`); `usL`:
  the images of `csL`;
* `pL`: a basis of the vectors orthogonal to `usL`, so that `P X = 0` exactly when `X` lies in the
  span of `usL`;
* `formsA alg`: the answer of the form step `W9Forms.formsCore alg` with the additive data and the
  target mapped by `P`.
-/

namespace GroupIso.W10Shifts

open GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms GroupIso.W6Cl Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg

/-! ### The conditions on one copy of a summand -/

/-- **An entry of the condition matrix over the summand field** (characteristic `2`), at row
`r = x b + y` and column `c = x' b + z`: `code = 1`: the coefficient of `Y_{x'z}` in `Y_xy + Y_yx`
(`Y_xx` for `x = y`); `code = 2`: in `(Y J)_xy` (for `x ≠ y`) or `(Y J)_xx + (Y J)_00` (for
`x = y`); otherwise in `Y_xy`. -/
def condEnt (b code : ℕ) (J : FMat) (r c : ℕ) : FElt :=
  if code == 1 then
    (if (c / b == r / b && c % b == r % b) || (c / b == r % b && c % b == r / b) then [1] else [])
  else if code == 2 then
    (if r / b == r % b then
      (if r / b == 0 then [] else if c / b == r / b then ent J (c % b) (r / b)
        else if c / b == 0 then ent J (c % b) 0 else [])
    else if c / b == r / b then ent J (c % b) (r % b) else [])
  else if r == c then [1] else []

/-- The condition matrix over the summand field, `a b × a b`. -/
def condMatL (a b code : ℕ) (J : FMat) : FMat :=
  (List.range (a * b)).map fun r => (List.range (a * b)).map fun c => condEnt b code J r c

/-- **The `F_p`-matrix of a condition on one copy of a summand**, `a b f × a b f`. -/
def condF (S : SumPres) (code : ℕ) : FMat :=
  FqLA.expandMat S.field (S.a * S.b) (S.a * S.b) (condMatL S.a S.b code S.form)

/-- The condition on the first copy: `A` for `T/A` and `I_0`, `Kω` for `T/Kω`, `0` otherwise. -/
def code1 (S : SumPres) : ℕ :=
  if S.a == S.b then (if S.kind == 3 || S.kind == 5 then 1 else if S.kind == 4 then 2 else 0)
  else 0

/-- The condition on the second copy: `Kω` for `I_0` with even `m = a / 2`, `0` otherwise. -/
def code2 (S : SumPres) : ℕ :=
  if S.a == S.b && S.kind == 5 && S.a / 2 % 2 == 0 then 2 else 0

/-! ### Rows of length `dim` -/

/-- A row of length `m` placed at the coordinates `[off, off + m)` of a row of length `n`. -/
def padRow (n off m : ℕ) (row : FVec) : FVec :=
  (List.range n).map fun k => if off ≤ k && k < off + m then row.getD (k - off) [] else []

/-- The condition rows of the summand `j`: both copies. -/
def phiS (summ : List SumPres) (j : ℕ) : FMat :=
  (condF (summ.getD j defS) (code1 (summ.getD j defS))).map
      (fun row => padRow (mdimS summ) (offM summ j) (mS (summ.getD j defS)) row) ++
    (condF (summ.getD j defS) (code2 (summ.getD j defS))).map
      (fun row => padRow (mdimS summ) (offM summ j + mS (summ.getD j defS))
        (mS (summ.getD j defS)) row)

/-- **The condition rows** of all summands: their common kernel is `condDen`. -/
def phiRows (summ : List SumPres) : FMat := (List.range summ.length).flatMap (phiS summ)

/-- **The system on the coefficients of the relations**: `Φ (Σ_k μ_k r_k) = 0`. -/
def sysL (p : ℕ) (summ : List SumPres) (rel : List FVec) : FMat :=
  (phiRows summ).map fun row => rel.map fun r => [dotP p (mdimS summ) row r]

/-- **A spanning list of `C ∩ condDen`**: `Σ_k μ_k r_k` for a basis of the solutions `μ`. -/
def csL (p : ℕ) (summ : List SumPres) (rel : List FVec) : List FVec :=
  (FpLA.kernel p (sysL p summ rel).length rel.length (sysL p summ rel)).map fun μ =>
    combo p (mdimS summ) μ rel

/-! ### The `ℓ`-values -/

/-- The row of the corner `(Z J)_00 = Σ_z Z_0z J_z0` over the summand field (length `a b`). -/
def j00Row (S : SumPres) : FVec :=
  (List.range (S.a * S.b)).map fun c => if c / S.b == 0 then ent S.form (c % S.b) 0 else []

/-- **The `F_p`-matrix of the corner** `(Z J)_00`, `f × a b f`. -/
def j00L (S : SumPres) : FMat := FqLA.expandMat S.field 1 (S.a * S.b) [j00Row S]

/-- The rows of `Psi` for the summand `j`: `ℓ` on the first copy plus the corner on the second
copy (in characteristic `2`, `ℓ(Y) - (Z J)_00 = ℓ(Y) + (Z J)_00`), as rows of length `dim`. -/
def psiS' (p : ℕ) (summ : List SumPres) (j : ℕ) : FMat :=
  (List.range (degL (summ.getD j defS))).map fun t =>
    vecAddP p (mdimS summ)
      (padRow (mdimS summ) (offM summ j) (mS (summ.getD j defS))
        ((ellL (summ.getD j defS)).getD t []))
      (padRow (mdimS summ) (offM summ j + mS (summ.getD j defS)) (mS (summ.getD j defS))
        ((j00L (summ.getD j defS)).getD t []))

/-- **The rows of the `F_p`-matrix of `Psi`**, over the `I_0` summands (`m_B` rows). -/
def psiRows (p : ℕ) (summ : List SumPres) : FMat := (idx5 summ).flatMap (psiS' p summ)

/-- The images of `csL` under `Psi`. -/
def usL (p : ℕ) (summ : List SumPres) (rel : List FVec) : List FVec :=
  (csL p summ rel).map fun c => (psiRows p summ).map fun row => [dotP p (mdimS summ) row c]

/-- **The matrix `P`**: a basis of the vectors orthogonal to `usL`; `P X = 0` exactly when `X`
lies in the span of `usL`. -/
def pL (p : ℕ) (summ : List SumPres) (rel : List FVec) : List FVec :=
  FpLA.kernel p (usL p summ rel).length (mBL summ) (usL p summ rel)

/-! ### The answer -/

/-- The answer of the form step with the additive data and the target mapped by `P`. -/
def projAns (p : ℕ) (P : List FVec)
    (r : List FMat × List (List FMat) × ℕ × List FVec × FVec) :
    List FMat × List (List FMat) × ℕ × List FVec × FVec :=
  (r.1, r.2.1, P.length, r.2.2.2.1.map (rectVecP p P.length r.2.2.1 P),
    rectVecP p P.length r.2.2.1 P r.2.2.2.2)

/-- **The form step of one branch with the affine target of the `ℓ`-values** (`family:projected-equation-construction`), from an algorithm `alg` for `cor:form-tuples-char2`. -/
def formsA (alg : MTC.FormInst → MTC.MatCosetOut) (q : QTMTInst × ReprRedOut × FVec × FVec) :
    Option (List FMat × List (List FMat) × ℕ × List FVec × FVec) :=
  (formsCore alg q).map
    (projAns q.1.field.p (pL q.1.field.p q.2.1.model.summands q.2.1.model.rel))

end GroupIso.W10Shifts
