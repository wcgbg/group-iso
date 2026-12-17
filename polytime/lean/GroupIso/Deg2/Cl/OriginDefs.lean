import GroupIso.Deg2.Cl.ResPolyTime

/-!
# Step C2: the change of origin, on lists

`transport:two-reductions-before-solving-matrices`, `family:embedding-projection-construction`. The generator equations
`πι(c_j) = (L^E_{g_j} - 1) b` modulo the denominator of `E`, with `b = Σ_k β_k A_k` in the
numerator of `E`, form one linear system over `F_p` in the unknowns `β_k` and the coefficients
`γ_{j,l}` of the differences in the denominator `span(B_l)`:

  `Σ_k β_k (L^E_{g_j} - 1) A_k + Σ_l γ_{j,l} B_l = πι(c_j)` for every generator `j`.

The equations of the generator `j` occupy the `j`-th block of `dim E` rows.
-/

namespace GroupIso.Deg2.Cl

open GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3 GroupIso.Classical

/-- The block of the generator `j` in the column of `β_k`: `(L^E_{g_j} - 1) A_k`. -/
def colABlk (p dE : ℕ) (act : List FMat) (A : List FVec) (k j : ℕ) : FVec :=
  (List.range dE).map fun r =>
    [md p (vel (matVecP p dE (act.getD j []) (A.getD k [])) r + (p - md p (vel (A.getD k []) r)))]

/-- The column of `β_k`. -/
def colA (p dE g : ℕ) (act : List FMat) (A : List FVec) (k : ℕ) : FVec :=
  (List.range g).flatMap (colABlk p dE act A k)

/-- The block of the generator `j` in the column of `γ_c`, `c = j' |B| + l`: `B_l` if `j = j'`. -/
def colBBlk (p dE nB : ℕ) (B : List FVec) (c j : ℕ) : FVec :=
  (List.range dE).map fun r =>
    if (j == c / nB) = true then [md p (vel (B.getD (c % nB) []) r)] else [0]

/-- The column of `γ_c`. -/
def colB (p dE g nB : ℕ) (B : List FVec) (c : ℕ) : FVec :=
  (List.range g).flatMap (colBBlk p dE nB B c)

/-- The block of the generator `j` of the right-hand side: `πι(c_j)`. -/
def rhsBlk (p dE dI D : ℕ) (pi iota : FMat) (c : List FVec) (j : ℕ) : FVec :=
  matVecR p dE dI pi (matVecR p dI D iota (c.getD j []))

/-- The right-hand side. -/
def rhsO (p dE dI D g : ℕ) (pi iota : FMat) (c : List FVec) : FVec :=
  (List.range g).flatMap (rhsBlk p dE dI D pi iota c)

/-- The columns of the system. -/
def colsA (J : QTMTInst) (o : ReprRedOut) : List FVec :=
  (List.range o.modE.A.length).map
    (colA J.field.p o.modE.dim J.gens.length o.modE.act o.modE.A)

/-- The columns of the system. -/
def colsB (J : QTMTInst) (o : ReprRedOut) : List FVec :=
  (List.range (J.gens.length * o.modE.B.length)).map
    (colB J.field.p o.modE.dim J.gens.length o.modE.B.length o.modE.B)

/-- A solution of the system (empty if there is none). -/
def solO (J : QTMTInst) (o : ReprRedOut) : FVec :=
  (FpLA.solve J.field.p (J.gens.length * o.modE.dim) ((colsA J o).length + (colsB J o).length)
    (repMat (J.gens.length * o.modE.dim) ((colsA J o).length + (colsB J o).length)
      (colsA J o ++ colsB J o))
    (rhsO J.field.p o.modE.dim o.modI.dim J.x.length J.gens.length o.pi o.iota J.c)).getD []

/-- **The change of origin** `b = Σ_k β_k A_k`. -/
def originAlg (x : QTMTInst × ReprRedOut) : FVec :=
  lincomb x.1.field.p x.2.modE.dim x.2.modE.A
    ((List.range x.2.modE.A.length).map fun k => (solO x.1 x.2).getD k [])

end GroupIso.Deg2.Cl
