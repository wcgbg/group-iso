import GroupIso.Deg2.W5Cl.FixedAlg
import GroupIso.GroupIsoSec.ModuleTransport.ListMat
import GroupIso.MTC.Alg.Arith

/-!
# The scalar-shift tuples in odd characteristic: the algorithm

The algorithm of `W5Cl.odd_shifts` (`family:projected-equation-construction`: "Collect all scalar shifts at once
using Lemma `family:scalar-shifts`, and select exactly the complete tuples belonging to the
specified correlated scalar subspace"; `family:scalar-shifts`), on lists over `F_p`.
For an instance `J` (the group `D` given by the matrices `J.reps` on the argument spaces `V_i`),
the answer `o` of `family:representation-reduction` and two points `x, y` in the flattened
coordinates of its target model:

* a summand `j` is *active* when some listed relation of `C` is nonzero on its first copy
  (`relHit`); on the other summands every element of `C` vanishes. The shift of an active summand
  is a scalar matrix `λ_j I` (`C ≤ Σ`, `family:odd-target-models`);
* an active summand with a trivial first basic module has the forced shift `x_j - y_j` at the
  entry `(0, 0)` (`forcedL`), collected in `trivVec`;
* for each factor `i`, `factorSearch` runs over the active summands whose first basic module is
  `V_i` or its dual, and keeps the tuples of shifts `(λ_j)` for which the scalar-shift equations
  `N U_j = (W_j + M_j(λ_j)) N` (`uMat`, `lmulMat`, transposed for a dual module) have a nonzero
  common solution `N` in the double commutant of `D` on `V_i` (`dcommVecs`); a step tries every
  `λ ∈ L_j` (`candL`, at most the budget) and computes the new solution space by a kernel
  (`newB`). There are at most `n_i² ≤ d_i²` such tuples (the count of `family:scalar-shifts`), the cap of the list;
* `combineL` adds one tuple of every factor, and `shiftAlg` keeps the sums lying in `C`
  (`FpLA.memSpan`).
-/

namespace GroupIso.W6Cl

open Deg2.Alg2.FpA GroupIso.Classical GroupIso.W5Cl GroupIso.GroupIsoSec.ModAlg

/-! ### Matrices over `F_p` -/

/-- The difference of `d × d` matrices. -/
def matSubP (p d : ℕ) (A B : FMat) : FMat :=
  (List.range d).map fun i => (List.range d).map fun j => [md p (elt A i j + (p - md p (elt B i j)))]

/-- The sum of `d × d` matrices. -/
def matAddP (p d : ℕ) (A B : FMat) : FMat :=
  (List.range d).map fun i => (List.range d).map fun j => [md p (elt A i j + elt B i j)]

/-- Whether a vector of length `n` is nonzero modulo `p`. -/
def isNZv (p n : ℕ) (v : FVec) : Bool := (List.range n).any fun k => 0 < md p (vel v k)

/-! ### Commutants -/

/-- An entry of `commSys`: the coefficient of `Z[u / d, u % d]` in the entry
`(row % d² / d, row % d² % d)` of `Z G - G Z`, for `G = Gs[row / d²]`. -/
def commEnt (p d : ℕ) (Gs : List FMat) (row u : ℕ) : ℕ :=
  md p ((if u / d = row % (d * d) / d then elt (Gs.getD (row / (d * d)) []) (u % d)
      (row % (d * d) % d) else 0) +
    (if u % d = row % (d * d) % d then
      p - md p (elt (Gs.getD (row / (d * d)) []) (row % (d * d) / d) (u / d)) else 0))

/-- The equations `Z G = G Z` (`G ∈ Gs`) on the coordinates `u = r d + c` of `Z`. -/
def commSys (p d : ℕ) (Gs : List FMat) : FMat :=
  (List.range (Gs.length * (d * d))).map fun row => (List.range (d * d)).map fun u =>
    [commEnt p d Gs row u]

/-- A basis of the commutant of `Gs`, as vectors of length `d²`. -/
def commVecs (p d : ℕ) (Gs : List FMat) : List FVec :=
  FpLA.kernel p (Gs.length * (d * d)) (d * d) (commSys p d Gs)

/-- **A basis of the double commutant** of `Gs`, as vectors of length `d²`. -/
def dcommVecs (p d : ℕ) (Gs : List FMat) : List FVec :=
  commVecs p d ((commVecs p d Gs).map (vecToMat d))

/-! ### The equations of one summand -/

/-- The power `θ^t` of the generator of a presented field. -/
def thetaPow (t : ℕ) : FElt := List.replicate t 0 ++ [1]

/-- An entry of `lmulMat`: coefficient `r % f` of `A[r / f, c / f] θ^{c % f}`. -/
def lmulEnt (p : ℕ) (poly : List ℕ) (f : ℕ) (A : FMat) (r c : ℕ) : ℕ :=
  md p ((MTC.Alg.mulE ⟨p, poly⟩ (ent A (r / f) (c / f)) (thetaPow (c % f))).getD (r % f) 0)

/-- **Left multiplication by a matrix over a presented field** on `L^a`, in power-basis
coordinates (index `x f + t`), as a `D × D` matrix over `F_p`. -/
def lmulMat (p : ℕ) (poly : List ℕ) (D f : ℕ) (A : FMat) : FMat :=
  (List.range D).map fun r => (List.range D).map fun c => [lmulEnt p poly f A r c]

/-- The entry `(r, c)` of the first copy of a summand at offset `off` (of size `a × b` over a
field of degree `f`), from flattened coordinates. -/
def xEnt (x : FVec) (off b f r c : ℕ) : FElt :=
  (List.range f).map fun t => vel x (off + (r * b + c) * f + t)

/-- The first copy of a summand, as an `a × a` matrix over its field. -/
def xMat (x : FVec) (off a b f : ℕ) : FMat :=
  (List.range a).map fun r => (List.range a).map fun c => xEnt x off b f r c

/-- The scalar matrix `l I_a`. -/
def scalMat (a : ℕ) (l : FElt) : FMat :=
  (List.range a).map fun r => (List.range a).map fun c => if r = c then l else []

/-- **The equation matrix of a summand**: `E⁻¹ X̃ E` for the left multiplication `X̃` by the
matrix `A` over the summand field, `E` the coordinates of the first basic module. -/
def uMat (p D : ℕ) (S : SumPres) (A : FMat) : FMat :=
  matMulP p D (matMulP p D (matInvP p D S.coord₁) (lmulMat S.field.p S.field.poly D (degL S) A)) S.coord₁

/-- The transpose when `δ`. -/
def trIf (p D : ℕ) (δ : Bool) (A : FMat) : FMat := if δ then transL p D A else A

/-- The residual `N U - W N`. -/
def resid (p D : ℕ) (U W N : FMat) : FMat := matSubP p D (matMulP p D N U) (matMulP p D W N)

/-- The linear system `Σ_t b_t (N_t U - W N_t) = 0` for the coefficients `b`. -/
def solSys (p D : ℕ) (U W : FMat) (B : List FVec) : FMat :=
  (List.range (D * D)).map fun k => B.map fun v => [elt (resid p D U W (vecToMat D v)) (k / D) (k % D)]

/-- **The new solution space**: the elements `N` of `span B` with `N U = W N`, by a basis. -/
def newB (p D : ℕ) (U W : FMat) (B : List FVec) : List FVec :=
  (FpLA.kernel p (D * D) B.length (solSys p D U W B)).map fun b => combo p (D * D) b B

/-! ### Shift vectors -/

/-- The flattened shift vector `l I` in the first copy of a summand at offset `off`. -/
def embedVec (p mdim off a b f : ℕ) (l : FElt) : FVec :=
  (List.range mdim).map fun k =>
    [if off ≤ k ∧ k < off + a * b * f ∧ (k - off) / f / b = (k - off) / f % b then
      md p (l.getD ((k - off) % f) 0) else 0]

/-- The zero vector of length `n`. -/
def zeroV (n : ℕ) : FVec := (List.range n).map fun _ => [0]

/-- The candidate shifts: all elements of a field of degree `f` (at most `budget`). -/
def candL (p f budget : ℕ) : List FElt := (allVecs p f budget).map fun v => v.map fun e => e.headD 0

/-! ### The search -/

/-- The dimension `Σ_j 2 a_j b_j f_j` of the flattened model. -/
def mdimS (summ : List SumPres) : ℕ := offM summ summ.length

/-- Whether some listed relation is nonzero on the coordinates `[off, off + size)`. -/
def relHit (p : ℕ) (rel : List FVec) (off size : ℕ) : Bool :=
  rel.any fun r => (List.range size).any fun k => 0 < md p (vel r (off + k))

/-- Whether summand `j` is active: some relation is nonzero on its first copy. -/
def activeS (p : ℕ) (rel : List FVec) (summ : List SumPres) (j : ℕ) : Bool :=
  relHit p rel (offM summ j) ((summ.getD j defS).a * (summ.getD j defS).b *
    degL (summ.getD j defS))

/-- Whether summand `j` is active with first basic module `V_i` or its dual. -/
def isJob (p : ℕ) (rel : List FVec) (summ : List SumPres) (i j : ℕ) : Bool :=
  activeS p rel summ j && (summ.getD j defS).src₁.isSome &&
    ((summ.getD j defS).src₁.getD (0, false)).1 == i

/-- The candidates of a summand: the shift vector and the (transposed) multiplication matrix of
every element of its field. -/
def candsS (p D mdim budget : ℕ) (summ : List SumPres) (j : ℕ) : List (FVec × FMat) :=
  (candL p (degL (summ.getD j defS)) budget).map fun l =>
    (embedVec p mdim (offM summ j) (summ.getD j defS).a (summ.getD j defS).b
        (degL (summ.getD j defS)) l,
      trIf p D ((summ.getD j defS).src₁.getD (0, false)).2
        (uMat p D (summ.getD j defS) (scalMat (summ.getD j defS).a l)))

/-- The extension of a state by a candidate, if the new solution space `nb` is nonzero. -/
def pickS (p D mdim : ℕ) (c e : FVec) (nb : List FVec) : List (FVec × List FVec) :=
  if nb.any (isNZv p (D * D)) then [(vecAddP p mdim c e, nb)] else []

/-- **One step of the factor search**: extend every state by every candidate whose solution space
is nonzero, and keep at most `cap` states. -/
def stepS (p D mdim cap : ℕ) (U W : FMat) (cs : List (FVec × FMat))
    (st : List (FVec × List FVec)) : List (FVec × List FVec) :=
  (st.flatMap fun s => cs.flatMap fun q =>
    pickS p D mdim s.1 q.1 (newB p D U (matAddP p D W q.2) s.2)).take cap

/-- The step of the factor search at summand `j`. -/
def searchStep (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec) (i : ℕ)
    (st : List (FVec × List FVec)) (j : ℕ) : List (FVec × List FVec) :=
  if isJob J.field.p rel summ i j then
    stepS J.field.p (dN J.dims i) (mdimS summ) (dN J.dims i * dN J.dims i)
      (trIf J.field.p (dN J.dims i) ((summ.getD j defS).src₁.getD (0, false)).2
        (uMat J.field.p (dN J.dims i) (summ.getD j defS)
          (xMat x (offM summ j) (summ.getD j defS).a (summ.getD j defS).b
            (degL (summ.getD j defS)))))
      (trIf J.field.p (dN J.dims i) ((summ.getD j defS).src₁.getD (0, false)).2
        (uMat J.field.p (dN J.dims i) (summ.getD j defS)
          (xMat y (offM summ j) (summ.getD j defS).a (summ.getD j defS).b
            (degL (summ.getD j defS)))))
      (candsS J.field.p (dN J.dims i) (mdimS summ) J.budget summ j) st
  else st

/-- **The factor search** for factor `i`: the shift vectors of the surviving tuples. -/
def factorSearch (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec) (i : ℕ) :
    List FVec :=
  ((List.range summ.length).foldl (searchStep J summ rel x y i)
    [(zeroV (mdimS summ), (dcommVecs J.field.p (dN J.dims i) (J.reps.map fun gk => gk.getD i [])).map
      (normVecP J.field.p (dN J.dims i * dN J.dims i)))]).map Prod.fst

/-- The forced shift `x_j - y_j` at the entry `(0, 0)` of a summand. -/
def forcedL (p off f : ℕ) (x y : FVec) : FElt :=
  (List.range f).map fun t => md p (vel x (off + t) + (p - md p (vel y (off + t))))

/-- The step of `trivVec` at summand `j`. -/
def trivStep (p : ℕ) (summ : List SumPres) (rel : List FVec) (x y : FVec) (acc : FVec) (j : ℕ) :
    FVec :=
  if activeS p rel summ j then
    (if (summ.getD j defS).src₁.isSome then acc else
      vecAddP p (mdimS summ) acc (embedVec p (mdimS summ) (offM summ j) (summ.getD j defS).a
        (summ.getD j defS).b (degL (summ.getD j defS))
        (forcedL p (offM summ j) (degL (summ.getD j defS)) x y)))
  else acc

/-- The shifts of the active summands with trivial first basic modules. -/
def trivVec (p : ℕ) (summ : List SumPres) (rel : List FVec) (x y : FVec) : FVec :=
  (List.range summ.length).foldl (trivStep p summ rel x y) (zeroV (mdimS summ))

/-- The step of `combineL` at factor `i`: add every surviving tuple of factor `i`. -/
def combStep (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec)
    (acc : List FVec) (i : ℕ) : List FVec :=
  (acc.flatMap fun u => (factorSearch J summ rel x y i).map (vecAddP J.field.p (mdimS summ) u)).take
    (J.budget * J.budget)

/-- **All combinations** of the tuples of the factors with the forced shifts. -/
def combineL (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec) : List FVec :=
  (List.range J.dims.length).foldl (combStep J summ rel x y) [trivVec J.field.p summ rel x y]

/-- **The scalar-shift tuples** (`family:projected-equation-construction`): the combinations lying in `C`. -/
def shiftAlg (q : QTMTInst × ReprRedOut × FVec × FVec) : List FVec :=
  (combineL q.1 q.2.1.model.summands q.2.1.model.rel q.2.2.1 q.2.2.2).filter
    (FpLA.memSpan q.1.field.p (mdimS q.2.1.model.summands) q.2.1.model.rel)

end GroupIso.W6Cl
