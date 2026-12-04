import GroupIso.MTC.Leaves.W8ClOdd.Greedy
import GroupIso.MTC.Leaves.W7.SQTau
import GroupIso.MTC.Alg.Digits
import GroupIso.Algo.FqLinAlg.Defs

/-!
# Isometries of `ε`-Hermitian forms by enumeration: the algorithm

For `GroupIso.W8ClOdd.starq_fixed_odd` (`linear:represented-algebra-outputs`). Over `K = F_p[X]/(poly)`, `p` odd,
with `σ` given by its values `sig[l] = σ(θ^l)`, a form `B` with `B^{σt} = c B` and a target Gram
matrix `G`, all on `K^n`, and a unary budget `N ≥ |K|^n` (`linear:represented-algebra-outputs`: "Each level costs
`|K|^{O(a)}`"):

* `vecsL F n N`: the vectors of `K^n`, numbered by `0, …, N - 1` (`ptL`);
* `sfL`: the form value `σ(u)ᵀ B v`; `okL cols v`: `v` is independent of `cols` and has the
  pairings with `cols` and itself prescribed by `G` (the candidate condition `Cand`);
* `searchL`: starting from the columns `pre`, choose each further column as the first candidate
  in `vecsL` (the indices of the chosen vectors are the state of the loop); `none` when some step
  has no candidate;
* `isoL`: an isometry `P` (`P^{σt} B P = G`) found by the search from no columns, or `none`;
* `gensL`: for each `k < n` and each vector `v`, the isometry of `B` found from the columns
  `e_0, …, e_{k-1}, v`, when `v` is a candidate: transversals of the chain of pointwise
  stabilizers (`linear:represented-algebra-outputs`: "Enumerate its images with the same Gram matrix … The
  resulting representatives and the pointwise stabilizer generate the whole group").

The images of the basis vectors are chosen one at a time instead of a nondegenerate line or a
hyperbolic pair at a time; by Witt's theorem (`ext_snoc`) no choice has to be undone.
-/

namespace GroupIso.W8ClOdd

open GroupIso.MTC.Alg GroupIso.FqLA GroupIso.MTC.Leaves GroupIso.W7MTC

/-- `σ` applied to the entries of a vector of length `n`. -/
def sgV (F : FieldPres) (n : ℕ) (sig : FVec) (v : FVec) : FVec :=
  (List.range n).map fun i => lcElt F.p F.deg (rd F (v.getD i [])) sig

/-- The form value `f(u, v) = σ(u)ᵀ B v`. -/
def sfL (F : FieldPres) (n : ℕ) (sig : FVec) (B : FMat) (u v : FVec) : FElt :=
  dotE F n (sgV F n sig u) (mulVecR F n n B v)

/-- Equality of field elements: `a - b = 0`. -/
def eqE (F : FieldPres) (a b : FElt) : Bool := !nzE F (addE a (scaleE (F.p - 1) b))

/-- The candidate test for the column `k = |cols|`. -/
def okL (F : FieldPres) (n : ℕ) (sig : FVec) (B G : FMat) (cols : List FVec) (v : FVec) : Bool :=
  !memSpan F n cols v &&
    ((List.range cols.length).all fun i =>
      eqE F (sfL F n sig B (cols.getD i []) v) (entry G i cols.length) &&
        eqE F (sfL F n sig B v (cols.getD i [])) (entry G cols.length i)) &&
    eqE F (sfL F n sig B v v) (entry G cols.length cols.length)

/-- The columns: the prefix, then the listed vectors with the given indices. -/
def colsOf (vs pre : List FVec) (idx : List ℕ) : List FVec := pre ++ idx.map fun i => vs.getD i []

/-- The parameters `((p, poly), n, sig, B, G, vs, pre)` of the search. -/
abbrev SPar : Type := (ℕ × List ℕ) × ℕ × FVec × FMat × FMat × List FVec × List FVec

/-- One step of the search: append the index of the first candidate. -/
def stepL (q : SPar) (st : Option (List ℕ)) (_ : ℕ) : Option (List ℕ) :=
  st.elim none fun idx =>
    ((List.range q.2.2.2.2.2.1.length).find? fun i =>
      okL ⟨q.1.1, q.1.2⟩ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
        (colsOf q.2.2.2.2.2.1 q.2.2.2.2.2.2 idx) (q.2.2.2.2.2.1.getD i [])).map
      fun i => idx ++ [i]

/-- The indices chosen by the search. -/
def chosenL (q : SPar) : Option (List ℕ) :=
  (List.range (q.2.1 - q.2.2.2.2.2.2.length)).foldl (stepL q) (some [])

/-- **The column search**: the `n` columns, or `none`. -/
def searchL (q : SPar) : Option (List FVec) := (chosenL q).map (colsOf q.2.2.2.2.2.1 q.2.2.2.2.2.2)

/-- The vectors of `K^n` with the numbers `0, …, N - 1`. -/
def vecsL (F : FieldPres) (n N : ℕ) : List FVec := (List.range N).map (ptL F n)

/-- The `n × n` matrix with the given columns. -/
def matOfCols (n : ℕ) (cols : List FVec) : FMat :=
  (List.range n).map fun r => (List.range n).map fun c => entry cols c r

/-- The unit vectors `e_0, …, e_{k-1}` of length `n`. -/
def unitsL (n k : ℕ) : List FVec := (List.range k).map (unitV n)

/-- **An isometry from `B` to `G`**, or `none`. -/
def isoL (F : FieldPres) (n N : ℕ) (sig : FVec) (B G : FMat) : Option FMat :=
  (searchL ((F.p, F.poly), n, sig, B, G, vecsL F n N, [])).map (matOfCols n)

/-- The isometry of `B` found from the columns `e_0, …, e_{k-1}, v`, if `v` is a candidate. -/
def candL (F : FieldPres) (n : ℕ) (sig : FVec) (B : FMat) (vs : List FVec) (k : ℕ) (v : FVec) :
    Option FMat :=
  if okL F n sig B B (unitsL n k) v then
    (searchL ((F.p, F.poly), n, sig, B, B, vs, unitsL n k ++ [v])).map (matOfCols n)
  else none

/-- **Generators of the isometry group of `B`**: all transversal elements found. -/
def gensL (F : FieldPres) (n N : ℕ) (sig : FVec) (B : FMat) : List FMat :=
  (((List.range n).flatMap fun k => (vecsL F n N).map (candL F n sig B (vecsL F n N) k)).filter
    Option.isSome).map fun o => o.getD []

/-- **The isometry problem**: an isometry from `B` to `G` (or `none`) and generators of the
isometry group of `B`. -/
def formL (F : FieldPres) (n N : ℕ) (sig : FVec) (B G : FMat) : Option FMat × List FMat :=
  (isoL F n N sig B G, gensL F n N sig B)

end GroupIso.W8ClOdd
