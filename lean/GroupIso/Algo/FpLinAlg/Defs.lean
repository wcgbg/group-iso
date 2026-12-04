import GroupIso.Repr.LinAlg
import CslibFrontier.Tactic.PolyTime

/-!
# Linear algebra over `F_p`: the algorithms

Exact linear algebra over the prime field
`F_p`, on the list representation of `Repr/LinAlg.lean` (`prelim:notation`): rank, kernel, solving
linear systems, span membership and bases of spans.

Everything is one procedure, *echelon insertion*. A basis is a list of pairs `(j, b)`: `b` is a
vector with `b[j] = 1`, and `b[j'] = 0` for the pivots `j'` of the earlier pairs. Inserting `v`
reduces it against the basis, in order, and, if the reduction is nonzero within the first `k`
coordinates, appends it, normalized at its first nonzero coordinate. Rows of the augmented matrix
`[col_j(A) | e_j]` reduce to zero in the first `n` coordinates exactly when their second half is a
kernel vector; this gives the kernel and the solver.

Entries are naturals and are read modulo `p`; the decoding is `decFp p`, so the algorithms and
their specifications (in `Spec.lean`) need no well-formedness hypothesis on the input. The
modulus `p`, the dimensions and the entries are unary, as in every instance format of the project,
so arithmetic modulo `p` and the search for inverses are polynomial in the encoded length.

The specifications are in `Spec.lean` and the polynomial-time certificates in `PolyTime.lean`.
-/

namespace GroupIso.FpLA

/-! ### Vectors over `F_p` as lists of naturals -/

/-- `u - c • v`, coordinatewise modulo `p`. -/
def subMul (p c : ℕ) (u v : List ℕ) : List ℕ :=
  List.zipWith (fun a b => (a + (p - c % p) * b) % p) u v

/-- `c • v` modulo `p`. -/
def scale (p c : ℕ) (v : List ℕ) : List ℕ :=
  v.map fun a => c * a % p

/-- An inverse of `a` modulo `p`, by search (`0` if there is none). -/
def inv (p a : ℕ) : ℕ :=
  (List.range p).foldl (fun acc b => if a * b % p = 1 then b else acc) 0

/-- The first index `i < k` with `v[i] ≠ 0`, or `k` if there is none. -/
def pivotIdx (k : ℕ) (v : List ℕ) : ℕ :=
  (List.range k).reverse.foldl (fun acc i => if v.getD i 0 = 0 then acc else i) k

/-! ### Echelon insertion -/

/-- An echelon basis: pairs `(pivot, vector)`. -/
abbrev Basis := List (ℕ × List ℕ)

/-- Reduce `v` against the basis, in order: subtract `v[j] • b` for each pair `(j, b)`. -/
def reduce (p : ℕ) (B : Basis) (v : List ℕ) : List ℕ :=
  B.foldl (fun w b => subMul p (w.getD b.1 0) w b.2) v

/-- One insertion step, with pivots searched among the first `k` coordinates. The state is the
basis and the list of rejected vectors: those whose reduction vanishes on the first `k`
coordinates, recorded with their remaining coordinates (from `k` on). -/
def elimStep (p k : ℕ) (st : Basis × List (List ℕ)) (v : List ℕ) : Basis × List (List ℕ) :=
  let w := reduce p st.1 v
  let j := pivotIdx k w
  if j < k then (st.1 ++ [(j, scale p (inv p (w.getD j 0)) w)], st.2) else (st.1, st.2 ++ [w.drop k])

/-- Echelon insertion of a list of vectors. -/
def elim (p k : ℕ) (vs : List (List ℕ)) : Basis × List (List ℕ) :=
  vs.foldl (elimStep p k) ([], [])

/-! ### Conversion from the list representation -/

/-- The entry `(i, j)` of a matrix, as a natural below `p` (for `p > 0`). -/
def entry (p : ℕ) (A : FMat) (i j : ℕ) : ℕ := ((A.getD i []).getD j []).headD 0 % p

/-- The first `n` coordinates of a vector, as naturals below `p`. -/
def vecN (p n : ℕ) (v : FVec) : List ℕ := (List.range n).map fun i => (v.getD i []).headD 0 % p

/-- A vector of naturals as a vector of field elements over `F_p`. -/
def toFVec (v : List ℕ) : FVec := v.map fun a => [a]

/-- The `j`-th column of an `n × m` matrix, followed by the `j`-th unit vector of length `m`. -/
def augCol (p n m : ℕ) (A : FMat) (j : ℕ) : List ℕ :=
  (List.range n).map (fun i => entry p A i j) ++ (List.range m).map fun i => if i = j then 1 else 0

/-- Echelon insertion of the augmented columns of `A`. -/
def elimCols (p n m : ℕ) (A : FMat) : Basis × List (List ℕ) :=
  elim p n ((List.range m).map (augCol p n m A))

/-! ### The operations -/

/-- The rank of the `n × m` matrix `A`. -/
def rank (p n m : ℕ) (A : FMat) : ℕ := (elimCols p n m A).1.length

/-- A basis of the kernel `{x ∈ F_p^m : A x = 0}` of the `n × m` matrix `A`. -/
def kernel (p n m : ℕ) (A : FMat) : List FVec := (elimCols p n m A).2.map toFVec

/-- A solution `x ∈ F_p^m` of `A x = b`, or `none` if there is none. -/
def solve (p n m : ℕ) (A : FMat) (b : FVec) : Option FVec :=
  let w := reduce p (elimCols p n m A).1 (vecN p n b ++ List.replicate m 0)
  if (w.take n).all (· = 0) then some (toFVec ((w.drop n).map fun a => (p - a) % p)) else none

/-- Whether `w` lies in the span of `vs`, in `F_p^n`. -/
def memSpan (p n : ℕ) (vs : List FVec) (w : FVec) : Bool :=
  (reduce p (elim p n (vs.map (vecN p n))).1 (vecN p n w)).all (· = 0)

/-- A basis of the span of `vs`, in `F_p^n`. -/
def spanBasis (p n : ℕ) (vs : List FVec) : List FVec :=
  (elim p n (vs.map (vecN p n))).1.map fun b => toFVec b.2

end GroupIso.FpLA
