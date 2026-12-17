import GroupIso.MatrixGroup.Components

/-!
# Homogeneous coordinates: the algorithm

The construction of `app:matrix-homogeneous` (proof of `app:matrix-homogeneous`) for
`S = ⟨Sgens⟩ ≤ GL(d, p)` acting homogeneously and semisimply on `W = F_p^d`:

* `X`: an invariant span `⟨S v⟩` of least dimension (`nextSub` over `L = 0`, as in the flag
  search of `thm:group-1`); it is a simple constituent (`app:matrix-homogeneous`);
* `matOn b s`: the matrix of `s` on `X` in the basis `b`, column by column with `FpLA.solve`;
* `interBasis`: the solutions `Y` (an `m × n` matrix) of `A Y = Y B` for listed pairs `(A, B)`,
  by linear equations (`app:matrix-homogeneous`); with `A = B = ρ(s)` they span `End_S(X)`, with
  `A = s`, `B = ρ(s)` they span `Hom_S(X, W)`;
* `selH`: a greedy choice among the maps `X → W` whose images form a direct sum equal to `W`
  (the explicit `W ≅ X^{⊕ m}` of `app:matrix-homogeneous`).
-/

namespace GroupIso.MatrixGroup.Alg

open GroupIso.GroupIsoSec.ModAlg

/-- The matrix of `s` on the span of the basis `b`: column `k` holds the coordinates of `s b_k`. -/
def matOn (p d : ℕ) (b : List FVec) (s : FMat) : FMat :=
  colsToMat b.length ((List.range b.length).map fun k =>
    (FpLA.solve p d b.length (colsMatR d b) (mulVecF p d s (b.getD k []))).getD [])

/-- The coefficient row of `(A Y - Y B)_{kl}` in the unknowns `Y_{uw}`, `t = u n + w`, for an
`m × n` matrix `Y`. -/
def interRow (p m n : ℕ) (A B : FMat) (k l : ℕ) : FVec :=
  (List.range (m * n)).map fun t =>
    [((if t % n == l then FpLA.entry p A k (t / n) else 0) +
      (p - (if t / n == k then FpLA.entry p B (t % n) l else 0) % p)) % max p 1]

/-- The linear system `A Y = Y B` for the listed pairs. -/
def interRows (p m n : ℕ) (pairs : List (FMat × FMat)) : List FVec :=
  pairs.flatMap fun AB => (List.range m).flatMap fun k => (List.range n).map fun l =>
    interRow p m n AB.1 AB.2 k l

/-- A basis of the solutions, as `m n`-vectors. -/
def interBasis (p m n : ℕ) (pairs : List (FMat × FMat)) : List FVec :=
  FpLA.kernel p (interRows p m n pairs).length (m * n) (interRows p m n pairs)

/-- An `m n`-vector as an `m × n` matrix, `Y u w = y (u n + w)`. -/
def vecToMatR (m n : ℕ) (v : FVec) : FMat :=
  (List.range m).map fun u => (List.range n).map fun w => v.getD (u * n + w) []

/-- The `k`-th column of a matrix with `d` rows. -/
def colOfR (d : ℕ) (F : FMat) (k : ℕ) : FVec :=
  (List.range d).map fun i => [velt (F.getD i []) k]

/-- One step of the greedy choice: keep `F` when one of its `n` columns is outside the span of
the columns kept so far. -/
def selHStep (p d n : ℕ) (st : List FMat × List FVec) (F : FMat) : List FMat × List FVec :=
  if (List.range n).all fun k => FpLA.memSpan p d st.2 (colOfR d F k) then st
  else (st.1 ++ [F], st.2 ++ (List.range n).map (colOfR d F))

/-- The greedy choice of maps among `Fs`. -/
def selH (p d n : ℕ) (Fs : List FMat) : List FMat := (Fs.foldl (selHStep p d n) ([], [])).1

/-- The basis of the simple constituent `X`. -/
def homX (p d budget : ℕ) (Sgens : List FMat) : List FVec := nextSub p d budget Sgens []

/-- The matrices of the generators on `X`. -/
def homRho (p d : ℕ) (b : List FVec) (Sgens : List FMat) : List FMat := Sgens.map (matOn p d b)

/-- A spanning set of `End_S(X)`, as matrices in the basis `b`. -/
def homK (p d : ℕ) (b : List FVec) (Sgens : List FMat) : List FMat :=
  (interBasis p b.length b.length ((homRho p d b Sgens).map fun r => (r, r))).map
    (vecToMatR b.length b.length)

/-- A basis of `Hom_S(X, W)`, as `d × n` matrices. -/
def homH (p d : ℕ) (b : List FVec) (Sgens : List FMat) : List FMat :=
  (interBasis p d b.length (Sgens.zip (homRho p d b Sgens))).map (vecToMatR d b.length)

/-- The output from the basis `b` of `X`. -/
def homogOf (p d : ℕ) (b : List FVec) (Sgens : List FMat) : HomogOut :=
  (b, homK p d b Sgens, selH p d b.length (homH p d b Sgens))

/-- **The algorithm of `app:matrix-homogeneous`.** -/
def homogAlg (J : HomogInst) : HomogOut :=
  homogOf J.base.p J.base.d (homX J.base.p J.base.d J.base.budget J.S) J.S

end GroupIso.MatrixGroup.Alg
