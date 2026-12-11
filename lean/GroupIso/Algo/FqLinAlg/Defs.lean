import GroupIso.Algo.FpLinAlg.Defs

/-!
# Linear algebra over `F_q`: the algorithms

Exact linear algebra over the field
`F_q = F_p[X]/(g)` of a presentation `F : FieldPres` (`Repr/LinAlg.lean`, `prelim:notation`): rank,
kernel, solving linear systems, span membership and bases of spans. There is no new elimination:
everything is reduced to linear algebra over `F_p` (`Algo/FpLinAlg/`).

* **Field elements.** A field element is a list of coefficients `e₀, e₁, …` of a polynomial in
  the root `θ` of `g`, of any length, with entries read modulo `p` (this is the decoding
  `FieldPres.dec`). `red` computes its *coordinates*, the reduced form: `f = deg g` naturals below
  `p`, by Horner's rule `r ↦ θ r + c` modulo the monic `g`. Multiplication by `θ ^ k` is a shift
  of the coefficient list by `k` places.
* **Expansion.** A vector over `F_q` of length `n` is an `F_p`-vector of length `n f`, the
  coordinate `k` of entry `i` at position `i f + k` (`expandVec`); `collapse` reads such a vector
  back. The `F_q`-span of `vs` is the `F_p`-span of the `θ ^ k v` (`spanGens`), and `A x = b` over
  `F_q` is the `F_p`-system whose column `j f + k` is the expansion of `θ ^ k` times the column `j`
  of `A` (`expandMat`). So span membership and the solver call their `F_p` counterparts.
* **Bases.** `spanBasis` keeps `vs[i]` when it is not in the `F_q`-span of the later vectors, a test
  by span membership, and returns the kept vectors in reduced form. The kernel is the `F_q`-span of
  the vectors read back from the `F_p`-kernel of the expanded matrix, and `kernel` extracts a basis
  from them. The rank is the size of a basis of the span of the columns.

Inputs are read through `F.dec`, so the algorithms and their specifications (in `Spec.lean`) need
no well-formedness hypothesis on the input; the outputs are reduced. As in every instance format
of the project, `p`, the dimensions and the coefficients are unary. The polynomial-time
certificates are in `PolyTime.lean`.
-/

namespace GroupIso.FqLA

variable (F : FieldPres)

/-! ### Field elements -/

/-- One step of Horner's rule: `r ↦ θ r + c`, reduced modulo the monic polynomial `F.poly`. The
state `r` has `f = F.deg` coordinates; `θ r + c` has the coordinates `c, r₀, …, r_{f-2}` and
the top coordinate `t = r_{f-1}` at `θ ^ f`, which is replaced by `-t` times the lower
coefficients of `F.poly`. -/
def hornerStep (r : List ℕ) (c : ℕ) : List ℕ :=
  (List.range F.deg).map fun k =>
    ((if k = 0 then c else r.getD (k - 1) 0) +
      (F.p - r.getD (F.deg - 1) 0 % F.p) * F.poly.getD k 0) % F.p

/-- The reduced form of a field element: its `F.deg` coordinates in the power basis
`1, θ, …, θ ^ (f - 1)`, naturals below `p`. Horner's rule, from the top coefficient. -/
def red (e : FElt) : FElt :=
  e.reverse.foldl (hornerStep F) (List.replicate F.deg 0)

/-! ### Vectors over `F_q` as vectors over `F_p` -/

/-- The vector `θ ^ k v`: every entry shifted by `k` places. -/
def shiftVec (k : ℕ) (v : FVec) : FVec :=
  v.map fun e => List.replicate k 0 ++ e

/-- The first `n` entries of `v` in reduced form. -/
def normVec (n : ℕ) (v : FVec) : FVec :=
  (List.range n).map fun i => red F (v.getD i [])

/-- The expansion over `F_p` of a vector of length `n` over `F_q`: `n · f` entries, the
coordinate `k` of the entry `i` at position `i · f + k`. -/
def expandVec (n : ℕ) (v : FVec) : FVec :=
  (List.range (n * F.deg)).map fun s => [(red F (v.getD (s / F.deg) [])).getD (s % F.deg) 0]

/-- Read back a vector over `F_p` of length `m · f` as a vector of length `m` over `F_q`. -/
def collapse (m : ℕ) (u : FVec) : FVec :=
  (List.range m).map fun j =>
    (List.range F.deg).map fun k => (u.getD (j * F.deg + k) []).headD 0 % F.p

/-- Generators over `F_p` of the `F_q`-span of `vs`: the expansions of the `θ ^ k v`, `k < f`. -/
def spanGens (n : ℕ) (vs : List FVec) : List FVec :=
  vs.flatMap fun v => (List.range F.deg).map fun k => expandVec F n (shiftVec k v)

/-- The `n f × m f` matrix over `F_p` of the `n × m` matrix `A` over `F_q`: its column `j f + k`
is the expansion of `θ ^ k` times the column `j` of `A`. -/
def expandMat (n m : ℕ) (A : FMat) : FMat :=
  (List.range (n * F.deg)).map fun s => (List.range (m * F.deg)).map fun t =>
    [(red F (List.replicate (t % F.deg) 0 ++ (A.getD (s / F.deg) []).getD (t / F.deg) [])).getD
      (s % F.deg) 0]

/-- The columns of an `n × m` matrix. -/
def cols (n m : ℕ) (A : FMat) : List FVec :=
  (List.range m).map fun j => (List.range n).map fun i => (A.getD i []).getD j []

/-! ### The operations -/

/-- Whether `w` lies in the span of `vs`, in `F_q^n`. -/
def memSpan (n : ℕ) (vs : List FVec) (w : FVec) : Bool :=
  FpLA.memSpan F.p (n * F.deg) (spanGens F n vs) (expandVec F n w)

/-- A basis of the span of `vs`, in `F_q^n`: the vectors `vs[i]` outside the span of the later
ones, in reduced form. -/
def spanBasis (n : ℕ) (vs : List FVec) : List FVec :=
  ((List.range vs.length).filter fun i => !memSpan F n (vs.drop (i + 1)) (vs.getD i [])).map
    fun i => normVec F n (vs.getD i [])

/-- The rank of the `n × m` matrix `A` over `F_q`. -/
def rank (n m : ℕ) (A : FMat) : ℕ := (spanBasis F n (cols n m A)).length

/-- A solution `x ∈ F_q^m` of `A x = b`, or `none` if there is none. -/
def solve (n m : ℕ) (A : FMat) (b : FVec) : Option FVec :=
  (FpLA.solve F.p (n * F.deg) (m * F.deg) (expandMat F n m A) (expandVec F n b)).map (collapse F m)

/-- A basis of the kernel `{x ∈ F_q^m : A x = 0}` of the `n × m` matrix `A`. -/
def kernel (n m : ℕ) (A : FMat) : List FVec :=
  spanBasis F m ((FpLA.kernel F.p (n * F.deg) (m * F.deg) (expandMat F n m A)).map (collapse F m))

end GroupIso.FqLA
