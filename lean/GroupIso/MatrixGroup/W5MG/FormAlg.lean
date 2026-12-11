import GroupIso.MatrixGroup.LC.LinkPolyTime
import GroupIso.MatrixGroup.LC.Defs
import GroupIso.Classical.Alg.CharactersPolyTime

/-!
# The classical type and form: the algorithm

The algorithm of `GroupIso.MatrixGroup.LC.classical_form` (`matrix:local-structural-input-its-construction`). Input: `p` and
the coordinate output `(poly, a, ξ, nat)` of a block; `K = F_p[X]/(poly)`, the natural matrices
`g ∈ nat` over `K`. All equations are linear over `K` in the entries of an unknown `a × a` matrix
and are solved with `FqLA.kernel`.

1. **Quadratic forms** (`qSys`): `X` upper triangular with `Q(g x) = Q(x)` for every listed `g`,
   `Q(x) = xᵀ X x`, i.e. `M = gᵀ X g - X` has `M_{uu} = 0` and `M_{uv} + M_{vu} = 0` (`matrix:local-structural-input-its-construction`: "invariant quadratic forms are found by solving `Q(gx) = Q(x)` for their
   coefficients"). If the first kernel vector has a nondegenerate polar form (`detL`, `symL`), the
   type is `Ω` with this form.
2. **Bilinear forms**: `gᵀ X g = X` (`LCLink.sysL`, dual case, with the transposes). A nonzero
   solution gives the type `Sp`.
3. **Hermitian forms**, for even `[K : F_p]`: `gᵀ J σ(g) = J`, `σ(x) = x^{p^{f/2}}` (`frobE`,
   `sigL`), the Gram matrix convention of `ClassicalFactor.herm`. A nonzero solution `J` is made
   Hermitian by `J + σ(J)ᵀ`, or `θ J + σ(θ J)ᵀ` if the first vanishes (`suPick`); the type is `SU`.
4. Otherwise the type is `SL` (with the zero form).

`formAlg` is the algorithm; `formAlg_polyTime` its polynomial-time certificate.
-/

namespace GroupIso.W5MG

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MatrixGroup GroupIso.MatrixGroup.LC
open GroupIso.MTC.Alg (rd addE mulE entry)
open GroupIso.MatrixGroup.LCLink (transposeL sysL vecToMat subE)
open GroupIso.Classical.Alg (detL symL powE isZeroE)

variable (F : FieldPres)

/-! ### Definitions -/

/-- `1` or `0` as a field element. -/
def oneIf (b : Bool) : FElt := if b then [1] else []

/-- The coefficient of the unknown `X_{wz}` (`c = w a + z`) in the equation `r = u a + v` of the
quadratic system for the matrix `G`: `X_{uv}` for `v < u`; `(Gᵀ X G - X)_{uu}` for `u = v`;
`(Gᵀ X G - X)_{uv} + (Gᵀ X G - X)_{vu}` for `u < v`. -/
def qCoef (a : ℕ) (G : FMat) (r c : ℕ) : FElt :=
  if r % a < r / a then oneIf (c == r)
  else if r / a == r % a then
    subE F (mulE F (entry G (c / a) (r / a)) (entry G (c % a) (r / a))) (oneIf (c == r))
  else subE F (rd F (addE (mulE F (entry G (c / a) (r / a)) (entry G (c % a) (r % a)))
      (mulE F (entry G (c / a) (r % a)) (entry G (c % a) (r / a)))))
    (rd F (addE (oneIf (c == r)) (oneIf (c == r % a * a + r / a))))

/-- The quadratic system over all listed matrices: row `j a² + r` is the equation `r` of `Gs[j]`. -/
def qSys (a : ℕ) (Gs : List FMat) : FMat :=
  (List.range (Gs.length * (a * a))).map fun i => (List.range (a * a)).map fun c =>
    qCoef F a (Gs.getD (i / (a * a)) []) (i % (a * a)) c

/-- `σ(e) = e^{p^{f/2}}`, by `f/2` successive `p`-th powers. -/
def frobE (e : FElt) : FElt := (List.range (F.deg / 2)).foldl (fun acc _ => powE F acc F.p) (rd F e)

/-- The entrywise image `σ(G)` of an `a × a` matrix. -/
def sigL (a : ℕ) (G : FMat) : FMat :=
  (List.range a).map fun i => (List.range a).map fun j => frobE F (entry G i j)

/-- `J + σ(J)ᵀ`. -/
def hermL (a : ℕ) (J : FMat) : FMat :=
  (List.range a).map fun i => (List.range a).map fun j =>
    rd F (addE (entry J i j) (frobE F (entry J j i)))

/-- `θ J`. -/
def thetaL (a : ℕ) (J : FMat) : FMat :=
  (List.range a).map fun i => (List.range a).map fun j => mulE F [0, 1] (entry J i j)

/-- The zero `a × a` matrix in normal form. -/
def zeroL (a : ℕ) : FMat := (List.range a).map fun _ => (List.range a).map fun _ => rd F []

/-- A basis of the invariant upper triangular quadratic forms; the identity matrix is listed first,
so that the triangularity rows are present even for an empty list. -/
def qKer (a : ℕ) (Gs : List FMat) : List FVec :=
  FqLA.kernel F ((MTC.Alg.idMat F a :: Gs).length * (a * a)) (a * a)
    (qSys F a (MTC.Alg.idMat F a :: Gs))

/-- A basis of the invariant bilinear forms: `gᵀ X g = X`. -/
def bKer (a : ℕ) (Gs : List FMat) : List FVec :=
  FqLA.kernel F (Gs.length * (a * a)) (a * a)
    (sysL F a a true (Gs.map (transposeL a a)) (Gs.map (transposeL a a)))

/-- A basis of the invariant sesquilinear forms: `gᵀ J σ(g) = J`. -/
def hKer (a : ℕ) (Gs : List FMat) : List FVec :=
  FqLA.kernel F (Gs.length * (a * a)) (a * a)
    (sysL F a a true (Gs.map fun G => transposeL a a (sigL F a G)) (Gs.map (transposeL a a)))

/-- The Hermitian multiple of `J`: `J + σ(J)ᵀ`, or `θ J + σ(θ J)ᵀ` if the first vanishes. -/
def suPick (a : ℕ) (J : FMat) : FMat :=
  if FqLA.rank F a a (hermL F a J) == 0 then hermL F a (thetaL F a J) else hermL F a J

/-- Steps 2–4: `Sp`, `SU` or `SL`. -/
def restCore (a : ℕ) (Gs : List FMat) : (Bool × Bool) × FMat :=
  if decide (0 < (bKer F a Gs).length) then ((true, false), vecToMat a a ((bKer F a Gs).headD []))
  else if (F.deg % 2 == 0) && (hKer F a Gs).length != 0 then
    ((false, true), suPick F a (vecToMat a a ((hKer F a Gs).headD [])))
  else ((false, false), zeroL F a)

/-- The test of step 1 on a nonempty kernel: the polar form of the first vector is nondegenerate. -/
def omegaTest (a : ℕ) (Gs : List FMat) : Bool :=
  !isZeroE F (detL F a (symL F a (vecToMat a a ((qKer F a Gs).headD []))))

/-- **The type and the form** from the field, the dimension and the natural matrices. -/
def formCore (a : ℕ) (Gs : List FMat) : (Bool × Bool) × FMat :=
  if decide (0 < (qKer F a Gs).length) then
    (if omegaTest F a Gs then ((true, true), vecToMat a a ((qKer F a Gs).headD []))
      else restCore F a Gs)
  else restCore F a Gs

/-- The default coordinate data. -/
abbrev coordDefault : List ℕ × ℕ × FMat × List FMat := ([], 0, [], [])

/-- **The algorithm of `classical_form`**. -/
def formAlg (x : ℕ × CoordOut) : (Bool × Bool) × FMat :=
  formCore ⟨x.1, (x.2.getD coordDefault).1⟩ (x.2.getD coordDefault).2.1
    (x.2.getD coordDefault).2.2.2

end GroupIso.W5MG
