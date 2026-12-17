import GroupIso.MatrixGroup.LC.LinkBlock
import GroupIso.MatrixGroup.Alg.HomogLists
import GroupIso.MTC.Alg.Arith

/-!
# `thm:large-component`, item 4: the algorithm for the diagonal links

`thm:large-component`. For two blocks `s, s'` of a factor `Q_I` in natural coordinates:

1. `blockMat`: the matrix of a listed generator of `Q_I` on the first copy of `X_s`, column by
   column with `FpLA.solve` (`blockMat_spec`); `natMat`: its natural matrix `g` over `K_s`, from
   `g ξ = ξ X`, row by row with `FqLA.solve` (`natMat_spec`); `natsOf` for all generators.
2. `cands`: the elements `θ'` of `K_{s'}` (at most `budget` of them); `sigmaE`, `sigmaM`: the
   field homomorphism `θ ↦ θ'`, by Horner's rule (`dec_sigmaE`, `lift_dec`).
3. `sysL`: the linear equations `G'_j T = T σ(G_j)` (natural) or `G'_j T σ(G_j)ᵀ = T` (dual) for an
   `a' × a` unknown `T` (`sysL_mulVec`); `tryLink`: the first kernel vector, as a matrix.
4. `accept`: `deg K_s = deg K_{s'}`, `θ'` a root of the polynomial of `K_s`, `a = a'` and `T` of
   full rank; `linkSearch`: the first accepted candidate; `linkAlg`: the algorithm.

The decoding lemmas are proved here; the correctness of the search is in `LinkMain.lean`.
-/

namespace GroupIso.MatrixGroup.LCLink

open Matrix GroupIso.MatrixGroup.LC GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg
open GroupIso.MTC.Alg (rd addE scaleE mulE dotE entry colL)

/-! ### Definitions -/

/-- Spanning vectors of the lower subspace `L_s` of the block `s`. -/
def lSpan (o : FlagOut) (s : ℕ) : List FVec :=
  if ((FlagOut.blockIdx o).getD s (0, 0)).1 == 0 then []
  else o.1.getD (((FlagOut.blockIdx o).getD s (0, 0)).1 - 1) []

/-- Column `k` of the matrix of `M` on the first copy `c₀` of `X`: the first `|c₀|` coordinates of a
solution of `[c₀ | L] z = M c₀[k]`. -/
def blockCol (p d : ℕ) (c0 Lsp : List FVec) (M : FMat) (k : ℕ) : FVec :=
  ((FpLA.solve p d (c0 ++ Lsp).length (colsMatR d (c0 ++ Lsp))
    (mulVecF p d M (c0.getD k []))).getD []).take c0.length

/-- The matrix of `M` on the first copy of `X`, over `F_p`. -/
def blockMat (p d : ℕ) (c0 Lsp : List FVec) (M : FMat) : FMat :=
  (List.range c0.length).map fun l => (List.range c0.length).map fun k =>
    (blockCol p d c0 Lsp M k).getD l []

/-- The product `ξ X` of an `a × N` matrix over `K` and an `N × N` matrix over `F_p`. -/
def xiMul (F : FieldPres) (a N : ℕ) (ξ X : FMat) : FMat :=
  (List.range a).map fun r => (List.range N).map fun k => dotE F N (ξ.getD r []) (colL N k X)

/-- The transpose of an `a × N` matrix. -/
def transposeL (a N : ℕ) (ξ : FMat) : FMat :=
  (List.range N).map fun l => (List.range a).map fun r => entry ξ r l

/-- The natural matrix `g` with `g ξ = ξ X`, row by row with `FqLA.solve`. -/
def natMat (F : FieldPres) (a N : ℕ) (ξ X : FMat) : FMat :=
  (List.range a).map fun r =>
    (FqLA.solve F N a (transposeL a N ξ) ((xiMul F a N ξ X).getD r [])).getD []

/-- The data of a block: the polynomial of `K_s`, the natural dimension `a`, the coordinate
matrix `ξ`, the first copy `c₀` of the multiplicity coordinates and spanning vectors of `L_s`. -/
abbrev BlkL : Type := List ℕ × ℕ × FMat × List FVec × List FVec

/-- The data of block `s` read from the local and coordinate outputs. -/
def blkOf (o : FlagOut) (loc : List LocalOut) (coords : List CoordOut) (s : ℕ) : BlkL :=
  (((coords.getD s none).getD ([], 0, [], [])).1, ((coords.getD s none).getD ([], 0, [], [])).2.1,
    ((coords.getD s none).getD ([], 0, [], [])).2.2.1, ((loc.getD s none).getD ([], [])).2.getD 0 [],
    lSpan o s)

/-- The natural matrices at a block of the listed generators. -/
def natsOf (p d : ℕ) (b : BlkL) (gens : List FMat) : List FMat :=
  gens.map fun M => natMat ⟨p, b.1⟩ b.2.1 b.2.2.2.1.length b.2.2.1 (blockMat p d b.2.2.2.1 b.2.2.2.2 M)

/-- The candidates for `θ'`: the coefficient lists of length `f` with entries below `p`, when
there are at most `budget` of them. -/
def cands (p f budget : ℕ) : List FElt := (allVecs p f budget).map fun v => v.map fun e => e.headD 0

/-- The image `Σ_t e_t θ'^t` of the field element `e` under `θ ↦ θ'`, by Horner's rule. -/
def sigmaE (F : FieldPres) (θ' : FElt) (e : FElt) : FElt :=
  e.reverse.foldl (fun r c => rd F (addE (mulE F θ' r) [c])) (rd F [])

/-- The entrywise image of an `a × a` matrix under `θ ↦ θ'`. -/
def sigmaM (F : FieldPres) (θ' : FElt) (a : ℕ) (G : FMat) : FMat :=
  (List.range a).map fun i => (List.range a).map fun j => sigmaE F θ' (entry G i j)

/-- The difference of field elements. -/
def subE (F : FieldPres) (x y : FElt) : FElt := rd F (addE x (scaleE (F.p - 1) y))

/-- The coefficient of the unknown `T_{w z}` (`c = w a + z`) in the equation `(u, v)`
(`r = u a + v`) of `G' T - T H = 0` (natural) or `G' T Hᵀ - T = 0` (dual). -/
def sysCoef (F : FieldPres) (a : ℕ) (dual : Bool) (G' Hm : FMat) (r c : ℕ) : FElt :=
  if dual then
    subE F (mulE F (entry G' (r / a) (c / a)) (entry Hm (r % a) (c % a)))
      (if c / a == r / a && c % a == r % a then [1] else [])
  else
    subE F (if c % a == r % a then entry G' (r / a) (c / a) else [])
      (if c / a == r / a then entry Hm (c % a) (r % a) else [])

/-- The linear system for `T` over all generators: row `j m + r` is the equation `r` of the
generator `j`, `m = a' a`. -/
def sysL (F : FieldPres) (a a' : ℕ) (dual : Bool) (Hs G's : List FMat) : FMat :=
  (List.range (G's.length * (a' * a))).map fun i => (List.range (a' * a)).map fun c =>
    sysCoef F a dual (G's.getD (i / (a' * a)) []) (Hs.getD (i / (a' * a)) []) (i % (a' * a)) c

/-- An `a' a`-vector as an `a' × a` matrix, `T u v = t (u a + v)`. -/
def vecToMat (a' a : ℕ) (t : FVec) : FMat :=
  (List.range a').map fun u => (List.range a).map fun v => t.getD (u * a + v) []

/-- The intertwiner for the candidate `θ'` and the alternative: the first vector of a basis of the
solutions. -/
def tryLink (p : ℕ) (poly' : List ℕ) (a a' : ℕ) (Gs G's : List FMat) (θ' : FElt) (dual : Bool) :
    FMat :=
  vecToMat a' a ((FqLA.kernel ⟨p, poly'⟩ (G's.length * (a' * a)) (a' * a)
    (sysL ⟨p, poly'⟩ a a' dual (Gs.map (sigmaM ⟨p, poly'⟩ θ' a)) G's)).headD [])

/-- All candidate links. -/
def linkCands (p budget : ℕ) (b b' : BlkL) (Gs G's : List FMat) : List LinkData :=
  (cands p (b'.1.length - 1) budget).flatMap fun θ' =>
    [false, true].map fun dual => (θ', dual, tryLink p b'.1 b.2.1 b'.2.1 Gs G's θ' dual)

/-- A field element in normal form is zero. -/
def isZeroE (e : FElt) : Bool := e.all fun c => c == 0

/-- The acceptance test: equal degrees, `θ'` a root of the polynomial of `K_s`, `a = a'`, and `T`
of full rank. -/
def accept (p : ℕ) (b b' : BlkL) (r : LinkData) : Bool :=
  (b.1.length == b'.1.length) && isZeroE (rd ⟨p, b'.1⟩ (sigmaE ⟨p, b'.1⟩ r.1 b.1)) &&
    (b.2.1 == b'.2.1) && (FqLA.rank ⟨p, b'.1⟩ b'.2.1 b.2.1 r.2.2 == b'.2.1)

/-- The first accepted candidate. -/
def linkSearch (p budget : ℕ) (b b' : BlkL) (Gs G's : List FMat) : LinkData :=
  ((linkCands p budget b b' Gs G's).find? (accept p b b')).getD ([], false, [])

/-- **The algorithm of the diagonal links** (`thm:large-component`). -/
def linkAlg (x : (LargeCompInst × List LocalOut × List CoordOut) × FactorOut × ℕ × ℕ) : LinkData :=
  linkSearch x.1.1.base.p x.1.1.base.budget
    (blkOf x.1.1.flag x.1.2.1 x.1.2.2 x.2.2.1) (blkOf x.1.1.flag x.1.2.1 x.1.2.2 x.2.2.2)
    (natsOf x.1.1.base.p x.1.1.base.d (blkOf x.1.1.flag x.1.2.1 x.1.2.2 x.2.2.1) x.2.1.2.1)
    (natsOf x.1.1.base.p x.1.1.base.d (blkOf x.1.1.flag x.1.2.1 x.1.2.2 x.2.2.2) x.2.1.2.1)

end GroupIso.MatrixGroup.LCLink
