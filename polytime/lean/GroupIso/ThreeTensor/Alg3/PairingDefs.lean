import GroupIso.ThreeTensor.Alg.PairingInst
import GroupIso.ThreeTensor.Problem
import GroupIso.GroupIsoSec.CohomTransport.Restrict.ArithPolyTime
import GroupIso.MTC.AffineTransporter
import GroupIso.MTC.Alg.Deg1PolyTime

/-!
# Transport modulo pairing insertions: the construction on lists

The coordinate construction of the proof of `cubic:pairing-transport` (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`),
for a `PairingInst` `I` with `d_i = dim X_{i+1}` (`dd dims i`), on lists over `F_p`.

* `basL`: a basis of the space `B_{i+1}` of forms, flattened row-major (`flatL`); `b_i` is its
  length and `X̃_{i+1} = X_{i+1} ⊕ B_{i+1}` has dimension `n_i = d_i + b_i`.
* `codeDL`: the matrix of the generator `δ(s) = (ρ_i(s)⁻ᵀ) ⊕ (M_i(s)⁻ᵀ)` on `X̃_{i+1}` (the
  contragredient of `d_s`), where the column `l` of `M_i(s⁻¹)` holds the coordinates of
  `ρ_j(s)ᵀ β_l ρ_k(s)` in the basis (`congrL`, `coordsL`).
* `phiL`, `rL`: the matrix `[Φ | P]` of the insertion map `φ` next to the spanning vectors of
  `N`; the first `dim S` coordinates of its kernel vectors span `R = φ⁻¹(N)`.
* `codeSL`: the matrix `[[1, r_iᵀ], [0, 1]]` of the shear generator `σ(r)` (the contragredient of
  `s_{-r}`).
* `augL`: the augmented tensor `t̃` of a point of `T` (`cubic:pairing-transport`).
* `buildL`: the instance of `tensor:three-tensor`.
* `atL`: the instance of `prop:affine-transporter-flag` lifting a triple of matrices through
  `θ`: `H` acts on `⊕_i Mat_{d_i}` by left multiplication with `ρ_i`, in column-major
  coordinates, with the flag of the leading columns (each layer has `d_i` coordinates).
* `postL`: the recovery of the answer in `H`.
-/

namespace GroupIso.ThreeTensor.Alg3

open Turing.MultiTapeTM GroupIso.GroupIsoSec.CohomAlg2

/-! ### Positions and dimensions -/

/-- The first of the two other positions of the form position `i` (`B_{i+1}` lives on
`X_{j+1} × X_{k+1}`, `j < k`). -/
def fj (i : ℕ) : ℕ := if i == 0 then 1 else 0

/-- The second of the two other positions of the form position `i`. -/
def fk (i : ℕ) : ℕ := if i == 2 then 1 else 2

/-- `dims[i]`, `0` outside the list. -/
abbrev dd (dims : List ℕ) (i : ℕ) : ℕ := dims.getD i 0

/-! ### Forms -/

/-- An `r × c` matrix flattened row-major (index `x * c + y`), in normal form. -/
def flatL (p r c : ℕ) (β : FMat) : FVec :=
  (List.range (r * c)).map fun k => [md p (elt β (k / c) (k % c))]

/-- The listed forms, flattened. -/
def flatAll (p r c : ℕ) (fs : List FMat) : List FVec := fs.map fun β => flatL p r c β

/-- A basis of the space of forms at position `i`, flattened. -/
def basL (p : ℕ) (dims : List ℕ) (forms : List (List FMat)) (i : ℕ) : List FVec :=
  FpLA.spanBasis p (dd dims (fj i) * dd dims (fk i))
    (flatAll p (dd dims (fj i)) (dd dims (fk i)) (forms.getD i []))

/-- Row `x` of a flattened `r × c` form. -/
def rowL (c x : ℕ) (β : FVec) : FVec := (List.range c).map fun y => β.getD (x * c + y) []

/-- The product `β B` of a flattened `r × c` form and a `c × c` matrix: its column `y` (of length
`r`). -/
def formColL (p r c y : ℕ) (B : FMat) (β : FVec) : FVec :=
  (List.range r).map fun x => [dotP p c (rowL c x β) (colL c y B)]

/-- `Aᵀ β B` for a flattened `r × c` form `β`, `A` of size `r × r` and `B` of size `c × c`,
flattened. -/
def congrL (p r c : ℕ) (A B : FMat) (β : FVec) : FVec :=
  (List.range (r * c)).map fun k =>
    [dotP p r (colL r (k / c) A) (formColL p r c (k % c) B β)]

/-- The `n × |bs|` matrix with the listed vectors as columns. -/
def colsM (n : ℕ) (bs : List FVec) : FMat :=
  (List.range n).map fun k => bs.map fun v => v.getD k []

/-- Coordinates of `w` in the listed vectors (a solution of the linear system, or `[]`). -/
def coordsL (p n : ℕ) (bs : List FVec) (w : FVec) : FVec :=
  (FpLA.solve p n bs.length (colsM n bs) w).getD []

/-- The coordinates of `ρ_jᵀ β_l ρ_k` for every basis form `β_l`, from the matrices `R` of a
generator (`R[i] = ρ_i(s)`). -/
def coordLs (p : ℕ) (dims : List ℕ) (bas : List FVec) (R : List FMat) (i : ℕ) : List FVec :=
  bas.map fun β => coordsL p (dd dims (fj i) * dd dims (fk i)) bas
    (congrL p (dd dims (fj i)) (dd dims (fk i)) (R.getD (fj i) []) (R.getD (fk i) []) β)

/-- The entry `(x, y)` of the code of `δ(s)` at position `i`, from `ρ_i(s)⁻¹` and the
coordinates `co`. -/
def entD (d : ℕ) (inv : FMat) (co : List FVec) (x y : ℕ) : ℕ :=
  if x < d then (if y < d then elt inv y x else 0) else (if y < d then 0 else vel (co.getD (x - d) []) (y - d))

/-- `d + |bs|`. -/
def ndim (d : ℕ) (bs : List FVec) : ℕ := d + bs.length

/-- The matrix of `δ(s)` at position `i` on `X̃_{i+1}`: `ρ_i(s)⁻ᵀ` on `X_{i+1}` and `M_i(s)⁻ᵀ`
on `B_{i+1}`. -/
def codeDL (p : ℕ) (dims : List ℕ) (bas : List FVec) (R : List FMat) (i : ℕ) : FMat :=
  (List.range (ndim (dd dims i) bas)).map fun x =>
    (List.range (ndim (dd dims i) bas)).map fun y =>
      [md p (entD (dd dims i) (matInvP p (dd dims i) (R.getD i [])) (coordLs p dims bas R i)
        x y)]

/-! ### The insertion map and `R` -/

/-- The offset of the block `r_i` (`b_i × d_i`) in the coordinates of `S`. -/
def offR (dims bs : List ℕ) (i : ℕ) : ℕ :=
  if i == 0 then 0 else if i == 1 then dd bs 0 * dd dims 0 else dd bs 0 * dd dims 0 + dd bs 1 * dd dims 1

/-- `dim S = Σ_i b_i d_i`. -/
def dimS (dims bs : List ℕ) : ℕ :=
  dd bs 0 * dd dims 0 + (dd bs 1 * dd dims 1 + dd bs 2 * dd dims 2)

/-- `dim T = d₀ d₁ d₂`. -/
def dimT (dims : List ℕ) : ℕ := dd dims 0 * (dd dims 1 * dd dims 2)

/-- The block of a coordinate of `S`. -/
def blkS (dims bs : List ℕ) (j : ℕ) : ℕ :=
  if j < offR dims bs 1 then 0 else if j < offR dims bs 2 then 1 else 2

/-- The lengths of the three bases. -/
def lens (bas : List (List FVec)) : List ℕ := bas.map fun b => b.length

/-- The first coordinate `a` of the index `k = c + d₂ (b + d₁ a)` of `T`. -/
def tA (dims : List ℕ) (k : ℕ) : ℕ := k / (dd dims 1 * dd dims 2)

/-- The second coordinate `b` of an index of `T`. -/
def tB (dims : List ℕ) (k : ℕ) : ℕ := k / dd dims 2 % dd dims 1

/-- The third coordinate `c` of an index of `T`. -/
def tC (dims : List ℕ) (k : ℕ) : ℕ := k % dd dims 2

/-- The index `c + d₂ (b + d₁ a)` of `T`. -/
def tIdxL (dims : List ℕ) (a b c : ℕ) : ℕ := c + dd dims 2 * (b + dd dims 1 * a)

/-- The value at the coordinate `idx` of the form `l = loc / d` of the basis `β` when the
coordinate `sel` of `T` equals `loc % d`, and `0` otherwise. -/
def phiB (loc d : ℕ) (β : List FVec) (sel idx : ℕ) : ℕ :=
  if sel == loc % d then vel (β.getD (loc / d) []) idx else 0

/-- The entry of `Φ` at row `k` (a coordinate of `T`) and column `j` (a coordinate of `S`): the
coordinate `k` of `φ(E)`, `E` the unit vector `j`; `bas` lists the three bases. -/
def phiEnt (dims : List ℕ) (bas : List (List FVec)) (k j : ℕ) : ℕ :=
  if blkS dims (lens bas) j == 0 then
    phiB (j - offR dims (lens bas) 0) (dd dims 0) (bas.getD 0 []) (tA dims k)
      (tB dims k * dd dims 2 + tC dims k)
  else if blkS dims (lens bas) j == 1 then
    phiB (j - offR dims (lens bas) 1) (dd dims 1) (bas.getD 1 []) (tB dims k)
      (tA dims k * dd dims 2 + tC dims k)
  else
    phiB (j - offR dims (lens bas) 2) (dd dims 2) (bas.getD 2 []) (tC dims k)
      (tA dims k * dd dims 1 + tB dims k)

/-- The number of columns of `[Φ | P]`. -/
def phiCols (dims : List ℕ) (bas : List (List FVec)) (P : List FVec) : ℕ :=
  dimS dims (lens bas) + P.length

/-- The entry `(k, j)` of `[Φ | P]`. -/
def phiCol (dims : List ℕ) (bas : List (List FVec)) (P : List FVec) (k j : ℕ) : ℕ :=
  if j < dimS dims (lens bas) then phiEnt dims bas k j
  else vel (P.getD (j - dimS dims (lens bas)) []) k

/-- The matrix `[Φ | P]`: `Φ` (the insertion map, `dim T × dim S`) next to the listed vectors of
`N` as columns. -/
def phiL (p : ℕ) (dims : List ℕ) (bas : List (List FVec)) (P : List FVec) : FMat :=
  (List.range (dimT dims)).map fun k =>
    (List.range (phiCols dims bas P)).map fun j => [md p (phiCol dims bas P k j)]

/-- The first `n` coordinates of the listed vectors. -/
def takeAll (n : ℕ) (ws : List FVec) : List FVec := ws.map fun w => w.take n

/-- Vectors spanning `R = φ⁻¹(N)`: the first `dim S` coordinates of a basis of the kernel of
`[Φ | P]`. -/
def rL (p : ℕ) (dims : List ℕ) (bas : List (List FVec)) (P : List FVec) : List FVec :=
  takeAll (dimS dims (lens bas)) (FpLA.kernel p (dimT dims) (phiCols dims bas P) (phiL p dims bas P))

/-- The entry `(x, y)` of the code of the shear `σ(r)` at position `i`: `[[1, r_iᵀ], [0, 1]]`,
`r_i[l, x]` the coordinate `offR i + x + d_i l` of `e`. -/
def entS (d o : ℕ) (e : FVec) (x y : ℕ) : ℕ :=
  if x < d then (if y < d then (if x == y then 1 else 0) else vel e (o + x + d * (y - d)))
  else (if y < d then 0 else (if x == y then 1 else 0))

/-- The dimension `n_i = d_i + b_i` of `X̃_{i+1}`. -/
def nsz (dims bs : List ℕ) (i : ℕ) : ℕ := dd dims i + dd bs i

/-- The matrix of the shear `σ(r)` at position `i` on `X̃_{i+1}`. -/
def codeSL (p : ℕ) (dims bs : List ℕ) (e : FVec) (i : ℕ) : FMat :=
  (List.range (nsz dims bs i)).map fun x => (List.range (nsz dims bs i)).map fun y =>
    [md p (entS (dd dims i) (offR dims bs i) e x y)]

/-! ### The augmented tensor -/

/-- The entry `(i, j, k)` of the augmented tensor of the point `t` (in the coordinates of `T`,
index `c + d₂ (b + d₁ a)`). -/
def entA (dims : List ℕ) (bas : List (List FVec)) (t : FVec) (i j k : ℕ) : ℕ :=
  if i < dd dims 0 then
    (if j < dd dims 1 then
      (if k < dd dims 2 then vel t (tIdxL dims i j k)
        else vel ((bas.getD 2 []).getD (k - dd dims 2) []) (i * dd dims 1 + j))
    else (if k < dd dims 2 then vel ((bas.getD 1 []).getD (j - dd dims 1) []) (i * dd dims 2 + k)
      else 0))
  else (if j < dd dims 1 then
      (if k < dd dims 2 then vel ((bas.getD 0 []).getD (i - dd dims 0) []) (j * dd dims 2 + k)
        else 0)
    else 0)

/-- The augmented tensor `t̃` as an `n₀ × n₁ × n₂` array. -/
def augL (p : ℕ) (dims : List ℕ) (bas : List (List FVec)) (t : FVec) : List (List FVec) :=
  (List.range (nsz dims (lens bas) 0)).map fun i =>
    (List.range (nsz dims (lens bas) 1)).map fun j =>
      (List.range (nsz dims (lens bas) 2)).map fun k => [md p (entA dims bas t i j k)]

/-! ### The instance of `tensor:three-tensor` -/

/-- The three bases of the spaces of forms. -/
def basesL (I : PairingInst) : List (List FVec) :=
  (List.range 3).map fun i => basL I.base.field.p I.base.dims I.forms i

/-- The generator triples of `Γ_in`: the matrices of `δ(s)` for the generators `s` of `H`, and of
the shears `σ(r)` for the spanning vectors `r` of `R`. -/
def gensL (I : PairingInst) : List MatTriple :=
  (I.base.reps.map fun R =>
    (codeDL I.base.field.p I.base.dims ((basesL I).getD 0 []) R 0,
      codeDL I.base.field.p I.base.dims ((basesL I).getD 1 []) R 1,
      codeDL I.base.field.p I.base.dims ((basesL I).getD 2 []) R 2)) ++
  (rL I.base.field.p I.base.dims (basesL I) I.base.P).map fun e =>
    (codeSL I.base.field.p I.base.dims (lens (basesL I)) e 0,
      codeSL I.base.field.p I.base.dims (lens (basesL I)) e 1,
      codeSL I.base.field.p I.base.dims (lens (basesL I)) e 2)

/-- **The augmented instance** of `tensor:three-tensor` (`cubic:pairing-transport`). -/
def buildL (I : PairingInst) : TI3CosetInst where
  field := FieldPres.prime I.base.field.p
  n₁ := nsz I.base.dims (lens (basesL I)) 0
  n₂ := nsz I.base.dims (lens (basesL I)) 1
  n₃ := nsz I.base.dims (lens (basesL I)) 2
  T := augL I.base.field.p I.base.dims (basesL I) I.base.x
  T' := augL I.base.field.p I.base.dims (basesL I) I.base.y
  gens := gensL I
  budget := I.base.budget

/-! ### Lifting through `θ` -/

/-- The offset of the block `i` in the coordinates of `⊕_i Mat_{d_i}` (`i ≤ 3`; the offset `3` is
the dimension). -/
def offQ (dims : List ℕ) (i : ℕ) : ℕ :=
  if i == 0 then 0 else if i == 1 then dd dims 0 * dd dims 0
  else if i == 2 then dd dims 0 * dd dims 0 + dd dims 1 * dd dims 1
  else dd dims 0 * dd dims 0 + dd dims 1 * dd dims 1 + dd dims 2 * dd dims 2

/-- The dimension of `⊕_i Mat_{d_i}`. -/
def dimQ (dims : List ℕ) : ℕ := offQ dims 3

/-- The block of a coordinate of `⊕_i Mat_{d_i}`. -/
def blkQ (dims : List ℕ) (q : ℕ) : ℕ :=
  if q < offQ dims 1 then 0 else if q < offQ dims 2 then 1 else 2

/-- The column of a coordinate within its block (column-major: index `x + d_i y`). -/
def colQ (dims : List ℕ) (q : ℕ) : ℕ := (q - offQ dims (blkQ dims q)) / dd dims (blkQ dims q)

/-- The row of a coordinate within its block. -/
def rowQ (dims : List ℕ) (q : ℕ) : ℕ := (q - offQ dims (blkQ dims q)) % dd dims (blkQ dims q)

/-- The entry `(q, q')` of the matrix of left multiplication by `ρ_i(s)` (listed as `R`). -/
def entL (dims : List ℕ) (R : List FMat) (q q' : ℕ) : ℕ :=
  if (blkQ dims q == blkQ dims q') && (colQ dims q == colQ dims q') then
    elt (R.getD (blkQ dims q) []) (rowQ dims q) (rowQ dims q') else 0

/-- The matrix of left multiplication by `(ρ_i(s))_i` on `⊕_i Mat_{d_i}`. -/
def lmatL (p : ℕ) (dims : List ℕ) (R : List FMat) : FMat :=
  (List.range (dimQ dims)).map fun q => (List.range (dimQ dims)).map fun q' =>
    [md p (entL dims R q q')]

/-- The end of the global column `j` (columns of the blocks in order). -/
def endQ (dims : List ℕ) (j : ℕ) : ℕ :=
  if j < dd dims 0 then (j + 1) * dd dims 0
  else if j < dd dims 0 + dd dims 1 then offQ dims 1 + (j - dd dims 0 + 1) * dd dims 1
  else offQ dims 2 + (j - dd dims 0 - dd dims 1 + 1) * dd dims 2

/-- The unit vector `e_s` of length `n`, in normal form. -/
def unitN (p n s : ℕ) : FVec := (List.range n).map fun t => [md p (if t == s then 1 else 0)]

/-- The zero vector of length `n`, in normal form. -/
def zeroN (p n : ℕ) : FVec := unitN p n n

/-- The number of columns `d₀ + d₁ + d₂`. -/
def ncols (dims : List ℕ) : ℕ := dd dims 0 + dd dims 1 + dd dims 2

/-- The flag of the leading columns: `flag[j]` spans the coordinates below `endQ j`. -/
def flagL (p : ℕ) (dims : List ℕ) : List (List FVec) :=
  (List.range (ncols dims)).map fun j =>
    (List.range (endQ dims j)).map fun s => unitN p (dimQ dims) s

/-- The component `i` of a triple. -/
def tripAt (γ : MatTriple) (i : ℕ) : FMat := if i == 0 then γ.1 else if i == 1 then γ.2.1 else γ.2.2

/-- The source point: the transposes of the leading `d_i × d_i` blocks of a triple, in
column-major coordinates. -/
def srcQ (p : ℕ) (dims : List ℕ) (γ : MatTriple) : FVec :=
  (List.range (dimQ dims)).map fun q =>
    [md p (elt (tripAt γ (blkQ dims q)) (colQ dims q) (rowQ dims q))]

/-- The target point: the identity in each block. -/
def tgtQ (p : ℕ) (dims : List ℕ) : FVec :=
  (List.range (dimQ dims)).map fun q => [md p (if colQ dims q == rowQ dims q then 1 else 0)]

/-- **The lifting instance** of `prop:affine-transporter-flag`: `H` acting on `⊕_i Mat_{d_i}` by
left multiplication, from the transposed blocks `γ_iᵀ` to the identity. Its transporter is
`{h ∈ H : ρ_i(h) γ_iᵀ = 1}`, the elements whose contragredient action is `γ`. -/
def atL (I : PairingInst) (γ : MatTriple) : MTC.ATInst where
  field := FieldPres.prime I.base.field.p
  m := I.base.m
  gens := I.base.gens
  D := dimQ I.base.dims
  Lmat := I.base.reps.map fun R => lmatL I.base.field.p I.base.dims R
  c := I.base.gens.map fun _ => zeroN I.base.field.p (dimQ I.base.dims)
  flag := flagL I.base.field.p I.base.dims
  u := srcQ I.base.field.p I.base.dims γ
  v := tgtQ I.base.field.p I.base.dims
  d := dd I.base.dims 0 + dd I.base.dims 1 + dd I.base.dims 2
  budget := I.base.budget

/-- **The recovery of the answer in `H`** (`cubic:pairing-transport`), from a solver `atA` of
`prop:affine-transporter-flag`: the witness triple is lifted through `θ` (the stabilizer of the
lift is `ker θ`), every stabilizer generator triple is lifted, and the generators of `ker θ` are
adjoined. -/
def postL (atA : MTC.ATInst → TransOut) (x : PairingInst × TI3CosetInst.Out) : TransOut :=
  x.2.bind fun wg => (atA (atL x.1 wg.1)).map fun hk =>
    (hk.1, wg.2.map (fun g => ((atA (atL x.1 g)).map Prod.fst).getD []) ++ hk.2)

end GroupIso.ThreeTensor.Alg3

namespace GroupIso.ThreeTensor.Alg3

open Turing.MultiTapeTM GroupIso.GroupIsoSec.CohomAlg2

/-! ### Flat forms of the construction -/

/-- The data read by the construction: `(p, dims, reps, P, x, y, budget, forms)`. -/
abbrev PIn : Type :=
  ℕ × List ℕ × List (List FMat) × List FVec × FVec × FVec × ℕ × List (List FMat)

/-- The data of an instance. -/
def pinOf (I : PairingInst) : PIn :=
  (I.base.field.p, I.base.dims, I.base.reps, I.base.P, I.base.x, I.base.y, I.base.budget, I.forms)

/-- The three bases, from flat data. -/
def basesT (p : ℕ) (dims : List ℕ) (forms : List (List FMat)) : List (List FVec) :=
  (List.range 3).map fun i => basL p dims forms i

/-- The generator triple of `δ(s)` for the matrices `R` of `s`. -/
def tripD (p : ℕ) (dims : List ℕ) (bas : List (List FVec)) (R : List FMat) : MatTriple :=
  (codeDL p dims (bas.getD 0 []) R 0, codeDL p dims (bas.getD 1 []) R 1,
    codeDL p dims (bas.getD 2 []) R 2)

/-- The generator triple of the shear `σ(r)`. -/
def tripS (p : ℕ) (dims bs : List ℕ) (e : FVec) : MatTriple :=
  (codeSL p dims bs e 0, codeSL p dims bs e 1, codeSL p dims bs e 2)

/-- The generator triples, from flat data. -/
def gensT (p : ℕ) (dims : List ℕ) (reps : List (List FMat)) (P : List FVec)
    (bas : List (List FVec)) : List MatTriple :=
  (reps.map fun R => tripD p dims bas R) ++ (rL p dims bas P).map fun e => tripS p dims (lens bas) e

/-- The instance of `tensor:three-tensor` as a tuple. -/
def buildT (z : PIn) : TI3CosetInst.Tuple :=
  ((z.1, [0, 1]), nsz z.2.1 (lens (basesT z.1 z.2.1 z.2.2.2.2.2.2.2)) 0,
    nsz z.2.1 (lens (basesT z.1 z.2.1 z.2.2.2.2.2.2.2)) 1,
    nsz z.2.1 (lens (basesT z.1 z.2.1 z.2.2.2.2.2.2.2)) 2,
    augL z.1 z.2.1 (basesT z.1 z.2.1 z.2.2.2.2.2.2.2) z.2.2.2.2.1,
    augL z.1 z.2.1 (basesT z.1 z.2.1 z.2.2.2.2.2.2.2) z.2.2.2.2.2.1,
    gensT z.1 z.2.1 z.2.2.1 z.2.2.2.1 (basesT z.1 z.2.1 z.2.2.2.2.2.2.2), z.2.2.2.2.2.2.1)

theorem buildL_eq (I : PairingInst) : buildL I = TI3CosetInst.equivTuple.symm (buildT (pinOf I)) :=
  rfl

/-- The data read by the lifting instance: `(p, m, gens, dims, reps, budget)`. -/
abbrev LIn : Type := ℕ × ℕ × List (List ℕ) × List ℕ × List (List FMat) × ℕ

/-- The lifting data of an instance. -/
def linOf (I : PairingInst) : LIn :=
  (I.base.field.p, I.base.m, I.base.gens, I.base.dims, I.base.reps, I.base.budget)

/-- The matrices of left multiplication for the generators. -/
def lmats (p : ℕ) (dims : List ℕ) (reps : List (List FMat)) : List FMat :=
  reps.map fun R => lmatL p dims R

/-- One zero translation per generator. -/
def zeros (p n : ℕ) (gens : List (List ℕ)) : List FVec := gens.map fun _ => zeroN p n

/-- The lifting instance as a tuple. -/
def atT (z : LIn × MatTriple) : MTC.ATInst.Tuple :=
  ((z.1.1, [0, 1]), z.1.2.1, z.1.2.2.1, dimQ z.1.2.2.2.1, lmats z.1.1 z.1.2.2.2.1 z.1.2.2.2.2.1,
    zeros z.1.1 (dimQ z.1.2.2.2.1) z.1.2.2.1, flagL z.1.1 z.1.2.2.2.1, srcQ z.1.1 z.1.2.2.2.1 z.2,
    tgtQ z.1.1 z.1.2.2.2.1, ncols z.1.2.2.2.1, z.1.2.2.2.2.2)

theorem atL_eq (I : PairingInst) (γ : MatTriple) :
    atL I γ = MTC.ATInst.equivTuple.symm (atT (linOf I, γ)) :=
  rfl

end GroupIso.ThreeTensor.Alg3
