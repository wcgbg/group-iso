import GroupIso.ThreeTensor.TTI2.Deep.G2.AltData
import GroupIso.ThreeTensor.TTI2.Deep.G2.Tens3
import GroupIso.MatrixGroup.AltDom.ActDefs
import GroupIso.Algo.FpLinAlg.Defs
import GroupIso.ThreeTensor.TTI2.Deep.G2.Defs
import GroupIso.GroupIsoSec.ModuleTransport.SocleAlg

/-!
# Step G2 for an alternating component: the presentation

`tensor:degree-two-exit`. From the output
`(a, m, ·, E, (π_g), (μ_g))` of `app:matrix-alternating-realization` for the image of `H` on
`V_k` (`realK`), with `ε = E : F_p^a ⊗ F_p^m → V_k` in the flattened coordinates
`(ν, κ) ↦ κ + m ν`:

* the catalogue module `R = F_p^a ⊗ F_p^m`, listed after the modules of the call, with the
  generator matrices `perm(π_g) ⊗ μ_g` (`rMatJ`) and the `a` summands `F_p e_ν ⊗ F_p^m`
  (`summL`), permuted by `π` (`catA`);
* the augmented system `[E; Σ]` (`augA`), `Σ` the letter sums (`sumRows`): `P_aug ⊗ F_p^m` is
  the kernel of `Σ`;
* a section `S : V_k → P_aug ⊗ F_p^m` of `ε` (`secCols`: the columns solve `E y = e_i`,
  `Σ y = 0`), and a basis of `(P_aug ⊗ F_p^m) ∩ ker ε` (`kerCols`);
* the map `liftAt`: a matrix applied at the position `k` of a triple tensor product, the other
  factors unchanged (the matrices `S ⊗ 1 ⊗ 1` and `K ⊗ 1 ⊗ 1` up to the position of the factor);
* `altBase I k o`: the presentation: the modules of the call followed by `R`, the ambient module
  `Z' = V_0 ⊗ V_1 ⊗ V_2` with the factor `k` replaced by `R` (`W10DeepG2.presShape`), `P'` the
  image of `K ⊗ 1 ⊗ 1` (the kernel of `q = ε ⊗ 1 ⊗ 1` on `Ũ = (P_aug ⊗ F_p^m) ⊗ V_j ⊗ V_l`),
  `N'` spanned by the lifts `S ⊗ 1 ⊗ 1` of the spanning vectors of `N` and by `P'`, and the
  lifts of the translations, the source and the target.
-/

namespace GroupIso.W11DeepG2

open GroupIso.Deg2 (EvalQTMTInst CataloguePres)
open GroupIso.Deg2.Alg2.FpA (unitV)
open GroupIso.MatrixGroup (AltRealOut)

/-! ### The catalogue module -/

open GroupIso.GroupIsoSec.ModAlg (velt)

/-- The entry `(i, i')` of `perm(σ) ⊗ μ` in the flattened coordinates, for the listed
permutation `l` (`l ν' = σ ν'`) and the listed matrix `M` of `μ`. -/
def rEntry (p m : ℕ) (l : List ℕ) (M : FMat) (i i' : ℕ) : FElt :=
  if l.getD (i' / m) 0 = i / m then [velt (M.getD (i % m) []) (i' % m) % p] else [0]

/-- The matrix `perm(σ) ⊗ μ` on `F_p^a ⊗ F_p^m`. -/
def rMat (p a m : ℕ) (l : List ℕ) (M : FMat) : FMat :=
  (List.range (a * m)).map fun i => (List.range (a * m)).map fun i' => rEntry p m l M i i'

/-- The listed matrix `μ_j` (the identity when it is not listed, as for `HomOnMats`). -/
def muL (o : AltRealOut) (j : ℕ) : FMat :=
  if j < o.2.2.2.2.2.length then o.2.2.2.2.2.getD j [] else GroupIso.W10DeepG2.unitRows o.2.1

/-- The matrix of the generator `j` on the catalogue module. -/
def rMatJ (p : ℕ) (o : AltRealOut) (j : ℕ) : FMat :=
  rMat p o.1 o.2.1 (GroupIso.W4AltDom.fixPerm o.1 (o.2.2.2.2.1.getD j [])) (muL o j)

/-- The summands `F_p e_ν ⊗ F_p^m` of `F_p^a ⊗ F_p^m`. -/
def summL (a m : ℕ) : List (List FVec) :=
  (List.range a).map fun ν => (List.range m).map fun κ => unitV (a * m) (κ + m * ν)

/-- **The catalogue**: the module `R = F_p^a ⊗ F_p^m` with its `a` summands, permuted by the
listed letter permutations of the `g` generators, and no semilinear lines. -/
def catA (o : AltRealOut) (g : ℕ) : CataloguePres :=
  ⟨1, [summL o.1 o.2.1],
    (List.range g).map fun j => [GroupIso.W4AltDom.fixPerm o.1 (o.2.2.2.2.1.getD j [])], []⟩

/-! ### The section and the kernel -/

/-- The letter sums `Σ : F_p^a ⊗ F_p^m → F_p^m`; `P_aug ⊗ F_p^m` is its kernel. -/
def sumRows (a m : ℕ) : FMat :=
  (List.range m).map fun κ => (List.range (a * m)).map fun i => [if i % m = κ then 1 else 0]

/-- The zero vector. -/
def zerosV (n : ℕ) : FVec := List.replicate n [0]

/-- The augmented matrix `[E; Σ]` (the first `dk` rows of `E`, then the letter sums). -/
def augA (dk : ℕ) (o : AltRealOut) : FMat :=
  (List.range dk).map (fun i => o.2.2.2.1.getD i []) ++ sumRows o.1 o.2.1

/-- A solution of `E y = e_i`, `Σ y = 0` (the column `i` of the section `S`). -/
def secCol (p dk : ℕ) (o : AltRealOut) (i : ℕ) : FVec :=
  (GroupIso.FpLA.solve p (dk + o.2.1) (o.1 * o.2.1) (augA dk o) (unitV dk i ++ zerosV o.2.1)).getD
    (zerosV (o.1 * o.2.1))

/-- The columns of the section `S : V_k → P_aug ⊗ F_p^m`. -/
def secCols (p dk : ℕ) (o : AltRealOut) : List FVec := (List.range dk).map (secCol p dk o)

/-- A basis of `(P_aug ⊗ F_p^m) ∩ ker ε`. -/
def kerCols (p dk : ℕ) (o : AltRealOut) : List FVec :=
  GroupIso.FpLA.kernel p (dk + o.2.1) (o.1 * o.2.1) (augA dk o)

/-! ### A matrix at one position of a triple tensor product -/

/-- The new dimensions: `n` with the dimension at the position `k` replaced by `nk`. -/
def dimR (k nk : ℕ) (n : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (if k = 0 then nk else n.1, if k = 1 then nk else n.2.1, if k = 2 then nk else n.2.2)

/-- The index of `(a₀, a₁, a₂)` for the dimensions `n` (as `W4Deep.eG`). -/
def idx3 (n : ℕ × ℕ × ℕ) (a0 a1 a2 : ℕ) : ℕ := a2 + n.2.2 * a1 + n.2.1 * n.2.2 * a0

/-- The sum `Σ_{c < nk} x c` modulo `p`, as a fold. -/
def sumModP (p nk : ℕ) (x : ℕ → ℕ) : ℕ :=
  (List.range nk).foldl (fun acc c => (acc + x c) % max p 1) 0

/-- The coefficient of the coordinate `(c₀, c₁, c₂)` in the coordinate `(a₀, a₁, a₂)` of
`(X at k) v`: the entry `X(a_k, c_k)` times `δ(a_i, c_i)` for `i ≠ k`. -/
def coefN (k : ℕ) (X : List FVec) (a0 a1 a2 c0 c1 c2 : ℕ) : ℕ :=
  (if k = 0 then velt (X.getD c0 []) a0 else if a0 = c0 then 1 else 0) *
    ((if k = 1 then velt (X.getD c1 []) a1 else if a1 = c1 then 1 else 0) *
      (if k = 2 then velt (X.getD c2 []) a2 else if a2 = c2 then 1 else 0))

/-- The entry `t` of `(X at k) v` for the dimensions `n` (new dimensions `dimR k nk n`): the sum
over the coordinates `t'` of `v` of the coefficient times `v(t')`, modulo `p`. -/
def liftEntry (p k nk : ℕ) (n : ℕ × ℕ × ℕ) (X : List FVec) (v : FVec) (t : ℕ) : FElt :=
  [sumModP p (n.1 * (n.2.1 * (n.2.2 * 1)) + 0) fun t' =>
    coefN k X (t / ((dimR k nk n).2.1 * (dimR k nk n).2.2))
      (t / (dimR k nk n).2.2 % (dimR k nk n).2.1) (t % (dimR k nk n).2.2)
      (t' / (n.2.1 * n.2.2)) (t' / n.2.2 % n.2.1) (t' % n.2.2) * velt v t']

/-- **The matrix `X` (listed columns of length `nk`) applied at the position `k`** of a vector of
the triple tensor product with dimensions `n`. -/
def liftAt (p k nk : ℕ) (n : ℕ × ℕ × ℕ) (X : List FVec) (v : FVec) : FVec :=
  (List.range ((dimR k nk n).1 * ((dimR k nk n).2.1 * ((dimR k nk n).2.2 * 1)) + 0)).map
    (liftEntry p k nk n X v)

/-- The unit vectors of `F_p^n`. -/
def unitL (n : ℕ) : List FVec := (List.range n).map (unitV n)

/-! ### The presentation -/

/-- The dimensions of the three arguments. -/
def dims3 (I : QTMTInst) : ℕ × ℕ × ℕ := (I.d 0, I.d 1, I.d 2)

/-- The lift `S ⊗ 1 ⊗ 1` (at the position `k`) of a vector of `Z`. -/
def liftZ (I : QTMTInst) (k : ℕ) (o : AltRealOut) (v : FVec) : FVec :=
  liftAt I.field.p k (o.1 * o.2.1) (dims3 I) (secCols I.field.p (I.d k) o) v

/-- **The spanning vectors of `P'`**: the images of the unit vectors under `K ⊗ 1 ⊗ 1`. -/
def kerZ (I : QTMTInst) (k : ℕ) (o : AltRealOut) : List FVec :=
  let r := (kerCols I.field.p (I.d k) o).length
  let n := dimR k r (dims3 I)
  (unitL (n.1 * (n.2.1 * (n.2.2 * 1)) + 0)).map
    (liftAt I.field.p k (o.1 * o.2.1) n (kerCols I.field.p (I.d k) o))

/-- **The presentation of Step G2 for an alternating argument `k`**, from the output `o` of
`app:matrix-alternating-realization`. -/
def altBase (I : QTMTInst) (k : ℕ) (o : AltRealOut) : QTMTInst where
  field := I.field
  m := I.m
  gens := I.gens
  dims := I.dims ++ [o.1 * o.2.1]
  reps := (List.range I.reps.length).map fun j => I.reps.getD j [] ++ [rMatJ I.field.p o j]
  shape := GroupIso.W10DeepG2.presShape I.dims.length k
  P := kerZ I k o
  N := I.N.map (liftZ I k o) ++ kerZ I k o
  c := I.c.map (liftZ I k o)
  x := liftZ I k o I.x
  y := liftZ I k o I.y
  budget := I.budget * I.budget * I.budget

/-- The presentation as an instance of `quadratic:evaluation-problem`. -/
def altInst (I : QTMTInst) (k : ℕ) (o : AltRealOut) : EvalQTMTInst :=
  ⟨altBase I k o, I.dims.length, catA o I.gens.length⟩

end GroupIso.W11DeepG2
