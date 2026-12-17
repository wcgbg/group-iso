import GroupIso.GroupIsoSec.CohomTransport.Reduction
import GroupIso.Prelim.QTMT
import GroupIso.Algo.FpLinAlg.Defs
import GroupIso.Repr.CayleyPolyTime

/-!
# Degree one with trivial coefficients: the algorithm

`group:h1-transport` (the paragraph "Degree one" of the proof of `group:h1-transport`). When the
table group `Q` acts trivially on `B = N_B / P_B`, the 1-cocycles are the homomorphisms modulo
`P_B` and the coboundaries are `P_B`-valued, so `H^1(Q, B) = Hom(Q, B) = Hom(V_Q, B)`, with
`V_Q = Q/[Q, Q]Q^p`. The instance becomes one degree-3 quotient tensor module transporter
instance (`def:QTMT-deg3`) on `Z_B ⊗ V_Q^*`, solved by `thm:deg3`.

In coordinates:

* `homEqs`: the linear equations `h(ab) = h(a) + h(b)` on `h ∈ F_p^Q`; their kernel `homBasis`
  is a basis `h_1, …, h_r` of `Hom(Q, F_p) = V_Q^*`.
* `dualElt`: elements `s_1, …, s_r ∈ Q` with `h_i(s_l) = δ_il`. Their images form the basis of
  `V_Q` dual to `h_1, …, h_r`.
* `repV`: the action of `g ∈ Γ` on `V_Q`, whose `l`-th column is `(h_i(β_g s_l))_i`.
* `lam`: the map `f ↦ (f(s_1), …, f(s_r))` from 1-cochains to `Z_B ⊗ F_p^r`, coordinate
  `r a + l` holding coordinate `a` of `f(s_l)`. It is injective on `H^1(Q, B)`.
* `inst`: the degree-3 instance. Its arguments are those of `Z_B` followed by `V_Q`, its tensor
  module is `Z_B ⊗ V_Q^*` (each component of `Z_B` with the factor `V_Q^*` appended), and its
  subspaces are the images of `N, P` under `lam`, enlarged by `P_B ⊗ F_p^r`.

The dimension of `Z_B` is read from the input point `x` (`dimZ`), so that the algorithm does not
compute products of dimensions on invalid inputs.
-/

namespace GroupIso.GroupIsoSec.CohomAlg

open Turing.MultiTapeTM GroupIso.CayleyTable

/-! ### Homomorphisms to `F_p` -/

/-- Row `k = a n + b` of the equations `h(ab) - h(a) - h(b) = 0`, for `h ∈ F_p^n`. -/
def homRow (p : ℕ) (T : CayleyTable) (k : ℕ) : FVec :=
  (List.range T.length).map fun q =>
    [((if T.mulD (k / T.length) (k % T.length) = q then 1 else 0) +
      (p - 1) * (if k / T.length = q then 1 else 0) +
      (p - 1) * (if k % T.length = q then 1 else 0)) % p]

/-- The equations of `Hom(Q, F_p)`, one row for each pair `(a, b)`. -/
def homEqs (p : ℕ) (T : CayleyTable) : FMat :=
  (List.range (T.length * T.length)).map (homRow p T)

/-- A basis `h_1, …, h_r` of `Hom(Q, F_p)`, each listed by its values. -/
def homBasis (p : ℕ) (T : CayleyTable) : List FVec :=
  FpLA.kernel p (T.length * T.length) T.length (homEqs p T)

/-- The value `h_i(q)`, below `p`. -/
def hval (p : ℕ) (hs : List FVec) (i q : ℕ) : ℕ := FpLA.entry p hs i q

/-- The first element `s` of `Q` with `h_i(s) = δ_il`, or `0`. -/
def dualElt (p n : ℕ) (hs : List FVec) (l : ℕ) : ℕ :=
  ((List.range n).filter fun q =>
    (List.range hs.length).all fun i => hval p hs i q == if i = l then 1 else 0).headD 0

/-- The elements `s_1, …, s_r`. -/
def dualElts (p n : ℕ) (hs : List FVec) : List ℕ :=
  (List.range hs.length).map (dualElt p n hs)

/-- The matrix of `g ∈ Γ` on `V_Q`, from the images `βl` of `β_g`: column `l` is
`(h_i(β_g s_l))_i`. -/
def repV (p : ℕ) (hs : List FVec) (ss βl : List ℕ) : FMat :=
  (List.range hs.length).map fun i =>
    (List.range hs.length).map fun l => [hval p hs i (βl.getD (ss.getD l 0) 0)]

/-! ### Cochains to the tensor module -/

/-- The image of a 1-cochain `f` in `Z_B ⊗ F_p^r`: coordinate `r a + l` is coordinate `a` of
`f(s_l)`. -/
def lam (p D r : ℕ) (ss : List ℕ) (f : List FVec) : FVec :=
  (List.range (D * r)).map fun k => [FpLA.entry p f (ss.getD (k % r) 0) (k / r)]

/-- Spanning vectors of `P_B ⊗ F_p^r`: vector `t = r i + l` is `PB[i] ⊗ e_l`. -/
def pbTensor (p D r : ℕ) (PB : List FVec) : List FVec :=
  (List.range (PB.length * r)).map fun t =>
    (List.range (D * r)).map fun k =>
      [if k % r = t % r then FpLA.entry p PB (t / r) (k / r) else 0]

/-- The matrix with index `k` in the list with index `g`. -/
def matAt (L : List (List FMat)) (g k : ℕ) : FMat := (L.getD g []).getD k []

/-- A matrix normalized to a well-formed `d × d` matrix over `F_p`. -/
def normMat (p d : ℕ) (A : FMat) : FMat :=
  (List.range d).map fun i => (List.range d).map fun j => [FpLA.entry p A i j]

/-- The `d × d` identity matrix over `F_p`. -/
def idMat (d : ℕ) : FMat :=
  (List.range d).map fun i => (List.range d).map fun j => [if i = j then 1 else 0]

/-! ### The instance -/

namespace H1Triv

/-- The representations of the degree-3 instance on the generator with index `g`: those of the
arguments of `Z_B`, normalized (the identity when `alphaΓ` lists no row for `g`, as in
`HomOnGens`), then the matrix of `g` on `V_Q`. -/
def repsAt (p : ℕ) (Q : CayleyTable) (dims : List ℕ) (alphaΓ : List (List FMat))
    (βgens : List (List ℕ)) (g : ℕ) : List FMat :=
  (List.range dims.length).map (fun k => if g < alphaΓ.length then
      normMat p (dims.getD k 0) (matAt alphaΓ g k) else idMat (dims.getD k 0)) ++
    [repV p (homBasis p Q) (dualElts p Q.length (homBasis p Q)) (βgens.getD g [])]

/-- The map `lam` of the instance, with `D = dim Z_B` and `r = dim V_Q`. -/
def lamQ (p : ℕ) (Q : CayleyTable) (D : ℕ) (f : List FVec) : FVec :=
  lam p D (homBasis p Q).length (dualElts p Q.length (homBasis p Q)) f

/-- The dimension of `Z_B`, read from the first value of a cochain. -/
def dimZ (x : List FVec) : ℕ := (x.getD 0 []).length

/-- The tensor shape `Z_B ⊗ V_s^*`, in the tuple form of shapes. -/
def appendShapeT (s : ℕ) (Z : List (List (ℕ × Bool × ℕ))) : List (List (ℕ × Bool × ℕ)) :=
  Z.map fun c => c ++ [(s, true, 0)]

/-- The degree-3 instance on `Z_B ⊗ V_Q^*`, as a tuple, from the tuple of the input. The
dimension of `Z_B` is read from the first value of the cochain `x`. -/
def instT (t : CohomTransInst.Tuple) : QTMTInst.Tuple :=
  let p := t.1.1
  let Q := t.1.2.1
  let Γgens := t.1.2.2.2.2.1
  let x := t.2.2.2.2.2.2.2.2.2.2.2.1
  let D := dimZ x
  let r := (homBasis p Q).length
  let pbT := pbTensor p D r t.2.2.2.2.2.2.1
  ((p, [0, 1]), t.1.2.2.2.1, Γgens, t.2.2.1 ++ [r],
    (List.range Γgens.length).map (repsAt p Q t.2.2.1 t.2.2.2.2.1 t.1.2.2.2.2.2),
    appendShapeT t.2.2.1.length t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.1.map (lamQ p Q D) ++ pbT,
    t.2.2.2.2.2.2.2.2.1.map (lamQ p Q D) ++ pbT,
    (List.range Γgens.length).map (fun g => lamQ p Q D (t.2.2.2.2.2.2.2.2.2.2.1.getD g [])),
    lamQ p Q D x, lamQ p Q D t.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2 * Q.length)

/-- The degree-3 instance on `Z_B ⊗ V_Q^*`. -/
def inst (I : CohomTransInst) : QTMTInst :=
  QTMTInst.equivTuple.symm (instT (CohomTransInst.equivTuple I))

end H1Triv

end GroupIso.GroupIsoSec.CohomAlg
