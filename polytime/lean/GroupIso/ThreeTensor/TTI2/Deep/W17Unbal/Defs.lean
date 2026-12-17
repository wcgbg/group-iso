import GroupIso.ThreeTensor.TTI2.Deep.W16Pair.Defs
import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Defs
import GroupIso.ThreeTensor.TTI2.Deep.T.T4
import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Pos

/-!
# The unbalanced one-pair pattern: the lists of the algorithm

The list-level algorithm of `tensor:g7-unbalanced-pairing` (`tensor:paired-pair-larger-unpaired-argument`, used at
`tensor:affine-reduction`) at a comparison `I` produced by Step G6 whose pairing pattern is the unbalanced
one-pair pattern (`W16Pair.unbalB`). Its unpaired position is `i = uIdx C I`, its paired
positions are `j = othJ i < l = othL i`, with `X = A_j`, `Y = A_l`, `C = V_i`
(`tensor:paired-pair-larger-unpaired-argument`), and the listed basis `η_1, …, η_n` of the invariant pairings
`B_i = (V_j ⊗ V_l)^D` is `W16Jz.bB C I i`.

* `conM`, `qM`, `penM`: the matrices of `y ↦ T(v, y)`, of `y ↦ (η_k(v, y))_k` and of the pencil
  member `D̃_v = (T(v, -), Q(v, -))` (`tensor:g7-unbalanced-pairing`), for listed `v` and `T`;
* `crk`: **the compressed rank** `rank D̃_v - rank Q(v, -)`: the rank of `T(v, -)` on
  `ker Q(v, -) = im P_{v,w}`, which is the rank of the compressed contraction `D_{v,w}(T)` of
  `tensor:g7-unbalanced-pairing` for every `w` with `Q(v, w) ≠ 0`;
* `hiB C I T`: **the rank test** (`tensor:g7-unbalanced-pairing`): some `v ∈ X` has compressed rank at
  least `dim X / 64` (`p^{dim X} ≤ budget` marks, listed by `allVecs`);
* `wB`, `eL`, `e0B`: the canonical pair `(W, E)` of the pencil space of `T`
  (`tensor:g7-canonical-boundary`; `W ≤ Y`, computed by an algorithm `can` of the
  canonical subspace on the padded square matrices, as in Step T4), vectors spanning `E`, and a
  basis of `E_0 = E ∩ (C ⊕ 0)` (`tensor:g7-unbalanced-pairing`), as `(perp (perp E))` restricted to `C`;
* `lowAlg can fr C g`: **the low-rank case** (`tensor:g7-unbalanced-pairing`): if `W ≠ Y`, the transporter
  coset of `W` (through `W^⊥ ≤ V_l`) by `transport:frames`; if `W = Y` and `E_0 ≠ 0`, the
  transporter coset of `E_0 ≤ C`; if `W = Y` and `E_0 = 0`, the source would lie in `J(Z)`, which
  the failed direct test (i) excludes (emptiness is returned, and the case does not occur);
* `unbalWith algH can fr C`: **the algorithm of the pattern** (`tensor:g7-unbalanced-pairing`): the
  high-rank marked family `algH` when both tensors pass the rank test, emptiness when exactly one
  does, and the low-rank case otherwise.

Not a numbered environment.
-/

namespace GroupIso.W17Unbal

open GroupIso.Deg2 (FramesInst)
open GroupIso.Deg2.Alg (CallSt)
open GroupIso.Deg2.Alg2.FpA (unitV)
open GroupIso.GroupIsoSec.ModAlg (velt allVecs)
open GroupIso.W9Deep (othJ othL)
open GroupIso.W16Jz (bB)
open GroupIso.W16Pair (unbalAt)
open GroupIso.W14G7P (AltOut)
open GroupIso.W15Alt (emptyOut)
open GroupIso.W12T (padM xPerp mvR coreOf subTr)

/-- **The unpaired position** of the unbalanced one-pair pattern. -/
noncomputable def uIdx (C : ℕ) (I : QTMTInst) : ℕ :=
  if unbalAt C I 0 then 0 else if unbalAt C I 1 then 1 else 2

/-- The Kronecker index in `Z = V_0 ⊗ V_1 ⊗ V_2` of the coordinate `(s, r, c)` of
`V_j × V_i × V_l`. -/
def zIdx (d1 d2 i s r c : ℕ) : ℕ := pv i s r c 2 + d2 * pv i s r c 1 + d1 * d2 * pv i s r c 0

/-- The entry `(r, c)` of the contraction `T(v, -)` of listed vectors. -/
def conEnt (p dj d1 d2 i : ℕ) (v T : FVec) (r c : ℕ) : ℕ :=
  (List.range dj).foldl (fun acc s => (acc + velt v s * velt T (zIdx d1 d2 i s r c)) % max p 1) 0

/-- The entry `c` of the pairing functional `η(v, -)` of listed vectors (`η` in the coordinates
`a_j d_l + a_l`). -/
def qEnt (p dj dl : ℕ) (v η : FVec) (c : ℕ) : ℕ :=
  (List.range dj).foldl (fun acc s => (acc + velt v s * velt η (c + dl * s)) % max p 1) 0

/-- The `d_i × d_l` matrix of `y ↦ T(v, y)`. -/
def conM (I : QTMTInst) (i : ℕ) (v T : FVec) : FMat :=
  (List.range (I.d i)).map fun r => (List.range (I.d (othL i))).map fun c =>
    [conEnt I.field.p (I.d (othJ i)) (I.d 1) (I.d 2) i v T r c]

/-- The `n × d_l` matrix of `y ↦ (η_k(v, y))_k`. -/
def qM (I : QTMTInst) (i : ℕ) (ηs : List FVec) (v : FVec) : FMat :=
  ηs.map fun η => (List.range (I.d (othL i))).map fun c =>
    [qEnt I.field.p (I.d (othJ i)) (I.d (othL i)) v η c]

/-- **The matrix of the pencil member `D̃_v`** (`tensor:g7-unbalanced-pairing`). -/
def penM (I : QTMTInst) (i : ℕ) (ηs : List FVec) (v T : FVec) : FMat :=
  conM I i v T ++ qM I i ηs v

/-- **The compressed rank** at the mark `v`: `rank D̃_v - rank Q(v, -)`. -/
noncomputable def crk (C : ℕ) (I : QTMTInst) (T v : FVec) : ℕ :=
  FpLA.rank I.field.p (I.d (uIdx C I) + (bB C I (uIdx C I)).length) (I.d (othL (uIdx C I)))
      (penM I (uIdx C I) (bB C I (uIdx C I)) v T) -
    FpLA.rank I.field.p (bB C I (uIdx C I)).length (I.d (othL (uIdx C I)))
      (qM I (uIdx C I) (bB C I (uIdx C I)) v)

/-- **The rank test of the unbalanced pattern** (`tensor:g7-unbalanced-pairing`): some mark `v ∈ X` has
compressed rank at least `dim X / 64`. -/
noncomputable def hiB (C : ℕ) (I : QTMTInst) (T : FVec) : Bool :=
  (allVecs I.field.p (I.d (othJ (uIdx C I))) I.budget).any fun v =>
    decide (I.d (othJ (uIdx C I)) ≤ 64 * crk C I T v)

/-- The pencil members at the unit vectors of `X`. -/
noncomputable def penMs (C : ℕ) (I : QTMTInst) (T : FVec) : List FMat :=
  (List.range (I.d (othJ (uIdx C I)))).map fun s =>
    penM I (uIdx C I) (bB C I (uIdx C I)) (unitV (I.d (othJ (uIdx C I))) s) T

/-- The number of rows `d_i + n` of the pencil members. -/
noncomputable abbrev nR (C : ℕ) (I : QTMTInst) : ℕ := I.d (uIdx C I) + (bB C I (uIdx C I)).length

/-- The size `d_l + d_i + n` of the padded square matrices. -/
noncomputable abbrev nP (C : ℕ) (I : QTMTInst) : ℕ := I.d (othL (uIdx C I)) + nR C I

/-- **The subspace `W ≤ Y`** of the canonical pair of the pencil of `T`: the first `d_l`
coordinates of the canonical subspace of the padded space, computed by `can`. -/
noncomputable def wB (can : ℕ × ℕ × ℕ × List FMat → List FVec) (C : ℕ) (I : QTMTInst)
    (T : FVec) : List FVec :=
  (can (I.field.p, nP C I, I.budget,
    (penMs C I T).map (padM (nP C I) (nR C I) (I.d (othL (uIdx C I)))))).map
      (List.take (I.d (othL (uIdx C I))))

/-- Vectors spanning **`E = 𝓑_T(W)`**. -/
noncomputable def eL (C : ℕ) (I : QTMTInst) (T : FVec) (W : List FVec) : List FVec :=
  (penMs C I T).flatMap fun M => W.map (mvR I.field.p (nR C I) (I.d (othL (uIdx C I))) M)

/-- A basis of **`E_0 = E ∩ (C ⊕ 0)`**, identified with a subspace of `C = V_i`. -/
noncomputable def e0B (C : ℕ) (I : QTMTInst) (T : FVec) (W : List FVec) : List FVec :=
  xPerp I.field.p (I.d (uIdx C I))
    ((xPerp I.field.p (nR C I) (eL C I T W)).map (List.take (I.d (uIdx C I))))

/-- **The low-rank case** (`tensor:g7-unbalanced-pairing`). -/
noncomputable def lowAlg (can : ℕ × ℕ × ℕ × List FMat → List FVec) (fr : FramesInst → TransOut)
    (C : ℕ) (g : CallSt) : AltOut :=
  if (xPerp g.1.field.p (g.1.d (othL (uIdx C g.1))) (wB can C g.1 g.1.x)).isEmpty then
    (if (e0B C g.1 g.1.x (wB can C g.1 g.1.x)).isEmpty then emptyOut else
      (none, coreOf g.1.m (subTr fr g.1 (uIdx C g.1) (e0B C g.1 g.1.x (wB can C g.1 g.1.x))
        (e0B C g.1 g.1.y (wB can C g.1 g.1.y)))))
  else
    (none, coreOf g.1.m (subTr fr g.1 (othL (uIdx C g.1))
      (xPerp g.1.field.p (g.1.d (othL (uIdx C g.1))) (wB can C g.1 g.1.x))
      (xPerp g.1.field.p (g.1.d (othL (uIdx C g.1))) (wB can C g.1 g.1.y))))

/-- **The algorithm of the unbalanced one-pair pattern** (`tensor:g7-unbalanced-pairing`), from an algorithm
`algH` of the high-rank marked family. -/
noncomputable def unbalWith (algH : CallSt → AltOut) (can : ℕ × ℕ × ℕ × List FMat → List FVec)
    (fr : FramesInst → TransOut) (C : ℕ) (g : CallSt) : AltOut :=
  if hiB C g.1 g.1.x && hiB C g.1 g.1.y then algH g
  else if hiB C g.1 g.1.x || hiB C g.1 g.1.y then emptyOut
  else lowAlg can fr C g

end GroupIso.W17Unbal
