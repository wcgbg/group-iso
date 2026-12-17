import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Bridge
import GroupIso.MatrixGroup.Alg.HomogLists
import GroupIso.GroupIsoSec.ModuleTransport.ListMat
import GroupIso.GroupIsoSec.ModuleTransport.SocleLists

/-!
# The balanced one-pair pattern: the test of the domain and the scalar pairing parameters

The list algorithm of the extraction in the balanced one-pair pattern of `tensor:affine-reduction`
(`tensor:affine-reduction`, with `tensor:balanced-pairing-contractions`, proof of `tensor:balanced-pairing-contractions`), for the unpaired argument `i` (fixed; `j = W9Deep.othJ i`, `l = W9Deep.othL i`):

* `n0L`: the pairing `N₀` (the first listed basis vector of `B_i`, `W17Bal.eta0`, as a
  `d_j × d_l` matrix);
* `kBas`, `kAll`: a basis of the commutant `𝕂 = End_D(V_j)` of the blocks on `V_j` of the listed
  lifts of generators of `D` (`Alg.interBasis`), and all its elements (when
  `p^{dim 𝕂} ≤ budget`);
* `resL`: the residual `T(ξ) - c N₀` of a mark `ξ` and a candidate scalar `c`;
* `goodB`: `3 rank(T(ξ) - c N₀) < d_j` (`W17Bal.Good`);
* `inOm`: every mark has a listed scalar passing the test (the domain `W17Bal.Om`);
* `cL`, `piL`: the first passing scalar of a mark, and the scalar pairing parameter
  `π(T)`, the tensor with slices `c_T(e_k) N₀` (`W17Bal.piT`).

* `decMat_resL`, `vN_decVec`, `decVec_piL`: decodings.

Not a numbered environment.
-/

namespace GroupIso.W17Bal

open Matrix
open GroupIso.W9Deep (othJ othL dG blkJ zDim)
open GroupIso.Deg2.Alg2.FpA (elt dotP colL md vel unitV getD_map_range decFp_singleton cast_md
  cast_dotP md_le)
open GroupIso.GroupIsoSec.ModAlg (allVecs combo)
open GroupIso.W12Cubic (vmat)

/-! ### Indices with explicit dimensions -/

/-- `idx` with the dimensions `d₁`, `d₂`. -/
def idxN (i d1 d2 k r s : ℕ) : ℕ :=
  if i = 0 then s + d2 * r + d1 * d2 * k
  else if i = 1 then s + d2 * k + d1 * d2 * r
  else k + d2 * s + d1 * d2 * r

/-- `kD` with the dimensions `d₁`, `d₂`. -/
def kDN (i d1 d2 z : ℕ) : ℕ :=
  if i = 0 then z / (d1 * d2) else if i = 1 then z / d2 % d1 else z % d2

/-- `rD` with the dimensions `d₁`, `d₂`. -/
def rDN (i d1 d2 z : ℕ) : ℕ := if i = 0 then z / d2 % d1 else z / (d1 * d2)

/-- `sD` with the dimensions `d₁`, `d₂`. -/
def sDN (i d1 d2 z : ℕ) : ℕ := if i = 2 then z / d2 % d1 else z % d2


/-! ### The listed data -/

/-- The entries `t_{idx(k, r, s)}`, `k < dᵢ`, of a listed vector. -/
def colI (i d1 d2 di r s : ℕ) (t : FVec) : FVec :=
  (List.range di).map fun k => [vel t (idxN i d1 d2 k r s)]

/-- The entry `(r, s)` of the residual `T(ξ) - c N`. -/
def resEnt (p i d1 d2 di dj r s : ℕ) (ξ t : FVec) (c N : FMat) : ℕ :=
  md p (dotP p di ξ (colI i d1 d2 di r s t) + (p - dotP p dj (c.getD r []) (colL dj s N)))

/-- **The residual** `T(ξ) - c N` as a `d_j × d_l` list matrix. -/
def resL (p i d1 d2 di dj dl : ℕ) (ξ t : FVec) (c N : FMat) : FMat :=
  (List.range dj).map fun r => (List.range dl).map fun s => [resEnt p i d1 d2 di dj r s ξ t c N]

/-- A listed vector of `V_j ⊗ V_l` (coordinates `a_j d_l + a_l`) as a `d_j × d_l` list matrix. -/
def matV (d1 d2 : ℕ) (η : FVec) : FMat :=
  (List.range d1).map fun a => (List.range d2).map fun b => η.getD (b + d2 * a) []

/-- **The pairing `N₀`** as a list matrix. -/
noncomputable def n0L (C : ℕ) (I : QTMTInst) (i : ℕ) : FMat :=
  matV (I.d (othJ i)) (I.d (othL i)) (eta0 C I i)

/-- The pairs `(y, y)` of the blocks on `V_j` of the listed lifts of generators of `D`. -/
noncomputable def kPairs (C : ℕ) (I : QTMTInst) (i : ℕ) : List (FMat × FMat) :=
  (dG C I).map fun M => (blkJ I (othJ i) M, blkJ I (othJ i) M)

/-- **A basis of the commutant `𝕂`**, as `d_j²`-vectors. -/
noncomputable def kBas (C : ℕ) (I : QTMTInst) (i : ℕ) : List FVec :=
  GroupIso.MatrixGroup.Alg.interBasis I.field.p (I.d (othJ i)) (I.d (othJ i)) (kPairs C I i)

/-- **The elements of `𝕂`** (all of them when `p^{dim 𝕂} ≤ budget`). -/
noncomputable def kAll (C : ℕ) (I : QTMTInst) (i : ℕ) : List FMat :=
  (allVecs I.field.p (kBas C I i).length I.budget).map fun u =>
    GroupIso.MatrixGroup.Alg.vecToMatR (I.d (othJ i)) (I.d (othJ i))
      (combo I.field.p (I.d (othJ i) * I.d (othJ i)) u (kBas C I i))

/-- The residual of the mark `ξ` and the scalar `c` for the tensor `t`. -/
noncomputable def resI (C : ℕ) (I : QTMTInst) (i : ℕ) (ξ t : FVec) (c : FMat) : FMat :=
  resL I.field.p i (I.d 1) (I.d 2) (I.d i) (I.d (othJ i)) (I.d (othL i)) ξ t c (n0L C I i)

/-- **The test of a scalar**: `3 rank(T(ξ) - c N₀) < d_j`. -/
noncomputable def goodB (C : ℕ) (I : QTMTInst) (i : ℕ) (t ξ : FVec) (c : FMat) : Bool :=
  decide (3 * FpLA.rank I.field.p (I.d (othJ i)) (I.d (othL i)) (resI C I i ξ t c) < I.d (othJ i))

/-- **The test of the domain**: every mark has a listed scalar passing the test. -/
noncomputable def inOm (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) : Bool :=
  (allVecs I.field.p (I.d i) I.budget).all fun ξ => (kAll C I i).any fun c => goodB C I i t ξ c

/-- **The scalar of a mark**: the first listed scalar passing the test. -/
noncomputable def cL (C : ℕ) (I : QTMTInst) (i : ℕ) (t ξ : FVec) : FMat :=
  ((kAll C I i).find? (goodB C I i t ξ)).getD []

/-- **The scalar pairing parameter** `π(T)`: the entry `(k, r, s)` is `(c_T(e_k) N₀)_{r s}`. -/
noncomputable def piL (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) : FVec :=
  (List.range (zDim I)).map fun z =>
    [dotP I.field.p (I.d (othJ i))
      ((cL C I i t (unitV (I.d i) (kDN i (I.d 1) (I.d 2) z))).getD (rDN i (I.d 1) (I.d 2) z) [])
      (colL (I.d (othJ i)) (sDN i (I.d 1) (I.d 2) z) (n0L C I i))]

/-! ### Decoding -/

section Dec

variable {p : ℕ} [hp : Fact p.Prime]

theorem dotP_le (p n : ℕ) (r v : FVec) : dotP p n r v ≤ p := by
  unfold dotP
  induction n with
  | zero => simp
  | succ n _ =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact md_le p _

/-- The value at a natural index of a decoded vector. -/
theorem vN_decVec {n z : ℕ} (hz : z < n) (t : FVec) :
    vN (decVec (decFp p) n t) z = (vel t z : ZMod p) := by
  simp only [vN]
  rw [dite_eq_left hz]
  rfl

theorem decMat_matV (d1 d2 : ℕ) (η : FVec) :
    decMat (decFp p) d1 d2 (matV d1 d2 η) = vmat (decVec (decFp p) (d1 * d2) η) := by
  ext a b
  simp only [decMat, matV]
  rw [getD_map_range _ _ a.2, getD_map_range _ _ b.2]
  show _ = decVec (decFp p) (d1 * d2) η (finProdFinEquiv (a, b))
  simp only [decVec, finProdFinEquiv_apply_val]

/-- **The residual decodes to `T(ξ) - c N`.** -/
theorem decMat_resL (d : ℕ → ℕ) {i : ℕ} (hi : i < 3) {n : ℕ} (hn : n = d 0 * d 1 * d 2)
    (ξ t : FVec) (c N : FMat) :
    decMat (decFp p) (d (othJ i)) (d (othL i))
        (resL p i (d 1) (d 2) (d i) (d (othJ i)) (d (othL i)) ξ t c N) =
      con (slcN d i (decVec (decFp p) n t)) (decVec (decFp p) (d i) ξ) -
        decMat (decFp p) (d (othJ i)) (d (othJ i)) c * decMat (decFp p) (d (othJ i)) (d (othL i)) N := by
  ext r s
  simp only [decMat, resL]
  rw [getD_map_range _ _ r.2,
    getD_map_range _ _ s.2, decFp_singleton, resEnt,
    cast_md, Nat.cast_add, Nat.cast_sub (dotP_le _ _ _ _),
    ZMod.natCast_self, zero_sub, cast_dotP,
    cast_dotP, ← sub_eq_add_neg]
  simp only [Matrix.sub_apply, Matrix.mul_apply, con, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    obtain ⟨h1, -, -, -⟩ := idx_spec d hi k.2 r.2 s.2
    simp only [slcN]
    rw [vN_decVec (hn ▸ h1)]
    simp only [vel, colI]
    rw [getD_map_range _ _ k.2]
    rfl
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp only [vel, colL, GroupIso.Deg2.Alg2.FpA.ent]
    rw [getD_map_range _ _ u.2]
    rfl

end Dec

end GroupIso.W17Bal
