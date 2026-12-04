import GroupIso.ThreeTensor.TTI2.Deep.G1.Coord
import GroupIso.GroupIsoSec.ModuleTransport.ListMat
import GroupIso.Algo.FpLinAlg.Spec

/-!
# The layer comparisons of a split along an invariant subspace: lists

Step G1 of Algorithm `tensor:algorithm` (`tensor:G1`, `tensor:flag-comparison`,
and `tensor:flag-layer-inputs`, `tensor:G1-proof`). For an instance `J` in the form of `tensor:state`
(`Z = V₁ ⊗ V₂ ⊗ V₃`, `P = 0`), an argument `k < 3` and a basis `B` of `V_k` whose first `l`
vectors span an invariant subspace `L` (with inverse `Bi`), the comparison on a layer is
presented in the coordinates of `B` (`Bi` applied to the factor `k` of `Z`), restricted to a box
of coordinates: the indices `off ≤ a < off + mk` of the factor `k` (`off = l`, `mk = dim V_k - l`
for the top layer `V_k/L`; `off = 0`, `mk = l` for the bottom layer `L`).

* `childInst J k off mk B Bi`: the comparison on the layer. It lists six modules: the three new
  arguments (the factor `k` replaced by the block of `Bi ρ_k B` on the box), then the original
  spaces of `J` with their matrices (`oi`: the modules `3, 4, 5` of `J` if it lists six, else its
  arguments), as in `TTI2.CarriesOrig`. Its vectors are the images under `Bi` and the box
  selection (`cvec`); `N` is replaced by a basis of its image.
* `decVec_boxVec`, `decMat_selMatL`: decoding against `W4Deep.selL` and `compF`.
-/

namespace GroupIso.W4Deep

open Matrix GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.GroupIsoSec.ModAlg (matMulF idMatL velt)
open GroupIso.ThreeTensor.TTI (rootShape foldl_mod_cast list_sum_range)

/-! ### Definitions -/

/-- The index of the module of `J` carrying the original space `i`: `3 + i` if `J` lists six
modules, else `i`. -/
def oi (J : QTMTInst) (i : ℕ) : ℕ := if J.dims.length = 6 then 3 + i else i

/-- The dimension of the argument `i` of the layer comparison. -/
def cdim (J : QTMTInst) (k mk i : ℕ) : ℕ := if i = k then mk else J.d i

/-- The offset of the box in the factor `i`. -/
def coff (k off i : ℕ) : ℕ := if i = k then off else 0

/-- The dimensions of the six modules of the layer comparison. -/
def cdims (J : QTMTInst) (k mk : ℕ) : List ℕ :=
  (List.range 6).map fun i => if i < 3 then cdim J k mk i else J.d (oi J (i - 3))

/-- The block of the indices `off ≤ a, b < off + mk` of a matrix. -/
def selMatL (p mk off : ℕ) (C : FMat) : FMat :=
  (List.range mk).map fun a => (List.range mk).map fun b => [FpLA.entry p C (a + off) (b + off)]

/-- The matrix of the module `i` of the layer comparison, from the matrices `r` of a generator
of `J`: the block of `Bi ρ_k B` for `i = k`, the matrices of the other arguments, then those of
the original spaces. -/
def cmat (J : QTMTInst) (k off mk : ℕ) (B Bi : FMat) (r : List FMat) (i : ℕ) : FMat :=
  if i < 3 then
    (if i = k then
      selMatL J.field.p mk off (matMulF J.field.p (J.d k) (matMulF J.field.p (J.d k) Bi (r.getD k []))
        B)
    else r.getD i [])
  else r.getD (oi J (i - 3)) []

/-- The matrices of a generator in the layer comparison. -/
def crep (J : QTMTInst) (k off mk : ℕ) (B Bi : FMat) (r : List FMat) : List FMat :=
  (List.range 6).map (cmat J k off mk B Bi r)

/-- The matrix of the change of coordinates on the factor `i`: `Bi` for `i = k`, else the
identity. -/
def esMat (J : QTMTInst) (k : ℕ) (Bi : FMat) (i : ℕ) : FMat := if i = k then Bi else idMatL (J.d i)

/-- The entry of the change of coordinates of `Z` between the box coordinate `t` and the
coordinate `j` (products of entries of the three factor matrices). -/
def boxEnt (p : ℕ) (n m o : ℕ × ℕ × ℕ) (E : FMat × FMat × FMat) (t j : ℕ) : ℕ :=
  FpLA.entry p E.1 (t / (m.2.1 * m.2.2) + o.1) (j / (n.2.1 * n.2.2)) *
    (FpLA.entry p E.2.1 (t / m.2.2 % m.2.1 + o.2.1) (j / n.2.2 % n.2.1) *
      FpLA.entry p E.2.2 (t % m.2.2 + o.2.2) (j % n.2.2))

/-- The matrix of the change of coordinates of `Z`, restricted to the rows of the box. -/
def boxMat (p : ℕ) (n m o : ℕ × ℕ × ℕ) (E : FMat × FMat × FMat) : FMat :=
  (List.range (m.1 * m.2.1 * m.2.2)).map fun t =>
    (List.range (n.1 * n.2.1 * n.2.2)).map fun j => [boxEnt p n m o E t j]

/-- The box selection of the image of a vector of `Z` under the matrices `E` of the factors. -/
def boxVec (p : ℕ) (n m o : ℕ × ℕ × ℕ) (E : FMat × FMat × FMat) (v : FVec) : FVec :=
  (List.range (m.1 * m.2.1 * m.2.2)).map fun t =>
    [GroupIso.GroupIsoSec.ModAlg.dotRow p (boxMat p n m o E) t v (n.1 * n.2.1 * n.2.2)]

/-- The vectors of the layer comparison: `Bi` applied to the factor `k`, then the box. -/
def cvec (J : QTMTInst) (k off mk : ℕ) (Bi : FMat) (v : FVec) : FVec :=
  boxVec J.field.p (J.d 0, J.d 1, J.d 2) (cdim J k mk 0, cdim J k mk 1, cdim J k mk 2)
    (coff k off 0, coff k off 1, coff k off 2) (esMat J k Bi 0, esMat J k Bi 1, esMat J k Bi 2) v

/-- **The comparison on a layer** of the split of the argument `k` of `J` (`tensor:splitting-argument-along-invariant-subspace`, `tensor:G1-proof`): the same group, generators and translations' indices; the arguments of the box
and the original spaces as modules; `P = 0`; a basis of the image of `N`; the images of the
translations and points. The budget is squared when the original spaces are first listed
(their dimensions are counted again). -/
def childInst (J : QTMTInst) (k off mk : ℕ) (B Bi : FMat) : QTMTInst where
  field := J.field
  m := J.m
  gens := J.gens
  dims := cdims J k mk
  reps := J.reps.map (crep J k off mk B Bi)
  shape := rootShape
  P := []
  N := FpLA.spanBasis J.field.p (cdim J k mk 0 * cdim J k mk 1 * cdim J k mk 2)
    (J.N.map (cvec J k off mk Bi))
  c := J.c.map (cvec J k off mk Bi)
  x := cvec J k off mk Bi J.x
  y := cvec J k off mk Bi J.y
  budget := if J.dims.length = 6 then J.budget else J.budget * J.budget

/-! ### Dimensions -/

section Dims

variable (J : QTMTInst) (k off mk : ℕ) (B Bi : FMat)

@[simp] theorem childInst_field : (childInst J k off mk B Bi).field = J.field := rfl
@[simp] theorem childInst_m : (childInst J k off mk B Bi).m = J.m := rfl
@[simp] theorem childInst_gens : (childInst J k off mk B Bi).gens = J.gens := rfl
@[simp] theorem childInst_shape : (childInst J k off mk B Bi).shape = rootShape := rfl
@[simp] theorem childInst_P : (childInst J k off mk B Bi).P = [] := rfl

theorem childInst_dims_length : (childInst J k off mk B Bi).dims.length = 6 := by
  simp [childInst, cdims]

theorem childInst_d {i : ℕ} (hi : i < 3) : (childInst J k off mk B Bi).d i = cdim J k mk i := by
  simp [childInst, QTMTInst.d, cdims, List.getD_eq_getElem?_getD, hi, show i < 6 by omega]

theorem childInst_d_orig {i : ℕ} (hi : i < 3) :
    (childInst J k off mk B Bi).d (3 + i) = J.d (oi J i) := by
  simp [childInst, QTMTInst.d, cdims, List.getD_eq_getElem?_getD, show 3 + i < 6 by omega]

theorem childInst_d_fun : (childInst J k off mk B Bi).d =
    fun i => if i < 6 then (if i < 3 then cdim J k mk i else J.d (oi J (i - 3))) else 0 := by
  funext i
  by_cases hi : i < 6
  · simp [childInst, QTMTInst.d, cdims, List.getD_eq_getElem?_getD, hi]
  · simp [childInst, QTMTInst.d, cdims, List.getD_eq_getElem?_getD, hi]

theorem childInst_d_eq (i : ℕ) : (childInst J k off mk B Bi).d i =
    if i < 6 then (if i < 3 then cdim J k mk i else J.d (oi J (i - 3))) else 0 := by
  rw [childInst_d_fun]

theorem childInst_D : (childInst J k off mk B Bi).D =
    cdim J k mk 0 * cdim J k mk 1 * cdim J k mk 2 := by
  show shapeDim (childInst J k off mk B Bi).d rootShape = _
  rw [shapeDim_root, childInst_d J k off mk B Bi (by norm_num : 0 < 3),
    childInst_d J k off mk B Bi (by norm_num : 1 < 3), childInst_d J k off mk B Bi (by norm_num : 2 < 3)]

theorem childInst_dims_sum : (childInst J k off mk B Bi).dims.sum =
    cdim J k mk 0 + cdim J k mk 1 + cdim J k mk 2 + (J.d (oi J 0) + J.d (oi J 1) + J.d (oi J 2)) := by
  simp [childInst, cdims, List.range_succ]
  ring

end Dims

/-! ### Decoding -/

section Decode

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

theorem unfl_eG (d : ℕ → ℕ) (c : Tri d) :
    (eG d c : ℕ) / (d 1 * d 2) = c.1 ∧ (eG d c : ℕ) / d 2 % d 1 = c.2.1 ∧
      (eG d c : ℕ) % d 2 = c.2.2 := by
  rw [eG_val]
  have h1 := c.2.1.2
  have h2 := c.2.2.2
  have hd2 : 0 < d 2 := by omega
  have hd1 : 0 < d 1 := by omega
  have e1 : (c.2.2 : ℕ) + d 2 * c.2.1 + d 1 * d 2 * c.1 =
      (c.2.2 : ℕ) + d 2 * (c.2.1 + d 1 * c.1) := by ring
  have e2 : (c.2.2 : ℕ) + d 2 * c.2.1 + d 1 * d 2 * c.1 =
      ((c.2.2 : ℕ) + d 2 * c.2.1) + (d 1 * d 2) * c.1 := by ring
  have hlt : (c.2.2 : ℕ) + d 2 * c.2.1 < d 1 * d 2 := by
    calc (c.2.2 : ℕ) + d 2 * c.2.1 < d 2 + d 2 * c.2.1 := by omega
      _ = d 2 * (c.2.1 + 1) := by ring
      _ ≤ d 2 * d 1 := Nat.mul_le_mul_left _ (by omega)
      _ = d 1 * d 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e2, Nat.add_mul_div_left _ _ (Nat.mul_pos hd1 hd2), Nat.div_eq_of_lt hlt, zero_add]
  · rw [e1, Nat.add_mul_div_left _ _ hd2, Nat.div_eq_of_lt h2, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

/-- **The box selection of the image of a vector, decoded.** -/
theorem decVec_boxVec (n m o : ℕ → ℕ) (h : BoxLe n m o) (Es : ℕ → FMat) (v : FVec) :
    (V[shapeDim m rootShape] boxVec p (n 0, n 1, n 2) (m 0, m 1, m 2) (o 0, o 1, o 2)
        (Es 0, Es 1, Es 2) v) =
      selL h (shapeMat p n (fun i => M[n i] (Es i)) rootShape *ᵥ V[shapeDim n rootShape] v) := by
  funext t
  obtain ⟨b, rfl⟩ := (eG m).surjective t
  rw [selL_apply, mulVec_root]
  have hb : (eG m b : ℕ) < m 0 * m 1 * m 2 := by rw [← shapeDim_root]; exact (eG m b).2
  simp only [decVec, boxVec]
  rw [GroupIso.GroupIsoSec.ModAlg.getD_map_range _ _ _ hb, decFp, List.headD_cons,
    GroupIso.GroupIsoSec.ModAlg.dotRow_cast]
  have hD : n 0 * n 1 * n 2 = shapeDim n rootShape := (shapeDim_root n).symm
  rw [← (finCongr hD.symm).sum_comp, ← (eG n).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcD : ((eG n c : ℕ)) < n 0 * n 1 * n 2 := by rw [← shapeDim_root]; exact (eG n c).2
  simp only [finCongr_apply, Fin.val_cast, boxMat]
  rw [GroupIso.GroupIsoSec.ModAlg.getD_map_range _ _ _ hb,
    GroupIso.GroupIsoSec.ModAlg.getD_map_range _ _ _ hcD, List.headD_cons]
  obtain ⟨u0, u1, u2⟩ := unfl_eG m b
  obtain ⟨w0, w1, w2⟩ := unfl_eG n c
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [boxEnt, Nat.cast_mul, u0, u1, u2, w0, w1, w2,
    GroupIso.GroupIsoSec.ModAlg.entry_cast]
  simp only [GroupIso.GroupIsoSec.ModAlg.decMat_apply, selT, decFp, velt]

/-- The block of a matrix, decoded. -/
theorem decMat_selMatL {n mk off : ℕ} (h : mk + off ≤ n) (C : FMat) :
    (M[mk] selMatL p mk off C) = compF (M[n] C) mk (· + off) := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ext a b
  simp only [GroupIso.GroupIsoSec.ModAlg.decMat_apply, selMatL, compF, Matrix.of_apply]
  rw [GroupIso.GroupIsoSec.ModAlg.velt_mat mk _ a.2 b.2, List.headD_cons,
    GroupIso.GroupIsoSec.ModAlg.entry_cast, mv, dite_eq_left ⟨by omega, by omega⟩]
  rfl

end Decode

end GroupIso.W4Deep
