import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupMath
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Spec
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.TupAlg

/-!
# The patterns with at least two pairs: the projected tuple tests as a list algorithm

The tuple tests of the self-dual and mixed general-linear patterns of `tensor:affine-reduction`
(`tensor:affine-reduction`: "For the self-dual and mixed general-linear patterns, use the projected
operators constructed above ... test every tuple of at most three marks for each tensor"), with
the projected algebras of `tensor:projected-pairing-contractions` (`tensor:removing-pairing-terms-from-marked-contractions`) and the
field quotients of `tensor:field-quotient-alternative` (proof of `tensor:field-quotient-alternative`), for a
paired argument pair `(j, l)` with slices along `i` (`j = othJ i`, `l = othL i`). Marks are pairs
`v = (ξ, η)` of listed vectors (the paper's `(x, y)`, `tensor:removing-pairing-terms-from-marked-contractions`).

* `colsM n L`: the `n × |L|` matrix with columns `L`;
* `uGenV`, `xGenV`: generators of `U_v` and `X_v = N₀ W_v` (`W18Paired.Uv`, `W18Paired.Xv`),
  with `W_v` the common kernel of the listed rows of both marks;
* `admP`: the test of admissibility (`W18Paired.Adm`), by rank computations and membership tests
  over the listed elements of `𝕂` (`W17Bal.kAll`);
* `pcol`, `prjL`: the projection `P_v` onto `X_v` along `U_v`, column by column: solve
  `e_s = Σ c_k x_k + Σ c'_k u_k` and keep `Σ c_k x_k`;
* `dOp`: the projected operator `P_v M P_v`, `M = T(ξ) N₀^{-1}` (`W17Bal.opBL`);
* `gensP`, `bP`, `algP`, `passP`: the generators `𝕂 ∪ {P_v, P_v M P_v}` of the algebra of a triple,
  its basis, the instance of `struct:algebra`, and the test of a field factor with annihilator of
  dimension at least `W17Bal.needT` (`W15T23.tstQ`, `Cited.ron90_quotient`);
* `pairsI`, `triplesP`, `tupP`, `tupM`: all triples of listed marks, the existence of a failing
  triple of admissible marks in the orientation `i`, and in some orientation with `B_i ≠ 0`.

Correctness on a call with the setting of `W17Bal.Bridge` and the insertions of
`W18Paired.Bridge`: `spanVecs_uGenV`, `spanVecs_xGenV`, `admP_iff`, `decMat_prjL`, `tAlgP_eq`,
`passP_iff`, `tupP_iff` (`tupP` decides `W18Paired.TFailP`).

Not a numbered environment.
-/

namespace GroupIso.W18Paired

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (commSub)
open GroupIso.W16Pair (pairB)
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.GroupIsoSec.CohomAlg2 (matMulP)
open GroupIso.Deg2.Alg2.FpA (unitV)
open GroupIso.ThreeTensor.Alg2 (envBasis span_envBasis envBasis_wellFormed)
open GroupIso.W17Bal (Ten con slcN kAll n0L kMats opBL needT kAll_mem kAll_complete eta0 Setting
  decMat_matV opBL_mul mem_kSpan_iff kBas QPass)
open GroupIso.MatrixGroup.Alg (vecR)

/-! ### The algorithm -/

/-- **The matrix with columns `L`** (`n` rows). -/
def colsM (n : ℕ) (L : List FVec) : FMat :=
  (List.range n).map fun r => L.map fun v => v.getD r []

/-- **Generators of `U_v = U_ξ + U_η`.** -/
noncomputable def uGenV (C : ℕ) (I : QTMTInst) (i : ℕ) (v : FVec × FVec) : List FVec :=
  uGen C I i v.1 ++ uGen C I i v.2

/-- The rows of both marks, with common kernel `W_v = W_ξ ∩ W_η`. -/
noncomputable def wRowsV (C : ℕ) (I : QTMTInst) (i : ℕ) (v : FVec × FVec) : FMat :=
  wRows C I i v.1 ++ wRows C I i v.2

/-- **Generators of `X_v = N₀ W_v`.** -/
noncomputable def xGenV (C : ℕ) (I : QTMTInst) (i : ℕ) (v : FVec × FVec) : List FVec :=
  (FpLA.kernel I.field.p (wRowsV C I i v).length (I.d (othL i)) (wRowsV C I i v)).map
    (mulVL I.field.p (I.d (othJ i)) (I.d (othL i)) (n0L C I i))

/-- The generators of `X_v` followed by those of `U_v`. -/
noncomputable def xuV (C : ℕ) (I : QTMTInst) (i : ℕ) (v : FVec × FVec) : List FVec :=
  xGenV C I i v ++ uGenV C I i v

/-- **The span of `L` is stable under the listed elements of `𝕂`.** -/
noncomputable def stabL (C : ℕ) (I : QTMTInst) (i : ℕ) (L : List FVec) : Bool :=
  (kAll C I i).all fun c => L.all fun u =>
    FpLA.memSpan I.field.p (I.d (othJ i)) L (mulVL I.field.p (I.d (othJ i)) (I.d (othJ i)) c u)

/-- **The test of admissibility**: `X_v + U_v` is everything, `dim X_v + dim U_v =
dim (X_v + U_v)`, and both are stable under `𝕂`. -/
noncomputable def admP (C : ℕ) (I : QTMTInst) (i : ℕ) (v : FVec × FVec) : Bool :=
  decide (FpLA.rank I.field.p (xuV C I i v).length (I.d (othJ i)) (xuV C I i v) = I.d (othJ i)) &&
    decide (FpLA.rank I.field.p (xGenV C I i v).length (I.d (othJ i)) (xGenV C I i v) +
      FpLA.rank I.field.p (uGenV C I i v).length (I.d (othJ i)) (uGenV C I i v) =
      FpLA.rank I.field.p (xuV C I i v).length (I.d (othJ i)) (xuV C I i v)) &&
    stabL C I i (uGenV C I i v) && stabL C I i (xGenV C I i v)

/-- **The column `s` of `P_v`**: solve `e_s = Σ c_k x_k + Σ c'_k u_k` and keep `Σ c_k x_k`. -/
noncomputable def pcol (C : ℕ) (I : QTMTInst) (i : ℕ) (v : FVec × FVec) (s : ℕ) : FVec :=
  mulVL I.field.p (I.d (othJ i)) (xuV C I i v).length
    (colsM (I.d (othJ i)) (xGenV C I i v ++ (uGenV C I i v).map fun _ => []))
    ((FpLA.solve I.field.p (I.d (othJ i)) (xuV C I i v).length
      (colsM (I.d (othJ i)) (xuV C I i v)) (unitV (I.d (othJ i)) s)).getD [])

/-- **The projection `P_v`** onto `X_v` along `U_v`. -/
noncomputable def prjL (C : ℕ) (I : QTMTInst) (i : ℕ) (v : FVec × FVec) : FMat :=
  colsM (I.d (othJ i)) ((List.range (I.d (othJ i))).map (pcol C I i v))

/-- **The projected operator** `P_v M P_v`, `M = T(ξ) N₀^{-1}`. -/
noncomputable def dOp (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (v : FVec × FVec) : FMat :=
  matMulP I.field.p (I.d (othJ i)) (matMulP I.field.p (I.d (othJ i)) (prjL C I i v)
    (opBL C I i t v.1)) (prjL C I i v)

/-- A triple of marks. -/
abbrev Tri : Type := (FVec × FVec) × (FVec × FVec) × (FVec × FVec)

/-- **The generators of the projected tuple algebra**: the basis of `𝕂`, the three projections
and the three projected operators. -/
noncomputable def gensP (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (S : Tri) : List FMat :=
  kMats C I i ++ [prjL C I i S.1, prjL C I i S.2.1, prjL C I i S.2.2] ++
    [dOp C I i t S.1, dOp C I i t S.2.1, dOp C I i t S.2.2]

/-- **A basis of the projected tuple algebra.** -/
noncomputable def bP (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (S : Tri) : List FMat :=
  envBasis I.field.p (I.d (othJ i)) (gensP C I i t S)

/-- The projected tuple algebra as an instance of `struct:algebra`. -/
noncomputable def algP (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (S : Tri) : AlgInst :=
  ⟨I.field.p, I.d (othJ i), bP C I i t S, I.budget⟩

/-- **The test of a triple of admissible marks**: some field factor of its algebra has an
annihilator of dimension at least `needT`. -/
noncomputable def passP (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (S : Tri) : Bool :=
  GroupIso.W15T23.tstQ (needT C I i) I.field.p (I.d (othJ i)) (bP C I i t S)
    (GroupIso.W15T23.quotA (algP C I i t S))

/-- **A triple passes**: some mark is not admissible, or the algebra passes. -/
noncomputable def tupOK (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (S : Tri) : Bool :=
  !(admP C I i S.1 && admP C I i S.2.1 && admP C I i S.2.2) || passP C I i t S

/-- **All listed marks** `(ξ, η)` of the argument `i`. -/
def pairsI (I : QTMTInst) (i : ℕ) : List (FVec × FVec) :=
  (allVecs I.field.p (I.d i) I.budget).flatMap fun a =>
    (allVecs I.field.p (I.d i) I.budget).map fun b => (a, b)

/-- **All triples of listed marks.** -/
def triplesP (I : QTMTInst) (i : ℕ) : List Tri :=
  (pairsI I i).flatMap fun a => (pairsI I i).flatMap fun b => (pairsI I i).map fun c => (a, b, c)

/-- **Some triple fails the test** in the orientation `i` (`tensor:affine-reduction`). -/
noncomputable def tupP (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) : Bool :=
  (triplesP I i).any fun S => !tupOK C I i t S

/-- **The projected tuple test**: some orientation with `B_i ≠ 0` has a failing triple. -/
noncomputable def tupM (C : ℕ) (I : QTMTInst) (t : FVec) : Bool :=
  (pairB C I 0 && tupP C I 0 t) || (pairB C I 1 && tupP C I 1 t) || (pairB C I 2 && tupP C I 2 t)

/-! ### Lists of columns -/

section Cols

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem decMat_colsM (n m : ℕ) (L : List FVec) (r : Fin n) (c : Fin m) :
    decMat (decFp p) n m (colsM n L) r c = decVec (decFp p) n (L.getD c []) r := by
  simp only [decMat, decVec, colsM]
  rw [GroupIso.Deg2.Alg2.FpA.getD_map_range _ _ r.2]
  congr 1
  by_cases hc : (c : ℕ) < L.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map,
      List.getD_eq_getElem _ _ hc]
  · have h1 : L.length ≤ c := by omega
    rw [List.getD_eq_default _ _
      (by simpa using h1 : (L.map fun v => v.getD (r : ℕ) []).length ≤ c),
      List.getD_eq_default _ _ h1]
    rfl

theorem getD_map_nil (L : List FVec) (c : ℕ) :
    (L.map fun _ => ([] : FVec)).getD c [] = [] := by
  by_cases hc : c < L.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem decVec_nil (n : ℕ) : decVec (decFp p) n ([] : FVec) = 0 := by
  funext r; simp [decVec, decFp]

/-- **The columns of `colsM`**: `colsM n L e_c = L_c`. -/
theorem colsM_mulVec_single (n m : ℕ) (L : List FVec) (c : Fin m) :
    decMat (decFp p) n m (colsM n L) *ᵥ Pi.single c 1 = decVec (decFp p) n (L.getD c []) := by
  funext r
  rw [Matrix.mulVec_single_one]
  exact decMat_colsM n m L r c

/-- If every vector of `L` lies in `S`, so does every combination of the columns of `colsM`. -/
theorem colsM_mulVec_mem (n m : ℕ) {L : List FVec} {S : Submodule (ZMod p) (Fin n → ZMod p)}
    (hL : ∀ v ∈ L, decVec (decFp p) n v ∈ S) (x : Fin m → ZMod p) :
    decMat (decFp p) n m (colsM n L) *ᵥ x ∈ S := by
  rw [← Finset.univ_sum_single x, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [show (Pi.single c (x c) : Fin m → ZMod p) = x c • Pi.single c 1 by
    ext k; simp [Pi.single_apply], Matrix.mulVec_smul, colsM_mulVec_single]
  refine Submodule.smul_mem _ _ ?_
  by_cases hc : (c : ℕ) < L.length
  · rw [List.getD_eq_getElem _ _ hc]; exact hL _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega), decVec_nil]; exact Submodule.zero_mem _

/-- The span of `L` lies in the range of `colsM n L`. -/
theorem spanVecs_le_range_colsM (n : ℕ) (L : List FVec) :
    spanVecs (decFp p) n L ≤
      LinearMap.range (decMat (decFp p) n L.length (colsM n L)).mulVecLin := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hv
  refine ⟨Pi.single ⟨c, hc⟩ 1, ?_⟩
  rw [Matrix.mulVecLin_apply, colsM_mulVec_single, List.getD_eq_getElem _ _ hc]

/-- **Splitting the columns**: `colsM (A ++ B) = colsM (A ++ 0) + colsM (0 ++ B)`. -/
theorem decMat_colsM_append (n m : ℕ) (A B : List FVec) :
    decMat (decFp p) n m (colsM n (A ++ B)) =
      decMat (decFp p) n m (colsM n (A ++ B.map fun _ => [])) +
        decMat (decFp p) n m (colsM n (A.map (fun _ => ([] : FVec)) ++ B)) := by
  ext r c
  rw [Matrix.add_apply, decMat_colsM, decMat_colsM, decMat_colsM]
  by_cases hc : (c : ℕ) < A.length
  · rw [List.getD_append _ _ _ _ hc, List.getD_append _ _ _ _ hc,
      List.getD_append _ _ _ _ (by simpa using hc), getD_map_nil, decVec_nil, Pi.zero_apply, add_zero]
  · have hc' : A.length ≤ c := by omega
    rw [List.getD_append_right _ _ _ _ hc', List.getD_append_right _ _ _ _ hc',
      List.getD_append_right _ _ _ _ (by simpa using hc'), List.length_map, getD_map_nil,
      decVec_nil, Pi.zero_apply, zero_add]

end Cols

/-- **Projections from columns**: if `P e_s ∈ X` and `e_s - P e_s ∈ U` for every unit vector,
`P` is a projection onto `X` along `U`. -/
theorem isProj_of_cols {K : Type*} [Field K] {n : ℕ} {U X : Submodule K (Fin n → K)}
    {P : Matrix (Fin n) (Fin n) K}
    (h : ∀ s, P *ᵥ Pi.single s 1 ∈ X ∧ Pi.single s 1 - P *ᵥ Pi.single s 1 ∈ U) :
    IsProj U X P := by
  intro w
  have hw : w = ∑ s, w s • (Pi.single s 1 : Fin n → K) := by
    funext k; simp [Pi.single_apply]
  rw [hw, Matrix.mulVec_sum]
  refine ⟨Submodule.sum_mem _ fun s _ => ?_, ?_⟩
  · rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ (h s).1
  · rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Matrix.mulVec_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ (h s).2

/-! ### Correctness -/

/-- The decoded mark. -/
noncomputable def dmP (p n : ℕ) (v : FVec × FVec) : MP (ZMod p) n :=
  (decVec (decFp p) n v.1, decVec (decFp p) n v.2)

/-- The decoded triple of marks. -/
noncomputable def dTri (p n : ℕ) (S : Tri) : Fin 3 → MP (ZMod p) n :=
  ![dmP p n S.1, dmP p n S.2.1, dmP p n S.2.2]

section Spec

variable {R : TRoot} {C : ℕ} {g : CallSt} (hg : TInv R g) [hp : Fact g.1.field.p.Prime]
  {i : ℕ} (hi : i < 3)

section Sub

include hg hi

/-- **The listed generators span `U_v`.** -/
theorem spanVecs_uGenV (v : FVec × FVec) :
    spanVecs (decFp g.1.field.p) (g.1.d (othJ i)) (uGenV C g.1 i v) =
      Uv (jSl C g i (othL i)) (dmP g.1.field.p (g.1.d i) v) := by
  rw [uGenV, spanVecs_append, spanVecs_uGen hg hi, spanVecs_uGen hg hi]
  rfl

/-- **`W_v` is the kernel of the rows of both marks.** -/
theorem wv_eq_ker (v : FVec × FVec) :
    Wv (jSl C g i (othJ i)) (dmP g.1.field.p (g.1.d i) v) =
      LinearMap.ker (decMat (decFp g.1.field.p) (wRowsV C g.1 i v).length (g.1.d (othL i))
        (wRowsV C g.1 i v)).mulVecLin := by
  ext w
  rw [Wv, Submodule.mem_inf, dmP, wOf_eq_ker hg hi, wOf_eq_ker hg hi, LinearMap.mem_ker,
    LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVecLin_apply, decMat_mulVec_eq_zero_iff, decMat_mulVec_eq_zero_iff,
    decMat_mulVec_eq_zero_iff, wRowsV]
  simp only [List.mem_append]
  exact ⟨fun ⟨h1, h2⟩ r hr => hr.elim (h1 r) (h2 r), fun h => ⟨fun r hr => h r (Or.inl hr),
    fun r hr => h r (Or.inr hr)⟩⟩

/-- **The listed generators span `X_v = N₀ W_v`.** -/
theorem spanVecs_xGenV (v : FVec × FVec) :
    spanVecs (decFp g.1.field.p) (g.1.d (othJ i)) (xGenV C g.1 i v) =
      Xv (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (dmP g.1.field.p (g.1.d i) v) := by
  rw [xGenV, spanVecs_map_mulVL, FpLA.kernel_span, ← wv_eq_ker hg hi, n0L, decMat_matV]
  rfl

end Sub

variable {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hC : lcC1 ≤ C) (hρ : g.1.RepOK (decFp g.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))

include hg hC hρ hirr hS in
/-- **The stability test decides stability under `𝕂`.** -/
theorem stabL_iff (L : List FVec) :
    stabL C g.1 i L = true ↔ ∀ k ∈ commSub (Dh C g ρ) (ρ (othJ i)),
      ∀ u ∈ spanVecs (decFp g.1.field.p) (g.1.d (othJ i)) L,
        k *ᵥ u ∈ spanVecs (decFp g.1.field.p) (g.1.d (othJ i)) L := by
  rw [stabL, List.all_eq_true]
  simp only [List.all_eq_true, FpLA.memSpan_iff, decVec_mulVL]
  constructor
  · intro h k hk u hu
    obtain ⟨c, hc, rfl⟩ := kAll_complete hg hC hρ hirr hS hk
    refine Submodule.span_induction (p := fun u _ => decMat (decFp g.1.field.p) _ _ c *ᵥ u ∈
      spanVecs (decFp g.1.field.p) (g.1.d (othJ i)) L) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨u', hu', rfl⟩; exact h c hc u' hu'
    · rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx
  · intro h c hc u hu
    exact h _ (kAll_mem hg hC hρ hirr hc) _ (Submodule.subset_span ⟨u, hu, rfl⟩)

include hg hi hC hρ hirr hS in
/-- **The admissibility test decides `W18Paired.Adm`.** -/
theorem admP_iff (v : FVec × FVec) :
    admP C g.1 i v = true ↔ Adm (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmP g.1.field.p (g.1.d i) v) := by
  have hU := spanVecs_uGenV hg hi (C := C) v
  have hX := spanVecs_xGenV hg hi (C := C) v
  have hXU : spanVecs (decFp g.1.field.p) (g.1.d (othJ i)) (xuV C g.1 i v) =
      Xv (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (dmP g.1.field.p (g.1.d i) v) ⊔ Uv (jSl C g i (othL i)) (dmP g.1.field.p (g.1.d i) v) := by
    rw [xuV, spanVecs_append, hX, hU]
  set U := Uv (jSl C g i (othL i)) (dmP g.1.field.p (g.1.d i) v)
  set X := Xv (jSl C g i (othJ i))
    (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
    (dmP g.1.field.p (g.1.d i) v)
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq X U
  have h1 : finrank (ZMod g.1.field.p) ↥(X ⊔ U) = g.1.d (othJ i) ↔ U ⊔ X = ⊤ := by
    rw [sup_comm U X]
    constructor
    · intro h; exact Submodule.eq_top_of_finrank_eq (by rw [h, finrank_fin_fun])
    · intro h; rw [h, finrank_top, finrank_fin_fun]
  have h2 : finrank (ZMod g.1.field.p) X + finrank (ZMod g.1.field.p) U =
      finrank (ZMod g.1.field.p) ↥(X ⊔ U) ↔ U ⊓ X = ⊥ := by
    rw [inf_comm, ← Submodule.finrank_eq_zero]
    omega
  rw [admP, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff,
    decide_eq_true_iff, rank_eq_finrank_spanVecs, rank_eq_finrank_spanVecs,
    rank_eq_finrank_spanVecs, hXU, hX, hU, h1, h2, stabL_iff hg hC hρ hirr hS,
    stabL_iff hg hC hρ hirr hS, hU, hX]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨b, a, c, d⟩, fun ⟨b, a, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

include hg hi in
/-- **The listed projection is `P_v`** for an admissible mark. -/
theorem decMat_prjL (v : FVec × FVec)
    (hv : Adm (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmP g.1.field.p (g.1.d i) v)) :
    decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (prjL C g.1 i v) =
      pv (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (dmP g.1.field.p (g.1.d i) v) := by
  have hU := spanVecs_uGenV hg hi (C := C) v
  have hX := spanVecs_xGenV hg hi (C := C) v
  refine (prj_eq hv.disj hv.sup (isProj_of_cols ?_)).symm
  intro s
  have hcol : decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (prjL C g.1 i v) *ᵥ Pi.single s 1 =
      decVec (decFp g.1.field.p) (g.1.d (othJ i)) (pcol C g.1 i v s) := by
    rw [prjL, colsM_mulVec_single, List.getD_eq_getElem _ _ (by simp),
      List.getElem_map, List.getElem_range]
  -- the system is solvable
  have hsolv : ∃ x : Fin (xuV C g.1 i v).length → ZMod g.1.field.p,
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (xuV C g.1 i v).length (colsM (g.1.d (othJ i)) (xuV C g.1 i v)) *ᵥ x =
        decVec (decFp g.1.field.p) (g.1.d (othJ i)) (unitV (g.1.d (othJ i)) s) := by
    have hmem : decVec (decFp g.1.field.p) (g.1.d (othJ i)) (unitV (g.1.d (othJ i)) s) ∈
        spanVecs (decFp g.1.field.p) (g.1.d (othJ i)) (xuV C g.1 i v) := by
      rw [xuV, spanVecs_append, hX, hU, sup_comm, hv.sup]; trivial
    obtain ⟨x, hx⟩ := spanVecs_le_range_colsM (g.1.d (othJ i)) _ hmem
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ : ∃ x, FpLA.solve g.1.field.p (g.1.d (othJ i)) (xuV C g.1 i v).length (colsM (g.1.d (othJ i)) (xuV C g.1 i v)) (unitV (g.1.d (othJ i)) s) =
      some x := by
    cases hs : FpLA.solve g.1.field.p (g.1.d (othJ i)) (xuV C g.1 i v).length (colsM (g.1.d (othJ i)) (xuV C g.1 i v)) (unitV (g.1.d (othJ i)) s) with
    | none => exact absurd hsolv ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
    | some x => exact ⟨x, rfl⟩
  have hxs := (FpLA.solve_some hx).1
  rw [GroupIso.Deg2.Alg2.FpA.decVec_unitV (g.1.d (othJ i)) s s.2] at hxs
  have hpc : decVec (decFp g.1.field.p) (g.1.d (othJ i)) (pcol C g.1 i v s) =
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (xuV C g.1 i v).length
        (colsM (g.1.d (othJ i)) (xGenV C g.1 i v ++ (uGenV C g.1 i v).map fun _ => [])) *ᵥ
        decVec (decFp g.1.field.p) (xuV C g.1 i v).length x := by
    rw [pcol, decVec_mulVL, hx, Option.getD_some]
  rw [hcol, hpc]
  refine ⟨colsM_mulVec_mem (g.1.d (othJ i)) (xuV C g.1 i v).length (fun w hw => ?_) _, ?_⟩
  · rcases List.mem_append.1 hw with hw | hw
    · rw [← hX]; exact Submodule.subset_span ⟨w, hw, rfl⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hw
      rw [decVec_nil]; exact Submodule.zero_mem _
  · have e : (Pi.single s 1 : Fin (g.1.d (othJ i)) → ZMod g.1.field.p) -
        decMat (decFp g.1.field.p) (g.1.d (othJ i)) (xuV C g.1 i v).length
          (colsM (g.1.d (othJ i)) (xGenV C g.1 i v ++ (uGenV C g.1 i v).map fun _ => [])) *ᵥ
          decVec (decFp g.1.field.p) (xuV C g.1 i v).length x =
        decMat (decFp g.1.field.p) (g.1.d (othJ i)) (xuV C g.1 i v).length
          (colsM (g.1.d (othJ i)) ((xGenV C g.1 i v).map (fun _ => ([] : FVec)) ++ uGenV C g.1 i v)) *ᵥ
          decVec (decFp g.1.field.p) (xuV C g.1 i v).length x := by
      rw [← hxs, xuV, decMat_colsM_append, Matrix.add_mulVec, add_sub_cancel_left]
    rw [e]
    refine colsM_mulVec_mem (g.1.d (othJ i)) (xuV C g.1 i v).length (fun w hw => ?_) _
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hw
      rw [decVec_nil]; exact Submodule.zero_mem _
    · rw [← hU]; exact Submodule.subset_span ⟨w, hw, rfl⟩

include hg hi hC hρ hirr hS in
/-- **The projected tuple algebra is generated by the listed generators.** -/
theorem tAlgP_eq (t : FVec) (S : Tri)
    (hV : AdmV (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dTri g.1.field.p (g.1.d i) S)) :
    tAlgP (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) (dTri g.1.field.p (g.1.d i) S) =
      Algebra.adjoin (ZMod g.1.field.p)
        {x | ∃ G ∈ gensP C g.1 i t S,
          decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) G = x} := by
  have hK := mem_kSpan_iff (i := i) hg hC hρ hirr
  have hO := opBL_mul hg hi hS t
  set N₀ := vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))
  set Adj := Algebra.adjoin (ZMod g.1.field.p)
    {x | ∃ G ∈ gensP C g.1 i t S,
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) G = x}
  have hmem : ∀ G ∈ gensP C g.1 i t S,
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) G ∈ Adj :=
    fun G hG => Algebra.subset_adjoin ⟨G, hG, rfl⟩
  -- the generators of a single mark of the triple
  have hmark : ∀ v : FVec × FVec, dmP g.1.field.p (g.1.d i) v ∈ Set.range (dTri g.1.field.p
      (g.1.d i) S) → prjL C g.1 i v ∈ gensP C g.1 i t S → dOp C g.1 i t v ∈ gensP C g.1 i t S →
      Adm (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀
        (dmP g.1.field.p (g.1.d i) v) →
      pv (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀ (dmP g.1.field.p (g.1.d i) v) ∈ Adj ∧
      ∀ X, X * N₀ = con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
          (dmP g.1.field.p (g.1.d i) v).1 →
        pv (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀ (dmP g.1.field.p (g.1.d i) v) * X *
          pv (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀ (dmP g.1.field.p (g.1.d i) v) ∈ Adj := by
    intro v _ hp hd hv
    refine ⟨?_, fun X hX => ?_⟩
    · rw [← decMat_prjL hg hi v hv]; exact hmem _ hp
    · have e : X = decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
          (opBL C g.1 i t v.1) := op_cancel hS (hX.trans (hO v.1).symm)
      have := hmem _ hd
      rwa [dOp, GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP,
        GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP, decMat_prjL hg hi v hv, ← e] at this
  have hgen : ∀ k : Fin 3, ∃ v : FVec × FVec, dTri g.1.field.p (g.1.d i) S k =
      dmP g.1.field.p (g.1.d i) v ∧ prjL C g.1 i v ∈ gensP C g.1 i t S ∧
      dOp C g.1 i t v ∈ gensP C g.1 i t S := by
    intro k
    fin_cases k
    · exact ⟨S.1, rfl, by simp [gensP], by simp [gensP]⟩
    · exact ⟨S.2.1, rfl, by simp [gensP], by simp [gensP]⟩
    · exact ⟨S.2.2, rfl, by simp [gensP], by simp [gensP]⟩
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨k, rfl⟩ | ⟨k, X, hX, rfl⟩)
    · have hm : vecR x ∈ spanVecs (decFp g.1.field.p) _ (kBas C g.1 i) :=
        (hK _).2 (by rw [GroupIso.MatrixGroup.Alg.unvecR_vecR]; exact hx)
      have hle : (spanVecs (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othJ i))
          (kBas C g.1 i)).map
          (GroupIso.MatrixGroup.Alg.unvecRLin (ZMod g.1.field.p) (g.1.d (othJ i))
            (g.1.d (othJ i))).toLinearMap ≤ Subalgebra.toSubmodule Adj := by
        rw [spanVecs, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact Algebra.subset_adjoin ⟨GroupIso.MatrixGroup.Alg.vecToMatR (g.1.d (othJ i))
          (g.1.d (othJ i)) v, List.mem_append_left _ (List.mem_append_left _
            (List.mem_map_of_mem hv)), GroupIso.MatrixGroup.Alg.vecToMatR_dec _ _ v⟩
      have := hle ⟨vecR x, hm, rfl⟩
      rwa [show (GroupIso.MatrixGroup.Alg.unvecRLin (ZMod g.1.field.p) (g.1.d (othJ i))
        (g.1.d (othJ i))).toLinearMap (vecR x) = x from
          GroupIso.MatrixGroup.Alg.unvecR_vecR x] at this
    · obtain ⟨v, ev, hp, hd⟩ := hgen k
      have hv := hV k
      rw [ev] at hv ⊢
      exact (hmark v ⟨k, ev⟩ hp hd hv).1
    · obtain ⟨v, ev, hp, hd⟩ := hgen k
      have hv := hV k
      rw [ev] at hv hX ⊢
      exact (hmark v ⟨k, ev⟩ hp hd hv).2 X hX
  · refine Algebra.adjoin_le ?_
    rintro x ⟨G, hG, rfl⟩
    simp only [gensP, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with (hG | hG) | hG
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hG
      refine Algebra.subset_adjoin (Or.inl ?_)
      rw [GroupIso.MatrixGroup.Alg.vecToMatR_dec]
      exact (hK _).1 (Submodule.subset_span ⟨v, hv, rfl⟩)
    · have key : ∀ k : Fin 3, ∀ v, dTri g.1.field.p (g.1.d i) S k = dmP g.1.field.p (g.1.d i) v →
          decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (prjL C g.1 i v) ∈
            tAlgP (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀
              (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
              (dTri g.1.field.p (g.1.d i) S) := by
        intro k v ev
        have hv := hV k
        rw [ev] at hv
        rw [decMat_prjL hg hi v hv, ← ev]
        exact Algebra.subset_adjoin (Or.inr (Or.inl ⟨k, rfl⟩))
      rcases hG with rfl | rfl | rfl
      · exact key 0 _ rfl
      · exact key 1 _ rfl
      · exact key 2 _ rfl
    · have key : ∀ k : Fin 3, ∀ v, dTri g.1.field.p (g.1.d i) S k = dmP g.1.field.p (g.1.d i) v →
          decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (dOp C g.1 i t v) ∈
            tAlgP (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀
              (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
              (dTri g.1.field.p (g.1.d i) S) := by
        intro k v ev
        have hv := hV k
        rw [ev] at hv
        rw [dOp, GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP,
          GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP, decMat_prjL hg hi v hv]
        refine Algebra.subset_adjoin (Or.inr (Or.inr ⟨k, _, ?_, by rw [ev]⟩))
        rw [ev]
        exact hO v.1
      rcases hG with rfl | rfl | rfl
      · exact key 0 _ rfl
      · exact key 1 _ rfl
      · exact key 2 _ rfl

include hg hi hC hρ hirr hS in
/-- **The test of a triple of admissible marks decides the field quotient** (`tensor:field-quotient-alternative`). -/
theorem passP_iff (t : FVec) (S : Tri)
    (hV : AdmV (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dTri g.1.field.p (g.1.d i) S)) :
    passP C g.1 i t S = true ↔
      QPass (needT C g.1 i) (tAlgP (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i))
        (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) (dTri g.1.field.p (g.1.d i) S)) := by
  set Bt := tAlgP (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
    (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
    (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) (dTri g.1.field.p (g.1.d i) S)
  have hB : Subalgebra.toSubmodule Bt = (algP C g.1 i t S).E := by
    rw [show Bt = _ from tAlgP_eq hg hi hC hρ hirr hS t S hV]
    exact (span_envBasis _).symm
  have hvalid : (algP C g.1 i t S).Valid := by
    refine ⟨(Fact.out : g.1.field.p.Prime), envBasis_wellFormed _, ?_, ?_, ?_⟩
    · have h1 : (1 : Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othJ i))) (ZMod g.1.field.p)) ∈
          Subalgebra.toSubmodule Bt := Subalgebra.one_mem _
      rw [hB] at h1
      exact h1
    · intro x hx y hy
      have hx' : x ∈ Subalgebra.toSubmodule Bt := by rw [hB]; exact hx
      have hy' : y ∈ Subalgebra.toSubmodule Bt := by rw [hB]; exact hy
      have hxy : x * y ∈ Subalgebra.toSubmodule Bt := Subalgebra.mul_mem _ hx' hy'
      rw [hB] at hxy
      exact hxy
    · have hb := GroupIso.W4Deep.pd_le_budget hg (GroupIso.W16Jz.othJ_lt' i)
      have h0 : g.1.d (othJ i) ≠ 0 := fun h0 => hS.ne (Matrix.ext fun r _ =>
        absurd r.2 (by have := r.2; omega))
      exact le_trans (Nat.le_self_pow h0 _) hb
  have hQ : (algP C g.1 i t S).QuotSpec (GroupIso.W15T23.quotA (algP C g.1 i t S)) :=
    (Classical.choose_spec GroupIso.Cited.ron90_quotient).2 _ hvalid
  have key := @GroupIso.W15T23.exists_field_quot_iff (algP C g.1 i t S) hp _ hB _ hQ
    (needT C g.1 i)
  unfold QPass
  refine Iff.trans ?_ key.symm
  rw [passP, GroupIso.W15T23.tstQ, List.any_eq_true]
  constructor
  · rintro ⟨j, hj, hb⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    have e := @GroupIso.W15T23.finrank_annC (algP C g.1 i t S) hp _ hQ ⟨j, List.mem_range.1 hj⟩
      hb.1
    exact ⟨⟨j, List.mem_range.1 hj⟩, hb.1, le_of_le_of_eq hb.2 e.symm⟩
  · rintro ⟨j, h, hc⟩
    refine ⟨j, List.mem_range.2 j.2, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    have e := @GroupIso.W15T23.finrank_annC (algP C g.1 i t S) hp _ hQ j h
    exact ⟨h, le_of_le_of_eq hc e⟩

include hg hi hC hρ hirr hS in
/-- **The test of a triple decides `TPassP`.** -/
theorem tupOK_iff (t : FVec) (S : Tri) :
    tupOK C g.1 i t S = true ↔
      TPassP (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (needT C g.1 i) (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
        (dTri g.1.field.p (g.1.d i) S) := by
  have hA : (admP C g.1 i S.1 && admP C g.1 i S.2.1 && admP C g.1 i S.2.2) = true ↔
      AdmV (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (dTri g.1.field.p (g.1.d i) S) := by
    rw [Bool.and_eq_true, Bool.and_eq_true, admP_iff hg hi hC hρ hirr hS,
      admP_iff hg hi hC hρ hirr hS, admP_iff hg hi hC hρ hirr hS]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩ k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    · intro h
      exact ⟨⟨h 0, h 1⟩, h 2⟩
  unfold tupOK TPassP
  by_cases ha : (admP C g.1 i S.1 && admP C g.1 i S.2.1 && admP C g.1 i S.2.2) = true
  · rw [ha, Bool.not_true, Bool.false_or, passP_iff hg hi hC hρ hirr hS t S (hA.1 ha)]
    exact ⟨fun h _ => h, fun h => h (hA.1 ha)⟩
  · rw [Bool.not_eq_true] at ha
    rw [ha, Bool.not_false, Bool.true_or]
    exact ⟨fun _ h => absurd (hA.2 h) (by rw [ha]; decide), fun _ => rfl⟩

include hg hi hC hρ hirr hS in
/-- **`tupP` decides the existence of a failing triple** (`tensor:affine-reduction`). -/
theorem tupP_iff (t : FVec) :
    tupP C g.1 i t = true ↔
      TFailP (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (needT C g.1 i) (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) := by
  have hb := GroupIso.W4Deep.pd_le_budget hg hi
  rw [tupP, List.any_eq_true]
  constructor
  · rintro ⟨S, -, hS'⟩
    refine ⟨dTri g.1.field.p (g.1.d i) S, fun hpass => ?_⟩
    rw [(tupOK_iff hg hi hC hρ hirr hS t S).2 hpass] at hS'
    exact absurd hS' (by decide)
  · rintro ⟨V, hn⟩
    have hc : ∀ k, ∃ v ∈ pairsI g.1 i, dmP g.1.field.p (g.1.d i) v = V k := by
      intro k
      obtain ⟨u, hu, e1⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hb (V k).1
      obtain ⟨w, hw, e2⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hb (V k).2
      exact ⟨(u, w), List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨w, hw, rfl⟩⟩,
        Prod.ext e1 e2⟩
    obtain ⟨a, ha, e0⟩ := hc 0
    obtain ⟨b, hb', e1⟩ := hc 1
    obtain ⟨c, hc', e2⟩ := hc 2
    have hmem : (a, b, c) ∈ triplesP g.1 i := List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2
      ⟨b, hb', List.mem_map.2 ⟨c, hc', rfl⟩⟩⟩
    have eS : dTri g.1.field.p (g.1.d i) (a, b, c) = V := by
      funext k
      fin_cases k
      · exact e0
      · exact e1
      · exact e2
    refine ⟨(a, b, c), hmem, ?_⟩
    rw [Bool.not_eq_true']
    by_contra hcon
    rw [Bool.not_eq_false] at hcon
    exact hn (eS ▸ (tupOK_iff hg hi hC hρ hirr hS t (a, b, c)).1 hcon)

end Spec

end GroupIso.W18Paired
