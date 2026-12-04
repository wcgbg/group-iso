import GroupIso.Classical.Alg.Cogen.W4.FieldRep
import GroupIso.Classical.Alg.Embed
import Mathlib.RingTheory.Trace.Basic

/-!
# The field data: dual coordinates through the trace form

For `L = F_p[X]/(poly)` with power basis `θ^s`, the matrix `trMat` is the Gram matrix
`T = (Tr_{L/F_p}(θ^{s+t}))` of the trace form (`decMat_trMat`), which is invertible because the
extension is separable (`isUnit_trMat`). With natural coordinates `ξ = presCoord E`,
`E = (θ^t b_j)⁻¹`, the dual coordinates `η = presCoord E^*`, `E^* = (1_n ⊗ T⁻¹) R` (`R` with rows
`θ^t b_j`), satisfy `Tr(Σ_j η(w)_j ξ(v)_j) = w ⬝ v` (`trace_pairing`). Hence `η` is bijective
(`dual_bijective`) and carries the contragredient of a matrix acting `L`-linearly through `ξ` to
the contragredient over `L` (`dual_mulVec`).
-/

namespace GroupIso.W4Cogen

open Matrix Module GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.MatrixGroup.W3Coords GroupIso.Classical

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

/-! ### The trace of the powers of the root -/

theorem foldl_mod_cast (g : ℕ → ℕ) (l : List ℕ) (init : ℕ) :
    ((l.foldl (fun acc i => (acc + g i) % p) init : ℕ) : ZMod p) =
      (init : ZMod p) + (l.map fun i => (g i : ZMod p)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, ZMod.natCast_mod, List.map_cons, List.sum_cons, Nat.cast_add]
    ring

theorem list_sum_map_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

section Trace

variable {poly : List ℕ} [Fact (Irreducible (coordField p poly).toPoly)]

/-- **`trElt` is the trace of a power of the root.** -/
theorem trElt_eq (hF : (coordField p poly).Valid) (k : ℕ) :
    ((trElt (coordField p poly) k : ℕ) : ZMod p) =
      Algebra.trace (ZMod p) (coordField p poly).K
        (AdjoinRoot.root (coordField p poly).toPoly ^ k) := by
  classical
  have hmax : max (coordField p poly).p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  rw [Algebra.trace_eq_matrix_trace (FqLA.powBasis hF), Matrix.trace, trElt, hmax, foldl_mod_cast,
    Nat.cast_zero, zero_add, list_sum_map_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, FqLA.powBasis_apply, ← pow_add]
  have h1 : AdjoinRoot.root (coordField p poly).toPoly ^ (k + (i : ℕ)) =
      (coordField p poly).dec (List.replicate (k + i) 0 ++ [1]) := by
    rw [FqLA.dec_replicate_append, FqLA.dec_cons, FqLA.dec_nil]
    simp
  rw [h1, ← Basis.equivFun_apply]
  exact (congrFun (FqLA.coord_dec hF _) i).symm

/-- **`trMat` is the trace matrix of the power basis.** -/
theorem decMat_trMat (hF : (coordField p poly).Valid) :
    decMat (decFp p) (coordField p poly).deg (coordField p poly).deg (trMat (coordField p poly)) =
      Algebra.traceMatrix (ZMod p) (FqLA.powBasis hF) := by
  ext s t
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, FqLA.powBasis_apply,
    FqLA.powBasis_apply, ← pow_add, ← trElt_eq hF]
  simp only [decMat, trMat, decFp]
  rw [getD_map_range _ _ _ s.2, getD_map_range _ _ _ t.2]
  rfl

theorem trMat_symm (hF : (coordField p poly).Valid) :
    (decMat (decFp p) (coordField p poly).deg (coordField p poly).deg
      (trMat (coordField p poly)))ᵀ =
      decMat (decFp p) (coordField p poly).deg (coordField p poly).deg (trMat (coordField p poly)) := by
  rw [decMat_trMat hF]
  ext s t
  simp only [transpose_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_comm]

/-- **The trace matrix is invertible** (the extension is separable). -/
theorem isUnit_trMat (hF : (coordField p poly).Valid) :
    IsUnit (decMat (decFp p) (coordField p poly).deg (coordField p poly).deg
      (trMat (coordField p poly))) := by
  classical
  have : Module.Finite (ZMod p) (coordField p poly).K := Module.Finite.of_basis (FqLA.powBasis hF)
  rw [decMat_trMat hF, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Algebra.traceMatrix_of_basis]
  exact det_traceForm_ne_zero _

/-- The trace of a product of elements written in the power basis. -/
theorem trace_mul_coords (hF : (coordField p poly).Valid) (x y : Fin (coordField p poly).deg → ZMod p) :
    Algebra.trace (ZMod p) (coordField p poly).K
      ((∑ s, algebraMap (ZMod p) _ (x s) * AdjoinRoot.root (coordField p poly).toPoly ^ (s : ℕ)) *
        (∑ t, algebraMap (ZMod p) _ (y t) * AdjoinRoot.root (coordField p poly).toPoly ^ (t : ℕ))) =
      x ⬝ᵥ (decMat (decFp p) (coordField p poly).deg (coordField p poly).deg
        (trMat (coordField p poly)) *ᵥ y) := by
  rw [decMat_trMat hF, Finset.sum_mul, map_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum,
    Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have e : algebraMap (ZMod p) (coordField p poly).K (x s) *
      AdjoinRoot.root (coordField p poly).toPoly ^ (s : ℕ) *
      (algebraMap (ZMod p) (coordField p poly).K (y t) *
        AdjoinRoot.root (coordField p poly).toPoly ^ (t : ℕ)) =
      (x s * y t) • (AdjoinRoot.root (coordField p poly).toPoly ^ (s : ℕ) *
        AdjoinRoot.root (coordField p poly).toPoly ^ (t : ℕ)) := by
    rw [Algebra.smul_def, map_mul]; ring
  rw [e, map_smul, smul_eq_mul, FqLA.powBasis_apply, FqLA.powBasis_apply]
  ring

end Trace

/-! ### The trace pairing of the coordinates -/

theorem blk_dotProduct {R : Type*} [CommSemiring R] {c D : ℕ} (x y : Fin (c * D) → R) :
    ∑ j : Fin c, Alg.blk j x ⬝ᵥ Alg.blk j y = x ⬝ᵥ y := by
  simp only [dotProduct]
  rw [Alg.sum_finProd (fun u => x u * y u)]
  rfl

theorem colsMatR_mul_unitCoords {d : ℕ} {Sv : List FVec} (hU : IsUnit (M[d] (colsMatR d Sv))) :
    (M[d] (colsMatR d Sv)) * (M[d] (colsMatR d (unitCoords p d Sv))) = 1 := by
  ext i l
  have h := congrFun (unitCoords_spec hU l).1 i
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Pi.single_apply] at h
  convert h using 1
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [decMat_colsMatR_apply]

theorem decMat_transpose_eq_colsMatR {d : ℕ} (Sv : List FVec) :
    (M[d] Sv)ᵀ = M[d] (colsMatR d Sv) := by
  ext i j
  rw [transpose_apply, decMat_colsMatR_apply]
  rfl

section Pairing

variable {poly : List ℕ} [Fact (Irreducible (coordField p poly).toPoly)]

/-- **The trace pairing of the dual and natural coordinates**: `Tr(Σ_j η(w)_j ξ(v)_j) = w ⬝ v`
for `ξ = presCoord E`, `E = (θ^t b_j)⁻¹`, and `η = presCoord E^*`, `E^* = (1_n ⊗ T⁻¹) R`. -/
theorem trace_pairing (hF : (coordField p poly).Valid) {n d : ℕ}
    (hd : d = n * (coordField p poly).deg) {Sv : List FVec} (hU : IsUnit (M[d] (colsMatR d Sv)))
    (w v : Fin d → ZMod p) :
    Algebra.trace (ZMod p) (coordField p poly).K (∑ j,
      presCoord (coordField p poly) n (dualCoord p d (coordField p poly).deg n
        (invL p (coordField p poly).deg (trMat (coordField p poly))) Sv) w j *
      presCoord (coordField p poly) n (colsMatR d (unitCoords p d Sv)) v j) = w ⬝ᵥ v := by
  subst hd
  set T := decMat (decFp p) (coordField p poly).deg (coordField p poly).deg
    (trMat (coordField p poly)) with hTdef
  have hT : IsUnit T := isUnit_trMat hF
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have hTinv : decMat (decFp p) (coordField p poly).deg (coordField p poly).deg
      (invL p (coordField p poly).deg (trMat (coordField p poly))) = T⁻¹ :=
    (invL_dec _ _ hT).1
  have hj : ∀ j, Algebra.trace (ZMod p) (coordField p poly).K
      (presCoord (coordField p poly) n (dualCoord p (n * (coordField p poly).deg)
        (coordField p poly).deg n (invL p (coordField p poly).deg (trMat (coordField p poly))) Sv)
        w j *
      presCoord (coordField p poly) n (colsMatR (n * (coordField p poly).deg)
        (unitCoords p (n * (coordField p poly).deg) Sv)) v j) =
      Alg.blk j (decMat (decFp p) (n * (coordField p poly).deg) (n * (coordField p poly).deg)
        (dualCoord p (n * (coordField p poly).deg) (coordField p poly).deg n
          (invL p (coordField p poly).deg (trMat (coordField p poly))) Sv) *ᵥ w) ⬝ᵥ
      (T *ᵥ Alg.blk j (decMat (decFp p) (n * (coordField p poly).deg)
        (n * (coordField p poly).deg) (colsMatR (n * (coordField p poly).deg)
          (unitCoords p (n * (coordField p poly).deg) Sv)) *ᵥ v)) := by
    intro j
    rw [presCoord_apply_alg, presCoord_apply_alg]
    exact trace_mul_coords hF _ _
  have hblk : ∀ j, Alg.blk j (decMat (decFp p) (n * (coordField p poly).deg)
      (n * (coordField p poly).deg) (dualCoord p (n * (coordField p poly).deg)
        (coordField p poly).deg n (invL p (coordField p poly).deg (trMat (coordField p poly))) Sv)
        *ᵥ w) = T⁻¹ *ᵥ Alg.blk j (decMat (decFp p) (n * (coordField p poly).deg)
          (n * (coordField p poly).deg) Sv *ᵥ w) := by
    intro j
    rw [dualCoord, matMulF_dec, ← mulVec_mulVec, Alg.blk_blockDiagL, hTinv]
  have hTs : Tᵀ = T := trMat_symm hF
  have hvm : ∀ x : Fin (coordField p poly).deg → ZMod p, x ᵥ* T = T *ᵥ x := fun x => by
    simpa [hTs] using vecMul_transpose T x
  have hinv : ∀ u z : Fin (coordField p poly).deg → ZMod p, (T⁻¹ *ᵥ u) ⬝ᵥ (T *ᵥ z) = u ⬝ᵥ z := by
    intro u z
    rw [dotProduct_mulVec, hvm, mulVec_mulVec, mul_nonsing_inv _ hTdet, one_mulVec]
  rw [map_sum, Finset.sum_congr rfl fun j _ => hj j]
  simp_rw [hblk, hinv]
  set S := decMat (decFp p) (n * (coordField p poly).deg) (n * (coordField p poly).deg) Sv
  set c := decMat (decFp p) (n * (coordField p poly).deg) (n * (coordField p poly).deg)
    (colsMatR (n * (coordField p poly).deg) (unitCoords p (n * (coordField p poly).deg) Sv)) *ᵥ v
    with hc
  have hSt : c ᵥ* S = Sᵀ *ᵥ c := by
    simpa using vecMul_transpose Sᵀ c
  rw [blk_dotProduct, dotProduct_comm, dotProduct_mulVec, hSt, decMat_transpose_eq_colsMatR, hc,
    mulVec_mulVec, colsMatR_mul_unitCoords hU, one_mulVec, dotProduct_comm]

/-- The trace pairing separates: a vector pairing to zero with everything is zero. -/
theorem trace_sep (hF : (coordField p poly).Valid) {n : ℕ} (x : Fin n → (coordField p poly).K)
    (h : ∀ y : Fin n → (coordField p poly).K,
      Algebra.trace (ZMod p) (coordField p poly).K (x ⬝ᵥ y) = 0) : x = 0 := by
  have : Module.Finite (ZMod p) (coordField p poly).K := Module.Finite.of_basis (FqLA.powBasis hF)
  funext j
  refine (traceForm_nondegenerate (ZMod p) (coordField p poly).K).1 (x j) fun c => ?_
  have := h (Pi.single j c)
  rwa [dotProduct_single] at this

variable (hF : (coordField p poly).Valid) {n d : ℕ} (hd : d = n * (coordField p poly).deg)
  {Sv : List FVec} (hU : IsUnit (decMat (decFp p) d d (colsMatR d Sv)))
include hF hd hU

/-- **The dual coordinates are bijective.** -/
theorem dual_bijective : Function.Bijective (presCoord (coordField p poly) n
    (dualCoord p d (coordField p poly).deg n
      (invL p (coordField p poly).deg (trMat (coordField p poly))) Sv) :
    (Fin d → ZMod p) → Fin n → (coordField p poly).K) := by
  have : Module.Finite (ZMod p) (coordField p poly).K := Module.Finite.of_basis (FqLA.powBasis hF)
  have hinj : Function.Injective (presLin (p := p) poly n d (dualCoord p d (coordField p poly).deg n
      (invL p (coordField p poly).deg (trMat (coordField p poly))) Sv)) := by
    intro w w' hw
    funext i
    have h1 := trace_pairing hF hd hU w (Pi.single i 1)
    have h2 := trace_pairing hF hd hU w' (Pi.single i 1)
    rw [presLin_apply, presLin_apply] at hw
    rw [hw, h2, dotProduct_single, dotProduct_single, mul_one, mul_one] at h1
    exact h1.symm
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [Module.finrank_fin_fun, Module.finrank_pi_fintype,
    Module.finrank_eq_card_basis (FqLA.powBasis hF), Fintype.card_fin, hd]
  simp

/-- **The dual coordinates carry transposes to transposes**: if `B` acts through `ξ` as `A`, then
`η(Aᵀ w) = Bᵀ η(w)`. -/
theorem dual_mulVec (hξ : Function.Surjective (presCoord (coordField p poly) n
      (colsMatR d (unitCoords p d Sv)) : (Fin d → ZMod p) → Fin n → (coordField p poly).K))
    {A : Matrix (Fin d) (Fin d) (ZMod p)} {B : Matrix (Fin n) (Fin n) (coordField p poly).K}
    (hAB : ∀ y, B *ᵥ presCoord (coordField p poly) n (colsMatR d (unitCoords p d Sv)) y =
      presCoord (coordField p poly) n (colsMatR d (unitCoords p d Sv)) (A *ᵥ y))
    (w : Fin d → ZMod p) :
    presCoord (coordField p poly) n (dualCoord p d (coordField p poly).deg n
      (invL p (coordField p poly).deg (trMat (coordField p poly))) Sv) (Aᵀ *ᵥ w) =
    Bᵀ *ᵥ presCoord (coordField p poly) n (dualCoord p d (coordField p poly).deg n
      (invL p (coordField p poly).deg (trMat (coordField p poly))) Sv) w := by
  set η := presCoord (coordField p poly) n (dualCoord p d (coordField p poly).deg n
      (invL p (coordField p poly).deg (trMat (coordField p poly))) Sv)
  set ξ := presCoord (coordField p poly) n (colsMatR d (unitCoords p d Sv))
  rw [← sub_eq_zero]
  refine trace_sep hF _ fun y => ?_
  obtain ⟨v, rfl⟩ := hξ y
  rw [sub_dotProduct, map_sub, sub_eq_zero]
  have e1 : Algebra.trace (ZMod p) (coordField p poly).K (η (Aᵀ *ᵥ w) ⬝ᵥ ξ v) = (Aᵀ *ᵥ w) ⬝ᵥ v :=
    trace_pairing hF hd hU _ _
  have e2 : Algebra.trace (ZMod p) (coordField p poly).K (η w ⬝ᵥ ξ (A *ᵥ v)) = w ⬝ᵥ (A *ᵥ v) :=
    trace_pairing hF hd hU _ _
  have hvA : w ᵥ* A = Aᵀ *ᵥ w := by simpa using vecMul_transpose Aᵀ w
  have hvB : η w ᵥ* B = Bᵀ *ᵥ η w := by simpa using vecMul_transpose Bᵀ (η w)
  calc Algebra.trace (ZMod p) (coordField p poly).K (η (Aᵀ *ᵥ w) ⬝ᵥ ξ v)
      = w ⬝ᵥ (A *ᵥ v) := by rw [e1, ← hvA, ← dotProduct_mulVec]
    _ = Algebra.trace (ZMod p) (coordField p poly).K (η w ⬝ᵥ (B *ᵥ ξ v)) := by rw [hAB, e2]
    _ = Algebra.trace (ZMod p) (coordField p poly).K ((Bᵀ *ᵥ η w) ⬝ᵥ ξ v) := by
        rw [dotProduct_mulVec, hvB]

end Pairing

end GroupIso.W4Cogen
