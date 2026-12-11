import GroupIso.ThreeTensor.TTI2.Deep.G1.Child
import GroupIso.Algo.FpLinAlg.Spec

/-!
# Step T1: contractions

The contractions of Step T1 of Algorithm `tensor:algorithm` (`tensor:T1`, `tensor:tensor-details`): for
`F ∈ Z = V₁ ⊗ V₂ ⊗ V₃ = (A₁ ⊗ A₂ ⊗ A₃)^*` and `v ∈ A₁ = V₁^*`, the contraction
`C_v(F) : A₂ → A₃^*`, `b ↦ F(v, b, -)`, as the `dim V₂ × dim V₃` matrix
`C_v(F)_{bc} = Σ_a v_a F_{abc}` in the coordinates of `Z` (`W4Deep.eG`).

* `contr_cov`: contraction is covariant (`tensor:ordinary-contraction`,
  `C_{h₁ v}(ρ_h F) = h₃^{-T} C_v(F) h₂^{-1}` in the paper's notation): with `M_i` the matrices of
  `h` on `V_i` and `(M_0^{-1})^T` its matrix on `A₁ = V₁^*`,
  `C_{(M_0^{-1})^T v}(M F) = M_1 C_v(F) M_2^T`.
* `rank_contr_cov`: hence the rank of a contraction is invariant (`tensor:ordinary-contraction`).
* `cM`, `cV`: the contraction of listed vectors, as a list matrix and as a listed vector of
  `V₂ ⊗ V₃` (Kronecker order), with their decodings (`decMat_cM`, `decVec_cV`).
-/

namespace GroupIso.W11DeepT

open Matrix
open GroupIso.ThreeTensor.TTI (rootShape foldl_mod_cast list_sum_range)
open GroupIso.W4Deep (Tri eG eG_val mulVec_root shapeDim_root)
open GroupIso.GroupIsoSec.ModAlg (velt getD_map_range)

/-! ### Contractions -/

section Math

variable {F : Type*} [CommRing F]

/-- **The contraction** `C_v(T)_{bc} = Σ_a v_a T_{abc}` (`tensor:tensor-details`). -/
noncomputable def contr (d : ℕ → ℕ) (v : Fin (d 0) → F) (T : Fin (shapeDim d rootShape) → F) :
    Matrix (Fin (d 1)) (Fin (d 2)) F :=
  fun b c => ∑ a : Fin (d 0), v a * T (eG d (a, b, c))

theorem contr_add_left (d : ℕ → ℕ) (v v' : Fin (d 0) → F) (T : Fin (shapeDim d rootShape) → F) :
    contr d (v + v') T = contr d v T + contr d v' T := by
  ext b c
  simp [contr, add_mul, Finset.sum_add_distrib]

theorem contr_zero_left (d : ℕ → ℕ) (T : Fin (shapeDim d rootShape) → F) :
    contr d 0 T = 0 := by
  ext b c
  simp [contr]

/-- **Contraction is covariant** (`tensor:ordinary-contraction`). -/
theorem contr_cov (p : ℕ) (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) F)
    (hM : (M 0)⁻¹ * M 0 = 1) (v : Fin (d 0) → F) (T : Fin (shapeDim d rootShape) → F) :
    contr d ((M 0)⁻¹ᵀ *ᵥ v) (shapeMat p d M rootShape *ᵥ T) = M 1 * contr d v T * (M 2)ᵀ := by
  ext b c
  have e : (M 0)ᵀ *ᵥ ((M 0)⁻¹ᵀ *ᵥ v) = v := by
    rw [mulVec_mulVec, ← transpose_mul, hM, transpose_one, one_mulVec]
  have key : ∀ a' : Fin (d 0), ∑ a, ((M 0)⁻¹ᵀ *ᵥ v) a * M 0 a a' = v a' := by
    intro a'
    have := congrFun e a'
    simp only [mulVec, dotProduct, transpose_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have lhs : contr d ((M 0)⁻¹ᵀ *ᵥ v) (shapeMat p d M rootShape *ᵥ T) b c =
      ∑ y : Tri d, v y.1 * (M 1 b y.2.1 * M 2 c y.2.2) * T (eG d y) := by
    simp only [contr, mulVec_root, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← key y.1, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [lhs]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, contr, Finset.sum_mul, Finset.mul_sum,
    Fintype.sum_prod_type]
  calc _ = ∑ a : Fin (d 0), ∑ b' : Fin (d 1), ∑ c' : Fin (d 2),
        M 1 b b' * (v a * T (eG d (a, b', c'))) * M 2 c c' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun c' _ => by ring
    _ = ∑ b' : Fin (d 1), ∑ a : Fin (d 0), ∑ c' : Fin (d 2),
        M 1 b b' * (v a * T (eG d (a, b', c'))) * M 2 c c' := Finset.sum_comm
    _ = ∑ b' : Fin (d 1), ∑ c' : Fin (d 2), ∑ a : Fin (d 0),
        M 1 b b' * (v a * T (eG d (a, b', c'))) * M 2 c c' :=
        Finset.sum_congr rfl fun b' _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end Math

/-- **The rank of a contraction is invariant** (`tensor:ordinary-contraction`). -/
theorem rank_contr_cov {K : Type*} [Field K] (p : ℕ) (d : ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (hM : ∀ i, IsUnit (M i))
    (v : Fin (d 0) → K) (T : Fin (shapeDim d rootShape) → K) :
    (contr d ((M 0)⁻¹ᵀ *ᵥ v) (shapeMat p d M rootShape *ᵥ T)).rank = (contr d v T).rank := by
  have h0 : (M 0)⁻¹ * M 0 = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hM 0))
  rw [contr_cov p d M h0, Matrix.rank_mul_eq_left_of_isUnit_det,
    Matrix.rank_mul_eq_right_of_isUnit_det]
  · exact (Matrix.isUnit_iff_isUnit_det _).1 (hM 1)
  · rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).1 (hM 2)

/-! ### Listed contractions -/

/-- The entry `j = c + d₂ b` of the contraction of listed vectors (`n = d₁ d₂`). -/
def cEnt (p d0 n : ℕ) (v T : FVec) (j : ℕ) : ℕ :=
  (List.range d0).foldl (fun acc a => (acc + velt v a * velt T (j + n * a)) % max p 1) 0

/-- **The contraction of listed vectors**, as a `d₁ × d₂` list matrix. -/
def cM (p d0 d1 d2 : ℕ) (v T : FVec) : FMat :=
  (List.range d1).map fun b => (List.range d2).map fun c => [cEnt p d0 (d1 * d2) v T (c + d2 * b)]

/-- **The contraction of listed vectors**, as a listed vector of `V₂ ⊗ V₃` (index `c + d₂ b`). -/
def cV (p d0 d1 d2 : ℕ) (v T : FVec) : FVec :=
  (List.range (d1 * d2)).map fun j => [cEnt p d0 (d1 * d2) v T j]

section Dec

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
theorem decFp_getD (v : FVec) (i : ℕ) : decFp p (v.getD i []) = (velt v i : ZMod p) := rfl

theorem cEnt_dec (d0 n : ℕ) (v T : FVec) (j : ℕ) :
    (cEnt p d0 n v T j : ZMod p) =
      ∑ a : Fin d0, (velt v a : ZMod p) * (velt T (j + n * a) : ZMod p) := by
  rw [cEnt, show max p 1 = p from max_eq_left (Nat.one_le_iff_ne_zero.2 (NeZero.ne p)),
    foldl_mod_cast, Nat.cast_zero, zero_add, list_sum_range]
  simp

theorem decMat_cM (d : ℕ → ℕ) (v T : FVec) :
    decMat (decFp p) (d 1) (d 2) (cM p (d 0) (d 1) (d 2) v T) =
      contr d (decVec (decFp p) (d 0) v) (decVec (decFp p) (shapeDim d rootShape) T) := by
  ext b c
  simp only [decMat, cM, contr, decVec]
  rw [getD_map_range _ _ _ b.2, getD_map_range _ _ _ c.2]
  show ((cEnt p (d 0) (d 1 * d 2) v T (c + d 2 * b) : ℕ) : ZMod p) = _
  rw [cEnt_dec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [decFp_getD, decFp_getD, eG_val]

theorem decVec_cV (d : ℕ → ℕ) (v T : FVec) (b : Fin (d 1)) (c : Fin (d 2)) (j : Fin (d 1 * d 2))
    (hj : (j : ℕ) = c + d 2 * b) :
    decVec (decFp p) (d 1 * d 2) (cV p (d 0) (d 1) (d 2) v T) j =
      contr d (decVec (decFp p) (d 0) v) (decVec (decFp p) (shapeDim d rootShape) T) b c := by
  rw [← decMat_cM d v T]
  simp only [decMat, decVec, cM, cV]
  rw [getD_map_range _ _ _ j.2, getD_map_range _ _ _ b.2, getD_map_range _ _ _ c.2, hj]

end Dec

end GroupIso.W11DeepT
