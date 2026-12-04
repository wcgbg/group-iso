import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Alg
import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Proj

/-!
# The high-rank marked family: decoding the lists

The lists of `TTI2/Deep/W18Unbal/Alg.lean` decode to the matrices of the compressed contraction:

* `decMat_nMat`, `decVec_nVec`: the pairing matrix `N_η = W12Cubic.vmat η` and `N_η w`;
* `decMat_aMat`, `decMat_zMat`, `decMat_pMat`: `A = Q W`, `Z = A⁻¹ Q`, `P = 1 - W Z`;
* `decMat_projL`: `P_{v,w} = 1 - W (Q W)⁻¹ Q` when `Q W` is invertible;
* `decFp_oVec`: the entries of `C P` in the coordinates `c + d_l r`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open Matrix
open GroupIso.Deg2.Alg2.FpA (dotP colL matInvP md vel cast_dotP cast_md decFp_singleton
  getD_map_range decMat_matInvP)

variable {p : ℕ} [Fact p.Prime]

/-- The matrix `W` with the decoded columns `x_m`. -/
noncomputable def wDec (dl n : ℕ) (xs : List FVec) : Matrix (Fin dl) (Fin n) (ZMod p) :=
  Matrix.of fun t m => decVec (decFp p) dl (xs.getD m []) t

theorem vel_nRow (dl : ℕ) (η : FVec) (s c : ℕ) (hc : c < dl) :
    vel (nRow dl η s) c = vel η (c + dl * s) := by
  simp only [nRow, vel]
  rw [getD_map_range _ _ hc]
  rfl

theorem decMat_nMat (dj dl : ℕ) (η : FVec) :
    decMat (decFp p) dj dl (nMat dj dl η) =
      GroupIso.W12Cubic.vmat (decVec (decFp p) (dj * dl) η) := by
  ext s c
  rw [GroupIso.W12Cubic.vmat_apply]
  simp only [decMat, nMat, decVec]
  rw [getD_map_range _ _ s.2]
  show (vel (nRow dl η s) c : ZMod p) = _
  rw [vel_nRow dl η s c c.2, finProdFinEquiv_apply_val]
  rfl

theorem decVec_nVec (dj dl : ℕ) (η w : FVec) :
    decVec (decFp p) dj (nVec p dj dl η w) =
      GroupIso.W12Cubic.vmat (decVec (decFp p) (dj * dl) η) *ᵥ decVec (decFp p) dl w := by
  funext s
  rw [← decMat_nMat dj dl η]
  simp only [decVec, nVec, Matrix.mulVec, dotProduct]
  rw [getD_map_range _ _ s.2, decFp_singleton, cast_dotP]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [decMat, nMat]
  rw [getD_map_range _ _ s.2]
  rfl

theorem decMat_aMat (dl n : ℕ) (Q : FMat) (xs : List FVec) :
    decMat (decFp p) n n (aMat p dl n Q xs) = decMat (decFp p) n dl Q * wDec dl n xs := by
  ext m k
  simp only [decMat, aMat, Matrix.mul_apply, wDec, Matrix.of_apply]
  rw [getD_map_range _ _ m.2, getD_map_range _ _ k.2, decFp_singleton, cast_dotP]
  rfl

theorem decMat_zMat (dl n : ℕ) (Ai Q : FMat) :
    decMat (decFp p) n dl (zMat p dl n Ai Q) = decMat (decFp p) n n Ai * decMat (decFp p) n dl Q := by
  ext k c
  simp only [decMat, zMat, Matrix.mul_apply]
  rw [getD_map_range _ _ k.2, getD_map_range _ _ c.2, decFp_singleton, cast_dotP]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [colL, vel]
  rw [getD_map_range _ _ l.2]
  rfl

theorem decMat_pMat (dl n : ℕ) (xs : List FVec) (Z : FMat) :
    decMat (decFp p) dl dl (pMat p dl n xs Z) = 1 - wDec dl n xs * decMat (decFp p) n dl Z := by
  ext t c
  simp only [decMat, pMat, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, wDec,
    Matrix.of_apply]
  rw [getD_map_range _ _ t.2, getD_map_range _ _ c.2, decFp_singleton, cast_md, Nat.cast_add,
    Nat.cast_sub (GroupIso.Deg2.Alg2.FpA.md_le p _), cast_md, ZMod.natCast_self, zero_sub,
    cast_dotP]
  have hsum : ∑ l : Fin n, (vel (wRow n xs t) l : ZMod p) * vel (colL n c Z) l =
      ∑ l : Fin n, decVec (decFp p) dl (xs.getD l []) t * decFp p ((Z.getD l []).getD c []) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [wRow, colL, vel]
    rw [getD_map_range _ _ l.2, getD_map_range _ _ l.2]
    rfl
  rw [hsum]
  by_cases h : t = c
  · subst h; simp; ring
  · rw [ite_eq_right (fun e => h (Fin.ext e)), ite_eq_right h]; simp

/-- **The projection** `P_{v,w} = 1 - W (Q W)⁻¹ Q`. -/
theorem decMat_projL (dl n : ℕ) (Q : FMat) (xs : List FVec)
    (hU : IsUnit (decMat (decFp p) n dl Q * wDec dl n xs).det) :
    decMat (decFp p) dl dl (projL p dl n Q xs) =
      1 - wDec dl n xs * (decMat (decFp p) n dl Q * wDec dl n xs)⁻¹ * decMat (decFp p) n dl Q := by
  have hinv : decMat (decFp p) n n (matInvP p n (aMat p dl n Q xs)) =
      (decMat (decFp p) n dl Q * wDec dl n xs)⁻¹ := by
    rw [decMat_matInvP n _ (B := (decMat (decFp p) n dl Q * wDec dl n xs)⁻¹), decMat_aMat]
    rw [decMat_aMat]
    exact Matrix.mul_nonsing_inv _ hU
  rw [projL, decMat_pMat, decMat_zMat, hinv, Matrix.mul_assoc]

/-- **The entries of `C P`** in the coordinates `c + d_l r`. -/
theorem decFp_oVec (di dl : ℕ) (Cm P : FMat) (r : Fin di) (c : Fin dl) :
    decFp p ((oVec p di dl Cm P).getD (c + dl * r) []) =
      (decMat (decFp p) di dl Cm * decMat (decFp p) dl dl P) r c := by
  have hz : (c : ℕ) + dl * r < di * dl := by
    have := c.2; have := r.2
    calc (c : ℕ) + dl * r < dl + dl * r := by omega
      _ = dl * (r + 1) := by ring
      _ ≤ dl * di := Nat.mul_le_mul_left _ (by omega)
      _ = di * dl := by ring
  have hdl : 0 < dl := by have := c.2; omega
  have h1 : ((c : ℕ) + dl * r) / dl = r := by
    rw [Nat.add_mul_div_left _ _ hdl, Nat.div_eq_of_lt c.2, zero_add]
  have h2 : ((c : ℕ) + dl * r) % dl = c := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
  simp only [oVec, Matrix.mul_apply]
  rw [getD_map_range _ _ hz, decFp_singleton, cast_dotP, h1, h2]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [colL, vel, decMat]
  rw [getD_map_range _ _ l.2]
  rfl

end GroupIso.W18Unbal
