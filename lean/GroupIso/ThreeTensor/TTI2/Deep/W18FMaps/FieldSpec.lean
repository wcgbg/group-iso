import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Alg
import GroupIso.MTC.Instances

/-!
# The list arithmetic of the compatible field-value systems: decoding

Decoding lemmas for the arithmetic of `W18FMaps.Alg` in a presented field `F = F_p[x]/(g)`:
linear combinations (`combE`), polynomial evaluation by Horner's rule (`evalE`, against
`evalR`), the Frobenius (`frobE`, `frobIt`), the regular representation (`regL`, against
`Algebra.leftMulMatrix` of the power basis) and Kronecker products (`kronL`). Evaluating at a root
`y` of `g` is the embedding `τ_y : F_p[x]/(g) → R` (`tauY`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Matrix Module GroupIso.FqLA
open GroupIso.MTC.Alg (rd addE mulE dec_rd dec_addE dec_mulE length_rd dec_one)
open GroupIso.GroupIsoSec.ModAlg (velt)
open GroupIso.ThreeTensor.TTI (foldl_mod_cast list_sum_range)
open scoped Kronecker

/-! ### Evaluation of coefficient lists -/

section EvalR

variable {R : Type*} [CommRing R]

/-- The value `Σ_k e_k z^k` of the coefficient list `e` at `z`. -/
noncomputable def evalR (e : FElt) (z : R) : R :=
  ∑ k ∈ Finset.range e.length, (e.getD k 0 : R) * z ^ k

theorem evalR_map {R' : Type*} [CommRing R'] (f : R →+* R') (e : FElt) (z : R) :
    f (evalR e z) = evalR e (f z) := by
  simp [evalR, map_sum, map_mul, map_natCast, map_pow]

@[simp] theorem evalR_nil (z : R) : evalR [] z = 0 := by simp [evalR]

theorem evalR_cons (c : ℕ) (e : FElt) (z : R) : evalR (c :: e) z = c + z * evalR e z := by
  rw [evalR, evalR, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
  simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
  rw [add_comm]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

theorem dec_eq_evalR (F : FieldPres) (e : FElt) :
    F.dec e = evalR e (AdjoinRoot.root F.toPoly) :=
  dec_eq_sum_range e le_rfl

/-- The defining polynomial evaluated by `evalR`. -/
theorem aeval_toPoly (F : FieldPres) {S : Type*} [CommRing S] [Algebra (ZMod F.p) S] (z : S) :
    Polynomial.aeval z F.toPoly = evalR F.poly z := by
  rw [FieldPres.toPoly, map_sum, evalR, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, List.getD_eq_getElem _ _ i.2,
    map_natCast]
  rfl

theorem eval₂_toPoly (F : FieldPres) {S : Type*} [CommRing S] (i : ZMod F.p →+* S) (z : S) :
    Polynomial.eval₂ i z F.toPoly = evalR F.poly z := by
  rw [show Polynomial.eval₂ i z F.toPoly = Polynomial.eval₂RingHom i z F.toPoly from rfl,
    FieldPres.toPoly, map_sum, evalR, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
    List.getD_eq_getElem _ _ k.2, map_natCast]
  rfl

/-- The root of `g` is a root of its coefficient list. -/
theorem evalR_root (F : FieldPres) : evalR F.poly (AdjoinRoot.root F.toPoly) = 0 := by
  rw [← aeval_toPoly, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

end EvalR

/-! ### The embedding at a root -/

section Tau

variable {F : FieldPres} {R : Type*} [CommRing R]

/-- **The embedding `τ_y : F_p[x]/(g) → R`** sending the generator to a root `y` of `g`. -/
noncomputable def tauY (i : ZMod F.p →+* R) (y : R) (hy : evalR F.poly y = 0) : F.K →+* R :=
  AdjoinRoot.lift i y (by rw [eval₂_toPoly]; exact hy)

theorem tauY_dec (i : ZMod F.p →+* R) (y : R) (hy : evalR F.poly y = 0) (e : FElt) :
    tauY i y hy (F.dec e) = evalR e y := by
  rw [dec_eq_evalR, evalR_map, tauY, AdjoinRoot.lift_root]

theorem tauY_root (i : ZMod F.p →+* R) (y : R) (hy : evalR F.poly y = 0) :
    tauY i y hy (AdjoinRoot.root F.toPoly) = y := AdjoinRoot.lift_root _

theorem tauY_congr {i i' : ZMod F.p →+* R} {y y' : R} {h : evalR F.poly y = 0}
    {h' : evalR F.poly y' = 0} (hi : i = i') (hy : y = y') : tauY i y h = tauY i' y' h' := by
  subst hi; subst hy; rfl

/-- A ring map from `F_p[x]/(g)` is the embedding at the image of the generator. -/
theorem eq_tauY (f : F.K →+* R) :
    ∃ hy : evalR F.poly (f (AdjoinRoot.root F.toPoly)) = 0,
      f = tauY (f.comp (algebraMap (ZMod F.p) F.K)) _ hy := by
  have hy : evalR F.poly (f (AdjoinRoot.root F.toPoly)) = 0 := by
    rw [← evalR_map, evalR_root, map_zero]
  refine ⟨hy, AdjoinRoot.ringHom_ext ?_ ?_⟩
  · ext r
    simp [tauY]
  · rw [tauY_root]

end Tau

/-! ### Decoding the list arithmetic -/

section Dec

variable {F : FieldPres}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

theorem dec_combE (hF : F.Valid) (N : ℕ) (cs : FVec) (es : List FElt)
    (hes : ∀ i < es.length, (es.getD i []).length ≤ N) :
    F.dec (combE F.p N cs es) =
      ∑ i ∈ Finset.range es.length, (velt cs i : F.K) * F.dec (es.getD i []) := by
  have : NeZero F.p := ⟨hF.prime.ne_zero⟩
  have hmax : max F.p 1 = F.p := max_eq_left hF.p_pos
  rw [dec_eq_sum_range _ (by simp [combE] : (combE F.p N cs es).length ≤ N)]
  have hcoef : ∀ k ∈ Finset.range N, ((combE F.p N cs es).getD k 0 : F.K) =
      ∑ i ∈ Finset.range es.length, (velt cs i : F.K) * ((es.getD i []).getD k 0 : F.K) := by
    intro k hk
    rw [combE, getD_map_range _ _ _ (Finset.mem_range.1 hk), hmax, ← natCast_K,
      foldl_mod_cast, Nat.cast_zero, zero_add, list_sum_range, map_sum,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_natCast, Nat.cast_mul]
  rw [Finset.sum_congr rfl fun k hk => by rw [hcoef k hk, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dec_eq_sum_range _ (hes i (Finset.mem_range.1 hi)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem dec_foldl_evalE (hF : F.Valid) (y : FElt) (e : FElt) (acc : FElt) :
    F.dec (e.reverse.foldl (fun acc c => rd F (addE (mulE F acc y) [c])) acc) =
      F.dec acc * F.dec y ^ e.length + evalR e (F.dec y) := by
  induction e generalizing acc with
  | nil => simp
  | cons c e ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, dec_rd hF,
      dec_addE, dec_mulE hF, ih, evalR_cons, List.length_cons, dec_cons, dec_nil]
    ring

/-- **Horner's rule**: `evalE F e y` decodes to `Σ_k e_k y^k`. -/
theorem dec_evalE (hF : F.Valid) (e y : FElt) : F.dec (evalE F e y) = evalR e (F.dec y) := by
  rw [evalE, dec_foldl_evalE hF, GroupIso.MTC.Alg.dec_rd_nil hF, zero_mul, zero_add]

theorem dec_foldl_frobE (hF : F.Valid) (y : FElt) (k : ℕ) (acc : FElt) :
    F.dec ((List.range k).foldl (fun acc _ => mulE F acc y) acc) = F.dec acc * F.dec y ^ k := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, dec_mulE hF, ih,
      pow_succ]
    ring

/-- `frobE F y` decodes to `y^p`. -/
theorem dec_frobE (hF : F.Valid) (y : FElt) : F.dec (frobE F y) = F.dec y ^ F.p := by
  rw [frobE, dec_foldl_frobE hF, dec_rd hF, dec_one, one_mul]

/-- `frobIt F k y` decodes to `y^(p^k)`. -/
theorem dec_frobIt (hF : F.Valid) (k : ℕ) (y : FElt) :
    F.dec (frobIt F k y) = F.dec y ^ (F.p ^ k) := by
  unfold frobIt
  induction k with
  | zero => simp [dec_rd hF]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, dec_frobE hF, ih,
      ← pow_mul, pow_succ]

/-- **The regular representation** of `F` in its power basis. -/
noncomputable abbrev regM (hF : F.Valid) : F.K →ₐ[ZMod F.p] Matrix (Fin F.deg) (Fin F.deg) (ZMod F.p) :=
  Algebra.leftMulMatrix (powBasis hF)

theorem decMat_regL (hF : F.Valid) (e : FElt) :
    decMat (decFp F.p) F.deg F.deg (regL F e) = regM hF (F.dec e) := by
  ext k j
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, powBasis_apply]
  simp only [decMat, regL]
  rw [getD_map_range _ _ _ k.2, getD_map_range _ _ _ j.2]
  have h := congrFun (coord_dec hF (List.replicate j 0 ++ e)) k
  rw [dec_replicate_append] at h
  simp only [coord, Basis.equivFun_apply] at h
  rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_comm, h]
  rfl

end Dec

/-! ### Kronecker products -/

section Kron

variable {p : ℕ}

/-- The Kronecker product of matrices, indexed by `Fin (n₁ n₂)` (`i = i₁ n₂ + i₂`). -/
def kronM {n1 n2 : ℕ} (A : Matrix (Fin n1) (Fin n1) (ZMod p)) (B : Matrix (Fin n2) (Fin n2) (ZMod p)) :
    Matrix (Fin (n1 * n2)) (Fin (n1 * n2)) (ZMod p) :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

theorem kronM_mul {n1 n2 : ℕ} (A A' : Matrix (Fin n1) (Fin n1) (ZMod p))
    (B B' : Matrix (Fin n2) (Fin n2) (ZMod p)) :
    kronM (A * A') (B * B') = kronM A B * kronM A' B' := by
  rw [kronM, kronM, kronM, Matrix.mul_kronecker_mul, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem kronM_one {n1 n2 : ℕ} : kronM (1 : Matrix (Fin n1) (Fin n1) (ZMod p))
    (1 : Matrix (Fin n2) (Fin n2) (ZMod p)) = 1 := by
  rw [kronM, Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

@[simp] theorem kronM_zero_left {n1 n2 : ℕ} (B : Matrix (Fin n2) (Fin n2) (ZMod p)) :
    kronM (0 : Matrix (Fin n1) (Fin n1) (ZMod p)) B = 0 := by
  ext i j; simp [kronM]

@[simp] theorem kronM_zero_right {n1 n2 : ℕ} (A : Matrix (Fin n1) (Fin n1) (ZMod p)) :
    kronM A (0 : Matrix (Fin n2) (Fin n2) (ZMod p)) = 0 := by
  ext i j; simp [kronM]

theorem kronM_add_left {n1 n2 : ℕ} (A A' : Matrix (Fin n1) (Fin n1) (ZMod p))
    (B : Matrix (Fin n2) (Fin n2) (ZMod p)) : kronM (A + A') B = kronM A B + kronM A' B := by
  ext i j; simp [kronM]; ring

theorem kronM_add_right {n1 n2 : ℕ} (A : Matrix (Fin n1) (Fin n1) (ZMod p))
    (B B' : Matrix (Fin n2) (Fin n2) (ZMod p)) : kronM A (B + B') = kronM A B + kronM A B' := by
  ext i j; simp [kronM]; ring

theorem kronM_smul_left {n1 n2 : ℕ} (c : ZMod p) (A : Matrix (Fin n1) (Fin n1) (ZMod p))
    (B : Matrix (Fin n2) (Fin n2) (ZMod p)) : kronM (c • A) B = c • kronM A B := by
  ext i j; simp [kronM]; ring

theorem kronM_smul_right {n1 n2 : ℕ} (c : ZMod p) (A : Matrix (Fin n1) (Fin n1) (ZMod p))
    (B : Matrix (Fin n2) (Fin n2) (ZMod p)) : kronM A (c • B) = c • kronM A B := by
  ext i j; simp [kronM]; ring

theorem kronM_comm {n1 n2 : ℕ} {A A' : Matrix (Fin n1) (Fin n1) (ZMod p)}
    {B B' : Matrix (Fin n2) (Fin n2) (ZMod p)} (hA : A * A' = A' * A) (hB : B * B' = B' * B) :
    kronM A B * kronM A' B' = kronM A' B' * kronM A B := by
  rw [← kronM_mul, ← kronM_mul, hA, hB]

theorem decMat_kronL [NeZero p] (n1 n2 : ℕ) (A B : FMat) :
    decMat (decFp p) (n1 * n2) (n1 * n2) (kronL p n1 n2 A B) =
      kronM (decMat (decFp p) n1 n1 A) (decMat (decFp p) n2 n2 B) := by
  have hmax : max p 1 = p := max_eq_left (Nat.one_le_iff_ne_zero.2 (NeZero.ne p))
  ext i j
  simp only [decMat, kronL, kronM, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2]
  simp only [decFp, List.headD_cons, hmax, ZMod.natCast_mod, Nat.cast_mul,
    finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
  rfl

end Kron

end GroupIso.W18FMaps
