import GroupIso.MTC.Alg.W5.QuadGroup
import GroupIso.MTC.Alg.DigitsPolyTime
import GroupIso.MTC.AffineTransporter
import Mathlib.Algebra.CharP.Algebra

/-!
# The quadratic step of `cor:form-tuples-char2`: the algorithm on lists

`cor:form-tuples-char2`. Given an instance `x` (matrix tuples `A, B`, quadratic form tuples `f, g`
by coefficient matrices) and the complete solution coset `a H` of the augmented matrix tuples,
build the point affine transporter instance of `prop:affine-transporter-flag`:

* the group `H ≤ GL(n, q)`, as permutations of the `q^n` numbered vectors of `F_q^n` (`permL`,
  with the numbering `ptL`/`idxL` of `Digits.lean`; `prelim:matrix-to-permutation`);
* the affine action `β_U` on `𝒟^{⊕r}` in diagonal coordinates: linear part `U^{(2)} ⊕ ⋯ ⊕ U^{(2)}`
  (`sqBlkL`) and translation `β_U(0)` (`cvecL`), `cor:form-tuples-char2`;
* the flag of partial sums of the `r` copies of `𝒟` (`flagL`), with quotients of dimension `n`;
* the source `0` (`zeroV`) and the target `t = (f_j ∘ (a⁻¹)ᵗ - g_j)_j` (`tvecL`).

`quadAlg` runs a point affine transporter algorithm on this instance and returns `a b` and the
generators of `K` as matrices (`matOfPermL` reads a matrix off the permutation of a vector
numbering). In characteristic two, differences are sums.

The decoding lemmas state the lists against `QuadGroup.lean`.
-/

namespace GroupIso.W5MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.FqLA Matrix

variable (F : FieldPres)

/-! ### Definitions -/

/-- The unit vector `e_k` of `F_q^D`, in normal form. -/
def eL (D k : ℕ) : FVec := (List.range D).map fun i => rd F (if i = k then [1] else [])

/-- The zero vector of `F_q^D`, in normal form. -/
def zeroV (D : ℕ) : FVec := (List.range D).map fun _ => rd F []

/-- The permutation of the `M` numbered vectors of `F_q^n` induced by the matrix `U`. -/
def permL (n M : ℕ) (U : FMat) : List ℕ :=
  (List.range M).map fun i => idxL F.p M (mulVecR F n n U (ptL F n i))

/-- The matrix whose columns are the images of the unit vectors under a permutation of the
numbered vectors. -/
def matOfPermL (n M : ℕ) (w : List ℕ) : FMat :=
  (List.range n).map fun i => (List.range n).map fun k =>
    (ptL F n (w.getD (idxL F.p M (eL F n k)) 0)).getD i []

/-- The linear part `U^{(2)} ⊕ ⋯ ⊕ U^{(2)}` (`r` copies). -/
def sqBlkL (n r : ℕ) (U : FMat) : FMat :=
  (List.range (r * n)).map fun i => (List.range (r * n)).map fun s =>
    if i / n = s / n then mulE F (entry U (i % n) (s % n)) (entry U (i % n) (s % n)) else rd F []

/-- The value `uᵗ M u` of the quadratic form `M` at `u`. -/
def qvalL (n : ℕ) (Mt : FMat) (u : FVec) : FElt := dotE F n u (mulVecR F n n Mt u)

/-- The vector `((U A_j Uᵗ)_{ll} + (B_j)_{ll})` at `l + n j` (a difference, in characteristic
two). -/
def dvecL (n : ℕ) (As Bs : List FMat) (U : FMat) : FVec :=
  (List.range (Bs.length * n)).map fun s =>
    rd F (addE (qvalL F n (As.getD (s / n) []) (U.getD (s % n) []))
      (entry (Bs.getD (s / n) []) (s % n) (s % n)))

/-- The flag: `flag[j]` lists the unit vectors `e_s`, `s < (j+1) n`. -/
def flagL (D n r : ℕ) : List (List FVec) :=
  (List.range r).map fun j => (List.range ((j + 1) * n)).map fun s => eL F D s

/-- The number of vectors of `F_q^n`, `q^n`, capped by the budget. -/
def numV (x : FormInst) : ℕ := capPow x.field.p (x.n * x.field.deg) x.budget

/-- **The point affine transporter instance** of the quadratic step (`cor:form-tuples-char2`), from the
instance `x`, the witness `a` and the generators `hs` of the matrix transporter `a H`. -/
abbrev mkAT (x : FormInst) (a : FMat) (hs : List FMat) : ATInst :=
  ⟨x.field, numV x, hs.map (permL x.field x.n (numV x)), x.g.length * x.n,
    hs.map (sqBlkL x.field x.n x.g.length), hs.map (dvecL x.field x.n x.g x.g),
    if 0 < x.n then flagL x.field (x.g.length * x.n) x.n x.g.length else [],
    zeroV x.field (x.g.length * x.n), dvecL x.field x.n x.f x.g (invMat x.field x.n a), x.n,
    x.budget⟩

/-- The answer from a transporter `(w, gs)` in the permutation group: `a b` and the generators,
as matrices. -/
def quadOut (x : FormInst) (a : FMat) (wg : List ℕ × List (List ℕ)) : FMat × List FMat :=
  (matMul x.field x.n a (matOfPermL x.field x.n (numV x) wg.1),
    wg.2.map (matOfPermL x.field x.n (numV x)))

/-- **The quadratic step**, with a point affine transporter algorithm `atA`. -/
def quadAlg (atA : ATInst → TransOut) (z : FormInst × MatCosetOut) : MatCosetOut :=
  z.2.elim none fun ahs => (atA (mkAT z.1 ahs.1 ahs.2)).elim none fun wg =>
    some (quadOut z.1 ahs.1 wg)

/-! ### Normal forms -/

variable {F}

theorem wf_rd (hF : F.Valid) (e : FElt) : (rd F e).length = F.deg ∧ ∀ a ∈ rd F e, a < F.p := by
  rw [rd_eq_red hF]
  exact ⟨length_red _, fun a ha => lt_of_mem_red hF ha⟩

theorem foldl_rd {β : Type*} (f : FElt → β → FElt) (hf : ∀ acc b, ∃ e, f acc b = rd F e)
    (l : List β) (init : FElt) (hi : ∃ e, init = rd F e) : ∃ e, l.foldl f init = rd F e := by
  induction l generalizing init with
  | nil => exact hi
  | cons b l ih => exact ih _ (hf init b)

theorem mulE_eq_rd (a b : FElt) : ∃ e, mulE F a b = rd F e :=
  foldl_rd _ (fun _ _ => ⟨_, rfl⟩) _ _ ⟨_, rfl⟩

theorem dotE_eq_rd (n : ℕ) (x y : FVec) : ∃ e, dotE F n x y = rd F e :=
  foldl_rd _ (fun _ _ => ⟨_, rfl⟩) _ _ ⟨_, rfl⟩

theorem reduced_mulVecR (hF : F.Valid) (r c : ℕ) (A : FMat) (v : FVec) :
    Reduced F r (mulVecR F r c A v) := by
  refine ⟨by simp [mulVecR], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  obtain ⟨e', he'⟩ := dotE_eq_rd (F := F) c (A.getD i []) v
  rw [he']
  exact wf_rd hF e'

theorem reduced_eL (hF : F.Valid) (D k : ℕ) : Reduced F D (eL F D k) := by
  refine ⟨by simp [eL], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact wf_rd hF _

theorem reduced_zeroV (hF : F.Valid) (D : ℕ) : Reduced F D (zeroV F D) := by
  refine ⟨by simp [zeroV], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact wf_rd hF _

theorem reduced_dvecL (hF : F.Valid) (n : ℕ) (As Bs : List FMat) (U : FMat) :
    Reduced F (Bs.length * n) (dvecL F n As Bs U) := by
  refine ⟨by simp [dvecL], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact wf_rd hF _

theorem wf_sqBlkL (hF : F.Valid) (n r : ℕ) (U : FMat) :
    WellFormedMat F.p F.deg (r * n) (r * n) (sqBlkL F n r U) := by
  refine ⟨by simp [sqBlkL], fun row hrow => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hrow
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 he
  split_ifs
  · obtain ⟨e', he'⟩ := mulE_eq_rd (F := F) (entry U (i % n) (s % n)) (entry U (i % n) (s % n))
    rw [he']
    exact wf_rd hF e'
  · exact wf_rd hF _

/-! ### Decoding -/

theorem decVec_eL (hF : F.Valid) {D k : ℕ} (hk : k < D) :
    decVec F.dec D (eL F D k) = Pi.single (⟨k, hk⟩ : Fin D) 1 := by
  funext i
  rw [decVec, eL, getD_map_range _ _ _ i.2, dec_rd hF]
  by_cases h : (i : ℕ) = k
  · rw [ite_eq_left h, dec_one, show i = ⟨k, hk⟩ from Fin.ext h, Pi.single_eq_same]
  · rw [ite_eq_right h, dec_nil, Pi.single_eq_of_ne (fun h' => h (congrArg Fin.val h'))]

theorem decVec_zeroV (hF : F.Valid) (D : ℕ) : decVec F.dec D (zeroV F D) = 0 := by
  funext i
  rw [decVec, zeroV, getD_map_range _ _ _ i.2, dec_rd_nil hF]
  rfl

theorem decMat_sqBlkL (hF : F.Valid) (n r : ℕ) (U : FMat) :
    decMat F.dec (r * n) (r * n) (sqBlkL F n r U) = lam r (decMat F.dec n n U) := by
  ext i s
  rw [decMat, sqBlkL, getD_getD_map_range _ _ _ _ i.2 s.2, lam_apply]
  have e : (i.divNat = s.divNat) ↔ ((i : ℕ) / n = (s : ℕ) / n) := by
    rw [Fin.ext_iff, Fin.coe_divNat, Fin.coe_divNat]
  by_cases h : (i : ℕ) / n = (s : ℕ) / n
  · rw [ite_eq_left h, ite_eq_left (e.2 h), dec_mulE hF, pow_two]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.1 h')), dec_rd_nil hF]

/-- `dec (qvalL M u)` is `uᵗ M u`; for `u` the row `l` of `U` it is `(U M Uᵗ)_{ll}`. -/
theorem dec_qvalL_row (hF : F.Valid) (n : ℕ) (Mt U : FMat) (l : Fin n) :
    F.dec (qvalL F n Mt (U.getD l [])) =
      (decMat F.dec n n U * decMat F.dec n n Mt * (decMat F.dec n n U)ᵀ) l l := by
  rw [qvalL, dec_dotE hF, decVec_mulVecR hF, conj_diag, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  simp only [decVec, decMat]
  ring

theorem divNat_blkE {n r : ℕ} (l : Fin n) (j : Fin r) :
    ((blkE (l, j) : Fin (r * n)) : ℕ) / n = j ∧ ((blkE (l, j) : Fin (r * n)) : ℕ) % n = l := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact l.elim0)
  simp only [blkE, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    finProdFinEquiv_apply_val]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt l.2, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.2]

/-- The semantic `dvec`: `((U A_j Uᵗ)_{ll} - (B_j)_{ll})` at `blkE (l, j)`. -/
def dvec {K : Type*} [CommRing K] {n r : ℕ} (A B : Fin r → Matrix (Fin n) (Fin n) K)
    (U : Matrix (Fin n) (Fin n) K) : Fin (r * n) → K := fun s =>
  (U * A (blkE.symm s).2 * Uᵀ) (blkE.symm s).1 (blkE.symm s).1 - B (blkE.symm s).2 (blkE.symm s).1
    (blkE.symm s).1

theorem dvec_blkE {K : Type*} [CommRing K] {n r : ℕ} (A B : Fin r → Matrix (Fin n) (Fin n) K)
    (U : Matrix (Fin n) (Fin n) K) (l : Fin n) (j : Fin r) :
    dvec A B U (blkE (l, j)) = (U * A j * Uᵀ) l l - B j l l := by
  simp [dvec]

theorem dvec_self {K : Type*} [CommRing K] {n r : ℕ} (G : Fin r → Matrix (Fin n) (Fin n) K) :
    dvec G G = cvec G := rfl

/-- The decoded matrices of a list. -/
noncomputable def decMats (n : ℕ) (As : List FMat) (r : ℕ) : Fin r → Matrix (Fin n) (Fin n) F.K :=
  fun j => decMat F.dec n n (As.getD j [])

theorem decVec_dvecL (hF : F.Valid) (h2 : F.p = 2) (n : ℕ) (As Bs : List FMat) (U : FMat) :
    decVec F.dec (Bs.length * n) (dvecL F n As Bs U) =
      dvec (decMats (F := F) n As Bs.length) (decMats (F := F) n Bs Bs.length)
        (decMat F.dec n n U) := by
  have hc : CharP F.K 2 := by
    have := Fact.mk hF.prime
    have := Fact.mk hF.irreducible
    rw [← h2]
    exact charP_of_injective_algebraMap (algebraMap (ZMod F.p) F.K).injective F.p
  funext s
  obtain ⟨⟨l, j⟩, rfl⟩ := blkE.surjective s
  rw [dvec_blkE, decVec, dvecL, getD_map_range _ _ _ (blkE (l, j)).2, dec_rd hF, dec_addE,
    (divNat_blkE l j).1, (divNat_blkE l j).2, dec_qvalL_row hF, CharTwo.sub_eq_add]
  rfl

/-! ### Matrices as permutations of the numbered vectors -/

section Perm

variable (hF : F.Valid) {n M : ℕ} (hM : M = F.p ^ (n * F.deg))

/-- The numbering of `F_q^n` by `Fin M`, `M = q^n` (`theta`). -/
noncomputable def thetaM : Fin M ≃ (Fin n → F.K) := (finCongr hM).trans (theta hF n)

theorem thetaM_apply (i : Fin M) :
    thetaM hF hM i = decVec F.dec n (ptL F n i) :=
  (decVec_ptL hF n (finCongr hM i)).symm

theorem thetaM_symm_val (v : Fin n → F.K) :
    (((thetaM hF hM).symm v : Fin M) : ℕ) = ((theta hF n).symm v : ℕ) := rfl

include hM in
/-- `permL U` lists the permutation `piHom U` of the numbered vectors. -/
theorem permRep_permL {Ul : FMat} {U : GL (Fin n) F.K} (hU : decMat F.dec n n Ul = U) :
    PermRep M (permL F n M Ul) (piHom (thetaM hF hM) U) := by
  refine ⟨by simp [permL], fun i => ?_⟩
  rw [permL, getD_map_range _ _ _ i.2, idxL_eq hF (reduced_mulVecR hF n n Ul _) hM.ge,
    decVec_mulVecR hF, hU, piHom_apply, thetaM_symm_val, ← thetaM_apply hF hM]

include hM in
/-- `matOfPermL` reads the matrix off its permutation of the numbered vectors. -/
theorem decMat_matOfPermL {w : List ℕ} {U : GL (Fin n) F.K}
    (hw : PermRep M w (piHom (thetaM hF hM) U)) :
    decMat F.dec n n (matOfPermL F n M w) = U := by
  ext i k
  rw [decMat, matOfPermL, getD_getD_map_range _ _ _ _ i.2 k.2]
  have hidx : idxL F.p M (eL F n k) = ((thetaM hF hM).symm (Pi.single k 1) : ℕ) := by
    rw [idxL_eq hF (reduced_eL hF n k) hM.ge, decVec_eL hF k.2, thetaM_symm_val]
  rw [hidx, hw.2, piHom_apply, Equiv.apply_symm_apply]
  have h2 := congrFun (thetaM_apply hF hM ((thetaM hF hM).symm
    ((U : Matrix (Fin n) (Fin n) F.K) *ᵥ Pi.single k 1))) i
  rw [Equiv.apply_symm_apply] at h2
  rw [mulVec_single_one] at h2 ⊢
  exact h2.symm

end Perm

end GroupIso.W5MTC
