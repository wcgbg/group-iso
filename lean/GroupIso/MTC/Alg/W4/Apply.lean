import GroupIso.MTC.Alg.Deg1Defs
import Mathlib.Algebra.CharP.Algebra
import GroupIso.MTC.Deg1Flag

/-!
# The action of a generator on a degree-`≤ 1` tensor module, on lists

Helpers for the proof of `thm:deg1`: the list-level action `applyL` of
`Deg1Defs.lean` decodes to the tensor module matrix `shapeMat` (`def:frobenius-twist`,
`def:contragredient-action`, `def:induced-tensor-quotient-action`), for tensor modules of degree
at most `1` (`decVec_applyL`), and `dimL` is the dimension of `Z` (`dimL_eq`).
-/

namespace GroupIso.W4MTC

open GroupIso.MTC.Alg GroupIso.FqLA Matrix

variable {F : FieldPres}

/-! ### Field arithmetic -/

theorem dec_powE (hF : F.Valid) (e : FElt) (k : ℕ) : F.dec (powE F e k) = F.dec e ^ k := by
  unfold powE
  induction k with
  | zero => simp [dec_rd hF, dec_one]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [powStepP]
    rw [dec_mulE hF, ih, pow_succ]

theorem dec_frobE (hF : F.Valid) (e : FElt) (r : ℕ) :
    F.dec (frobE F e r) = F.dec e ^ (F.p ^ r) := by
  unfold frobE
  induction r with
  | zero => simp [dec_rd hF]
  | succ r ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [frobStepP]
    rw [dec_powE hF, ih, ← pow_mul, pow_succ]

/-! ### Matrices of the factors -/

theorem decMat_frobMap (hF : F.Valid) (n : ℕ) (M : FMat) (r : ℕ) :
    decMat F.dec n n ((List.range n).map fun i => (List.range n).map fun k =>
      frobE F (entry M i k) r) = (decMat F.dec n n M).map (· ^ (F.p ^ r)) := by
  ext i k
  rw [decMat, getD_getD_map_range _ _ _ _ i.2 k.2, dec_frobE hF]
  rfl

theorem decMat_transposeL (n : ℕ) (A : FMat) :
    decMat F.dec n n (transposeL n A) = (decMat F.dec n n A)ᵀ := by
  ext i k
  rw [decMat, transposeL, getD_getD_map_range _ _ _ _ i.2 k.2]
  rfl

theorem decMat_factorL (hF : F.Valid) (n : ℕ) (dual : Bool) (twist : ℕ) (M : FMat)
    (hU : IsUnit (decMat F.dec n n M)) :
    decMat F.dec n n (factorL F n dual twist M) =
      (let T := (decMat F.dec n n M).map (· ^ (F.p ^ twist)); if dual then (T⁻¹)ᵀ else T) := by
  have := Fact.mk hF.irreducible
  have := Fact.mk hF.prime
  have hT : IsUnit ((decMat F.dec n n M).map (· ^ (F.p ^ twist))) := by
    have : CharP F.K F.p := charP_of_injective_algebraMap (algebraMap (ZMod F.p) F.K).injective _
    have e : (fun x : F.K => x ^ F.p ^ twist) = iterateFrobenius F.K F.p twist :=
      funext fun x => (iterateFrobenius_def F.p twist x).symm
    rw [e]
    exact hU.map (iterateFrobenius F.K F.p twist).mapMatrix
  cases dual with
  | false => simp only [factorL, Bool.false_eq_true, ↓reduceIte]; exact decMat_frobMap hF n M twist
  | true =>
    simp only [factorL, ↓reduceIte]
    rw [decMat_transposeL]
    congr 1
    refine decMat_invMat hF n _ ?_
    rw [decMat_frobMap hF]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hT)

/-! ### Components -/

/-- A component as tuples. -/
def compT (c : Component) : List (ℕ × Bool × ℕ) := c.map fun f => (f.idx, f.dual, f.twist)

theorem shapeT_cons (c : Component) (Z : TensorShape) : shapeT (c :: Z) = compT c :: shapeT Z :=
  rfl

theorem length_shapeT (Z : TensorShape) : (shapeT Z).length = Z.length := by simp [shapeT]

variable (dims : List ℕ)

/-- The dimension function of `dims`. -/
abbrev dd (i : ℕ) : ℕ := dims.getD i 0

theorem cdimL_eq {c : Component} (hc : c.length ≤ 1) : cdimL dims (compT c) = compDim (dd dims) c := by
  match c, hc with
  | [], _ => rfl
  | [f], _ => simp [cdimL, compT, compDim]
  | _ :: _ :: _, h => simp at h

theorem offL_cons_succ (c : List (ℕ × Bool × ℕ)) (S : ShapeT) (k : ℕ) :
    offL dims (c :: S) (k + 1) = cdimL dims c + offL dims S k := by
  simp only [offL, List.take_succ_cons, List.map_cons, sumL_eq, List.sum_cons]

theorem offL_zero (S : ShapeT) : offL dims S 0 = 0 := by simp [offL, sumL_eq]

theorem dimL_cons (c : List (ℕ × Bool × ℕ)) (S : ShapeT) :
    dimL dims (c :: S) = cdimL dims c + dimL dims S := by
  rw [dimL, List.length_cons, offL_cons_succ]
  rfl

theorem dimL_eq (Z : TensorShape) (hZ : ∀ c ∈ Z, c.length ≤ 1) :
    dimL dims (shapeT Z) = shapeDim (dd dims) Z := by
  induction Z with
  | nil => rfl
  | cons c Z ih =>
    rw [shapeT_cons, dimL_cons, cdimL_eq dims (hZ c List.mem_cons_self),
      ih fun c' hc' => hZ c' (List.mem_cons_of_mem _ hc')]
    rfl

theorem offL_eq (Z : TensorShape) (hZ : ∀ c ∈ Z, c.length ≤ 1) (k : ℕ) :
    offL dims (shapeT Z) k = GroupIso.MTC.offset (dd dims) Z k := by
  rw [offL, sumL_eq, GroupIso.MTC.offset, shapeT, ← List.map_take, List.map_map]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  exact cdimL_eq dims (hZ c (List.mem_of_mem_take hc))

theorem applyL_cons (rep : List FMat) (c : List (ℕ × Bool × ℕ)) (S : ShapeT) (z : FVec) :
    applyL F dims (c :: S) rep z =
      compApplyL F dims rep c (z.take (cdimL dims c)) ++
        applyL F dims S rep (z.drop (cdimL dims c)) := by
  simp only [applyL, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
    List.flatMap_map, List.getD_cons_zero, List.getD_cons_succ, offL_zero, List.drop_zero,
    offL_cons_succ, List.drop_drop]

theorem length_compApplyL (rep : List FMat) (c : List (ℕ × Bool × ℕ)) (v : FVec) :
    (compApplyL F dims rep c v).length = cdimL dims c := by
  unfold compApplyL cdimL
  split_ifs <;> simp [mulVecR]

/-! ### Decoding -/

theorem decVec_append (a b : ℕ) (u w : FVec) (hu : u.length = a) :
    decVec F.dec (a + b) (u ++ w) = Fin.append (decVec F.dec a u) (decVec F.dec b w) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    simp only [decVec, Fin.val_castAdd]
    rw [List.getD_append _ _ _ _ (by omega)]
  | right i =>
    rw [Fin.append_right]
    simp only [decVec, Fin.val_natAdd]
    rw [List.getD_append_right _ _ _ _ (by omega), hu, Nat.add_sub_cancel_left]

theorem decVec_take (a : ℕ) (z : FVec) (b : ℕ) :
    decVec F.dec a (z.take a) = fun i => decVec F.dec (a + b) z (Fin.castAdd b i) := by
  funext i
  simp only [decVec, Fin.val_castAdd]
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.2, ← List.getD_eq_getElem?_getD]

theorem decVec_drop (a b : ℕ) (z : FVec) :
    decVec F.dec b (z.drop a) = fun i => decVec F.dec (a + b) z (Fin.natAdd a i) := by
  funext i
  simp only [decVec, Fin.val_natAdd]
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

theorem blockSum_mulVec {K : Type*} [CommRing K] {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (v : Fin (a + b) → K) :
    blockSum A B *ᵥ v = Fin.append (A *ᵥ fun i => v (Fin.castAdd b i))
      (B *ᵥ fun i => v (Fin.natAdd a i)) := by
  funext i
  simp only [mulVec, dotProduct, Fin.sum_univ_add]
  induction i using Fin.addCases with
  | left i => simp [blockSum, Fin.append_left, mulVec, dotProduct]
  | right i => simp [blockSum, Fin.append_right, mulVec, dotProduct]

theorem kron_one_mulVec {K : Type*} [CommRing K] {a : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (v : Fin (a * 1) → K) (i : Fin (a * 1)) :
    (kron A (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ v) i =
      (A *ᵥ fun j => v (Fin.cast (mul_one a).symm j)) (Fin.cast (mul_one a) i) := by
  have hc : ∀ j : Fin (a * 1), finProdFinEquiv.symm j = (Fin.cast (mul_one a) j, 0) := by
    intro j
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext
    simp [finProdFinEquiv]
  simp only [kron, mulVec, dotProduct, reindex_apply, submatrix_apply, kroneckerMap_apply,
    one_apply_eq, mul_one, hc]
  refine Fintype.sum_equiv (Fin.castOrderIso (mul_one a)).toEquiv _ _ fun j => ?_
  simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
  rfl

variable (rep : List FMat) (M : (i : ℕ) → Matrix (Fin (dd dims i)) (Fin (dd dims i)) F.K)

theorem decVec_compApplyL (hF : F.Valid)
    (hM : ∀ i, decMat F.dec (dd dims i) (dd dims i) (rep.getD i []) = M i)
    (hU : ∀ i, IsUnit (M i)) (c : Component) (hc : c.length ≤ 1) (v : FVec) :
    decVec F.dec (compDim (dd dims) c) (compApplyL F dims rep (compT c) v) =
      compMat F.p (dd dims) M c *ᵥ decVec F.dec (compDim (dd dims) c) v := by
  match c, hc with
  | [], _ =>
    funext i
    have hi : (i : ℕ) = 0 := by have := i.2; simp [compDim] at this; omega
    simp [compApplyL, compT, decVec, hi, dec_rd hF, compMat]
  | [f], _ =>
    funext i
    have key := kron_one_mulVec (factorMat F.p (dd dims) M f)
      (decVec F.dec (compDim (dd dims) [f]) v) i
    refine Eq.trans ?_ key.symm
    simp only [compApplyL, compT, List.map_cons, List.map_nil, List.headD_cons]
    have e := decVec_mulVecR hF (dd dims f.idx) (dd dims f.idx)
      (factorL F (dd dims f.idx) f.dual f.twist (rep.getD f.idx [])) v
    have e2 := congrFun e (Fin.cast (mul_one _) i)
    rw [decMat_factorL hF _ _ _ _ (by rw [hM]; exact hU _), hM] at e2
    exact e2
  | _ :: _ :: _, h => simp at h

theorem decVec_applyL (hF : F.Valid)
    (hM : ∀ i, decMat F.dec (dd dims i) (dd dims i) (rep.getD i []) = M i)
    (hU : ∀ i, IsUnit (M i)) (Z : TensorShape) (hZ : ∀ c ∈ Z, c.length ≤ 1) (z : FVec) :
    decVec F.dec (shapeDim (dd dims) Z) (applyL F dims (shapeT Z) rep z) =
      shapeMat F.p (dd dims) M Z *ᵥ decVec F.dec (shapeDim (dd dims) Z) z := by
  induction Z generalizing z with
  | nil =>
    funext i
    exact i.elim0
  | cons c Z ih =>
    have hc := hZ c List.mem_cons_self
    have hZ' : ∀ c' ∈ Z, c'.length ≤ 1 := fun c' hc' => hZ c' (List.mem_cons_of_mem _ hc')
    show decVec F.dec (compDim (dd dims) c + shapeDim (dd dims) Z) _ =
      blockSum (compMat F.p (dd dims) M c) (shapeMat F.p (dd dims) M Z) *ᵥ
        decVec F.dec (compDim (dd dims) c + shapeDim (dd dims) Z) z
    rw [shapeT_cons, applyL_cons, cdimL_eq dims hc,
      decVec_append _ _ _ _ (by rw [length_compApplyL, cdimL_eq dims hc]), blockSum_mulVec,
      decVec_compApplyL dims rep M hF hM hU c hc, ih hZ', decVec_take _ _ (shapeDim (dd dims) Z),
      decVec_drop]

end GroupIso.W4MTC
