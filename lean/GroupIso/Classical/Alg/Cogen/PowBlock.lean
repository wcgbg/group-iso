import GroupIso.Classical.Alg.ReprRed
import GroupIso.Classical.Alg.Cogen.PowBase

/-!
# Block coordinates of powers

The `s`-th power of a presented subquotient (`powQ`, `powOut`) lives in `F_p^{s n}`, where entry
`i` is entry `i % n` of block `i / n` (`finProdFinEquiv`). This file gives the block structure
(`blkPow`, a `PowData`), the block-diagonal matrices (`blkMat`, `blkGL`), and identifies the list
constructions of `ReprRed.lean` with them: `decMat_blockDiagL`, `decVec_blockVecL`,
`matMap_blockRowsL`, and the numerator and denominator of `powQ` (`numOf_powQ`, `denOf_powQ`).
-/

namespace GroupIso.Classical.W3Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg

section Block

variable {R : Type*} [CommRing R] (s : ℕ)

/-- Block `k` of a vector of `R^{s n}`. -/
def blkGet (n : ℕ) (k : Fin s) : (Fin (s * n) → R) →ₗ[R] (Fin n → R) where
  toFun v j := v (finProdFinEquiv (k, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The vector of `R^{s n}` with block `k` equal to `x` and the other blocks zero. -/
def blkPut (n : ℕ) (k : Fin s) : (Fin n → R) →ₗ[R] (Fin (s * n) → R) where
  toFun x i := if (finProdFinEquiv.symm i).1 = k then x (finProdFinEquiv.symm i).2 else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem blkGet_apply (n : ℕ) (k : Fin s) (v : Fin (s * n) → R) (j : Fin n) :
    blkGet s n k v j = v (finProdFinEquiv (k, j)) := rfl

theorem blkGet_blkPut (n : ℕ) (k l : Fin s) (x : Fin n → R) :
    blkGet s n k (blkPut s n l x) = if k = l then x else 0 := by
  funext j
  simp only [blkGet, blkPut, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  split_ifs <;> simp

theorem sum_blkPut_blkGet (n : ℕ) (v : Fin (s * n) → R) :
    ∑ k, blkPut s n k (blkGet s n k v) = v := by
  funext i
  simp only [Finset.sum_apply, blkPut, blkGet, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (finProdFinEquiv.symm i).1
    (fun k _ hk => ite_eq_right_iff.2 fun h => absurd h.symm hk)
    (by simp)]
  simp only [ite_true, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The block structure of `R^{s n}`. -/
def blkPow (n : ℕ) : PowData s (Fin n → R) (Fin (s * n) → R) where
  get k := (blkGet s n k).toAddMonoidHom
  put k := (blkPut s n k).toAddMonoidHom
  get_put k l x := blkGet_blkPut s n k l x
  sum_put_get v := sum_blkPut_blkGet s n v

theorem blkPow_get (n : ℕ) (k : Fin s) (v : Fin (s * n) → R) :
    (blkPow (R := R) s n).get k v = blkGet s n k v := rfl

theorem blkPow_put (n : ℕ) (k : Fin s) (x : Fin n → R) :
    (blkPow (R := R) s n).put k x = blkPut s n k x := rfl

theorem blk_ext {n : ℕ} {v w : Fin (s * n) → R} (h : ∀ k, blkGet s n k v = blkGet s n k w) :
    v = w :=
  (blkPow s n).ext_get h

/-- The block-diagonal matrix with `s` copies of `M`. -/
def blkMat {r c : ℕ} (M : Matrix (Fin r) (Fin c) R) : Matrix (Fin (s * r)) (Fin (s * c)) R :=
  Matrix.of fun i j => if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
    M (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 else 0

theorem blkGet_mulVec {r c : ℕ} (M : Matrix (Fin r) (Fin c) R) (v : Fin (s * c) → R)
    (k : Fin s) : blkGet s r k (blkMat s M *ᵥ v) = M *ᵥ blkGet s c k v := by
  funext x
  simp only [blkGet, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, blkMat, of_apply,
    Equiv.symm_apply_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single k (fun k' _ hk => by simp [Ne.symm hk]) (by simp)]
  simp

theorem blkMat_mulVec_blkPut {r c : ℕ} (M : Matrix (Fin r) (Fin c) R) (k : Fin s)
    (x : Fin c → R) : blkMat s M *ᵥ blkPut s c k x = blkPut s r k (M *ᵥ x) :=
  blk_ext s fun l => by
    rw [blkGet_mulVec, blkGet_blkPut, blkGet_blkPut]
    split_ifs <;> simp

theorem blkMat_mul {r c e : ℕ} (M : Matrix (Fin r) (Fin c) R) (N : Matrix (Fin c) (Fin e) R) :
    blkMat s (M * N) = blkMat s M * blkMat s N := by
  refine ext_of_mulVec_single fun i => blk_ext s fun k => ?_
  rw [← mulVec_mulVec, blkGet_mulVec, blkGet_mulVec, blkGet_mulVec, mulVec_mulVec]

theorem blkMat_one (r : ℕ) : blkMat s (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  refine ext_of_mulVec_single fun i => blk_ext s fun k => ?_
  rw [blkGet_mulVec, one_mulVec, one_mulVec]

/-- Block-diagonal matrices, as a monoid homomorphism. -/
def blkMatHom (r : ℕ) : Matrix (Fin r) (Fin r) R →* Matrix (Fin (s * r)) (Fin (s * r)) R where
  toFun := blkMat s
  map_one' := blkMat_one s r
  map_mul' M N := blkMat_mul s M N

/-- Block-diagonal invertible matrices. -/
def blkGL (r : ℕ) : GL (Fin r) R →* GL (Fin (s * r)) R := Units.map (blkMatHom s r)

theorem blkGL_val (r : ℕ) (g : GL (Fin r) R) :
    ((blkGL s r g : GL _ R) : Matrix (Fin (s * r)) (Fin (s * r)) R) = blkMat s (g : Matrix _ _ R) :=
  rfl

end Block

/-! ### The list constructions -/

section Lists

variable (s : ℕ)

theorem finProd_val_div {r : ℕ} (k : Fin s) (x : Fin r) :
    ((finProdFinEquiv (k, x) : Fin (s * r)) : ℕ) / r = k := by
  rw [finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero fun h =>
    (h ▸ x.2 : x.1 < 0).not_ge (Nat.zero_le _)), Nat.div_eq_of_lt x.2, zero_add]

theorem finProd_val_mod {r : ℕ} (k : Fin s) (x : Fin r) :
    ((finProdFinEquiv (k, x) : Fin (s * r)) : ℕ) % r = x := by
  rw [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2]

theorem decFp_nil (p : ℕ) : decFp p [] = 0 := by simp [decFp]

theorem decMat_blockDiagL (p r c : ℕ) (A : FMat) :
    decMat (decFp p) (s * r) (s * c) (blockDiagL s r c A) = blkMat s (decMat (decFp p) r c A) := by
  ext i j
  obtain ⟨⟨k, x⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨k', y⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hi := (finProdFinEquiv (k, x)).2
  have hj := (finProdFinEquiv (k', y)).2
  simp only [decMat, blkMat, of_apply, Equiv.symm_apply_apply, blockDiagL,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_range hj, Option.map_some, Option.getD_some, finProd_val_div, finProd_val_mod]
  by_cases hk : k = k'
  · subst hk; simp
  · have : (k : ℕ) ≠ k' := fun h => hk (Fin.ext h)
    simp [hk, this, decFp_nil]

theorem decVec_blockVecL (p n i : ℕ) (hi : i < s) (v : FVec) :
    decVec (decFp p) (s * n) (blockVecL s n i v) = blkPut s n ⟨i, hi⟩ (decVec (decFp p) n v) := by
  funext j
  obtain ⟨⟨k, x⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hj := (finProdFinEquiv (k, x)).2
  simp only [decVec, blockVecL, blkPut, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some, finProd_val_div, finProd_val_mod]
  by_cases hk : (k : ℕ) = i
  · have : k = ⟨i, hi⟩ := Fin.ext hk
    subst this; simp
  · have : k ≠ ⟨i, hi⟩ := fun h => hk (by rw [h])
    simp [hk, this, decFp_nil]

theorem decMat_blockRowsL (p n m : ℕ) (i : Fin s) (X : FMat) (w : Fin m → ZMod p) :
    decMat (decFp p) (s * n) m (blockRowsL s n i X) *ᵥ w =
      blkPut s n i (decMat (decFp p) n m X *ᵥ w) := by
  funext j
  obtain ⟨⟨k, x⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hj := (finProdFinEquiv (k, x)).2
  simp only [mulVec, dotProduct, decMat, blockRowsL, blkPut, LinearMap.coe_mk,
    AddHom.coe_mk, Equiv.symm_apply_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some, finProd_val_div, finProd_val_mod]
  by_cases hk : k = i
  · subst hk; simp
  · have : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
    simp [hk, this, decFp_nil]

variable {p : ℕ}

/-- The span of the block copies of the listed vectors is the power of their span. -/
theorem spanVecs_pow (n : ℕ) (A : List FVec) :
    (spanVecs (decFp p) (s * n) ((List.range s).flatMap fun i =>
      A.map (blockVecL s n i))).toAddSubgroup =
      (blkPow s n).sub (spanVecs (decFp p) n A).toAddSubgroup := by
  set T : Submodule (ZMod p) (Fin (s * n) → ZMod p) :=
    ⨅ k, (spanVecs (decFp p) n A).comap (blkGet s n k) with hT
  have hTsub : T.toAddSubgroup = (blkPow s n).sub (spanVecs (decFp p) n A).toAddSubgroup := by
    ext y
    simp [T, PowData.mem_sub, Submodule.mem_iInf, blkPow_get]
  have hEq : spanVecs (decFp p) (s * n) ((List.range s).flatMap fun i =>
      A.map (blockVecL s n i)) = T := by
    refine le_antisymm (Submodule.span_le.2 ?_) (fun y hy => ?_)
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨i, hi, hiw⟩ := List.mem_flatMap.1 hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hiw
      have hi' : i < s := List.mem_range.1 hi
      rw [decVec_blockVecL s p n i hi' v]
      refine (Submodule.mem_iInf _).2 fun k => ?_
      rw [Submodule.mem_comap, blkGet_blkPut]
      split_ifs
      · exact Submodule.subset_span ⟨v, hv, rfl⟩
      · exact zero_mem _
    · rw [← sum_blkPut_blkGet s n y]
      refine sum_mem fun k _ => ?_
      have hk : blkGet s n k y ∈ spanVecs (decFp p) n A := (Submodule.mem_iInf _).1 hy k
      have hmap : (spanVecs (decFp p) n A).map (blkPut s n k) ≤ spanVecs (decFp p) (s * n)
          ((List.range s).flatMap fun i => A.map (blockVecL s n i)) := by
        rw [spanVecs, Submodule.map_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨blockVecL s n k v, List.mem_flatMap.2 ⟨k, List.mem_range.2 k.2,
          List.mem_map.2 ⟨v, hv, rfl⟩⟩, decVec_blockVecL s p n k k.2 v⟩
      exact hmap ⟨_, hk, rfl⟩
  rw [hEq, hTsub]

end Lists

end GroupIso.Classical.W3Cogen
