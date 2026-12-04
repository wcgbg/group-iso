import GroupIso.MTC.Alg.W7.Defs
import GroupIso.MTC.Alg.W6.Blocks
import GroupIso.MTC.Leaves.SSQGlueSpec

/-!
# One radical layer of the lifting: decoding the list routines

The list routines of `Defs.lean` decode to the operations of `E = M(n, q) × M(n, q)`:
sums, scalar multiples, products and inverses of pairs (`decPair_addP`, `decPair_mulP`, …), the
twist `z ↦ (g⁻¹)^* z g⁻¹` and the cocycle `(g⁻¹)^* g⁻¹ - 1` (`decPair_twL`, `decPair_cRawL`),
the coordinates `ofE` of `E` (`decVec_pairToVec`), and the block-diagonal embedding
`blkHom : E → M(2n, q)` (`decMat_blkL`, `decPair_unblkL`).
-/

namespace GroupIso.W7MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.FqLA Matrix

variable {F : FieldPres} (hF : F.Valid)

/-! ### The block-diagonal embedding -/

section Blk

variable {K : Type*} [CommRing K] {n : ℕ}

theorem tl_blk (P Q R S : Matrix (Fin n) (Fin n) K) : tl (blk P Q R S) = P := by
  ext r c; exact blk_apply_cc P Q R S r c

theorem br_blk (P Q R S : Matrix (Fin n) (Fin n) K) : br (blk P Q R S) = S := by
  ext r c; exact blk_apply_nn P Q R S r c

/-- `(U, V) ↦ diag(U, V)`, a ring homomorphism. -/
def blkHom : E n K →+* Matrix (Fin (n + n)) (Fin (n + n)) K where
  toFun z := blk z.1 0 0 z.2
  map_one' := blk_one
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, blk_mul, mul_zero, zero_mul, add_zero, zero_add]
  map_zero' := by
    show blk 0 0 0 0 = 0
    rw [blk, fromBlocks_zero, map_zero]
  map_add' a b := by
    show blk (a.1 + b.1) 0 0 (a.2 + b.2) = blk a.1 0 0 a.2 + blk b.1 0 0 b.2
    rw [blk, blk, blk, ← map_add, fromBlocks_add, add_zero]

theorem blkHom_apply (z : E n K) : blkHom z = blk z.1 0 0 z.2 := rfl

theorem blkHom_injective : Function.Injective (blkHom : E n K →+* _) := by
  intro a b h
  obtain ⟨h1, -, -, h4⟩ := blk_inj.1 h
  exact Prod.ext h1 h4

/-- The units of `E` in `GL(2n)`. -/
def blkU : (E n K)ˣ →* GL (Fin (n + n)) K := Units.map (blkHom : E n K →+* _).toMonoidHom

theorem blkU_val (u : (E n K)ˣ) : ((blkU u : GL (Fin (n + n)) K) : Matrix _ _ K) =
    blk (u : E n K).1 0 0 (u : E n K).2 := rfl

theorem blkU_injective : Function.Injective (blkU : (E n K)ˣ →* GL (Fin (n + n)) K) := by
  intro a b h
  exact Units.ext (blkHom_injective (congrArg Units.val h))

end Blk

/-! ### Decoding -/

section Dec

variable {n : ℕ}

include hF in
theorem decMat_addML (A B : FMat) :
    decMat F.dec n n (addML F n A B) = decMat F.dec n n A + decMat F.dec n n B := by
  ext r c
  rw [decMat, addML, getD_getD_map_range _ _ _ _ r.2 c.2, dec_rd hF, dec_addE]
  rfl

include hF in
theorem decMat_scaleML (t : FElt) (A : FMat) :
    decMat F.dec n n (scaleML F n t A) = F.dec t • decMat F.dec n n A := by
  ext r c
  rw [decMat, scaleML, getD_getD_map_range _ _ _ _ r.2 c.2, dec_mulE hF]
  rfl

include hF in
theorem decPair_addP (a b : FPair) :
    decPair F.dec n (addP F n a b) = decPair F.dec n a + decPair F.dec n b := by
  simp only [addP, decPair, decMat_addML hF, Prod.mk_add_mk]

include hF in
theorem decPair_mulP (a b : FPair) :
    decPair F.dec n (mulP F n a b) = decPair F.dec n a * decPair F.dec n b := by
  simp only [mulP, decPair, decMat_matMul hF, Prod.mk_mul_mk]

include hF in
theorem decPair_oneP : decPair F.dec n (oneP F n) = 1 := by
  simp only [oneP, decPair, decMat_idMat hF]
  rfl

include hF in
theorem decPair_scaleP (t : FElt) (a : FPair) :
    decPair F.dec n (scaleP F n t a) = F.dec t • decPair F.dec n a := by
  simp only [scaleP, decPair, decMat_scaleML hF, Prod.smul_mk]

include hF in
theorem decPair_invP {a : FPair} {u : (E n F.K)ˣ} (hu : decPair F.dec n a = u) :
    decPair F.dec n (invP F n a) = ((u⁻¹ : (E n F.K)ˣ) : E n F.K) := by
  have h1 : (decPair F.dec n a).1 * ((u⁻¹ : (E n F.K)ˣ) : E n F.K).1 = 1 := by
    rw [hu, ← Prod.fst_mul, Units.mul_inv]; rfl
  have h2 : (decPair F.dec n a).2 * ((u⁻¹ : (E n F.K)ˣ) : E n F.K).2 = 1 := by
    rw [hu, ← Prod.snd_mul, Units.mul_inv]; rfl
  exact Prod.ext (decMat_invMat hF n a.1 h1) (decMat_invMat hF n a.2 h2)

include hF in
/-- `twL g z` decodes to `(g⁻¹)^* z g⁻¹`. -/
theorem decPair_twL {g : FPair} {u : (E n F.K)ˣ} (hu : decPair F.dec n g = u) (z : FPair) :
    decPair F.dec n (twL F n g z) = estar n F.K ((u⁻¹ : (E n F.K)ˣ) : E n F.K) *
      decPair F.dec n z * ((u⁻¹ : (E n F.K)ˣ) : E n F.K) := by
  simp only [twL, decPair_mulP hF, decPair_starPairL, decPair_invP hF hu]

include hF in
/-- In characteristic two, `cRawL g` decodes to `(g⁻¹)^* g⁻¹ - 1`. -/
theorem decPair_cRawL [CharP F.K 2] {g : FPair} {u : (E n F.K)ˣ} (hu : decPair F.dec n g = u) :
    decPair F.dec n (cRawL F n g) = estar n F.K ((u⁻¹ : (E n F.K)ˣ) : E n F.K) *
      ((u⁻¹ : (E n F.K)ˣ) : E n F.K) - 1 := by
  have h2 : (2 : E n F.K) = 0 := by
    have h : ((2 : ℕ) : E n F.K) = 0 := by
      rw [← map_natCast (algebraMap F.K (E n F.K)), CharP.cast_eq_zero, map_zero]
    exact_mod_cast h
  simp only [cRawL, decPair_addP hF, decPair_mulP hF, decPair_starPairL, decPair_invP hF hu,
    decPair_oneP hF]
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (show (1 : E n F.K) + 1 = 0 by
    rw [one_add_one_eq_two, h2])]

include hF in
/-- In characteristic two, `deltaL h w` decodes to `(w⁻¹)^* h w⁻¹ - 1`. -/
theorem decPair_deltaL [CharP F.K 2] (h : FPair) {w : FPair} {u : (E n F.K)ˣ}
    (hu : decPair F.dec n w = u) :
    decPair F.dec n (deltaL F n h w) = estar n F.K ((u⁻¹ : (E n F.K)ˣ) : E n F.K) *
      decPair F.dec n h * ((u⁻¹ : (E n F.K)ˣ) : E n F.K) - 1 := by
  have h2 : (2 : E n F.K) = 0 := by
    have h : ((2 : ℕ) : E n F.K) = 0 := by
      rw [← map_natCast (algebraMap F.K (E n F.K)), CharP.cast_eq_zero, map_zero]
    exact_mod_cast h
  simp only [deltaL, decPair_addP hF, decPair_mulP hF, decPair_starPairL, decPair_invP hF hu,
    decPair_oneP hF]
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (show (1 : E n F.K) + 1 = 0 by
    rw [one_add_one_eq_two, h2])]

/-- `pairToVec` decodes to the coordinates `ofE`. -/
theorem decVec_pairToVec {K : Type*} [CommRing K] (dec : FElt → K) (P : FPair) :
    decVec dec (n * n + n * n) (pairToVec n P) = ofE (decPair dec n P) := by
  funext c
  rw [decVec, pairToVec, getD_map_range _ _ _ c.2, ofE]
  by_cases hc : (c : ℕ) < n * n
  · simp only [hc, ↓reduceIte, ↓reduceDIte]; rfl
  · simp only [hc, ↓reduceIte, ↓reduceDIte]; rfl

theorem decMat_blkL {K : Type*} [CommRing K] (dec : FElt → K) (hdec : dec [] = 0) (P : FPair) :
    decMat dec (n + n) (n + n) (blkL n P) = blkHom (decPair dec n P) := by
  rw [blkHom_apply]
  ext r c
  rw [decMat, blkL, getD_getD_map_range _ _ _ _ r.2 c.2]
  refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;>
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
  · rw [blk_apply_cc]
    simp [decPair, decMat, entry]
  · rw [blk_apply_cn]
    simp [hdec]
  · rw [blk_apply_nc]
    simp [hdec, not_le.2 c.2]
  · rw [blk_apply_nn]
    simp [decPair, decMat, entry]

theorem decPair_unblkL {K : Type*} [CommRing K] (dec : FElt → K) (M : FMat) :
    decPair dec n (unblkL n M) = (tl (decMat dec (n + n) (n + n) M),
      br (decMat dec (n + n) (n + n) M)) := by
  refine Prod.ext ?_ ?_ <;> ext r c
  · simp only [decPair, unblkL, decMat, getD_getD_map_range _ _ _ _ r.2 c.2, tl, entry,
      Fin.val_castAdd]
  · simp only [decPair, unblkL, decMat, getD_getD_map_range _ _ _ _ r.2 c.2, br, entry,
      Fin.val_natAdd]

end Dec

end GroupIso.W7MTC
