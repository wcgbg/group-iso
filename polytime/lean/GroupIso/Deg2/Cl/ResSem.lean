import GroupIso.Deg2.Cl.ResPolyTime

/-!
# Step C5: decoding the residual instance

Decoding lemmas for the list-level pieces of the residual instance (`Cl/ResDefs.lean`) against
Mathlib matrices over `F_p`: the affine matrices (`decMat_affP`, `decVec_extP`), the block
structure of the coordinates of `ker π` (`kOff_eq_boff`, `kDim_eq_sum`), the block-diagonal
action (`decMat_resL`), the columns of the embedding (`decVec_kerCols`) and the coordinates
(`crdL_spec`).
-/

namespace GroupIso.Deg2.Cl

open Matrix GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3
  GroupIso.GroupIsoSec.ModAlg GroupIso.Classical

/-! ### Lists -/

theorem sum_map_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (K : ℕ) :
    ((List.range K).map g).sum = ∑ i ∈ Finset.range K, g i := by
  induction K with
  | zero => simp
  | succ K ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The entry `Σ_{i < e} len i + j` of a concatenation of lists of lengths `len i`. -/
theorem getD_flatMap_range {α : Type*} (f : ℕ → List α) (len : ℕ → ℕ)
    (hf : ∀ e, (f e).length = len e) (d : α) :
    ∀ (K e j : ℕ), e < K → j < len e →
      ((List.range K).flatMap f).getD (∑ i ∈ Finset.range e, len i + j) d = (f e).getD j d
  | 0, _, _, he, _ => absurd he (Nat.not_lt_zero _)
  | K + 1, e, j, he, hj => by
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
    · have hlen : ∑ i ∈ Finset.range e, len i + j < ((List.range K).flatMap f).length := by
        rw [List.length_flatMap]
        have : ∑ i ∈ Finset.range e, len i + j < ∑ i ∈ Finset.range K, len i := by
          calc ∑ i ∈ Finset.range e, len i + j < ∑ i ∈ Finset.range (e + 1), len i := by
                rw [Finset.sum_range_succ]; omega
            _ ≤ ∑ i ∈ Finset.range K, len i :=
                Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        have e2 : ((List.range K).map fun a => (f a).length).sum = ∑ i ∈ Finset.range K, len i := by
          rw [sum_map_range]; simp [hf]
        rw [e2]; exact this
      rw [List.getD_append _ _ _ _ hlen]
      exact getD_flatMap_range f len hf d K e j he hj
    · have hlen : ((List.range e).flatMap f).length = ∑ i ∈ Finset.range e, len i := by
        rw [List.length_flatMap, sum_map_range]
        simp [hf]
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left]
      simp

theorem length_flatMap_range {α : Type*} (f : ℕ → List α) (len : ℕ → ℕ)
    (hf : ∀ e, (f e).length = len e) (K : ℕ) :
    ((List.range K).flatMap f).length = ∑ i ∈ Finset.range K, len i := by
  rw [List.length_flatMap, sum_map_range]
  simp [hf]

/-! ### Affine matrices and points -/

section Decode

variable {p : ℕ} [hp : Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v

theorem decMat_affP (D : ℕ) (L : FMat) (c : FVec) :
    decMat (decFp p) (D + 1) (D + 1) (affP p D L c) =
      MTC.Alg.affMat (decMat (decFp p) D D L) (decVec (decFp p) D c) := by
  ext i j
  simp only [decMat, affP, MTC.Alg.affMat, decVec]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2, decFp_singleton, cast_md]
  by_cases hi : (i : ℕ) < D <;> by_cases hj : (j : ℕ) < D <;>
    simp only [hi, hj, ↓reduceIte, ↓reduceDIte] <;> first | rfl | simp

theorem decVec_extP (D : ℕ) (x : FVec) :
    decVec (decFp p) (D + 1) (extP p D x) = MTC.Alg.ext (decVec (decFp p) D x) := by
  funext i
  simp only [decVec, extP, MTC.Alg.ext]
  rw [getD_map_range _ _ i.2, decFp_singleton, cast_md]
  by_cases hi : (i : ℕ) < D <;> simp only [hi, ↓reduceIte, ↓reduceDIte] <;> first | rfl | simp

omit hp in
theorem decVec_headP (D : ℕ) (v : FVec) :
    decVec (decFp p) D (headP D v) = MTC.Alg.pr (decVec (decFp p) (D + 1) v) := by
  funext i
  simp only [decVec, headP, MTC.Alg.pr]
  rw [getD_map_range _ _ i.2]

theorem decVec_iotaDiff (D dI : ℕ) (iota : FMat) (z x : FVec) :
    decVec (decFp p) dI (iotaDiff p D dI iota z x) =
      decMat (decFp p) dI D iota *ᵥ
        (MTC.Alg.pr (decVec (decFp p) (D + 1) z) - decVec (decFp p) D x) := by
  rw [iotaDiff, decVec_matVecR, decVec_vecAddP, decVec_vecNegP, decVec_headP, sub_eq_add_neg]

omit hp in
theorem decMat_trP (n : ℕ) (A : FMat) :
    decMat (decFp p) n n (trP n A) = (decMat (decFp p) n n A)ᵀ := by
  ext i j
  simp only [decMat, trP, Matrix.transpose_apply]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2]
  rfl

end Decode

/-! ### The block structure of the coordinates of `ker π` -/

section Blocks

variable (dims : List ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat))

/-- The block sizes `m_λ dim U_λ`. -/
abbrev nK (e : Fin ker.length) : ℕ := kN dims (ker.getD e ks0)

/-- The multiplicities `m_λ`. -/
abbrev muK (e : Fin ker.length) : ℕ := kMu ker e

/-- The dimensions `dim U_λ`. -/
abbrev udK (e : Fin ker.length) : ℕ := kU dims (kTy ker e)

theorem nK_eq (e : Fin ker.length) : nK dims ker e = muK ker e * udK dims ker e := rfl

theorem nn_nK (i : ℕ) : nn (nK dims ker) i = kN dims (ker.getD i ks0) := by
  unfold nn
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [kN]

theorem sum_take_map (f : (Option (ℕ × Bool) × ℕ × FMat) → ℕ) (hf : f ks0 = 0) (e : ℕ) :
    ((ker.take e).map f).sum = ∑ i ∈ Finset.range e, f (ker.getD i ks0) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ← ih, List.take_add_one, List.map_append, List.sum_append]
    by_cases he : e < ker.length
    · rw [List.getElem?_eq_getElem he, List.getD_eq_getElem _ _ he]
      simp
    · rw [List.getElem?_eq_none (by omega), List.getD_eq_default _ _ (by omega), hf]
      simp

theorem kOff_eq (e : ℕ) : kOff dims ker e = boff (nK dims ker) e := by
  rw [kOff, MTC.Alg.sumL_eq, boff, sum_take_map ker (kN dims) (by simp [kN])]
  exact Finset.sum_congr rfl fun i _ => (nn_nK dims ker i).symm

theorem kDim_eq : ∑ e, nK dims ker e = kDim dims ker := by
  have h := kOff_eq dims ker ker.length
  rw [kOff, List.take_length] at h
  rw [kDim, h, boff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nn, dite_eq_left i.2]

end Blocks

/-! ### The block-diagonal action and the columns of the embedding -/

section BlockDecode

variable {p : ℕ} [hp : Fact p.Prime] (dims : List ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat))

theorem nn_lt {e : Fin ker.length} (j : Fin (nK dims ker e)) : (j : ℕ) < nn (nK dims ker) e := by
  rw [nn, dite_eq_left e.2]; exact j.2

theorem udK_pos {e : Fin ker.length} (j : Fin (nK dims ker e)) : 0 < udK dims ker e := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have h1 := j.2
  have h2 := nK_eq dims ker e
  rw [h, mul_zero] at h2
  omega

/-- The rows of a concatenation of blocks of lengths `nK`. -/
theorem getD_bτ {α : Type*} (f : ℕ → List α) (hf : ∀ e, (f e).length = kN dims (ker.getD e ks0))
    (d : α) (a : (e : Fin ker.length) × Fin (nK dims ker e)) :
    ((List.range ker.length).flatMap f).getD (bτ (nK dims ker) (kDim_eq dims ker) a) d =
      (f a.1).getD a.2 d := by
  rw [bτ_val, boff]
  exact getD_flatMap_range f (nn (nK dims ker)) (fun e => by rw [hf, nn_nK]) d ker.length a.1 a.2
    a.1.2 (nn_lt dims ker a.2)

theorem decMat_resL (Ms : List FMat) :
    decMat (decFp p) (kDim dims ker) (kDim dims ker) (resL p dims ker Ms) =
      bdiag (nK dims ker) (kDim_eq dims ker) (copyBlk (nK dims ker) (nK_eq dims ker)
        (fun e => decMat (decFp p) (udK dims ker e) (udK dims ker e)
          (tyMat p dims Ms (kTy ker e)))) := by
  ext r c
  obtain ⟨⟨e, j⟩, rfl⟩ := (bτ (nK dims ker) (kDim_eq dims ker)).surjective r
  obtain ⟨⟨e', j'⟩, rfl⟩ := (bτ (nK dims ker) (kDim_eq dims ker)).surjective c
  rw [bdiag_apply]
  simp only [decMat]
  rw [resL, getD_bτ dims ker (resBlock p dims ker Ms) (fun e => by simp [resBlock])]
  simp only
  rw [resBlock, getD_map_range _ _ (show (j : ℕ) < kN dims (ker.getD e ks0) from j.2), resRow,
    getD_map_range _ _ (Fin.is_lt _), decFp_singleton, cast_md, bτ_val, kOff_eq]
  simp only
  have hne : ∀ i : Fin ker.length, kN dims (ker.getD i ks0) = nK dims ker i := fun _ => rfl
  rw [hne]
  by_cases he : e = e'
  · subst he
    rw [blockDiagonal'_apply_eq,
      copyBlk_apply _ _ _ _ _ _ ⟨j % udK dims ker e, Nat.mod_lt _ (udK_pos dims ker j)⟩
        ⟨j' % udK dims ker e, Nat.mod_lt _ (udK_pos dims ker j)⟩ rfl rfl]
    rw [ite_eq_left (Nat.le_add_right _ _), ite_eq_left (by have := j'.2; omega),
      Nat.add_sub_cancel_left, copyEnt]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (show (j : ℕ) / udK dims ker e = (j' : ℕ) / udK dims ker e by
        simpa using h1) h2
    · exact absurd (show (j : ℕ) / kU dims (kTy ker e) == (j' : ℕ) / kU dims (kTy ker e) by
        simpa using h2) h1
    · simp
  · rw [blockDiagonal'_apply_ne _ _ _ he]
    rcases lt_or_gt_of_ne he with h | h
    · have := boff_add_le (nK dims ker) h
      have := j.2
      rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.cast_zero]
    · have := boff_add_le (nK dims ker) h
      have := j'.2
      rw [ite_eq_right (by omega), Nat.cast_zero]

end BlockDecode

end GroupIso.Deg2.Cl
