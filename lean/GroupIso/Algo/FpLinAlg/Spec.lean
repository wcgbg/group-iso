import GroupIso.Algo.FpLinAlg.Defs
import GroupIso.Algo.FpLinAlg.Echelon
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Linear algebra over `F_p`: correctness

Specifications of the algorithms of `Defs.lean` against Mathlib, for a prime `p`. Inputs are read
through `decFp p`, `decVec` and `decMat` (`Repr/LinAlg.lean`), so no well-formedness hypothesis
is needed; outputs are well formed (`WellFormedVec p 1`).

The proofs rest on the invariant of echelon insertion (`Echelon.lean`): the basis is in echelon
form, and together with the rejected vectors it spans the inserted vectors. For the augmented
columns `(col_j(A), e_j)`, every vector of their span has the form `(A x, x)`; the rejected
vectors are the kernel vectors, and the basis has `rank A` elements.
-/

namespace GroupIso.FpLA

open Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "M[" n ", " m "] " A => decMat (decFp p) n m A
local notation "V[" n "] " v => decVec (decFp p) n v

/-! ### Rank -/

/-- `rank` is the rank of the decoded matrix. -/
theorem rank_eq (n m : ℕ) (A : FMat) : rank p n m A = (M[n, m] A).rank := by
  have h := inv_elimCols (p := p) n m A
  have hcols : Submodule.map (resK p n) (spanV p (colsA p n m A)) =
      Submodule.span (ZMod p) (Set.range (M[n, m] A).col) := by
    rw [Submodule.map_span, image_setOf_mem]
    congr 1
    ext f
    constructor
    · rintro ⟨_, hv, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
      exact ⟨⟨j, List.mem_range.1 hj⟩, (resK_augCol n m A ⟨j, List.mem_range.1 hj⟩).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 j.2, rfl⟩, resK_augCol n m A j⟩
  rw [Matrix.rank, Matrix.range_mulVecLin, ← hcols, h.map_resK, h.finrank_map_resK]
  rfl

/-! ### Kernel -/

theorem kernel_wellFormed (n m : ℕ) (A : FMat) :
    ∀ v ∈ kernel p n m A, WellFormedVec p 1 m v := by
  have h := inv_elimCols (p := p) n m A
  intro v hv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
  exact wellFormed_toFVec (by rw [h.lenR r hr]; omega) (h.bndR r hr)

/-- The kernel vectors are the rejected vectors, read from coordinate `n` on. -/
theorem spanVecs_kernel (n m : ℕ) (A : FMat) :
    spanVecs (decFp p) m (kernel p n m A) =
      Submodule.map (shiftM p n m) (spanR p n (elimCols p n m A).2) := by
  rw [spanVecs, Submodule.map_span, image_setOf_mem]
  congr 1
  ext f
  constructor
  · rintro ⟨_, hv, rfl⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
    exact ⟨r, hr, by rw [shiftM_shiftR, decVec_toFVec]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨toFVec r, List.mem_map_of_mem hr, by rw [shiftM_shiftR, decVec_toFVec]⟩

/-- The span of the kernel vectors is the kernel (`kernel_span`). -/
theorem spanVecs_kernel_eq_ker (n m : ℕ) (A : FMat) :
    spanVecs (decFp p) m (kernel p n m A) = LinearMap.ker (M[n, m] A).mulVecLin := by
  have h := inv_elimCols (p := p) n m A
  rw [spanVecs_kernel]
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    have := resK_eq_mulVec_shiftM n m A (h.memR r hr)
    rw [resK_shiftR] at this
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact this.symm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hX := sumAug_mem n m A x
    rw [h.span_eq] at hX
    have hXR : sumAug p n m A x ∈ spanR p n (elimCols p n m A).2 :=
      h.mem_of_mem_sup (fun t ht => h.vanish_of_mem_ker (spanR_le_ker _ ht)) hX fun y hy => by
        have := congrFun (resK_sumAug n m A x) ⟨y.1, h.piv y hy⟩
        rw [hx] at this
        exact this
    exact ⟨_, hXR, shiftM_sumAug n m A x⟩

theorem kernel_linearIndependent (n m : ℕ) (A : FMat) :
    LinearIndependent (ZMod p) fun i : Fin (kernel p n m A).length =>
      V[m] (kernel p n m A)[i] := by
  have h := inv_elimCols (p := p) n m A
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    ← setOf_mem_eq_range (kernel p n m A) (decVec (decFp p) m), Fintype.card_fin]
  change _ = Module.finrank (ZMod p) (spanVecs (decFp p) m (kernel p n m A))
  rw [spanVecs_kernel_eq_ker]
  have hrn := LinearMap.finrank_range_add_finrank_ker (M[n, m] A).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hr : Module.finrank (ZMod p) (LinearMap.range (M[n, m] A).mulVecLin) =
      (elimCols p n m A).1.length := (rank_eq n m A).symm
  have hc := h.card
  simp only [colsA, List.length_map, List.length_range] at hc
  simp only [kernel, List.length_map]
  omega

theorem kernel_span (n m : ℕ) (A : FMat) :
    spanVecs (decFp p) m (kernel p n m A) = LinearMap.ker (M[n, m] A).mulVecLin := by
  exact spanVecs_kernel_eq_ker n m A

/-! ### Linear systems -/

theorem solve_some {n m : ℕ} {A : FMat} {b x : FVec} (h : solve p n m A b = some x) :
    (M[n, m] A) *ᵥ (V[m] x) = (V[n] b) ∧ WellFormedVec p 1 m x := by
  have hI := inv_elimCols (p := p) n m A
  have hkey := solve_key (p := p) n m A b
  obtain ⟨hwl, -, -⟩ := hI.reduce_spec (length_rhs (p := p) n m b)
  have hwb := bnd_reduce (p := p) (elimCols p n m A).1 (bnd_rhs n m b)
  set w := reduce p (elimCols p n m A).1 (vecN p n b ++ List.replicate m 0) with hw
  unfold solve at h
  dsimp only at h
  rw [← hw] at h
  split_ifs at h with hz
  obtain rfl := Option.some.inj h
  have hz' := (all_take_eq_zero_iff w n).1 hz
  have h0 : resK p n (decL p w) = 0 := funext fun i => by
    show ((w.getD i 0 : ℕ) : ZMod p) = 0
    rw [hz' i i.2, Nat.cast_zero]
  have hx : (V[m] toFVec ((w.drop n).map fun a => (p - a) % p)) = -shiftM p n m (decL p w) := by
    rw [decVec_toFVec]
    funext i
    simp only [resK_apply, decL, Pi.neg_apply, shiftM_apply]
    rw [getD_map_of_zero _ (by simp), getD_drop, natCast_sub_mod (getD_lt hwb _).le]
  refine ⟨?_, wellFormed_toFVec (by simp [hwl]) fun a ha => ?_⟩
  · rw [hx, Matrix.mulVec_neg]
    rw [h0] at hkey
    linear_combination hkey
  · obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
    exact Nat.mod_lt _ (NeZero.pos p)

theorem solve_eq_none_iff (n m : ℕ) (A : FMat) (b : FVec) :
    solve p n m A b = none ↔ ¬∃ x : Fin m → ZMod p, (M[n, m] A) *ᵥ x = (V[n] b) := by
  constructor
  · rintro hnone ⟨x, hx⟩
    have hI := inv_elimCols (p := p) n m A
    obtain ⟨-, hws, hwp⟩ := hI.reduce_spec (length_rhs (p := p) n m b)
    have hwb := bnd_reduce (p := p) (elimCols p n m A).1 (bnd_rhs n m b)
    set u := vecN p n b ++ List.replicate m 0 with hu
    set w := reduce p (elimCols p n m A).1 u with hw
    -- `w` lies in `span B + {vanishing on the first n coordinates}`, so it vanishes there
    have hmem : decL p w ∈ LinearMap.ker (resK p n) := by
      refine hI.mem_of_mem_sup (fun t ht => hI.vanish_of_mem_ker ht) ?_ hwp
      have hX := sumAug_mem n m A x
      rw [hI.span_eq] at hX
      have hle : spanB p (elimCols p n m A).1 ⊔ spanR p n (elimCols p n m A).2 ≤
          spanB p (elimCols p n m A).1 ⊔ LinearMap.ker (resK p n) :=
        sup_le_sup le_rfl (spanR_le_ker _)
      have h2 : decL p u - sumAug p n m A x ∈ LinearMap.ker (resK p n) := by
        rw [LinearMap.mem_ker, map_sub, hu, resK_rhs, resK_sumAug, hx, sub_self]
      have : decL p w = (decL p w - decL p u) + (decL p u - sumAug p n m A x) + sumAug p n m A x := by
        abel
      rw [this]
      exact add_mem (add_mem (Submodule.mem_sup_left hws) (Submodule.mem_sup_right h2)) (hle hX)
    have hall : ((w.take n).all fun a => decide (a = 0)) = true :=
      (all_take_eq_zero_iff w n).2 fun i hi => (decL_eq_zero_iff hwb i).1 (mem_ker_resK.1 hmem i hi)
    unfold solve at hnone
    dsimp only at hnone
    rw [← hu, ← hw, ite_eq_left hall] at hnone
    exact Option.some_ne_none _ hnone
  · intro hno
    cases hs : solve p n m A b with
    | none => rfl
    | some x => exact absurd ⟨_, (solve_some hs).1⟩ hno

/-! ### Spans -/

theorem memSpan_iff (n : ℕ) (vs : List FVec) (w : FVec) :
    memSpan p n vs w = true ↔ (V[n] w) ∈ spanVecs (decFp p) n vs := by
  have h := inv_elimN (p := p) n vs
  obtain ⟨hl, hs, hp⟩ := h.reduce_spec (length_vecN (p := p) n w)
  have hb := bnd_reduce (p := p) (elim p n (vs.map (vecN p n))).1 (bnd_vecN n w)
  rw [spanVecs_eq_map, h.map_resK, decVec_vecN]
  unfold memSpan
  set u := vecN p n w
  set w' := reduce p (elim p n (vs.map (vecN p n))).1 u
  rw [all_eq_zero_iff hl]
  constructor
  · intro hz
    have h0 : decL p w' = 0 := funext fun i => by
      show ((w'.getD i 0 : ℕ) : ZMod p) = 0
      by_cases hi : i < n
      · rw [hz i hi, Nat.cast_zero]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        simp
    refine ⟨decL p u, ?_, rfl⟩
    have : decL p u = -(decL p w' - decL p u) := by
      rw [h0]
      abel
    rw [this]
    exact neg_mem hs
  · rintro ⟨s, hs', hsu⟩
    have hk : decL p w' ∈ LinearMap.ker (resK p n) := by
      refine h.mem_of_mem_sup (fun t ht => h.vanish_of_mem_ker ht) ?_ hp
      have h2 : decL p u - s ∈ LinearMap.ker (resK p n) := by
        rw [LinearMap.mem_ker, map_sub, hsu, sub_self]
      have : decL p w' = s + (decL p u - s) + (decL p w' - decL p u) := by abel
      rw [this]
      exact add_mem (add_mem (Submodule.mem_sup_left hs') (Submodule.mem_sup_right h2))
        (Submodule.mem_sup_left hs)
    exact fun i hi => (decL_eq_zero_iff hb i).1 (mem_ker_resK.1 hk i hi)

theorem spanBasis_wellFormed (n : ℕ) (vs : List FVec) :
    ∀ v ∈ spanBasis p n vs, WellFormedVec p 1 n v := by
  have h := inv_elimN (p := p) n vs
  intro v hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
  exact wellFormed_toFVec (h.len x hx) (h.bndB x hx)

theorem spanBasis_linearIndependent (n : ℕ) (vs : List FVec) :
    LinearIndependent (ZMod p) fun i : Fin (spanBasis p n vs).length =>
      V[n] (spanBasis p n vs)[i] := by
  have h := inv_elimN (p := p) n vs
  refine (linearIndependent_map_iff (elim p n (vs.map (vecN p n))).1 (fun b => toFVec b.2)
    (decVec (decFp p) n)).2 ?_
  simp only [decVec_toFVec]
  exact h.linearIndependent_resK

theorem spanBasis_span (n : ℕ) (vs : List FVec) :
    spanVecs (decFp p) n (spanBasis p n vs) = spanVecs (decFp p) n vs := by
  have h := inv_elimN (p := p) n vs
  rw [spanVecs_eq_map n vs, h.map_resK, spanVecs, Submodule.map_span, image_setOf_mem]
  congr 1
  ext f
  constructor
  · rintro ⟨_, hv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    exact ⟨x, hx, (decVec_toFVec n x.2).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨toFVec x.2, List.mem_map_of_mem hx, decVec_toFVec n x.2⟩

end GroupIso.FpLA
