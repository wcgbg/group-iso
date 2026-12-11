import GroupIso.Classical.W4PrA.OrthBasic
import GroupIso.Classical.Pairing.Steps

/-!
# The orthogonal coordinate argument: orthogonal triples, by Witt extension

Helpers for `GroupIso.Classical.binary_same_orthogonal_tri` (`tensor:binary-insertion-support`), in the
namespace `GroupIso.W4PrA`, characteristic 2.

* `QFrame`: twelve hyperbolic pairs of singular vectors (from a totally singular subspace of
  dimension `12` and its polar-dual family, `P6bC2OrthH1.exists_dual_family`); they give three
  mutually orthogonal blocks `blk j` of three pairs each.
* In a block every prescribed quadratic value `α` is represented by `e + α f`, and this vector is a
  sum of at most two vectors `v` with a partner `w`, `Q(v) = Q(w) = b_Q(v, w) = c ≠ 0`, inside the
  block (`PartOK`); the product of the reflections in `v` and `w` lies in `Ω(Q)`, has order three
  and moves `v` (`P6bPrCubA.tpairGL_mem_omegaG`).
* `orth_triple`: if every admissible triple kills `P`, the form of `u ∈ P` vanishes on every
  linearly independent triple with zero mutual polar products (`tensor:binary-insertion-support`: "Any
  independent triple with zero mutual polar products can be moved into these three blocks: each
  block represents each prescribed quadratic value, and Witt extension applies to the isometry of
  their spans"). Witt extension gives `g ∈ O(Q)` moving the triple into the blocks; the elements of
  the blocks are conjugated by `g` (`orth_van_conj`), so the Dickson invariant of `g` plays no
  role.
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section Frame

variable {K : Type} [Field K] [CharP K 2] {n : ℕ} (Q : QuadraticForm K (Fin n → K))

/-- A frame of `N` hyperbolic pairs of singular vectors. -/
structure QFrame (N : ℕ) (e f : Fin N → Fin n → K) : Prop where
  qe : ∀ i, Q (e i) = 0
  qf : ∀ i, Q (f i) = 0
  ee : ∀ i j, QuadraticMap.polar Q (e i) (e j) = 0
  ff : ∀ i j, QuadraticMap.polar Q (f i) (f j) = 0
  ef : ∀ i j, QuadraticMap.polar Q (e i) (f j) = if i = j then 1 else 0

theorem exists_qframe (hV : (ClForm.orthogonal Q).Valid)
    (hW : (ClForm.orthogonal Q).WittGE 12) : ∃ e f : Fin 12 → Fin n → K, QFrame Q 12 e f := by
  obtain ⟨U, hU12, hU⟩ := hW
  obtain ⟨w', h1, h2, h3⟩ := P6bC2OrthH1.exists_dual_family Q hV U hU
  set c : Fin 12 ≃ Fin (Module.finrank K U) := finCongr hU12.symm
  refine ⟨fun i => (Module.finBasis K U (c i) : Fin n → K), fun i => w' (c i), ⟨fun i => ?_,
    fun i => h2 _, fun i j => ?_, fun i j => h3 _ _, fun i j => ?_⟩⟩
  · exact hU _ (Module.finBasis K U (c i)).2
  · exact polar_eq_zero_of_totSing Q hU (Module.finBasis K U (c i)).2
      (Module.finBasis K U (c j)).2
  · rw [h1]
    simp [c.injective.eq_iff]

/-- The frame index of the `k`-th pair of block `j`. -/
def ix (j k : Fin 3) : Fin 12 := ⟨3 * j.val + k.val, by omega⟩

theorem ix_inj {j k j' k' : Fin 3} (h : ix j k = ix j' k') : j = j' ∧ k = k' := by
  simp only [ix, Fin.mk.injEq] at h
  omega

theorem ix_ne_of_ne {j l : Fin 3} (hjl : j ≠ l) (k k' : Fin 3) : ix j k ≠ ix l k' :=
  fun h => hjl (ix_inj h).1

/-- The block `j`: the span of its three hyperbolic pairs. -/
def blk (e f : Fin 12 → Fin n → K) (j : Fin 3) : Submodule K (Fin n → K) :=
  Submodule.span K (Set.range (fun k => e (ix j k)) ∪ Set.range (fun k => f (ix j k)))

variable {Q}

omit [CharP K 2] in
theorem QFrame.fe {e f : Fin 12 → Fin n → K} (hfr : QFrame Q 12 e f) (i j : Fin 12) :
    QuadraticMap.polar Q (f i) (e j) = if j = i then 1 else 0 := by
  rw [QuadraticMap.polar_comm, hfr.ef]

omit [CharP K 2] in
theorem blk_orth {e f : Fin 12 → Fin n → K} (hfr : QFrame Q 12 e f) {j l : Fin 3} (hjl : j ≠ l)
    {x y : Fin n → K} (hx : x ∈ blk e f j) (hy : y ∈ blk e f l) :
    QuadraticMap.polar Q x y = 0 := by
  have gen : ∀ a ∈ Set.range (fun k => e (ix j k)) ∪ Set.range (fun k => f (ix j k)),
      ∀ b ∈ Set.range (fun k => e (ix l k)) ∪ Set.range (fun k => f (ix l k)),
      QuadraticMap.polar Q a b = 0 := by
    rintro a (⟨k, rfl⟩ | ⟨k, rfl⟩) b (⟨k', rfl⟩ | ⟨k', rfl⟩)
    · exact hfr.ee _ _
    · rw [hfr.ef]; simp [ix_ne_of_ne hjl k k']
    · rw [hfr.fe]; simp [(ix_ne_of_ne hjl k k').symm]
    · exact hfr.ff _ _
  have key : ∀ a ∈ Set.range (fun k => e (ix j k)) ∪ Set.range (fun k => f (ix j k)),
      ∀ y ∈ blk e f l, QuadraticMap.polar Q a y = 0 := by
    intro a ha y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact gen a ha y hy
    | zero => simp
    | add y y' _ _ h h' => rw [QuadraticMap.polar_add_right, h, h', add_zero]
    | smul c y _ h => rw [QuadraticMap.polar_smul_right, h, smul_zero]
  induction hx using Submodule.span_induction with
  | mem x hx => exact key x hx y hy
  | zero => simp
  | add x x' _ _ h h' => rw [QuadraticMap.polar_add_left, h, h', add_zero]
  | smul c x _ h => rw [QuadraticMap.polar_smul_left, h, smul_zero]

omit [CharP K 2] in
theorem ex_mem (e f : Fin 12 → Fin n → K) (j k : Fin 3) : e (ix j k) ∈ blk e f j :=
  Submodule.subset_span (Or.inl ⟨k, rfl⟩)

omit [CharP K 2] in
theorem fx_mem (e f : Fin 12 → Fin n → K) (j k : Fin 3) : f (ix j k) ∈ blk e f j :=
  Submodule.subset_span (Or.inr ⟨k, rfl⟩)

/-- A part in block `j`: zero, or a vector `v` with a partner `w` in the block and
`Q(v) = Q(w) = b_Q(v, w) ≠ 0`. -/
def PartOK (e f : Fin 12 → Fin n → K) (j : Fin 3) (v : Fin n → K) : Prop :=
  v = 0 ∨ ∃ w c, c ≠ 0 ∧ Q v = c ∧ Q w = c ∧ QuadraticMap.polar Q v w = c ∧ v ∈ blk e f j ∧
    w ∈ blk e f j

end Frame

section Parts

variable {K : Type} [Field K] [CharP K 2] {n : ℕ} {Q : QuadraticForm K (Fin n → K)}
  {e f : Fin 12 → Fin n → K}

theorem ix_ne (j : Fin 3) {k k' : Fin 3} (h : k ≠ k') : ix j k ≠ ix j k' :=
  fun h' => h (ix_inj h').2

/-- The block vector representing the value `α`: `e + α f`. -/
def bvec (e f : Fin 12 → Fin n → K) (j : Fin 3) (α : K) : Fin n → K := e (ix j 0) + α • f (ix j 0)

open _root_.Classical in
/-- The first part of `bvec`. -/
noncomputable def partA (e f : Fin 12 → Fin n → K) (j : Fin 3) (α : K) : Fin n → K :=
  if α = 0 then e (ix j 0) + e (ix j 1) + f (ix j 1) else bvec e f j α

open _root_.Classical in
/-- The second part of `bvec`. -/
noncomputable def partB (e f : Fin 12 → Fin n → K) (j : Fin 3) (α : K) : Fin n → K :=
  if α = 0 then e (ix j 1) + f (ix j 1) else 0

theorem bvec_eq (j : Fin 3) (α : K) : bvec e f j α = partA e f j α + partB e f j α := by
  unfold bvec partA partB
  split_ifs with h
  · subst h
    rw [zero_smul, add_zero]
    have : e (ix j 1) + f (ix j 1) + (e (ix j 1) + f (ix j 1)) = 0 := vec_add_self _
    have e : e (ix j 0) + e (ix j 1) + f (ix j 1) + (e (ix j 1) + f (ix j 1)) =
        e (ix j 0) + (e (ix j 1) + f (ix j 1) + (e (ix j 1) + f (ix j 1))) := by abel
    rw [e, this, add_zero]
  · rw [add_zero]; rfl

omit [CharP K 2] in
/-- The quadratic and polar values on the frame, for `simp`. -/
theorem frame_simp (hfr : QFrame Q 12 e f) :
    (∀ i, Q (e i) = 0) ∧ (∀ i, Q (f i) = 0) ∧ (∀ i j, QuadraticMap.polar Q (e i) (e j) = 0) ∧
    (∀ i j, QuadraticMap.polar Q (f i) (f j) = 0) ∧
    (∀ i j, QuadraticMap.polar Q (e i) (f j) = if i = j then 1 else 0) ∧
    (∀ i j, QuadraticMap.polar Q (f i) (e j) = if j = i then 1 else 0) :=
  ⟨hfr.qe, hfr.qf, hfr.ee, hfr.ff, hfr.ef, hfr.fe⟩

omit [CharP K 2] in
theorem bvec_quad (hfr : QFrame Q 12 e f) (j : Fin 3) (α : K) : Q (bvec e f j α) = α := by
  obtain ⟨q1, q2, -, -, p5, -⟩ := frame_simp hfr
  simp [bvec, QuadraticMap.map_add, QuadraticMap.map_smul, QuadraticMap.polar_smul_right, q1, q2,
    p5]

omit [CharP K 2] in
theorem partA_ok (hfr : QFrame Q 12 e f) (j : Fin 3) (α : K) :
    PartOK (Q := Q) e f j (partA e f j α) := by
  obtain ⟨q1, q2, p3, p4, p5, p6⟩ := frame_simp hfr
  have h01 := ix_ne j (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := ix_ne j (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := ix_ne j (show (1 : Fin 3) ≠ 2 by decide)
  right
  unfold partA
  split_ifs with hα
  · refine ⟨f (ix j 0) + e (ix j 2) + f (ix j 2), 1, one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
    · simp [QuadraticMap.map_add, QuadraticMap.polar_add_left, q1,
        q2, p3, p5, h01]
    · simp [QuadraticMap.map_add, QuadraticMap.polar_add_left, q1,
        q2, p4, p5, p6, h02.symm]
    · simp [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right, p3, p4, p5, p6, 
        h01.symm, h02, h12, h12.symm]
    · exact Submodule.add_mem _ (Submodule.add_mem _ (ex_mem e f j 0) (ex_mem e f j 1))
        (fx_mem e f j 1)
    · exact Submodule.add_mem _ (Submodule.add_mem _ (fx_mem e f j 0) (ex_mem e f j 2))
        (fx_mem e f j 2)
  · refine ⟨α • f (ix j 0) + e (ix j 1) + α • f (ix j 1), α, hα, bvec_quad hfr j α, ?_, ?_, ?_,
      ?_⟩
    · simp [QuadraticMap.map_add, QuadraticMap.map_smul, QuadraticMap.polar_add_left,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
        q1, q2, p4, p5, p6, h01.symm]
    · simp [bvec, QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, p3, p4, p5, p6, h01,
        h01.symm]
    · exact Submodule.add_mem _ (ex_mem e f j 0) (Submodule.smul_mem _ _ (fx_mem e f j 0))
    · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (fx_mem e f j 0))
        (ex_mem e f j 1)) (Submodule.smul_mem _ _ (fx_mem e f j 1))

omit [CharP K 2] in
theorem partB_ok (hfr : QFrame Q 12 e f) (j : Fin 3) (α : K) :
    PartOK (Q := Q) e f j (partB e f j α) := by
  obtain ⟨q1, q2, p3, p4, p5, p6⟩ := frame_simp hfr
  have h12 := ix_ne j (show (1 : Fin 3) ≠ 2 by decide)
  unfold partB
  split_ifs with hα
  · right
    refine ⟨e (ix j 1) + e (ix j 2) + f (ix j 2), 1, one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
    · simp [QuadraticMap.map_add, q1, q2, p5]
    · simp [QuadraticMap.map_add, QuadraticMap.polar_add_left, q1,
        q2, p3, p5, h12]
    · simp [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right, p3, p4, p5, p6, h12,
        h12.symm]
    · exact Submodule.add_mem _ (ex_mem e f j 1) (fx_mem e f j 1)
    · exact Submodule.add_mem _ (Submodule.add_mem _ (ex_mem e f j 1) (ex_mem e f j 2))
        (fx_mem e f j 2)
  · left; rfl

end Parts

end GroupIso.W4PrA
