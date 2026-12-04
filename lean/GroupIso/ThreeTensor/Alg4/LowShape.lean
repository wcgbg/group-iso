import GroupIso.ThreeTensor.Alg2.Untwist
import GroupIso.Prelim.TensorMatrixValues

/-!
# Tensor shapes for `cubic:low-presentation`

Supporting facts for the construction of `cubic:low-presentation` (`tensor:cubic-targets-semisimple-comparison`), as used
in the proof of `thm:deg3` (`tensor:completing-equation-m`).

* `w2T n`: the tensor module `W₂` of all tensor products of at most two natural or dual modules
  among `n` natural modules (in tuple form, without twists), and its dimension `w2Dim`
  (`shapeDim_w2`); every component of degree at most two lies in `W₂` up to twists
  (`untw_mem_w2`).
* `rowSum_rep`, `mulVec_shapeMat_rep`: the matrix of a tensor module made of `m` copies of a shape
  `Z` acts on each copy by the matrix of `Z` (fixed copies, `cubic:low-presentation`).
* `gsum`: an element `Σ_g c_g g` of the group algebra applied to matrix-valued functions;
  `gsum_shapeMat_eq_zero_iff`: it annihilates a tensor module iff it annihilates every component,
  and `gsum_shapeMat_of_untw`: if every component of `Z` lies in `W` up to twists, an element
  annihilating `W` annihilates `Z` (`cubic:low-presentation`).
-/

namespace GroupIso.ThreeTensor.Alg4

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.ThreeTensor.Alg2 Matrix

/-! ### The tensor module `W₂` -/

/-- The factors `(k, false, 0)` and `(k, true, 0)` for `k < n`. -/
def facsT (n : ℕ) : List (ℕ × Bool × ℕ) :=
  (List.range n).flatMap fun k => [(k, false, 0), (k, true, 0)]

/-- **`W₂`** (`tensor:completing-equation-m`): all tensor products of at most two natural or dual modules
among `n` natural modules, in tuple form, without twists. -/
def w2T (n : ℕ) : List (List (ℕ × Bool × ℕ)) :=
  [] :: ((facsT n).map (fun f => [f]) ++ (facsT n).flatMap fun f => (facsT n).map fun f' => [f, f'])

/-- The sum of a list of natural numbers, as the length of a list. -/
def natSum (l : List ℕ) : ℕ := (l.flatMap List.range).length

/-- The dimension of `W₂`: `1 + 2S + 4S²` for natural modules of total dimension `S`. -/
def w2Dim (l : List ℕ) : ℕ := 1 + 2 * natSum l + 4 * (natSum l * natSum l)

theorem natSum_eq (l : List ℕ) : natSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [natSum, List.flatMap_cons, List.length_append, List.length_range, List.sum_cons]
      at ih ⊢
    rw [ih]

theorem mem_facsT {f : ℕ × Bool × ℕ} {n : ℕ} : f ∈ facsT n ↔ f.1 < n ∧ f.2.2 = 0 := by
  obtain ⟨k, b, t⟩ := f
  simp only [facsT, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false,
    Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk', ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩⟩ <;> exact ⟨hk', rfl⟩
  · rintro ⟨hk, rfl⟩
    cases b
    · exact ⟨k, hk, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨k, hk, Or.inr ⟨rfl, rfl, rfl⟩⟩

theorem mem_w2T {c : List (ℕ × Bool × ℕ)} {n : ℕ} (hc : c ∈ w2T n) :
    c.length ≤ 2 ∧ ∀ f ∈ c, f.1 < n ∧ f.2.2 = 0 := by
  simp only [w2T, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hc
  rcases hc with rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, f', hf', rfl⟩
  · simp
  · refine ⟨by simp, fun g hg => ?_⟩
    rw [List.mem_singleton.1 hg]
    exact mem_facsT.1 hf
  · refine ⟨by simp, fun g hg => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl
    · exact mem_facsT.1 hf
    · exact mem_facsT.1 hf'

/-- A factor in tuple form as a factor. -/
def ofT (f : ℕ × Bool × ℕ) : Factor := ⟨f.1, f.2.1, f.2.2⟩

/-- A shape in tuple form as a shape (`Alg3.shapeOfT`). -/
def shOfT (t : List (List (ℕ × Bool × ℕ))) : TensorShape := t.map (List.map ofT)

theorem untw_eq_ofT (f : Factor) : untw f = ofT (f.idx, f.dual, 0) := rfl

/-- **Every component of degree at most two on the natural modules lies in `W₂` up to twists.** -/
theorem untw_mem_w2 {n : ℕ} {c : Component} (hlen : c.length ≤ 2) (hidx : ∀ f ∈ c, f.idx < n) :
    c.map untw ∈ shOfT (w2T n) := by
  refine List.mem_map.2 ⟨c.map fun f => (f.idx, f.dual, 0), ?_, ?_⟩
  · have hf : ∀ f ∈ c, (f.idx, f.dual, 0) ∈ facsT n := fun f hf =>
      mem_facsT.2 ⟨hidx f hf, rfl⟩
    match c, hlen, hf with
    | [], _, _ => exact List.mem_cons_self ..
    | [f], _, hf =>
      refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨_, hf f (by simp), rfl⟩))
    | [f, f'], _, hf =>
      refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2
        ⟨_, hf f (by simp), List.mem_map.2 ⟨_, hf f' (by simp), rfl⟩⟩))
    | _ :: _ :: _ :: _, h, _ => simp at h
  · simp only [List.map_map]
    rfl

theorem untwistT_w2T (n : ℕ) : untwistT (w2T n) = w2T n := by
  rw [untwistT]
  conv_rhs => rw [← List.map_id (w2T n)]
  refine List.map_congr_left fun c hc => ?_
  conv_rhs => rw [← List.map_id c]
  refine List.map_congr_left fun f hf => ?_
  have h := ((mem_w2T hc).2 f hf).2
  obtain ⟨a, b, t⟩ := f
  simp only at h
  subst h
  rfl

theorem shapeT_shOfT (t : List (List (ℕ × Bool × ℕ))) : shapeT (shOfT t) = t := by
  simp only [shapeT, shOfT, List.map_map]
  conv_rhs => rw [← List.map_id t]
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, List.map_map]
  conv_rhs => rw [← List.map_id c]
  rfl

theorem degree_shOfT_w2 (n : ℕ) : ∀ c ∈ shOfT (w2T n), c.length ≤ 2 := by
  intro c hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  rw [List.length_map]
  exact (mem_w2T hc').1

theorem idx_shOfT_w2 (n : ℕ) : ∀ c ∈ shOfT (w2T n), ∀ f ∈ c, f.idx < n := by
  intro c hc f hf
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
  exact ((mem_w2T hc').2 f' hf').1

/-! ### The dimension of `W₂` -/

theorem sum_facsT (d : ℕ → ℕ) (n : ℕ) :
    ((facsT n).map fun f => d f.1).sum = 2 * ((List.range n).map d).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [facsT, List.range_succ, List.flatMap_append, List.map_append, List.sum_append]
      at ih ⊢
    rw [ih]
    simp
    ring

theorem shapeDim_w2 (d : ℕ → ℕ) (n : ℕ) :
    shapeDim d (shOfT (w2T n)) =
      1 + 2 * ((List.range n).map d).sum + 4 * (((List.range n).map d).sum *
        ((List.range n).map d).sum) := by
  set S := ((List.range n).map d).sum
  set g : List (ℕ × Bool × ℕ) → ℕ := fun c => compDim d (c.map ofT) with hg
  have hT := sum_facsT d n
  have hg1 : ∀ f, g [f] = d f.1 := fun f => by simp [g, compDim, ofT]
  have hg2 : ∀ f f', g [f, f'] = d f.1 * d f'.1 := fun f f' => by simp [g, compDim, ofT]
  have hsum : ∀ t, shapeDim d (shOfT t) = (t.map g).sum := fun t => by
    simp only [shapeDim, shOfT, List.map_map]
    rfl
  have h1 : ∀ L : List (ℕ × Bool × ℕ), ((L.map fun f => [f]).map g).sum = (L.map fun f => d f.1).sum :=
    fun L => by
      rw [List.map_map]
      congr 1
      exact List.map_congr_left fun f _ => hg1 f
  have h2 : ∀ L : List (ℕ × Bool × ℕ),
      ((L.flatMap fun f => (facsT n).map fun f' => [f, f']).map g).sum =
        (L.map fun f => d f.1).sum * (2 * S) := by
    intro L
    induction L with
    | nil => simp
    | cons f L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
        List.map_map]
      have e : ((facsT n).map (g ∘ fun f' => [f, f'])).sum = d f.1 * (2 * S) := by
        rw [← hT, ← List.sum_map_mul_left]
        congr 1
        exact List.map_congr_left fun f' _ => hg2 f f'
      rw [e]
      ring
  rw [hsum, w2T, List.map_cons, List.sum_cons, List.map_append, List.sum_append, h1, h2, hT]
  have h0 : g [] = 1 := rfl
  rw [h0]
  ring

theorem sum_range_getD (l : List ℕ) :
    ((List.range l.length).map fun k => l.getD k 0).sum = l.sum := by
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

/-- **The dimension of `W₂`** on the natural modules of dimensions `l`. -/
theorem shapeDim_w2_eq (l : List ℕ) :
    shapeDim (fun k => l.getD k 0) (shOfT (w2T l.length)) = w2Dim l := by
  rw [shapeDim_w2, sum_range_getD, w2Dim, natSum_eq]

/-! ### Fixed copies of a shape -/

section Copies

variable {K : Type*} [CommRing K] (p : ℕ) (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)

theorem shapeDim_append (Z Z' : TensorShape) :
    shapeDim d (Z ++ Z') = shapeDim d Z + shapeDim d Z' := by
  simp [shapeDim, List.map_append, List.sum_append]

theorem shapeDim_rep (m : ℕ) (Z : TensorShape) :
    shapeDim d (List.replicate m Z).flatten = m * shapeDim d Z := by
  induction m with
  | zero => simp [shapeDim]
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, shapeDim_append, ih]
    ring

theorem mv_shapeMat_append (Z Z' : TensorShape) (i j : ℕ) :
    mv (shapeMat p d M (Z ++ Z')) i j =
      if i < shapeDim d Z then (if j < shapeDim d Z then mv (shapeMat p d M Z) i j else 0)
      else (if j < shapeDim d Z then 0 else
        mv (shapeMat p d M Z') (i - shapeDim d Z) (j - shapeDim d Z)) := by
  induction Z generalizing i j with
  | nil =>
    have h0 : shapeDim d ([] : TensorShape) = 0 := rfl
    simp only [h0, Nat.not_lt_zero, ite_false, Nat.sub_zero, List.nil_append]
  | cons c Z ih =>
    have hd : shapeDim d (c :: Z) = compDim d c + shapeDim d Z := by
      simp [shapeDim]
    show mv (blockSum (compMat p d M c) (shapeMat p d M (Z ++ Z'))) i j =
      if i < shapeDim d (c :: Z) then
        (if j < shapeDim d (c :: Z) then mv (blockSum (compMat p d M c) (shapeMat p d M Z)) i j
          else 0)
      else (if j < shapeDim d (c :: Z) then 0 else
        mv (shapeMat p d M Z') (i - shapeDim d (c :: Z)) (j - shapeDim d (c :: Z)))
    rw [hd, mv_blockSum, mv_blockSum, ih]
    split_ifs <;> first | rfl | omega | (congr 1 <;> omega)

/-- The row `i` of a square matrix applied to a function on indices. -/
def rowSum {N : ℕ} (A : Matrix (Fin N) (Fin N) K) (f : ℕ → K) (i : ℕ) : K :=
  ∑ j ∈ Finset.range N, mv A i j * f j

omit [CommRing K] in
theorem mulVec_eq_rowSum [CommRing K] {N : ℕ} (A : Matrix (Fin N) (Fin N) K) (w : Fin N → K)
    (i : Fin N) : (A *ᵥ w) i = rowSum A (vv w) i := by
  rw [rowSum, ← Fin.sum_univ_eq_sum_range (fun j => mv A i j * vv w j) N]
  simp [mulVec, dotProduct]

theorem rowSum_append (Z Z' : TensorShape) (f : ℕ → K) (i : ℕ) :
    rowSum (shapeMat p d M (Z ++ Z')) f i =
      if i < shapeDim d Z then rowSum (shapeMat p d M Z) f i
      else rowSum (shapeMat p d M Z') (fun j => f (shapeDim d Z + j)) (i - shapeDim d Z) := by
  unfold rowSum
  have e : Finset.range (shapeDim d (Z ++ Z')) = Finset.range (shapeDim d Z + shapeDim d Z') := by
    rw [shapeDim_append]
  rw [e, Finset.sum_range_add]
  by_cases hi : i < shapeDim d Z
  · rw [ite_eq_left hi]
    have h1 : ∀ j ∈ Finset.range (shapeDim d Z),
        mv (shapeMat p d M (Z ++ Z')) i j * f j = mv (shapeMat p d M Z) i j * f j := by
      intro j hj
      rw [mv_shapeMat_append, ite_eq_left hi, ite_eq_left (Finset.mem_range.1 hj)]
    have h2 : ∀ j ∈ Finset.range (shapeDim d Z'),
        mv (shapeMat p d M (Z ++ Z')) i (shapeDim d Z + j) * f (shapeDim d Z + j) = 0 := by
      intro j _
      rw [mv_shapeMat_append, ite_eq_left hi, ite_eq_right (by omega), zero_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_eq_zero h2, add_zero]
  · rw [ite_eq_right hi]
    have h1 : ∀ j ∈ Finset.range (shapeDim d Z), mv (shapeMat p d M (Z ++ Z')) i j * f j = 0 := by
      intro j hj
      rw [mv_shapeMat_append, ite_eq_right hi, ite_eq_left (Finset.mem_range.1 hj), zero_mul]
    have h2 : ∀ j ∈ Finset.range (shapeDim d Z'),
        mv (shapeMat p d M (Z ++ Z')) i (shapeDim d Z + j) * f (shapeDim d Z + j) =
          mv (shapeMat p d M Z') (i - shapeDim d Z) j * f (shapeDim d Z + j) := by
      intro j _
      rw [mv_shapeMat_append, ite_eq_right hi, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [Finset.sum_eq_zero h1, Finset.sum_congr rfl h2, zero_add]

theorem rowSum_rep (Z : TensorShape) (m : ℕ) :
    ∀ (f : ℕ → K) (c l : ℕ), c < m → l < shapeDim d Z →
      rowSum (shapeMat p d M (List.replicate m Z).flatten) f (c * shapeDim d Z + l) =
        rowSum (shapeMat p d M Z) (fun j => f (c * shapeDim d Z + j)) l := by
  induction m with
  | zero => intro f c l hc; omega
  | succ m ih =>
    intro f c l hc hl
    rw [List.replicate_succ, List.flatten_cons, rowSum_append]
    rcases c with _ | c
    · simp only [zero_mul, zero_add, ite_eq_left hl]
    · rw [ite_eq_right (by nlinarith)]
      have e : (c + 1) * shapeDim d Z + l - shapeDim d Z = c * shapeDim d Z + l := by
        rw [Nat.succ_mul]; omega
      rw [e, ih _ c l (by omega) hl]
      congr 1
      funext j
      congr 1
      rw [Nat.succ_mul]
      ring

/-- **The matrix of `m` fixed copies of a shape acts on each copy** by the matrix of the shape. -/
theorem mulVec_shapeMat_rep {Z' : TensorShape} (Z : TensorShape) {m : ℕ}
    (hZ' : Z' = (List.replicate m Z).flatten) (w : Fin (shapeDim d Z') → K)
    (i : Fin (shapeDim d Z')) :
    (shapeMat p d M Z' *ᵥ w) i =
      rowSum (shapeMat p d M Z) (fun j => vv w (i / shapeDim d Z * shapeDim d Z + j))
        (i % shapeDim d Z) := by
  subst hZ'
  rw [mulVec_eq_rowSum]
  have hi : (i : ℕ) < m * shapeDim d Z := (shapeDim_rep d m Z) ▸ i.2
  have hs : 0 < shapeDim d Z := by
    rcases Nat.eq_zero_or_pos (shapeDim d Z) with h | h
    · rw [h, mul_zero] at hi; omega
    · exact h
  have e : (i : ℕ) = i / shapeDim d Z * shapeDim d Z + i % shapeDim d Z :=
    (Nat.div_add_mod' _ _).symm
  conv_lhs => rw [e]
  exact rowSum_rep p d M Z m _ _ _ ((Nat.div_lt_iff_lt_mul hs).2 hi) (Nat.mod_lt _ hs)

end Copies

/-! ### Elements of the group algebra -/

section GroupAlg

variable {K : Type*} [CommRing K] {G : Type*} (c : G →₀ K)

/-- The element `Σ_g c_g g` of the group algebra applied to a matrix-valued function. -/
def gsum {n : ℕ} (X : G → Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  c.sum fun g a => a • X g

theorem mv_gsum {n : ℕ} (X : G → Matrix (Fin n) (Fin n) K) (i j : ℕ) :
    mv (gsum c X) i j = c.sum fun g a => a * mv (X g) i j := by
  unfold mv
  split_ifs with h
  · simp [gsum, Finsupp.sum, Matrix.sum_apply]
  · simp [Finsupp.sum]

theorem gsum_eq_zero_iff {n : ℕ} (X : G → Matrix (Fin n) (Fin n) K) :
    gsum c X = 0 ↔ ∀ i j : ℕ, (c.sum fun g a => a * mv (X g) i j) = 0 := by
  constructor
  · intro h i j
    rw [← mv_gsum, h]
    unfold mv
    split_ifs <;> rfl
  · intro h
    refine matrix_eq_of_mv fun i j => ?_
    rw [mv_gsum, h]
    unfold mv
    split_ifs <;> rfl

theorem gsum_blockSum {a b : ℕ} (A : G → Matrix (Fin a) (Fin a) K)
    (B : G → Matrix (Fin b) (Fin b) K) :
    gsum c (fun g => blockSum (A g) (B g)) = blockSum (gsum c A) (gsum c B) := by
  refine matrix_eq_of_mv fun i j => ?_
  rw [mv_gsum, mv_blockSum, mv_gsum, mv_gsum]
  simp only [mv_blockSum]
  split_ifs <;> simp [Finsupp.sum]

theorem blockSum_eq_zero_iff {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) : blockSum A B = 0 ↔ A = 0 ∧ B = 0 := by
  constructor
  · intro h
    have hz : ∀ i j, mv (blockSum A B) i j = 0 := fun i j => by
      rw [h]; unfold mv; split_ifs <;> rfl
    refine ⟨matrix_eq_of_mv fun i j => ?_, matrix_eq_of_mv fun i j => ?_⟩
    · by_cases hi : i < a
      · by_cases hj : j < a
        · have := hz i j
          rw [mv_blockSum, ite_eq_left hi, ite_eq_left hj] at this
          rw [this]; unfold mv; split_ifs <;> rfl
        · rw [mv_of_le_right _ _ (by omega)]; unfold mv; split_ifs <;> rfl
      · rw [mv_of_le_left _ _ (by omega)]; unfold mv; split_ifs <;> rfl
    · have := hz (a + i) (a + j)
      rw [mv_blockSum, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left] at this
      rw [this]; unfold mv; split_ifs <;> rfl
  · rintro ⟨rfl, rfl⟩
    exact matrix_eq_of_mv fun i j => by
      rw [mv_blockSum]; unfold mv; split_ifs <;> rfl

variable (p : ℕ) (d : ℕ → ℕ)

/-- **An element of the group algebra annihilates a tensor module iff it annihilates every
component.** -/
theorem gsum_shapeMat_eq_zero_iff (M : G → (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (Z : TensorShape) :
    gsum c (fun g => shapeMat p d (M g) Z) = 0 ↔
      ∀ comp ∈ Z, gsum c (fun g => compMat p d (M g) comp) = 0 := by
  induction Z with
  | nil =>
    simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, iff_true]
    exact matrix_eq_of_mv fun i j => by
      unfold mv; split_ifs with h
      · exact absurd h.1 (Nat.not_lt_zero _)
      · rfl
  | cons comp Z ih =>
    show gsum c (fun g => blockSum (compMat p d (M g) comp) (shapeMat p d (M g) Z)) = 0 ↔ _
    rw [gsum_blockSum, blockSum_eq_zero_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

end GroupAlg

section Untwist

variable {p : ℕ} [Fact p.Prime] {G : Type*} (c : G →₀ ZMod p) (d : ℕ → ℕ)
  (M : G → (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p))

theorem gsum_compMat_untw (comp : Component) :
    gsum c (fun g => compMat p d (M g) (comp.map untw)) = 0 ↔
      gsum c (fun g => compMat p d (M g) comp) = 0 := by
  rw [gsum_eq_zero_iff, gsum_eq_zero_iff]
  simp only [mv_compMat_untw]

/-- **If every component of `Z` lies in `W` up to twists, an element of the group algebra
annihilating `W` annihilates `Z`** (`cubic:low-presentation`). -/
theorem gsum_shapeMat_of_untw {W Z : TensorShape} (hZ : ∀ comp ∈ Z, comp.map untw ∈ W)
    (hW : gsum c (fun g => shapeMat p d (M g) W) = 0) :
    gsum c (fun g => shapeMat p d (M g) Z) = 0 := by
  rw [gsum_shapeMat_eq_zero_iff] at hW ⊢
  intro comp hcomp
  exact (gsum_compMat_untw c d M comp).1 (hW _ (hZ comp hcomp))

end Untwist

end GroupIso.ThreeTensor.Alg4
