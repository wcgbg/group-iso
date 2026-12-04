import GroupIso.Deg2.Ctrl.Expand

/-!
# Step L2: splitting the factor modules of a tensor module into pieces

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`: "Expanding bases of those fixed
spaces leaves at most two natural, dual, or Frobenius-twisted occurrences in each summand"). Not a
numbered environment.

Suppose every factor module `U_i` of a tensor module of degree at most two is cut into consecutive
coordinate blocks (pieces) on which the factor matrices are block-diagonal, each piece being
either a new argument space `V_a` or a one-dimensional space acted on trivially. Then every
summand `U_i ⊗ U_j` is the direct sum of the summands `V_a ⊗ V_b` over pairs of pieces (pieces
acted on trivially are dropped), and similarly for one factor. In coordinates the matrices agree
up to a permutation of the coordinates (`srcS`):

* `offs`, `pieceOf`: offsets of consecutive blocks and the block of a coordinate;
* `mv_shapeMat_flatten`: the entries of a block-diagonal sum of tensor modules;
* `expS`, `srcS`: the expanded tensor module and the source of each of its coordinates;
* `mv_expS`: the entries of the expanded matrix are those of the old one at the source
  coordinates; `srcS_lt`, `srcS_inj`: the source map is injective on the coordinates.
-/

namespace GroupIso.W5R4

open GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.W3Eval Matrix

/-! ### Consecutive blocks -/

section Blocks

/-- The offset of the block `t`: the sum of the sizes of the earlier blocks. -/
def offs (sz : List ℕ) (t : ℕ) : ℕ := (sz.take t).sum

/-- The block containing the coordinate `x`. -/
def pieceOf : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: sz, x => if x < s then 0 else pieceOf sz (x - s) + 1

@[simp] theorem offs_zero (sz : List ℕ) : offs sz 0 = 0 := by simp [offs]

theorem offs_cons_succ (s : ℕ) (sz : List ℕ) (t : ℕ) : offs (s :: sz) (t + 1) = s + offs sz t := by
  simp [offs]

theorem offs_succ (sz : List ℕ) (t : ℕ) (ht : t < sz.length) :
    offs sz (t + 1) = offs sz t + sz.getD t 0 := by
  induction sz generalizing t with
  | nil => simp at ht
  | cons s sz ih =>
    cases t with
    | zero => simp [offs]
    | succ t =>
      rw [offs_cons_succ, offs_cons_succ, ih t (by simpa using ht)]
      simp [Nat.add_assoc]

theorem offs_le_sum (sz : List ℕ) (t : ℕ) : offs sz t ≤ sz.sum := by
  unfold offs
  conv_rhs => rw [← List.take_append_drop t sz]
  rw [List.sum_append]; exact Nat.le_add_right _ _

theorem offs_add_le (sz : List ℕ) (t : ℕ) (ht : t < sz.length) :
    offs sz t + sz.getD t 0 ≤ sz.sum := by
  rw [← offs_succ sz t ht]; exact offs_le_sum _ _

theorem offs_mono (sz : List ℕ) {t t' : ℕ} (h : t ≤ t') : offs sz t ≤ offs sz t' := by
  unfold offs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.sum_append]
  exact Nat.le_add_right _ _

/-- The block of a coordinate inside a block. -/
theorem pieceOf_offs (sz : List ℕ) {t u : ℕ} (ht : t < sz.length) (hu : u < sz.getD t 0) :
    pieceOf sz (offs sz t + u) = t := by
  induction sz generalizing t with
  | nil => simp at ht
  | cons s sz ih =>
    cases t with
    | zero =>
      simp only [List.getD_cons_zero] at hu
      simp [pieceOf, hu]
    | succ t =>
      simp only [List.getD_cons_succ] at hu
      rw [offs_cons_succ, pieceOf, ite_eq_right_iff.2 (fun h => by omega),
        show s + offs sz t + u - s = offs sz t + u by omega, ih (by simpa using ht) hu]

/-- Every coordinate below the total size lies in a block. -/
theorem exists_offs (sz : List ℕ) {x : ℕ} (hx : x < sz.sum) :
    ∃ t < sz.length, ∃ u < sz.getD t 0, x = offs sz t + u := by
  induction sz generalizing x with
  | nil => simp at hx
  | cons s sz ih =>
    by_cases h : x < s
    · exact ⟨0, by simp, x, by simpa using h, by simp⟩
    · obtain ⟨t, ht, u, hu, e⟩ := ih (x := x - s) (by simp at hx; omega)
      exact ⟨t + 1, by simpa using ht, u, by simpa using hu, by rw [offs_cons_succ]; omega⟩

/-- Sums of products over blocks. -/
theorem sum_map_mul (sz : List ℕ) (b : ℕ) : (sz.map (· * b)).sum = sz.sum * b := by
  induction sz with
  | nil => simp
  | cons s sz ih => simp [ih, Nat.add_mul]

theorem offs_map_mul (sz : List ℕ) (b t : ℕ) : offs (sz.map (· * b)) t = offs sz t * b := by
  unfold offs
  rw [← List.map_take, sum_map_mul]

theorem sum_map_mul_left (sz : List ℕ) (b : ℕ) : (sz.map (b * ·)).sum = b * sz.sum := by
  induction sz with
  | nil => simp
  | cons s sz ih => simp [ih, Nat.mul_add]

theorem offs_map_mul_left (sz : List ℕ) (b t : ℕ) : offs (sz.map (b * ·)) t = b * offs sz t := by
  unfold offs
  rw [← List.map_take, sum_map_mul_left]

end Blocks

/-- **Block-diagonal matrices** (entries at natural-number indices, `mv`): on the consecutive
coordinate blocks of sizes `sz`, the matrix `A` has the diagonal blocks `B t` and zero blocks off
the diagonal. -/
def BlockDiagMV {K : Type*} [Zero K] (sz : List ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (B : ℕ → ℕ → ℕ → K) : Prop :=
  ∀ t < sz.length, ∀ t' < sz.length, ∀ u < sz.getD t 0, ∀ v < sz.getD t' 0,
    mv A (offs sz t + u) (offs sz t' + v) = if t = t' then B t u v else 0

/-! ### Block-diagonal sums of tensor modules -/

section Flatten

variable {K : Type*} [CommRing K] {p : ℕ} {d : ℕ → ℕ}
  (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)

theorem shapeDim_flatten (Zs : List TensorShape) :
    shapeDim d Zs.flatten = (Zs.map (shapeDim d)).sum := by
  induction Zs with
  | nil => rfl
  | cons Z Zs ih => rw [List.flatten_cons, Deg2.W3Eval.shapeDim_append, ih]; simp

/-- **The entries of a block-diagonal sum of tensor modules**, at coordinates inside the blocks. -/
theorem mv_shapeMat_flatten (Zs : List TensorShape) {i j k l : ℕ} (hi : i < Zs.length)
    (hj : j < Zs.length) (hk : k < shapeDim d (Zs.getD i [])) (hl : l < shapeDim d (Zs.getD j [])) :
    mv (shapeMat p d M Zs.flatten) (offs (Zs.map (shapeDim d)) i + k)
        (offs (Zs.map (shapeDim d)) j + l) =
      if i = j then mv (shapeMat p d M (Zs.getD i [])) k l else 0 := by
  induction Zs generalizing i j with
  | nil => simp at hi
  | cons Z Zs ih =>
    rw [List.flatten_cons, Deg2.W3Eval.mv_shapeMat_append]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at hk
      cases j with
      | zero =>
        simp only [List.getD_cons_zero] at hl
        rw [List.map_cons, offs_zero, zero_add, zero_add, ite_eq_left hk, ite_eq_left hl, ite_eq_left rfl,
          List.getD_cons_zero]
      | succ j =>
        simp only [List.getD_cons_succ] at hl
        rw [List.map_cons, offs_cons_succ, offs_zero, zero_add, ite_eq_left hk,
          ite_eq_right (show ¬ (shapeDim d Z + offs (Zs.map (shapeDim d)) j + l < shapeDim d Z) by omega),
          ite_eq_right (show ¬ (0 = j + 1) by omega)]
    | succ i =>
      simp only [List.getD_cons_succ] at hk
      cases j with
      | zero =>
        simp only [List.getD_cons_zero] at hl
        rw [List.map_cons, offs_cons_succ, offs_zero, zero_add,
          ite_eq_right (show ¬ (shapeDim d Z + offs (Zs.map (shapeDim d)) i + k < shapeDim d Z) by omega),
          ite_eq_left hl, ite_eq_right (show ¬ (i + 1 = 0) by omega)]
      | succ j =>
        simp only [List.getD_cons_succ] at hl
        rw [List.map_cons, offs_cons_succ, offs_cons_succ,
          ite_eq_right (show ¬ (shapeDim d Z + offs (Zs.map (shapeDim d)) i + k < shapeDim d Z) by omega),
          ite_eq_right (show ¬ (shapeDim d Z + offs (Zs.map (shapeDim d)) j + l < shapeDim d Z) by omega),
          Nat.add_assoc, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
          ih (by simpa using hi) (by simpa using hj) hk hl, List.getD_cons_succ]
        simp only [Nat.add_right_cancel_iff]

/-- The entries of a tensor module with one summand. -/
theorem mv_shapeMat_single (c : Component) {k l : ℕ} (hk : k < compDim d c) (hl : l < compDim d c) :
    mv (shapeMat p d M [c]) k l = mv (compMat p d M c) k l := by
  show mv (blockSum (compMat p d M c) (shapeMat p d M [])) k l = _
  rw [mv_blockSum, ite_eq_left hk, ite_eq_left hl]

theorem mv_kron_one_right {a : ℕ} (A : Matrix (Fin a) (Fin a) K) (k l : ℕ) :
    mv (kron A (1 : Matrix (Fin 1) (Fin 1) K)) k l = mv A k l := by
  rw [mv_kron, Nat.div_one, Nat.div_one, Nat.mod_one, Nat.mod_one, mv_one_one]
  simp

theorem map_range_getD {α β : Type*} (sz : List α) (x : α) (g : α → β) :
    (List.range sz.length).map (fun t => g (sz.getD t x)) = sz.map g := by
  refine List.ext_getElem (by simp) fun t h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h1]

end Flatten

/-! ### The pieces of the factor modules -/

section Pieces

variable (pz : ℕ → List (Option ℕ × ℕ))

/-- The sizes of the pieces of the module `i`. -/
def szs (i : ℕ) : List ℕ := (pz i).map Prod.snd

/-- The summand of the piece `t` of the factor `f`: the new argument space with the dual flag of
`f` (no twist), or nothing for a piece acted on trivially. -/
def pcF (f : Factor) (t : ℕ) : Component :=
  match ((pz f.idx).getD t (none, 0)).1 with
  | some a => [⟨a, f.dual, 0⟩]
  | none => []

/-- **The expansion of a summand** of degree at most two: one summand for each piece (or each pair
of pieces). Summands of higher degree are dropped (they do not occur). -/
def expC : Component → TensorShape
  | [] => [[]]
  | [f] => (List.range (pz f.idx).length).map (pcF pz f)
  | [f, g] => (List.range (pz f.idx).length).flatMap fun t =>
      (List.range (pz g.idx).length).map fun s => pcF pz f t ++ pcF pz g s
  | _ => []

/-- The expanded tensor module. -/
def expS (Z : TensorShape) : TensorShape := Z.flatMap (expC pz)

variable (d : ℕ → ℕ)

/-- **The source of a coordinate of the expanded summand**: the coordinate `k` of the piece pair
`(t, s)`, at position `(u, w)` inside it, comes from the coordinate `(o_t + u, o'_s + w)` of
`U ⊗ W`. -/
def srcC : Component → ℕ → ℕ
  | [f, g], k =>
    let t := pieceOf (szs pz f.idx) (k / d g.idx)
    let st := (szs pz f.idx).getD t 0
    let k1 := k - offs (szs pz f.idx) t * d g.idx
    let s := pieceOf (szs pz g.idx) (k1 / st)
    let r := (szs pz g.idx).getD s 0
    let k2 := k1 - st * offs (szs pz g.idx) s
    (offs (szs pz f.idx) t + k2 / r) * d g.idx + offs (szs pz g.idx) s + k2 % r
  | _, k => k

/-- **The source of a coordinate of the expanded tensor module.** -/
def srcS (Z : TensorShape) (k : ℕ) : ℕ :=
  offs (Z.map (compDim d)) (pieceOf (Z.map (compDim d)) k) +
    srcC pz d (Z.getD (pieceOf (Z.map (compDim d)) k) [])
      (k - offs (Z.map (compDim d)) (pieceOf (Z.map (compDim d)) k))

variable {pz d}

/-- The pieces of the module `i` fit: the sizes sum to `d i`, and each piece is a new argument
space of its size or a one-dimensional piece. -/
structure PzOK (d' : ℕ → ℕ) (i : ℕ) : Prop where
  sum : (szs pz i).sum = d i
  dim : ∀ t < (pz i).length, ∀ a, ((pz i).getD t (none, 0)).1 = some a →
    d' a = ((pz i).getD t (none, 0)).2
  one : ∀ t < (pz i).length, ((pz i).getD t (none, 0)).1 = none → ((pz i).getD t (none, 0)).2 = 1

theorem length_szs (i : ℕ) : (szs pz i).length = (pz i).length := by simp [szs]

theorem getD_szs (i t : ℕ) : (szs pz i).getD t 0 = ((pz i).getD t (none, 0)).2 := by
  unfold szs
  by_cases ht : t < (pz i).length
  · rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getD_eq_getElem _ _ ht]; simp
  · rw [List.getD_eq_default _ _ (by simpa using ht), List.getD_eq_default _ _ (by omega)]

theorem compDim_pcF {d' : ℕ → ℕ} {f : Factor} (h : PzOK (pz := pz) (d := d) d' f.idx) {t : ℕ}
    (ht : t < (pz f.idx).length) : compDim d' (pcF pz f t) = (szs pz f.idx).getD t 0 := by
  rw [getD_szs]
  unfold pcF
  split
  · next a ha => show d' a * 1 = _; rw [mul_one, h.dim t ht a ha]
  · next ha => exact (h.one t ht ha).symm

theorem compDim_append (d : ℕ → ℕ) (c c' : Component) :
    compDim d (c ++ c') = compDim d c * compDim d c' := by
  simp [compDim, List.prod_append]

variable (pz) in
/-- The expanded summands of the pieces `t` of `f` and all pieces of `g`. -/
def inner (f g : Factor) (t : ℕ) : TensorShape :=
  (List.range (pz g.idx).length).map fun s => pcF pz f t ++ pcF pz g s

theorem expC_two (f g : Factor) :
    expC pz [f, g] = ((List.range (pz f.idx).length).map (inner pz f g)).flatten := by
  simp only [expC, List.flatMap]; rfl

theorem shapeDim_inner {d' : ℕ → ℕ} {f g : Factor} (hf : PzOK (pz := pz) (d := d) d' f.idx)
    (hg : PzOK (pz := pz) (d := d) d' g.idx) {t : ℕ} (ht : t < (pz f.idx).length) :
    shapeDim d' (inner pz f g t) = (szs pz f.idx).getD t 0 * d g.idx := by
  unfold inner shapeDim
  rw [List.map_map]
  rw [show (List.range (pz g.idx).length).map (compDim d' ∘ fun s => pcF pz f t ++ pcF pz g s) =
      (List.range (szs pz g.idx).length).map
        (fun s => (szs pz f.idx).getD t 0 * (szs pz g.idx).getD s 0) from ?_,
    map_range_getD _ _ ((szs pz f.idx).getD t 0 * ·), sum_map_mul_left, hg.sum]
  rw [length_szs]
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp_apply, compDim_append, compDim_pcF hf ht,
    compDim_pcF hg (List.mem_range.1 hs)]

theorem shapeDim_expC {d' : ℕ → ℕ} {c : Component} (hc : c.length ≤ 2)
    (h : ∀ f ∈ c, PzOK (pz := pz) (d := d) d' f.idx) :
    shapeDim d' (expC pz c) = compDim d c := by
  match c, hc with
  | [], _ => rfl
  | [f], _ =>
    have hf := h f (by simp)
    simp only [expC, shapeDim, List.map_map]
    rw [show (List.range (pz f.idx).length).map (compDim d' ∘ pcF pz f) =
        (List.range (szs pz f.idx).length).map (fun t => (szs pz f.idx).getD t 0) from ?_,
      map_range_getD _ _ (fun x => x), List.map_id', hf.sum]
    · simp [compDim]
    · rw [length_szs]
      refine List.map_congr_left fun t ht => ?_
      exact compDim_pcF hf (List.mem_range.1 ht)
  | [f, g], _ =>
    have hf := h f (by simp)
    have hg := h g (by simp)
    rw [expC_two, shapeDim_flatten, List.map_map]
    rw [show (List.range (pz f.idx).length).map (shapeDim d' ∘ inner pz f g) =
        (List.range (szs pz f.idx).length).map (fun t => (szs pz f.idx).getD t 0 * d g.idx) from ?_,
      map_range_getD _ _ (· * d g.idx), sum_map_mul, hf.sum]
    · simp [compDim]
    · rw [length_szs]
      exact List.map_congr_left fun t ht => shapeDim_inner hf hg (List.mem_range.1 ht)

/-! ### The summands of the expansion -/

theorem pcF_length (f : Factor) (t : ℕ) : (pcF pz f t).length ≤ 1 := by
  unfold pcF; split <;> simp

theorem mem_pcF {f f' : Factor} {t : ℕ} (h : f' ∈ pcF pz f t) :
    t < (pz f.idx).length ∧ ((pz f.idx).getD t (none, 0)).1 = some f'.idx := by
  unfold pcF at h
  split at h
  · next a ha =>
    rw [List.mem_singleton] at h
    subst h
    refine ⟨?_, ha⟩
    by_contra ht
    rw [List.getD_eq_default _ _ (by omega)] at ha
    simp at ha
  · simp at h

/-- The summands of the expansion of `c` have at most as many factors as `c`, and their factors
are labelled pieces of the factors of `c`. -/
theorem mem_expC {c c' : Component} (h : c' ∈ expC pz c) :
    c'.length ≤ c.length ∧ ∀ f' ∈ c', ∃ f ∈ c, ∃ t < (pz f.idx).length,
      ((pz f.idx).getD t (none, 0)).1 = some f'.idx := by
  match c, h with
  | [], h =>
    simp only [expC, List.mem_singleton] at h
    subst h
    simp
  | [f], h =>
    simp only [expC, List.mem_map] at h
    obtain ⟨t, -, rfl⟩ := h
    refine ⟨pcF_length f t, fun f' hf' => ⟨f, by simp, t, mem_pcF hf'⟩⟩
  | [f, g], h =>
    simp only [expC, List.mem_flatMap, List.mem_map] at h
    obtain ⟨t, -, s, -, rfl⟩ := h
    refine ⟨?_, fun f' hf' => ?_⟩
    · rw [List.length_append]
      have := pcF_length (pz := pz) f t
      have := pcF_length (pz := pz) g s
      simp only [List.length_cons, List.length_nil]
      omega
    · rcases List.mem_append.1 hf' with hf' | hf'
      · exact ⟨f, by simp, t, mem_pcF hf'⟩
      · exact ⟨g, by simp, s, mem_pcF hf'⟩
  | _ :: _ :: _ :: _, h => simp [expC] at h

theorem mem_expS {Z : TensorShape} {c' : Component} (h : c' ∈ expS pz Z) :
    ∃ c ∈ Z, c'.length ≤ c.length ∧ ∀ f' ∈ c', ∃ f ∈ c, ∃ t < (pz f.idx).length,
      ((pz f.idx).getD t (none, 0)).1 = some f'.idx := by
  unfold expS at h
  obtain ⟨c, hc, h'⟩ := List.mem_flatMap.1 h
  exact ⟨c, hc, mem_expC h'⟩

/-! ### The source coordinates of a summand with two factors -/

/-- The coordinate of the piece pair `(t, s)` at position `(u, w)` in the expanded summand. -/
def encC (szf szg : List ℕ) (b t s u w : ℕ) : ℕ :=
  offs szf t * b + szf.getD t 0 * offs szg s + u * szg.getD s 0 + w

theorem srcC_enc (f g : Factor) {t s u w : ℕ} (ht : t < (szs pz f.idx).length)
    (hs : s < (szs pz g.idx).length) (hu : u < (szs pz f.idx).getD t 0)
    (hw : w < (szs pz g.idx).getD s 0) (hb : (szs pz g.idx).sum = d g.idx) :
    srcC pz d [f, g] (encC (szs pz f.idx) (szs pz g.idx) (d g.idx) t s u w) =
      (offs (szs pz f.idx) t + u) * d g.idx + offs (szs pz g.idx) s + w := by
  set szf := szs pz f.idx
  set szg := szs pz g.idx
  set b := d g.idx
  set st := szf.getD t 0
  set r := szg.getD s 0
  have hr : 0 < r := by omega
  have hst : 0 < st := by omega
  have hsb : offs szg s + r ≤ b := hb ▸ offs_add_le szg s hs
  -- the inner part is below `st * b`
  have hin : st * offs szg s + u * r + w < st * b := by
    have : u * r + w < st * r := by
      calc u * r + w < u * r + r := by omega
        _ = (u + 1) * r := by ring
        _ ≤ st * r := Nat.mul_le_mul_right _ hu
    calc st * offs szg s + u * r + w < st * offs szg s + st * r := by omega
      _ = st * (offs szg s + r) := by ring
      _ ≤ st * b := Nat.mul_le_mul_left _ hsb
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, Nat.mul_zero] at hin; omega
    · exact h0
  have e1 : encC szf szg b t s u w / b = offs szf t + (st * offs szg s + u * r + w) / b := by
    unfold encC
    rw [show offs szf t * b + szf.getD t 0 * offs szg s + u * szg.getD s 0 + w =
        (st * offs szg s + u * r + w) + offs szf t * b by ring, Nat.add_mul_div_right _ _ hb0]
    ring
  have hq : (st * offs szg s + u * r + w) / b < st := (Nat.div_lt_iff_lt_mul hb0).2 hin
  have ht' : pieceOf szf (encC szf szg b t s u w / b) = t := by
    rw [e1]; exact pieceOf_offs szf ht hq
  have e2 : encC szf szg b t s u w - offs szf t * b = st * offs szg s + u * r + w := by
    show offs szf t * b + st * offs szg s + u * r + w - offs szf t * b = _; omega
  have e3 : (st * offs szg s + u * r + w) / st = offs szg s + (u * r + w) / st := by
    rw [show st * offs szg s + u * r + w = (u * r + w) + offs szg s * st by ring,
      Nat.add_mul_div_right _ _ hst]
    ring
  have hq2 : (u * r + w) / st < r := by
    rw [Nat.div_lt_iff_lt_mul hst]
    calc u * r + w < u * r + r := by omega
      _ = (u + 1) * r := by ring
      _ ≤ st * r := Nat.mul_le_mul_right _ hu
      _ = r * st := by ring
  have hs' : pieceOf szg ((st * offs szg s + u * r + w) / st) = s := by
    rw [e3]; exact pieceOf_offs szg hs hq2
  have e4 : st * offs szg s + u * r + w - st * offs szg s = u * r + w := by omega
  have e5 : (u * r + w) / r = u := by
    rw [show u * r + w = w + u * r by ring, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hw,
      zero_add]
  have e6 : (u * r + w) % r = w := by
    rw [show u * r + w = w + u * r by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
  show (offs szf (pieceOf szf (encC szf szg b t s u w / b)) +
      (encC szf szg b t s u w - offs szf (pieceOf szf (encC szf szg b t s u w / b)) * b -
        szf.getD (pieceOf szf (encC szf szg b t s u w / b)) 0 * offs szg (pieceOf szg
          ((encC szf szg b t s u w - offs szf (pieceOf szf (encC szf szg b t s u w / b)) * b) /
            szf.getD (pieceOf szf (encC szf szg b t s u w / b)) 0))) /
        szg.getD (pieceOf szg ((encC szf szg b t s u w -
          offs szf (pieceOf szf (encC szf szg b t s u w / b)) * b) /
            szf.getD (pieceOf szf (encC szf szg b t s u w / b)) 0)) 0) * b +
      offs szg (pieceOf szg ((encC szf szg b t s u w -
        offs szf (pieceOf szf (encC szf szg b t s u w / b)) * b) /
          szf.getD (pieceOf szf (encC szf szg b t s u w / b)) 0)) +
      (encC szf szg b t s u w - offs szf (pieceOf szf (encC szf szg b t s u w / b)) * b -
        szf.getD (pieceOf szf (encC szf szg b t s u w / b)) 0 * offs szg (pieceOf szg
          ((encC szf szg b t s u w - offs szf (pieceOf szf (encC szf szg b t s u w / b)) * b) /
            szf.getD (pieceOf szf (encC szf szg b t s u w / b)) 0))) %
        szg.getD (pieceOf szg ((encC szf szg b t s u w -
          offs szf (pieceOf szf (encC szf szg b t s u w / b)) * b) /
            szf.getD (pieceOf szf (encC szf szg b t s u w / b)) 0)) 0 = _
  rw [ht', e2, hs', e4, e5, e6]

theorem exists_encC {szf szg : List ℕ} {b k : ℕ} (hb : szg.sum = b) (hk : k < szf.sum * b) :
    ∃ t < szf.length, ∃ s < szg.length, ∃ u < szf.getD t 0, ∃ w < szg.getD s 0,
      k = encC szf szg b t s u w := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hk; omega
  obtain ⟨t, ht, q, hq, e⟩ := exists_offs szf (x := k / b) ((Nat.div_lt_iff_lt_mul hb0).2 hk)
  set st := szf.getD t 0
  have hk1 : k - offs szf t * b < (szg.map (st * ·)).sum := by
    rw [sum_map_mul_left, hb]
    have h1 := Nat.div_add_mod' k b
    have h2 := Nat.mod_lt k hb0
    rw [e, Nat.add_mul] at h1
    calc k - offs szf t * b = q * b + k % b := by omega
      _ < q * b + b := by omega
      _ = (q + 1) * b := by ring
      _ ≤ st * b := Nat.mul_le_mul_right _ hq
      _ = b * st := by ring
      _ = st * b := by ring
  obtain ⟨s, hs, y, hy, e'⟩ := exists_offs _ hk1
  rw [List.length_map] at hs
  have hgy : (szg.map (st * ·)).getD s 0 = st * szg.getD s 0 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getD_eq_getElem _ _ hs]; simp
  rw [hgy] at hy
  rw [offs_map_mul_left] at e'
  have hr : 0 < szg.getD s 0 := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hy; omega
  refine ⟨t, ht, s, hs, y / szg.getD s 0, ?_, y % szg.getD s 0, Nat.mod_lt _ hr, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hr]; exact hy
  · have h1 := Nat.div_add_mod' k b
    rw [e, Nat.add_mul] at h1
    have h5 := (Nat.div_add_mod' y (szg.getD s 0)).symm
    show k = offs szf t * b + st * offs szg s + y / szg.getD s 0 * szg.getD s 0 +
      y % szg.getD s 0
    omega

/-! ### The entries of the expanded summands -/

section Entries

variable {K : Type*} [CommRing K] {p : ℕ} {d' : ℕ → ℕ}
  (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
  (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) K)

variable (pz) (d) (p) in
/-- The factor matrix of `f` is block-diagonal on the pieces of its module, with the matrices of
the summands of the pieces as blocks. -/
def BDf (f : Factor) : Prop :=
  BlockDiagMV (szs pz f.idx) (factorMat p d M f) (fun t u v => mv (compMat p d' M' (pcF pz f t)) u v)

theorem mv_pc_append {f : Factor} (hf : PzOK (pz := pz) (d := d) d' f.idx) {t : ℕ}
    (ht : t < (pz f.idx).length) (c' : Component) {u u' w w' : ℕ}
    (hu : u < (szs pz f.idx).getD t 0) (hu' : u' < (szs pz f.idx).getD t 0)
    (hw : w < compDim d' c') (hw' : w' < compDim d' c') :
    mv (compMat p d' M' (pcF pz f t ++ c')) (u * compDim d' c' + w) (u' * compDim d' c' + w') =
      mv (compMat p d' M' (pcF pz f t)) u u' * mv (compMat p d' M' c') w w' := by
  rw [getD_szs] at hu hu'
  unfold pcF
  split
  · next a ha =>
    show mv (kron (factorMat p d' M' ⟨a, f.dual, 0⟩) (compMat p d' M' c')) _ _ =
      mv (kron (factorMat p d' M' ⟨a, f.dual, 0⟩) (1 : Matrix (Fin 1) (Fin 1) K)) u u' * _
    rw [mv_kron_digits _ _ hw hw', mv_kron_one_right]
  · next ha =>
    have h1 := hf.one t ht ha
    obtain rfl : u = 0 := by omega
    obtain rfl : u' = 0 := by omega
    show mv (compMat p d' M' c') (0 * compDim d' c' + w) (0 * compDim d' c' + w') =
      mv (1 : Matrix (Fin 1) (Fin 1) K) 0 0 * _
    rw [mv_one_one, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
    simp

theorem expC_one (f : Factor) :
    expC pz [f] = ((List.range (pz f.idx).length).map fun t => [pcF pz f t]).flatten := by
  simp only [expC]
  induction (List.range (pz f.idx).length) with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

theorem inner_eq (f g : Factor) (t : ℕ) :
    inner pz f g t =
      ((List.range (pz g.idx).length).map fun s => [pcF pz f t ++ pcF pz g s]).flatten := by
  simp only [inner]
  induction (List.range (pz g.idx).length) with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

theorem map_shapeDim_one {f : Factor} (hf : PzOK (pz := pz) (d := d) d' f.idx) :
    ((List.range (pz f.idx).length).map fun t => [pcF pz f t]).map (shapeDim d') = szs pz f.idx := by
  refine List.ext_getElem (by simp [length_szs]) fun t h1 h2 => ?_
  have ht : t < (pz f.idx).length := by simpa using h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  simp only [shapeDim, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [compDim_pcF hf ht, List.getD_eq_getElem _ _ h2]

/-- **The entries of the expansion of a summand with one factor.** -/
theorem mv_expC_one {f : Factor} (hf : PzOK (pz := pz) (d := d) d' f.idx)
    (hbd : BDf pz d p M M' f) {k l : ℕ} (hk : k < d f.idx) (hl : l < d f.idx) :
    mv (shapeMat p d' M' (expC pz [f])) k l = mv (compMat p d M [f]) k l := by
  obtain ⟨t, ht, u, hu, rfl⟩ := exists_offs (szs pz f.idx) (x := k) (by rw [hf.sum]; exact hk)
  obtain ⟨t', ht', v, hv, rfl⟩ := exists_offs (szs pz f.idx) (x := l) (by rw [hf.sum]; exact hl)
  rw [length_szs] at ht ht'
  have hZ := map_shapeDim_one hf
  have hlen : ((List.range (pz f.idx).length).map fun t => [pcF pz f t]).length =
      (pz f.idx).length := by simp
  have hget : ∀ t < (pz f.idx).length,
      ((List.range (pz f.idx).length).map fun t => [pcF pz f t]).getD t [] = [pcF pz f t] :=
    fun t ht => by rw [List.getD_eq_getElem _ _ (by simpa using ht)]; simp
  have hdim : ∀ t < (pz f.idx).length, ∀ u < (szs pz f.idx).getD t 0,
      u < shapeDim d' [pcF pz f t] := fun t ht u hu => by
    simp only [shapeDim, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      compDim_pcF hf ht]
    exact hu
  rw [expC_one, ← hZ, mv_shapeMat_flatten M' _ (by rw [hlen]; exact ht) (by rw [hlen]; exact ht')
    (by rw [hget t ht]; exact hdim t ht u hu) (by rw [hget t' ht']; exact hdim t' ht' v hv)]
  show _ = mv (kron (factorMat p d M f) (1 : Matrix (Fin 1) (Fin 1) K)) _ _
  rw [mv_kron_one_right, hZ, hbd t (by rw [length_szs]; exact ht) t' (by rw [length_szs]; exact ht')
    u hu v hv]
  by_cases htt : t = t'
  · subst htt
    rw [ite_eq_left rfl, ite_eq_left rfl, hget t ht,
      mv_shapeMat_single M' _ (by rw [compDim_pcF hf ht]; exact hu)
        (by rw [compDim_pcF hf ht]; exact hv)]
  · rw [ite_eq_right htt, ite_eq_right htt]

theorem map_shapeDim_inner {f g : Factor} (hf : PzOK (pz := pz) (d := d) d' f.idx)
    (hg : PzOK (pz := pz) (d := d) d' g.idx) :
    ((List.range (pz f.idx).length).map (inner pz f g)).map (shapeDim d') =
      (szs pz f.idx).map (· * d g.idx) := by
  refine List.ext_getElem (by simp [length_szs]) fun t h1 h2 => ?_
  have ht : t < (pz f.idx).length := by simpa using h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_map,
    shapeDim_inner hf hg ht, List.getD_eq_getElem _ _ (by simpa using h2)]

theorem map_shapeDim_inner2 {f g : Factor} (hf : PzOK (pz := pz) (d := d) d' f.idx)
    (hg : PzOK (pz := pz) (d := d) d' g.idx) {t : ℕ} (ht : t < (pz f.idx).length) :
    ((List.range (pz g.idx).length).map fun s => [pcF pz f t ++ pcF pz g s]).map (shapeDim d') =
      (szs pz g.idx).map ((szs pz f.idx).getD t 0 * ·) := by
  refine List.ext_getElem (by simp [length_szs]) fun s h1 h2 => ?_
  have hs : s < (pz g.idx).length := by simpa using h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_map]
  simp only [shapeDim, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [compDim_append, compDim_pcF hf ht, compDim_pcF hg hs]
  congr 1
  exact List.getD_eq_getElem _ _ (by simpa using h2)

/-- **The entries of the expansion of a summand with two factors**, at source coordinates. -/
theorem mv_expC_two {f g : Factor} (hf : PzOK (pz := pz) (d := d) d' f.idx)
    (hg : PzOK (pz := pz) (d := d) d' g.idx) (hbf : BDf pz d p M M' f) (hbg : BDf pz d p M M' g)
    {k l : ℕ} (hk : k < compDim d [f, g]) (hl : l < compDim d [f, g]) :
    mv (shapeMat p d' M' (expC pz [f, g])) k l =
      mv (compMat p d M [f, g]) (srcC pz d [f, g] k) (srcC pz d [f, g] l) := by
  have hc : compDim d [f, g] = (szs pz f.idx).sum * d g.idx := by
    rw [hf.sum]; simp [compDim]
  rw [hc] at hk hl
  obtain ⟨t, ht, s, hs, u, hu, w, hw, rfl⟩ := exists_encC hg.sum hk
  obtain ⟨t', ht', s', hs', u', hu', w', hw', rfl⟩ := exists_encC hg.sum hl
  rw [srcC_enc f g ht hs hu hw hg.sum, srcC_enc f g ht' hs' hu' hw' hg.sum]
  rw [length_szs] at ht ht' hs hs'
  -- the right side
  have hbr : ∀ {s w}, s < (pz g.idx).length → w < (szs pz g.idx).getD s 0 → offs (szs pz g.idx) s + w < compDim d [g] :=
    fun {s w} hs hw => by
      have := offs_add_le (szs pz g.idx) s (by rw [length_szs]; exact hs)
      show offs (szs pz g.idx) s + w < d g.idx * 1
      rw [Nat.mul_one, ← hg.sum]; omega
  have eR : mv (compMat p d M [f, g]) ((offs (szs pz f.idx) t + u) * (d g.idx) + offs (szs pz g.idx) s + w)
      ((offs (szs pz f.idx) t' + u') * (d g.idx) + offs (szs pz g.idx) s' + w') =
      mv (factorMat p d M f) (offs (szs pz f.idx) t + u) (offs (szs pz f.idx) t' + u') *
        mv (factorMat p d M g) (offs (szs pz g.idx) s + w) (offs (szs pz g.idx) s' + w') := by
    show mv (kron (factorMat p d M f) (compMat p d M [g])) _ _ = _
    rw [Nat.add_assoc, Nat.add_assoc,
      show (offs (szs pz f.idx) t + u) * d g.idx = (offs (szs pz f.idx) t + u) * compDim d [g] by
        simp [compDim],
      show (offs (szs pz f.idx) t' + u') * d g.idx = (offs (szs pz f.idx) t' + u') * compDim d [g] by
        simp [compDim],
      mv_kron_digits _ _ (hbr hs hw) (hbr hs' hw')]
    show _ * mv (kron (factorMat p d M g) (1 : Matrix (Fin 1) (Fin 1) K)) _ _ = _
    rw [mv_kron_one_right]
  rw [eR, hbf t (by rw [length_szs]; exact ht) t' (by rw [length_szs]; exact ht') u hu u' hu',
    hbg s (by rw [length_szs]; exact hs) s' (by rw [length_szs]; exact hs') w hw w' hw']
  -- the left side, first level: the pieces of `f`
  have hlen1 : ((List.range (pz f.idx).length).map (inner pz f g)).length = (pz f.idx).length := by
    simp
  have hget1 : ∀ t < (pz f.idx).length,
      ((List.range (pz f.idx).length).map (inner pz f g)).getD t [] = inner pz f g t :=
    fun t ht => by rw [List.getD_eq_getElem _ _ (by simpa using ht)]; simp
  have hZ1 := map_shapeDim_inner hf hg
  have hin : ∀ {t s u w}, t < (pz f.idx).length → s < (pz g.idx).length → u < (szs pz f.idx).getD t 0 →
      w < (szs pz g.idx).getD s 0 → (szs pz f.idx).getD t 0 * offs (szs pz g.idx) s + u * (szs pz g.idx).getD s 0 + w <
        shapeDim d' (inner pz f g t) := fun {t s u w} ht hs hu hw => by
    rw [shapeDim_inner hf hg ht]
    have hsb : offs (szs pz g.idx) s + (szs pz g.idx).getD s 0 ≤ (d g.idx) := by
      rw [← hg.sum]; exact offs_add_le (szs pz g.idx) s (by rw [length_szs]; exact hs)
    have : u * (szs pz g.idx).getD s 0 + w < (szs pz f.idx).getD t 0 * (szs pz g.idx).getD s 0 := by
      calc u * (szs pz g.idx).getD s 0 + w < u * (szs pz g.idx).getD s 0 + (szs pz g.idx).getD s 0 := by omega
        _ = (u + 1) * (szs pz g.idx).getD s 0 := by ring
        _ ≤ (szs pz f.idx).getD t 0 * (szs pz g.idx).getD s 0 := Nat.mul_le_mul_right _ hu
    calc (szs pz f.idx).getD t 0 * offs (szs pz g.idx) s + u * (szs pz g.idx).getD s 0 + w
        < (szs pz f.idx).getD t 0 * offs (szs pz g.idx) s + (szs pz f.idx).getD t 0 * (szs pz g.idx).getD s 0 := by omega
      _ = (szs pz f.idx).getD t 0 * (offs (szs pz g.idx) s + (szs pz g.idx).getD s 0) := by ring
      _ ≤ (szs pz f.idx).getD t 0 * (d g.idx) := Nat.mul_le_mul_left _ hsb
  have eL1 : ∀ {t s u w}, encC (szs pz f.idx) (szs pz g.idx) (d g.idx) t s u w =
      offs (((List.range (pz f.idx).length).map (inner pz f g)).map (shapeDim d')) t +
        ((szs pz f.idx).getD t 0 * offs (szs pz g.idx) s + u * (szs pz g.idx).getD s 0 + w) := fun {t s u w} => by
    rw [hZ1, offs_map_mul]; unfold encC; ring
  rw [expC_two, eL1, eL1, mv_shapeMat_flatten M' _ (by rw [hlen1]; exact ht)
    (by rw [hlen1]; exact ht') (by rw [hget1 t ht]; exact hin ht hs hu hw)
    (by rw [hget1 t' ht']; exact hin ht' hs' hu' hw')]
  by_cases htt : t = t'
  · subst htt
    rw [ite_eq_left rfl, ite_eq_left rfl, hget1 t ht, inner_eq]
    -- second level: the pieces of `g`
    have hlen2 : ((List.range (pz g.idx).length).map fun s => [pcF pz f t ++ pcF pz g s]).length =
        (pz g.idx).length := by simp
    have hget2 : ∀ s < (pz g.idx).length,
        ((List.range (pz g.idx).length).map fun s => [pcF pz f t ++ pcF pz g s]).getD s [] =
          [pcF pz f t ++ pcF pz g s] :=
      fun s hs => by rw [List.getD_eq_getElem _ _ (by simpa using hs)]; simp
    have hZ2 := map_shapeDim_inner2 hf hg ht
    have hcd : ∀ s < (pz g.idx).length,
        compDim d' (pcF pz f t ++ pcF pz g s) = (szs pz f.idx).getD t 0 * (szs pz g.idx).getD s 0 := fun s hs => by
      rw [compDim_append, compDim_pcF hf ht, compDim_pcF hg hs]
    have hin2 : ∀ {s u w}, s < (pz g.idx).length → u < (szs pz f.idx).getD t 0 → w < (szs pz g.idx).getD s 0 →
        u * (szs pz g.idx).getD s 0 + w < shapeDim d' [pcF pz f t ++ pcF pz g s] := fun {s u w} hs hu hw => by
      simp only [shapeDim, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, hcd s hs]
      calc u * (szs pz g.idx).getD s 0 + w < u * (szs pz g.idx).getD s 0 + (szs pz g.idx).getD s 0 := by omega
        _ = (u + 1) * (szs pz g.idx).getD s 0 := by ring
        _ ≤ (szs pz f.idx).getD t 0 * (szs pz g.idx).getD s 0 := Nat.mul_le_mul_right _ hu
    have eL2 : ∀ {s u w}, (szs pz f.idx).getD t 0 * offs (szs pz g.idx) s + u * (szs pz g.idx).getD s 0 + w =
        offs (((List.range (pz g.idx).length).map fun s => [pcF pz f t ++ pcF pz g s]).map
          (shapeDim d')) s + (u * (szs pz g.idx).getD s 0 + w) := fun {s u w} => by
      rw [hZ2, offs_map_mul_left]; ring
    rw [eL2, eL2, mv_shapeMat_flatten M' _ (by rw [hlen2]; exact hs)
      (by rw [hlen2]; exact hs') (by rw [hget2 s hs]; exact hin2 hs hu hw)
      (by rw [hget2 s' hs']; exact hin2 hs' hu' hw')]
    by_cases hss : s = s'
    · subst hss
      rw [ite_eq_left rfl, ite_eq_left rfl, hget2 s hs,
        mv_shapeMat_single M' _ (by rw [hcd s hs]; exact (hin2 hs hu hw).trans_le (by
          simp [shapeDim, hcd s hs])) (by rw [hcd s hs]; exact (hin2 hs hu' hw').trans_le (by
          simp [shapeDim, hcd s hs]))]
      have hr := compDim_pcF hg hs
      rw [← hr, mv_pc_append M' hf ht _ hu hu' (by rw [hr]; exact hw) (by rw [hr]; exact hw')]
    · rw [ite_eq_right hss, ite_eq_right hss, mul_zero]
  · rw [ite_eq_right htt, ite_eq_right htt, zero_mul]

theorem srcC_lt {d' : ℕ → ℕ} {c : Component} (hc : c.length ≤ 2)
    (h : ∀ f ∈ c, PzOK (pz := pz) (d := d) d' f.idx) {k : ℕ} (hk : k < compDim d c) :
    srcC pz d c k < compDim d c := by
  match c, hc with
  | [], _ => exact hk
  | [f], _ => exact hk
  | [f, g], _ =>
    have hf := h f (by simp)
    have hg := h g (by simp)
    have hcd : compDim d [f, g] = (szs pz f.idx).sum * d g.idx := by
      rw [hf.sum]; simp [compDim]
    rw [hcd] at hk ⊢
    obtain ⟨t, ht, s, hs, u, hu, w, hw, rfl⟩ := exists_encC hg.sum hk
    rw [srcC_enc f g ht hs hu hw hg.sum]
    have h1 := offs_add_le _ t ht
    have h2 := offs_add_le _ s hs
    rw [hg.sum] at h2
    have h3 : offs (szs pz f.idx) t + u + 1 ≤ (szs pz f.idx).sum := by omega
    calc (offs (szs pz f.idx) t + u) * d g.idx + offs (szs pz g.idx) s + w
        < (offs (szs pz f.idx) t + u) * d g.idx + d g.idx := by omega
      _ = (offs (szs pz f.idx) t + u + 1) * d g.idx := by ring
      _ ≤ (szs pz f.idx).sum * d g.idx := Nat.mul_le_mul_right _ h3

/-- **The entries of the expansion of a summand of degree at most two**, at source
coordinates. -/
theorem mv_expC {c : Component} (hc : c.length ≤ 2)
    (h : ∀ f ∈ c, PzOK (pz := pz) (d := d) d' f.idx ∧ BDf pz d p M M' f) {k l : ℕ}
    (hk : k < compDim d c) (hl : l < compDim d c) :
    mv (shapeMat p d' M' (expC pz c)) k l =
      mv (compMat p d M c) (srcC pz d c k) (srcC pz d c l) := by
  match c, hc with
  | [], _ =>
    show mv (shapeMat p d' M' [[]]) k l = mv (compMat p d M []) k l
    rw [mv_shapeMat_single M' [] hk hl]
    rfl
  | [f], _ =>
    obtain ⟨hf, hbf⟩ := h f (by simp)
    have hk' : k < d f.idx := by simpa [compDim] using hk
    have hl' : l < d f.idx := by simpa [compDim] using hl
    exact mv_expC_one M M' hf hbf hk' hl'
  | [f, g], _ =>
    obtain ⟨hf, hbf⟩ := h f (by simp)
    obtain ⟨hg, hbg⟩ := h g (by simp)
    exact mv_expC_two M M' hf hg hbf hbg hk hl

end Entries

/-! ### The whole tensor module -/

section Shape

variable {d' : ℕ → ℕ}

theorem shapeDim_expS {Z : TensorShape} (hZ : ∀ c ∈ Z, c.length ≤ 2)
    (h : ∀ c ∈ Z, ∀ f ∈ c, PzOK (pz := pz) (d := d) d' f.idx) :
    shapeDim d' (expS pz Z) = shapeDim d Z := by
  unfold expS
  rw [List.flatMap, shapeDim_flatten, List.map_map]
  unfold shapeDim
  congr 1
  exact List.map_congr_left fun c hc => shapeDim_expC (hZ c hc) (h c hc)

theorem map_shapeDim_expC {Z : TensorShape} (hZ : ∀ c ∈ Z, c.length ≤ 2)
    (h : ∀ c ∈ Z, ∀ f ∈ c, PzOK (pz := pz) (d := d) d' f.idx) :
    (Z.map (expC pz)).map (shapeDim d') = Z.map (compDim d) := by
  rw [List.map_map]
  exact List.map_congr_left fun c hc => shapeDim_expC (hZ c hc) (h c hc)

theorem map_shapeDim_single (Z : TensorShape) :
    (Z.map fun c => [c]).map (shapeDim d) = Z.map (compDim d) := by
  rw [List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp [shapeDim]

theorem flatten_single (Z : TensorShape) : (Z.map fun c => [c]).flatten = Z := by
  induction Z with
  | nil => rfl
  | cons c Z ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

theorem srcS_offs {Z : TensorShape} {c k : ℕ} (hc : c < Z.length)
    (hk : k < (Z.map (compDim d)).getD c 0) :
    srcS pz d Z (offs (Z.map (compDim d)) c + k) =
      offs (Z.map (compDim d)) c + srcC pz d (Z.getD c []) k := by
  unfold srcS
  rw [pieceOf_offs _ (by simpa using hc) hk, Nat.add_sub_cancel_left]

theorem getD_map_compDim {Z : TensorShape} {c : ℕ} (hc : c < Z.length) :
    (Z.map (compDim d)).getD c 0 = compDim d (Z.getD c []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getD_eq_getElem _ _ hc]; simp

theorem srcS_lt {Z : TensorShape} (hZ : ∀ c ∈ Z, c.length ≤ 2)
    (h : ∀ c ∈ Z, ∀ f ∈ c, PzOK (pz := pz) (d := d) d' f.idx) {k : ℕ} (hk : k < shapeDim d Z) :
    srcS pz d Z k < shapeDim d Z := by
  obtain ⟨c, hc, k', hk', rfl⟩ := exists_offs (Z.map (compDim d)) (x := k) hk
  rw [List.length_map] at hc
  rw [srcS_offs hc hk']
  rw [getD_map_compDim hc] at hk'
  have hmem : Z.getD c [] ∈ Z := by rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
  have h1 := srcC_lt (hZ _ hmem) (h _ hmem) hk'
  have h2 := offs_add_le (Z.map (compDim d)) c (by simpa using hc)
  rw [getD_map_compDim hc] at h2
  show _ < (Z.map (compDim d)).sum
  omega

variable {K : Type*} [CommRing K] {p : ℕ}
  (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
  (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) K)

/-- **The entries of the expanded tensor module at source coordinates.** -/
theorem mv_expS {Z : TensorShape} (hZ : ∀ c ∈ Z, c.length ≤ 2)
    (h : ∀ c ∈ Z, ∀ f ∈ c, PzOK (pz := pz) (d := d) d' f.idx ∧ BDf pz d p M M' f) {k l : ℕ}
    (hk : k < shapeDim d Z) (hl : l < shapeDim d Z) :
    mv (shapeMat p d' M' (expS pz Z)) k l =
      mv (shapeMat p d M Z) (srcS pz d Z k) (srcS pz d Z l) := by
  have hP : ∀ c ∈ Z, ∀ f ∈ c, PzOK (pz := pz) (d := d) d' f.idx := fun c hc f hf => (h c hc f hf).1
  obtain ⟨c, hc, k', hk', rfl⟩ := exists_offs (Z.map (compDim d)) (x := k) hk
  obtain ⟨c', hc', l', hl', rfl⟩ := exists_offs (Z.map (compDim d)) (x := l) hl
  rw [List.length_map] at hc hc'
  rw [srcS_offs hc hk', srcS_offs hc' hl']
  rw [getD_map_compDim hc] at hk'
  rw [getD_map_compDim hc'] at hl'
  have hmem : ∀ {c}, c < Z.length → Z.getD c [] ∈ Z := fun {c} hc => by
    rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
  have hgetE : ∀ {c}, c < Z.length → (Z.map (expC pz)).getD c [] = expC pz (Z.getD c []) :=
    fun {c} hc => by
      rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getD_eq_getElem _ _ hc]; simp
  have hgetS : ∀ {c}, c < Z.length → (Z.map fun c => [c]).getD c [] = [Z.getD c []] :=
    fun {c} hc => by
      rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getD_eq_getElem _ _ hc]; simp
  have hdE : ∀ {c k}, c < Z.length → k < compDim d (Z.getD c []) →
      k < shapeDim d' ((Z.map (expC pz)).getD c []) := fun {c k} hc hk => by
    rw [hgetE hc, shapeDim_expC (hZ _ (hmem hc)) (hP _ (hmem hc))]; exact hk
  have hdS : ∀ {c k}, c < Z.length → k < compDim d (Z.getD c []) →
      k < shapeDim d ((Z.map fun c => [c]).getD c []) := fun {c k} hc hk => by
    rw [hgetS hc]; simpa [shapeDim] using hk
  have hsk := srcC_lt (hZ _ (hmem hc)) (hP _ (hmem hc)) hk'
  have hsl := srcC_lt (hZ _ (hmem hc')) (hP _ (hmem hc')) hl'
  have hL := mv_shapeMat_flatten (p := p) M' (Z.map (expC pz)) (by simpa using hc) (by simpa using hc')
    (hdE hc hk') (hdE hc' hl')
  rw [map_shapeDim_expC hZ hP] at hL
  have hR := mv_shapeMat_flatten (p := p) M (Z.map fun c => [c]) (by simpa using hc) (by simpa using hc')
    (hdS hc hsk) (hdS hc' hsl)
  rw [map_shapeDim_single, flatten_single] at hR
  unfold expS
  rw [List.flatMap, hL, hR]
  by_cases hcc : c = c'
  · subst hcc
    rw [ite_eq_left rfl, ite_eq_left rfl, hgetE hc, hgetS hc, mv_shapeMat_single M _ hsk hsl,
      mv_expC M M' (hZ _ (hmem hc)) (h _ (hmem hc)) hk' hl']
  · rw [ite_eq_right hcc, ite_eq_right hcc]

theorem offs_add_inj {sz : List ℕ} {t t' u v : ℕ} (ht : t < sz.length) (ht' : t' < sz.length)
    (hu : u < sz.getD t 0) (hv : v < sz.getD t' 0) (h : offs sz t + u = offs sz t' + v) :
    t = t' ∧ u = v := by
  have e1 := pieceOf_offs sz ht hu
  have e2 := pieceOf_offs sz ht' hv
  rw [h, e2] at e1
  subst e1
  exact ⟨rfl, by omega⟩

/-- The identity family is block-diagonal on any pieces. -/
theorem bdf_one {f : Factor} (hf : PzOK (pz := pz) (d := d) d' f.idx) :
    BDf pz d 1 (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) ℤ))
      (fun i => (1 : Matrix (Fin (d' i)) (Fin (d' i)) ℤ)) f := by
  intro t ht t' ht' u hu v hv
  have hc : ∀ t, compMat 1 d' (fun i => (1 : Matrix (Fin (d' i)) (Fin (d' i)) ℤ)) (pcF pz f t) = 1 :=
    fun t => compMat_eq_one 1 _ _ fun g _ => factorMat_one_one g
  rw [factorMat_one_one]
  simp only [hc]
  have h1 := offs_add_le _ t ht
  have h2 := offs_add_le _ t' ht'
  rw [hf.sum] at h1 h2
  rw [length_szs] at ht ht'
  rw [mv_one' (by omega) (by omega)]
  by_cases htt : t = t'
  · subst htt
    rw [ite_eq_left rfl, mv_one' (by rw [compDim_pcF hf ht]; exact hu)
      (by rw [compDim_pcF hf ht]; exact hv)]
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_eq_right huv, ite_eq_right (by omega)]
  · rw [ite_eq_right htt, ite_eq_right]
    intro h
    exact htt (offs_add_inj (by rw [length_szs]; exact ht) (by rw [length_szs]; exact ht') hu hv h).1

/-- **The source map is injective** on the coordinates (`mv_expS` for the identity family). -/
theorem srcS_inj {Z : TensorShape} (hZ : ∀ c ∈ Z, c.length ≤ 2)
    (h : ∀ c ∈ Z, ∀ f ∈ c, PzOK (pz := pz) (d := d) d' f.idx) {k l : ℕ}
    (hk : k < shapeDim d Z) (hl : l < shapeDim d Z) (he : srcS pz d Z k = srcS pz d Z l) :
    k = l := by
  have key := mv_expS (p := 1) (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) ℤ))
    (fun i => (1 : Matrix (Fin (d' i)) (Fin (d' i)) ℤ)) hZ
    (fun c hc f hf => ⟨h c hc f hf, bdf_one (h c hc f hf)⟩) hk hl
  rw [shapeMat_eq_one 1 _ _ fun c _ f _ => factorMat_one_one f,
    shapeMat_eq_one 1 _ _ fun c _ f _ => factorMat_one_one f, he] at key
  have hD := shapeDim_expS (pz := pz) hZ h
  have hs := srcS_lt hZ h hl
  rw [mv_one' hs hs, ite_eq_left rfl, mv_one' (by rw [hD]; exact hk) (by rw [hD]; exact hl)] at key
  by_contra hkl
  rw [ite_eq_right hkl] at key
  exact zero_ne_one key

end Shape

end Pieces

end GroupIso.W5R4
