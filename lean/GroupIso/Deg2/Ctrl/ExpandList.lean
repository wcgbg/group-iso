import GroupIso.Deg2.Ctrl.Expand
import GroupIso.Repr.LinAlg

/-!
# Evaluation on the bases of the argument factors: the list-level computation

`transport:degree-two-evaluation`. The computable form of the coordinates of `Deg2/Ctrl/Expand.lean`, on the
lists of a call: the dimensions `dims` and the kinds `kinds` (`1` for an auxiliary module) of the
factor modules.

* `srcCF`: the source coordinate in a summand, by a fold over its factors from the last one
  (mixed-radix digits), with all stored numbers capped at `cap`;
* `srcSF`: the source coordinate in the tensor module, by a walk over the summands;
* `shapeL`: the expanded tensor module, followed by one summand `[V_i]` for each auxiliary module
  and one empty summand;
* `vmapL`: the coordinate change of a vector.

On a valid call (`cap` larger than the dimension of the tensor module) the capped computations
agree with those of `Deg2/Ctrl/Expand.lean` (`srcCF_eq`, `srcSF_eq`, `cprod_eq`).
-/

namespace GroupIso.Deg2.W3Eval

/-! ### Capped products -/

/-- A capped product step. -/
def capMul (cap a y : ℕ) : ℕ := min (a * y) cap

/-- A product, capped at `cap`. -/
def cprod (cap : ℕ) (l : List ℕ) : ℕ := l.foldl (capMul cap) 1

theorem capMul_min (cap a y : ℕ) : capMul cap (min a cap) y = min (a * y) cap := by
  unfold capMul
  rcases le_total a cap with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp
    · rw [min_eq_right (Nat.le_mul_of_pos_right _ hy),
        min_eq_right (le_trans h (Nat.le_mul_of_pos_right _ hy))]

theorem foldl_capMul (cap : ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (capMul cap) (min a cap) = min (a * l.prod) cap := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    rw [List.foldl_cons, capMul_min, ih, List.prod_cons, mul_assoc]

theorem cprod_eq {cap : ℕ} (hcap : 1 ≤ cap) (l : List ℕ) : cprod cap l = min l.prod cap := by
  have := foldl_capMul cap l 1
  rw [min_eq_left hcap, one_mul] at this
  exact this

theorem cprod_le (cap : ℕ) (l : List ℕ) : cprod cap l ≤ max cap 1 := by
  have key : ∀ (l : List ℕ) a, a ≤ max cap 1 → l.foldl (capMul cap) a ≤ max cap 1 := by
    intro l
    induction l with
    | nil => intro a h; exact h
    | cons y l ih =>
      intro a _
      exact ih _ (le_trans (min_le_right _ _) (le_max_left _ _))
  exact key l 1 (le_max_right _ _)

/-! ### The factor data of a call -/

variable (cap : ℕ) (dims kinds : List ℕ)

/-- Whether the module `i` is auxiliary (kind `1`). -/
def axL (i : ℕ) : Bool := kinds.getD i 0 == 1

/-- The dimension function of the list of dimensions. -/
def dL (i : ℕ) : ℕ := dims.getD i 0

/-- The factor data of a summand: auxiliary flag and dimension of each factor. -/
def facs (c : Component) : List (Bool × ℕ) := c.map fun f => (axL kinds f.idx, dL dims f.idx)

/-- One step of the source fold: the last unread factor reads a digit of the copy index (an
auxiliary factor) or of the active coordinate. -/
def srcStep (st : ℕ × ℕ × ℕ × ℕ) (y : Bool × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if y.1 then
    (st.1 / y.2, st.2.1, min (st.2.2.1 + st.1 % y.2 * st.2.2.2) cap, min (st.2.2.2 * y.2) cap)
  else
    (st.1, st.2.1 / y.2, min (st.2.2.1 + st.2.1 % y.2 * st.2.2.2) cap, min (st.2.2.2 * y.2) cap)

/-- **The source coordinate in a summand**, computed: the fold of `srcStep` over its factors
from the last one. -/
def srcCF (fs : List (Bool × ℕ)) (a b : ℕ) : ℕ := (fs.reverse.foldl (srcStep cap) (a, b, 0, 1)).2.2.1

/-- The dimension of a summand, capped. -/
def cdC (c : Component) : ℕ := cprod cap (c.map fun f => dL dims f.idx)

/-- The dimension of the active part of a summand, capped. -/
def dAc (c : Component) : ℕ :=
  cprod cap ((c.filter fun f => !axL kinds f.idx).map fun f => dL dims f.idx)

/-- The number of copies of a summand, capped. -/
def nAc (c : Component) : ℕ :=
  cprod cap ((c.filter fun f => axL kinds f.idx).map fun f => dL dims f.idx)

/-- One step of the walk over the summands: the summand `c` occupies the coordinates from
`st.1`; if `k` is among them, its source is recorded. -/
def walkStep (k : ℕ) (st : ℕ × ℕ) (c : Component) : ℕ × ℕ :=
  (min (st.1 + cdC cap dims c) cap,
    if st.1 ≤ k ∧ k < st.1 + cdC cap dims c then
      st.1 + srcCF cap (facs dims kinds c) ((k - st.1) / dAc cap dims kinds c)
        ((k - st.1) % dAc cap dims kinds c)
    else st.2)

/-- **The source coordinate in the tensor module**, computed. -/
def srcSF (Z : TensorShape) (k : ℕ) : ℕ := (Z.foldl (walkStep cap dims kinds k) (0, 0)).2

/-- The source coordinates of the first `n` coordinates. -/
def srcList (Z : TensorShape) (n : ℕ) : List ℕ := (List.range n).map (srcSF cap dims kinds Z)

/-- The auxiliary modules among the first `n`. -/
def auxIdx (n : ℕ) : List ℕ := (List.range n).filter (axL kinds)

/-- The extra summands: `[V_i]` for each auxiliary module `i < n`, and the empty summand. -/
def extrasL (n : ℕ) : TensorShape :=
  (auxIdx kinds n).map (fun i => [(⟨i, false, 0⟩ : Factor)]) ++ [[]]

/-- The dimension of the extra summands. -/
def extraDim : ℕ := ((auxIdx kinds dims.length).map fun i => dims.getD i 0).foldl (· + ·) 0 + 1

/-- **The expanded tensor module**: each summand replaced by `nA` copies of its active part, then
the extra summands. -/
def shapeL (Z : TensorShape) : TensorShape :=
  Z.flatMap (fun c => List.replicate (nAc cap dims kinds c) (c.filter fun f => !axL kinds f.idx)) ++
    extrasL kinds dims.length

/-- **The coordinate change of a vector**: the entries at the source coordinates, then zeros on
the extra summands. -/
def vmapL (src : List ℕ) (extra : ℕ) (v : FVec) : FVec :=
  src.map (fun s => v.getD s [0]) ++ List.replicate extra [0]

/-! ### Agreement with the coordinates of `Expand.lean` -/

variable {cap dims kinds}

theorem facs_cons (f : Factor) (c : Component) :
    facs dims kinds (f :: c) = (axL kinds f.idx, dL dims f.idx) :: facs dims kinds c := rfl

theorem pos_of_compDim {c : Component} (h : compDim (dL dims) c ≠ 0) :
    ∀ f ∈ c, 1 ≤ dL dims f.idx := by
  intro f hf
  by_contra h0
  apply h
  unfold compDim
  rw [List.prod_eq_zero_iff]
  exact List.mem_map.2 ⟨f, hf, by simp only [dL] at h0 ⊢; omega⟩

/-- **The capped source fold computes the source coordinate**, while the numbers stay below the
cap. -/
theorem foldl_srcStep (c : Component) (hpos : ∀ f ∈ c, 1 ≤ dL dims f.idx) (a b acc mult : ℕ)
    (hm : mult * compDim (dL dims) c ≤ cap)
    (ha : acc + mult * srcC (dL dims) (axL kinds) c (a % nA (dL dims) (axL kinds) c)
      (b % dA (dL dims) (axL kinds) c) ≤ cap) :
    (facs dims kinds c).reverse.foldl (srcStep cap) (a, b, acc, mult) =
      (a / nA (dL dims) (axL kinds) c, b / dA (dL dims) (axL kinds) c,
        acc + mult * srcC (dL dims) (axL kinds) c (a % nA (dL dims) (axL kinds) c)
          (b % dA (dL dims) (axL kinds) c), mult * compDim (dL dims) c) := by
  set d := dL dims
  set ax := axL kinds
  induction c with
  | nil =>
    simp only [facs, List.map_nil, List.reverse_nil, List.foldl_nil, nA_nil, dA_nil, Nat.div_one,
      srcC, mul_zero, add_zero, compDim_nil, mul_one]
  | cons f c ih =>
    have hf : 1 ≤ d f.idx := hpos f (List.mem_cons_self ..)
    have hposc : ∀ g ∈ c, 1 ≤ d g.idx := fun g hg => hpos g (List.mem_cons_of_mem _ hg)
    rw [compDim_cons] at hm
    have hm' : mult * compDim d c ≤ cap :=
      le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hf)) hm
    rw [facs_cons, List.reverse_cons, List.foldl_append]
    cases h : ax f.idx
    · -- an active factor
      have hsrc : srcC d ax (f :: c) (a % nA d ax (f :: c)) (b % dA d ax (f :: c)) =
          b / dA d ax c % d f.idx * compDim d c + srcC d ax c (a % nA d ax c) (b % dA d ax c) := by
        rw [nA_cons_act h, dA_cons_act h]
        simp only [srcC, h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mul_comm (d f.idx), Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
      rw [hsrc] at ha
      have ha' : acc + mult * srcC d ax c (a % nA d ax c) (b % dA d ax c) ≤ cap :=
        le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _) ha
      rw [ih hposc hm' ha']
      simp only [List.foldl_cons, List.foldl_nil, srcStep, show (axL kinds f.idx) = false from h,
        Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
      refine ⟨by rw [nA_cons_act h], ?_, ?_, ?_⟩
      · rw [dA_cons_act h, Nat.mul_comm (d f.idx), Nat.div_div_eq_div_mul]
      · rw [hsrc, min_eq_left (le_trans (le_of_eq (by ring)) ha)]; ring
      · rw [compDim_cons, min_eq_left (le_trans (le_of_eq (by ring)) hm)]; ring
    · -- an auxiliary factor
      have hsrc : srcC d ax (f :: c) (a % nA d ax (f :: c)) (b % dA d ax (f :: c)) =
          a / nA d ax c % d f.idx * compDim d c + srcC d ax c (a % nA d ax c) (b % dA d ax c) := by
        rw [nA_cons_aux h, dA_cons_aux h]
        simp only [srcC, h, ↓reduceIte]
        rw [Nat.mul_comm (d f.idx), Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
      rw [hsrc] at ha
      have ha' : acc + mult * srcC d ax c (a % nA d ax c) (b % dA d ax c) ≤ cap :=
        le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _) ha
      rw [ih hposc hm' ha']
      simp only [List.foldl_cons, List.foldl_nil, srcStep, show (axL kinds f.idx) = true from h,
        ↓reduceIte, Prod.mk.injEq]
      refine ⟨?_, by rw [dA_cons_aux h], ?_, ?_⟩
      · rw [nA_cons_aux h, Nat.mul_comm (d f.idx), Nat.div_div_eq_div_mul]
      · rw [hsrc, min_eq_left (le_trans (le_of_eq (by ring)) ha)]; ring
      · rw [compDim_cons, min_eq_left (le_trans (le_of_eq (by ring)) hm)]; ring

/-- **The computed source coordinate of a summand** agrees with `srcC`. -/
theorem srcCF_eq (c : Component) (hc0 : compDim (dL dims) c ≠ 0)
    (hcap : compDim (dL dims) c ≤ cap) {a b : ℕ} (ha : a < nA (dL dims) (axL kinds) c)
    (hb : b < dA (dL dims) (axL kinds) c) :
    srcCF cap (facs dims kinds c) a b = srcC (dL dims) (axL kinds) c a b := by
  have hlt := srcC_lt (d := dL dims) (ax := axL kinds) c ha hb
  have key := foldl_srcStep (cap := cap) c (pos_of_compDim hc0) a b 0 1 (by omega)
    (by rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; omega)
  unfold srcCF
  rw [key, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  ring

theorem cdC_eq (hcap : 1 ≤ cap) (c : Component) (h : compDim (dL dims) c ≤ cap) :
    cdC cap dims c = compDim (dL dims) c := by
  rw [cdC, cprod_eq hcap, min_eq_left]
  · rfl
  · exact h

theorem dAc_eq (hcap : 1 ≤ cap) (c : Component) (h : dA (dL dims) (axL kinds) c ≤ cap) :
    dAc cap dims kinds c = dA (dL dims) (axL kinds) c := by
  rw [dAc, cprod_eq hcap, min_eq_left]
  · rfl
  · exact h

theorem nAc_eq (hcap : 1 ≤ cap) (c : Component) (h : nA (dL dims) (axL kinds) c ≤ cap) :
    nAc cap dims kinds c = nA (dL dims) (axL kinds) c := by
  rw [nAc, cprod_eq hcap, min_eq_left]
  · rfl
  · exact h

/-- The capped number of copies satisfies the hypothesis of `mv_shapeMat_expZ`. -/
theorem nAc_mul (hcap : 1 ≤ cap) (c : Component) (h : compDim (dL dims) c ≤ cap) :
    nAc cap dims kinds c * dA (dL dims) (axL kinds) c = compDim (dL dims) c := by
  rw [compDim_eq_nA_mul (ax := axL kinds)]
  rcases Nat.eq_zero_or_pos (dA (dL dims) (axL kinds) c) with h0 | h0
  · rw [h0]; simp
  · rcases Nat.eq_zero_or_pos (nA (dL dims) (axL kinds) c) with h1 | h1
    · rw [h1, nAc, cprod_eq hcap]
      have : ((c.filter fun f => axL kinds f.idx).map fun f => dL dims f.idx).prod = 0 := h1
      rw [this]; simp
    · rw [nAc_eq hcap c]
      rw [compDim_eq_nA_mul (ax := axL kinds)] at h
      exact le_trans (Nat.le_mul_of_pos_right _ h0) h

/-- **The walk over the summands computes the source coordinate.** -/
theorem foldl_walkStep (hcap : 1 ≤ cap) (k : ℕ) (Z : TensorShape) (off res : ℕ)
    (hZ : off + shapeDim (dL dims) Z ≤ cap) :
    Z.foldl (walkStep cap dims kinds k) (off, res) =
      (off + shapeDim (dL dims) Z,
        if off ≤ k ∧ k < off + shapeDim (dL dims) Z then
          off + srcS (dL dims) (axL kinds) Z (k - off) else res) := by
  induction Z generalizing off res with
  | nil =>
    simp only [List.foldl_nil, shapeDim, List.map_nil, List.sum_nil, add_zero, Prod.mk.injEq,
      true_and]
    rw [ite_eq_right (by omega)]
  | cons c Z ih =>
    rw [shapeDim_cons] at hZ
    have hcd : cdC cap dims c = compDim (dL dims) c := cdC_eq hcap c (by omega)
    rw [List.foldl_cons]
    have hstep : walkStep cap dims kinds k (off, res) c =
        (off + compDim (dL dims) c, if off ≤ k ∧ k < off + compDim (dL dims) c then
          off + srcC (dL dims) (axL kinds) c ((k - off) / dA (dL dims) (axL kinds) c)
            ((k - off) % dA (dL dims) (axL kinds) c) else res) := by
      simp only [walkStep, hcd, min_eq_left (show off + compDim (dL dims) c ≤ cap by omega),
        Prod.mk.injEq, true_and]
      by_cases hk : off ≤ k ∧ k < off + compDim (dL dims) c
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hc0 : compDim (dL dims) c ≠ 0 := by omega
        have hdpos : 0 < dA (dL dims) (axL kinds) c := Nat.pos_of_ne_zero fun h0 => hc0 (by
          rw [compDim_eq_nA_mul (ax := axL kinds), h0, Nat.mul_zero])
        have hnpos : 0 < nA (dL dims) (axL kinds) c := Nat.pos_of_ne_zero fun h0 => hc0 (by
          rw [compDim_eq_nA_mul (ax := axL kinds), h0, Nat.zero_mul])
        have hdA : dA (dL dims) (axL kinds) c ≤ compDim (dL dims) c := by
          rw [compDim_eq_nA_mul (ax := axL kinds)]; exact Nat.le_mul_of_pos_left _ hnpos
        rw [dAc_eq hcap c (by omega)]
        congr 1
        refine srcCF_eq c hc0 (by omega) ?_ (Nat.mod_lt _ hdpos)
        rw [Nat.div_lt_iff_lt_mul hdpos, ← compDim_eq_nA_mul]
        omega
      · rw [ite_eq_right hk, ite_eq_right hk]
    rw [hstep, ih (off + compDim (dL dims) c) _ (by omega), shapeDim_cons]
    refine Prod.ext (by simp only; ring) ?_
    simp only
    have hS1 : ∀ x, x < compDim (dL dims) c →
        srcS (dL dims) (axL kinds) (c :: Z) x = srcC (dL dims) (axL kinds) c
          (x / dA (dL dims) (axL kinds) c) (x % dA (dL dims) (axL kinds) c) := fun x hx => by
      simp [srcS, hx]
    have hS2 : ∀ x, ¬ x < compDim (dL dims) c →
        srcS (dL dims) (axL kinds) (c :: Z) x =
          compDim (dL dims) c + srcS (dL dims) (axL kinds) Z (x - compDim (dL dims) c) :=
        fun x hx => by
      simp [srcS, hx]
    by_cases h1 : off ≤ k ∧ k < off + compDim (dL dims) c
    · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left (by omega), hS1 _ (by omega)]
    · by_cases h2 : off + compDim (dL dims) c ≤ k ∧
          k < off + compDim (dL dims) c + shapeDim (dL dims) Z
      · rw [ite_eq_left h2, ite_eq_left (by omega), hS2 _ (by omega)]
        rw [show k - off - compDim (dL dims) c = k - (off + compDim (dL dims) c) by omega]
        ring
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega)]

/-- **The computed source coordinate** agrees with `srcS` on the coordinates of `Z`. -/
theorem srcSF_eq (Z : TensorShape) (hcap : shapeDim (dL dims) Z < cap) {k : ℕ}
    (hk : k < shapeDim (dL dims) Z) :
    srcSF cap dims kinds Z k = srcS (dL dims) (axL kinds) Z k := by
  unfold srcSF
  rw [foldl_walkStep (by omega) k Z 0 0 (by omega), ite_eq_left (by omega)]
  simp

end GroupIso.Deg2.W3Eval
