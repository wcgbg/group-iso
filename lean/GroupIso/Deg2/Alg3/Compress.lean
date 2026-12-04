import GroupIso.Deg2.Alg3.SrcCL

/-!
# Compressions of tensor-module matrices to selected coordinates

`transport:selected-coordinates-splitting-parameter` (the coordinate blocks of a tensor module and the projection `pr_A`) and
`transport:from-factor-flags-filtration-z-q` (the grades of the induced flag of a tensor module). A child of the steps R1 and R3
of `rewrite:common-algorithm` lives on a selection of the coordinates of the parent's tensor
module: some summands are dropped, and in each kept summand every factor `V_j` is replaced by a
section `V'_j` of it, whose coordinates are a selection `sel_j` of those of `V_j` (a union of
blocks in R3, a composition factor in R1). If the factor matrices are compressions of the old ones
(also for the inverses, which the dual factors use), so is the matrix of the whole tensor module.

The relation between the shapes is `ShapeRel om Z' Z ks`: the flags `ks` say which old summands
are kept, and each kept summand `c'` is the old summand `c` with every factor `V_{om j}` replaced
by the new module `j` (`CompRel`). The coordinate `k` of `Z'` comes from the coordinate
`srcS k` of `Z` (`srcC` within a summand, by mixed-radix digits).

* `mv_compMat_srcC`, `mv_shapeMat_srcS`: the entries of the new matrices are those of the old
  ones at the source coordinates;
* `srcC_lt`, `srcS_lt`: the source coordinates lie in range.
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg2 Matrix

section Defs

variable (d d' : ℕ → ℕ) (om : ℕ → ℕ) (sel : ℕ → ℕ → ℕ)

/-- The new factor `f'` is the old factor `f` with the module `om f'.idx` replaced by `f'.idx`. -/
def FacRel (f' f : Factor) : Prop := f.idx = om f'.idx ∧ f.dual = f'.dual ∧ f.twist = f'.twist

/-- The new component `c'` is the old component `c`, factor by factor (`FacRel`). -/
def CompRel (c' c : Component) : Prop := List.Forall₂ (FacRel om) c' c

/-- The new shape `Z'` is the old shape `Z` with the summands flagged `false` in `ks` dropped
and the others related by `CompRel`. -/
inductive ShapeRel : TensorShape → TensorShape → List Bool → Prop
  | nil : ShapeRel [] [] []
  | keep {c' c : Component} {Z' Z : TensorShape} {ks : List Bool} :
      CompRel om c' c → ShapeRel Z' Z ks → ShapeRel (c' :: Z') (c :: Z) (true :: ks)
  | drop {c : Component} {Z' Z : TensorShape} {ks : List Bool} :
      ShapeRel Z' Z ks → ShapeRel Z' (c :: Z) (false :: ks)

/-- The source coordinate, in the old component `c`, of the coordinate `k` of the new component
`c'`: the digits of `k` (first factor most significant) are mapped by the selections. -/
def srcC : Component → Component → ℕ → ℕ
  | f' :: c', _ :: c, k =>
    sel f'.idx (k / compDim d' c') * compDim d c + srcC c' c (k % compDim d' c')
  | _, _, _ => 0

/-- The source coordinate, in the old shape `Z`, of the coordinate `k` of the new shape `Z'`. -/
def srcS : TensorShape → TensorShape → List Bool → ℕ → ℕ
  | c' :: Z', c :: Z, true :: ks, k =>
    if k < compDim d' c' then srcC d d' sel c' c k
    else compDim d c + srcS Z' Z ks (k - compDim d' c')
  | Z', c :: Z, false :: ks, k => compDim d c + srcS Z' Z ks k
  | _, _, _, _ => 0

end Defs

section Lemmas

variable {d d' : ℕ → ℕ} {om : ℕ → ℕ} {sel : ℕ → ℕ → ℕ}

/-- The selections stay in range. -/
def SelLt (d d' : ℕ → ℕ) (om : ℕ → ℕ) (sel : ℕ → ℕ → ℕ) : Prop :=
  ∀ j a, a < d' j → sel j a < d (om j)

theorem compDim_rel {c' c : Component} (h : CompRel om c' c) :
    compDim d c = (c'.map fun f' => d (om f'.idx)).prod := by
  induction h with
  | nil => rfl
  | cons hf _ ih =>
    rw [compDim_cons, ih, List.map_cons, List.prod_cons, hf.1]

theorem srcC_lt (hs : SelLt d d' om sel) {c' c : Component} (h : CompRel om c' c) {k : ℕ}
    (hk : k < compDim d' c') : srcC d d' sel c' c k < compDim d c := by
  induction h generalizing k with
  | nil => simp [srcC, compDim]
  | @cons f' f c' c hf _ ih =>
    rw [compDim_cons] at hk ⊢
    have hB' : 0 < compDim d' c' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk; simp at hk
    have hq : k / compDim d' c' < d' f'.idx := (Nat.div_lt_iff_lt_mul hB').2 hk
    have h1 := hs _ _ hq
    have h2 := ih (Nat.mod_lt k hB')
    rw [hf.1]
    simp only [srcC]
    calc sel f'.idx (k / compDim d' c') * compDim d c + srcC d d' sel c' c (k % compDim d' c')
        < (sel f'.idx (k / compDim d' c') + 1) * compDim d c := by rw [Nat.succ_mul]; omega
      _ ≤ d (om f'.idx) * compDim d c := Nat.mul_le_mul_right _ h1

/-- `srcC` reads the first digit of a new coordinate, mapped by the selection. -/
theorem srcC_cons_div {f' f : Factor} {c' c : Component} (hs : SelLt d d' om sel)
    (h : CompRel om c' c) {k : ℕ} (hk : k < compDim d' (f' :: c')) :
    srcC d d' sel (f' :: c') (f :: c) k / compDim d c = sel f'.idx (k / compDim d' c') ∧
      srcC d d' sel (f' :: c') (f :: c) k % compDim d c =
        srcC d d' sel c' c (k % compDim d' c') := by
  rw [compDim_cons] at hk
  have hB' : 0 < compDim d' c' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk; simp at hk
  have hlt := srcC_lt hs h (Nat.mod_lt k hB')
  have hB : 0 < compDim d c := lt_of_le_of_lt (Nat.zero_le _) hlt
  simp only [srcC]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hlt, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

variable {p : ℕ} [Fact p.Prime] {M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p)}
  {M' : (j : ℕ) → Matrix (Fin (d' j)) (Fin (d' j)) (ZMod p)}

/-- The new factor matrices are compressions of the old ones, and so are their inverses. -/
def FacComp (d d' : ℕ → ℕ) (om : ℕ → ℕ) (sel : ℕ → ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p))
    (M' : (j : ℕ) → Matrix (Fin (d' j)) (Fin (d' j)) (ZMod p)) : Prop :=
  ∀ j a b, a < d' j → b < d' j →
    mv (M' j) a b = mv (M (om j)) (sel j a) (sel j b) ∧
      mv (M' j)⁻¹ a b = mv (M (om j))⁻¹ (sel j a) (sel j b)

theorem mv_factorMat_rel (hM : FacComp d d' om sel M M') {f' f : Factor} (hf : FacRel om f' f)
    {a b : ℕ} (ha : a < d' f'.idx) (hb : b < d' f'.idx) :
    mv (factorMat p d' M' f') a b = mv (factorMat p d M f) (sel f'.idx a) (sel f'.idx b) := by
  obtain ⟨j, du, tw⟩ := f'
  obtain ⟨i, du', tw'⟩ := f
  obtain ⟨h1, h2, -⟩ := hf
  simp only at h1 h2 ha hb ⊢
  subst h1 h2
  rw [FpA.factorMat_twist d' M' j du' tw, FpA.factorMat_twist d M (om j) du' tw']
  cases du'
  · rw [FpA.mv_factorMat_nondual, FpA.mv_factorMat_nondual]
    exact (hM j a b ha hb).1
  · rw [mv_factorMat_dual, mv_factorMat_dual]
    exact (hM j b a hb ha).2

/-- **Compression of a component matrix.** -/
theorem mv_compMat_srcC (hs : SelLt d d' om sel) (hM : FacComp d d' om sel M M')
    {c' c : Component} (h : CompRel om c' c) {k l : ℕ} (hk : k < compDim d' c')
    (hl : l < compDim d' c') :
    mv (compMat p d' M' c') k l =
      mv (compMat p d M c) (srcC d d' sel c' c k) (srcC d d' sel c' c l) := by
  induction h generalizing k l with
  | nil =>
    have hk0 : k = 0 := by simp [compDim] at hk; exact hk
    have hl0 : l = 0 := by simp [compDim] at hl; exact hl
    subst hk0 hl0
    rfl
  | @cons f' f c' c hf hc ih =>
    have hk' := hk
    have hl' := hl
    rw [compDim_cons] at hk hl
    have hB' : 0 < compDim d' c' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk; simp at hk
    have hqk : k / compDim d' c' < d' f'.idx := (Nat.div_lt_iff_lt_mul hB').2 hk
    have hql : l / compDim d' c' < d' f'.idx := (Nat.div_lt_iff_lt_mul hB').2 hl
    obtain ⟨hk1, hk2⟩ := srcC_cons_div (f := f) hs hc hk'
    obtain ⟨hl1, hl2⟩ := srcC_cons_div (f := f) hs hc hl'
    show mv (kron (factorMat p d' M' f') (compMat p d' M' c')) k l =
      mv (kron (factorMat p d M f) (compMat p d M c)) _ _
    rw [mv_kron, mv_kron, hk1, hk2, hl1, hl2, mv_factorMat_rel hM hf hqk hql,
      ih (Nat.mod_lt k hB') (Nat.mod_lt l hB')]

omit [Fact p.Prime] in
theorem srcS_drop (Z' Z : TensorShape) (c : Component) (ks : List Bool) (k : ℕ) :
    srcS d d' sel Z' (c :: Z) (false :: ks) k = compDim d c + srcS d d' sel Z' Z ks k := by
  cases Z' <;> rfl

theorem srcS_lt (hs : SelLt d d' om sel) {Z' Z : TensorShape} {ks : List Bool}
    (h : ShapeRel om Z' Z ks) {k : ℕ} (hk : k < shapeDim d' Z') :
    srcS d d' sel Z' Z ks k < shapeDim d Z := by
  induction h generalizing k with
  | nil => simp [shapeDim] at hk
  | @keep c' c Z' Z ks hc _ ih =>
    simp only [shapeDim, List.map_cons, List.sum_cons] at hk ⊢
    simp only [srcS]
    split_ifs with h1
    · exact lt_of_lt_of_le (srcC_lt hs hc h1) (Nat.le_add_right _ _)
    · have := ih (k := k - compDim d' c') (by unfold shapeDim; omega)
      unfold shapeDim at this
      omega
  | @drop c Z' Z ks _ ih =>
    simp only [shapeDim, List.map_cons, List.sum_cons] at ih ⊢
    simp only [srcS]
    have := ih hk
    omega

/-- **Compression of a tensor-module matrix**: the entries of the new matrix are those of the old
one at the source coordinates. -/
theorem mv_shapeMat_srcS (hs : SelLt d d' om sel) (hM : FacComp d d' om sel M M')
    {Z' Z : TensorShape} {ks : List Bool} (h : ShapeRel om Z' Z ks) {k l : ℕ}
    (hk : k < shapeDim d' Z') (hl : l < shapeDim d' Z') :
    mv (shapeMat p d' M' Z') k l =
      mv (shapeMat p d M Z) (srcS d d' sel Z' Z ks k) (srcS d d' sel Z' Z ks l) := by
  induction h generalizing k l with
  | nil => simp [shapeDim] at hk
  | @keep c' c Z' Z ks hc hZ ih =>
    show mv (blockSum (compMat p d' M' c') (shapeMat p d' M' Z')) k l =
      mv (blockSum (compMat p d M c) (shapeMat p d M Z)) _ _
    have hk' : k - compDim d' c' < shapeDim d' Z' ∨ k < compDim d' c' := by
      simp only [shapeDim, List.map_cons, List.sum_cons] at hk; unfold shapeDim; omega
    have hl' : l - compDim d' c' < shapeDim d' Z' ∨ l < compDim d' c' := by
      simp only [shapeDim, List.map_cons, List.sum_cons] at hl; unfold shapeDim; omega
    have hs' : ∀ k, srcS d d' sel (c' :: Z') (c :: Z) (true :: ks) k =
        if k < compDim d' c' then srcC d d' sel c' c k
        else compDim d c + srcS d d' sel Z' Z ks (k - compDim d' c') := fun _ => rfl
    rw [hs' k, hs' l, mv_blockSum, mv_blockSum]
    by_cases h1 : k < compDim d' c' <;> by_cases h2 : l < compDim d' c'
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2,
        ite_eq_left (srcC_lt hs hc h1), ite_eq_left (srcC_lt hs hc h2),
        mv_compMat_srcC hs hM hc h1 h2]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2,
        ite_eq_left (srcC_lt hs hc h1), ite_eq_right (by omega)]
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2,
        ite_eq_right (by omega), ite_eq_left (srcC_lt hs hc h2)]
    · have hk2 : k - compDim d' c' < shapeDim d' Z' := by omega
      have hl2 : l - compDim d' c' < shapeDim d' Z' := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2,
        ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, ih hk2 hl2]
  | @drop c Z' Z ks hZ ih =>
    show _ = mv (blockSum (compMat p d M c) (shapeMat p d M Z)) _ _
    rw [mv_blockSum]
    simp only [srcS]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      ih hk hl]

/-! ### Injectivity and support -/

/-- The selections are injective. -/
def SelInj (d' : ℕ → ℕ) (sel : ℕ → ℕ → ℕ) : Prop :=
  ∀ j a b, a < d' j → b < d' j → sel j a = sel j b → a = b

theorem srcC_inj (hs : SelLt d d' om sel) (hi : SelInj d' sel) {c' c : Component}
    (h : CompRel om c' c) {k l : ℕ} (hk : k < compDim d' c') (hl : l < compDim d' c')
    (he : srcC d d' sel c' c k = srcC d d' sel c' c l) : k = l := by
  induction h generalizing k l with
  | nil => simp [compDim] at hk hl; omega
  | @cons f' f c' c hf hc ih =>
    obtain ⟨hk1, hk2⟩ := srcC_cons_div (f := f) hs hc hk
    obtain ⟨hl1, hl2⟩ := srcC_cons_div (f := f) hs hc hl
    rw [compDim_cons] at hk hl
    have hB' : 0 < compDim d' c' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk; simp at hk
    have hq := hi _ _ _ ((Nat.div_lt_iff_lt_mul hB').2 hk) ((Nat.div_lt_iff_lt_mul hB').2 hl)
      (by rw [← hk1, ← hl1, he])
    have hr := ih (Nat.mod_lt k hB') (Nat.mod_lt l hB') (by rw [← hk2, ← hl2, he])
    rw [← Nat.div_add_mod k (compDim d' c'), ← Nat.div_add_mod l (compDim d' c'), hq, hr]

theorem srcS_inj (hs : SelLt d d' om sel) (hi : SelInj d' sel) {Z' Z : TensorShape}
    {ks : List Bool} (h : ShapeRel om Z' Z ks) {k l : ℕ} (hk : k < shapeDim d' Z')
    (hl : l < shapeDim d' Z') (he : srcS d d' sel Z' Z ks k = srcS d d' sel Z' Z ks l) :
    k = l := by
  induction h generalizing k l with
  | nil => simp [shapeDim] at hk
  | @keep c' c Z' Z ks hc hZ ih =>
    have hs' : ∀ k, srcS d d' sel (c' :: Z') (c :: Z) (true :: ks) k =
        if k < compDim d' c' then srcC d d' sel c' c k
        else compDim d c + srcS d d' sel Z' Z ks (k - compDim d' c') := fun _ => rfl
    rw [hs', hs'] at he
    simp only [shapeDim, List.map_cons, List.sum_cons] at hk hl
    by_cases h1 : k < compDim d' c' <;> by_cases h2 : l < compDim d' c'
    · rw [ite_eq_left h1, ite_eq_left h2] at he
      exact srcC_inj hs hi hc h1 h2 he
    · rw [ite_eq_left h1, ite_eq_right h2] at he
      have := srcC_lt hs hc h1
      omega
    · rw [ite_eq_right h1, ite_eq_left h2] at he
      have := srcC_lt hs hc h2
      omega
    · rw [ite_eq_right h1, ite_eq_right h2] at he
      have := ih (k := k - compDim d' c') (l := l - compDim d' c') (by unfold shapeDim; omega)
        (by unfold shapeDim; omega) (by omega)
      omega
  | @drop c Z' Z ks hZ ih =>
    exact ih hk hl (by simp only [srcS] at he; omega)

variable {p : ℕ} [Fact p.Prime] {M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p)}

/-- **The selections are blocks of the old modules**: the selected rows of `M` and the selected
columns of `M⁻¹` vanish outside the selected coordinates (for a union of blocks permuted by the
group, both `M` and `M⁻¹` are block diagonal for the selection and its complement). -/
def SelBlock (d d' : ℕ → ℕ) (om : ℕ → ℕ) (sel : ℕ → ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) : Prop :=
  ∀ j q b, q < d' j → (mv (M (om j)) (sel j q) b ≠ 0 ∨ mv (M (om j))⁻¹ b (sel j q) ≠ 0) →
    ∃ a < d' j, b = sel j a

theorem factorMat_support (hM : SelBlock d d' om sel M) {f' f : Factor} (hf : FacRel om f' f)
    {q b : ℕ} (hq : q < d' f'.idx) (hne : mv (factorMat p d M f) (sel f'.idx q) b ≠ 0) :
    ∃ a < d' f'.idx, b = sel f'.idx a := by
  obtain ⟨j, du, tw⟩ := f'
  obtain ⟨i, du', tw'⟩ := f
  obtain ⟨h1, h2, -⟩ := hf
  simp only at h1 h2 hq hne ⊢
  subst h1 h2
  rw [FpA.factorMat_twist d M (om j) du' tw'] at hne
  cases du'
  · rw [FpA.mv_factorMat_nondual] at hne
    exact hM j q b hq (Or.inl hne)
  · rw [mv_factorMat_dual] at hne
    exact hM j q b hq (Or.inr hne)

theorem compMat_support (hs : SelLt d d' om sel) (hM : SelBlock d d' om sel M)
    {c' c : Component} (h : CompRel om c' c) {k l : ℕ} (hk : k < compDim d' c')
    (hne : mv (compMat p d M c) (srcC d d' sel c' c k) l ≠ 0) :
    ∃ k' < compDim d' c', l = srcC d d' sel c' c k' := by
  induction h generalizing k l with
  | nil =>
    refine ⟨0, by simp [compDim], ?_⟩
    simp only [srcC] at hne ⊢
    by_contra hl
    exact hne (by
      show mv (1 : Matrix (Fin 1) (Fin 1) (ZMod p)) 0 l = 0
      rw [mv_one_one, ite_eq_right (by omega)])
  | @cons f' f c' c hf hc ih =>
    obtain ⟨hk1, hk2⟩ := srcC_cons_div (f := f) hs hc hk
    have hk' := hk
    rw [compDim_cons] at hk
    have hB' : 0 < compDim d' c' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk; simp at hk
    have hBlt := srcC_lt hs hc (Nat.mod_lt k hB')
    have hB : 0 < compDim d c := lt_of_le_of_lt (Nat.zero_le _) hBlt
    have hne' : mv (kron (factorMat p d M f) (compMat p d M c))
        (srcC d d' sel (f' :: c') (f :: c) k) l ≠ 0 := hne
    rw [mv_kron, hk1, hk2] at hne'
    obtain ⟨a, ha, hla⟩ := factorMat_support hM hf ((Nat.div_lt_iff_lt_mul hB').2 hk)
      (left_ne_zero_of_mul hne')
    obtain ⟨k2, hk2', hlk⟩ := ih (Nat.mod_lt k hB') (right_ne_zero_of_mul hne')
    refine ⟨a * compDim d' c' + k2, ?_, ?_⟩
    · rw [compDim_cons]
      calc a * compDim d' c' + k2 < (a + 1) * compDim d' c' := by rw [Nat.succ_mul]; omega
        _ ≤ d' f'.idx * compDim d' c' := Nat.mul_le_mul_right _ ha
    · simp only [srcC]
      rw [Nat.add_comm (a * compDim d' c') k2, Nat.add_mul_div_right _ _ hB',
        Nat.div_eq_of_lt hk2', zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk2', ← hla,
        ← hlk, Nat.div_add_mod']

theorem shapeMat_support (hs : SelLt d d' om sel) (hM : SelBlock d d' om sel M)
    {Z' Z : TensorShape} {ks : List Bool} (h : ShapeRel om Z' Z ks) {k l : ℕ}
    (hk : k < shapeDim d' Z')
    (hne : mv (shapeMat p d M Z) (srcS d d' sel Z' Z ks k) l ≠ 0) :
    ∃ k' < shapeDim d' Z', l = srcS d d' sel Z' Z ks k' := by
  induction h generalizing k l with
  | nil => simp [shapeDim] at hk
  | @keep c' c Z' Z ks hc hZ ih =>
    have hs' : ∀ k, srcS d d' sel (c' :: Z') (c :: Z) (true :: ks) k =
        if k < compDim d' c' then srcC d d' sel c' c k
        else compDim d c + srcS d d' sel Z' Z ks (k - compDim d' c') := fun _ => rfl
    have hne' : mv (blockSum (compMat p d M c) (shapeMat p d M Z))
        (srcS d d' sel (c' :: Z') (c :: Z) (true :: ks) k) l ≠ 0 := hne
    rw [hs', mv_blockSum] at hne'
    simp only [shapeDim, List.map_cons, List.sum_cons] at hk
    by_cases h1 : k < compDim d' c'
    · rw [ite_eq_left h1, ite_eq_left (srcC_lt hs hc h1)] at hne'
      by_cases hl : l < compDim d c
      · rw [ite_eq_left hl] at hne'
        obtain ⟨k', hk', rfl⟩ := compMat_support hs hM hc h1 hne'
        refine ⟨k', by simp only [shapeDim, List.map_cons, List.sum_cons]; omega, ?_⟩
        rw [hs', ite_eq_left hk']
      · exact absurd (ite_eq_right hl) hne'
    · rw [ite_eq_right h1, ite_eq_right (by omega)] at hne'
      by_cases hl : l < compDim d c
      · exact absurd (ite_eq_left hl) hne'
      · rw [ite_eq_right hl, Nat.add_sub_cancel_left] at hne'
        obtain ⟨k', hk', he⟩ := ih (k := k - compDim d' c') (by unfold shapeDim; omega) hne'
        refine ⟨compDim d' c' + k', by simp only [shapeDim, List.map_cons, List.sum_cons]; unfold shapeDim at hk'; omega, ?_⟩
        rw [hs', ite_eq_right (by omega), Nat.add_sub_cancel_left, ← he]
        omega
  | @drop c Z' Z ks hZ ih =>
    have hne' : mv (blockSum (compMat p d M c) (shapeMat p d M Z))
        (compDim d c + srcS d d' sel Z' Z ks k) l ≠ 0 := by rw [← srcS_drop]; exact hne
    rw [mv_blockSum, ite_eq_right (by omega)] at hne'
    by_cases hl : l < compDim d c
    · exact absurd (ite_eq_left hl) hne'
    · rw [ite_eq_right hl, Nat.add_sub_cancel_left] at hne'
      obtain ⟨k', hk', he⟩ := ih hk hne'
      refine ⟨k', hk', ?_⟩
      rw [srcS_drop]
      omega

/-! ### Walks over the summands -/

/-- A record of an old summand for the walk computing source coordinates: kept or not, the old
dimension, the new dimension and the local source function. -/
abbrev WRec : Type := Bool × ℕ × ℕ × (ℕ → ℕ)

/-- One step of the walk for the new coordinate `k`: the state is the old offset, the new offset
and the result. -/
def walkStep (k : ℕ) (st : ℕ × ℕ × ℕ) (r : WRec) : ℕ × ℕ × ℕ :=
  if r.1 then
    (st.1 + r.2.1, st.2.1 + r.2.2.1,
      if st.2.1 ≤ k ∧ k < st.2.1 + r.2.2.1 then st.1 + r.2.2.2 (k - st.2.1) else st.2.2)
  else (st.1 + r.2.1, st.2.1, st.2.2)

/-- The records describe the shapes: a kept summand has its old and new dimensions and the local
source `srcC`; a dropped one its old dimension. -/
inductive RecRel (d d' : ℕ → ℕ) (om : ℕ → ℕ) (sel : ℕ → ℕ → ℕ) :
    List WRec → TensorShape → TensorShape → List Bool → Prop
  | nil : RecRel d d' om sel [] [] [] []
  | keep {r : WRec} {rs : List WRec} {c' c : Component} {Z' Z : TensorShape} {ks : List Bool} :
      CompRel om c' c → r.1 = true → r.2.1 = compDim d c → r.2.2.1 = compDim d' c' →
      (∀ k < compDim d' c', r.2.2.2 k = srcC d d' sel c' c k) →
      RecRel d d' om sel rs Z' Z ks → RecRel d d' om sel (r :: rs) (c' :: Z') (c :: Z) (true :: ks)
  | drop {r : WRec} {rs : List WRec} {c : Component} {Z' Z : TensorShape} {ks : List Bool} :
      r.1 = false → r.2.1 = compDim d c →
      RecRel d d' om sel rs Z' Z ks → RecRel d d' om sel (r :: rs) Z' (c :: Z) (false :: ks)

theorem RecRel.shapeRel {rs : List WRec} {Z' Z : TensorShape} {ks : List Bool}
    (h : RecRel d d' om sel rs Z' Z ks) : ShapeRel om Z' Z ks := by
  induction h with
  | nil => exact ShapeRel.nil
  | keep hc _ _ _ _ _ ih => exact ShapeRel.keep hc ih
  | drop _ _ _ ih => exact ShapeRel.drop ih

/-- **The walk computes `srcS`**, from any offsets. -/
theorem walk_spec {rs : List WRec} {Z' Z : TensorShape} {ks : List Bool}
    (h : RecRel d d' om sel rs Z' Z ks) (k o n v : ℕ) (hk : n ≤ k) (hk' : k < n + shapeDim d' Z') :
    (rs.foldl (walkStep k) (o, n, v)).2.2 = o + srcS d d' sel Z' Z ks (k - n) := by
  induction h generalizing o n v with
  | nil => simp [shapeDim] at hk'; omega
  | @keep r rs c' c Z' Z ks hc hr1 hr2 hr3 hr4 _ ih =>
    rw [List.foldl_cons]
    simp only [walkStep, hr1, ite_true, hr2, hr3]
    simp only [shapeDim, List.map_cons, List.sum_cons] at hk'
    have hs' : srcS d d' sel (c' :: Z') (c :: Z) (true :: ks) (k - n) =
        if k - n < compDim d' c' then srcC d d' sel c' c (k - n)
        else compDim d c + srcS d d' sel Z' Z ks (k - n - compDim d' c') := rfl
    rw [hs']
    by_cases h1 : k < n + compDim d' c'
    · rw [ite_eq_left ⟨hk, h1⟩, ite_eq_left (by omega), ← hr4 _ (by omega)]
      -- the later summands do not change the result
      have : ∀ (rs : List WRec) o' n' v', n + compDim d' c' ≤ n' →
          (rs.foldl (walkStep k) (o', n', v')).2.2 = v' := by
        intro rs
        induction rs with
        | nil => intro o' n' v' _; rfl
        | cons r rs ihr =>
          intro o' n' v' hn
          rw [List.foldl_cons]
          simp only [walkStep]
          split_ifs with h2 h3
          · exact absurd h3.1 (by omega)
          · exact ihr _ _ _ (by omega)
          · exact ihr _ _ _ hn
      exact this rs _ _ _ le_rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ih (o + compDim d c) (n + compDim d' c') v (by omega) (by unfold shapeDim; omega)]
      have e : k - (n + compDim d' c') = k - n - compDim d' c' := by omega
      rw [e]; ring
  | @drop r rs c Z' Z ks hr1 hr2 _ ih =>
    rw [List.foldl_cons]
    simp only [walkStep, hr1, Bool.false_eq_true, ite_false, hr2]
    rw [ih (o + compDim d c) n v hk hk', srcS_drop]
    ring

/-- `srcC` of factorwise data: if the new factors read their dimensions and selections from
`ys` and the old factors their dimensions, `srcC` is `srcCL ys`. -/
theorem srcC_eq_srcCL {c' c : Component} {ys : List (ℕ × List ℕ × ℕ)} (h1 : CompRel om c' c)
    (h2 : List.Forall₂ (fun f' y => y.1 = d' f'.idx ∧ ∀ a, y.2.1.getD a 0 = sel f'.idx a) c' ys)
    (h3 : List.Forall₂ (fun f y => y.2.2 = d f.idx) c ys) :
    (∀ k, srcC d d' sel c' c k = srcCL ys k) ∧ compDim d' c' = pdn ys ∧ compDim d c = pdo ys := by
  induction h1 generalizing ys with
  | nil =>
    cases h2
    exact ⟨fun k => rfl, rfl, rfl⟩
  | @cons f' f c' c _ _ ih =>
    cases h2 with
    | cons hy h2' =>
      rename_i y ys'
      cases h3 with
      | cons hy3 h3' =>
        obtain ⟨ih1, ih2, ih3⟩ := ih h2' h3'
        refine ⟨fun k => ?_, ?_, ?_⟩
        · simp only [srcC, srcCL, ih1, ih2, ih3, hy.2]
        · rw [compDim_cons, ih2, ← hy.1]; simp [pdn]
        · rw [compDim_cons, ih3, ← hy3]; simp [pdo]

/-- **Records over a range.** If every index `c < n` satisfies the conditions of a kept or a
dropped summand, the records, shapes and flags indexed by `List.range n` are related. -/
theorem recRel_range (n : ℕ) : ∀ (keep : ℕ → Bool) (g zf : ℕ → Component) (rf : ℕ → WRec),
    (∀ c < n, keep c = true → CompRel om (g c) (zf c) ∧ (rf c).1 = true ∧
      (rf c).2.1 = compDim d (zf c) ∧ (rf c).2.2.1 = compDim d' (g c) ∧
      ∀ k < compDim d' (g c), (rf c).2.2.2 k = srcC d d' sel (g c) (zf c) k) →
    (∀ c < n, keep c = false → (rf c).1 = false ∧ (rf c).2.1 = compDim d (zf c)) →
    RecRel d d' om sel ((List.range n).map rf) (((List.range n).filter keep).map g)
      ((List.range n).map zf) ((List.range n).map keep) := by
  induction n with
  | zero => intro _ _ _ _ _ _; exact RecRel.nil
  | succ n ih =>
    intro keep g zf rf hk hd
    have ih' := ih (keep ∘ Nat.succ) (g ∘ Nat.succ) (zf ∘ Nat.succ) (rf ∘ Nat.succ)
      (fun c hc h => hk (c + 1) (by omega) h) (fun c hc h => hd (c + 1) (by omega) h)
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.filter_cons, List.map_map, List.filter_map] at ih' ⊢
    cases h0 : keep 0
    · obtain ⟨h1, h2⟩ := hd 0 (by omega) h0
      simp only [Bool.false_eq_true, ite_false]
      rw [List.map_map]
      exact RecRel.drop h1 h2 ih'
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hk 0 (by omega) h0
      simp only [ite_true, List.map_cons]
      rw [List.map_map]
      exact RecRel.keep h1 h2 h3 h4 h5 ih'

end Lemmas

/-! ### Equivariance of a coordinate selection -/

section Vec

variable {K : Type*} [CommRing K]

/-- **A coordinate selection commutes with the actions** when the new matrix is the compression of
the old one at the selected coordinates (`hL`), the selection is injective, and the old action
sends the vector `z` into the selected coordinates only through selected coordinates (`hz`). -/
theorem prL_mulVec {D D' : ℕ} (src : ℕ → ℕ) (hlt : ∀ k < D', src k < D)
    (hinj : ∀ k < D', ∀ k' < D', src k = src k' → k = k')
    (L : Matrix (Fin D) (Fin D) K) (L' : Matrix (Fin D') (Fin D') K)
    (hL : ∀ k < D', ∀ k' < D', mv L' k k' = mv L (src k) (src k')) (z : Fin D → K)
    (hz : ∀ k < D', ∀ l < D, mv L (src k) l * vv z l ≠ 0 → ∃ k' < D', l = src k') :
    prL D D' ((List.range D').map src) (L.mulVec z) =
      L'.mulVec (prL D D' ((List.range D').map src) z) := by
  funext k
  have hsrc : ∀ k : Fin D', ((List.range D').map src).getD k 0 = src k := fun k => by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  rw [prL_apply, hsrc, vv, dite_eq_left (hlt k k.2)]
  simp only [Matrix.mulVec, dotProduct, prL_apply, hsrc]
  let sF : Fin D' → Fin D := fun k' => ⟨src k', hlt k' k'.2⟩
  have hinjF : Function.Injective sF := fun a b h =>
    Fin.ext (hinj a a.2 b b.2 (congrArg Fin.val h))
  have h1 : ∑ l : Fin D, L ⟨src k, hlt k k.2⟩ l * z l =
      ∑ l ∈ Finset.univ.image sF, L ⟨src k, hlt k k.2⟩ l * z l := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_).symm
    by_contra hne
    obtain ⟨k', hk', he⟩ := hz k k.2 l l.2 (by
      rw [show mv L (src k) l = L ⟨src k, hlt k k.2⟩ l from by
        rw [mv, dite_eq_left ⟨hlt k k.2, l.2⟩], vv, dite_eq_left l.2]
      exact hne)
    exact hl (Finset.mem_image.2 ⟨⟨k', hk'⟩, Finset.mem_univ _, Fin.ext he.symm⟩)
  rw [h1, Finset.sum_image fun a _ b _ h => hinjF h]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [vv, dite_eq_left (hlt k' k'.2)]
  have e := hL k k.2 k' k'.2
  rw [mv_fin, mv, dite_eq_left ⟨hlt k k.2, hlt k' k'.2⟩] at e
  rw [e]

end Vec

end GroupIso.Deg2.Alg3
