import GroupIso.Deg2.R2.ConvPull

/-!
# Tensor products of linear maps, on lists

`def:tensor-module`, `transport:transport-quotient-its-affine-equation`. The list form of `shapeMatR` (`Deg2/R2/ConvTensor.lean`), as in
`GroupIso.Deg2.Alg2.FpA.tensorMatP` for square matrices: `tensorMatR p R C ra ca Ms Mds Z` is the
`R × C` matrix whose entry `(i, j)` is computed by a walk over the summands (`shapeEntryR`) and,
inside a summand, by peeling the digits of `i` (radices `ra`) and of `j` (radices `ca`) from the
last factor to the first (`compEntryR`). The factor matrices are read from `Ms` (factors) and
`Mds` (dual factors), without transposition. Summand dimensions are capped at `R + 1` and
`C + 1` (`FpA.capDim`), so that no product exceeds the size of the input.

`decMat_tensorMatR`: if the lists decode to `M`, `Md` (`FacOKR`), then `tensorMatR` decodes to
`shapeMatR`, for `R`, `C` the dimensions of the two tensor modules.
-/

namespace GroupIso.Deg2.W3Convert

open Matrix GroupIso.Deg2.Alg2.FpA

/-! ### Definitions -/

/-- The entry `(a, b)` of the matrix of a factor `f = (idx, dual, twist)`. -/
def facEntryR (p : ℕ) (ra ca : List ℕ) (Ms Mds : List FMat) (f : ℕ × Bool × ℕ) (a b : ℕ) : ℕ :=
  if a < ra.getD f.1 0 ∧ b < ca.getD f.1 0 then
    (if f.2.1 then md p (elt (Mds.getD f.1 []) a b) else md p (elt (Ms.getD f.1 []) a b))
  else 0

/-- One step of `compEntryR`: the factor `f` takes the last digits of `i` and `j`. -/
def compStepR (p : ℕ) (ra ca : List ℕ) (Ms Mds : List FMat) (st : ℕ × ℕ × ℕ)
    (f : ℕ × Bool × ℕ) : ℕ × ℕ × ℕ :=
  (st.1 / ra.getD f.1 0, st.2.1 / ca.getD f.1 0,
    md p (st.2.2 * facEntryR p ra ca Ms Mds f (st.1 % ra.getD f.1 0) (st.2.1 % ca.getD f.1 0)))

/-- The entry `(i, j)` of the Kronecker product of the factor matrices of a summand. -/
def compEntryR (p : ℕ) (ra ca : List ℕ) (Ms Mds : List FMat) (c : List (ℕ × Bool × ℕ))
    (i j : ℕ) : ℕ :=
  (c.reverse.foldl (compStepR p ra ca Ms Mds) (i, j, md p 1)).2.2

/-- One step of `shapeEntryR`: the summand `c` occupies the block from the offsets `st.1`,
`st.2.1`. -/
def shapeStepR (p R C : ℕ) (ra ca : List ℕ) (Ms Mds : List FMat) (i j : ℕ) (st : ℕ × ℕ × ℕ)
    (c : List (ℕ × Bool × ℕ)) : ℕ × ℕ × ℕ :=
  (st.1 + capDim R ra c, st.2.1 + capDim C ca c,
    if st.1 ≤ i ∧ i < st.1 + capDim R ra c ∧ st.2.1 ≤ j ∧ j < st.2.1 + capDim C ca c then
      compEntryR p ra ca Ms Mds c (i - st.1) (j - st.2.1) else st.2.2)

/-- The entry `(i, j)` of the tensor product of maps. -/
def shapeEntryR (p R C : ℕ) (ra ca : List ℕ) (Ms Mds : List FMat)
    (shape : List (List (ℕ × Bool × ℕ))) (i j : ℕ) : ℕ :=
  (shape.foldl (shapeStepR p R C ra ca Ms Mds i j) (0, 0, 0)).2.2

/-- **The `R × C` matrix of the tensor product of maps** with the given shape. -/
def tensorMatR (p R C : ℕ) (ra ca : List ℕ) (Ms Mds : List FMat)
    (shape : List (List (ℕ × Bool × ℕ))) : FMat :=
  (List.range R).map fun i => (List.range C).map fun j => [shapeEntryR p R C ra ca Ms Mds shape i j]

/-! ### Entries of rectangular matrices -/

section Values

variable {K : Type*}

/-- The entry `(i, j)` of a rectangular matrix, `0` outside its range. -/
def mvR [Zero K] {a b : ℕ} (A : Matrix (Fin a) (Fin b) K) (i j : ℕ) : K :=
  if h : i < a ∧ j < b then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

variable [CommRing K]

@[simp] theorem mvR_fin {a b : ℕ} (A : Matrix (Fin a) (Fin b) K) (i : Fin a) (j : Fin b) :
    mvR A i j = A i j := by
  simp [mvR]

theorem mvR_of_le_left {a b : ℕ} (A : Matrix (Fin a) (Fin b) K) {i : ℕ} (j : ℕ) (h : a ≤ i) :
    mvR A i j = 0 := by
  simp only [mvR]; rw [dite_eq_right (by omega)]

theorem mvR_of_le_right {a b : ℕ} (A : Matrix (Fin a) (Fin b) K) (i : ℕ) {j : ℕ} (h : b ≤ j) :
    mvR A i j = 0 := by
  simp only [mvR]; rw [dite_eq_right (by omega)]

theorem mvR_kronR {a b c e : ℕ} (A : Matrix (Fin a) (Fin b) K) (B : Matrix (Fin c) (Fin e) K)
    (i j : ℕ) : mvR (kronR A B) i j = mvR A (i / c) (j / e) * mvR B (i % c) (j % e) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [mvR]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [mvR]
  by_cases h : i < a * c ∧ j < b * e
  · have hi : i / c < a := (Nat.div_lt_iff_lt_mul hc).2 h.1
    have hj : j / e < b := (Nat.div_lt_iff_lt_mul he).2 h.2
    simp only [mvR, dite_eq_left h, dite_eq_left (And.intro hi hj),
      dite_eq_left (And.intro (Nat.mod_lt i hc) (Nat.mod_lt j he)), kronR, reindex_apply,
      submatrix_apply, kroneckerMap_apply, finProdFinEquiv_symm_apply]
    rfl
  · rw [mvR, dite_eq_right h]
    rcases not_and_or.1 h with h | h
    · rw [mvR_of_le_left A _ ((Nat.le_div_iff_mul_le hc).2 (by omega)), zero_mul]
    · rw [mvR_of_le_right A _ ((Nat.le_div_iff_mul_le he).2 (by omega)), zero_mul]

theorem mvR_blockSumR {a b c e : ℕ} (A : Matrix (Fin a) (Fin b) K) (B : Matrix (Fin c) (Fin e) K)
    (i j : ℕ) : mvR (blockSumR A B) i j =
      if i < a then (if j < b then mvR A i j else 0) else
        (if j < b then 0 else mvR B (i - a) (j - b)) := by
  by_cases h : i < a + c ∧ j < b + e
  · obtain ⟨hi, hj⟩ := h
    simp only [mvR, dite_eq_left (And.intro hi hj), blockSumR, reindex_apply, submatrix_apply]
    by_cases ha : i < a
    · have e1 : (⟨i, hi⟩ : Fin (a + c)) = Fin.castAdd c ⟨i, ha⟩ := rfl
      rw [e1, finSumFinEquiv_symm_apply_castAdd, ite_eq_left ha]
      by_cases hb : j < b
      · have e' : (⟨j, hj⟩ : Fin (b + e)) = Fin.castAdd e ⟨j, hb⟩ := rfl
        rw [e', finSumFinEquiv_symm_apply_castAdd, ite_eq_left hb, dite_eq_left (And.intro ha hb)]
        rfl
      · have e' : (⟨j, hj⟩ : Fin (b + e)) = Fin.natAdd b ⟨j - b, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [e', finSumFinEquiv_symm_apply_natAdd, ite_eq_right hb]
        rfl
    · have e1 : (⟨i, hi⟩ : Fin (a + c)) = Fin.natAdd a ⟨i - a, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [e1, finSumFinEquiv_symm_apply_natAdd, ite_eq_right ha]
      by_cases hb : j < b
      · have e' : (⟨j, hj⟩ : Fin (b + e)) = Fin.castAdd e ⟨j, hb⟩ := rfl
        rw [e', finSumFinEquiv_symm_apply_castAdd, ite_eq_left hb]
        rfl
      · have e' : (⟨j, hj⟩ : Fin (b + e)) = Fin.natAdd b ⟨j - b, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [e', finSumFinEquiv_symm_apply_natAdd, ite_eq_right hb, dite_eq_left (by omega)]
        rfl
  · rw [mvR, dite_eq_right h]
    rcases not_and_or.1 h with h | h
    · split_ifs
      · exact (mvR_of_le_left _ _ (by omega)).symm
      · rfl
      · rfl
      · exact (mvR_of_le_left _ _ (by omega)).symm
    · split_ifs
      · exact (mvR_of_le_right _ _ (by omega)).symm
      · rfl
      · rfl
      · exact (mvR_of_le_right _ _ (by omega)).symm

end Values

/-! ### Correctness -/

section Spec

variable {p : ℕ} [hp : Fact p.Prime] {ra ca : List ℕ} {Ms Mds : List FMat}
  {M Md : (k : ℕ) → Matrix (Fin (ra.getD k 0)) (Fin (ca.getD k 0)) (ZMod p)}

/-- The lists `Ms`, `Mds` decode to the families `M`, `Md`. -/
def FacOKR (p : ℕ) (ra ca : List ℕ) (Ms Mds : List FMat)
    (M Md : (k : ℕ) → Matrix (Fin (ra.getD k 0)) (Fin (ca.getD k 0)) (ZMod p)) : Prop :=
  ∀ k, decMat (decFp p) (ra.getD k 0) (ca.getD k 0) (Ms.getD k []) = M k ∧
    decMat (decFp p) (ra.getD k 0) (ca.getD k 0) (Mds.getD k []) = Md k

theorem facEntryR_cast (hM : FacOKR p ra ca Ms Mds M Md) (f : Factor) (a b : ℕ) :
    ((facEntryR p ra ca Ms Mds (toT f) a b : ℕ) : ZMod p) =
      mvR (facMatR (fun k => ra.getD k 0) (fun k => ca.getD k 0) M Md f) a b := by
  obtain ⟨idx, dual, twist⟩ := f
  show ((if a < ra.getD idx 0 ∧ b < ca.getD idx 0 then
      (if dual then md p (elt (Mds.getD idx []) a b) else md p (elt (Ms.getD idx []) a b))
    else 0 : ℕ) : ZMod p) = _
  split_ifs with hab hd
  · simp only [mvR, dite_eq_left hab, facMatR, hd, ite_true, cast_md, ← (hM idx).2]
    rfl
  · simp only [mvR, dite_eq_left hab, facMatR, hd, Bool.false_eq_true, ite_false, cast_md,
      ← (hM idx).1]
    rfl
  · rw [Nat.cast_zero]
    rcases not_and_or.1 hab with h | h
    · exact (mvR_of_le_left _ _ (Nat.le_of_not_lt h)).symm
    · exact (mvR_of_le_right _ _ (Nat.le_of_not_lt h)).symm

theorem mvR_of_one (i j : ℕ) :
    mvR (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (1 : ZMod p)) i j =
      if i = 0 ∧ j = 0 then 1 else 0 := by
  unfold mvR
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [ite_eq_right h, dite_eq_right (by omega)]

/-- The run of `compStepR` over a summand. -/
theorem compFoldR_spec (hM : FacOKR p ra ca Ms Mds M Md) (c : Component) (i j acc : ℕ) :
    let st := (c.map toT).reverse.foldl (compStepR p ra ca Ms Mds) (i, j, acc)
    st.1 = i / compDim (fun k => ra.getD k 0) c ∧
      st.2.1 = j / compDim (fun k => ca.getD k 0) c ∧
      ((st.2.2 : ℕ) : ZMod p) = acc * mvR (compMatR (fun k => ra.getD k 0) (fun k => ca.getD k 0)
        M Md c) (i % compDim (fun k => ra.getD k 0) c) (j % compDim (fun k => ca.getD k 0) c) := by
  induction c generalizing i j acc with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.foldl_nil, compDim, List.prod_nil,
      Nat.div_one, Nat.mod_one, true_and]
    show (acc : ZMod p) = acc * mvR (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (1 : ZMod p)) 0 0
    rw [mvR_of_one]; simp
  | cons f c ih =>
    obtain ⟨h1, h2, h3⟩ := ih i j acc
    simp only [List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at h1 h2 h3 ⊢
    set st := (c.map toT).reverse.foldl (compStepR p ra ca Ms Mds) (i, j, acc)
    set b := compDim (fun k => ra.getD k 0) c
    set b' := compDim (fun k => ca.getD k 0) c
    set df := ra.getD f.idx 0
    set df' := ca.getD f.idx 0
    have hdim : compDim (fun k => ra.getD k 0) (f :: c) = b * df := by
      rw [compDim_cons, Nat.mul_comm]
    have hdim' : compDim (fun k => ca.getD k 0) (f :: c) = b' * df' := by
      rw [compDim_cons, Nat.mul_comm]
    refine ⟨?_, ?_, ?_⟩
    · show st.1 / df = _
      rw [h1, hdim, Nat.div_div_eq_div_mul]
    · show st.2.1 / df' = _
      rw [h2, hdim', Nat.div_div_eq_div_mul]
    · show ((md p (st.2.2 * facEntryR p ra ca Ms Mds (toT f) (st.1 % df) (st.2.1 % df')) : ℕ) :
        ZMod p) = _
      rw [cast_md, Nat.cast_mul, h3, facEntryR_cast hM f, h1, h2]
      show _ = (acc : ZMod p) * mvR (kronR (facMatR (fun k => ra.getD k 0) (fun k => ca.getD k 0)
        M Md f) (compMatR (fun k => ra.getD k 0) (fun k => ca.getD k 0) M Md c))
        (i % (df * b)) (j % (df' * b'))
      rw [mvR_kronR, Nat.mod_mul_left_div_self, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod,
        Nat.mod_mul_left_mod]
      ring

theorem compEntryR_cast (hM : FacOKR p ra ca Ms Mds M Md) (c : Component) {i j : ℕ}
    (hi : i < compDim (fun k => ra.getD k 0) c) (hj : j < compDim (fun k => ca.getD k 0) c) :
    ((compEntryR p ra ca Ms Mds (c.map toT) i j : ℕ) : ZMod p) =
      mvR (compMatR (fun k => ra.getD k 0) (fun k => ca.getD k 0) M Md c) i j := by
  obtain ⟨-, -, h⟩ := compFoldR_spec hM c i j (md p 1)
  rw [compEntryR, h, cast_md, Nat.cast_one, one_mul, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

omit hp in
theorem shapeFoldR_left (R C : ℕ) (i j : ℕ) (Z : List (List (ℕ × Bool × ℕ))) :
    ∀ o o' v, (i < o ∨ j < o') →
      (Z.foldl (shapeStepR p R C ra ca Ms Mds i j) (o, o', v)).2.2 = v := by
  induction Z with
  | nil => intro o o' v _; rfl
  | cons c Z ih =>
    intro o o' v h
    rw [List.foldl_cons, shapeStepR]
    dsimp only
    rw [ih (o + capDim R ra c) (o' + capDim C ca c) _ (by omega), ite_eq_right (by omega)]

theorem shapeFoldR_spec (hM : FacOKR p ra ca Ms Mds M Md) (R C : ℕ) (Z : TensorShape)
    (hR : ∀ c ∈ Z, compDim (fun k => ra.getD k 0) c ≤ R)
    (hC : ∀ c ∈ Z, compDim (fun k => ca.getD k 0) c ≤ C) (i j : ℕ) :
    ∀ o o', o ≤ i → o' ≤ j →
      (((shapeT Z).foldl (shapeStepR p R C ra ca Ms Mds i j) (o, o', 0)).2.2 : ZMod p) =
        mvR (shapeMatR (fun k => ra.getD k 0) (fun k => ca.getD k 0) M Md Z) (i - o) (j - o') := by
  induction Z with
  | nil =>
    intro o o' _ _
    show ((0 : ℕ) : ZMod p) = mvR (0 : Matrix (Fin 0) (Fin 0) (ZMod p)) _ _
    rw [mvR_of_le_left _ _ (Nat.zero_le _), Nat.cast_zero]
  | cons c Z ih =>
    intro o o' hoi hoj
    have hcap : capDim R ra (c.map toT) = compDim (fun k => ra.getD k 0) c := by
      rw [capDim_eq, min_eq_left ((hR c (List.mem_cons_self ..)).trans (Nat.le_succ R))]
    have hcap' : capDim C ca (c.map toT) = compDim (fun k => ca.getD k 0) c := by
      rw [capDim_eq, min_eq_left ((hC c (List.mem_cons_self ..)).trans (Nat.le_succ C))]
    simp only [shapeT, List.map_cons, List.foldl_cons] at ih ⊢
    rw [shapeStepR, hcap, hcap']
    dsimp only
    set a := compDim (fun k => ra.getD k 0) c
    set a' := compDim (fun k => ca.getD k 0) c
    show _ = mvR (blockSumR (compMatR (fun k => ra.getD k 0) (fun k => ca.getD k 0) M Md c)
      (shapeMatR (fun k => ra.getD k 0) (fun k => ca.getD k 0) M Md Z)) _ _
    rw [mvR_blockSumR]
    by_cases hi : i - o < a <;> by_cases hj : j - o' < a'
    · rw [ite_eq_left (by omega), shapeFoldR_left R C i j _ _ _ _ (by omega), ite_eq_left hi,
        ite_eq_left hj, compEntryR_cast hM c hi hj]
    · rw [ite_eq_right (by omega), shapeFoldR_left R C i j _ _ _ _ (by omega), ite_eq_left hi,
        ite_eq_right hj, Nat.cast_zero]
    · rw [ite_eq_right (by omega), shapeFoldR_left R C i j _ _ _ _ (by omega), ite_eq_right hi,
        ite_eq_left hj, Nat.cast_zero]
    · rw [ite_eq_right (by omega), ite_eq_right hi, ite_eq_right hj,
        ih (fun c' hc' => hR c' (List.mem_cons_of_mem _ hc'))
          (fun c' hc' => hC c' (List.mem_cons_of_mem _ hc')) (o + a) (o' + a') (by omega)
          (by omega), Nat.sub_sub, Nat.sub_sub]

/-- **The matrix of the tensor product of maps.** If `Ms`, `Mds` decode to `M`, `Md`, then
`tensorMatR` decodes to `shapeMatR`, for the dimensions of the two tensor modules. -/
theorem decMat_tensorMatR (hM : FacOKR p ra ca Ms Mds M Md) (Z : TensorShape) :
    decMat (decFp p) (shapeDim (fun k => ra.getD k 0) Z) (shapeDim (fun k => ca.getD k 0) Z)
        (tensorMatR p (shapeDim (fun k => ra.getD k 0) Z) (shapeDim (fun k => ca.getD k 0) Z)
          ra ca Ms Mds (shapeT Z)) =
      shapeMatR (fun k => ra.getD k 0) (fun k => ca.getD k 0) M Md Z := by
  ext i j
  simp only [decMat, tensorMatR]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2, decFp_singleton, shapeEntryR,
    shapeFoldR_spec hM _ _ Z (compDim_le_shapeDim _ Z) (compDim_le_shapeDim _ Z) i j 0 0
      (Nat.zero_le _) (Nat.zero_le _), Nat.sub_zero, Nat.sub_zero, mvR_fin]

end Spec

end GroupIso.Deg2.W3Convert
