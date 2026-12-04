import GroupIso.Deg2.R2.ConvAltLin

/-!
# The conversion: corners and axes of the auxiliary presentation of an alternating factor

Elementary coordinate lemmas for case (iii) of Appendix `rewrite:conversion` (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`):

* `cf`, `corner_mulVec`, `corner_mul`: the corner of a matrix on the coordinates
  `[c₀, c₀ + n)`, and its multiplicativity on matrices preserving these coordinates;
* `aaB`, `inBlock_axis`, `axis_index`, `blockSub_axis`: the summands of `bsB` are the axes
  `F_p e_l ⊗ M_α`, the images under `locE α` of the tensors supported on the letter `l`;
* `blockSub_disj`: distinct summands meet trivially.

Everything here is proved.
-/

namespace GroupIso.W4Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Matrix GroupIso.Deg2.Alg2
  GroupIso.Deg2.R2bStruct

variable {p : ℕ}

/-! ### Corners -/

/-- The coordinate embedding `Fin n → Fin N`, `i ↦ c₀ + i`. -/
def cf (c0 n N : ℕ) (h : c0 + n ≤ N) : Fin n → Fin N := fun i => ⟨c0 + i, by omega⟩

theorem cf_injective {c0 n N : ℕ} (h : c0 + n ≤ N) : Function.Injective (cf c0 n N h) := by
  intro i i' hi
  ext
  have := congrArg Fin.val hi
  simp [cf] at this
  exact this

theorem decMat_corner [Fact p.Prime] {c0 n N : ℕ} (h : c0 + n ≤ N) (M : FMat) :
    decMat (decFp p) n n (corner p c0 n M) =
      (decMat (decFp p) N N M).submatrix (cf c0 n N h) (cf c0 n N h) := by
  ext r c
  simp only [decMat, corner, Matrix.submatrix_apply, cf]
  rw [FpA.getD_map_range _ _ r.2, FpA.getD_map_range _ _ c.2, FpA.decFp_singleton, FpA.cast_md]
  rfl

theorem corner_mulVec {c0 n N : ℕ} (h : c0 + n ≤ N) (A : Matrix (Fin N) (Fin N) (ZMod p))
    (v : Fin n → ZMod p) :
    A.submatrix (cf c0 n N h) (cf c0 n N h) *ᵥ v =
      fun i => (A *ᵥ embed (p := p) N c0 n v) (cf c0 n N h i) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨cf c0 n N h, cf_injective h⟩))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    rw [embed_apply, dite_eq_left ⟨by simp [cf], by simp [cf]⟩]
    congr 1
    ext
    simp [cf]
  · intro c _ hc
    rw [embed_apply, dite_eq_right, mul_zero]
    rintro ⟨h1, h2⟩
    apply hc
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨⟨c - c0, by omega⟩, by ext; simp [cf]; omega⟩

theorem embed_rst {c0 n N : ℕ} (h : c0 + n ≤ N) {w : Fin N → ZMod p}
    (hw : w ∈ LinearMap.range (embed (p := p) N c0 n)) :
    embed (p := p) N c0 n (fun i => w (cf c0 n N h i)) = w := by
  obtain ⟨v, rfl⟩ := hw
  congr 1
  funext i
  rw [embed_apply, dite_eq_left ⟨by simp [cf], by simp [cf]⟩]
  congr 1
  ext
  simp [cf]

theorem corner_mul {c0 n N : ℕ} (h : c0 + n ≤ N) (A B : Matrix (Fin N) (Fin N) (ZMod p))
    (hB : ∀ v, B *ᵥ embed (p := p) N c0 n v ∈ LinearMap.range (embed (p := p) N c0 n)) :
    (A * B).submatrix (cf c0 n N h) (cf c0 n N h) =
      A.submatrix (cf c0 n N h) (cf c0 n N h) * B.submatrix (cf c0 n N h) (cf c0 n N h) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, corner_mulVec,
    corner_mulVec, corner_mulVec, ← Matrix.mulVec_mulVec, embed_rst h (hB v)]

theorem corner_one {c0 n N : ℕ} (h : c0 + n ≤ N) :
    (1 : Matrix (Fin N) (Fin N) (ZMod p)).submatrix (cf c0 n N h) (cf c0 n N h) = 1 :=
  Matrix.submatrix_one _ (cf_injective h)

/-! ### Axes -/

/-- The number of axes before the block `α`. -/
def aaB (blks : List Blk) (α : ℕ) : ℕ := ∑ β ∈ Finset.range α, aB blks β

theorem bsB_eq (blks : List Blk) :
    bsB blks = (List.range blks.length).flatMap fun α => List.replicate (aB blks α) (mB blks α) := by
  rw [bsB, flatMap_eq_range _ _ (0, 0, [])]

theorem len_flatMap_rep (blks : List Blk) (α : ℕ) :
    ((List.range α).flatMap fun β => List.replicate (aB blks β) (mB blks β)).length =
      aaB blks α := by
  rw [List.length_flatMap, aaB]
  induction α with
  | zero => simp
  | succ α ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sum_flatMap_rep (blks : List Blk) (α : ℕ) :
    ((List.range α).flatMap fun β => List.replicate (aB blks β) (mB blks β)).sum =
      oo (aB blks) (mB blks) α := by
  rw [oo]
  induction α with
  | zero => simp
  | succ α ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih, Finset.sum_range_succ]
    simp [List.sum_replicate]

theorem bsB_split (blks : List Blk) {α : ℕ} (hα : α < blks.length) :
    bsB blks = (List.range α).flatMap (fun β => List.replicate (aB blks β) (mB blks β)) ++
      (List.replicate (aB blks α) (mB blks α) ++
        ((List.range (blks.length - α - 1)).map (α + 1 + ·)).flatMap
          fun β => List.replicate (aB blks β) (mB blks β)) := by
  rw [bsB_eq]
  conv_lhs => rw [show blks.length = α + 1 + (blks.length - α - 1) by omega]
  rw [List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem bsB_take_sum (blks : List Blk) {α l : ℕ} (hα : α < blks.length) (hl : l ≤ aB blks α) :
    ((bsB blks).take (aaB blks α + l)).sum = oo (aB blks) (mB blks) α + l * mB blks α := by
  rw [bsB_split blks hα, ← len_flatMap_rep blks α, List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.take_append, List.take_replicate, min_eq_left hl,
    List.sum_append, sum_flatMap_rep]
  simp [List.sum_replicate, Nat.sub_eq_zero_of_le hl]

theorem inBlock_axis (blks : List Blk) {α l : ℕ} (hα : α < blks.length) (hl : l < aB blks α)
    (c : ℕ) : inBlock (bsB blks) (aaB blks α + l) c ↔
      oo (aB blks) (mB blks) α + l * mB blks α ≤ c ∧
        c < oo (aB blks) (mB blks) α + l * mB blks α + mB blks α := by
  unfold inBlock
  rw [bsB_take_sum blks hα hl.le, show aaB blks α + l + 1 = aaB blks α + (l + 1) by ring,
    bsB_take_sum blks hα hl, Nat.succ_mul, ← add_assoc]

theorem bsB_length (blks : List Blk) : (bsB blks).length = aaB blks blks.length := by
  rw [bsB_eq, len_flatMap_rep]

theorem axis_index_aux (blks : List Blk) :
    ∀ K, ∀ {α' : ℕ}, α' < aaB blks K → ∃ α < K, ∃ l < aB blks α, α' = aaB blks α + l
  | 0, _, h => by simp [aaB] at h
  | K + 1, α', h => by
    by_cases h' : α' < aaB blks K
    · obtain ⟨α, hα, l, hl, rfl⟩ := axis_index_aux blks K h'
      exact ⟨α, by omega, l, hl, rfl⟩
    · rw [aaB, Finset.sum_range_succ, ← aaB] at h
      exact ⟨K, by omega, α' - aaB blks K, by omega, by omega⟩

theorem axis_index (blks : List Blk) {α' : ℕ} (h : α' < (bsB blks).length) :
    ∃ α < blks.length, ∃ l < aB blks α, α' = aaB blks α + l := by
  rw [bsB_length] at h
  exact axis_index_aux blks _ h

theorem aaB_inj (blks : List Blk) {α β l l' : ℕ}
    (hl : l < aB blks α) (hl' : l' < aB blks β) (h : aaB blks α + l = aaB blks β + l') :
    α = β ∧ l = l' := by
  have key : ∀ {α β l l'}, α < β → l < aB blks α → aaB blks α + l < aaB blks β + l' := by
    intro α β l l' hab hl
    have : aaB blks (α + 1) ≤ aaB blks β := Finset.sum_le_sum_of_subset
      (Finset.range_subset_range.2 hab)
    rw [aaB, Finset.sum_range_succ, ← aaB] at this
    omega
  rcases lt_trichotomy α β with hab | rfl | hab
  · exact absurd h (key hab hl).ne
  · exact ⟨rfl, by omega⟩
  · exact absurd h (key hab hl').ne'

/-- The tensors supported on the letter `l`. -/
def axisT {a m : ℕ} (l : Fin a) : Submodule (ZMod p) (Tens p a m) where
  carrier := {Y | ∀ l₀, l₀ ≠ l → Y l₀ = 0}
  add_mem' hY hZ l₀ hl₀ := by rw [Pi.add_apply, hY l₀ hl₀, hZ l₀ hl₀, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c Y hY l₀ hl₀ := by rw [Pi.smul_apply, hY l₀ hl₀, smul_zero]

theorem letter_iff {m o c l l' k : ℕ} (hk : k < m) (hc : c - o = k + m * l') (ho : o ≤ c) :
    l' = l ↔ (o + l * m ≤ c ∧ c < o + l * m + m) := by
  have hm : 0 < m := by omega
  have hdiv : (c - o) / m = l' := by
    rw [hc, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hk, zero_add]
  rw [← hdiv, Nat.div_eq_iff hm]
  omega

/-- **The summand `aaB α + l` of `bsB` is the axis `F_p e_l ⊗ M_α`.** -/
theorem blockSub_axis (blks : List Blk) {α l : ℕ} (hα : α < blks.length) (hl : l < aB blks α) :
    blockSub p (nB blks) (bsB blks) (aaB blks α + l) =
      (axisT (m := mB blks α) (⟨l, hl⟩ : Fin (aB blks α))).map
        (locE (aB blks) (mB blks) (nB blks) α) := by
  have hle := oo_add_le (aB blks) (mB blks) hα
  rw [← nB_eq] at hle
  have hlm : l * (mB blks α) + (mB blks α) ≤ aB blks α * (mB blks α) := by
    have := Nat.mul_le_mul_right (mB blks α) (show l + 1 ≤ aB blks α by omega)
    rw [add_mul, one_mul] at this
    exact this
  -- the coordinates of the block `α`
  have hdec : ∀ (c : Fin (nB blks)) (h1 : (oo (aB blks) (mB blks) α) ≤ c ∧ (c : ℕ) < (oo (aB blks) (mB blks) α) + aB blks α * (mB blks α)),
      ∃ (l' : Fin (aB blks α)) (k : Fin (mB blks α)), (⟨(c : ℕ) - (oo (aB blks) (mB blks) α), by omega⟩ : Fin (aB blks α * (mB blks α))) =
        finProdFinEquiv (l', k) ∧ (c : ℕ) - (oo (aB blks) (mB blks) α) = k + (mB blks α) * l' := by
    intro c h1
    obtain ⟨⟨l', k⟩, hc'⟩ := finProdFinEquiv.surjective
      (⟨(c : ℕ) - (oo (aB blks) (mB blks) α), by omega⟩ : Fin (aB blks α * mB blks α))
    refine ⟨l', k, hc'.symm, ?_⟩
    have := congrArg Fin.val hc'
    rw [finProdFinEquiv_apply_val] at this
    exact this.symm
  ext v
  simp only [blockSub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply,
    inBlock_axis blks hα hl]
  constructor
  · intro hv
    refine ⟨fun l₀ k => if l₀ = ⟨l, hl⟩ then v ⟨(oo (aB blks) (mB blks) α) + l * (mB blks α) + k, by have := k.2; omega⟩ else 0,
      ?_, ?_⟩
    · intro l₀ hl₀
      funext k
      simp [hl₀]
    · funext c
      rw [locE_apply]
      split_ifs with h1
      · obtain ⟨l', k, hc', hval⟩ := hdec c h1
        rw [hc', flattenT_apply']
        split_ifs with hl'
        · subst hl'
          congr 1
          ext
          simp only at hval ⊢
          rw [Nat.mul_comm] at hval
          omega
        · symm
          apply hv
          rw [← letter_iff k.2 hval h1.1]
          exact fun h => hl' (Fin.ext h)
      · symm
        apply hv
        intro ⟨h2, h3⟩
        exact h1 ⟨by omega, by omega⟩
  · rintro ⟨Y, hY, rfl⟩ c hc
    rw [locE_apply]
    split_ifs with h1
    · obtain ⟨l', k, hc', hval⟩ := hdec c h1
      rw [hc', flattenT_apply']
      refine congrFun (hY l' fun h => hc ?_) k
      rw [← letter_iff k.2 hval h1.1]
      exact congrArg Fin.val h
    · rfl

theorem take_sum_mono (bs : List ℕ) {a b : ℕ} (h : a ≤ b) :
    (bs.take a).sum ≤ (bs.take b).sum := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.sum_append]
  omega

theorem inBlock_unique' {bs : List ℕ} {α β c : ℕ} (h1 : inBlock bs α c) (h2 : inBlock bs β c) :
    α = β := by
  unfold inBlock at h1 h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := take_sum_mono bs (show α + 1 ≤ β by omega); omega
  · have := take_sum_mono bs (show β + 1 ≤ α by omega); omega

/-- **Distinct summands meet trivially.** -/
theorem blockSub_disj {n : ℕ} (bs : List ℕ) {α β : ℕ} (hne : α ≠ β) :
    blockSub p n bs α ⊓ blockSub p n bs β = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_inf] at hv
  obtain ⟨hα, hβ⟩ := hv
  simp only [blockSub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply] at hα hβ
  rw [Submodule.mem_bot]
  funext c
  by_contra hc
  exact hne (inBlock_unique' (not_not.1 fun h => hc (hα c h)) (not_not.1 fun h => hc (hβ c h)))

end GroupIso.W4Convert
