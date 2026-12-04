import GroupIso.MatrixGroup.LC.Defs

/-!
# `thm:large-component`, item 3: the permutation action on the blocks

Elementary facts about the block decomposition of `thm:group-1` (`sec:matrix-group`) used in the
proof of item 3 of `thm:large-component` ("`P_i/N_i` is a quotient of a
subgroup of `G/N_blk ≤ Sym(t)`", and "`t ≤ d`"). All proved, with no cited axiom.

* `blockSet`: the finite set of the blocks `U_s`, `s < t`. An element of `H` maps each block to
  a block of the same layer (`exists_U_map`), so `H` acts on `blockSet` (`blockPerm`), and an
  element acting trivially lies in `N_blk` (`mem_nblk_of_blockPerm`).
* `nblk_conj`: `N_blk` is normalised by `H`.
* `card_blockSet_le`: there are at most `d` blocks (`t ≤ d`): a direct sum decomposition of
  `V_{i+1}/V_i` into `k` nonzero summands has `k ≤ dim V_{i+1} - dim V_i` (`finrank_add_le_of_decomp`),
  and the flag runs from `0` to `F_p^d`.
-/

namespace GroupIso.MatrixGroup.LCSel

open Module GroupIso.MatrixGroup

/-! ### Direct sum decompositions -/

/-- A decomposition of `U/L` into `k` nonzero summands has `dim L + k ≤ dim U`: the partial sums
`L ⊔ Y_0 ⊔ ⋯ ⊔ Y_{j-1}` increase strictly. -/
theorem finrank_add_le_of_decomp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {k : ℕ} {L U : Submodule K V} {Y : Fin k → Submodule K V}
    (h : IsDecompRel L U Y) : finrank K L + k ≤ finrank K U := by
  obtain ⟨hY, hsup, hind⟩ := h
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Submodule K V, ∀ j, P j = L ⊔ ⨆ (b : Fin k) (_ : b.1 < j), Y b :=
    ⟨_, fun _ => rfl⟩
  have hP0 : P 0 = L := by
    rw [hP]
    have : (⨆ (b : Fin k) (_ : b.1 < 0), Y b) = ⊥ :=
      iSup_eq_bot.2 fun b => iSup_eq_bot.2 fun hb => absurd hb (Nat.not_lt_zero _)
    rw [this, sup_bot_eq]
  have hstep : ∀ j (hj : j < k), P j < P (j + 1) := by
    intro j hj
    have hle : P j ≤ P (j + 1) := by
      rw [hP, hP]
      apply sup_le_sup_left
      apply iSup₂_le
      intro b hb
      exact le_iSup₂_of_le (f := fun (b : Fin k) (_ : b.1 < j + 1) => Y b) b
        (Nat.lt_succ_of_lt hb) le_rfl
    refine lt_of_le_of_ne hle fun heq => ?_
    have hYj : Y ⟨j, hj⟩ ≤ P (j + 1) := by
      rw [hP]
      exact le_sup_of_le_right (le_iSup₂_of_le (f := fun (b : Fin k) (_ : b.1 < j + 1) => Y b)
        ⟨j, hj⟩ (Nat.lt_succ_self j) le_rfl)
    rw [← heq] at hYj
    have hPj : P j ≤ L ⊔ ⨆ (b : Fin k) (_ : b ≠ ⟨j, hj⟩), Y b := by
      rw [hP]
      apply sup_le_sup_left
      apply iSup₂_le
      intro b hb
      exact le_iSup₂_of_le (f := fun (b : Fin k) (_ : b ≠ ⟨j, hj⟩) => Y b) b
        (fun hbe => by rw [hbe] at hb; exact lt_irrefl _ hb) le_rfl
    have := hind ⟨j, hj⟩
    rw [inf_eq_left.2 (hYj.trans hPj)] at this
    exact (hY ⟨j, hj⟩).1.ne' this
  have hrank : ∀ j ≤ k, finrank K L + j ≤ finrank K (P j) := by
    intro j
    induction j with
    | zero => intro _; rw [hP0]; omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := Submodule.finrank_lt_finrank_of_lt (hstep j (by omega))
      omega
  have hPU : P k ≤ U := by
    rw [hP, ← hsup]
    apply sup_le_sup_left
    apply iSup₂_le
    intro b _
    exact le_iSup Y b
  exact (hrank k le_rfl).trans (Submodule.finrank_mono hPU)

section Blocks

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- **There are at most `d` blocks** (`t ≤ d`, used at `thm:large-component`: "since `t ≤ d`"). -/
theorem t_le_d (hS : FlagOut.Spec p d o H) : FlagOut.t o ≤ d := by
  set r : ℕ → ℕ := fun i => finrank (ZMod p) (FlagOut.flag p d o i) with hr
  have hlayer : ∀ i < FlagOut.len o, r i + FlagOut.nblocks o i ≤ r (i + 1) := fun i hi =>
    finrank_add_le_of_decomp (hS.decomp i hi)
  have hsum : ∀ n ≤ FlagOut.len o, ((List.range n).map (FlagOut.nblocks o)).sum + r 0 ≤ r n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hlayer n (by omega)
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
  have ht : FlagOut.t o = ((List.range (FlagOut.len o)).map (FlagOut.nblocks o)).sum := by
    unfold FlagOut.t FlagOut.blockIdx
    rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro i _
    simp [FlagOut.nblocks]
  have h0 : r 0 = 0 := by simp [hr, hS.isFlag.zero]
  have hlen : r (FlagOut.len o) = d := by
    show finrank (ZMod p) (FlagOut.flag p d o (FlagOut.len o)) = d
    rw [hS.isFlag.top, finrank_top, Module.finrank_fin_fun]
  have := hsum (FlagOut.len o) le_rfl
  omega

/-- Every pair `(i, b)` with `i < ℓ` and `b` a block of layer `i` is a block index. -/
theorem exists_blockIdx {i b : ℕ} (hi : i < FlagOut.len o) (hb : b < FlagOut.nblocks o i) :
    ∃ s < FlagOut.t o, (FlagOut.blockIdx o).getD s (0, 0) = (i, b) := by
  have hmem : (i, b) ∈ FlagOut.blockIdx o := by
    unfold FlagOut.blockIdx
    rw [List.mem_flatMap]
    exact ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩⟩
  obtain ⟨s, hs, hsb⟩ := List.mem_iff_getElem.1 hmem
  exact ⟨s, hs, by rw [List.getD_eq_getElem _ _ hs, hsb]⟩

/-- **An element of `H` maps each block onto a block** (`thm:group-1`, item 2: the blocks of each
layer are permuted by `H`). -/
theorem exists_U_map (hS : FlagOut.Spec p d o H) {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H)
    {s : ℕ} (hs : s < FlagOut.t o) :
    ∃ s' < FlagOut.t o, (FlagOut.U p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) =
      FlagOut.U p d o s' := by
  obtain ⟨hi, ha⟩ := blockIdx_getD o s hs
  set q := (FlagOut.blockIdx o).getD s (0, 0) with hq
  obtain ⟨b, hb⟩ := hS.permuted q.1 hi h hh ⟨q.2, ha⟩
  obtain ⟨s', hs', hs'b⟩ := exists_blockIdx (o := o) hi b.2
  refine ⟨s', hs', ?_⟩
  have hU : FlagOut.U p d o s' = FlagOut.block p d o q.1 b := by
    unfold FlagOut.U; rw [hs'b]
  have hb' : (FlagOut.block p d o q.1 q.2).map (h : Vec p d →ₗ[ZMod p] Vec p d) =
      FlagOut.block p d o q.1 b := hb
  rw [hU, ← hb']
  rfl

/-- The finite set of the blocks `U_s`, `s < t`. -/
noncomputable def blockSet (p d : ℕ) (o : FlagOut) : Finset (Submodule (ZMod p) (Vec p d)) := by
  classical
  exact (Finset.range (FlagOut.t o)).image (FlagOut.U p d o)

theorem mem_blockSet {X : Submodule (ZMod p) (Vec p d)} :
    X ∈ blockSet p d o ↔ ∃ s < FlagOut.t o, FlagOut.U p d o s = X := by
  unfold blockSet
  simp [Finset.mem_image]

theorem card_blockSet_le (hS : FlagOut.Spec p d o H) : (blockSet p d o).card ≤ d := by
  unfold blockSet
  exact (Finset.card_image_le.trans (Finset.card_range _).le).trans (t_le_d hS)

theorem map_mem_blockSet (hS : FlagOut.Spec p d o H) (h : H) (X : blockSet p d o) :
    X.1.map ((h : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) ∈ blockSet p d o := by
  obtain ⟨s, hs, hsX⟩ := mem_blockSet.1 X.2
  obtain ⟨s', hs', hs'X⟩ := exists_U_map hS h.2 hs
  rw [← hsX, hs'X]
  exact mem_blockSet.2 ⟨s', hs', rfl⟩

/-- The action of `H` on the set of blocks. -/
@[instance_reducible]
noncomputable def blockAction (hS : FlagOut.Spec p d o H) : MulAction H (blockSet p d o) where
  smul h X := ⟨X.1.map ((h : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d),
    map_mem_blockSet hS h X⟩
  one_smul X := Subtype.ext (map_one_eq X.1)
  mul_smul g h X := Subtype.ext (map_mul_eq (g : GLin (ZMod p) (Vec p d)) h X.1)

/-- **The permutation action of `H` on the blocks** (`matrix:step-2-large-local-components-diagonal-links`: `G` permutes
`W_1, …, W_t`). -/
noncomputable def blockPerm (hS : FlagOut.Spec p d o H) : H →* Equiv.Perm (blockSet p d o) :=
  @MulAction.toPermHom H (blockSet p d o) _ (blockAction hS)

theorem blockPerm_apply (hS : FlagOut.Spec p d o H) (h : H) (X : blockSet p d o) :
    (blockPerm hS h X).1 = X.1.map ((h : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) :=
  rfl

/-- **The kernel of the action on the blocks lies in `N_blk`.** -/
theorem mem_nblk_of_blockPerm (hS : FlagOut.Spec p d o H) {h : H} (h1 : blockPerm hS h = 1) :
    (h : GLin (ZMod p) (Vec p d)) ∈ nblk p d H o := by
  unfold nblk
  rw [Subgroup.mem_iInf]
  intro s
  refine ⟨h.2, ?_⟩
  have hX : FlagOut.U p d o s ∈ blockSet p d o := mem_blockSet.2 ⟨s, s.2, rfl⟩
  have := congrArg Subtype.val (Equiv.ext_iff.1 h1 ⟨_, hX⟩)
  rw [blockPerm_apply] at this
  exact this

/-- `N_blk` lies in every block stabiliser. -/
theorem nblk_le_stab {s : ℕ} (hs : s < FlagOut.t o) :
    nblk p d H o ≤ stabSub H (FlagOut.U p d o s) :=
  iInf_le (fun s : Fin (FlagOut.t o) => stabSub H (FlagOut.U p d o s)) ⟨s, hs⟩

/-- **`N_blk ⊴ H`**: it is the kernel of the action on the blocks. -/
theorem nblk_conj (hS : FlagOut.Spec p d o H) (ht : 0 < FlagOut.t o)
    {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H) {n : GLin (ZMod p) (Vec p d)}
    (hn : n ∈ nblk p d H o) : h * n * h⁻¹ ∈ nblk p d H o := by
  have hnH : n ∈ H := (nblk_le_stab ht hn).1
  unfold nblk
  rw [Subgroup.mem_iInf]
  intro s
  refine ⟨H.mul_mem (H.mul_mem hh hnH) (H.inv_mem hh), ?_⟩
  obtain ⟨s', hs', hs'U⟩ := exists_U_map hS (H.inv_mem hh) s.2
  have hn' := (nblk_le_stab hs' hn).2
  have hback : (FlagOut.U p d o s').map (h : Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.U p d o s := by
    rw [← hs'U, ← map_mul_eq, mul_inv_cancel, map_one_eq]
  rw [map_mul_eq, map_mul_eq, hs'U, hn', hback]

end Blocks

end GroupIso.MatrixGroup.LCSel
