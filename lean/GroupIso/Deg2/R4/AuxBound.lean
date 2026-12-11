import GroupIso.Deg2.R4.JointCore

/-!
# The order of the auxiliary image (`transport:joint-core`, `|B| ≤ s! p^{O(d) s}`)

`transport:joint-core` (proof of `transport:joint-core`: "the subgroup of `B` fixing all summand
indices embeds in the product of the `B_a`", `|B| ≤ s! ∏ |B_a|`), with the auxiliary structure
of a call (`AuxOK`, `transport:factors-selected-summands-call`, `quadratic:flow`). The selected summands of the auxiliary
factors are coordinate blocks permuted by the group; the image `B` of the group on the auxiliary
factors permutes the `s` blocks, and an element fixing every block is block diagonal, so it is
determined by its block parts, each in a set of at most `p^{c_stab d}` matrices. Hence
`|B| ≤ s! · p^{c_stab d s}`, and `s ≤ b`.

* `blockSub_inj`, `exists_inBlock`, `eq_of_blockPart`: coordinate blocks.
* `auxImage_card_le`: `|B| ≤ s! · p^{c_stab d s}`.
* `auxCount_le_bnum`: `s ≤ b`.
* `prepared_core_exists`: for a prepared call with `b ≤ b₀`, a classical core of index at most
  `b₀! · p^{(c + c_stab b₀) d}` exists (the content of the sub-step `joint_gens`, without the
  algorithm), given the quasisimplicity of the classical factors.
-/

namespace GroupIso.Deg2.R4

open GroupIso.Deg2.Alg GroupIso.MatrixGroup

/-! ### Coordinate blocks -/

section Blocks

variable {bs : List ℕ}

theorem sum_take_mono {i j : ℕ} (h : i ≤ j) : (bs.take i).sum ≤ (bs.take j).sum :=
  (List.take_sublist_take_left h).sum_le_sum fun _ _ => Nat.zero_le _

/-- Distinct blocks are disjoint. -/
theorem inBlock_unique {α β k : ℕ} (hα : inBlock bs α k) (hβ : inBlock bs β k) : α = β := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := sum_take_mono (bs := bs) (show α + 1 ≤ β by omega)
    unfold inBlock at hα hβ; omega
  · have := sum_take_mono (bs := bs) (show β + 1 ≤ α by omega)
    unfold inBlock at hα hβ; omega

/-- The first coordinate of a nonempty block lies in it. -/
theorem inBlock_start {α : ℕ} (hα : α < bs.length) (hpos : 0 < bs[α]) :
    inBlock bs α (bs.take α).sum := by
  refine ⟨le_rfl, ?_⟩
  rw [List.sum_take_succ _ _ hα]
  omega

theorem sum_take_le_sum (i : ℕ) : (bs.take i).sum ≤ bs.sum :=
  (List.take_sublist i bs).sum_le_sum fun _ _ => Nat.zero_le _

/-- Every coordinate below the total dimension lies in some block. -/
theorem exists_inBlock {k : ℕ} (hk : k < bs.sum) : ∃ α < bs.length, inBlock bs α k := by
  classical
  have hex : ∃ α, k < (bs.take (α + 1)).sum := ⟨bs.length, by
    rw [List.take_of_length_le (by omega)]; exact hk⟩
  let α := Nat.find hex
  have hαk : k < (bs.take (α + 1)).sum := Nat.find_spec hex
  have hmin : ∀ β < α, ¬ k < (bs.take (β + 1)).sum := fun β hβ => Nat.find_min hex hβ
  refine ⟨α, ?_, ?_, hαk⟩
  · by_contra hlen
    have hle : bs.length ≤ α := by omega
    have : α - 1 < α := by
      rcases Nat.eq_zero_or_pos α with h0 | hpos
      · have : bs.length = 0 := by omega
        rw [List.length_eq_zero_iff] at this
        simp [this] at hk
      · omega
    apply hmin (α - 1) this
    rw [List.take_of_length_le (by omega)]; exact hk
  · rcases Nat.eq_zero_or_pos α with h0 | hpos
    · rw [h0]; simp
    · have := hmin (α - 1) (by omega)
      rw [Nat.sub_add_cancel hpos] at this
      omega

variable {p n : ℕ} [Fact p.Prime]

theorem mem_blockSub {α : ℕ} {v : Fin n → ZMod p} :
    v ∈ blockSub p n bs α ↔ ∀ k : Fin n, ¬ inBlock bs α k → v k = 0 := by
  simp [blockSub, Submodule.mem_iInf, LinearMap.mem_ker]

/-- **Distinct nonempty blocks give distinct coordinate subspaces.** -/
theorem blockSub_inj (hsum : bs.sum = n) (hpos : ∀ s ∈ bs, 0 < s) {α β : ℕ}
    (hα : α < bs.length) (h : blockSub p n bs α = blockSub p n bs β) : α = β := by
  have hk : (bs.take α).sum < n := by
    have := sum_take_le_sum (bs := bs) (α + 1)
    have h1 := inBlock_start hα (hpos _ (List.getElem_mem hα))
    unfold inBlock at h1; omega
  set k : Fin n := ⟨(bs.take α).sum, hk⟩
  have hin : inBlock bs α k := inBlock_start hα (hpos _ (List.getElem_mem hα))
  have hmem : (Pi.single k 1 : Fin n → ZMod p) ∈ blockSub p n bs α := by
    rw [mem_blockSub]
    intro l hl
    have : l ≠ k := fun e => hl (e ▸ hin)
    simp [this]
  rw [h, mem_blockSub] at hmem
  by_contra hne
  have := hmem k fun hβ => hne (inBlock_unique hin hβ)
  simp at this

/-- **A matrix preserving every block is determined by its block parts.** -/
theorem eq_of_blockPart (hsum : bs.sum = n) {M M' : Matrix (Fin n) (Fin n) (ZMod p)}
    (hM : ∀ α < bs.length, (blockSub p n bs α).map (Matrix.toLin' M) ≤ blockSub p n bs α)
    (hM' : ∀ α < bs.length, (blockSub p n bs α).map (Matrix.toLin' M') ≤ blockSub p n bs α)
    (h : ∀ α < bs.length, blockPart bs α M = blockPart bs α M') : M = M' := by
  -- an entry outside the diagonal block of its column vanishes
  have hzero : ∀ (N : Matrix (Fin n) (Fin n) (ZMod p)),
      (∀ α < bs.length, (blockSub p n bs α).map (Matrix.toLin' N) ≤ blockSub p n bs α) →
      ∀ α < bs.length, ∀ k l : Fin n, inBlock bs α l → ¬ inBlock bs α k → N k l = 0 := by
    intro N hN α hα k l hl hk
    have hel : (Pi.single l 1 : Fin n → ZMod p) ∈ blockSub p n bs α := by
      rw [mem_blockSub]
      intro j hj
      have : j ≠ l := fun e => hj (e ▸ hl)
      simp [this]
    have := hN α hα (Submodule.mem_map_of_mem hel)
    rw [mem_blockSub] at this
    have := this k hk
    simpa [Matrix.toLin'_apply, Matrix.mulVec_single] using this
  ext k l
  obtain ⟨α, hα, hl⟩ := exists_inBlock (bs := bs) (k := l) (hsum ▸ l.2)
  by_cases hk : inBlock bs α k
  · have := congrFun (congrFun (h α hα) k) l
    simpa [blockPart, hk, hl] using this
  · rw [hzero M hM α hα k l hl hk, hzero M' hM' α hα k l hl hk]

end Blocks

/-! ### The block permutation of a matrix -/

section Tgt

variable (p n : ℕ) (bs : List ℕ)

open Classical in
/-- The block to which a matrix maps the block `α`, when it maps it onto a block. -/
noncomputable def blkTgt (M : Matrix (Fin n) (Fin n) (ZMod p)) (α : Fin bs.length) :
    Fin bs.length :=
  if h : ∃ β : Fin bs.length, (blockSub p n bs α).map (Matrix.toLin' M) = blockSub p n bs β
  then h.choose else α

variable {p n bs} [Fact p.Prime]

theorem blkTgt_eq (hsum : bs.sum = n) (hpos : ∀ s ∈ bs, 0 < s)
    {M : Matrix (Fin n) (Fin n) (ZMod p)} {α β : Fin bs.length}
    (h : (blockSub p n bs α).map (Matrix.toLin' M) = blockSub p n bs β) :
    blkTgt p n bs M α = β := by
  have hex : ∃ β : Fin bs.length, (blockSub p n bs α).map (Matrix.toLin' M) = blockSub p n bs β :=
    ⟨β, h⟩
  unfold blkTgt
  rw [dite_eq_left hex]
  exact Fin.ext (blockSub_inj hsum hpos hex.choose.2 (hex.choose_spec.symm.trans h))

end Tgt

/-! ### The action of the auxiliary image on the selected summands -/

section Card

variable {R : RootPar} {f : CallSt}

/-- The selected summands of the auxiliary factors: an auxiliary factor `i` and a block `α`. -/
abbrev AuxBlk (f : CallSt) : Type :=
  Σ i : {i : Fin (nmod f) // kindOf f i = 1}, Fin (blocksOf f i.1).length

variable (hf : Pre f R) {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
  (hρ : f.1.RepOK (decFp R.p) ρ)
include hf hρ

omit hf hρ in
/-- The auxiliary components of `auxImage h` are the matrices `ρ_i(h)`. -/
theorem auxImage_val (h : f.1.H) (i : {i : Fin (nmod f) // kindOf f i = 1}) :
    ((auxImage f R ρ h i.1 : (Matrix (Fin (f.1.d i.1)) (Fin (f.1.d i.1)) (ZMod R.p))ˣ) :
      Matrix (Fin (f.1.d i.1)) (Fin (f.1.d i.1)) (ZMod R.p)) = ρ i.1 h := by
  show ((if kindOf f i.1 = 1 then (ρ i.1).toHomUnits else 1) h :
    (Matrix (Fin (f.1.d i.1)) (Fin (f.1.d i.1)) (ZMod R.p))ˣ).val = _
  rw [ite_eq_left i.2]
  rfl

omit hf hρ in
theorem auxImage_one (h : f.1.H) (i : Fin (nmod f)) (hi : kindOf f i ≠ 1) :
    auxImage f R ρ h i = 1 := by
  show (if kindOf f i = 1 then (ρ i).toHomUnits else 1) h = 1
  rw [ite_eq_right hi]
  rfl

/-- The block map of an element of the auxiliary image. -/
theorem auxImage_blk (b : (auxImage f R ρ).range) (x : AuxBlk f) :
    ∃ β : Fin (blocksOf f x.1.1).length,
      (blockSub R.p (f.1.d x.1.1) (blocksOf f x.1.1) x.2).map
        (Matrix.toLin' (b.1 x.1.1 : (Matrix (Fin (f.1.d x.1.1)) (Fin (f.1.d x.1.1))
          (ZMod R.p))ˣ).val) =
        blockSub R.p (f.1.d x.1.1) (blocksOf f x.1.1) β := by
  obtain ⟨h, hh⟩ := b.2
  obtain ⟨-, -, hblk⟩ := hf.aux x.1.1 x.1.1.2 x.1.2
  obtain ⟨β, hβ, hmap⟩ := (hblk ρ hρ).1 h x.2 x.2.2
  refine ⟨⟨β, hβ⟩, ?_⟩
  rw [← hh, auxImage_val h x.1]
  exact hmap

omit hf hρ in
/-- The permutation action of the auxiliary image on the selected summands. -/
@[instance_reducible]
noncomputable def auxAct (hf : Pre f R) (hρ : f.1.RepOK (decFp R.p) ρ) :
    MulAction (auxImage f R ρ).range (AuxBlk f) where
  smul b x := ⟨x.1, blkTgt R.p (f.1.d x.1.1) (blocksOf f x.1.1)
    (b.1 x.1.1 : (Matrix (Fin (f.1.d x.1.1)) (Fin (f.1.d x.1.1)) (ZMod R.p))ˣ).val x.2⟩
  one_smul x := by
    obtain ⟨hs, hp, -⟩ := hf.aux x.1.1 x.1.1.2 x.1.2
    have : Fact R.p.Prime := ⟨hf.prime⟩
    show (⟨x.1, _⟩ : AuxBlk f) = x
    congr 1
    refine blkTgt_eq hs hp ?_
    show Submodule.map (Matrix.toLin' (1 : Matrix _ _ (ZMod R.p))) _ = _
    rw [Matrix.toLin'_one, Submodule.map_id]
  mul_smul b₁ b₂ x := by
    obtain ⟨hs, hp, -⟩ := hf.aux x.1.1 x.1.1.2 x.1.2
    have : Fact R.p.Prime := ⟨hf.prime⟩
    obtain ⟨β₂, h₂⟩ := auxImage_blk hf hρ b₂ x
    obtain ⟨β₁, h₁⟩ := auxImage_blk hf hρ b₁ ⟨x.1, β₂⟩
    have e₂ : blkTgt R.p (f.1.d x.1.1) (blocksOf f x.1.1) (b₂.1 x.1.1).val x.2 = β₂ :=
      blkTgt_eq hs hp h₂
    have e₁ : blkTgt R.p (f.1.d x.1.1) (blocksOf f x.1.1) (b₁.1 x.1.1).val β₂ = β₁ :=
      blkTgt_eq hs hp h₁
    have e₁₂ : blkTgt R.p (f.1.d x.1.1) (blocksOf f x.1.1) ((b₁ * b₂).1 x.1.1).val x.2 = β₁ :=
      blkTgt_eq hs hp (by
        show Submodule.map (Matrix.toLin' ((b₁.1 x.1.1).val * (b₂.1 x.1.1).val)) _ = _
        rw [Matrix.toLin'_mul, Submodule.map_comp, h₂]
        exact h₁)
    show (⟨x.1, blkTgt R.p (f.1.d x.1.1) (blocksOf f x.1.1) ((b₁ * b₂).1 x.1.1).val x.2⟩ :
        AuxBlk f) = ⟨x.1, blkTgt R.p (f.1.d x.1.1) (blocksOf f x.1.1) (b₁.1 x.1.1).val
          (blkTgt R.p (f.1.d x.1.1) (blocksOf f x.1.1) (b₂.1 x.1.1).val x.2)⟩
    rw [e₂, e₁, e₁₂]

omit hf hρ in
/-- The permutation representation of the auxiliary image on the selected summands. -/
noncomputable def auxPerm (hf : Pre f R) (hρ : f.1.RepOK (decFp R.p) ρ) :
    (auxImage f R ρ).range →* Equiv.Perm (AuxBlk f) :=
  @MulAction.toPermHom _ _ _ (auxAct hf hρ)

omit hf hρ in
theorem auxPerm_apply (hf : Pre f R) (hρ : f.1.RepOK (decFp R.p) ρ)
    (b : (auxImage f R ρ).range) (x : AuxBlk f) :
    auxPerm hf hρ b x = ⟨x.1, blkTgt R.p (f.1.d x.1.1) (blocksOf f x.1.1)
      (b.1 x.1.1 : (Matrix (Fin (f.1.d x.1.1)) (Fin (f.1.d x.1.1)) (ZMod R.p))ˣ).val x.2⟩ :=
  rfl

/-- **`|B| ≤ s! · p^{c_stab d s}`** (`transport:joint-core`): the auxiliary image permutes the
`s` selected summands, and an element fixing all of them is determined by its block parts, each
in a set of at most `p^{c_stab d}` matrices (`AuxOK`). -/
theorem auxImage_card_le :
    Nat.card (auxImage f R ρ).range ≤
      (Fintype.card (AuxBlk f)).factorial * (R.p ^ (R.cstab * R.d)) ^ Fintype.card (AuxBlk f) := by
  classical
  have : Fact R.p.Prime := ⟨hf.prime⟩
  set B := (auxImage f R ρ).range
  set φ := auxPerm hf hρ with hφ
  -- the stabilizer images of the selected summands
  let S : (x : AuxBlk f) → Set (Matrix (Fin (f.1.d x.1.1)) (Fin (f.1.d x.1.1)) (ZMod R.p)) :=
    fun x => {M | ∃ h : f.1.H,
      (blockSub R.p (f.1.d x.1.1) (blocksOf f x.1.1) x.2).map (Matrix.toLin' (ρ x.1.1 h)) =
        blockSub R.p (f.1.d x.1.1) (blocksOf f x.1.1) x.2 ∧
      M = blockPart (blocksOf f x.1.1) x.2 (ρ x.1.1 h)}
  have hS : ∀ x, Nat.card (S x) ≤ R.p ^ (R.cstab * R.d) := fun x =>
    ((hf.aux x.1.1 x.1.1.2 x.1.2).2.2 ρ hρ).2 x.2 x.2.2
  -- elements of the kernel fix every block
  have hker : ∀ b ∈ φ.ker, ∀ x : AuxBlk f,
      (blockSub R.p (f.1.d x.1.1) (blocksOf f x.1.1) x.2).map
        (Matrix.toLin' (b.1 x.1.1 : (Matrix (Fin (f.1.d x.1.1)) (Fin (f.1.d x.1.1))
          (ZMod R.p))ˣ).val) = blockSub R.p (f.1.d x.1.1) (blocksOf f x.1.1) x.2 := by
    intro b hb x
    obtain ⟨hs, hp, -⟩ := hf.aux x.1.1 x.1.1.2 x.1.2
    have h2 : (⟨x.1, blkTgt R.p (f.1.d x.1.1) (blocksOf f x.1.1) (b.1 x.1.1).val x.2⟩ :
        AuxBlk f) = ⟨x.1, x.2⟩ := by
      have := congrArg (fun σ : Equiv.Perm (AuxBlk f) => σ x) (MonoidHom.mem_ker.1 hb)
      rw [hφ, auxPerm_apply] at this
      exact this
    have heq := eq_of_heq (Sigma.mk.inj_iff.1 h2).2
    obtain ⟨β, hβ⟩ := auxImage_blk hf hρ b x
    rw [hβ, ← blkTgt_eq hs hp hβ, heq]
  -- the block parts of a kernel element
  let F : φ.ker → (x : AuxBlk f) → S x := fun b x =>
    ⟨blockPart (blocksOf f x.1.1) x.2 (b.1.1 x.1.1).val, by
      obtain ⟨h, hh⟩ := b.1.2
      have hv : (b.1.1 x.1.1).val = ρ x.1.1 h := by rw [← hh]; exact auxImage_val h x.1
      refine ⟨h, ?_, by rw [hv]⟩
      rw [← hv]
      exact hker b.1 b.2 x⟩
  have hF : Function.Injective F := by
    intro b b' hbb
    apply Subtype.ext; apply Subtype.ext
    funext i
    obtain ⟨h, hh⟩ := b.1.2
    obtain ⟨h', hh'⟩ := b'.1.2
    by_cases hi : kindOf f i = 1
    · obtain ⟨hs, -, -⟩ := hf.aux i i.2 hi
      apply Units.ext
      refine eq_of_blockPart hs (fun α hα => (hker b.1 b.2 ⟨⟨i, hi⟩, ⟨α, hα⟩⟩).le)
        (fun α hα => (hker b'.1 b'.2 ⟨⟨i, hi⟩, ⟨α, hα⟩⟩).le) (fun α hα => ?_)
      have := congrArg Subtype.val (congrFun hbb ⟨⟨i, hi⟩, ⟨α, hα⟩⟩)
      exact this
    · rw [← hh, ← hh', auxImage_one h i hi, auxImage_one h' i hi]
  have h1 : Nat.card φ.ker ≤ Nat.card ((x : AuxBlk f) → S x) := Nat.card_le_card_of_injective F hF
  have h2 : Nat.card ((x : AuxBlk f) → S x) ≤
      (R.p ^ (R.cstab * R.d)) ^ Fintype.card (AuxBlk f) := by
    rw [Nat.card_pi, ← Finset.card_univ]
    exact Finset.prod_le_pow_card _ _ _ fun x _ => hS x
  have h3 : Nat.card φ.range ≤ (Fintype.card (AuxBlk f)).factorial := by
    rw [← Fintype.card_perm, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_le_card_group _
  rw [← φ.ker.card_mul_index, Subgroup.index_ker, mul_comm]
  exact Nat.mul_le_mul h3 (h1.trans h2)

end Card

/-! ### `s ≤ b` and the classical core -/

section Core

variable {R : RootPar} {f : CallSt}

/-- **`s ≤ b`**: every selected part of an auxiliary module occurs in some position, so the
number of selected summands is at most `b = Σ_j |I_j|` (`transport:the-induced-flag`). -/
theorem auxCount_le_bnum (hf : Pre f R) : Fintype.card (AuxBlk f) ≤ bnum f := by
  classical
  set a : ℕ → ℕ := fun i => (blocksOf f i).length
  set A := (Finset.range (nmod f)).filter (fun i => kindOf f i = 1)
  have hcard : Fintype.card (AuxBlk f) = ∑ i ∈ A, a i := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin (nmod f) => kindOf f i = 1)
      (by simp) (fun i : Fin (nmod f) => a i), Finset.sum_filter, Finset.sum_filter]
    exact Fin.sum_univ_eq_sum_range (fun i => if kindOf f i = 1 then a i else 0) (nmod f)
  rw [hcard, hf.bnum_eq, bDef]
  calc ∑ i ∈ A, a i
      ≤ ∑ i ∈ A, ∑ j ∈ Finset.range R.r, if usedAt f i j then a i else 0 := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hi, hk⟩ := Finset.mem_filter.1 hi
        obtain ⟨j, hj, hu⟩ := hf.book.used i (Finset.mem_range.1 hi) hk
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => if usedAt f i j then a i else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj))
        simp [hu]
    _ = ∑ j ∈ Finset.range R.r, ∑ i ∈ A, if usedAt f i j then a i else 0 := Finset.sum_comm
    _ = ∑ j ∈ Finset.range R.r, ∑ i ∈ (Finset.range (nmod f)).filter
          (fun i => kindOf f i = 1 ∧ usedAt f i j), a i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hk : kindOf f i = 1 <;> by_cases hu : usedAt f i j <;> simp [hk, hu]
    _ ≤ _ := Finset.sum_le_sum fun j _ => Nat.le_add_right _ _

/-- **The classical core of a prepared call** (`transport:joint-core`, proof of `transport:joint-core`): for a prepared call with `b ≤ b₀`, the preimage `S` of `D × 1` is a classical
core (it acts trivially on the auxiliary modules and has image `D` on the active factors) of
index at most `b₀! · p^{(c + c_stab b₀) d}` in `H`. This is the mathematical content of the
sub-step `joint_gens`, which computes generators of such a subgroup; the hypothesis `hq` is the
quasisimplicity of the stable classical factors
(`Cited.kleidmanLiebeck90_classical_quasisimple`). -/
theorem prepared_core_exists
    (hq : ∀ F : ClassicalFactor, F.Valid → F.Stable → IsQuasisimple F.group)
    {cst b0 : ℕ} (hf : Pre f R) (hp : Prepared f R cst) (hb : bnum f ≤ b0)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))
    (hρ : f.1.RepOK (decFp R.p) ρ) :
    ∃ S : Subgroup f.1.H, (∀ h ∈ S, auxImage f R ρ h = 1) ∧
      (∃ (cp : CentralProductPres) (π : cp.Cover →* ActTgt R f),
        cp.Valid R.p ∧ (∀ F ∈ cp.factors, F.Stable) ∧ π.range = S.map (actImage f R ρ) ∧
        NatAct R f cp π) ∧
      S.index ≤ b0.factorial * R.p ^ ((cst + R.cstab * b0) * R.d) := by
  obtain ⟨S, haux, hcore, hidx⟩ := prepared_joint_core hq hf hp ρ hρ
  refine ⟨S, haux, hcore, hidx.trans ?_⟩
  have hs := (auxCount_le_bnum hf).trans hb
  have hp1 : 1 ≤ R.p := hf.prime.one_lt.le
  have hB := auxImage_card_le hf hρ
  have h1 : (Fintype.card (AuxBlk f)).factorial ≤ b0.factorial := Nat.factorial_le hs
  have h2 : (R.p ^ (R.cstab * R.d)) ^ Fintype.card (AuxBlk f) ≤
      (R.p ^ (R.cstab * R.d)) ^ b0 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ hp1) hs
  calc R.p ^ (cst * R.d) * Nat.card (auxImage f R ρ).range
      ≤ R.p ^ (cst * R.d) * (b0.factorial * (R.p ^ (R.cstab * R.d)) ^ b0) :=
        Nat.mul_le_mul_left _ (hB.trans (Nat.mul_le_mul h1 h2))
    _ = b0.factorial * R.p ^ ((cst + R.cstab * b0) * R.d) := by
        rw [← pow_mul, ← mul_assoc, mul_comm (R.p ^ (cst * R.d)), mul_assoc, ← pow_add]
        congr 2
        ring

end Core

end GroupIso.Deg2.R4
