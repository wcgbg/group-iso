import GroupIso.Deg2.Alg3.StabLabels

/-!
# The set stabilizer of step R3(b): coordinate blocks

`transport:factors-selected-summands-call` (the summands `R_{ν,α}` of an auxiliary module, permuted by `H`) and
`rewrite:step-evaluate`. Facts about the coordinate blocks of a module with block dimensions `bs` (all
positive):

* `inBlock_unique`, `inBlock_first`: the blocks partition the coordinates, and the block `α`
  contains its first coordinate `(bs.take α).sum`;
* `inBlock_blkL`, `mem_blkL`: the list `blkL bs` gives the block of each coordinate;
* `blockSub_inj`: distinct blocks give distinct coordinate subspaces;
* `imgBlk_eq`: if a matrix `M` (invertible) maps the block `α` onto the block `β`, then
  `imgBlk` computes `β` from the entries of `M`.
-/

namespace GroupIso.Deg2.Alg3.Stab

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA

/-! ### Blocks of coordinates -/

theorem sum_take_mono (bs : List ℕ) {a b : ℕ} (h : a ≤ b) : (bs.take a).sum ≤ (bs.take b).sum := by
  induction bs generalizing a b with
  | nil => simp
  | cons s bs ih =>
    rcases a with _ | a
    · simp
    · rcases b with _ | b
      · omega
      · simp only [List.take_succ_cons, List.sum_cons]
        exact Nat.add_le_add_left (ih (by omega)) _

theorem sum_take_le (bs : List ℕ) (a : ℕ) : (bs.take a).sum ≤ bs.sum := by
  have := sum_take_mono bs (Nat.le_refl a) |>.trans (sum_take_mono bs (le_max_left a bs.length))
  rwa [List.take_of_length_le (le_max_right a bs.length)] at this

theorem inBlock_unique {bs : List ℕ} {α β k : ℕ} (hα : inBlock bs α k) (hβ : inBlock bs β k) :
    α = β := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := sum_take_mono bs (show α + 1 ≤ β by omega)
    unfold inBlock at hα hβ; omega
  · have := sum_take_mono bs (show β + 1 ≤ α by omega)
    unfold inBlock at hα hβ; omega

theorem inBlock_first {bs : List ℕ} {α : ℕ} (hα : α < bs.length) (hpos : 0 < bs[α]) :
    inBlock bs α (bs.take α).sum := by
  refine ⟨le_rfl, ?_⟩
  rw [List.sum_take_succ _ _ hα]
  omega

theorem lt_of_inBlock {bs : List ℕ} {α k : ℕ} (h : inBlock bs α k) : k < bs.sum :=
  h.2.trans_le (sum_take_le bs _)

theorem blkL_cons (s : ℕ) (bs : List ℕ) :
    blkL (s :: bs) = List.replicate s 0 ++ (blkL bs).map (· + 1) := by
  unfold blkL
  rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.map_flatMap,
    List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun β _ => ?_
  simp [List.map_replicate]

theorem length_blkL (bs : List ℕ) : (blkL bs).length = bs.sum := by
  induction bs with
  | nil => rfl
  | cons s bs ih => simp [blkL_cons, ih]

theorem inBlock_blkL (bs : List ℕ) {k : ℕ} (hk : k < bs.sum) :
    inBlock bs ((blkL bs).getD k 0) k := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons s bs ih =>
    rw [blkL_cons]
    by_cases hks : k < s
    · rw [List.getD_append _ _ _ _ (by simpa using hks), List.getD_eq_getElem _ _ (by simpa using hks),
        List.getElem_replicate]
      refine ⟨by simp, ?_⟩
      simpa using hks
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate]
      have hk' : k - s < bs.sum := by simp at hk; omega
      have := ih hk'
      rw [List.getD_eq_getElem _ _ (by simpa [length_blkL] using hk'), List.getElem_map,
        ← List.getD_eq_getElem _ 0]
      obtain ⟨h1, h2⟩ := this
      refine ⟨?_, ?_⟩
      · simp only [List.take_succ_cons, List.sum_cons]; omega
      · simp only [List.take_succ_cons, List.sum_cons]; omega

theorem mem_blkL {bs : List ℕ} {α : ℕ} (hα : α < bs.length) (hpos : 0 < bs.getD α 0) :
    α ∈ blkL bs := by
  unfold blkL
  rw [List.mem_flatMap]
  exact ⟨α, List.mem_range.2 hα, List.mem_replicate.2 ⟨hpos.ne', rfl⟩⟩

theorem firstIdx_spec {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    firstIdx l a < l.length ∧ l.getD (firstIdx l a) 0 = a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  set F := (List.range l.length).filter fun k => l.getD k 0 == l[i]
  have hmem : i ∈ F := by simp [F, hi]
  obtain ⟨b, t, ht⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  have hb : b ∈ F := by rw [ht]; exact List.mem_cons_self ..
  have he : firstIdx l l[i] = b := by
    unfold firstIdx; rw [show (List.range l.length).filter (fun k => l.getD k 0 == l[i]) = F from rfl,
      ht]; rfl
  rw [he]
  simp only [F, List.mem_filter, List.mem_range, beq_iff_eq] at hb
  exact hb

/-! ### Coordinate subspaces of blocks -/

variable {p n : ℕ}

theorem mem_blockSub {bs : List ℕ} {α : ℕ} {v : Fin n → ZMod p} :
    v ∈ blockSub p n bs α ↔ ∀ k : Fin n, ¬ inBlock bs α k → v k = 0 := by
  simp [blockSub]

theorem single_mem_blockSub {bs : List ℕ} {α : ℕ} {k : Fin n} (hk : inBlock bs α k) :
    (Pi.single k 1 : Fin n → ZMod p) ∈ blockSub p n bs α := by
  rw [mem_blockSub]
  intro k' hk'
  have : k' ≠ k := fun h => hk' (h ▸ hk)
  simp [this]

theorem inBlock_of_mem {bs : List ℕ} {α : ℕ} {v : Fin n → ZMod p} (hv : v ∈ blockSub p n bs α)
    {k : Fin n} (hk : v k ≠ 0) : inBlock bs α k := by
  by_contra h
  exact hk ((mem_blockSub.1 hv) k h)

/-- Distinct blocks give distinct coordinate subspaces. -/
theorem blockSub_inj [Fact p.Prime] {bs : List ℕ} (hsum : bs.sum = n) (hpos : ∀ s ∈ bs, 0 < s)
    {α β : ℕ} (hα : α < bs.length) (h : blockSub p n bs α = blockSub p n bs β) : α = β := by
  have h1 := inBlock_first hα (hpos _ (List.getElem_mem hα))
  have hk : (bs.take α).sum < n := hsum ▸ lt_of_inBlock h1
  have hmem := single_mem_blockSub (p := p) (k := ⟨_, hk⟩) h1
  rw [h] at hmem
  have := inBlock_of_mem hmem (k := ⟨_, hk⟩) (by simp)
  exact inBlock_unique h1 this

theorem headD_mem_filter {l : List ℕ} {P : ℕ → Bool} {a : ℕ} (ha : a ∈ l.filter P) :
    (l.filter P).headD 0 ∈ l.filter P := by
  obtain ⟨b, t, ht⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ha)
  rw [ht]; exact List.mem_cons_self ..

/-- **The image block, read from the matrix** (`transport:factors-selected-summands-call`): if the invertible matrix of
`M` maps the coordinate block `α` onto the block `β`, then `imgBlk` returns `β`: the first
coordinate of `α` goes to a nonzero vector of the block `β`, so its first nonzero entry lies in
`β`. -/
theorem imgBlk_eq [Fact p.Prime] {bs : List ℕ} (hsum : bs.sum = n) (hpos : ∀ s ∈ bs, 0 < s)
    {M : FMat} {B : Matrix (Fin n) (Fin n) (ZMod p)} (hB : B * decMat (decFp p) n n M = 1)
    {α β : ℕ} (hα : α < bs.length)
    (hmap : (blockSub p n bs α).map (Matrix.toLin' (decMat (decFp p) n n M)) = blockSub p n bs β) :
    imgBlk p n M bs α = β := by
  set A := decMat (decFp p) n n M
  have hαmem : α ∈ blkL bs :=
    mem_blkL hα (by rw [List.getD_eq_getElem _ _ hα]; exact hpos _ (List.getElem_mem hα))
  obtain ⟨hk0, hk0v⟩ := firstIdx_spec hαmem
  set k0 := firstIdx (blkL bs) α
  rw [length_blkL] at hk0
  have hin0 : inBlock bs α k0 := by have := inBlock_blkL bs hk0; rwa [hk0v] at this
  set e : Fin n → ZMod p := Pi.single ⟨k0, hsum ▸ hk0⟩ 1
  have he : e ∈ blockSub p n bs α := single_mem_blockSub hin0
  have hv : A.mulVec e ∈ blockSub p n bs β := by
    rw [← hmap]; exact Submodule.mem_map_of_mem (f := Matrix.toLin' A) he
  have hne : A.mulVec e ≠ 0 := by
    intro h0
    have : B.mulVec (A.mulVec e) = e := by rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at this
    have h1 := congrFun this ⟨k0, hsum ▸ hk0⟩
    simp [e] at h1
  obtain ⟨k, hk⟩ : ∃ k, A.mulVec e k ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hcol : ∀ k, A.mulVec e k = (elt M k k0 : ZMod p) := fun k => by
    simp only [e, Matrix.mulVec_single_one, Matrix.col_apply, A, decMat, decFp_eq_elt]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hnz : ∀ k : Fin n, A.mulVec e k ≠ 0 ↔ 0 < md p (elt M k k0) := fun k => by
    rw [hcol, md_eq, Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    omega
  set F := (List.range n).filter fun k => 0 < md p (elt M k k0)
  have hkF : (k : ℕ) ∈ F := by
    simp only [F, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨k.2, (hnz k).1 hk⟩
  have hr := headD_mem_filter hkF
  have hrow : rowOf p n M k0 = F.headD 0 := rfl
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hr
  set kr := F.headD 0
  have hinr : inBlock bs β kr := by
    have := inBlock_of_mem hv (k := ⟨kr, hr.1⟩) ((hnz ⟨kr, hr.1⟩).2 hr.2)
    exact this
  have hinr' := inBlock_blkL bs (k := kr) (by rw [hsum]; exact hr.1)
  unfold imgBlk
  rw [hrow]
  exact inBlock_unique hinr' hinr

end GroupIso.Deg2.Alg3.Stab
