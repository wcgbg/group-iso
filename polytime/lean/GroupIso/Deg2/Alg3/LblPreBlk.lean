import GroupIso.Deg2.Alg3.LblPreValid

/-!
# Blocks of a compressed module

`transport:factors-selected-summands-call` (the summands `R_{ν,α}` of an auxiliary module, permuted by the group, with
stabilizer images of order at most `p^{c d}`, `quadratic:flow`) and `rewrite:step-evaluate` (a selection of
summands is again such a module). For a module with coordinate blocks `bs` and a duplicate-free
list `sb` of selected blocks, the selected coordinates `lpL bs sb` list the blocks of `sb` in
order, and the compressed module has the blocks `lpBs bs sb`. If the group permutes the selected
blocks, it permutes the blocks of the compressed module (`lp_map_eq`), and the stabilizer images of
a compressed block inject into those of the old block (`lp_stab_card`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.GroupIsoSec.CohomAlg Matrix

/-- The coordinates of the selected blocks `sb`, in order. -/
def lpL (bs sb : List ℕ) : List ℕ :=
  sb.flatMap fun α => (List.range (bs.getD α 0)).map (· + (bs.take α).sum)

/-- The blocks of the compressed module. -/
def lpBs (bs sb : List ℕ) : List ℕ := sb.map fun α => bs.getD α 0

section Lists

theorem lpL_length (bs sb : List ℕ) : (lpL bs sb).length = (lpBs bs sb).sum := by
  rw [lpL, List.length_flatMap, lpBs]
  simp

/-- A coordinate of the block `α'` of the compressed module is the corresponding coordinate of
the old block `sb[α']`. -/
theorem lpL_fwd (bs : List ℕ) : ∀ (sb : List ℕ) (a' α' : ℕ), inBlock (lpBs bs sb) α' a' →
    ∃ h : α' < sb.length, (lpL bs sb).getD a' 0 =
      (bs.take sb[α']).sum + (a' - ((lpBs bs sb).take α').sum) := by
  intro sb
  induction sb with
  | nil => intro a' α' h; exact absurd (lt_length_of_inBlock h) (by simp [lpBs])
  | cons α0 sb ih =>
    intro a' α' h
    have hL : lpL bs (α0 :: sb) =
        (List.range (bs.getD α0 0)).map (· + (bs.take α0).sum) ++ lpL bs sb := by
      simp [lpL]
    have hB : lpBs bs (α0 :: sb) = bs.getD α0 0 :: lpBs bs sb := rfl
    rw [hB] at h ⊢
    rcases α' with _ | α''
    · obtain ⟨-, h2⟩ := h
      simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at h2
      refine ⟨by simp, ?_⟩
      rw [hL, List.getD_append _ _ _ _ (by rw [List.length_map, List.length_range]; omega),
        List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega),
        List.getElem_map, List.getElem_range]
      simp [Nat.add_comm]
    · obtain ⟨h1, h2⟩ := h
      simp only [List.take_succ_cons, List.sum_cons] at h1 h2
      have h' : inBlock (lpBs bs sb) α'' (a' - bs.getD α0 0) := ⟨by omega, by omega⟩
      obtain ⟨hα, he⟩ := ih _ _ h'
      refine ⟨by simp; omega, ?_⟩
      rw [hL, List.getD_append_right _ _ _ _ (by rw [List.length_map, List.length_range]; omega)]
      simp only [List.length_map, List.length_range, List.getElem_cons_succ, List.take_succ_cons,
        List.sum_cons]
      rw [he]
      omega

theorem inBlock_add {bs : List ℕ} {β x : ℕ} (hβ : β < bs.length) (hx : x < bs.getD β 0) :
    inBlock bs β ((bs.take β).sum + x) := by
  refine ⟨by omega, ?_⟩
  rw [List.sum_take_succ _ _ hβ, ← List.getD_eq_getElem _ 0 hβ]
  omega

/-- **A compressed coordinate lies in the corresponding old block.** -/
theorem lpL_mem_old {bs sb : List ℕ} (hsb : ∀ α ∈ sb, α < bs.length) {a' α' : ℕ}
    (h : inBlock (lpBs bs sb) α' a') :
    ∃ hα : α' < sb.length, inBlock bs sb[α'] ((lpL bs sb).getD a' 0) := by
  obtain ⟨hα, he⟩ := lpL_fwd bs sb a' α' h
  refine ⟨hα, ?_⟩
  rw [he]
  have hβ := hsb _ (List.getElem_mem hα)
  have h2 := h.2
  have hα2 : α' < (lpBs bs sb).length := by simpa [lpBs] using hα
  rw [List.sum_take_succ _ _ hα2] at h2
  have : (lpBs bs sb)[α'] = bs.getD sb[α'] 0 := by simp [lpBs]
  refine inBlock_add hβ ?_
  have := h.1
  omega

/-- Every coordinate of the compressed module lies in a block. -/
theorem lp_some_block {bs sb : List ℕ} {a' : ℕ} (h : a' < (lpL bs sb).length) :
    ∃ α', inBlock (lpBs bs sb) α' a' :=
  ⟨_, Stab.inBlock_blkL _ (by rwa [← lpL_length])⟩

theorem lpL_lt {bs sb : List ℕ} (hsb : ∀ α ∈ sb, α < bs.length) {a' : ℕ}
    (h : a' < (lpL bs sb).length) : (lpL bs sb).getD a' 0 < bs.sum := by
  obtain ⟨α', hα'⟩ := lp_some_block h
  obtain ⟨hα, hin⟩ := lpL_mem_old hsb hα'
  exact Stab.lt_of_inBlock hin

/-- **A compressed coordinate in the old block `sb[α']` lies in the block `α'`.** -/
theorem lp_back {bs sb : List ℕ} (hsb : ∀ α ∈ sb, α < bs.length) (hnd : sb.Nodup) {a' γ : ℕ}
    (ha : a' < (lpL bs sb).length) (hγ : γ < sb.length)
    (hin : inBlock bs sb[γ] ((lpL bs sb).getD a' 0)) : inBlock (lpBs bs sb) γ a' := by
  obtain ⟨γ', hγ'⟩ := lp_some_block ha
  obtain ⟨hγ'l, hin'⟩ := lpL_mem_old hsb hγ'
  have := Stab.inBlock_unique hin' hin
  rwa [← (List.Nodup.getElem_inj_iff hnd).1 this]

theorem lpBs_pos {bs sb : List ℕ} (hpos : ∀ s ∈ bs, 0 < s) (hsb : ∀ α ∈ sb, α < bs.length) :
    ∀ s ∈ lpBs bs sb, 0 < s := by
  intro s hs
  obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hs
  exact hpos _ (getD_mem_of_lt (hsb α hα) 0)

/-- All the blocks of a module, compressed, are the module. -/
theorem lpL_range (bs : List ℕ) : lpL bs (List.range bs.length) = List.range bs.sum := by
  induction bs with
  | nil => rfl
  | cons s bs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.sum_cons, List.range_add]
    simp only [lpL, List.flatMap_cons, List.flatMap_map] at ih ⊢
    congr 1
    · simp
    · rw [← ih, List.map_flatMap]
      refine List.flatMap_congr fun α _ => ?_
      simp only [List.getD_cons_succ, List.take_succ_cons, List.sum_cons, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply]
      omega

theorem lpBs_range (bs : List ℕ) : lpBs bs (List.range bs.length) = bs := by
  refine List.ext_getElem (by simp [lpBs]) fun n h1 h2 => ?_
  simp [lpBs, List.getElem?_eq_getElem h2]

end Lists

section Matrices

variable {p : ℕ} [Fact p.Prime] {n m : ℕ} {bs sb : List ℕ}

/-- **A compressed matrix maps the block `α'` into the block `γ'`** when the old matrix maps the
old block `sb[α']` onto the old block `sb[γ']`. -/
theorem lp_map_sub (hn : bs.sum = n) (hsb : ∀ α ∈ sb, α < bs.length) (hnd : sb.Nodup)
    (hm : m = (lpL bs sb).length)
    {M : Matrix (Fin n) (Fin n) (ZMod p)} {C : Matrix (Fin m) (Fin m) (ZMod p)}
    (hC : ∀ a b : Fin m, C a b = mv M ((lpL bs sb).getD a 0) ((lpL bs sb).getD b 0))
    {α' γ' : ℕ} (hγ' : γ' < sb.length)
    (hmap : ∀ h : α' < sb.length, (blockSub p n bs sb[α']).map (Matrix.toLin' M) =
      blockSub p n bs sb[γ']) :
    (blockSub p m (lpBs bs sb) α').map (Matrix.toLin' C) ≤ blockSub p m (lpBs bs sb) γ' := by
  rintro _ ⟨v, hv, rfl⟩
  rw [Stab.mem_blockSub]
  intro b' hb'
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun a' _ => ?_
  by_cases hva : v a' = 0
  · rw [hva, mul_zero]
  have hin : inBlock (lpBs bs sb) α' a' := Stab.inBlock_of_mem hv hva
  obtain ⟨hα, hinold⟩ := lpL_mem_old hsb hin
  by_contra hne
  have hC' : C b' a' ≠ 0 := left_ne_zero_of_mul hne
  have hb'l : (b' : ℕ) < (lpL bs sb).length := hm ▸ b'.2
  have ha'l : (a' : ℕ) < (lpL bs sb).length := hm ▸ a'.2
  have hbn : (lpL bs sb).getD b' 0 < n := hn ▸ lpL_lt hsb hb'l
  have han : (lpL bs sb).getD a' 0 < n := hn ▸ lpL_lt hsb ha'l
  have hM : M ⟨_, hbn⟩ ⟨_, han⟩ ≠ 0 := by
    rw [hC, mv, dite_eq_left ⟨hbn, han⟩] at hC'; exact hC'
  have hinb := entry_of_map (hmap hα) (k := ⟨_, hbn⟩) (l := ⟨_, han⟩) hinold hM
  exact hb' (lp_back hsb hnd hb'l hγ' hinb)

/-- **A compressed matrix maps the block `α'` onto the block `γ'`**, for compressions of
mutually inverse matrices. -/
theorem lp_map_eq (hn : bs.sum = n) (hsb : ∀ α ∈ sb, α < bs.length) (hnd : sb.Nodup)
    (hm : m = (lpL bs sb).length)
    {M M' : Matrix (Fin n) (Fin n) (ZMod p)} {C C' : Matrix (Fin m) (Fin m) (ZMod p)}
    (hC : ∀ a b : Fin m, C a b = mv M ((lpL bs sb).getD a 0) ((lpL bs sb).getD b 0))
    (hC' : ∀ a b : Fin m, C' a b = mv M' ((lpL bs sb).getD a 0) ((lpL bs sb).getD b 0))
    (hCC : C * C' = 1) {α' γ' : ℕ} (hα' : α' < sb.length) (hγ' : γ' < sb.length)
    (hmap : (blockSub p n bs sb[α']).map (Matrix.toLin' M) = blockSub p n bs sb[γ'])
    (hmap' : (blockSub p n bs sb[γ']).map (Matrix.toLin' M') = blockSub p n bs sb[α']) :
    (blockSub p m (lpBs bs sb) α').map (Matrix.toLin' C) = blockSub p m (lpBs bs sb) γ' := by
  refine le_antisymm (lp_map_sub hn hsb hnd hm hC hγ' fun _ => hmap) fun w hw => ?_
  have h1 : C'.mulVec w ∈ blockSub p m (lpBs bs sb) α' :=
    lp_map_sub hn hsb hnd hm hC' hα' (fun _ => hmap') ⟨w, hw, rfl⟩
  exact ⟨C'.mulVec w, h1, by rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hCC,
    Matrix.one_mulVec]⟩

open Classical in
/-- **The blocks of a compressed representation** (`transport:factors-selected-summands-call`, `quadratic:flow`): if the group
permutes the selected blocks `sb`, it permutes the blocks of the compressed module, and the
stabilizer images of a compressed block are compressions of those of the old block. -/
theorem lp_aux_compress {G : Type*} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) (ZMod p))
    (ρ' : G →* Matrix (Fin m) (Fin m) (ZMod p)) (hn : bs.sum = n) (hpos : ∀ s ∈ bs, 0 < s)
    (hsb : ∀ α ∈ sb, α < bs.length) (hnd : sb.Nodup) (hm : m = (lpL bs sb).length)
    (hρ' : ∀ h (a b : Fin m), ρ' h a b = mv (ρ h) ((lpL bs sb).getD a 0) ((lpL bs sb).getD b 0))
    (hperm : ∀ h, ∀ α ∈ sb, ∃ β ∈ sb,
      (blockSub p n bs α).map (Matrix.toLin' (ρ h)) = blockSub p n bs β) {B : ℕ}
    (hbound : ∀ α < bs.length, Nat.card {M | ∃ h, (blockSub p n bs α).map (Matrix.toLin' (ρ h)) =
      blockSub p n bs α ∧ M = blockPart bs α (ρ h)} ≤ B) :
    (∀ h, ∀ α' < (lpBs bs sb).length, ∃ β' < (lpBs bs sb).length,
      (blockSub p m (lpBs bs sb) α').map (Matrix.toLin' (ρ' h)) = blockSub p m (lpBs bs sb) β') ∧
    ∀ α' < (lpBs bs sb).length, Nat.card {M | ∃ h,
      (blockSub p m (lpBs bs sb) α').map (Matrix.toLin' (ρ' h)) = blockSub p m (lpBs bs sb) α' ∧
        M = blockPart (lpBs bs sb) α' (ρ' h)} ≤ B := by
  have hlen : (lpBs bs sb).length = sb.length := by simp [lpBs]
  have hinv : ∀ h, ρ h⁻¹ * ρ h = 1 := fun h => by rw [← map_mul, inv_mul_cancel, map_one]
  have hinv' : ∀ h, ρ' h * ρ' h⁻¹ = 1 := fun h => by rw [← map_mul, mul_inv_cancel, map_one]
  -- the image of a compressed block
  have himg : ∀ h, ∀ α' (hα' : α' < sb.length), ∃ γ', ∃ hγ' : γ' < sb.length,
      (blockSub p n bs sb[α']).map (Matrix.toLin' (ρ h)) = blockSub p n bs sb[γ'] ∧
      (blockSub p m (lpBs bs sb) α').map (Matrix.toLin' (ρ' h)) =
        blockSub p m (lpBs bs sb) γ' := by
    intro h α' hα'
    obtain ⟨β, hβ, hmap⟩ := hperm h _ (List.getElem_mem hα')
    obtain ⟨γ', hγ', rfl⟩ := List.mem_iff_getElem.1 hβ
    refine ⟨γ', hγ', hmap, lp_map_eq hn hsb hnd hm (hρ' h) (hρ' h⁻¹) (hinv' h) hα' hγ' hmap
      (map_inv_of_map (hinv h) hmap)⟩
  refine ⟨fun h α' hα' => ?_, fun α' hα' => ?_⟩
  · rw [hlen] at hα'
    obtain ⟨γ', hγ', -, he⟩ := himg h α' hα'
    exact ⟨γ', by rw [hlen]; exact hγ', he⟩
  · have hα's : α' < sb.length := by rwa [hlen] at hα'
    have hsum' : (lpBs bs sb).sum = m := by rw [hm, lpL_length]
    have hpos' := lpBs_pos hpos hsb
    set L := lpL bs sb
    let F : Matrix (Fin n) (Fin n) (ZMod p) → Matrix (Fin m) (Fin m) (ZMod p) := fun X =>
      Matrix.of fun a b => if inBlock (lpBs bs sb) α' a ∧ inBlock (lpBs bs sb) α' b then
        mv X (L.getD a 0) (L.getD b 0) else 0
    have hsub : {M | ∃ h, (blockSub p m (lpBs bs sb) α').map (Matrix.toLin' (ρ' h)) =
        blockSub p m (lpBs bs sb) α' ∧ M = blockPart (lpBs bs sb) α' (ρ' h)} ⊆
        F '' {M | ∃ h, (blockSub p n bs sb[α']).map (Matrix.toLin' (ρ h)) =
          blockSub p n bs sb[α'] ∧ M = blockPart bs sb[α'] (ρ h)} := by
      rintro _ ⟨h, hstab, rfl⟩
      obtain ⟨γ', hγ', hmap, he⟩ := himg h α' hα's
      have : α' = γ' := Stab.blockSub_inj hsum' hpos' hα' (hstab.symm.trans he)
      subst this
      refine ⟨blockPart bs sb[α'] (ρ h), ⟨h, hmap, rfl⟩, ?_⟩
      ext a b
      simp only [F, Matrix.of_apply, blockPart]
      by_cases hab : inBlock (lpBs bs sb) α' a ∧ inBlock (lpBs bs sb) α' b
      · rw [ite_eq_left hab, ite_eq_left hab, hρ']
        obtain ⟨hα1, ha⟩ := lpL_mem_old hsb hab.1
        obtain ⟨hα2, hb⟩ := lpL_mem_old hsb hab.2
        have han : L.getD a 0 < n := hn ▸ Stab.lt_of_inBlock ha
        have hbn : L.getD b 0 < n := hn ▸ Stab.lt_of_inBlock hb
        rw [mv, dite_eq_left ⟨han, hbn⟩, mv, dite_eq_left ⟨han, hbn⟩]
        exact ite_eq_left ⟨ha, hb⟩
      · rw [ite_eq_right hab, ite_eq_right hab]
    calc _ ≤ Nat.card (F '' _) := Nat.card_mono (Set.toFinite _) hsub
      _ ≤ _ := Nat.card_image_le (Set.toFinite _)
      _ ≤ B := hbound _ (hsb _ (List.getElem_mem hα's))

end Matrices

end GroupIso.Deg2.Alg3
