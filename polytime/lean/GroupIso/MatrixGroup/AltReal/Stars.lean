import GroupIso.MatrixGroup.AltReal.Orbits

/-!
# `app:matrix-alternating-realization`: the stars of the genuine candidate

`app:matrix-alternating-realization` ("Recover the letters as stars"). For the orbits `O` and `G` of the genuine
candidate, characterised by `mem_orbO` and `mem_orbG`:

* `starC_eq`: the star of a pair `(root j k, root j l)` is `Tst O j`, the coordinate differences
  `root j v`, `v ≠ j`;
* `mem_starsOf`, `nodup_starsOf`, `Tst_injective`: the distinct stars are the `a` letters;
* `imgC_Tst`: `s ∈ S` maps the star of `j` to the star of `ι s j`.
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup GroupIso.GroupIsoSec.ModAlg Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n ", " m "] " A => decMat (decFp p) n m A

/-! ### Erasing duplicates -/

theorem mem_foldl_dedupStep {α : Type} [DecidableEq α] (l : List α) (acc : List α) (x : α) :
    x ∈ l.foldl dedupStep acc ↔ x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons y l ih =>
    rw [List.foldl_cons, ih]
    unfold dedupStep
    split
    · next hy =>
      simp only [decide_eq_true_eq] at hy
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl hy
          · exact Or.inr h
    · simp only [List.mem_append, List.mem_cons]
      tauto

theorem nodup_foldl_dedupStep {α : Type} [DecidableEq α] (l : List α) (acc : List α)
    (hacc : acc.Nodup) : (l.foldl dedupStep acc).Nodup := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons y l ih =>
    rw [List.foldl_cons]
    apply ih
    unfold dedupStep
    split
    · exact hacc
    · next hy =>
      simp only [decide_eq_true_eq] at hy
      exact List.nodup_append.2 ⟨hacc, List.nodup_singleton y, by
        intro a ha b hb; rw [List.mem_singleton] at hb; subst hb; rintro rfl; exact hy ha⟩

theorem mem_dedupL {α : Type} [DecidableEq α] (l : List α) (x : α) : x ∈ dedupL l ↔ x ∈ l := by
  rw [dedupL, mem_foldl_dedupStep]; simp

theorem nodup_dedupL {α : Type} [DecidableEq α] (l : List α) : (dedupL l).Nodup :=
  nodup_foldl_dedupStep l [] List.nodup_nil

section Genuine

variable {n a m : ℕ} {gS : List FMat} {ι : matGroup p n gS ≃* alternatingGroup (Fin a)}
  {ε : Tens p a m →ₗ[ZMod p] Vec p n}

/-- The star of the letter `j`, as a sublist of `O`. -/
noncomputable def Tst (ε : Tens p a m →ₗ[ZMod p] Vec p n) (hm : 0 < m) (O : List FVec) (j : Fin a) :
    List FVec :=
  O.filter fun z => decide (∃ v, v ≠ j ∧ z = encV (root ε hm j v))

variable (h : GenPres (matGroup p n gS) ι ε) (ha : 8 ≤ a) (hm : 0 < m) {O G : List FVec}
  (hO : ∀ z, z ∈ O ↔ ∃ j k, j ≠ k ∧ z = encV (root ε hm j k))
  (hG : ∀ z, z ∈ G ↔ ∃ j k l, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    z = encV (root ε hm j k) ++ encV (root ε hm j l))

include h ha hO hG in
/-- **The star of a pair of coordinate differences with a common first letter.** -/
theorem starC_eq {j k l : Fin a} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    starC p n O G (encV (root ε hm j k)) (encV (root ε hm j l)) = Tst ε hm O j := by
  unfold starC Tst
  refine List.filter_congr fun z hz => ?_
  obtain ⟨u, v, huv, rfl⟩ := (hO z).1 hz
  have hGm : ∀ x y : Vec p n, encV x ++ encV y ∈ G ↔ ∃ j' k' l', j' ≠ k' ∧ j' ≠ l' ∧ k' ≠ l' ∧
      x = root ε hm j' k' ∧ y = root ε hm j' l' := fun x y => by
    rw [hG]
    refine exists_congr fun j' => exists_congr fun k' => exists_congr fun l' => ?_
    rw [append_eq_append_iff (length_encV _) (length_encV _), encV_injective.eq_iff,
      encV_injective.eq_iff]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, encV_injective.eq_iff, hGm, vadd_encV]
  have ha5 : 5 ≤ a := by omega
  have ha6 : 6 ≤ a := by omega
  constructor
  · rintro ((e | e) | ⟨⟨G1, G2⟩, hne⟩)
    · exact ⟨k, Ne.symm hjk, e⟩
    · exact ⟨l, Ne.symm hjl, e⟩
    · obtain ⟨j1, k1, l1, d1, d2, d3, e1, e2⟩ := G1
      rcases (root_eq_iff h ha5 hm hjk d1).1 e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h2⟩
      · exact ⟨l1, Ne.symm d2, e2⟩
      · obtain ⟨j2, k2, l2, f1, f2, f3, g1, g2⟩ := G2
        rcases (root_eq_iff h ha5 hm hjl f1).1 g1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩
        · rcases (root_eq_iff h ha5 hm d2 f2).1 (e2.symm.trans g2) with ⟨e, -⟩ | ⟨-, e, -⟩
          · exact absurd e hjk.symm
          · exact absurd e.symm d3
        · rcases (root_eq_iff h ha5 hm d2 f2).1 (e2.symm.trans g2) with ⟨e, -⟩ | ⟨-, e, -⟩
          · exact absurd e hkl
          · subst e
            exact absurd (e2.trans ((root_eq_add_iff h ha6 hm hjk hjl hkl d2).2
              ⟨h2, Or.inl ⟨rfl, rfl⟩⟩)) hne
  · rintro ⟨v', hv', e⟩
    by_cases hvk : v' = k
    · subst hvk; exact Or.inl (Or.inl e)
    by_cases hvl : v' = l
    · subst hvl; exact Or.inl (Or.inr e)
    refine Or.inr ⟨⟨⟨j, k, v', hjk, Ne.symm hv', Ne.symm hvk, rfl, e⟩,
      ⟨j, l, v', hjl, Ne.symm hv', Ne.symm hvl, rfl, e⟩⟩, fun hsum => ?_⟩
    rw [e] at hsum
    rcases ((root_eq_add_iff h ha6 hm hjk hjl hkl (Ne.symm hv')).1 hsum).2 with ⟨e', -⟩ | ⟨e', -⟩
    · exact hjk e'
    · exact hjl e'

include hO in
theorem root_mem_Tst {j v : Fin a} (hv : v ≠ j) : encV (root ε hm j v) ∈ Tst ε hm O j :=
  List.mem_filter.2 ⟨(hO _).2 ⟨j, v, Ne.symm hv, rfl⟩, decide_eq_true ⟨v, hv, rfl⟩⟩

include h ha hO in
theorem Tst_injective : Function.Injective (Tst ε hm O) := by
  intro j j' hjj
  by_contra hne
  obtain ⟨k, hk1, hk2, -, -⟩ := exists_ne3 (show 5 ≤ a by omega) j j' j j'
  have hmem := root_mem_Tst hm hO hk1
  rw [hjj] at hmem
  obtain ⟨-, hp⟩ := List.mem_filter.1 hmem
  obtain ⟨v, hv, e⟩ := of_decide_eq_true hp
  rcases (root_eq_iff h (by omega) hm (Ne.symm hk1) (Ne.symm hv)).1
    (encV_injective e) with ⟨e1, -⟩ | ⟨-, e2, -⟩
  · exact hne e1
  · exact hk2 e2

include h ha hO hG in
theorem mem_starsOf (X : List FVec) :
    X ∈ starsOf p n O G ↔ ∃ j, X = Tst ε hm O j := by
  rw [starsOf, mem_dedupL]
  constructor
  · intro hX
    obtain ⟨xy, hxy, rfl⟩ := List.mem_map.1 hX
    obtain ⟨j, k, l, hjk, hjl, hkl, rfl⟩ := (hG xy).1 hxy
    refine ⟨j, ?_⟩
    rw [List.take_left' (length_encV _), List.drop_left' (length_encV _)]
    exact starC_eq h ha hm hO hG hjk hjl hkl
  · rintro ⟨j, rfl⟩
    obtain ⟨k, hk1, -, -, -⟩ := exists_ne3 (show 5 ≤ a by omega) j j j j
    obtain ⟨l, hl1, hl2, -, -⟩ := exists_ne3 (show 5 ≤ a by omega) j k j k
    refine List.mem_map.2 ⟨_, (hG _).2 ⟨j, k, l, Ne.symm hk1, Ne.symm hl1, Ne.symm hl2, rfl⟩, ?_⟩
    rw [List.take_left' (length_encV _), List.drop_left' (length_encV _)]
    exact starC_eq h ha hm hO hG (Ne.symm hk1) (Ne.symm hl1) (Ne.symm hl2)

include hO in
/-- **An element of `S` maps the star of `j` to the star of `ι s j`.** -/
theorem imgC_Tst (h : GenPres (matGroup p n gS) ι ε) {x : FMat} (s : matGroup p n gS)
    (hs : ((s : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) = matLin p n x)
    (j : Fin a) :
    imgC p n O x (Tst ε hm O j) = Tst ε hm O ((ι s : Equiv.Perm (Fin a)) j) := by
  unfold imgC
  refine List.filter_congr fun z hz => ?_
  set σ := (ι s : Equiv.Perm (Fin a))
  have hmul : ∀ v, mulVecF p n x (encV (root ε hm j v)) = encV (root ε hm (σ j) (σ v)) := by
    intro v
    rw [mulVecF_encV, ← Alg.matLin_apply, ← hs, root_smul h hm s]
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨u', hu', hue⟩
    obtain ⟨-, hp⟩ := List.mem_filter.1 hu'
    obtain ⟨v, hv, rfl⟩ := of_decide_eq_true hp
    rw [decide_eq_true_eq, hmul] at hue
    exact ⟨σ v, σ.injective.ne hv, hue.symm⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨encV (root ε hm j (σ.symm w)), root_mem_Tst hm hO ?_, ?_⟩
    · intro e; apply hw; rw [← e, Equiv.apply_symm_apply]
    · rw [decide_eq_true_eq, hmul, Equiv.apply_symm_apply]

include h ha hO hG in
theorem length_starsOf : (starsOf p n O G).length = a := by
  have hnd : (starsOf p n O G).Nodup := nodup_dedupL _
  rw [← List.toFinset_card_of_nodup hnd]
  have : (starsOf p n O G).toFinset = Finset.univ.image (Tst ε hm O) := by
    ext X
    rw [List.mem_toFinset, mem_starsOf h ha hm hO hG, Finset.mem_image]
    simp [eq_comm]
  rw [this, Finset.card_image_of_injective _ (Tst_injective h ha hm hO), Finset.card_univ,
    Fintype.card_fin]

/-- The position of the star of `j` in the list of stars. -/
noncomputable def lamI (ε : Tens p a m →ₗ[ZMod p] Vec p n) (hm : 0 < m) (O G : List FVec)
    (hlen : (starsOf p n O G).length = a)
    (hmem : ∀ j, Tst ε hm O j ∈ starsOf p n O G) (hinj : Function.Injective (Tst ε hm O)) :
    Equiv.Perm (Fin a) :=
  Equiv.ofBijective (fun j => ⟨@List.idxOf _ instBEqOfDecidableEq (Tst ε hm O j) (starsOf p n O G),
      lt_of_lt_of_eq (@List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ (hmem j)) hlen⟩)
    (Finite.injective_iff_bijective.1 fun j j' hjj => by
      have h1 := @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _
        (@List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ (hmem j))
      have h2 := @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _
        (@List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ (hmem j'))
      have e : @List.idxOf _ instBEqOfDecidableEq (Tst ε hm O j) (starsOf p n O G) =
          @List.idxOf _ instBEqOfDecidableEq (Tst ε hm O j') (starsOf p n O G) :=
        congrArg Fin.val hjj
      apply hinj
      rw [← h1, ← h2]
      congr 1)

end Genuine

end GroupIso.W4AltDom
