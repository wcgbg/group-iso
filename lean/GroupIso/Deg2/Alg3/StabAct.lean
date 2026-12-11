import GroupIso.Deg2.Alg3.StabBlocks

/-!
# The set stabilizer of step R3(b): the action of `H` on the labels

`transport:factors-selected-summands-call` (`h R_{ν,α} = R_{ν,hα}`), `transport:selected-coordinates-splitting-parameter` (the index set `I_i`) and `rewrite:step-evaluate`.
For a valid call, `H` permutes the coordinate blocks of each selected part (`AuxOK`), hence the
labels `I_i`:

* `bimg`, `bimg_spec`, `bimg_mul`, `bimg_one`: the block permutation of a selected part;
* `lact`: the action on labels, fixing `⊥_i`;
* `exists_act`: a homomorphism `φ : H → Sym(I_i)` on label indices, for any duplicate-free list
  of the labels;
* `genPerm_spec`: on the generators, `φ` is the list computed by `genPerm` from the generator
  matrices.
-/

namespace GroupIso.Deg2.Alg3.Stab

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA

variable {R : RootPar} {f : CallSt}

/-! ### Block permutations -/

section Bimg

variable (p : ℕ) (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod p))

open Classical in
/-- The block of the selected part `μ` onto which `h` maps the block `α` (`transport:factors-selected-summands-call`). -/
noncomputable def bimg (μ : ℕ) (h : f.1.H) (α : ℕ) : ℕ :=
  if hex : ∃ β, β < (blocksOf f μ).length ∧
      (blockSub p (f.1.d μ) (blocksOf f μ) α).map (Matrix.toLin' (ρ μ h)) =
        blockSub p (f.1.d μ) (blocksOf f μ) β then Nat.find hex else α

/-- The action of `h` on labels: the blocks of the selected parts are permuted, and every other
pair (in particular `⊥_i`) is fixed. -/
noncomputable def lact (h : f.1.H) (l : ℕ × ℕ) : ℕ × ℕ :=
  if l.1 < nmod f ∧ kindOf f l.1 = 1 ∧ l.2 < (blocksOf f l.1).length then
    (l.1, bimg p ρ l.1 h l.2) else l

end Bimg

theorem length_genPerm (p n : ℕ) (dims : List ℕ) (Ms : List FMat) (blocks : List (List ℕ))
    (L : List (ℕ × ℕ)) :
    (genPerm p n dims Ms blocks (L.map Prod.fst) (L.map Prod.snd)).length = L.length := by
  simp [genPerm]

theorem idxIn_eq {L : List (ℕ × ℕ)} (hnd : L.Nodup) {a b : ℕ} (hab : (a, b) ∈ L) :
    idxIn (L.map Prod.fst) (L.map Prod.snd) a b = L.idxOf (a, b) := by
  have ht0 : L.idxOf (a, b) < L.length := List.idxOf_lt_length_iff.2 hab
  have hget : ∀ t (ht : t < L.length), (L.map Prod.fst).getD t 0 = L[t].1 ∧
      (L.map Prod.snd).getD t 0 = L[t].2 := fun t ht => by
    rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getD_eq_getElem _ _ (by simpa using ht)]
    simp
  unfold idxIn
  rw [List.length_map]
  have hmem : L.idxOf (a, b) ∈ (List.range L.length).filter fun t =>
      (L.map Prod.fst).getD t 0 == a && (L.map Prod.snd).getD t 0 == b := by
    simp [List.getElem_idxOf, ht0]
  have hh := headD_mem_filter hmem
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨hlt, ha, hb⟩ := hh
  rw [(hget _ hlt).1] at ha
  rw [(hget _ hlt).2] at hb
  refine (List.Nodup.getElem_inj_iff hnd (hi := hlt) (hj := ht0)).1 ?_
  rw [List.getElem_idxOf]
  exact Prod.ext ha hb

section Act

variable {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
  (hf : Pre f R) (hρ : f.1.RepOK (decFp R.p) ρ)
include hf hρ

theorem bimg_spec {μ : ℕ} (hμ : μ < nmod f) (hk : kindOf f μ = 1) (h : f.1.H) {α : ℕ}
    (hα : α < (blocksOf f μ).length) :
    bimg R.p ρ μ h α < (blocksOf f μ).length ∧
      (blockSub R.p (f.1.d μ) (blocksOf f μ) α).map (Matrix.toLin' (ρ μ h)) =
        blockSub R.p (f.1.d μ) (blocksOf f μ) (bimg R.p ρ μ h α) := by
  classical
  obtain ⟨-, -, h3⟩ := hf.aux μ hμ hk
  obtain ⟨β, hβ', hmap⟩ := (h3 ρ hρ).1 h α hα
  have hex : ∃ β, β < (blocksOf f μ).length ∧
      (blockSub R.p (f.1.d μ) (blocksOf f μ) α).map (Matrix.toLin' (ρ μ h)) =
        blockSub R.p (f.1.d μ) (blocksOf f μ) β := ⟨β, hβ', hmap⟩
  unfold bimg
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

theorem bimg_eq {μ : ℕ} (hμ : μ < nmod f) (hk : kindOf f μ = 1) (h : f.1.H) {α β : ℕ}
    (hα : α < (blocksOf f μ).length)
    (hmap : (blockSub R.p (f.1.d μ) (blocksOf f μ) α).map (Matrix.toLin' (ρ μ h)) =
      blockSub R.p (f.1.d μ) (blocksOf f μ) β) : bimg R.p ρ μ h α = β := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  obtain ⟨h1, h2, -⟩ := hf.aux μ hμ hk
  obtain ⟨hlt, hsp⟩ := bimg_spec hf hρ hμ hk h hα
  exact blockSub_inj h1 h2 hlt (hsp.symm.trans hmap)

theorem bimg_one {μ : ℕ} (hμ : μ < nmod f) (hk : kindOf f μ = 1) {α : ℕ}
    (hα : α < (blocksOf f μ).length) : bimg R.p ρ μ 1 α = α :=
  bimg_eq hf hρ hμ hk 1 hα (by rw [map_one, Matrix.toLin'_one, Submodule.map_id])

theorem bimg_mul {μ : ℕ} (hμ : μ < nmod f) (hk : kindOf f μ = 1) (g h : f.1.H) {α : ℕ}
    (hα : α < (blocksOf f μ).length) :
    bimg R.p ρ μ (g * h) α = bimg R.p ρ μ g (bimg R.p ρ μ h α) := by
  obtain ⟨hlt1, hsp1⟩ := bimg_spec hf hρ hμ hk h hα
  obtain ⟨hlt2, hsp2⟩ := bimg_spec hf hρ hμ hk g hlt1
  refine bimg_eq hf hρ hμ hk (g * h) hα ?_
  rw [map_mul, Matrix.toLin'_mul, Submodule.map_comp, hsp1, hsp2]

theorem lact_one (l : ℕ × ℕ) : lact R.p ρ 1 l = l := by
  unfold lact
  split_ifs with hc
  · rw [bimg_one hf hρ hc.1 hc.2.1 hc.2.2]
  · rfl

theorem lact_mul (g h : f.1.H) (l : ℕ × ℕ) :
    lact R.p ρ (g * h) l = lact R.p ρ g (lact R.p ρ h l) := by
  by_cases hc : l.1 < nmod f ∧ kindOf f l.1 = 1 ∧ l.2 < (blocksOf f l.1).length
  · have hl : lact R.p ρ h l = (l.1, bimg R.p ρ l.1 h l.2) := by unfold lact; rw [ite_eq_left hc]
    have hc' : (l.1, bimg R.p ρ l.1 h l.2).1 < nmod f ∧ kindOf f (l.1, bimg R.p ρ l.1 h l.2).1 = 1 ∧
        (l.1, bimg R.p ρ l.1 h l.2).2 < (blocksOf f (l.1, bimg R.p ρ l.1 h l.2).1).length :=
      ⟨hc.1, hc.2.1, (bimg_spec hf hρ hc.1 hc.2.1 h hc.2.2).1⟩
    rw [hl]
    unfold lact
    rw [ite_eq_left hc, ite_eq_left hc',
      bimg_mul hf hρ hc.1 hc.2.1 g h hc.2.2]
  · have hl : ∀ k, lact R.p ρ k l = l := fun k => by unfold lact; rw [ite_eq_right hc]
    rw [hl, hl, hl]

theorem lact_mem {i : ℕ} (h : f.1.H) {l : ℕ × ℕ} (hl : l ∈ lblSet f i) :
    lact R.p ρ h l ∈ lblSet f i := by
  classical
  unfold lact
  split_ifs with hc
  · obtain ⟨μ, α⟩ := l
    have hlt := (bimg_spec hf hρ hc.1 hc.2.1 h hc.2.2).1
    simp only [lblSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image] at hl ⊢
    rcases hl with ⟨μ', ⟨hμ', hk', hu'⟩, α', hα', he⟩ | hb
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Or.inl ⟨μ', ⟨hμ', hk', hu'⟩, _, hlt, rfl⟩
    · exfalso
      split_ifs at hb
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hb
        have := hc.1; simp only at this; omega
      · simp at hb
  · exact hl

/-- **The action of `H` on the label indices** (`transport:factors-selected-summands-call`, `rewrite:step-evaluate`): for a
duplicate-free list `L` of the labels `I_i`, a homomorphism `φ : H → Sym(|L|)` with
`L[φ h t] = lact h L[t]`. -/
theorem exists_act {i : ℕ} {L : List (ℕ × ℕ)} (hL : ∀ l, l ∈ L ↔ l ∈ lblSet f i) (hnd : L.Nodup) :
    ∃ φ : f.1.H →* Equiv.Perm (Fin L.length),
      ∀ h (t : Fin L.length), L[(φ h t : ℕ)] = lact R.p ρ h L[(t : ℕ)] := by
  have hmem : ∀ h (t : Fin L.length), lact R.p ρ h L[(t : ℕ)] ∈ L := fun h t =>
    (hL _).2 (lact_mem hf hρ h ((hL _).1 (List.getElem_mem t.2)))
  let F : f.1.H → Fin L.length → Fin L.length := fun h t =>
    ⟨L.idxOf (lact R.p ρ h L[(t : ℕ)]), List.idxOf_lt_length_iff.2 (hmem h t)⟩
  have hF : ∀ h t, L[((F h t : Fin L.length) : ℕ)] = lact R.p ρ h L[(t : ℕ)] := fun h t =>
    List.getElem_idxOf _
  have hinj : ∀ a b : Fin L.length, L[(a : ℕ)] = L[(b : ℕ)] → a = b := fun a b h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h)
  have hmul : ∀ g h t, F (g * h) t = F g (F h t) := fun g h t =>
    hinj _ _ (by rw [hF, hF, hF, lact_mul hf hρ])
  have hone : ∀ t, F 1 t = t := fun t => hinj _ _ (by rw [hF, lact_one hf hρ])
  have hl : ∀ h t, F h⁻¹ (F h t) = t := fun h t => by rw [← hmul, inv_mul_cancel, hone]
  have hr : ∀ h t, F h (F h⁻¹ t) = t := fun h t => by rw [← hmul, mul_inv_cancel, hone]
  let φ : f.1.H →* Equiv.Perm (Fin L.length) :=
    { toFun := fun h => ⟨F h, F h⁻¹, hl h, hr h⟩
      map_one' := Equiv.ext fun t => hone t
      map_mul' := fun g h => Equiv.ext fun t => hmul g h t }
  exact ⟨φ, fun h t => hF h t⟩

theorem rho_gen {μ : ℕ} (hμ : μ < nmod f) {s : ℕ} (hs : s < f.1.gens.length)
    {σ : Equiv.Perm (Fin f.1.m)} (hσ : PermRep f.1.m f.1.gens[s] σ) :
    ρ μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hs) hσ⟩ =
      decMat (decFp R.p) (f.1.d μ) (f.1.d μ) ((f.1.reps.getD s []).getD μ []) := by
  have hs' : s < f.1.reps.length := by rw [hf.valid.reps_len]; exact hs
  refine (hρ μ hμ s hs σ hσ).trans ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hs'), List.getElem_map,
    List.getD_eq_getElem _ _ hs']

/-- The computed image of a label under a generator is its image under the action. -/
theorem imgA_eq {i : ℕ} {s : ℕ} (hs : s < f.1.gens.length) {σ : Equiv.Perm (Fin f.1.m)}
    (hσ : PermRep f.1.m f.1.gens[s] σ) {μ α : ℕ} (hl : (μ, α) ∈ lblSet f i) :
    (μ, imgA R.p (nOf f) (dimsOf f) (f.1.reps.getD s []) f.2.2.1 μ α) =
      lact R.p ρ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hs) hσ⟩ (μ, α) := by
  classical
  have : Fact R.p.Prime := ⟨hf.prime⟩
  set h : f.1.H := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hs) hσ⟩
  unfold imgA lact
  by_cases hμ : μ < nmod f
  · have hc : μ < nmod f ∧ kindOf f μ = 1 ∧ α < (blocksOf f μ).length := by
      simp only [lblSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_range, Finset.mem_image] at hl
      rcases hl with ⟨μ', ⟨hμ', hk', -⟩, α', hα', he⟩ | hb
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨hμ', hk', hα'⟩
      · split_ifs at hb
        · simp only [Finset.mem_singleton, Prod.mk.injEq] at hb; omega
        · simp at hb
    have hμn : μ < nOf f := hμ
    rw [ite_eq_left hμn, ite_eq_left hc]
    obtain ⟨h1, h2, -⟩ := hf.aux μ hc.1 hc.2.1
    obtain ⟨-, hsp⟩ := bimg_spec hf hρ hc.1 hc.2.1 h hc.2.2
    have hgen := rho_gen hf hρ hμ hs hσ
    congr 1
    refine imgBlk_eq h1 h2 (B := ρ μ h⁻¹) ?_ hc.2.2 ?_
    · rw [← hgen, ← map_mul, inv_mul_cancel, map_one]
    · rw [← hgen]; exact hsp
  · have hμn : ¬ μ < nOf f := hμ
    rw [ite_eq_right hμn, ite_eq_right (fun hc => hμ hc.1)]

/-- **The computed permutation of a generator** (`transport:factors-selected-summands-call`): its entries are the label
indices `φ(h_s)(t)`, with `lact` read from the generator matrices. -/
theorem genPerm_spec {i : ℕ} {L : List (ℕ × ℕ)} (hL : ∀ l, l ∈ L ↔ l ∈ lblSet f i) (hnd : L.Nodup)
    {s : ℕ} (hs : s < f.1.gens.length) {σ : Equiv.Perm (Fin f.1.m)}
    (hσ : PermRep f.1.m f.1.gens[s] σ) {t : ℕ} (ht : t < L.length) :
    (genPerm R.p (nOf f) (dimsOf f) (f.1.reps.getD s []) f.2.2.1 (L.map Prod.fst)
      (L.map Prod.snd)).getD t 0 =
      L.idxOf (lact R.p ρ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hs) hσ⟩ L[t]) := by
  have hlt : t < (L.map Prod.fst).length := by simpa using ht
  unfold genPerm
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range]
  have h1 : (L.map Prod.fst).getD t 0 = L[t].1 := by
    rw [List.getD_eq_getElem _ _ hlt]; simp
  have h2 : (L.map Prod.snd).getD t 0 = L[t].2 := by
    rw [List.getD_eq_getElem _ _ (by simpa using ht)]; simp
  have hmemS : (L[t].1, L[t].2) ∈ lblSet f i := (hL _).1 (List.getElem_mem ht)
  have himg := imgA_eq hf hρ hs hσ hmemS
  have hmemL : (L[t].1, imgA R.p (nOf f) (dimsOf f) (f.1.reps.getD s []) f.2.2.1 L[t].1 L[t].2) ∈
      L := by
    rw [himg]; exact (hL _).2 (lact_mem hf hρ _ hmemS)
  rw [h1, h2, idxIn_eq hnd hmemL, himg]

end Act

end GroupIso.Deg2.Alg3.Stab
