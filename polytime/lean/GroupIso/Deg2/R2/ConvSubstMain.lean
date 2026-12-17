import GroupIso.Deg2.R2.ConvSubstOK
import GroupIso.Deg2.R2.ConvSubstPT
import GroupIso.Deg2.Alg3.LblPreDim
import GroupIso.Deg2.R2.ConvAuxDim
import GroupIso.Deg2.R2.ConvHered

/-!
# The substitution: correctness

`rewrite:conversion` (Appendix `rewrite:conversion`) and `transport:structural-guarantees-recursive-data` (`transport:hereditary`).
`substOK` (proved): the substituted call satisfies `SubstOK`. This file proves the group, the
transporter and `m` (`transport:preimage-quotient`, through `substPullHyp`), the promises of the
new instance (invariance, translations, points, well-formed lists, representations), the kept
and converted modules, `v' + c = v`, the stored `b` and `d`, the consistency of the bookkeeping
(`subst_bookOK`), the summands of the new auxiliary modules (`subst_auxOK`), the size bounds
(`subst_sizeOK`), the charge `b' ≤ b + 3 r c` (`subst_b_le`, `transport:charge-conversion-dimension-it-removes`), and:

* `subst_dimBudget`: `auxDim' + κ v' ≤ κ d`, from `n ≤ 3 dim B ≤ κ dim B` (`transport:charge-conversion-dimension-it-removes`;
  the parent classes are counted with `classSup`, `Deg2/R2/ConvAuxDim.lean`);
* `subst_hered`: `transport:hereditary` for the new joint auxiliary image, a quotient of a
  subgroup of the product of the old auxiliary image and the image of `JointOK` (`transport:hereditary`; `simpleSectionBound_prod`, `Deg2/R2/ConvHered.lean`).
-/

namespace GroupIso.Deg2.W3Convert

open Matrix GroupIso.Deg2.Alg2.FpA GroupIso.Deg2.Alg

variable {R : RootPar} {f : CallSt} {pres : List (Option AuxPres)}

/-! ### The bookkeeping -/

section Proved

theorem substCall_fst (r : ℕ) : (substCall f pres r).1 = instN f pres r := rfl

theorem kindsN_getD {i : ℕ} (hi : i < f.1.dims.length) :
    (kindsN f pres).getD i 0 = if (pres.getD i none).isSome then 1 else kindOf f i := by
  unfold kindsN; rw [getD_map_range _ _ hi]; rfl

theorem nmod_substCall (r : ℕ) : nmod (substCall f pres r) = nmod f := by
  simp [nmod, substCall, instN, updI, dimsN_length]

theorem kindOf_substCall {r i : ℕ} (hi : i < nmod f) :
    kindOf (substCall f pres r) i = if (pres.getD i none).isSome then 1 else kindOf f i :=
  kindsN_getD hi

theorem blocksN_getD {i : ℕ} (hi : i < f.1.dims.length) :
    (blocksN f pres).getD i [] = (pres.getD i none).elim (blocksOf f i) fun pr => pr.2.1 := by
  unfold blocksN; rw [getD_map_range _ _ hi]; rfl

theorem firstAux_spec {i : ℕ} (hi : i < f.1.dims.length) (hk : kindOf f i = 1) :
    firstAux f (parentOf f i) < f.1.dims.length ∧ kindOf f (firstAux f (parentOf f i)) = 1 ∧
      parentOf f (firstAux f (parentOf f i)) = parentOf f i := by
  set L := (List.range f.1.dims.length).filter fun k =>
    f.2.1.getD k 0 == 1 && f.2.2.2.1.getD k 0 == parentOf f i
  have hmem : i ∈ L := List.mem_filter.2 ⟨List.mem_range.2 hi, by
    simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hk, rfl⟩⟩
  have hpos : 0 < L.length := List.length_pos_of_mem hmem
  have e : firstAux f (parentOf f i) = L[0] := by
    unfold firstAux; rw [List.getD_eq_getElem _ _ hpos]
  have h0 := List.mem_filter.1 (List.getElem_mem hpos)
  simp only [Bool.and_eq_true, beq_iff_eq, List.mem_range] at h0
  rw [e]
  exact ⟨h0.1, h0.2.1, h0.2.2⟩

theorem parentsN_getD {i : ℕ} (hi : i < f.1.dims.length) :
    (parentsN f pres).getD i 0 = if (pres.getD i none).isSome then i else
      if kindOf f i == 1 then firstAux f (parentOf f i) else i := by
  unfold parentsN; rw [getD_map_range _ _ hi]; rfl

theorem usedB_spec {i : ℕ} (h : usedB f i = true) :
    ∃ c < f.1.shape.length, ∃ t < compLen f c, (facOf f c t).idx = i := by
  unfold usedB at h
  simp only [List.any_eq_true, beq_iff_eq] at h
  obtain ⟨l, hl, x, hx, rfl⟩ := h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
  obtain ⟨fa, hfa, rfl⟩ := List.mem_map.1 hx
  obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.1 hc
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hfa
  refine ⟨ci, hci, t, ?_, ?_⟩
  · unfold compLen; rw [List.getD_eq_getElem _ _ hci]; exact ht
  · unfold facOf; rw [List.getD_eq_getElem _ _ hci, List.getD_eq_getElem _ _ ht]

/-- **The bookkeeping of the substituted call is consistent** (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`, `transport:transport-quotient-its-affine-equation`; the lists `kindsN`, `blocksN`, `parentsN` of `Deg2/R2/ConvSubstDef.lean`). A
converted module becomes an auxiliary module (kind `1`, the summands of its presentation, parent
its own index), used in the positions where it occurred; the auxiliary modules of `f` keep their
summands, and their parents are renamed injectively to the first auxiliary module with the same
parent, so that no new parent equals an old one and one selection per parent and position
remains. -/
theorem subst_bookOK (hs : SubstHyp R f pres) : BookOK (substCall f pres R.r) R := by
  have hb := hs.pre.book
  have hn : nmod (substCall f pres R.r) = nmod f := nmod_substCall R.r
  have hconv0 : ∀ i, (pres.getD i none).isSome → kindOf f i = 0 := by
    intro i h
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.1 h
    exact (hs.conv i pr hpr).2.1
  have hk : ∀ i < nmod f, kindOf (substCall f pres R.r) i =
      if (pres.getD i none).isSome then 1 else kindOf f i := fun i hi => kindOf_substCall hi
  refine ⟨?_, ?_, ?_, ?_, ?_, hb.pos_len, hb.pos_comp, ?_, ?_⟩
  · rw [hn]; simp [substCall, kindsN, nmod]
  · intro i hi
    rw [hn] at hi
    rw [hk i hi]
    split_ifs
    · exact le_refl _
    · exact hb.kind_le i hi
  · rw [hn]; simp [substCall, blocksN, nmod]
  · intro i hi h0
    rw [hn] at hi
    rw [hk i hi] at h0
    split_ifs at h0 with hc
    show (blocksN f pres).getD i [] = []
    rw [blocksN_getD hi, Option.not_isSome_iff_eq_none.1 hc]
    exact hb.active_blocks i hi h0
  · rw [hn]; simp [substCall, parentsN, nmod]
  · intro i hi h1
    rw [hn] at hi
    rw [hk i hi] at h1
    by_cases hc : (pres.getD i none).isSome
    · obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.1 hc
      obtain ⟨c, hc', t, ht, hidx⟩ := usedB_spec (hs.conv i pr hpr).2.2.1
      exact ⟨posOf f c t, (hb.pos_comp c hc').2.2 t ht, c, hc', t, ht, hidx, rfl⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1
      exact hb.used i hi h1
  · intro i hi i' hi' h1 h1' hp j hu hu'
    rw [hn] at hi hi'
    rw [hk i hi] at h1
    rw [hk i' hi'] at h1'
    have hpi : parentOf (substCall f pres R.r) i = (parentsN f pres).getD i 0 := rfl
    have hpi' : parentOf (substCall f pres R.r) i' = (parentsN f pres).getD i' 0 := rfl
    rw [hpi, hpi', parentsN_getD hi, parentsN_getD hi'] at hp
    by_cases hc : (pres.getD i none).isSome <;> by_cases hc' : (pres.getD i' none).isSome
    · simp only [hc, hc', ↓reduceIte] at hp; exact hp
    · simp only [hc', Bool.false_eq_true, ↓reduceIte] at h1'
      simp only [hc, hc', ↓reduceIte, Bool.false_eq_true, h1', beq_self_eq_true] at hp
      have := (firstAux_spec hi' h1').2.1
      rw [← hp, hconv0 i hc] at this
      exact absurd this (by norm_num)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [hc, hc', ↓reduceIte, Bool.false_eq_true, h1, beq_self_eq_true] at hp
      have := (firstAux_spec hi h1).2.1
      rw [hp, hconv0 i' hc'] at this
      exact absurd this (by norm_num)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [hc', Bool.false_eq_true, ↓reduceIte] at h1'
      simp only [hc, hc', ↓reduceIte, Bool.false_eq_true, h1, h1', beq_self_eq_true] at hp
      have e1 := (firstAux_spec hi h1).2.2
      have e2 := (firstAux_spec hi' h1').2.2
      rw [hp] at e1
      exact hb.uniq i hi i' hi' h1 h1' (e1.symm.trans e2) j hu hu'

/-- The summand conditions of `AuxOK` for one representation. -/
def BlkProp {G : Type*} [Group G] (p n : ℕ) (bs : List ℕ) (bnd : ℕ)
    (φ : G →* Matrix (Fin n) (Fin n) (ZMod p)) : Prop :=
  (∀ h : G, ∀ α < bs.length, ∃ β < bs.length,
    (blockSub p n bs α).map (Matrix.toLin' (φ h)) = blockSub p n bs β) ∧
  ∀ α < bs.length,
    Nat.card {M | ∃ h : G, (blockSub p n bs α).map (Matrix.toLin' (φ h)) = blockSub p n bs α ∧
      M = blockPart bs α (φ h)} ≤ bnd

theorem blkProp_cast {p m : ℕ} {gens : List (List ℕ)} {a b : ℕ} (hb : b = a) {vals : List FMat}
    {bs : List ℕ} {bnd : ℕ} {φ : genGroup m gens →* Matrix (Fin b) (Fin b) (ZMod p)}
    {ψ : genGroup m gens →* Matrix (Fin a) (Fin a) (ZMod p)}
    (hφ : HomOnGens gens (vals.map (decMat (decFp p) b b)) φ)
    (hψ : HomOnGens gens (vals.map (decMat (decFp p) a a)) ψ) (h : BlkProp p a bs bnd ψ) :
    BlkProp p b bs bnd φ := by
  subst hb
  obtain rfl := homOnGens_unique hφ hψ
  exact h

theorem presBlk {p m : ℕ} [Fact p.Prime] {gens : List (List ℕ)} {e : ℕ} {Bm : List FMat}
    {bnd : ℕ} {pr : AuxPres} (hP : PresOK p m gens e Bm bnd pr)
    {ρB : genGroup m gens →* Matrix (Fin e) (Fin e) (ZMod p)}
    (hρB : HomOnGens gens (Bm.map (decMat (decFp p) e e)) ρB) {b : ℕ} (hb : b = pr.n)
    {φ : genGroup m gens →* Matrix (Fin b) (Fin b) (ZMod p)}
    (hφ : HomOnGens gens (pr.mats.map (decMat (decFp p) b b)) φ) :
    BlkProp p b pr.bs bnd φ := by
  subst hb
  obtain ⟨-, -, h3, h4⟩ := presRep hP hρB hφ
  exact ⟨h3, h4⟩

/-- **The new auxiliary summands** (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`, `transport:factors-selected-summands-call`, `quadratic:presentation-invariants`). The summands of
a converted module are nonzero coordinate blocks permuted by `H`, with stabilizer images of order
at most `p^{c d}` (`PresOK.rep`, for the representation of `R` with the listed matrices, which is
the new representation); the auxiliary modules of `f` are unchanged. -/
theorem subst_auxOK (hs : SubstHyp R f pres) : AuxOK (substCall f pres R.r) R := by
  have : Fact R.p.Prime := ⟨hs.pre.prime⟩
  obtain ⟨ρ, hρ⟩ := hs.pre.valid.rep
  intro i hi h1
  rw [nmod_substCall] at hi
  rw [kindOf_substCall hi] at h1
  have hi' : i < f.1.dims.length := hi
  have hbl : blocksOf (substCall f pres R.r) i =
      (pres.getD i none).elim (blocksOf f i) fun pr => pr.2.1 := blocksN_getD hi'
  rcases hpk : pres.getD i none with _ | pr
  · rw [hpk] at h1 hbl
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.elim] at h1 hbl
    obtain ⟨hsum, hpos, hprop⟩ := hs.pre.aux i hi h1
    refine ⟨?_, by rw [hbl]; exact hpos, fun ρ' hρ' => ?_⟩
    · rw [hbl, hsum]; exact (dN_none hpk).symm
    · have hφ := homN_kept hs.pre hi' hpk (hρ' i (by simpa [substCall, instN, updI, dimsN_length]
        using hi'))
      have h := blkProp_cast (bs := blocksOf f i) (bnd := R.p ^ (R.cstab * R.d)) (dN_none hpk)
        hφ (homF hs.pre hρ hi') (hprop ρ hρ)
      rw [hbl]
      exact h
  · rw [hpk] at hbl
    simp only [Option.elim] at hbl
    rw [hbl]
    have hP := (hs.conv i pr hpk).2.2.2
    refine ⟨?_, hP.bs_pos, fun ρ' hρ' => ?_⟩
    · rw [hP.bs_sum]; exact (dN_some hi' hpk).symm
    · have hφ := homN_conv hs.pre hi' hpk hP.mats_len (hρ' i (by
        simpa [substCall, instN, updI, dimsN_length] using hi'))
      exact presBlk hP (homF hs.pre hρ hi') (dN_some hi' hpk) hφ

/-- **`v' + c = v`.** -/
theorem subst_v_eq (hs : SubstHyp R f pres) :
    vOf (substCall f pres R.r) + convDim f pres = vOf f := by
  classical
  have hconv : ∀ i ∈ Finset.range (nmod f), (pres.getD i none).isSome → kindOf f i = 0 := by
    intro i _ h
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.1 h
    exact (hs.conv i pr hpr).2.1
  unfold vOf convDim
  rw [nmod_substCall]
  have e1 : ∑ i ∈ (Finset.range (nmod f)).filter (fun i => kindOf (substCall f pres R.r) i = 0),
      (substCall f pres R.r).1.d i =
      ∑ i ∈ (Finset.range (nmod f)).filter (fun i => kindOf f i = 0 ∧ ¬(pres.getD i none).isSome),
        f.1.d i := by
    refine Finset.sum_congr ?_ fun i hi => ?_
    · ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, hk⟩
        rw [kindOf_substCall hi] at hk
        split_ifs at hk with h
        exact ⟨hi, hk, h⟩
      · rintro ⟨hi, hk, h⟩
        refine ⟨hi, ?_⟩
        rw [kindOf_substCall hi]; simp only [h, Bool.false_eq_true, ↓reduceIte, hk]
    · obtain ⟨-, -, h⟩ := Finset.mem_filter.1 hi
      exact dN_none (Option.not_isSome_iff_eq_none.1 h)
  rw [e1]
  have e2 : (Finset.range (nmod f)).filter (fun i => kindOf f i = 0) =
      (Finset.range (nmod f)).filter (fun i => kindOf f i = 0 ∧ ¬(pres.getD i none).isSome) ∪
        (Finset.range (nmod f)).filter (fun i => (pres.getD i none).isSome) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
    constructor
    · rintro ⟨hi, hk⟩
      by_cases h : (pres.getD i none).isSome
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl ⟨hi, hk, h⟩
    · rintro (⟨hi, hk, _⟩ | ⟨hi, h⟩)
      · exact ⟨hi, hk⟩
      · exact ⟨hi, hconv i (Finset.mem_range.2 hi) h⟩
  rw [e2, Finset.sum_union]
  rw [Finset.disjoint_left]
  intro i h1 h2
  exact (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2

/-- **The dimension budget** (elementary: `transport:charge-conversion-dimension-it-removes`, `quadratic:presentation-invariants`). Each converted
module of dimension `e` contributes its own parent class of dimension `n ≤ 3 e ≤ κ e` to
`auxDim` and removes `e` from `v`; the other parent classes are renamed injectively
(`firstAux`), with the same dimensions. -/
theorem subst_dimBudget (hs : SubstHyp R f pres) :
    auxDim (substCall f pres R.r) + R.kap * vOf (substCall f pres R.r) ≤ R.kap * R.d := by
  classical
  set g := substCall f pres R.r with hg
  set A := (Finset.range (nmod f)).filter fun i => kindOf f i = 1 with hAdef
  set C := (Finset.range (nmod f)).filter fun i => (pres.getD i none).isSome with hCdef
  have hconv0 : ∀ i, (pres.getD i none).isSome → kindOf f i = 0 := by
    intro i h
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.1 h
    exact (hs.conv i pr hpr).2.1
  have hnone : ∀ i ∈ A, pres.getD i none = none := by
    intro i hi
    have hk := (Finset.mem_filter.1 hi).2
    by_contra hne
    have := hconv0 i (Option.isSome_iff_ne_none.2 hne)
    omega
  have hAg : (Finset.range (nmod g)).filter (fun i => kindOf g i = 1) = A ∪ C := by
    rw [hg, nmod_substCall]
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, A, C]
    constructor
    · rintro ⟨hi, hk⟩
      rw [kindOf_substCall hi] at hk
      split_ifs at hk with h
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl ⟨hi, hk⟩
    · rintro (⟨hi, hk⟩ | ⟨hi, h⟩)
      · refine ⟨hi, ?_⟩
        rw [kindOf_substCall hi]
        split_ifs with h
        · rfl
        · exact hk
      · exact ⟨hi, by rw [kindOf_substCall hi]; simp only [h, ↓reduceIte]⟩
  have hA : classSup A (parentOf g) g.1.d = auxDim f := by
    rw [auxDim_eq_classSup]
    have h1 : classSup A (parentOf g) g.1.d =
        classSup A (fun i => firstAux f (parentOf f i)) f.1.d := by
      refine classSup_congr (fun i hi => ?_) (fun i hi => dN_none (hnone i hi))
      have hi' : i < f.1.dims.length := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      have hk : kindOf f i = 1 := (Finset.mem_filter.1 hi).2
      show (parentsN f pres).getD i 0 = _
      rw [parentsN_getD hi', hnone i hi]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hk, beq_self_eq_true]
    rw [h1]
    refine classSup_comp fun i hi j hj hij => ?_
    have hi' : i < f.1.dims.length := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have hj' : j < f.1.dims.length := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    have e1 := (firstAux_spec hi' (Finset.mem_filter.1 hi).2).2.2
    have e2 := (firstAux_spec hj' (Finset.mem_filter.1 hj).2).2.2
    rw [← e1, ← e2, hij]
  have hC : classSup C (parentOf g) g.1.d ≤ 3 * convDim f pres := by
    refine (classSup_le_sum _ _ _).trans ?_
    unfold convDim
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, h⟩ := Finset.mem_filter.1 hi
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.1 h
    have e : g.1.d i = pr.n := dN_some (Finset.mem_range.1 hi1) hpr
    rw [e]
    exact (hs.conv i pr hpr).2.2.2.dim_le
  have haux : auxDim g ≤ auxDim f + 3 * convDim f pres := by
    rw [auxDim_eq_classSup, hAg]
    refine (classSup_union_le A C _ _).trans ?_
    rw [hA]
    exact Nat.add_le_add_left hC _
  have hv := subst_v_eq hs
  have hd := hs.pre.dimBudget
  have h3 : 3 * convDim f pres ≤ R.kap * convDim f pres := Nat.mul_le_mul_right _ hs.kap
  calc auxDim g + R.kap * vOf g ≤ auxDim f + R.kap * convDim f pres + R.kap * vOf g := by omega
    _ = auxDim f + R.kap * vOf f := by rw [← hv]; ring
    _ ≤ R.kap * R.d := hd

/-- A homomorphism with the listed values, read in a dimension `b = a`, is trivial at `h` when
every homomorphism with these values in dimension `a` is. -/
theorem hom_eq_one_cast {m p : ℕ} {gens : List (List ℕ)} {vals : List FMat} {b a : ℕ}
    (hb : b = a) {φ : genGroup m gens →* Matrix (Fin b) (Fin b) (ZMod p)}
    (hφ : HomOnGens gens (vals.map (decMat (decFp p) b b)) φ) (h : genGroup m gens)
    (hh : ∀ ψ : genGroup m gens →* Matrix (Fin a) (Fin a) (ZMod p),
      HomOnGens gens (vals.map (decMat (decFp p) a a)) ψ → ψ h = 1) : φ h = 1 := by
  subst hb
  exact hh φ hφ

theorem mem_reduceOption_of_getD {pres : List (Option AuxPres)} {i : ℕ} {pr : AuxPres}
    (hpk : pres.getD i none = some pr) : pr ∈ pres.reduceOption := by
  have hlt : i < pres.length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by omega)] at hpk
    simp at hpk
  have e : pres[i] = some pr := by rw [← List.getD_eq_getElem _ none hlt]; exact hpk
  exact List.reduceOption_mem_iff.2 (e ▸ List.getElem_mem hlt)

/-- **`transport:hereditary` for the substituted call** (elementary: `transport:structural-guarantees-recursive-data`, proof of `transport:hereditary`). The joint image of `H` on the auxiliary modules of the new call is a quotient of the
image of `H` in the product of the old joint auxiliary image and the joint image on the new
auxiliary modules (an element acting trivially on both acts trivially on every auxiliary module
of the new call: the kept auxiliary modules have the old generator matrices, and the converted
ones those of their presentations); both satisfy the bound (`Pre.hered` of `f` and `JointOK`),
and so do direct products (`SecGood.prod`), their subgroups and quotients. In a run of the
weaker kind (`R.weak`) the same argument carries the weaker condition `HeredGood`. -/
theorem subst_hered (hs : SubstHyp R f pres) :
    ∀ ρ, (substCall f pres R.r).1.RepOK (decFp R.p) ρ →
      GroupIso.Deg2.SecGood (GroupIso.Deg2.HeredGood R.weak R.p (R.p ^ (R.Cstar * R.d)))
        (auxImage (substCall f pres R.r) R ρ).range := by
  intro ρ hρ
  have : Fact R.p.Prime := ⟨hs.pre.prime⟩
  obtain ⟨ρf, hρf⟩ := hs.pre.valid.rep
  set α := auxImage f R ρf with hαdef
  let J : Subgroup f.1.H := jointKer R.p f.1.m f.1.gens pres
  have : J.Normal := jointKer_normal R.p f.1.m f.1.gens pres
  let γ : f.1.H →* α.range × (f.1.H ⧸ J) := α.rangeRestrict.prod (QuotientGroup.mk' J)
  have hγ : GroupIso.Deg2.SecGood (GroupIso.Deg2.HeredGood R.weak R.p (R.p ^ (R.Cstar * R.d)))
      γ.range :=
    ((hs.pre.hered ρf hρf).prod (hs.joint.heredGood R.weak R.p)).subgroup γ.range
  refine GroupIso.Deg2.SecGood.of_ker_le γ
    (auxImage (substCall f pres R.r) R ρ) ?_ hγ
  intro h hh
  rw [MonoidHom.mem_ker] at hh
  refine MonoidHom.mem_ker.2 ?_
  have hα : α h = 1 := congrArg Subtype.val (congrArg Prod.fst hh)
  have hJ : h ∈ J := (QuotientGroup.eq_one_iff h).1 (congrArg Prod.snd hh)
  funext i
  have hi : (i : ℕ) < f.1.dims.length := lt_of_lt_of_eq i.2 (nmod_substCall R.r)
  simp only [auxImage, Pi.one_apply]
  erw [MonoidHom.pi_apply]
  split_ifs with hk
  · ext1
    show ρ i h = 1
    have hρi := hρ i (by simpa [substCall, instN, updI, dimsN_length] using hi)
    rcases hpk : pres.getD i none with _ | pr
    · have hφ := homN_kept hs.pre hi hpk hρi
      refine hom_eq_one_cast (dN_none hpk) hφ h fun ψ hψ => ?_
      rw [homOnGens_unique hψ (homF hs.pre hρf hi)]
      have hk' : kindOf f i = 1 := by
        rw [kindOf_substCall hi, hpk] at hk
        simpa using hk
      have := congrFun hα ⟨i, hi⟩
      simp only [hαdef, auxImage, MonoidHom.pi_apply, hk', ↓reduceIte, Pi.one_apply] at this
      exact congrArg Units.val this
    · have hP := (hs.conv i pr hpk).2.2.2
      have hφ := homN_conv hs.pre hi hpk hP.mats_len hρi
      refine hom_eq_one_cast (dN_some hi hpk) hφ h fun ψ hψ => ?_
      have h1 : h ∈ presKer R.p f.1.m f.1.gens pr :=
        Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hJ pr) (mem_reduceOption_of_getD hpk)
      exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h1 ψ) hψ
  · rfl

theorem dotP_lt' {p : ℕ} (hp : 0 < p) (n : ℕ) (r v : FVec) : dotP p n r v < p := by
  unfold dotP
  have : ∀ (l : List ℕ) (a : ℕ), a < p → l.foldl (dotStep p r v) a < p := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons x l ih =>
      intro a _
      refine ih _ ?_
      unfold dotStep md
      simp only [hp, ↓reduceIte]
      exact Nat.mod_lt _ hp
  exact this _ 0 hp

theorem wf_matVecR {p : ℕ} (hp : 0 < p) (R C : ℕ) (A : FMat) (v : FVec) :
    WellFormedVec p 1 R (matVecR p R C A v) := by
  refine ⟨by simp [matVecR], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by
    rw [List.mem_singleton.1 ha]; exact dotP_lt' hp _ _ _⟩

/-- **The new lists are well formed.** -/
theorem subst_reps_wf (hs : SubstHyp R f pres) :
    ∀ rr ∈ repsN f pres, rr.length = (dimsN f pres).length ∧ ∀ i < (dimsN f pres).length,
      WellFormedMat R.p 1 (dN f pres i) (dN f pres i) (rr.getD i []) := by
  intro rr hrr
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hrr
  rw [List.mem_range] at hj
  have hjg : j < f.1.gens.length := by rw [← hs.pre.valid.reps_len]; exact hj
  refine ⟨by simp [dimsN_length], fun i hi => ?_⟩
  rw [dimsN_length] at hi
  rw [getD_map_range _ _ hi]
  have hdeg : f.1.field.deg = 1 := by rw [hs.pre.field]; rfl
  rcases hpk : pres.getD i none with _ | pr
  · simp only [Option.elim]
    rw [dN_none hpk]
    have h1 := hs.pre.valid.reps_wf (f.1.reps.getD j []) (by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    have h2 := h1.2 i hi
    rwa [hdeg, pF_eq hs.pre] at h2
  · simp only [Option.elim]
    rw [dN_some hi hpk]
    have hP := (hs.conv i pr hpk).2.2.2
    exact hP.mats_wf _ (by
      rw [List.getD_eq_getElem _ _ (by rw [hP.mats_len]; exact hjg)]
      exact List.getElem_mem _)

theorem subst_vecs_wf (hs : SubstHyp R f pres) :
    ∀ v ∈ PN f pres R.r ++ NN f pres R.r ++ f.1.c.map (sigV f pres R.r) ++
      [sigV f pres R.r f.1.x, sigV f pres R.r f.1.y], WellFormedVec R.p 1 (DN f pres) v := by
  have : Fact R.p.Prime := ⟨hs.pre.prime⟩
  have hsig : ∀ v, WellFormedVec R.p 1 (DN f pres) (sigV f pres R.r v) := fun v => by
    unfold sigV
    rw [pF_eq hs.pre, newD_eq_DN hs]
    exact wf_matVecR hs.pre.prime.pos _ _ _ _
  intro v hv
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ((hv | hv) | ⟨w, -, rfl⟩) | rfl | rfl
  · unfold PN at hv
    rw [pF_eq hs.pre, newD_eq_DN hs] at hv
    exact FpLA.spanBasis_wellFormed _ _ v hv
  · unfold NN at hv
    rw [pF_eq hs.pre, newD_eq_DN hs] at hv
    exact FpLA.spanBasis_wellFormed _ _ v hv
  · exact hsig w
  · exact hsig _
  · exact hsig _

theorem sum_map_range (g : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The validity budget, from the bookkeeping. -/
theorem subst_budget (hs : SubstHyp R f pres) :
    R.p ^ (dimsN f pres).sum ≤ R.fb := by
  classical
  have hb := GroupIso.Deg2.Alg3.dims_sum_le (subst_bookOK hs)
  have hd := subst_dimBudget hs
  have hsum : (dimsN f pres).sum = ∑ i ∈ Finset.range (nmod (substCall f pres R.r)),
      (substCall f pres R.r).1.d i := by
    rw [nmod_substCall]
    unfold dimsN
    rw [sum_map_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (dN_lt f pres (Finset.mem_range.1 hi)).symm
  rw [hsum]
  have hr := hs.two_le_r
  have hk := hs.kap
  have hle : ∑ i ∈ Finset.range (nmod (substCall f pres R.r)), (substCall f pres R.r).1.d i ≤
      R.r * R.kap * R.d := by
    have h1 : vOf (substCall f pres R.r) ≤ R.r * (R.kap * vOf (substCall f pres R.r)) := by
      calc vOf (substCall f pres R.r) = 1 * (1 * vOf (substCall f pres R.r)) := by ring
        _ ≤ R.r * (R.kap * vOf (substCall f pres R.r)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    calc _ ≤ vOf (substCall f pres R.r) + R.r * auxDim (substCall f pres R.r) := hb
      _ ≤ R.r * (auxDim (substCall f pres R.r) + R.kap * vOf (substCall f pres R.r)) := by
          rw [Nat.mul_add]; omega
      _ ≤ R.r * (R.kap * R.d) := Nat.mul_le_mul_left _ hd
      _ = R.r * R.kap * R.d := by ring
  exact (Nat.pow_le_pow_right (by have := hs.bounds.two_le_p; omega) hle).trans hs.bounds.pd_fb

/-- **The transporter is unchanged** (`transport:preimage-quotient`). -/
theorem tr_substCall (hs : SubstHyp R f pres) : tr (substCall f pres R.r) R.m = tr f R.m := by
  obtain ⟨⟨⟨p0, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hs.pre.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hs.pre.m_eq
  dsimp only at hm
  subst hm
  have : Fact R.p.Prime := ⟨hs.pre.prime⟩
  exact pull_trans (substPullHyp hs) hs.pre.valid (substRep hs)

/-- **`m` is unchanged.** -/
theorem mOf_substCall (hs : SubstHyp R f pres) : mOf (substCall f pres R.r) = mOf f := by
  obtain ⟨⟨⟨p0, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hs.pre.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have : Fact R.p.Prime := ⟨hs.pre.prime⟩
  have h := pull_finrank (substPullHyp hs)
  unfold mOf
  convert h using 3 <;> rfl

end Proved

theorem length_spanBasis_le {p : ℕ} [Fact p.Prime] (n : ℕ) (vs : List FVec) :
    (FpLA.spanBasis p n vs).length ≤ n := by
  have h := (FpLA.spanBasis_linearIndependent (p := p) n vs).fintype_card_le_finrank
  simpa using h

theorem firstAux_le (ν : ℕ) : firstAux f ν < f.1.dims.length ∨ firstAux f ν = 0 := by
  unfold firstAux
  by_cases h : 0 < ((List.range f.1.dims.length).filter fun k =>
      f.2.1.getD k 0 == 1 && f.2.2.2.1.getD k 0 == ν).length
  · left
    rw [List.getD_eq_getElem _ _ h]
    exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem h)).1
  · right
    rw [List.getD_eq_default _ _ (by omega)]

/-- **The size bounds of the substituted call** (`quadratic:presentation-invariants`). The generators,
translations, tensor shape and twists are those of `f`, the number of modules is that of `f`, `N`
and `P` are bases of subspaces of the new tensor module, and the new parents are module
indices. -/
theorem subst_sizeOK (hs : SubstHyp R f pres) : SizeOK (substCall f pres R.r) R := by
  have : Fact R.p.Prime := ⟨hs.pre.prime⟩
  have hsz := hs.pre.size
  refine ⟨hsz.gens, by simpa [substCall, instN, updI] using hsz.c_len, hsz.shape, ?_, hsz.twist,
    ?_, ?_, ?_⟩
  · rw [nmod_substCall]; exact hsz.nmod
  · show (NN f pres R.r).length ≤ DN f pres + R.L
    unfold NN
    rw [pF_eq hs.pre, newD_eq_DN hs]
    exact (length_spanBasis_le _ _).trans (Nat.le_add_right _ _)
  · show (PN f pres R.r).length ≤ DN f pres + R.L
    unfold PN
    rw [pF_eq hs.pre, newD_eq_DN hs]
    exact (length_spanBasis_le _ _).trans (Nat.le_add_right _ _)
  · intro i hi
    have hn := hsz.nmod
    simp only [substCall, parentsN, List.mem_map, List.mem_range] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    unfold nmod at hn
    split_ifs
    · omega
    · rcases firstAux_le (f := f) (f.2.2.2.1.getD k 0) with h | h <;> omega
    · omega

theorem length_le_sum_of_pos (l : List ℕ) (h : ∀ s ∈ l, 0 < s) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.sum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    omega

/-- **The charge of the conversion** (`transport:charge-conversion-dimension-it-removes`). The positions and tensor shape are
unchanged; a converted module of dimension `e` occurs in at most `r` positions with
`|bs| ≤ n ≤ 3 e` summands, and a fixed symbol `⊥_j` can only disappear (a converted factor was
active), so `b' ≤ b + 3 r c`. -/
theorem subst_b_le (hs : SubstHyp R f pres) :
    bnum (substCall f pres R.r) ≤ bnum f + 3 * R.r * convDim f pres := by
  classical
  show bnumL R.r (instN f pres R.r, book0 f pres) ≤ _
  rw [bnumL_eq, hs.pre.bnum_eq]
  set g : CallSt := (instN f pres R.r, book0 f pres) with hg
  have hn : nmod g = nmod f := by simp [g, nmod, instN, updI, dimsN_length]
  have hconv0 : ∀ i, (pres.getD i none).isSome → kindOf f i = 0 := by
    intro i h
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.1 h
    exact (hs.conv i pr hpr).2.1
  have hkind : ∀ k, kindOf g k = 0 → kindOf f k = 0 := by
    intro k hk
    by_cases hkn : k < nmod f
    · have e : kindOf g k = if (pres.getD k none).isSome then 1 else kindOf f k := kindsN_getD hkn
      rw [e] at hk
      split_ifs at hk with h
      exact hk
    · unfold kindOf
      rw [List.getD_eq_default _ _ (by rw [hs.pre.book.kind_len]; omega)]
  have hbot : ∀ j, botAt g j → botAt f j := by
    rintro j ⟨c, hc, h | ⟨t, ht, hp, hk⟩⟩
    · exact ⟨c, hc, Or.inl h⟩
    · exact ⟨c, hc, Or.inr ⟨t, ht, hp, hkind _ hk⟩⟩
  set B := (Finset.range (nmod f)).filter fun i => (pres.getD i none).isSome
  have hB : ∑ i ∈ B, (blocksOf g i).length ≤ 3 * convDim f pres := by
    unfold convDim
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, h⟩ := Finset.mem_filter.1 hi
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.1 h
    have hP := (hs.conv i pr hpr).2.2.2
    have e : blocksOf g i = pr.bs := by
      show (blocksN f pres).getD i [] = _
      rw [blocksN_getD (Finset.mem_range.1 hi1), hpr]; rfl
    rw [e]
    calc pr.bs.length ≤ pr.bs.sum := length_le_sum_of_pos _ hP.bs_pos
      _ = pr.n := hP.bs_sum
      _ ≤ 3 * f.1.d i := hP.dim_le
  have key : ∀ j, (∑ i ∈ (Finset.range (nmod g)).filter (fun i => kindOf g i = 1 ∧ usedAt g i j),
      (blocksOf g i).length) + (if botAt g j then 1 else 0) ≤
      ((∑ i ∈ (Finset.range (nmod f)).filter (fun i => kindOf f i = 1 ∧ usedAt f i j),
        (blocksOf f i).length) + (if botAt f j then 1 else 0)) + 3 * convDim f pres := by
    intro j
    have hsub : (Finset.range (nmod g)).filter (fun i => kindOf g i = 1 ∧ usedAt g i j) ⊆
        (Finset.range (nmod f)).filter (fun i => kindOf f i = 1 ∧ usedAt f i j) ∪ B := by
      intro i hi
      obtain ⟨hi1, hk, hu⟩ := Finset.mem_filter.1 hi
      rw [hn] at hi1
      have e : kindOf g i = if (pres.getD i none).isSome then 1 else kindOf f i :=
        kindsN_getD (Finset.mem_range.1 hi1)
      by_cases h : (pres.getD i none).isSome
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi1, h⟩)
      · rw [e] at hk
        simp only [h, Bool.false_eq_true, ↓reduceIte] at hk
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi1, hk, hu⟩)
    have h1 := Finset.sum_le_sum_of_subset (f := fun i => (blocksOf g i).length) hsub
    have h2 := Finset.sum_union_inter
      (s₁ := (Finset.range (nmod f)).filter (fun i => kindOf f i = 1 ∧ usedAt f i j)) (s₂ := B)
      (f := fun i => (blocksOf g i).length)
    have h3 : ∑ i ∈ (Finset.range (nmod f)).filter (fun i => kindOf f i = 1 ∧ usedAt f i j),
        (blocksOf g i).length =
        ∑ i ∈ (Finset.range (nmod f)).filter (fun i => kindOf f i = 1 ∧ usedAt f i j),
        (blocksOf f i).length := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hk, -⟩ := Finset.mem_filter.1 hi
      have hnc : (pres.getD i none) = none := by
        by_contra hne
        have := hconv0 i (Option.isSome_iff_ne_none.2 hne)
        omega
      show ((blocksN f pres).getD i []).length = _
      rw [blocksN_getD (Finset.mem_range.1 hi1), hnc]; rfl
    have h4 : (if botAt g j then 1 else 0) ≤ (if botAt f j then 1 else 0) := by
      split_ifs with ha hb <;> first | omega | exact absurd (hbot j ha) hb
    omega
  calc ∑ j ∈ Finset.range R.r, ((∑ i ∈ (Finset.range (nmod g)).filter
        (fun i => kindOf g i = 1 ∧ usedAt g i j), (blocksOf g i).length) +
        if botAt g j then 1 else 0)
      ≤ ∑ j ∈ Finset.range R.r, (((∑ i ∈ (Finset.range (nmod f)).filter
        (fun i => kindOf f i = 1 ∧ usedAt f i j), (blocksOf f i).length) +
        if botAt f j then 1 else 0) + 3 * convDim f pres) := Finset.sum_le_sum fun j _ => key j
    _ = bDef f R.r + 3 * R.r * convDim f pres := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
        unfold bDef
        ring

/-! ### The specification -/

/-- **The promises of the substituted instance.** -/
theorem subst_valid (hs : SubstHyp R f pres) :
    (substCall f pres R.r).1.ValidOver (decFp R.p) R.r := by
  have : Fact R.p.Prime := ⟨hs.pre.prime⟩
  have hP := substPullHyp hs
  have hv := hs.pre.valid
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hdeg : f.1.field.deg = 1 := by rw [hs.pre.field]; rfl
  have hpf := pF_eq hs.pre
  refine ⟨hv.perms, ?_, ?_, substRep hs, ?_, hv.degree, ?_, pull_P_le_N hP hv,
    fun ρ' hρ' h => pull_invariant hP hv hρ hρ' h,
    fun ρ' hρ' => ⟨_, pull_cocycle hP hρ hρ' (hv.cocycle ρ hρ).choose_spec⟩,
    pull_x_mem hP hv, pull_y_mem hP hv, ?_⟩
  · show (repsN f pres).length = f.1.gens.length
    simp [repsN, hv.reps_len]
  · intro rr hrr
    have := subst_reps_wf hs rr hrr
    show rr.length = (dimsN f pres).length ∧ ∀ i < (dimsN f pres).length,
      WellFormedMat f.1.field.p f.1.field.deg (dN f pres i) (dN f pres i) (rr.getD i [])
    rw [hdeg, hpf]; exact this
  · intro c hc x hx
    show x.idx < (dimsN f pres).length
    rw [dimsN_length]; exact hv.factors c hc x hx
  · intro v hv'
    show WellFormedVec f.1.field.p f.1.field.deg (DN f pres) v
    rw [hdeg, hpf]; exact subst_vecs_wf hs v hv'
  · show f.1.field.p ^ (f.1.field.deg * (dimsN f pres).sum) ≤ f.1.budget
    rw [hdeg, hpf, one_mul, hs.pre.budget]; exact subst_budget hs

/-- **The substitution is correct.** -/
theorem substOK (hs : SubstHyp R f pres) : SubstOK R f pres (substCall f pres R.r) where
  pre :=
    { prime := hs.pre.prime
      field := hs.pre.field
      m_eq := hs.pre.m_eq
      budget := hs.pre.budget
      valid := subst_valid hs
      book := subst_bookOK hs
      aux := subst_auxOK hs
      dimBudget := subst_dimBudget hs
      hered := subst_hered hs
      size := subst_sizeOK hs
      bnum_eq := by
        show bnumL R.r (instN f pres R.r, book0 f pres) = _
        rw [bnumL_eq]; rfl
      d_eq := hs.pre.d_eq }
  gens_eq := rfl
  deg_eq := rfl
  tr_eq := tr_substCall hs
  m_eq := mOf_substCall hs
  nmod_eq := nmod_substCall R.r
  kept := fun i hi hpk => by
    refine ⟨by rw [kindOf_substCall hi, hpk]; rfl, dN_none hpk, fun j hj => ?_⟩
    show ((repsN f pres).getD j []).getD i [] = _
    rw [repsN_getD hs.pre hj hi, hpk]; rfl
  conv := fun i hi hsome => by rw [kindOf_substCall hi]; simp only [hsome, ↓reduceIte]
  v_eq := subst_v_eq hs
  b_le := subst_b_le hs

end GroupIso.Deg2.W3Convert
