import GroupIso.Deg2.Alg3.StabValid
import GroupIso.Cited.Algorithmic.Sims71

/-!
# Step R3(b): the set stabilizer and the transversal (`sel_stab`)

`rewrite:step-evaluate` (step R3(b) of `rewrite:common-algorithm`), with the index sets of `transport:selected-coordinates-splitting-parameter`, `group:small-subset` (`GroupIso.GroupIsoSec.group_small_subset`) and
the succinct generating sets of `struct:permutation-operations` (`Cited.sims71_succinctGens`).

On a valid call, `stabAlg` (`Deg2/Alg3/StabAlg.lean`) chooses `i` with maximal `b_i` and
`A ⊆ I_i` with `|A| = ⌊b_i/2⌋`, and computes:

* generators of the set stabilizer `H_A`: the generators of the setwise transporter of `A` onto
  itself, made succinct (`stab_ans`, `stabIn_of`);
* a transversal of `H_A` in `H`: for each subset `B ⊆ I_i` of size `⌊b_i/2⌋` (a bit mask), the
  witness of the setwise transporter of `A` onto `B`, when it is nonempty (`cover_of`). There are
  at most `2^{b_i}` of them.

* `stabAlg_ok`: the specification `StabOut`;
* `sel_stab` (proved): the statement of `GroupIso.Deg2.Alg2.sel_stab`.
-/

namespace GroupIso.Deg2.Alg3.Stab

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.GroupIsoSec.SmallSubsetAlg Turing.MultiTapeTM

/-- The specification of the setwise transporter `group:small-subset` on tuples. -/
def SsOK (ssT : Tup → TransOut) : Prop :=
  ∀ t : Tup, (SmallSubsetInst.equivTuple.symm t).Valid →
    (SmallSubsetInst.equivTuple.symm t).Spec (ssT t)

/-- `h` maps the first `k` label indices onto themselves. -/
def InStab {G : Type*} [Group G] {n : ℕ} (φ : G →* Equiv.Perm (Fin n)) (k : ℕ) (h : G) : Prop :=
  ∀ t : Fin n, (t : ℕ) < k ↔ (φ h t : ℕ) < k

theorem InStab.one {G : Type*} [Group G] {n : ℕ} (φ : G →* Equiv.Perm (Fin n)) (k : ℕ) :
    InStab φ k 1 := fun t => by simp

theorem InStab.mul_iff {G : Type*} [Group G] {n : ℕ} {φ : G →* Equiv.Perm (Fin n)} {k : ℕ}
    {g : G} (hg : InStab φ k g) (h : G) : InStab φ k (g * h) ↔ InStab φ k h := by
  unfold InStab
  refine forall_congr' fun t => ?_
  rw [map_mul, Equiv.Perm.mul_apply, ← hg]

theorem lblSet_fst {f : CallSt} {i μ α : ℕ} (hl : (μ, α) ∈ lblSet f i) (hμ : μ < nmod f) :
    kindOf f μ = 1 ∧ usedAt f μ i ∧ α < (blocksOf f μ).length := by
  classical
  simp only [lblSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
    Finset.mem_image] at hl
  rcases hl with ⟨μ', ⟨-, hk', hu'⟩, α', hα', he⟩ | hb
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hk', hu', hα'⟩
  · split_ifs at hb
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hb; omega
    · simp at hb

theorem length_flatMap_le {α β : Type*} (l : List α) (g : α → List β) (h : ∀ a ∈ l, (g a).length ≤ 1) :
    (l.flatMap g).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := h a (List.mem_cons_self ..)
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

theorem witOut_some (w : List ℕ) (gs : List (List ℕ)) : witOut (some (w, gs)) = [w] := rfl

theorem witOut_none : witOut none = [] := rfl

/-- The coset representatives computed by `stabAlg`. -/
def repsOut (ssT : Tup → TransOut) (r : ℕ) (f : CallSt) : List (List ℕ) :=
  (masksOf r f).flatMap fun M => witOut (ssT (ssIn r f (bitsBelow (lblOf r f).length M)))

theorem mem_masksOf {r : ℕ} {f : CallSt} {M : ℕ} :
    M ∈ masksOf r f ↔ M < capOf f ∧ popc (lblOf r f).length M = (lblOf r f).length / 2 ∧
      popc M M = popc (lblOf r f).length M := by
  simp [masksOf]

theorem masksOf_length_le (r : ℕ) (f : CallSt) : (masksOf r f).length ≤ 2 ^ (lblOf r f).length := by
  classical
  have hnd : (masksOf r f).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  calc (masksOf r f).toFinset.card ≤ (Finset.range (2 ^ (lblOf r f).length)).card := by
        refine Finset.card_le_card fun M hM => ?_
        rw [List.mem_toFinset, mem_masksOf] at hM
        exact Finset.mem_range.2 (lt_two_pow_of_popc hM.2.2)
    _ = _ := Finset.card_range _

theorem repsOut_length_le (ssT : Tup → TransOut) (r : ℕ) (f : CallSt) :
    (repsOut ssT r f).length ≤ 2 ^ (lblOf r f).length := by
  refine (length_flatMap_le _ _ fun M _ => ?_).trans (masksOf_length_le r f)
  rcases ssT (ssIn r f (bitsBelow (lblOf r f).length M)) with _ | ⟨w, gs⟩
  · simp [witOut_none]
  · simp [witOut_some]

/-- **The labels `A` are mapped into `A` by `H_A`** (`StabIn`, `rewrite:step-evaluate`): an element
mapping the first `⌊b_i/2⌋` label indices onto themselves maps each block with a label in `A`
onto a block with a label in `A`. -/
theorem stabIn_of {R : RootPar} {f : CallSt} (hf : Pre f R) {r : ℕ} (hr : 0 < r)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) {φ : f.1.H →* Equiv.Perm (Fin (lblOf r f).length)}
    (hφL : ∀ h (t : Fin (lblOf r f).length),
      (lblOf r f)[(φ h t : ℕ)] = lact R.p ρ h (lblOf r f)[(t : ℕ)])
    {gA : List (List ℕ)}
    (hA : ∀ h : f.1.H, h.1 ∈ genGroup f.1.m gA → InStab φ ((lblOf r f).length / 2) h) :
    StabIn f R (selPos r f) ((lblOf r f).take ((lblOf r f).length / 2)) gA := by
  intro ρ' hρ' h hh μ α hmem hμ hk _
  obtain rfl : ρ' = ρ := rep_unique hρ' hρ
  obtain ⟨t, ht, hLt⟩ := List.mem_take_iff_getElem.1 hmem
  have htL : t < (lblOf r f).length := lt_of_lt_of_le ht (min_le_right _ _)
  have htk : t < (lblOf r f).length / 2 := lt_of_lt_of_le ht (min_le_left _ _)
  have hlt : (φ h ⟨t, htL⟩ : ℕ) < (lblOf r f).length / 2 := (hA h hh ⟨t, htL⟩).1 htk
  have hL := hφL h ⟨t, htL⟩
  have hmemS : (μ, α) ∈ lblSet f (selPos r f) := (mem_lblOf hr _).1 (hLt ▸ List.getElem_mem htL)
  obtain ⟨-, -, hα⟩ := lblSet_fst hmemS hμ
  have hc : (μ, α).1 < nmod f ∧ kindOf f (μ, α).1 = 1 ∧ (μ, α).2 < (blocksOf f (μ, α).1).length :=
    ⟨hμ, hk, hα⟩
  have hlact : lact R.p ρ' h (μ, α) = (μ, bimg R.p ρ' μ h α) := by
    unfold lact; rw [ite_eq_left hc]
  refine ⟨bimg R.p ρ' μ h α, ?_, (bimg_spec hf hρ hμ hk h hα).2⟩
  rw [List.mem_take_iff_getElem]
  refine ⟨φ h ⟨t, htL⟩, lt_min hlt (φ h ⟨t, htL⟩).2, ?_⟩
  rw [hL]
  simp only [hLt, hlact]

section Core

variable {ssT : Tup → TransOut} (hss : SsOK ssT) {R : RootPar} {f : CallSt} (hf : Pre f R)
  {r : ℕ} (hr : 0 < r) {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
  (hρ : f.1.RepOK (decFp R.p) ρ) {φ : f.1.H →* Equiv.Perm (Fin (lblOf r f).length)}
  (hφ : ∀ B, (ssI r f B).ActOK φ) (hB : R.Bounds) (hr1 : 1 ≤ R.r)
include hss hf hr hρ hφ hB hr1

/-- **The stabilizer of `A`** (`rewrite:step-evaluate`): the setwise transporter of `A` onto itself
is nonempty, and its generators generate `H_A`. -/
theorem stab_ans : ∃ w gs, ssT (ssIn r f (List.range ((lblOf r f).length / 2))) = some (w, gs) ∧
    ∃ gs' : List (Equiv.Perm (Fin f.1.m)), List.Forall₂ (PermRep f.1.m) gs gs' ∧
      (∀ g ∈ gs', g ∈ f.1.H) ∧
      ∀ h : f.1.H, h.1 ∈ Subgroup.closure {g | g ∈ gs'} ↔ InStab φ ((lblOf r f).length / 2) h := by
  set k := (lblOf r f).length / 2
  have hv := ssI_valid hf hr hρ hB hr1 (B := List.range k) List.nodup_range
    (fun x hx => (List.mem_range.1 hx).trans_le (Nat.div_le_self _ _)) (List.length_range)
  have hspec := hss _ hv φ (hφ _)
  have hT : ∀ g : f.1.H, g.1 ∈ (ssI r f (List.range k)).Trans φ ↔ InStab φ k g := fun g => by
    constructor
    · rintro ⟨g', hg', h⟩
      have : g' = g := Subtype.ext hg'
      subst this
      intro t
      have := h t
      change (t : ℕ) ∈ List.range k ↔ (φ g' t : ℕ) ∈ List.range k at this
      simpa only [List.mem_range] using this
    · intro h
      refine ⟨g, rfl, fun t => ?_⟩
      change (t : ℕ) ∈ List.range k ↔ (φ g t : ℕ) ∈ List.range k
      simpa only [List.mem_range] using h t
  rcases ho : ssT (ssIn r f (List.range k)) with _ | ⟨w, gs⟩
  · exfalso
    rw [ho] at hspec
    exact hspec 1 (one_mem _) ((hT 1).2 (InStab.one φ k))
  · rw [ho] at hspec
    obtain ⟨w', -, hwΓ, hwT, gs', hgs, hgsΓ, hcl⟩ := hspec
    refine ⟨w, gs, rfl, gs', hgs, hgsΓ, fun h => ?_⟩
    let g0 : f.1.H := ⟨w', hwΓ⟩
    have hw0 : InStab φ k g0 := (hT g0).1 hwT
    refine (hcl h.1).trans ?_
    rw [← (InStab.mul_iff hw0 h)]
    exact ⟨fun ⟨_, hh⟩ => (hT (g0 * h)).1 hh, fun hh => ⟨h.2, (hT (g0 * h)).2 hh⟩⟩

/-- **The representatives lie in `H`.** -/
theorem repsOut_mem : ∀ l ∈ repsOut ssT r f, ∃ σ, PermRep f.1.m l σ ∧ σ ∈ f.1.H := by
  intro l hl
  obtain ⟨M, hM, hlM⟩ := List.mem_flatMap.1 hl
  obtain ⟨-, hpk, -⟩ := mem_masksOf.1 hM
  have hv := ssI_valid hf hr hρ hB hr1 (B := bitsBelow (lblOf r f).length M) (bitsBelow_nodup _ _)
    (fun x hx => (mem_bitsBelow.1 hx).1) hpk
  have hspec := hss _ hv φ (hφ _)
  rcases ho : ssT (ssIn r f (bitsBelow (lblOf r f).length M)) with _ | ⟨w, gs⟩
  · rw [ho, witOut_none] at hlM; simp at hlM
  · rw [ho, witOut_some, List.mem_singleton] at hlM
    subst hlM
    rw [ho] at hspec
    obtain ⟨w', hw, hwΓ, -⟩ := hspec
    exact ⟨w', hw, hwΓ⟩

/-- **The representatives cover `H` modulo `H_A`** (`rewrite:step-evaluate`): for `g ∈ H`, the subset
`B = g A` is a bit mask of `masksOf`, and the witness `w` of the setwise transporter of `A` onto
`B` has `w⁻¹ g ∈ H_A`. -/
theorem cover_of {gA : List (List ℕ)}
    (hgA : ∀ h : f.1.H, InStab φ ((lblOf r f).length / 2) h → h.1 ∈ genGroup f.1.m gA) :
    ∀ g ∈ f.1.H, ∃ j < (repsOut ssT r f).length, ∃ σ,
      PermRep f.1.m ((repsOut ssT r f).getD j []) σ ∧ σ⁻¹ * g ∈ genGroup f.1.m gA := by
  classical
  intro g hg
  have hkb : (lblOf r f).length / 2 ≤ (lblOf r f).length := Nat.div_le_self _ _
  let gH : f.1.H := ⟨g, hg⟩
  set Lm := (List.range (lblOf r f).length).filter fun j => decide (∃ t : Fin (lblOf r f).length, (t : ℕ) < (lblOf r f).length / 2 ∧ (φ gH t : ℕ) = j)
  have hsorted : Lm.SortedLT := ((List.pairwise_lt_range).filter _).sortedLT
  have hmemLm : ∀ j, j ∈ Lm ↔ ∃ t : Fin (lblOf r f).length, (t : ℕ) < (lblOf r f).length / 2 ∧ (φ gH t : ℕ) = j := fun j => by
    simp only [Lm, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨t, -, rfl⟩ := h; exact (φ gH t).2, h⟩⟩
  have hsub : ∀ j ∈ Lm, j < (lblOf r f).length := fun j hj => by
    obtain ⟨t, -, rfl⟩ := (hmemLm j).1 hj; exact (φ gH t).2
  have hgP : ∀ t : Fin (lblOf r f).length, (t : ℕ) < (lblOf r f).length / 2 ↔ (φ gH t : ℕ) ∈ Lm := fun t => by
    rw [hmemLm]
    refine ⟨fun h => ⟨t, h, rfl⟩, fun ⟨t', ht', he⟩ => ?_⟩
    have : t' = t := (φ gH).injective (Fin.ext he)
    rwa [← this]
  have hlen : Lm.length = (lblOf r f).length / 2 := by
    let ψ : ℕ → ℕ := fun t => if h : t < (lblOf r f).length then (φ gH ⟨t, h⟩ : ℕ) else 0
    have hfin : Lm.toFinset = (Finset.range ((lblOf r f).length / 2)).image ψ := by
      ext j
      simp only [List.mem_toFinset, hmemLm, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, by simp [ψ, t.2]⟩
      · rintro ⟨t, ht, rfl⟩
        have htb : t < (lblOf r f).length := lt_of_lt_of_le ht hkb
        exact ⟨⟨t, htb⟩, ht, by simp [ψ, htb]⟩
    have hinj : Set.InjOn ψ (Finset.range ((lblOf r f).length / 2) : Set ℕ) := by
      intro t1 h1 t2 h2 he
      have h1b : t1 < (lblOf r f).length := lt_of_lt_of_le (Finset.mem_range.1 h1) hkb
      have h2b : t2 < (lblOf r f).length := lt_of_lt_of_le (Finset.mem_range.1 h2) hkb
      simp only [ψ, h1b, h2b, dite_true] at he
      exact congrArg Fin.val ((φ gH).injective (Fin.ext he))
    rw [← List.toFinset_card_of_nodup hsorted.nodup, hfin, Finset.card_image_of_injOn hinj,
      Finset.card_range]
  obtain ⟨hbits, hMlt, hpopc⟩ := mask_of_sorted hsorted hsub
  set M := (Lm.map (2 ^ ·)).sum
  have hcap : 2 ^ (lblOf r f).length ≤ capOf f := by
    rw [length_lblOf hr]; exact two_pow_le_capOf hf hB hr1 _
  have hM : M ∈ masksOf r f := by
    rw [mem_masksOf]
    refine ⟨hMlt.trans_le hcap, ?_, hpopc⟩
    unfold popc; rw [hbits, hlen]
  have hv := ssI_valid hf hr hρ hB hr1 (B := bitsBelow (lblOf r f).length M) (by rw [hbits]; exact hsorted.nodup)
    (by rw [hbits]; exact hsub) (by rw [hbits, hlen])
  have hspec := hss _ hv φ (hφ _)
  have hgT : g ∈ (ssI r f (bitsBelow (lblOf r f).length M)).Trans φ := ⟨gH, rfl, fun t => by
    change (t : ℕ) ∈ List.range ((lblOf r f).length / 2) ↔ (φ gH t : ℕ) ∈ bitsBelow (lblOf r f).length M
    rw [hbits, List.mem_range]; exact hgP t⟩
  rcases ho : ssT (ssIn r f (bitsBelow (lblOf r f).length M)) with _ | ⟨w, gs⟩
  · rw [ho] at hspec; exact absurd hgT (hspec g hg)
  · rw [ho] at hspec
    obtain ⟨w', hw, hwΓ, hwT, -⟩ := hspec
    obtain ⟨gw, hgw, hgwP⟩ := hwT
    let gw' : f.1.H := ⟨gw.1, gw.2⟩
    have hgwP' : ∀ t : Fin (lblOf r f).length, (t : ℕ) < (lblOf r f).length / 2 ↔ (φ gw' t : ℕ) ∈ Lm := fun t => by
      have := hgwP t
      change (t : ℕ) ∈ List.range ((lblOf r f).length / 2) ↔ (φ gw' t : ℕ) ∈ bitsBelow (lblOf r f).length M at this
      rwa [hbits, List.mem_range] at this
    have hstab : InStab φ ((lblOf r f).length / 2) (gw'⁻¹ * gH) := fun t => by
      rw [map_mul, Equiv.Perm.mul_apply]
      have h1 := hgwP' ((φ gw'⁻¹) (φ gH t))
      have key : (φ gw') ((φ gw'⁻¹) (φ gH t)) = φ gH t := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
      rw [key] at h1
      rw [hgP t, h1]
    have hmem := hgA _ hstab
    have hwreps : w ∈ repsOut ssT r f :=
      List.mem_flatMap.2 ⟨M, hM, by rw [ho, witOut_some]; exact List.mem_singleton_self _⟩
    obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.1 hwreps
    let w'' : Equiv.Perm (Fin f.1.m) := w'
    refine ⟨j, hj, w'', by rw [List.getD_eq_getElem _ _ hj, hjw]; exact hw, ?_⟩
    have he : (gw'⁻¹ * gH).1 = w''⁻¹ * g := by
      have hw' : (gw' : Equiv.Perm (Fin f.1.m)) = w'' := hgw
      rw [Subgroup.coe_mul, Subgroup.coe_inv, hw']
    rw [← he]; exact hmem

end Core

/-- **Correctness of `stabAlg`** (`rewrite:step-evaluate`): on a valid call, the output satisfies
`StabOut`. -/
theorem stabAlg_ok {ssT : Tup → TransOut} (hss : SsOK ssT) {sg : ℕ × List (List ℕ) → List ℕ}
    (hsg : SgOK sg) {R : RootPar} (hr1 : 1 ≤ R.r) (hB : R.Bounds) {f : CallSt} (hf : Pre f R) :
    StabOut R f (stabAlg ssT sg R.r f) := by
  obtain ⟨r', p', m', d', L', fb', kap', cstab', Cstar', wk⟩ := R
  have hm : f.1.m = m' := hf.m_eq
  subst hm
  have hr : 0 < r' := hr1
  obtain ⟨ρ, hρ⟩ := hf.valid.rep
  obtain ⟨φ, hφL, hφ⟩ := exists_actOK hf hr hρ
  obtain ⟨w0, gs0, ho, gs0', hgs0, hgs0Γ, hcl⟩ := stab_ans hss hf hr hρ hφ hB hr1
  have hout : stabAlg ssT sg r' f = (selPos r' f, (lblOf r' f).take ((lblOf r' f).length / 2),
      compress sg f.1.m gs0, repsOut ssT r' f) := by
    unfold stabAlg; rw [ho]; rfl
  rw [hout]
  obtain ⟨hgA_sub, hgA_gen, hgA_len⟩ :=
    compress_spec hsg (GroupIso.Deg2.Alg.permsOK_of_forall₂ hgs0)
  have hgen : ∀ h : f.1.H, h.1 ∈ genGroup f.1.m (compress sg f.1.m gs0) ↔
      InStab φ ((lblOf r' f).length / 2) h := fun h => by
    rw [hgA_gen, ← closure_eq_genGroup hgs0]; exact hcl h
  have hcov := cover_of hss hf hr hρ hφ hB hr1 (gA := compress sg f.1.m gs0)
    (fun h hh => (hgen h).2 hh)
  obtain ⟨hi_lt, hi_max⟩ := selPos_spec f hr
  refine ⟨hi_lt, hi_max, fun l hl => (mem_lblOf hr l).1 (List.mem_of_mem_take hl),
    (lblOf_nodup hr).sublist (List.take_sublist _ _), ?_,
    fun l hl => GroupIso.Deg2.Alg.permsOK_of_forall₂ hgs0 l (hgA_sub l hl),
    fun l hl σ hσ => hgs0Γ σ (mem_of_forall₂ hgs0 (hgA_sub l hl) hσ),
    hgA_len.trans (Nat.mul_le_mul hB.m_le hB.m_le),
    stabIn_of hf hr hρ hφL (fun h hh => (hgen h).1 hh), ?_,
    repsOut_mem hss hf hr hρ hφ hB hr1, hcov, ?_⟩
  · rw [List.length_take, min_eq_left (Nat.div_le_self _ _), length_lblOf hr]
  · obtain ⟨j, hj, -⟩ := hcov 1 (one_mem _)
    exact List.ne_nil_of_length_pos (lt_of_le_of_lt (Nat.zero_le _) hj)
  · exact (repsOut_length_le ssT r' f).trans (by rw [length_lblOf hr])

end GroupIso.Deg2.Alg3.Stab

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.GroupIsoSec.SmallSubsetAlg Turing.MultiTapeTM
open Stab

/-- **The set stabilizer and the transversal** (step R3(b) of `rewrite:common-algorithm`, `rewrite:step-evaluate`; the statement of `GroupIso.Deg2.Alg2.sel_stab`). On a call with `b ≥ 3r`: the
position `i` with maximal `b_i = |I_i|`, the first `⌊b_i/2⌋` labels `A` of `I_i`, at most `L²`
generators of the set stabilizer `H_A` (from `group:small-subset`, made succinct by
`sims71_succinctGens`), and a left transversal of `H_A` in `H` with at most `2^{b_i}` elements (one
setwise transporter of `A` onto each `⌊b_i/2⌋`-subset of `I_i`, `transport:balanced`). -/
theorem sel_stab (r : ℕ) (hr : 2 ≤ r) : ∃ stab : CallSt → StabData,
    ComputableInPolyTime stab encCallSt encStab ∧
    ∀ R : RootPar, R.r = r → R.Bounds → ∀ f, Pre f R → 3 * r ≤ bnum f → StabOut R f (stab f) := by
  obtain ⟨ss, hssPT, hssS⟩ := GroupIso.GroupIsoSec.group_small_subset
  obtain ⟨sgA, hsgPT, hsgS⟩ := Cited.sims71_succinctGens
  let ssT : Tup → TransOut := fun t => ss (SmallSubsetInst.equivTuple.symm t)
  let sg : ℕ × List (List ℕ) → List ℕ := fun p => sgA ⟨p.1, p.2⟩
  have hmk : ComputableInPolyTime (fun t : Tup => SmallSubsetInst.equivTuple.symm t) encTup
      SmallSubsetInst.enc := ComputableInPolyTime.of_eq fun _ => rfl
  have hssT : ComputableInPolyTime ssT encTup QTMTInst.encOut := hssPT.comp hmk
  have hmkSg : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp))
      (encPair encUnary encPermLs) PermGrp.enc := ComputableInPolyTime.of_eq fun _ => rfl
  have hsg : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary) :=
    hsgPT.comp hmkSg
  have hsgOK : SgOK sg := fun m gs hgs => hsgS ⟨m, gs⟩ hgs
  have hssOK : SsOK ssT := fun t hv => hssS _ hv
  refine ⟨stabAlg ssT sg r, stabAlg_polyTime hssT hsg r, fun R hR hB f hf _ => ?_⟩
  subst hR
  exact stabAlg_ok hssOK hsgOK (by omega) hB hf

end GroupIso.Deg2.Alg3
