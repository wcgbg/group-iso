import GroupIso.GroupIsoSec.ModuleTransport.ListMat

/-!
# A sum of simple modules as a direct sum of simple submodules

`group:finding-the-socle`, in the proof of `group:module-transport`: "Add simple submodules to a running
sum whenever they are not contained in it. Each new intersection is zero by simplicity, so the
result is a direct-sum decomposition". For a sum of simple modules this is a decomposition of the
whole module.

`decomp` runs over the vectors passing the minimality test (`simpleVecs`) and appends the basis of
`L_v` (`cyc v`) whenever `v` is not yet in the running sum. Its state is the basis so far, the
label of the summand of each basis vector, and the number of summands. `decomp_spec`: on a sum of
simple modules, the basis has `a` vectors, is linearly independent, and the vectors with label `i`
span a simple submodule.
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Module Turing.MultiTapeTM GroupIso.CayleyTable

/-- The state of the running sum: basis vectors, their labels, and the number of summands. -/
abbrev DState := List FVec × List ℕ × ℕ

/-- The encoding of the state. -/
abbrev encDState : DState ↪ List Bool := encPair (encList encFVec) (encPair (encList encUnary) encUnary)

/-- One step of the running sum: add `L_v` when `v` is not in the sum. -/
def decompStep (p a : ℕ) (gens : List FMat) (st : DState) (v : FVec) : DState :=
  if FpLA.memSpan p a st.1 v then st
  else (st.1 ++ cyc p a gens v, st.2.1 ++ List.replicate (cyc p a gens v).length st.2.2,
    st.2.2 + 1)

/-- **The decomposition into simple submodules** (`group:finding-the-socle`). -/
def decomp (p a budget : ℕ) (gens : List FMat) : DState :=
  (simpleVecs p a budget gens).foldl (decompStep p a gens) ([], [], 0)

/-! ### Sizes and polynomial time -/

theorem cyc_eq_cleanVecs (p a : ℕ) (gens : List FMat) (v : FVec) :
    ∃ w, cyc p a gens v = cleanVecs p a a w := by
  unfold cyc
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨_, rfl⟩
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨_, rfl⟩

theorem cyc_size (p a : ℕ) (gens : List FMat) (v : FVec) :
    (cyc p a gens v).length ≤ a ∧
      ∀ w ∈ cyc p a gens v, (encFVec w).length ≤ a * (2 * (2 * p + 3) + 1) := by
  obtain ⟨u, hu⟩ := cyc_eq_cleanVecs p a gens v
  rw [hu]
  refine ⟨by simp [cleanVecs], fun w hw => ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw
  exact length_cleanVec_le p a x

theorem simpleVecs_length_le (p a budget : ℕ) (gens : List FMat) :
    (simpleVecs p a budget gens).length ≤ max budget 1 := by
  unfold simpleVecs simpleOf
  rw [List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_map]
  exact (allVecs_state p budget (List.range a)).1

theorem decompStep_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × ℕ × List FMat) × DState) × FVec => decompStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
    (encPair (encPair (encPair encUnary (encPair encUnary (encList encFMat))) encDState) encFVec)
    encDState := by
  have := FpLA.memSpan_polyTime
  have := cyc_polyTime
  unfold decompStep
  polytime

/-- The reachable states: after `k` steps, at most `k a` vectors of bounded size, labels and count
at most `k`. -/
def DBound (p a k : ℕ) (st : DState) : Prop :=
  st.2.2 ≤ k ∧ st.1.length ≤ k * a ∧ st.2.1.length = st.1.length ∧ (∀ l ∈ st.2.1, l < k) ∧
    ∀ v ∈ st.1, (encFVec v).length ≤ a * (2 * (2 * p + 3) + 1)

theorem decompStep_bound {p a k : ℕ} {gens : List FMat} {st : DState} (h : DBound p a k st)
    (v : FVec) : DBound p a (k + 1) (decompStep p a gens st v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨hl, hs⟩ := cyc_size p a gens v
  unfold decompStep
  split
  · exact ⟨by omega, by nlinarith, h3, fun l hl' => by have := h4 l hl'; omega, h5⟩
  · refine ⟨by simp; omega, ?_, by simp [h3], fun l hl' => ?_, fun w hw => ?_⟩
    · simp only [List.length_append]; nlinarith
    · rcases List.mem_append.1 hl' with hl' | hl'
      · have := h4 l hl'; omega
      · rw [List.eq_of_mem_replicate hl']; omega
    · rcases List.mem_append.1 hw with hw | hw
      · exact h5 w hw
      · exact hs w hw

theorem length_encDState_le {p a k : ℕ} {st : DState} (h : DBound p a k st) :
    (encDState st).length ≤
      2 * ((k * a) * (2 * (a * (2 * (2 * p + 3) + 1)) + 1)) + 1 +
        (2 * ((k * a) * (2 * k + 1)) + 1 + k) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e1 := (length_encList_le encFVec st.1 (b := a * (2 * (2 * p + 3) + 1)) h5).trans
    (Nat.mul_le_mul_right _ h2)
  have e2 := (length_encList_le encUnary st.2.1 (b := k) fun l hl => by
    simpa using (h4 l hl).le).trans (Nat.mul_le_mul_right _ (h3 ▸ h2))
  simp only [encDState, length_encPair, encUnary_apply, List.length_replicate]
  omega

theorem decomp_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × List FMat => decomp x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFMat)) encDState := by
  unfold decomp
  have hlist := simpleVecs_polyTime
  let E := encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFMat)
  have hpar : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List FMat => (x.1.1, x.1.2.1, x.2)) E
      (encPair encUnary (encPair encUnary (encList encFMat))) := by
    polytime
  refine (ComputableInPolyTime.foldlWith_spec (encA := encFVec) (encL := encList encFVec)
    (par := fun x : (ℕ × ℕ × ℕ) × List FMat => (x.1.1, x.1.2.1, x.2))
    (list := fun x => simpleVecs x.1.1 x.1.2.1 x.1.2.2 x.2) (init := fun _ => (([], [], 0) : DState))
    (step := fun q st v => decompStep q.1 q.2.1 q.2.2 st v) hpar hlist
    (ComputableInPolyTime.const _) decompStep_polyTime
    (fun x consumed st => DBound x.1.1 x.1.2.1 consumed.length st)
    (fun x => ⟨le_rfl, by simp, rfl, by simp, by simp⟩)
    (fun x consumed st v _ h => by simpa using decompStep_bound h v)
    (size := fun x => 2 * (((max x.1.2.2 1) * x.1.2.1) * (2 * (x.1.2.1 * (2 * (2 * x.1.1 + 3) + 1))
      + 1)) + 1 + (2 * (((max x.1.2.2 1) * x.1.2.1) * (2 * (max x.1.2.2 1) + 1)) + 1 +
        (max x.1.2.2 1))) ?_ ?_).1
  · let N := fun x : (ℕ × ℕ × ℕ) × List FMat => (E x).length
    have hp : PolyBounded N fun x => x.1.1 := PolyBounded.mono PolyBounded.self fun x => by
      simp only [N, E, length_encPair, encUnary_apply, List.length_replicate]; omega
    have ha : PolyBounded N fun x => x.1.2.1 := PolyBounded.mono PolyBounded.self fun x => by
      simp only [N, E, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hb : PolyBounded N fun x => max x.1.2.2 1 :=
      PolyBounded.mono (PolyBounded.self.add (PolyBounded.const 1)) fun x => by
        simp only [N, E, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hk := hb.mul ha
    exact ((((PolyBounded.const 2).mul (hk.mul (((PolyBounded.const 2).mul (ha.mul
      (((PolyBounded.const 2).mul (((PolyBounded.const 2).mul hp).add (PolyBounded.const 3))).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1)))).add (PolyBounded.const 1)).add
      ((((PolyBounded.const 2).mul (hk.mul (((PolyBounded.const 2).mul hb).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1)).add hb))
  · intro x consumed st hpre h
    have hk : consumed.length ≤ max x.1.2.2 1 :=
      hpre.length_le.trans (simpleVecs_length_le _ _ _ _)
    refine (length_encDState_le h).trans ?_
    have e1 : consumed.length * x.1.2.1 ≤ max x.1.2.2 1 * x.1.2.1 := Nat.mul_le_mul_right _ hk
    have e2 : consumed.length * x.1.2.1 * (2 * consumed.length + 1) ≤
        max x.1.2.2 1 * x.1.2.1 * (2 * max x.1.2.2 1 + 1) := Nat.mul_le_mul e1 (by omega)
    have e3 := Nat.mul_le_mul_right (2 * (x.1.2.1 * (2 * (2 * x.1.1 + 3) + 1)) + 1) e1
    omega

/-! ### Correctness -/

section Correct

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v

theorem cyc_eq_spanBasis (a : ℕ) (gens : List FMat) (v : FVec) :
    ∃ w, cyc p a gens v = FpLA.spanBasis p a w := by
  unfold cyc
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨_, cleanVecs_spanBasis _ _⟩
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨_, cleanVecs_spanBasis _ _⟩

theorem cyc_li (a : ℕ) (gens : List FMat) (v : FVec) :
    LinearIndependent (ZMod p) fun t : Fin (cyc p a gens v).length => V[a] (cyc p a gens v)[t] := by
  obtain ⟨w, hw⟩ := cyc_eq_spanBasis (p := p) a gens v
  suffices key : ∀ l : List FVec, l = FpLA.spanBasis p a w →
      LinearIndependent (ZMod p) fun t : Fin l.length => V[a] l[t] from key _ hw
  rintro l rfl
  exact FpLA.spanBasis_linearIndependent a w

/-- `L_v` is simple for a nonzero vector passing the test. -/
theorem cyc_simple {G : Type*} [Monoid G] {a budget : ℕ} (hb : p ^ a ≤ budget)
    (θ : G →* Matrix (Fin a) (Fin a) (ZMod p)) (gens : List FMat)
    (hinv : ∀ W, GInv a gens W ↔ Invariant θ W) {v : FVec}
    (hv : v ∈ simpleVecs p a budget gens) (h0 : (V[a] v) ≠ 0) :
    IsSimpleSub θ (spanVecs (decFp p) a (cyc p a gens v)) := by
  have hL : ∀ w, Invariant θ (spanVecs (decFp p) a (cyc p a gens w)) ∧
      (V[a] w) ∈ spanVecs (decFp p) a (cyc p a gens w) ∧
      ∀ W, Invariant θ W → (V[a] w) ∈ W → spanVecs (decFp p) a (cyc p a gens w) ≤ W := by
    intro w
    obtain ⟨h1, h2, h3⟩ := cyc_spec (p := p) a gens w
    exact ⟨(hinv _).1 h1, h2, fun W hW hw => h3 W ((hinv W).2 hW) hw⟩
  obtain ⟨-, ht⟩ := (mem_simpleVecs_iff a budget gens v).1 hv
  refine ⟨(hL v).1, fun hb' => h0 ?_, fun W' hW' hle => ?_⟩
  · have := (hL v).2.1
    rwa [hb', Submodule.mem_bot] at this
  by_cases hW0 : W' = ⊥
  · exact Or.inl hW0
  right
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  obtain ⟨w, hw, rfl⟩ := allVecs_complete (p := p) hb x
  rcases ht w hw (hle hx) with h | h
  · exact absurd h hx0
  · exact le_antisymm hle ((hL v).2.2 W' hW' ((hL w).2.2 W' hW' hx h))

/-- Linear independence of a concatenation. -/
theorem li_append {n : ℕ} {l₁ l₂ : List FVec}
    (h₁ : LinearIndependent (ZMod p) fun t : Fin l₁.length => V[n] l₁[t])
    (h₂ : LinearIndependent (ZMod p) fun t : Fin l₂.length => V[n] l₂[t])
    (hd : Disjoint (spanVecs (decFp p) n l₁) (spanVecs (decFp p) n l₂)) :
    LinearIndependent (ZMod p) fun t : Fin (l₁ ++ l₂).length => V[n] (l₁ ++ l₂)[t] := by
  rw [spanVecs_eq_span_range, spanVecs_eq_span_range] at hd
  have hs := h₁.sum_type h₂ hd
  let e : Fin (l₁ ++ l₂).length ≃ Fin l₁.length ⊕ Fin l₂.length :=
    (finCongr (List.length_append)).trans finSumFinEquiv.symm
  convert hs.comp e e.injective using 1
  funext t
  simp only [Function.comp_apply, e, Equiv.trans_apply]
  rcases lt_or_ge (t : ℕ) l₁.length with h | h
  · have : finSumFinEquiv.symm (finCongr List.length_append t) =
        Sum.inl ⟨t, h⟩ := by
      rw [Equiv.symm_apply_eq]; ext; simp
    rw [this, Sum.elim_inl]
    simp [List.getElem_append_left h]
  · have : finSumFinEquiv.symm (finCongr List.length_append t) =
        Sum.inr ⟨t - l₁.length, by have := t.2; simp at this; omega⟩ := by
      rw [Equiv.symm_apply_eq]; ext; simp; omega
    rw [this, Sum.elim_inr]
    simp [List.getElem_append_right h]

/-- The span of the basis vectors with label `i`. -/
def blockSpan (p a : ℕ) (B : List FVec) (labs : List ℕ) (i : ℕ) :
    Submodule (ZMod p) (Fin a → ZMod p) :=
  Submodule.span (ZMod p) {w | ∃ t : Fin B.length, labs.getD t 0 = i ∧ w = decVec (decFp p) a B[t]}

/-- The invariant of the running sum, after the vectors `consumed`. -/
structure DInv {G : Type*} [Monoid G] (a : ℕ) (θ : G →* Matrix (Fin a) (Fin a) (ZMod p))
    (consumed : List FVec) (st : DState) : Prop where
  len : st.2.1.length = st.1.length
  li : LinearIndependent (ZMod p) fun t : Fin st.1.length => V[a] st.1[t]
  lab : ∀ l ∈ st.2.1, l < st.2.2
  simple : ∀ i < st.2.2, IsSimpleSub θ (blockSpan p a st.1 st.2.1 i)
  covers : ∀ v ∈ consumed, (V[a] v) ∈ spanVecs (decFp p) a st.1

theorem spanVecs_le_sup_blocks {G : Type*} [Monoid G] {a : ℕ}
    {θ : G →* Matrix (Fin a) (Fin a) (ZMod p)} {consumed : List FVec} {st : DState}
    (h : DInv a θ consumed st) : Invariant θ (spanVecs (decFp p) a st.1) := by
  intro q w hw
  have hle : spanVecs (decFp p) a st.1 ≤
      (spanVecs (decFp p) a st.1).comap (Matrix.toLin' (θ q)) := by
    refine spanVecs_le_iff.2 fun v hv => ?_
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
    have hlab : st.2.1.getD t 0 < st.2.2 := by
      have : t < st.2.1.length := h.len ▸ ht
      rw [List.getD_eq_getElem _ _ this]
      exact h.lab _ (List.getElem_mem _)
    have hmem : (V[a] st.1[t]) ∈ blockSpan p a st.1 st.2.1 (st.2.1.getD t 0) :=
      Submodule.subset_span ⟨⟨t, ht⟩, rfl, rfl⟩
    have hθ := (h.simple _ hlab).1 q _ hmem
    have hbl : blockSpan p a st.1 st.2.1 (st.2.1.getD t 0) ≤ spanVecs (decFp p) a st.1 := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨t', -, rfl⟩
      exact mem_spanVecs_of_mem (List.getElem_mem _)
    simpa [Matrix.toLin'_apply] using hbl hθ
  exact hle hw

omit [Fact p.Prime] in
theorem blockSpan_append_old {a : ℕ} {B L : List FVec} {labs : List ℕ} (hlen : labs.length = B.length)
    {c i : ℕ} (hi : i ≠ c) :
    blockSpan p a (B ++ L) (labs ++ List.replicate L.length c) i = blockSpan p a B labs i := by
  unfold blockSpan
  congr 1
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases lt_or_ge (t : ℕ) B.length with h | h
    · refine ⟨⟨t, h⟩, ?_, ?_⟩
      · rw [List.getD_append labs _ _ _ (by omega)] at ht; exact ht
      · simp [List.getElem_append_left h]
    · exfalso
      have ht' : (t : ℕ) < (B ++ L).length := t.2
      rw [List.getD_append_right labs _ _ _ (by omega), List.getD_replicate] at ht
      · exact hi ht.symm
      · simp at ht'; omega
  · rintro ⟨t, ht, rfl⟩
    have ht2 : (t : ℕ) < labs.length := by rw [hlen]; exact t.2
    refine ⟨⟨t, by simp; omega⟩, ?_, ?_⟩
    · show (labs ++ List.replicate L.length c).getD (t : ℕ) 0 = i
      rw [List.getD_append labs _ _ _ ht2]; exact ht
    · simp [List.getElem_append_left t.2]

theorem blockSpan_append_new {a : ℕ} {B L : List FVec} {labs : List ℕ}
    (hlen : labs.length = B.length) {c : ℕ} (hlab : ∀ l ∈ labs, l < c) :
    blockSpan p a (B ++ L) (labs ++ List.replicate L.length c) c = spanVecs (decFp p) a L := by
  unfold blockSpan
  rw [spanVecs_eq_span_range]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases lt_or_ge (t : ℕ) B.length with h | h
    · exfalso
      rw [List.getD_append labs _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at ht
      have := hlab (labs[(t : ℕ)]'(by omega)) (List.getElem_mem _)
      omega
    · have ht' : (t : ℕ) < (B ++ L).length := t.2
      simp only [List.length_append] at ht'
      refine ⟨⟨t - B.length, by omega⟩, ?_⟩
      simp [List.getElem_append_right h]
  · rintro ⟨t, rfl⟩
    refine ⟨⟨B.length + t, by simp⟩, ?_, ?_⟩
    · show (labs ++ List.replicate L.length c).getD (B.length + t) 0 = c
      rw [List.getD_append_right labs _ _ _ (by omega), List.getD_replicate]
      rw [hlen]; omega
    · simp [List.getElem_append_right (Nat.le_add_right _ _)]

theorem decompStep_inv {G : Type*} [Monoid G] {a budget : ℕ} (hb : p ^ a ≤ budget)
    (θ : G →* Matrix (Fin a) (Fin a) (ZMod p)) (gens : List FMat)
    (hinv : ∀ W, GInv a gens W ↔ Invariant θ W) {consumed : List FVec} {st : DState}
    (h : DInv a θ consumed st) {v : FVec} (hv : v ∈ simpleVecs p a budget gens) :
    DInv a θ (consumed ++ [v]) (decompStep p a gens st v) := by
  unfold decompStep
  split
  · next hm =>
    refine ⟨h.len, h.li, h.lab, h.simple, fun w hw => ?_⟩
    rcases List.mem_append.1 hw with hw | hw
    · exact h.covers w hw
    · rw [List.mem_singleton.1 hw]; exact (FpLA.memSpan_iff a st.1 v).1 hm
  · next hm =>
    have hvn : (V[a] v) ∉ spanVecs (decFp p) a st.1 :=
      fun h' => hm ((FpLA.memSpan_iff a st.1 v).2 h')
    have h0 : (V[a] v) ≠ 0 := fun h0 => hvn (h0 ▸ Submodule.zero_mem _)
    have hLs := cyc_simple hb θ gens hinv hv h0
    have hvL : (V[a] v) ∈ spanVecs (decFp p) a (cyc p a gens v) := (cyc_spec a gens v).2.1
    have hBinv := spanVecs_le_sup_blocks h
    have hdisj : Disjoint (spanVecs (decFp p) a st.1) (spanVecs (decFp p) a (cyc p a gens v)) := by
      rw [disjoint_comm, disjoint_iff]
      have hI : Invariant θ (spanVecs (decFp p) a (cyc p a gens v) ⊓ spanVecs (decFp p) a st.1) :=
        fun q w hw => ⟨hLs.1 q w hw.1, hBinv q w hw.2⟩
      rcases hLs.2.2 _ hI inf_le_left with h' | h'
      · exact h'
      · exfalso
        apply hvn
        have : (V[a] v) ∈ spanVecs (decFp p) a (cyc p a gens v) ⊓ spanVecs (decFp p) a st.1 := by
          rw [h']; exact hvL
        exact this.2
    refine ⟨by simp [h.len], li_append h.li (cyc_li a gens v) hdisj, fun l hl => ?_,
      fun i hi => ?_, fun w hw => ?_⟩
    · rcases List.mem_append.1 hl with hl | hl
      · have := h.lab l hl; simp only; omega
      · rw [List.eq_of_mem_replicate hl]; simp only; omega
    · simp only at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [blockSpan_append_old h.len (Nat.ne_of_lt hi)]
        exact h.simple i hi
      · rw [blockSpan_append_new h.len h.lab]
        exact hLs
    · have hle : spanVecs (decFp p) a st.1 ≤ spanVecs (decFp p) a (st.1 ++ cyc p a gens v) :=
        spanVecs_mono fun x hx => List.mem_append_left _ hx
      rcases List.mem_append.1 hw with hw | hw
      · exact hle (h.covers w hw)
      · rw [List.mem_singleton.1 hw]
        exact spanVecs_mono (fun x hx => List.mem_append_right _ hx) hvL

/-- **The running sum is a decomposition into simple submodules** (`group:finding-the-socle`): on a sum
of simple modules, the basis has `a` linearly independent vectors spanning the space, and the
vectors with label `i` span a simple submodule. -/
theorem decomp_spec {G : Type*} [Monoid G] {a budget : ℕ} (hb : p ^ a ≤ budget)
    (θ : G →* Matrix (Fin a) (Fin a) (ZMod p)) (gens : List FMat)
    (hinv : ∀ W, GInv a gens W ↔ Invariant θ W) (hss : socle θ = ⊤) :
    DInv a θ (simpleVecs p a budget gens) (decomp p a budget gens) ∧
      (decomp p a budget gens).1.length = a ∧
      spanVecs (decFp p) a (decomp p a budget gens).1 = ⊤ := by
  have key : ∀ l : List FVec, (∀ v ∈ l, v ∈ simpleVecs p a budget gens) →
      DInv a θ l (l.foldl (decompStep p a gens) ([], [], 0)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨rfl, ?_, by simp, fun i hi => absurd hi (Nat.not_lt_zero _), by simp⟩
      simp only [List.foldl_nil, List.length_nil]
      exact linearIndependent_empty_type
    | append_singleton l v ih =>
      intro hl
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact decompStep_inv hb θ gens hinv (ih fun w hw => hl w (List.mem_append_left _ hw))
        (hl v (List.mem_append_right _ (List.mem_singleton_self _)))
  have hD := key _ fun v hv => hv
  have htop : spanVecs (decFp p) a (decomp p a budget gens).1 = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← hss, ← simpleVecs_span hb θ gens hinv]
    exact spanVecs_le_iff.2 fun v hv => hD.covers v hv
  refine ⟨hD, le_antisymm ?_ ?_, htop⟩
  · have := hD.li.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at this
    exact this
  · have := finrank_range_le_card (R := ZMod p)
      (fun i : Fin (decomp p a budget gens).1.length => V[a] (decomp p a budget gens).1[i])
    unfold Set.finrank at this
    rw [← spanVecs_eq_span_range, htop, finrank_top, Module.finrank_fin_fun] at this
    simpa using this

end Correct

end GroupIso.GroupIsoSec.ModAlg
