import GroupIso.ThreeTensor.TTI2.Deep.W17Nu.Types

/-!
# Counting distinct simple constituents (Jordan–Hölder)

Elementary module theory for the bound on the measure `ν` of `tensor:tensor-details` after a
contraction (`tensor:g7-offdiagonal-progress`, `tensor:what-matching-contraction-operators-forces`, proof of `tensor:g7-offdiagonal-progress`), for a
family `σ` of linear maps of a finite-dimensional vector space `W`:

* `SSQ σ L U`: a simple invariant subquotient (`W14G7P.SimpleSQ` without the nontriviality);
* `SSQ.inf`, `SSQ.sup`: a simple subquotient `U/L` and an invariant `M` give the simple
  subquotient `(U ⊓ M)/(L ⊓ M)` or `(U ⊔ M)/(L ⊔ M)`, isomorphic to `U/L` (Zassenhaus);
* `count`: a family of pairwise non-isomorphic simple subquotients, each isomorphic to a simple
  subquotient between `A` and `B`, has total dimension at most `dim B - dim A`;
* `localize`: a simple subquotient of `⨆_a O a` is isomorphic to one inside some `O a`;
* `SSQ.map`: a linear map, equivariant on an invariant subspace `X`, carries a simple subquotient
  of `X` containing its kernel to an isomorphic simple subquotient;
* `sum_le_of_decomp` (`tensor:g7-offdiagonal-progress`): for a direct sum `W = ⨁ M a` of invariant summands,
  an equivalence relation `T` on the summands realized by equivariant isomorphisms, and an
  equivariant map `ψ : M x → M y` between inequivalent summands, every family of pairwise
  non-isomorphic simple subquotients has total dimension at most
  `Σ_{a ∈ reps} dim M a - rank ψ`;
* `pgroup_triv`: a normal `p`-subgroup acts trivially on every simple subquotient in
  characteristic `p` (fixed points of a `p`-group);
* `typeSum_le_of_sub`: if `Γ = E O` with `O` normal acting trivially on the simple subquotients,
  `typeSum` for `Γ` is bounded by any bound for the families of `E`.

Not a numbered environment.
-/

namespace GroupIso.W18Nu

open Module GroupIso.W14G7P GroupIso.W17Nu

section Abstract

variable {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] {σ : ι → (W →ₗ[K] W)}

variable (σ) in
/-- **A simple invariant subquotient** `U/L` (without the nontriviality of `SimpleSQ`). -/
structure SSQ (L U : Submodule K W) : Prop where
  invL : Inv σ L
  invU : Inv σ U
  lt : L < U
  simple : ∀ M : Submodule K W, Inv σ M → L ≤ M → M ≤ U → M = L ∨ M = U

theorem SSQ.of_simpleSQ {L U : Submodule K W} (h : SimpleSQ σ L U) : SSQ σ L U :=
  ⟨h.invL, h.invU, h.lt, h.simple⟩

/-- **Zassenhaus, first case**: if `(U ⊓ M) ⊔ L = U`, then `(U ⊓ M)/(L ⊓ M)` is simple and
isomorphic to `U/L`. -/
theorem SSQ.inf {L U M : Submodule K W} (h : SSQ σ L U) (hM : Inv σ M) (hs : (U ⊓ M) ⊔ L = U) :
    SSQ σ (L ⊓ M) (U ⊓ M) ∧ IsoSQ σ L U (L ⊓ M) (U ⊓ M) := by
  have hLU := h.lt.le
  refine ⟨⟨inv_inf h.invL hM, inv_inf h.invU hM, lt_of_le_of_ne (inf_le_inf_right _ hLU) ?_, ?_⟩,
    ?_⟩
  · intro he
    apply h.lt.ne
    rw [← hs, ← he]
    exact (sup_eq_right.2 inf_le_left).symm
  · intro N hN h1 h2
    rcases h.simple (N ⊔ L) (inv_sup hN h.invL) le_sup_right
      (sup_le (h2.trans inf_le_left) hLU) with e | e
    · left
      exact le_antisymm (le_inf (e ▸ le_sup_left) (h2.trans inf_le_right)) h1
    · right
      have h3 : (N ⊔ L) ⊓ (U ⊓ M) = N ⊔ L ⊓ (U ⊓ M) := sup_inf_assoc_of_le L h2
      rw [e, inf_of_le_right inf_le_left] at h3
      have h4 : L ⊓ (U ⊓ M) ≤ N :=
        le_trans (le_inf inf_le_left (inf_le_right.trans inf_le_right)) h1
      rw [h3, sup_eq_left.2 h4]
  · refine isoSQ_symm (inv_inf h.invU hM) h.invU h.invL (isoSQ_id inf_le_left ?_ hs)
    apply le_antisymm
    · exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    · exact le_inf (le_inf (inf_le_left.trans hLU) inf_le_right) inf_le_left

/-- **Zassenhaus, second case**: if `U ⊓ M ≤ L`, then `(U ⊔ M)/(L ⊔ M)` is simple and isomorphic
to `U/L`. -/
theorem SSQ.sup {L U M : Submodule K W} (h : SSQ σ L U) (hM : Inv σ M) (hs : U ⊓ M ≤ L) :
    SSQ σ (L ⊔ M) (U ⊔ M) ∧ IsoSQ σ L U (L ⊔ M) (U ⊔ M) := by
  have hLU := h.lt.le
  have hcap : U ⊓ (L ⊔ M) = L := by
    rw [inf_comm, sup_inf_assoc_of_le M hLU, sup_eq_left.2 (inf_comm U M ▸ hs)]
  refine ⟨⟨inv_sup h.invL hM, inv_sup h.invU hM, lt_of_le_of_ne (sup_le_sup_right hLU _) ?_, ?_⟩,
    isoSQ_id le_sup_left hcap (by rw [← sup_assoc, sup_eq_left.2 hLU])⟩
  · intro he
    apply h.lt.ne
    rw [← hcap, he, inf_of_le_left le_sup_left]
  · intro N hN h1 h2
    have hMN : M ≤ N := le_trans le_sup_right h1
    rcases h.simple (N ⊓ U) (inv_inf hN h.invU) (le_inf (le_trans le_sup_left h1) hLU)
      inf_le_right with e | e
    · left
      apply le_antisymm _ h1
      have h3 : (M ⊔ U) ⊓ N = M ⊔ U ⊓ N := sup_inf_assoc_of_le U hMN
      rw [sup_comm M U, inf_of_le_right h2, inf_comm U N, e] at h3
      rw [h3, sup_comm]
    · right
      exact le_antisymm h2 (sup_le (e ▸ inf_le_left) hMN)

variable [FiniteDimensional K W]

/-- **Counting distinct simple subquotients between `A` and `B`** (Jordan–Hölder): a family of
pairwise non-isomorphic simple subquotients, each isomorphic to a simple subquotient between `A`
and `B`, has total dimension at most `dim B - dim A`. -/
theorem count {κ : Type*} (L U : κ → Submodule K W) (hs : ∀ j, SSQ σ (L j) (U j)) :
    ∀ (n : ℕ) (A B : Submodule K W), finrank K B - finrank K A ≤ n → A ≤ B → Inv σ A →
      Inv σ B → ∀ s : Finset κ,
      (∀ j ∈ s, ∀ j' ∈ s, IsoSQ σ (L j) (U j) (L j') (U j') → j = j') →
      (∀ j ∈ s, ∃ L' U', SSQ σ L' U' ∧ A ≤ L' ∧ U' ≤ B ∧ IsoSQ σ (L j) (U j) L' U') →
      ∑ j ∈ s, (finrank K (U j) - finrank K (L j)) ≤ finrank K B - finrank K A := by
  classical
  intro n
  induction n with
  | zero =>
    intro A B hn hAB _ _ s _ hin
    have hAB' : A = B := Submodule.eq_of_le_of_finrank_le hAB (by omega)
    subst hAB'
    have : s = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
      obtain ⟨L', U', h', h1, h2, -⟩ := hin j hj
      exact absurd (lt_of_le_of_lt h1 (lt_of_lt_of_le h'.lt h2)) (lt_irrefl _)
    simp [this]
  | succ n ih =>
    intro A B hn hAB hA hB s hd hin
    by_cases hAB' : A = B
    · subst hAB'
      have : s = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
        obtain ⟨L', U', h', h1, h2, -⟩ := hin j hj
        exact absurd (lt_of_le_of_lt h1 (lt_of_lt_of_le h'.lt h2)) (lt_irrefl _)
      simp [this]
    have hlt : A < B := lt_of_le_of_ne hAB hAB'
    -- a minimal invariant `M` with `A < M ≤ B`
    have hex : ∃ k, ∃ M : Submodule K W, Inv σ M ∧ A < M ∧ M ≤ B ∧ finrank K M = k :=
      ⟨_, B, hB, hlt, le_rfl, rfl⟩
    obtain ⟨M, hMi, hAM, hMB, hMk⟩ := Nat.find_spec hex
    have hsimpM : ∀ N : Submodule K W, Inv σ N → A ≤ N → N ≤ M → N = A ∨ N = M := by
      intro N hN h1 h2
      by_cases hNA : N = A
      · exact Or.inl hNA
      · right
        have hk : Nat.find hex ≤ finrank K N :=
          Nat.find_min' hex ⟨N, hN, lt_of_le_of_ne h1 (Ne.symm hNA), h2.trans hMB, rfl⟩
        exact Submodule.eq_of_le_of_finrank_le h2 (by omega)
    have hfA := Submodule.finrank_lt_finrank_of_lt hAM
    have hfB := Submodule.finrank_mono hMB
    -- the members isomorphic to a subquotient between `M` and `B`
    set P : κ → Prop := fun j => ∃ L' U', SSQ σ L' U' ∧ M ≤ L' ∧ U' ≤ B ∧
      IsoSQ σ (L j) (U j) L' U' with hP
    have hnot : ∀ j ∈ s, ¬ P j → IsoSQ σ (L j) (U j) A M := by
      intro j hj hPj
      obtain ⟨L', U', h', h1, h2, hi⟩ := hin j hj
      by_cases hc : (U' ⊓ M) ⊔ L' = U'
      · obtain ⟨hs', hi'⟩ := h'.inf hMi hc
        have e1 := hsimpM _ hs'.invL (le_inf h1 hAM.le) inf_le_right
        have e2 := hsimpM _ hs'.invU (le_inf (h1.trans h'.lt.le) hAM.le) inf_le_right
        have hlt' := hs'.lt
        rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
        · rw [e1, e2] at hlt'; exact absurd hlt' (lt_irrefl _)
        · have := isoSQ_trans (hs j).invU h'.invU hi hi'
          rwa [e1, e2] at this
        · rw [e1, e2] at hlt'; exact absurd hlt' (lt_asymm hAM)
        · rw [e1, e2] at hlt'; exact absurd hlt' (lt_irrefl _)
      · exfalso
        apply hPj
        rcases h'.simple _ (inv_sup (inv_inf h'.invU hMi) h'.invL) le_sup_right
          (sup_le inf_le_left h'.lt.le) with e | e
        · have hle : U' ⊓ M ≤ L' := e ▸ le_sup_left
          obtain ⟨hs', hi'⟩ := h'.sup hMi hle
          exact ⟨_, _, hs', le_sup_right, sup_le h2 hMB,
            isoSQ_trans (hs j).invU h'.invU hi hi'⟩
        · exact absurd e hc
    have h1 : ∑ j ∈ s.filter P, (finrank K (U j) - finrank K (L j)) ≤
        finrank K B - finrank K M := by
      refine ih M B (by omega) hMB hMi hB _ (fun j hj j' hj' => hd j (Finset.mem_filter.1 hj).1
        j' (Finset.mem_filter.1 hj').1) fun j hj => (Finset.mem_filter.1 hj).2
    have h2 : ∑ j ∈ s.filter (fun j => ¬ P j), (finrank K (U j) - finrank K (L j)) ≤
        finrank K M - finrank K A := by
      have hcard : (s.filter (fun j => ¬ P j)).card ≤ 1 := by
        refine Finset.card_le_one.2 fun j hj j' hj' => ?_
        obtain ⟨hjs, hjP⟩ := Finset.mem_filter.1 hj
        obtain ⟨hjs', hjP'⟩ := Finset.mem_filter.1 hj'
        refine hd j hjs j' hjs' (isoSQ_trans (hs j).invU hMi (hnot j hjs hjP)
          (isoSQ_symm (hs j').invU hMi hA (hnot j' hjs' hjP')))
      have hval : ∀ j ∈ s.filter (fun j => ¬ P j),
          finrank K (U j) - finrank K (L j) = finrank K M - finrank K A := by
        intro j hj
        obtain ⟨hjs, hjP⟩ := Finset.mem_filter.1 hj
        exact finrank_eq_of_isoSQ (hs j).lt.le hAM.le (hnot j hjs hjP)
      rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul]
      calc (s.filter (fun j => ¬ P j)).card * (finrank K M - finrank K A)
          ≤ 1 * (finrank K M - finrank K A) := Nat.mul_le_mul_right _ hcard
        _ = _ := one_mul _
    rw [← Finset.sum_filter_add_sum_filter_not s P]
    refine le_trans (add_le_add h1 h2) ?_
    omega

/-- **Counting below `B`**: a family of pairwise non-isomorphic simple subquotients, each
isomorphic to a simple subquotient below `B`, has total dimension at most `dim B`. -/
theorem count_le {k : ℕ} (L U : Fin k → Submodule K W) (hs : ∀ j, SSQ σ (L j) (U j))
    (hd : ∀ j j', IsoSQ σ (L j) (U j) (L j') (U j') → j = j') {B : Submodule K W}
    (hB : Inv σ B) (hin : ∀ j, ∃ L' U', SSQ σ L' U' ∧ U' ≤ B ∧ IsoSQ σ (L j) (U j) L' U') :
    ∑ j, (finrank K (U j) - finrank K (L j)) ≤ finrank K B := by
  have := count L U hs _ ⊥ B le_rfl bot_le inv_bot hB Finset.univ
    (fun j _ j' _ h => hd j j' h) fun j _ => by
      obtain ⟨L', U', h1, h2, h3⟩ := hin j
      exact ⟨L', U', h1, bot_le, h2, h3⟩
  simpa using this

omit [FiniteDimensional K W] in
/-- **A simple subquotient of `⨆_a O a` is isomorphic to one inside some `O a`.** -/
theorem localize {n : ℕ} {O : Fin n → Submodule K W} (hO : ∀ a, Inv σ (O a)) :
    ∀ i ≤ n, ∀ {L U : Submodule K W}, SSQ σ L U → U ≤ partSum O i →
      ∃ a : Fin n, ∃ L' U', SSQ σ L' U' ∧ U' ≤ O a ∧ IsoSQ σ L U L' U' := by
  intro i
  induction i with
  | zero =>
    intro _ L U h hU
    rw [partSum_zero] at hU
    exact absurd (lt_of_lt_of_le h.lt hU) not_lt_bot
  | succ i ih =>
    intro hi L U h hU
    have hFi : Inv σ (partSum O i) := inv_partSum hO i
    set a : Fin n := ⟨i, by omega⟩ with ha
    have hsucc : partSum O (i + 1) = partSum O i ⊔ O a := partSum_succ O a
    by_cases hc : (U ⊓ partSum O i) ⊔ L = U
    · obtain ⟨h1, i1⟩ := h.inf hFi hc
      obtain ⟨b, L', U', h2, h3, i2⟩ := ih (by omega) h1 inf_le_right
      exact ⟨b, L', U', h2, h3, isoSQ_trans h.invU h1.invU i1 i2⟩
    · have hle : U ⊓ partSum O i ≤ L := by
        rcases h.simple _ (inv_sup (inv_inf h.invU hFi) h.invL) le_sup_right
          (sup_le inf_le_left h.lt.le) with e | e
        · exact e ▸ le_sup_left
        · exact absurd e hc
      obtain ⟨h1, i1⟩ := h.sup hFi hle
      have hUle : U ⊔ partSum O i ≤ partSum O i ⊔ O a :=
        hsucc ▸ sup_le hU (partSum_mono O (by omega))
      by_cases hc2 : ((U ⊔ partSum O i) ⊓ O a) ⊔ (L ⊔ partSum O i) = U ⊔ partSum O i
      · obtain ⟨h2, i2⟩ := h1.inf (hO a) hc2
        exact ⟨a, _, _, h2, inf_le_right, isoSQ_trans h.invU h1.invU i1 i2⟩
      · exfalso
        have hle2 : (U ⊔ partSum O i) ⊓ O a ≤ L ⊔ partSum O i := by
          rcases h1.simple _ (inv_sup (inv_inf h1.invU (hO a)) h1.invL) le_sup_right
            (sup_le inf_le_left h1.lt.le) with e | e
          · exact e ▸ le_sup_left
          · exact absurd e hc2
        apply h1.lt.ne
        apply le_antisymm h1.lt.le
        have e : (partSum O i ⊔ O a) ⊓ (U ⊔ partSum O i) =
            partSum O i ⊔ O a ⊓ (U ⊔ partSum O i) := sup_inf_assoc_of_le (O a) le_sup_right
        rw [inf_of_le_right hUle] at e
        rw [e]
        exact sup_le le_sup_right (by rw [inf_comm]; exact hle2)

omit [FiniteDimensional K W] in
/-- **Transport of a simple subquotient along a linear map** equivariant on an invariant subspace
`X` containing it, whose kernel on `X` lies in `L`. -/
theorem SSQ.map {X L U : Submodule K W} (φ : W →ₗ[K] W)
    (hφ : ∀ i, ∀ u ∈ X, φ (σ i u) = σ i (φ u)) (h : SSQ σ L U) (hUX : U ≤ X)
    (hker : ∀ u ∈ X, φ u = 0 → u ∈ L) :
    SSQ σ (L.map φ) (U.map φ) ∧ IsoSQ σ L U (L.map φ) (U.map φ) := by
  have hLX : L ≤ X := h.lt.le.trans hUX
  have key : ∀ u ∈ U, φ u ∈ L.map φ → u ∈ L := by
    rintro u hu ⟨l, hl, e⟩
    have h1 : u - l ∈ L := hker _ (X.sub_mem (hUX hu) (hLX hl)) (by rw [map_sub, e, sub_self])
    have h2 := L.add_mem h1 hl
    simpa using h2
  have hinv : ∀ {N : Submodule K W}, Inv σ N → N ≤ X → Inv σ (N.map φ) := by
    rintro N hN hNX i _ ⟨u, hu, rfl⟩
    rw [← hφ i u (hNX hu)]; exact Submodule.mem_map_of_mem (hN i u hu)
  refine ⟨⟨hinv h.invL hLX, hinv h.invU hUX, lt_of_le_of_ne (Submodule.map_mono h.lt.le) ?_, ?_⟩,
    ?_⟩
  · intro he
    apply h.lt.ne
    apply le_antisymm h.lt.le
    intro u hu
    exact key u hu (he ▸ Submodule.mem_map_of_mem hu)
  · intro N hN h1 h2
    set N' : Submodule K W := U ⊓ N.comap φ with hN'd
    have hN' : Inv σ N' := fun i u hu => ⟨h.invU i u hu.1, by
      show φ (σ i u) ∈ N
      rw [hφ i u (hUX hu.1)]; exact hN i _ hu.2⟩
    have hNe : N = N'.map φ := by
      apply le_antisymm
      · intro y hy
        obtain ⟨u, hu, rfl⟩ := h2 hy
        exact Submodule.mem_map_of_mem ⟨hu, hy⟩
      · rintro _ ⟨u, hu, rfl⟩; exact hu.2
    rcases h.simple N' hN' (le_inf h.lt.le fun l hl => h1 (Submodule.mem_map_of_mem hl))
      inf_le_left with e | e
    · left; rw [hNe, e]
    · right; rw [hNe, e]
  · refine ⟨φ, fun u hu => Submodule.mem_map_of_mem hu,
      fun u hu => ⟨key u hu, fun hl => Submodule.mem_map_of_mem hl⟩, ?_, fun i u hu => ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hu, by rw [sub_self]; exact Submodule.zero_mem _⟩
    · rw [hφ i u (hUX hu), sub_self]; exact Submodule.zero_mem _

/-- The dimension of a finite supremum is at most the sum of the dimensions. -/
theorem finrank_biSup_le {α : Type*} [DecidableEq α] (s : Finset α) (N : α → Submodule K W) :
    finrank K (⨆ a ∈ s, N a : Submodule K W) ≤ ∑ a ∈ s, finrank K (N a) := by
  induction s using Finset.induction_on with
  | empty => simp [Finset.notMem_empty]
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    exact le_trans (Submodule.finrank_add_le_finrank_add_finrank _ _) (by omega)

/-- One representative of each class of a relation `T` on `Fin n`: those not related to an
earlier index. -/
noncomputable def repsT {n : ℕ} (T : Fin n → Fin n → Prop) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun a => ∀ b : Fin n, b < a → ¬ T b a

omit [FiniteDimensional K W] in
theorem exists_repT {n : ℕ} {T : Fin n → Fin n → Prop} (hT : Equivalence T) (a : Fin n) :
    ∃ r ∈ repsT T, T a r := by
  classical
  have hex : ∃ k, ∃ b : Fin n, b.val = k ∧ T b a := ⟨a.val, a, rfl, hT.refl a⟩
  obtain ⟨b, hb, hba⟩ := Nat.find_spec hex
  refine ⟨b, ?_, hT.symm hba⟩
  simp only [repsT, Finset.mem_filter, Finset.mem_univ, true_and]
  intro c hc hcb
  have : Nat.find hex ≤ c.val := Nat.find_min' hex ⟨c, rfl, hT.trans hcb hba⟩
  have : c.val < b.val := hc
  omega

section Decomp

variable {n : ℕ} {M : Fin n → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module K (M a)]
  [∀ a, FiniteDimensional K (M a)]
  {emb : ∀ a, M a →ₗ[K] W} {prj : ∀ a, W →ₗ[K] M a}

/-- **The bound on the distinct simple constituents after an equivariant map between two
inequivalent summands** (`tensor:g7-offdiagonal-progress`, the argument of `tensor:g7-offdiagonal-progress`):
`W = ⨁_a M a` with invariant summands (`σ i (emb a v) = emb a (τ a i v)`), an equivalence relation
`T` on the summands whose related summands are isomorphic through equivariant isomorphisms, and an
equivariant `ψ : M x → M y` with `x`, `y` inequivalent. Then every family of pairwise
non-isomorphic simple subquotients has total dimension at most `Σ_{a ∈ reps} dim M a - rank ψ`:
every simple subquotient is isomorphic to one of `ker ψ` or of a representative other than that of
`x` (the image of `ψ` is a subquotient of both `M x` and `M y`). -/
theorem sum_le_of_decomp (hD : Decomp emb prj) {τ : ∀ a, ι → (M a →ₗ[K] M a)}
    (heq : ∀ a i v, σ i (emb a v) = emb a (τ a i v))
    {T : Fin n → Fin n → Prop} (hT : Equivalence T)
    (hTe : ∀ a b, T a b → ∃ e : M a ≃ₗ[K] M b, ∀ i v, e (τ a i v) = τ b i (e v))
    {x y : Fin n} (hxy : ¬ T x y) (ψ : M x →ₗ[K] M y) (hψ : ∀ i v, ψ (τ x i v) = τ y i (ψ v))
    {k : ℕ} (L U : Fin k → Submodule K W) (hs : ∀ j, SSQ σ (L j) (U j))
    (hd : ∀ j j', IsoSQ σ (L j) (U j) (L j') (U j') → j = j') :
    ∑ j, (finrank K (U j) - finrank K (L j)) + finrank K (LinearMap.range ψ) ≤
      ∑ a ∈ repsT T, finrank K (M a) := by
  classical
  have hO : ∀ a, Inv σ (LinearMap.range (emb a)) := fun a =>
    inv_range (c := id) Function.surjective_id heq a
  have hΦ : ∀ a b (e : M a →ₗ[K] M b), (∀ i v, e (τ a i v) = τ b i (e v)) →
      ∀ i, ∀ u ∈ LinearMap.range (emb a),
        (emb b ∘ₗ e ∘ₗ prj a) (σ i u) = σ i ((emb b ∘ₗ e ∘ₗ prj a) u) := by
    rintro a b e he i _ ⟨v, rfl⟩
    simp only [LinearMap.comp_apply, heq, hD.pi, he]
  have hΦr : ∀ a b (e : M a →ₗ[K] M b) (N : Submodule K W),
      N.map (emb b ∘ₗ e ∘ₗ prj a) ≤ LinearMap.range (emb b) := by
    rintro a b e N _ ⟨u, -, rfl⟩
    exact ⟨_, rfl⟩
  have hΦk : ∀ a b (e : M a ≃ₗ[K] M b) (Lx : Submodule K W), ∀ u ∈ LinearMap.range (emb a),
      (emb b ∘ₗ (e : M a →ₗ[K] M b) ∘ₗ prj a) u = 0 → u ∈ Lx := by
    rintro a b e Lx _ ⟨v, rfl⟩ h
    simp only [LinearMap.comp_apply, hD.pi, LinearEquiv.coe_coe] at h
    have h1 : e v = 0 := hD.inj b (by rw [h, map_zero])
    rw [e.map_eq_zero_iff.1 h1, map_zero]; exact Lx.zero_mem
  have hTe' : ∀ a b, T a b → ∃ e : M a ≃ₗ[K] M b,
      ∀ i v, (e : M a →ₗ[K] M b) (τ a i v) = τ b i ((e : M a →ₗ[K] M b) v) := hTe
  obtain ⟨rx, hrx, hxrx⟩ := exists_repT hT x
  obtain ⟨ex, hex⟩ := hTe' x rx hxrx
  set Ny : Submodule K W := (LinearMap.ker ψ).map (emb x) with hNyd
  have hNy : Inv σ Ny := by
    rintro i _ ⟨v, hv, rfl⟩
    refine ⟨τ x i v, ?_, (heq x i v).symm⟩
    show ψ (τ x i v) = 0
    rw [hψ, LinearMap.mem_ker.1 hv, map_zero]
  set W1 : Submodule K W := (LinearMap.ker ψ).map (emb rx ∘ₗ (ex : M x →ₗ[K] M rx)) ⊔
    ⨆ r ∈ (repsT T).erase rx, LinearMap.range (emb r) with hW1d
  have hW1 : Inv σ W1 := by
    refine inv_sup ?_ (inv_iSup fun r => inv_iSup fun _ => hO r)
    rintro i _ ⟨v, hv, rfl⟩
    refine ⟨τ x i v, ?_, ?_⟩
    · show ψ (τ x i v) = 0
      rw [hψ, LinearMap.mem_ker.1 hv, map_zero]
    · simp only [LinearMap.comp_apply, heq, hex]
  have hsub : ∀ r ∈ (repsT T).erase rx, LinearMap.range (emb r) ≤ W1 := fun r hr =>
    le_trans (le_iSup₂_of_le r hr le_rfl) le_sup_right
  -- every simple subquotient is isomorphic to one below `W1`
  have hcov : ∀ {L0 U0 : Submodule K W}, SSQ σ L0 U0 →
      ∃ L' U', SSQ σ L' U' ∧ U' ≤ W1 ∧ IsoSQ σ L0 U0 L' U' := by
    intro L0 U0 h0
    obtain ⟨a, L1, U1, h1, hU1, i1⟩ := localize hO n le_rfl h0 (hD.top ▸ le_top)
    obtain ⟨ra, hra, hara⟩ := exists_repT hT a
    obtain ⟨ea, hea⟩ := hTe' a ra hara
    obtain ⟨h2, i2⟩ := h1.map _ (hΦ a ra ea hea) hU1 (hΦk a ra ea L1)
    have hU2 := hΦr a ra ea U1
    have i12 := isoSQ_trans h0.invU h1.invU i1 i2
    by_cases hr : ra = rx
    · obtain ⟨eb, heb⟩ := hTe' ra x (by rw [hr]; exact hT.symm hxrx)
      obtain ⟨h3, i3⟩ := h2.map _ (hΦ ra x eb heb) hU2 (hΦk ra x eb _)
      have hU3 := hΦr ra x eb (U1.map (emb ra ∘ₗ (ea : M a →ₗ[K] M ra) ∘ₗ prj a))
      have i13 := isoSQ_trans h0.invU h2.invU i12 i3
      set L3 := (L1.map (emb ra ∘ₗ (ea : M a →ₗ[K] M ra) ∘ₗ prj a)).map
        (emb x ∘ₗ (eb : M ra →ₗ[K] M x) ∘ₗ prj ra)
      set U3 := (U1.map (emb ra ∘ₗ (ea : M a →ₗ[K] M ra) ∘ₗ prj a)).map
        (emb x ∘ₗ (eb : M ra →ₗ[K] M x) ∘ₗ prj ra)
      by_cases hc : (U3 ⊓ Ny) ⊔ L3 = U3
      · obtain ⟨h4, i4⟩ := h3.inf hNy hc
        obtain ⟨h5, i5⟩ := h4.map _ (hΦ x rx ex hex) (inf_le_left.trans hU3) (hΦk x rx ex _)
        refine ⟨_, _, h5, ?_, isoSQ_trans h0.invU h4.invU (isoSQ_trans h0.invU h3.invU i13 i4) i5⟩
        refine le_trans ?_ le_sup_left
        rintro _ ⟨u, ⟨-, ⟨v, hv, rfl⟩⟩, rfl⟩
        exact ⟨v, hv, by simp [hD.pi]⟩
      · have hle : U3 ⊓ Ny ≤ L3 := by
          rcases h3.simple _ (inv_sup (inv_inf h3.invU hNy) h3.invL) le_sup_right
            (sup_le inf_le_left h3.lt.le) with e | e
          · exact e ▸ le_sup_left
          · exact absurd e hc
        obtain ⟨h4, i4⟩ := h3.sup hNy hle
        have hU4 : U3 ⊔ Ny ≤ LinearMap.range (emb x) :=
          sup_le hU3 (by rintro _ ⟨v, -, rfl⟩; exact ⟨v, rfl⟩)
        obtain ⟨h5, i5⟩ := h4.map (emb y ∘ₗ ψ ∘ₗ prj x) (hΦ x y ψ hψ) hU4 (by
          rintro _ ⟨v, rfl⟩ h
          simp only [LinearMap.comp_apply, hD.pi] at h
          have h1 : ψ v = 0 := hD.inj y (by rw [h, map_zero])
          exact le_sup_right (α := Submodule K W) (a := L3) ⟨v, h1, rfl⟩)
        have hU5 := hΦr x y ψ (U3 ⊔ Ny)
        obtain ⟨ry, hry, hyry⟩ := exists_repT hT y
        obtain ⟨ey, hey⟩ := hTe' y ry hyry
        obtain ⟨h6, i6⟩ := h5.map _ (hΦ y ry ey hey) hU5 (hΦk y ry ey _)
        have hne : ry ≠ rx := fun e => hxy (hT.trans hxrx (e ▸ hT.symm hyry))
        refine ⟨_, _, h6, le_trans (hΦr y ry ey _) (hsub ry (Finset.mem_erase.2 ⟨hne, hry⟩)), ?_⟩
        exact isoSQ_trans h0.invU h5.invU (isoSQ_trans h0.invU h4.invU
          (isoSQ_trans h0.invU h3.invU i13 i4) i5) i6
    · exact ⟨_, _, h2, le_trans hU2 (hsub ra (Finset.mem_erase.2 ⟨hr, hra⟩)), i12⟩
  have hcount := count_le L U hs hd hW1 fun j => hcov (hs j)
  have hW1le : finrank K W1 ≤
      finrank K (LinearMap.ker ψ) + ∑ r ∈ (repsT T).erase rx, finrank K (M r) := by
    refine le_trans (Submodule.finrank_add_le_finrank_add_finrank _ _) (add_le_add ?_ ?_)
    · exact Submodule.finrank_map_le _ _
    · refine le_trans (finrank_biSup_le _ _) (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
      exact hD.finrank_range r
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hxe : finrank K (M x) = finrank K (M rx) := ex.finrank_eq
  rw [← Finset.add_sum_erase _ _ hrx]
  omega

end Decomp

end Abstract

section PGroup

variable {p : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
  [FiniteDimensional (ZMod p) W] {Γ : Type*} [Group Γ]

/-- **A normal `p`-subgroup acts trivially on every simple subquotient** in characteristic `p`
(the fixed points of a `p`-group on the nonzero `p`-group `U/L` are nonzero, and they form an
invariant subspace). -/
theorem pgroup_triv (σ : Γ →* Module.End (ZMod p) W) {O : Subgroup Γ} (hO : O.Normal)
    (hp : IsPGroup p O) {L U : Submodule (ZMod p) W} (h : SSQ (fun γ => σ γ) L U) :
    ∀ o ∈ O, ∀ u ∈ U, σ o u - u ∈ L := by
  classical
  have hL : ∀ γ : Γ, L ≤ L.comap (σ γ) := fun γ u hu => h.invL γ u hu
  set Q : Submodule (ZMod p) (W ⧸ L) := U.map L.mkQ with hQ
  have hmapQ : ∀ (γ : Γ) (w : W), L.mapQ L (σ γ) (hL γ) (L.mkQ w) = L.mkQ (σ γ w) :=
    fun γ w => rfl
  have hQinv : ∀ (γ : Γ) (q : W ⧸ L), q ∈ Q → L.mapQ L (σ γ) (hL γ) q ∈ Q := by
    rintro γ _ ⟨u, hu, rfl⟩
    rw [hmapQ]; exact Submodule.mem_map_of_mem (h.invU γ u hu)
  let act : MulAction O Q :=
    { smul := fun o q => ⟨L.mapQ L (σ o) (hL o) q, hQinv o q q.2⟩
      one_smul := fun q => by
        obtain ⟨_, ⟨u, -, rfl⟩⟩ := q
        apply Subtype.ext
        show L.mapQ L (σ ((1 : O) : Γ)) (hL _) (L.mkQ u) = L.mkQ u
        rw [hmapQ, OneMemClass.coe_one, map_one, one_apply_eq_self]
      mul_smul := fun o o' q => by
        obtain ⟨_, ⟨u, -, rfl⟩⟩ := q
        apply Subtype.ext
        show L.mapQ L (σ ((o * o' : O) : Γ)) (hL _) (L.mkQ u) =
          L.mapQ L (σ o) (hL _) (L.mapQ L (σ o') (hL _) (L.mkQ u))
        rw [hmapQ, hmapQ, hmapQ, Subgroup.coe_mul, map_mul, mul_apply_eq_comp] }
  have : Finite W := Module.finite_of_finite (ZMod p)
  have : Finite (W ⧸ L) := Finite.of_surjective _ (Submodule.mkQ_surjective L)
  have : Finite Q := Subtype.finite
  -- `Q ≠ 0`
  have hQne : Q ≠ ⊥ := by
    intro hb
    apply h.lt.ne
    apply le_antisymm h.lt.le
    intro u hu
    have : L.mkQ u ∈ Q := Submodule.mem_map_of_mem hu
    rw [hb, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact this
  have hfr : 0 < finrank (ZMod p) Q := Nat.pos_of_ne_zero fun h0 => hQne (Submodule.finrank_eq_zero.1 h0)
  have hcard : Nat.card Q = p ^ finrank (ZMod p) Q := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hmod := hp.card_modEq_card_fixedPoints Q
  have h0fix : (0 : Q) ∈ MulAction.fixedPoints O Q := fun o => by
    apply Subtype.ext
    show L.mapQ L (σ o) (hL o) 0 = 0
    exact map_zero _
  have hdvd : p ∣ Nat.card (MulAction.fixedPoints O Q) :=
    (Nat.ModEq.dvd_iff hmod (dvd_refl p)).1 (by rw [hcard]; exact dvd_pow_self p hfr.ne')
  have hpos : 0 < Nat.card (MulAction.fixedPoints O Q) :=
    Nat.card_pos_iff.2 ⟨⟨⟨0, h0fix⟩⟩, inferInstance⟩
  have h1 : 1 < Nat.card (MulAction.fixedPoints O Q) :=
    lt_of_lt_of_le (Fact.out : p.Prime).one_lt (Nat.le_of_dvd hpos hdvd)
  have := Finite.one_lt_card_iff_nontrivial.1 h1
  obtain ⟨⟨⟨q, hq⟩, hqfix⟩, hx⟩ := exists_ne (⟨⟨0, Submodule.zero_mem _⟩, h0fix⟩ :
    MulAction.fixedPoints O Q)
  obtain ⟨u0, hu0, rfl⟩ := hq
  have hu0L : u0 ∉ L := by
    intro h'
    apply hx
    apply Subtype.ext; apply Subtype.ext
    show L.mkQ u0 = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h'
  have hfix0 : ∀ o ∈ O, σ o u0 - u0 ∈ L := fun o ho => by
    have := congrArg Subtype.val (hqfix ⟨o, ho⟩)
    change L.mkQ (σ o u0) = L.mkQ u0 at this
    exact (Submodule.Quotient.eq L).1 this
  let F : Submodule (ZMod p) W :=
    { carrier := {u | u ∈ U ∧ ∀ o ∈ O, σ o u - u ∈ L}
      add_mem' := fun {u v} hu hv => ⟨U.add_mem hu.1 hv.1, fun o ho => by
        have e : σ o (u + v) - (u + v) = (σ o u - u) + (σ o v - v) := by rw [map_add]; abel
        rw [e]; exact L.add_mem (hu.2 o ho) (hv.2 o ho)⟩
      zero_mem' := ⟨U.zero_mem, fun o _ => by simp⟩
      smul_mem' := fun c u hu => ⟨U.smul_mem c hu.1, fun o ho => by
        have e : σ o (c • u) - c • u = c • (σ o u - u) := by rw [map_smul, smul_sub]
        rw [e]; exact L.smul_mem c (hu.2 o ho)⟩ }
  have hFinv : Inv (fun γ => σ γ) F := fun γ u hu => ⟨h.invU γ u hu.1, fun o ho => by
    have hc : γ⁻¹ * o * γ ∈ O := by simpa using hO.conj_mem o ho γ⁻¹
    have e1 : σ γ (σ (γ⁻¹ * o * γ) u) = σ o (σ γ u) := by
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
      congr 2; group
    rw [← e1, ← map_sub]
    exact h.invL γ _ (hu.2 _ hc)⟩
  rcases h.simple F hFinv (fun l hl => ⟨h.lt.le hl, fun o _ => L.sub_mem (h.invL o l hl) hl⟩)
    (fun u hu => hu.1) with e | e
  · exact absurd (show u0 ∈ L from e ▸ (⟨hu0, hfix0⟩ : u0 ∈ F)) hu0L
  · intro o ho u hu
    exact (show u ∈ F from e ▸ hu).2 o ho

end PGroup

section Sub

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {Γ : Type*} [Group Γ]

/-- **Passing to a subgroup `E` with `Γ = E O`**, `O` acting trivially on the simple
subquotients: a family of pairwise non-isomorphic nontrivial simple subquotients for `Γ` is a
family of pairwise non-isomorphic simple subquotients for `E`; so `typeSum` for `Γ` is at most any
bound for the families of `E`. -/
theorem typeSum_le_of_sub (σ : Γ →* Module.End K W) (E O : Subgroup Γ)
    (hEO : ∀ γ : Γ, ∃ e ∈ E, ∃ o ∈ O, γ = e * o)
    (htriv : ∀ L U, SSQ (fun γ => σ γ) L U → ∀ o ∈ O, ∀ u ∈ U, σ o u - u ∈ L) (X : ℕ)
    (hX : ∀ (k : ℕ) (L U : Fin k → Submodule K W),
      (∀ j, SSQ (fun e : E => σ e) (L j) (U j)) →
      (∀ j j', IsoSQ (fun e : E => σ e) (L j) (U j) (L j') (U j') → j = j') →
      ∑ j, (finrank K (U j) - finrank K (L j)) ≤ X) :
    typeSum (fun γ => σ γ) ≤ X := by
  refine csSup_le ⟨0, ?_⟩ ?_
  · exact ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by simp⟩
  rintro _ ⟨k, L, U, hsimp, hdist, rfl⟩
  have hs : ∀ j, SSQ (fun γ => σ γ) (L j) (U j) := fun j => SSQ.of_simpleSQ (hsimp j)
  -- the action of `γ = e o` on a subquotient is that of `e`
  have hred : ∀ j, ∀ γ : Γ, ∀ e ∈ E, ∀ o ∈ O, γ = e * o → ∀ u ∈ U j,
      σ γ u - σ e u ∈ L j := by
    intro j γ e he o ho hγ u hu
    have h1 := htriv _ _ (hs j) o ho u hu
    rw [hγ, map_mul, mul_apply_eq_comp, ← map_sub]
    exact (hs j).invL e _ h1
  refine hX k L U (fun j => ⟨fun e u hu => (hs j).invL e u hu, fun e u hu => (hs j).invU e u hu,
    (hs j).lt, fun N hN h1 h2 => (hs j).simple N (fun γ u hu => ?_) h1 h2⟩) (fun j j' hi => ?_)
  · obtain ⟨e, he, o, ho, hγ⟩ := hEO γ
    have h3 := hred j γ e he o ho hγ u (h2 hu)
    have : σ γ u = (σ γ u - σ e u) + σ e u := by abel
    rw [this]
    exact N.add_mem (h1 h3) (hN ⟨e, he⟩ u hu)
  · apply hdist j j'
    obtain ⟨φ, m1, k1, s1, e1⟩ := hi
    refine ⟨φ, m1, k1, s1, fun γ u hu => ?_⟩
    obtain ⟨e, he, o, ho, hγ⟩ := hEO γ
    have h3 := hred j γ e he o ho hγ u hu
    have h4 := hred j' γ e he o ho hγ (φ u) (m1 u hu)
    have h5 : φ (σ γ u - σ e u) ∈ L j' :=
      (k1 _ ((U j).sub_mem ((hs j).invU γ u hu) ((hs j).invU e u hu))).2 h3
    have e2 : φ (σ γ u) - σ γ (φ u) =
        φ (σ γ u - σ e u) + (φ (σ e u) - σ e (φ u)) - (σ γ (φ u) - σ e (φ u)) := by
      rw [map_sub]; abel
    rw [e2]
    exact (L j').sub_mem ((L j').add_mem h5 (e1 ⟨e, he⟩ u hu)) h4

end Sub

end GroupIso.W18Nu
