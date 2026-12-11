import GroupIso.ThreeTensor.TTI2.Deep.W19Nu.Merge

/-!
# A lower bound for the number of distinct simple constituents

Elementary module theory for the proof that the measure `ν` of `tensor:tensor-details` does not
increase along a segment (the path argument of `tensor:g7-image-budget`,
with the radical-filtration step of `tensor:g7-centralizer-progress`:
"Every simple `H_1`-constituent of `W` consequently occurs in the restriction of one of these
modules").

Let `σ` be a family of linear maps of a finite-dimensional space `W` (the selected classical
product of the old call on `V ⊕ V^*`), and `τ = σ ∘ c` a subfamily (a subgroup `Λ` of the new
group mapping into the old product). Given simple nonzero `τ`-subquotients `X_t` of `W`, pairwise
non-isomorphic and each of more than half the dimension of a `σ`-invariant subspace containing
it (the new occurrences, inside the old ones), the sum of their dimensions is at most `typeSum σ`.

* `exists_sigma_factor`: a `τ`-simple subquotient of a `σ`-invariant `B` is isomorphic to a
  `τ`-simple subquotient of a `σ`-simple subquotient of `B` (the least covering `σ`-invariant
  subspace and a maximal one below it);
* `transport_ssq`: an isomorphism of subquotients carries the simple subquotients between them;
* `iso_of_isoSQ`: an isomorphism of two presented subquotients is an isomorphism of the presented
  spaces (the end of the proof of `W19Nu.iso_of_two`);
* `typeSum_ge`: the lower bound.

Not a numbered environment; all proved.
-/

namespace GroupIso.W20Cent

open Module GroupIso.W14G7P GroupIso.W17Nu GroupIso.W18Nu GroupIso.W19Nu

section Lin

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

section Gen

variable {J : Type*} {τ : J → (W →ₗ[K] W)}

/-- An isomorphism of subquotients for a family restricts to every subfamily. -/
theorem IsoSQ.comp {ι : Type*} {σ : ι → (W →ₗ[K] W)} {L U L' U' : Submodule K W}
    (h : IsoSQ σ L U L' U') (c : J → ι) : IsoSQ (fun j => σ (c j)) L U L' U' := by
  obtain ⟨φ, m1, k1, s1, e1⟩ := h
  exact ⟨φ, m1, k1, s1, fun j => e1 (c j)⟩

/-- `X.map φ ⊔ A'` is invariant when `φ` is equivariant on `X` modulo the invariant `A'`. -/
theorem inv_map_sup {X B A' : Submodule K W} {φ : W →ₗ[K] W} (hX : Inv τ X) (hXB : X ≤ B)
    (hA' : Inv τ A') (e1 : ∀ i, ∀ u ∈ B, φ (τ i u) - τ i (φ u) ∈ A') :
    Inv τ (X.map φ ⊔ A') := by
  intro i v hv
  obtain ⟨y, ⟨x, hx, rfl⟩, a, ha, rfl⟩ := Submodule.mem_sup.1 hv
  have e : τ i (φ x + a) = φ (τ i x) - (φ (τ i x) - τ i (φ x)) + τ i a := by
    rw [map_add]; abel
  rw [e]
  exact Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.mem_sup_left (Submodule.mem_map_of_mem (hX i x hx)))
    (Submodule.mem_sup_right (e1 i x (hXB hx)))) (Submodule.mem_sup_right (hA' i a ha))

/-- **An isomorphism of subquotients carries the simple subquotients between them**: if
`B/A ≅ B'/A'` and `L/U` is a simple subquotient with `A ≤ L`, `U ≤ B`, then `U/L` is isomorphic
to a simple subquotient between `A'` and `B'`. -/
theorem transport_ssq {A B A' B' L U : Submodule K W} (hA' : Inv τ A') (hA'B' : A' ≤ B')
    (hiso : IsoSQ τ A B A' B') (hAL : A ≤ L) (hUB : U ≤ B) (h : SSQ τ L U) :
    ∃ L₂ U₂, SSQ τ L₂ U₂ ∧ A' ≤ L₂ ∧ U₂ ≤ B' ∧ IsoSQ τ L U L₂ U₂ := by
  obtain ⟨φ, m1, k1, -, e1⟩ := hiso
  have hLU := h.lt.le
  have hLB : L ≤ B := hLU.trans hUB
  have key : ∀ u ∈ U, φ u ∈ L.map φ ⊔ A' → u ∈ L := by
    intro u hu hmem
    obtain ⟨y, ⟨l, hl, rfl⟩, a, ha, hya⟩ := Submodule.mem_sup.1 hmem
    have hd : φ (u - l) ∈ A' := by
      have : φ (u - l) = a := by rw [map_sub, ← hya]; abel
      rw [this]; exact ha
    have := (k1 _ (B.sub_mem (hUB hu) (hLB hl))).1 hd
    have := L.add_mem (hAL this) hl
    simpa using this
  have hL₂ : Inv τ (L.map φ ⊔ A') := inv_map_sup h.invL hLB hA' e1
  have hU₂ : Inv τ (U.map φ ⊔ A') := inv_map_sup h.invU hUB hA' e1
  have hle : L.map φ ⊔ A' ≤ U.map φ ⊔ A' := sup_le_sup_right (Submodule.map_mono hLU) _
  refine ⟨L.map φ ⊔ A', U.map φ ⊔ A', ⟨hL₂, hU₂, lt_of_le_of_ne hle ?_, ?_⟩, le_sup_right,
    sup_le (by rintro _ ⟨u, hu, rfl⟩; exact m1 u (hUB hu)) hA'B', ⟨φ, ?_, ?_, ?_, ?_⟩⟩
  · intro he
    obtain ⟨u, huU, huL⟩ := IsConcreteLE.exists_of_lt h.lt
    have : φ u ∈ U.map φ ⊔ A' := Submodule.mem_sup_left (Submodule.mem_map_of_mem huU)
    rw [← he] at this
    exact huL (key u huU this)
  · intro M hM hLM hMU
    have hM' : Inv τ (U ⊓ M.comap φ) := by
      intro i u hu
      refine ⟨h.invU i u hu.1, ?_⟩
      show φ (τ i u) ∈ M
      have e : φ (τ i u) = τ i (φ u) + (φ (τ i u) - τ i (φ u)) := by abel
      rw [e]
      exact M.add_mem (hM i _ hu.2) (hLM (Submodule.mem_sup_right (e1 i u (hUB hu.1))))
    rcases h.simple _ hM' (fun l hl => ⟨hLU hl, hLM (Submodule.mem_sup_left
        (Submodule.mem_map_of_mem hl))⟩) inf_le_left with e | e
    · left
      refine le_antisymm (fun x hx => ?_) hLM
      obtain ⟨y, ⟨u, hu, rfl⟩, a, ha, rfl⟩ := Submodule.mem_sup.1 (hMU hx)
      have hφu : φ u ∈ M := by
        have := M.sub_mem hx (hLM (Submodule.mem_sup_right ha))
        simpa using this
      have hu' : u ∈ U ⊓ M.comap φ := ⟨hu, hφu⟩
      rw [e] at hu'
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem hu'))
        (Submodule.mem_sup_right ha)
    · right
      refine le_antisymm hMU (sup_le ?_ (le_sup_right.trans hLM))
      rintro _ ⟨u, hu, rfl⟩
      have : u ∈ U ⊓ M.comap φ := by rw [e]; exact hu
      exact this.2
  · intro u hu
    exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hu)
  · intro u hu
    exact ⟨key u hu, fun hl => Submodule.mem_sup_left (Submodule.mem_map_of_mem hl)⟩
  · intro u' hu'
    obtain ⟨y, ⟨u, hu, rfl⟩, a, ha, rfl⟩ := Submodule.mem_sup.1 hu'
    refine ⟨u, hu, ?_⟩
    rw [add_sub_cancel_left]
    exact Submodule.mem_sup_right ha
  · intro i u hu
    exact Submodule.mem_sup_right (e1 i u (hUB hu))

/-- An isomorphism of subquotients onto a subquotient on which `τ` acts trivially forces `τ` to
act trivially. -/
theorem triv_of_iso {L U L'' U'' : Submodule K W} (hU : Inv τ U) (hiso : IsoSQ τ L U L'' U'')
    (htriv : ∀ i, ∀ u ∈ U'', τ i u - u ∈ L'') : ∀ i, ∀ u ∈ U, τ i u - u ∈ L := by
  obtain ⟨φ, m1, k1, -, e1⟩ := hiso
  intro i u hu
  refine (k1 _ (U.sub_mem (hU i u hu) hu)).1 ?_
  have e : φ (τ i u - u) = (φ (τ i u) - τ i (φ u)) + (τ i (φ u) - φ u) := by
    rw [map_sub]; abel
  rw [e]
  exact Submodule.add_mem _ (e1 i u hu) (htriv i _ (m1 u hu))

end Gen

variable [FiniteDimensional K W] {ι J : Type*} (σ : ι → (W →ₗ[K] W)) (c : J → ι)

/-- **A `τ`-simple subquotient lies in a `σ`-simple one** (`tensor:g7-centralizer-progress`: "Every simple
`H_1`-constituent of `W` consequently occurs in the restriction of one of these modules"): for
`τ = σ ∘ c`, a `τ`-simple subquotient `U/L` of a `σ`-invariant `B` is isomorphic to a `τ`-simple
subquotient lying between `L'` and `U'`, for a `σ`-simple subquotient `U'/L'` of `B`. -/
theorem exists_sigma_factor {L U B : Submodule K W} (h : SSQ (fun j => σ (c j)) L U)
    (hB : Inv σ B) (hUB : U ≤ B) :
    ∃ L' U', SSQ σ L' U' ∧ U' ≤ B ∧ ∃ L'' U'', SSQ (fun j => σ (c j)) L'' U'' ∧ L' ≤ L'' ∧
      U'' ≤ U' ∧ IsoSQ (fun j => σ (c j)) L U L'' U'' := by
  classical
  have hinvτ : ∀ {M : Submodule K W}, Inv σ M → Inv (fun j => σ (c j)) M := fun hM j => hM (c j)
  -- the least covering `σ`-invariant subspace of `B`
  have hex : ∃ k, ∃ M : Submodule K W, Inv σ M ∧ M ≤ B ∧ ¬ M ⊓ U ≤ L ∧ finrank K M = k :=
    ⟨_, B, hB, le_rfl, by rw [inf_eq_right.2 hUB]; exact not_le_of_gt h.lt, rfl⟩
  obtain ⟨U₀, hU₀i, hU₀B, hU₀c, hU₀k⟩ := Nat.find_spec hex
  have hmin : ∀ M : Submodule K W, Inv σ M → M ≤ B → ¬ M ⊓ U ≤ L →
      finrank K U₀ ≤ finrank K M := fun M h1 h2 h3 => by
    rw [hU₀k]; exact Nat.find_min' hex ⟨M, h1, h2, h3, rfl⟩
  have hU₀ne : ⊥ < U₀ := by
    rw [bot_lt_iff_ne_bot]
    rintro rfl
    exact hU₀c (by simp)
  -- a maximal `σ`-invariant subspace strictly below `U₀`
  have hex2 : ∃ k, ∃ M : Submodule K W, Inv σ M ∧ M < U₀ ∧ finrank K M + k = finrank K U₀ :=
    ⟨finrank K U₀, ⊥, inv_bot (σ := σ), hU₀ne, by simp⟩
  obtain ⟨L₀, hL₀i, hL₀lt, hL₀k⟩ := Nat.find_spec hex2
  have hmax : ∀ M : Submodule K W, Inv σ M → M < U₀ → finrank K M ≤ finrank K L₀ := by
    intro M h1 h2
    have h3 := Submodule.finrank_mono h2.le
    have := Nat.find_min' hex2 ⟨M, h1, h2, Nat.add_sub_cancel' h3⟩
    omega
  have hsimp : SSQ σ L₀ U₀ := by
    refine ⟨hL₀i, hU₀i, hL₀lt, fun M hM h1 h2 => ?_⟩
    by_cases hMU : M = U₀
    · exact Or.inr hMU
    · left
      exact (Submodule.eq_of_le_of_finrank_le h1 (hmax M hM (lt_of_le_of_ne h2 hMU))).symm
  have hL₀U : L₀ ⊓ U ≤ L := by
    by_contra hc
    have := hmin L₀ hL₀i (hL₀lt.le.trans hU₀B) hc
    have := Submodule.finrank_lt_finrank_of_lt hL₀lt
    omega
  -- the `τ`-simple subquotient inside `U₀/L₀`
  have hs1 : (U ⊓ U₀) ⊔ L = U := by
    have hinv : Inv (fun j => σ (c j)) ((U ⊓ U₀) ⊔ L) :=
      GroupIso.W17Nu.inv_sup (GroupIso.W17Nu.inv_inf h.invU (hinvτ hU₀i)) h.invL
    rcases h.simple _ hinv le_sup_right (sup_le inf_le_left h.lt.le) with e | e
    · exact absurd (by rw [inf_comm]; exact le_sup_left.trans e.le) hU₀c
    · exact e
  obtain ⟨s1, i1⟩ := h.inf (hinvτ hU₀i) hs1
  have hcap : (U ⊓ U₀) ⊓ L₀ ≤ L ⊓ U₀ := fun x hx =>
    ⟨hL₀U ⟨hx.2, hx.1.1⟩, hx.1.2⟩
  obtain ⟨s2, i2⟩ := s1.sup (hinvτ hL₀i) hcap
  refine ⟨L₀, U₀, hsimp, hU₀B, _, _, s2, le_sup_right, sup_le inf_le_right hL₀lt.le,
    isoSQ_trans h.invU s1.invU i1 i2⟩

omit [FiniteDimensional K W] in
/-- **An isomorphism of presented subquotients gives an isomorphism of the presented spaces**
(the end of the proof of `W19Nu.iso_of_two`). -/
theorem iso_of_isoSQ {τs : ι → (W →ₗ[K] W)} {X₁ X₂ : Type*} [AddCommGroup X₁] [Module K X₁]
    [AddCommGroup X₂] [Module K X₂] {τ₁ : ι → (X₁ →ₗ[K] X₁)} {τ₂ : ι → (X₂ →ₗ[K] X₂)}
    {U₁ U₂ : Submodule K W} {π₁ : W →ₗ[K] X₁} {π₂ : W →ₗ[K] X₂} (h1 : SubPres τs τ₁ U₁ π₁)
    (h2 : SubPres τs τ₂ U₂ π₂)
    (hiso : IsoSQ τs (U₁ ⊓ LinearMap.ker π₁) U₁ (U₂ ⊓ LinearMap.ker π₂) U₂) :
    ∃ e : X₁ ≃ₗ[K] X₂, ∀ i x, e (τ₁ i x) = τ₂ i (e x) := by
  set L₂ := U₂ ⊓ LinearMap.ker π₂ with hL₂
  obtain ⟨φ, m1, k1, s1', e1⟩ := hiso
  set π₁' : U₁ →ₗ[K] X₁ := π₁.comp U₁.subtype with hπ₁'
  obtain ⟨r, hr⟩ := π₁'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun x => by
    obtain ⟨u, hu, rfl⟩ := h1.surj x
    exact ⟨⟨u, hu⟩, rfl⟩)
  set s : X₁ →ₗ[K] W := U₁.subtype.comp r with hs
  have hsU : ∀ x, s x ∈ U₁ := fun x => (r x).2
  have hsπ : ∀ x, π₁ (s x) = x := fun x => LinearMap.congr_fun hr x
  have hL2 : ∀ w ∈ L₂, π₂ w = 0 := fun w hw => hw.2
  have hlift : ∀ u ∈ U₁, φ (s (π₁ u)) - φ u ∈ L₂ := by
    intro u hu
    rw [← map_sub]
    refine (k1 _ (U₁.sub_mem (hsU _) hu)).2 ⟨U₁.sub_mem (hsU _) hu, ?_⟩
    show π₁ (s (π₁ u) - u) = 0
    rw [map_sub, hsπ, sub_self]
  set F : X₁ →ₗ[K] X₂ := π₂.comp (φ.comp s) with hF
  have hFapp : ∀ x, F x = π₂ (φ (s x)) := fun _ => rfl
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have h0 : φ (s x) ∈ L₂ := ⟨m1 _ (hsU x), hx⟩
    have : π₁ (s x) = 0 := ((k1 _ (hsU x)).1 h0).2
    rw [hsπ] at this
    exact this
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨u₂, hu₂, rfl⟩ := h2.surj y
    obtain ⟨u, hu, hd⟩ := s1' u₂ hu₂
    refine ⟨π₁ u, ?_⟩
    rw [hFapp]
    have e2 := hL2 _ (hlift u hu)
    have e3 := hL2 _ hd
    rw [map_sub] at e2 e3
    rw [sub_eq_zero] at e2 e3
    rw [e2, e3]
  refine ⟨LinearEquiv.ofBijective F ⟨hinj, hsurj⟩, fun i x => ?_⟩
  show F (τ₁ i x) = τ₂ i (F x)
  rw [hFapp, hFapp]
  have hx1 : s (τ₁ i x) - τs i (s x) ∈ U₁ ⊓ LinearMap.ker π₁ := by
    refine ⟨U₁.sub_mem (hsU _) (h1.inv i _ (hsU x)), ?_⟩
    show π₁ (s (τ₁ i x) - τs i (s x)) = 0
    rw [map_sub, hsπ, h1.equiv i _ (hsU x), hsπ, sub_self]
  have hx2 : φ (s (τ₁ i x) - τs i (s x)) ∈ L₂ :=
    (k1 _ (U₁.sub_mem (hsU _) (h1.inv i _ (hsU x)))).2 hx1
  have e4 := hL2 _ hx2
  rw [map_sub, map_sub, sub_eq_zero] at e4
  rw [e4]
  have e5 := hL2 _ (e1 i _ (hsU x))
  rw [map_sub, sub_eq_zero] at e5
  rw [e5, h2.equiv i _ (m1 _ (hsU x))]

/-- **The lower bound for `typeSum`** (`tensor:g7-centralizer-progress`, `tensor:g7-image-budget`). Let `τ = σ ∘ c`,
and let `X_t` (`t < r`) be simple nonzero spaces presented as `τ`-subquotients `U_t` of `W`,
pairwise non-isomorphic, each `U_t` inside a `σ`-invariant `B_t` with `dim B_t < 2 dim X_t`.
Then `Σ_t dim X_t ≤ typeSum σ`: each `X_t` lies in a `σ`-simple subquotient `F_t` of `B_t`
(`exists_sigma_factor`), which is nontrivial, and two of them are not isomorphic: otherwise
`X_t` and `X_s` would be non-isomorphic `τ`-constituents of one `F_t` (`transport_ssq`), of total
dimension more than `dim F_t` (Jordan–Hölder, `W18Nu.count`). -/
theorem typeSum_ge {r : ℕ} {X : Fin r → Type*} [∀ t, AddCommGroup (X t)] [∀ t, Module K (X t)]
    [∀ t, Nontrivial (X t)] (τ : ∀ t, J → (X t →ₗ[K] X t)) (U : Fin r → Submodule K W)
    (π : ∀ t, W →ₗ[K] X t) (hP : ∀ t, SubPres (fun j => σ (c j)) (τ t) (U t) (π t))
    (hs : ∀ t, ∀ N : Submodule K (X t), Inv (τ t) N → N = ⊥ ∨ N = ⊤)
    (hnt : ∀ t, ∃ j x, τ t j x ≠ x)
    (hd : ∀ t t', (∃ e : X t ≃ₗ[K] X t', ∀ j x, e (τ t j x) = τ t' j (e x)) → t = t')
    (B : Fin r → Submodule K W) (hB : ∀ t, Inv σ (B t)) (hUB : ∀ t, U t ≤ B t)
    (hbig : ∀ t, finrank K (B t) < 2 * finrank K (X t)) :
    ∑ t, finrank K (X t) ≤ typeSum σ := by
  classical
  have hssq : ∀ t, SSQ (fun j => σ (c j)) (U t ⊓ LinearMap.ker (π t)) (U t) :=
    fun t => (hP t).ssq (hs t)
  choose L' U' hS' hU'B L'' U'' hS'' hL'' hU'' hI using
    fun t => exists_sigma_factor σ c (hssq t) (hB t) (hUB t)
  have hinvτ : ∀ {M : Submodule K W}, Inv σ M → Inv (fun j => σ (c j)) M := fun hM j => hM (c j)
  have hdimX : ∀ t, finrank K (X t) = finrank K (U'' t) - finrank K (L'' t) := by
    intro t
    rw [← (hP t).finrank_eq]
    exact finrank_eq_of_isoSQ inf_le_left (hS'' t).lt.le (hI t)
  have hdimF : ∀ t, finrank K (X t) ≤ finrank K (U' t) - finrank K (L' t) := by
    intro t
    rw [hdimX t]
    have := Submodule.finrank_mono (hU'' t)
    have := Submodule.finrank_mono (hL'' t)
    have := Submodule.finrank_mono (hS'' t).lt.le
    omega
  -- the `σ`-simple subquotients are nontrivial
  have hnt' : ∀ t, ∃ i, ∃ u ∈ U' t, σ i u - u ∉ L' t := by
    intro t
    by_contra hall
    push Not at hall
    have h1 : ∀ j, ∀ u ∈ U'' t, σ (c j) u - u ∈ L'' t :=
      fun j u hu => hL'' t (hall (c j) u (hU'' t hu))
    have h2 := triv_of_iso (hP t).inv (hI t) h1
    obtain ⟨j, x, hx⟩ := hnt t
    obtain ⟨u, hu, rfl⟩ := (hP t).surj x
    apply hx
    have := LinearMap.mem_ker.1 (Submodule.mem_inf.1 (h2 j u hu)).2
    rw [map_sub, (hP t).equiv j u hu, sub_eq_zero] at this
    exact this
  -- two of them are not isomorphic
  have hdist : ∀ t s, IsoSQ σ (L' t) (U' t) (L' s) (U' s) → t = s := by
    intro t s hts
    by_contra hne
    have hst : IsoSQ (fun j => σ (c j)) (L' s) (U' s) (L' t) (U' t) :=
      IsoSQ.comp (isoSQ_symm (hS' t).invU (hS' s).invU (hS' s).invL hts) c
    obtain ⟨L₂, U₂, hS₂, hL₂, hU₂, hI₂⟩ := transport_ssq (hinvτ (hS' t).invL) (hS' t).lt.le hst
      (hL'' s) (hU'' s) (hS'' s)
    -- `X_t` and `X_s` are non-isomorphic constituents of `U'_t/L'_t`
    have hnotiso : ∀ a b : Fin 2,
        IsoSQ (fun j => σ (c j)) (![U t ⊓ LinearMap.ker (π t), U s ⊓ LinearMap.ker (π s)] a)
          (![U t, U s] a) (![U t ⊓ LinearMap.ker (π t), U s ⊓ LinearMap.ker (π s)] b)
          (![U t, U s] b) → a = b := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd (hd t s (iso_of_isoSQ (hP t) (hP s) hab)) hne
      · exact absurd (hd s t (iso_of_isoSQ (hP s) (hP t) hab)).symm hne
      · rfl
    have hc := count (σ := fun j => σ (c j))
      ![U t ⊓ LinearMap.ker (π t), U s ⊓ LinearMap.ker (π s)] ![U t, U s]
      (fun a => by fin_cases a <;> simp [hssq]) _ (L' t) (U' t) le_rfl (hS' t).lt.le
      (hinvτ (hS' t).invL) (hinvτ (hS' t).invU) Finset.univ (fun a _ b _ h => hnotiso a b h)
      (fun a _ => by
        fin_cases a
        · exact ⟨L'' t, U'' t, hS'' t, hL'' t, hU'' t, hI t⟩
        · exact ⟨L₂, U₂, hS₂, hL₂, hU₂,
            isoSQ_trans (hP s).inv (hS'' s).invU (hI s) hI₂⟩)
    have hc' : (finrank K (U t) - finrank K (U t ⊓ LinearMap.ker (π t) : Submodule K W)) +
        (finrank K (U s) - finrank K (U s ⊓ LinearMap.ker (π s) : Submodule K W)) ≤
        finrank K (U' t) - finrank K (L' t) := by
      rw [Fin.sum_univ_two] at hc; exact hc
    rw [(hP t).finrank_eq, (hP s).finrank_eq] at hc'
    have e := finrank_eq_of_isoSQ (hS' t).lt.le (hS' s).lt.le hts
    have h1 := Submodule.finrank_mono (hU'B t)
    have h2 := Submodule.finrank_mono (hU'B s)
    have h3 := hbig t
    have h4 := hbig s
    omega
  -- the family of the `σ`-simple subquotients
  have hbdd : BddAbove {n | ∃ (k : ℕ) (L U : Fin k → Submodule K W),
      (∀ j, SimpleSQ σ (L j) (U j)) ∧ (∀ j j', IsoSQ σ (L j) (U j) (L j') (U j') → j = j') ∧
      n = ∑ j, (finrank K (U j) - finrank K (L j))} := by
    refine ⟨finrank K W, ?_⟩
    rintro n ⟨k, L, U, hS, hD, rfl⟩
    have := count_le (σ := σ) L U (fun j => SSQ.of_simpleSQ (hS j)) hD (inv_top (σ := σ))
      (fun j => ⟨L j, U j, SSQ.of_simpleSQ (hS j), le_top,
        isoSQ_refl (hS j).lt.le⟩)
    rwa [finrank_top] at this
  refine le_trans (Finset.sum_le_sum fun t _ => hdimF t) (le_csSup hbdd ⟨r, L', U',
    fun t => ⟨(hS' t).invL, (hS' t).invU, (hS' t).lt, (hS' t).simple, ?_⟩, hdist, rfl⟩)
  obtain ⟨i, u, hu, hnu⟩ := hnt' t
  exact ⟨i, u, hu, hnu⟩

end Lin

end GroupIso.W20Cent
