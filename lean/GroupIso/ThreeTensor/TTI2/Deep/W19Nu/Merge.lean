import GroupIso.ThreeTensor.TTI2.Deep.W18Nu.JH

/-!
# Two large simple subquotients of one module are isomorphic

Elementary module theory for the path argument of `tensor:g7-image-budget`: "Until the reset test holds, each occurrence has at most one continuing constituent
of dimension greater than `127 a_i/128`: two such constituents cannot fit in that original argument.
[...] Two previously isomorphic occurrences remain isomorphic after restriction and selection of
their unique large constituents."

For a family `σ` of linear maps of a finite-dimensional space `W`:

* `SubPres σ τ U π`: the space `X` with the maps `τ` is a subquotient of `W`, presented by an
  invariant subspace `U` and a linear map `π : W → X` mapping `U` onto `X` equivariantly (the
  subquotient is `U / (U ⊓ ker π)`);
* `iso_of_two`: two simple nonzero subquotients of `W`, each of dimension more than half of
  `dim W`, are isomorphic (Jordan–Hölder, `W18Nu.count_le`);
* `merge`: the same for a subquotient of `W` and one of a space `V` with an equivariant isomorphism
  `V ≅ W` (an old intertwiner of two occurrences of the same type);
* `SubPres.dual`: a subquotient presentation for matrices gives one for the transposed matrices
  (the formal duals: `(U/L)^* ≅ L^⊥/U^⊥`).

Not a numbered environment.
-/

namespace GroupIso.W19Nu

open Module GroupIso.W14G7P GroupIso.W17Nu GroupIso.W18Nu

section Sub

variable {K W X ι : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

/-- **A subquotient presentation**: `U` is invariant under every `σ i`, `π` maps `U` onto `X`, and
`π (σ i u) = τ i (π u)` on `U`. -/
structure SubPres (σ : ι → (W →ₗ[K] W)) (τ : ι → (X →ₗ[K] X)) (U : Submodule K W)
    (π : W →ₗ[K] X) : Prop where
  inv : Inv σ U
  surj : ∀ x, ∃ u ∈ U, π u = x
  equiv : ∀ i, ∀ u ∈ U, π (σ i u) = τ i (π u)

variable {σ : ι → (W →ₗ[K] W)} {τ : ι → (X →ₗ[K] X)} {U : Submodule K W} {π : W →ₗ[K] X}

/-- The kernel `U ⊓ ker π` of a presentation is invariant. -/
theorem SubPres.invL (h : SubPres σ τ U π) : Inv σ (U ⊓ LinearMap.ker π) := by
  intro i u hu
  refine ⟨h.inv i u hu.1, ?_⟩
  show π (σ i u) = 0
  rw [h.equiv i u hu.1, show π u = 0 from hu.2, map_zero]

/-- **A presentation of a simple nonzero space is a simple subquotient.** -/
theorem SubPres.ssq (h : SubPres σ τ U π) (hs : ∀ N : Submodule K X, Inv τ N → N = ⊥ ∨ N = ⊤)
    [Nontrivial X] : SSQ σ (U ⊓ LinearMap.ker π) U := by
  refine ⟨h.invL, h.inv, lt_of_le_of_ne inf_le_left fun he => ?_, fun M hM h1 h2 => ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : X)
    obtain ⟨u, hu, rfl⟩ := h.surj x
    have : u ∈ U ⊓ LinearMap.ker π := by rw [he]; exact hu
    exact hx this.2
  · have hMi : Inv τ (M.map π) := by
      rintro i _ ⟨m, hm, rfl⟩
      rw [← h.equiv i m (h2 hm)]
      exact Submodule.mem_map_of_mem (hM i m hm)
    rcases hs _ hMi with e | e
    · left
      refine le_antisymm (fun m hm => ⟨h2 hm, ?_⟩) h1
      have : π m ∈ M.map π := Submodule.mem_map_of_mem hm
      rw [e] at this
      exact (Submodule.mem_bot K).1 this
    · right
      refine le_antisymm h2 fun u hu => ?_
      have : π u ∈ M.map π := e ▸ Submodule.mem_top
      obtain ⟨m, hm, hmu⟩ := this
      have hl : u - m ∈ U ⊓ LinearMap.ker π :=
        ⟨U.sub_mem hu (h2 hm), by simp [LinearMap.mem_ker, hmu]⟩
      have := M.add_mem (h1 hl) hm
      simpa using this

/-- **The dimension of a presented subquotient.** -/
theorem SubPres.finrank_eq [FiniteDimensional K W] (h : SubPres σ τ U π) :
    finrank K U - finrank K (U ⊓ LinearMap.ker π : Submodule K W) = finrank K X := by
  set π' : U →ₗ[K] X := π.comp U.subtype with hπ'
  have hr : LinearMap.range π' = ⊤ := by
    refine LinearMap.range_eq_top.2 fun x => ?_
    obtain ⟨u, hu, rfl⟩ := h.surj x
    exact ⟨⟨u, hu⟩, rfl⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker π'
  rw [hr, finrank_top] at hrk
  have hk : LinearMap.ker π' = (U ⊓ LinearMap.ker π).comap U.subtype := by
    ext ⟨u, hu⟩
    simp [hπ', LinearMap.mem_ker]
  have he : finrank K (LinearMap.ker π') = finrank K (U ⊓ LinearMap.ker π : Submodule K W) := by
    rw [hk]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  omega

/-- The identity isomorphism of a subquotient. -/
theorem isoSQ_refl {L U : Submodule K W} (h : L ≤ U) : IsoSQ σ L U L U :=
  isoSQ_id le_rfl (inf_eq_right.2 h) (sup_eq_left.2 h)

variable {X₁ X₂ : Type*} [AddCommGroup X₁] [Module K X₁] [AddCommGroup X₂] [Module K X₂]
  {τ₁ : ι → (X₁ →ₗ[K] X₁)} {τ₂ : ι → (X₂ →ₗ[K] X₂)} {U₁ U₂ : Submodule K W}
  {π₁ : W →ₗ[K] X₁} {π₂ : W →ₗ[K] X₂}

/-- **Two large simple subquotients are isomorphic** (`tensor:g7-image-budget`: "two such
constituents cannot fit in that original argument"): two presented subquotients of `W` that are
simple and nonzero, each of dimension more than half of `dim W`, are isomorphic, by an isomorphism
commuting with every `τ₁ i`, `τ₂ i`. -/
theorem iso_of_two [FiniteDimensional K W] (h1 : SubPres σ τ₁ U₁ π₁) (h2 : SubPres σ τ₂ U₂ π₂)
    (s1 : ∀ N : Submodule K X₁, Inv τ₁ N → N = ⊥ ∨ N = ⊤)
    (s2 : ∀ N : Submodule K X₂, Inv τ₂ N → N = ⊥ ∨ N = ⊤) [Nontrivial X₁] [Nontrivial X₂]
    (d1 : finrank K W < 2 * finrank K X₁) (d2 : finrank K W < 2 * finrank K X₂) :
    ∃ e : X₁ ≃ₗ[K] X₂, ∀ i x, e (τ₁ i x) = τ₂ i (e x) := by
  have f1 := h1.finrank_eq
  have f2 := h2.finrank_eq
  set L₁ := U₁ ⊓ LinearMap.ker π₁ with hL₁
  set L₂ := U₂ ⊓ LinearMap.ker π₂ with hL₂
  have q1 := h1.ssq s1
  have q2 := h2.ssq s2
  have hiso : IsoSQ σ L₁ U₁ L₂ U₂ := by
    by_contra hn
    have hn' : ¬ IsoSQ σ L₂ U₂ L₁ U₁ := fun h => hn (isoSQ_symm h2.inv h1.inv q1.invL h)
    have hc := count_le (σ := σ) ![L₁, L₂] ![U₁, U₂]
      (fun j => by fin_cases j <;> assumption)
      (fun j j' hj => by
        fin_cases j <;> fin_cases j'
        · rfl
        · exact absurd hj hn
        · exact absurd hj hn'
        · rfl)
      (inv_top (σ := σ)) (fun j => ⟨_, _, by fin_cases j <;> assumption, le_top,
        isoSQ_refl (by fin_cases j <;> exact inf_le_left)⟩)
    have hc' : (finrank K U₁ - finrank K L₁) + (finrank K U₂ - finrank K L₂) ≤ finrank K W := by
      rw [Fin.sum_univ_two, finrank_top] at hc
      exact hc
    omega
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
  have hx1 : s (τ₁ i x) - σ i (s x) ∈ L₁ := by
    refine ⟨U₁.sub_mem (hsU _) (h1.inv i _ (hsU x)), ?_⟩
    show π₁ (s (τ₁ i x) - σ i (s x)) = 0
    rw [map_sub, hsπ, h1.equiv i _ (hsU x), hsπ, sub_self]
  have hx2 : φ (s (τ₁ i x) - σ i (s x)) ∈ L₂ :=
    (k1 _ (U₁.sub_mem (hsU _) (h1.inv i _ (hsU x)))).2 hx1
  have e4 := hL2 _ hx2
  rw [map_sub, map_sub, sub_eq_zero] at e4
  rw [e4]
  have e5 := hL2 _ (e1 i _ (hsU x))
  rw [map_sub, sub_eq_zero] at e5
  rw [e5, h2.equiv i _ (m1 _ (hsU x))]

/-- **Transport of a presentation along an equivariant isomorphism.** -/
theorem SubPres.transport {V : Type*} [AddCommGroup V] [Module K V] {ς : ι → (V →ₗ[K] V)}
    {Ua : Submodule K V} {πa : V →ₗ[K] X} (h : SubPres ς τ Ua πa) (e : V ≃ₗ[K] W)
    (he : ∀ i v, e (ς i v) = σ i (e v)) : SubPres σ τ (Ua.map (e : V →ₗ[K] W))
      (πa.comp (e.symm : W →ₗ[K] V)) := by
  refine ⟨?_, fun x => ?_, ?_⟩
  · rintro i _ ⟨v, hv, rfl⟩
    exact ⟨ς i v, h.inv i v hv, he i v⟩
  · obtain ⟨u, hu, rfl⟩ := h.surj x
    exact ⟨e u, Submodule.mem_map_of_mem hu, by simp⟩
  · rintro i _ ⟨v, hv, rfl⟩
    simp only [LinearEquiv.coe_coe, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    rw [← he, LinearEquiv.symm_apply_apply, h.equiv i v hv]

/-- **Old isomorphic occurrences have isomorphic large simple subquotients** (`tensor:g7-image-budget`: "Two previously isomorphic occurrences remain isomorphic after restriction and
selection of their unique large constituents"): if `e : V ≅ W` commutes with the actions, and
`X₁`, `X₂` are simple nonzero subquotients of `V` and of `W`, each of dimension more than half of
`dim W`, then `X₁ ≅ X₂`. -/
theorem merge [FiniteDimensional K W] {V : Type*} [AddCommGroup V] [Module K V]
    {ς : ι → (V →ₗ[K] V)} {Ua : Submodule K V} {πa : V →ₗ[K] X₁} (e : V ≃ₗ[K] W)
    (he : ∀ i v, e (ς i v) = σ i (e v)) (h1 : SubPres ς τ₁ Ua πa) (h2 : SubPres σ τ₂ U₂ π₂)
    (s1 : ∀ N : Submodule K X₁, Inv τ₁ N → N = ⊥ ∨ N = ⊤)
    (s2 : ∀ N : Submodule K X₂, Inv τ₂ N → N = ⊥ ∨ N = ⊤) [Nontrivial X₁] [Nontrivial X₂]
    (d1 : finrank K W < 2 * finrank K X₁) (d2 : finrank K W < 2 * finrank K X₂) :
    ∃ e' : X₁ ≃ₗ[K] X₂, ∀ i x, e' (τ₁ i x) = τ₂ i (e' x) :=
  iso_of_two (h1.transport e he) h2 s1 s2 d1 d2

end Sub

/-! ### Formal duals -/

section Dual

open Matrix

variable {K ι : Type*} [Field K] {n m : ℕ}
  {A : ι → Matrix (Fin n) (Fin n) K} {B : ι → Matrix (Fin m) (Fin m) K}
  {U : Submodule K (Fin n → K)} {π : (Fin n → K) →ₗ[K] (Fin m → K)}

/-- The annihilator `L^⊥` of the kernel `L = U ⊓ ker π`, for the dot product. -/
def annL (U : Submodule K (Fin n → K)) (π : (Fin n → K) →ₗ[K] (Fin m → K)) :
    Submodule K (Fin n → K) where
  carrier := {w | ∀ l ∈ U ⊓ LinearMap.ker π, w ⬝ᵥ l = 0}
  add_mem' ha hb l hl := by rw [add_dotProduct, ha l hl, hb l hl, add_zero]
  zero_mem' l _ := zero_dotProduct l
  smul_mem' c w hw l hl := by rw [smul_dotProduct, hw l hl, smul_zero]

/-- The dual map `w ↦ (w · s(e_i))_i`, for a section `s` of `π` on `U`. -/
def dualMap (s : (Fin m → K) →ₗ[K] (Fin n → K)) : (Fin n → K) →ₗ[K] (Fin m → K) where
  toFun w i := w ⬝ᵥ s (Pi.single i 1)
  map_add' a b := by ext i; simp [add_dotProduct]
  map_smul' c w := by ext i; simp [smul_dotProduct]

/-- **The formal dual of a presented subquotient** (`(U/L)^* ≅ L^⊥/U^⊥`): a presentation for the
matrices `A i`, `B i` gives one for the transposes `(A i)ᵀ`, `(B i)ᵀ`. -/
theorem SubPres.dual (h : SubPres (fun i => toLin' (A i)) (fun i => toLin' (B i)) U π) :
    ∃ π' : (Fin n → K) →ₗ[K] (Fin m → K),
      SubPres (fun i => toLin' (A i)ᵀ) (fun i => toLin' (B i)ᵀ) (annL U π) π' := by
  set π₀ : U →ₗ[K] (Fin m → K) := π.comp U.subtype with hπ₀
  obtain ⟨r, hr⟩ := π₀.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun x => by
    obtain ⟨u, hu, rfl⟩ := h.surj x
    exact ⟨⟨u, hu⟩, rfl⟩)
  set s : (Fin m → K) →ₗ[K] (Fin n → K) := U.subtype.comp r with hs
  have hsU : ∀ x, s x ∈ U := fun x => (r x).2
  have hsπ : ∀ x, π (s x) = x := fun x => LinearMap.congr_fun hr x
  have hinvL := h.invL
  -- two vectors of `U` with the same image differ by an element of `L`
  have hdiff : ∀ w ∈ annL U π, ∀ u ∈ U, ∀ u' ∈ U, π u = π u' → w ⬝ᵥ u = w ⬝ᵥ u' := by
    intro w hw u hu u' hu' he
    have hl : u - u' ∈ U ⊓ LinearMap.ker π :=
      ⟨U.sub_mem hu hu', by simp [LinearMap.mem_ker, he]⟩
    have := hw _ hl
    rw [dotProduct_sub, sub_eq_zero] at this
    exact this
  refine ⟨dualMap s, ⟨?_, fun x => ?_, ?_⟩⟩
  · intro i w hw l hl
    show (A i)ᵀ *ᵥ w ⬝ᵥ l = 0
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    exact hw _ (hinvL i l hl)
  · -- extend the functional `u ↦ x · π u` from `U` to the whole space
    set f₀ : U →ₗ[K] K := (dotProductBilin K K x).comp π₀ with hf₀
    obtain ⟨f, hf⟩ := LinearMap.exists_extend f₀
    set w : Fin n → K := fun j => f (Pi.single j 1) with hw
    have hfw : ∀ v, f v = w ⬝ᵥ v := by
      intro v
      have hv : v = ∑ j, v j • (Pi.single j 1 : Fin n → K) := by
        ext t; simp [Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, dotProduct, hw, mul_comm]
    have hfU : ∀ u ∈ U, w ⬝ᵥ u = x ⬝ᵥ π u := by
      intro u hu
      rw [← hfw]
      have := LinearMap.congr_fun hf ⟨u, hu⟩
      simpa [hf₀, hπ₀] using this
    refine ⟨w, fun l hl => ?_, ?_⟩
    · rw [hfU l hl.1, show π l = 0 from hl.2, dotProduct_zero]
    · ext i
      show w ⬝ᵥ s (Pi.single i 1) = x i
      rw [hfU _ (hsU _), hsπ, dotProduct_single, mul_one]
  · intro i w hw
    ext j
    show (A i)ᵀ *ᵥ w ⬝ᵥ s (Pi.single j 1) = ((B i)ᵀ *ᵥ dualMap s w) j
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    -- `A i (s e_j)` and `Σ_k B i k j s(e_k)` lie in `U` with the same image
    have h1 : w ⬝ᵥ (A i *ᵥ s (Pi.single j 1)) = w ⬝ᵥ s (B i *ᵥ Pi.single j 1) := by
      refine hdiff w hw _ (h.inv i _ (hsU _)) _ (hsU _) ?_
      rw [hsπ]
      have := h.equiv i _ (hsU (Pi.single j 1))
      rw [hsπ] at this
      simpa [Matrix.toLin'_apply] using this
    rw [h1]
    have h2 : B i *ᵥ Pi.single j 1 = ∑ k, (B i k j) • Pi.single k 1 := by
      ext t
      simp [mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
    rw [h2, map_sum, dotProduct_sum]
    simp only [map_smul, dotProduct_smul, smul_eq_mul]
    simp [mulVec, dotProduct, dualMap, transpose_apply]

end Dual

end GroupIso.W19Nu
