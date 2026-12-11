import GroupIso.Classical.Comparison

/-!
# `family:determinant-transfer` for finite direct sums of the listed modules

`family:determinant-transfer`, the last clause of the lemma: "The same assertion holds for the symmetric square
of the natural module, its dual, and their field twists, with `e = 2`, and for finite direct sums of
the listed modules." `family_determinant_transfer` (`Comparison.lean`) states the lemma for a finite
direct sum of tensor products (one `TensorShape`) and, separately, for one symmetric square and its
dual. Here the direct sums that mix the two kinds are added:

* `sumRep`: the direct sum `⊕_j V_j` of finitely many representations, on the product type.
* `groupCohomology_map_add`, `groupCohomology_map_sum`: `H^i(N, -)` is additive on coefficient
  maps (Mathlib's `cochainsFunctor` is additive).
* `conjCoh_comm_map`: the conjugation action `conjCoh` of `family:normal-restriction` commutes with
  the map induced by a `G`-equivariant map of coefficients.
* `conjCoh_eq_id_of_retracts`, `conjCoh_sumRep_eq_id`: if `G` acts trivially on `H^i(N, V_j)` for
  every `j`, it acts trivially on `H^i(N, ⊕_j V_j)` (decompose the identity of `⊕_j V_j` as
  `Σ_j ι_j π_j`).
* `DTListed`: a listed module of the lemma (up to equivariant isomorphism): a tensor product of
  between `1` and `e` natural, dual or twisted factors, or (if `e ≥ 2`) a twisted symmetric square or
  its dual.
* **`family_determinant_transfer_full`**: the conclusions of the lemma for every finite direct sum
  of listed modules.

All proved; the only external input is the one of `family_determinant_transfer`
(`Cited.putman23_sl_stabilization_injective`).
-/

namespace GroupIso.F1ClCoh

open CategoryTheory GroupIso.Classical

/-! ## Direct sums of representations -/

section PiRep

variable {F G : Type} [CommRing F] [Group G] {ι : Type} {V : ι → Type} [∀ j, AddCommGroup (V j)]
  [∀ j, Module F (V j)]

/-- The direct sum `⊕_j V_j` of representations, on the product type: `g` acts coordinatewise. -/
def sumRep (ρ : ∀ j, Representation F G (V j)) : Representation F G (∀ j, V j) where
  toFun g := LinearMap.pi fun j => ρ j g ∘ₗ LinearMap.proj j
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp] theorem sumRep_apply (ρ : ∀ j, Representation F G (V j)) (g : G) (x : ∀ j, V j) (j : ι) :
    sumRep ρ g x j = ρ j g (x j) := rfl

end PiRep

/-! ## Additivity of `H^i(N, -)` and naturality of `conjCoh` -/

section Additive

variable {k N : Type} [CommRing k] [Group N]

/-- `H^i(N, -)` is additive on coefficient maps. -/
theorem groupCohomology_map_add {A B : Rep k N} (φ ψ : A ⟶ B) (i : ℕ) :
    groupCohomology.map (MonoidHom.id N) (φ + ψ) i =
      groupCohomology.map (MonoidHom.id N) φ i + groupCohomology.map (MonoidHom.id N) ψ i := by
  have h : groupCohomology.cochainsMap (MonoidHom.id N) (φ + ψ) =
      groupCohomology.cochainsMap (MonoidHom.id N) φ +
        groupCohomology.cochainsMap (MonoidHom.id N) ψ :=
    (groupCohomology.cochainsFunctor k N).map_add (f := φ) (g := ψ)
  simp only [groupCohomology.map, h, HomologicalComplex.homologyMap_add]

/-- `H^i(N, -)` commutes with finite sums of coefficient maps. -/
theorem groupCohomology_map_sum {A B : Rep k N} {ι : Type} (s : Finset ι) (φ : ι → (A ⟶ B))
    (i : ℕ) :
    groupCohomology.map (MonoidHom.id N) (∑ j ∈ s, φ j) i =
      ∑ j ∈ s, groupCohomology.map (MonoidHom.id N) (φ j) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HomologicalComplex.homologyMap_zero _ _ _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, groupCohomology_map_add, ih]

end Additive

section Conj

variable {F G : Type} [Field F] [Group G]

/-- The map `H^i(N, V) → H^i(N, V')` induced by a `G`-equivariant linear map `V → V'`. -/
noncomputable def cohMap {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V']
    [Module F V'] (ρ : Representation F G V) (ρ' : Representation F G V') (N : Subgroup G)
    (f : V →ₗ[F] V') (hf : ∀ g, f ∘ₗ ρ g = ρ' g ∘ₗ f) (i : ℕ) :
    groupCohomology (Rep.of (ρ.comp N.subtype)) i ⟶ groupCohomology (Rep.of (ρ'.comp N.subtype)) i :=
  groupCohomology.map (MonoidHom.id N)
    (Rep.ofHom (ρ := ρ.comp N.subtype) (σ := ρ'.comp N.subtype) ⟨f, fun s => hf s⟩) i

/-- **Naturality of the conjugation action**: `conjCoh` commutes with the map on `H^i(N, -)`
induced by a `G`-equivariant map of coefficients. -/
theorem conjCoh_comm_map {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V']
    [Module F V'] (ρ : Representation F G V) (ρ' : Representation F G V') (N : Subgroup G)
    [N.Normal] (f : V →ₗ[F] V') (hf : ∀ g, f ∘ₗ ρ g = ρ' g ∘ₗ f) (g : G) (i : ℕ) :
    cohMap ρ ρ' N f hf i ≫ conjCoh ρ' N g i = conjCoh ρ N g i ≫ cohMap ρ ρ' N f hf i := by
  simp only [cohMap, conjCoh]
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
  exact groupCohomology.map_congr (MonoidHom.ext fun _ => rfl) (hf g).symm i

/-- The maps induced by `f ∘ f'` and by `f'` then `f` agree. -/
theorem cohMap_comp {V V' V'' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V']
    [Module F V'] [AddCommGroup V''] [Module F V''] (ρ : Representation F G V)
    (ρ' : Representation F G V') (ρ'' : Representation F G V'') (N : Subgroup G)
    (f : V →ₗ[F] V') (hf : ∀ g, f ∘ₗ ρ g = ρ' g ∘ₗ f) (f' : V' →ₗ[F] V'')
    (hf' : ∀ g, f' ∘ₗ ρ' g = ρ'' g ∘ₗ f') (i : ℕ) :
    cohMap ρ ρ' N f hf i ≫ cohMap ρ' ρ'' N f' hf' i =
      cohMap ρ ρ'' N (f' ∘ₗ f)
        (fun g => by rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hf', LinearMap.comp_assoc])
        i := by
  simp only [cohMap]
  rw [← groupCohomology.map_comp]
  exact groupCohomology.map_congr (MonoidHom.ext fun _ => rfl) rfl i

/-- **Retracts**: let `V` be the sum of `G`-equivariant retracts `V_j` (equivariant
`ι_j : V_j → V`, `π_j : V → V_j` with `Σ_j ι_j π_j = id`). If `G` acts trivially on every
`H^i(N, V_j)`, it acts trivially on `H^i(N, V)`. -/
theorem conjCoh_eq_id_of_retracts {V : Type} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (N : Subgroup G) [N.Normal] {ι : Type} [Fintype ι] {W : ι → Type}
    [∀ j, AddCommGroup (W j)] [∀ j, Module F (W j)] (σ : ∀ j, Representation F G (W j))
    (inc : ∀ j, W j →ₗ[F] V) (hinc : ∀ j g, inc j ∘ₗ σ j g = ρ g ∘ₗ inc j)
    (proj : ∀ j, V →ₗ[F] W j) (hproj : ∀ j g, proj j ∘ₗ ρ g = σ j g ∘ₗ proj j)
    (hsum : ∑ j, inc j ∘ₗ proj j = LinearMap.id) (g : G) (i : ℕ)
    (h : ∀ j, conjCoh (σ j) N g i = 𝟙 _) : conjCoh ρ N g i = 𝟙 _ := by
  -- the identity of `H^i(N, V)` is `Σ_j (ι_j)_* (π_j)_*`
  have hid : ∑ j, cohMap ρ (σ j) N (proj j) (hproj j) i ≫ cohMap (σ j) ρ N (inc j) (hinc j) i =
      𝟙 _ := by
    simp only [cohMap_comp]
    simp only [cohMap]
    rw [← groupCohomology_map_sum]
    rw [← groupCohomology.map_id]
    refine groupCohomology.map_congr rfl ?_ i
    ext v
    have hv := LinearMap.congr_fun hsum v
    rw [Rep.sum_hom]
    rw [Representation.IntertwiningMap.toLinearMap_sum, LinearMap.sum_apply]
    rw [LinearMap.sum_apply] at hv
    exact (Finset.sum_congr rfl fun j _ => rfl).trans hv
  calc conjCoh ρ N g i = 𝟙 _ ≫ conjCoh ρ N g i := (Category.id_comp _).symm
    _ = ∑ j, cohMap ρ (σ j) N (proj j) (hproj j) i ≫ cohMap (σ j) ρ N (inc j) (hinc j) i ≫
          conjCoh ρ N g i := by
        rw [← hid, Preadditive.sum_comp]
        simp only [Category.assoc]
    _ = ∑ j, cohMap ρ (σ j) N (proj j) (hproj j) i ≫ cohMap (σ j) ρ N (inc j) (hinc j) i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [conjCoh_comm_map, h j, Category.id_comp]
    _ = 𝟙 _ := hid

/-- **Direct sums**: if `G` acts trivially on `H^i(N, V_j)` for every `j`, it acts trivially on
`H^i(N, ⊕_j V_j)`. -/
theorem conjCoh_sumRep_eq_id (N : Subgroup G) [N.Normal] {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : ι → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module F (V j)]
    (ρ : ∀ j, Representation F G (V j)) (g : G) (i : ℕ) (h : ∀ j, conjCoh (ρ j) N g i = 𝟙 _) :
    conjCoh (sumRep ρ) N g i = 𝟙 _ :=
  conjCoh_eq_id_of_retracts (sumRep ρ) N ρ (fun j => LinearMap.single F V j)
    (fun j g => by
      ext v l
      by_cases hl : l = j
      · subst hl; simp
      · simp [hl])
    (fun j => LinearMap.proj j) (fun j g => by ext; simp)
    (by
      ext j v l
      simp [Finset.sum_apply])
    g i h

end Conj

end GroupIso.F1ClCoh

namespace GroupIso.Classical

open CategoryTheory GroupIso.F1ClCoh

/-! ## The full statement -/

section Full

variable {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime]
  [CharP K p]

/-- A **listed module** of `family:determinant-transfer`, up to a
`GL(n, K)`-equivariant linear isomorphism: a tensor product over `F` of between `1` and `e` natural
modules `F ⊗_K K^n`, their duals and Frobenius twists (`glTensorRep p n [c]`), or, if `e ≥ 2`, the
symmetric square of a twisted natural module (`symSqRep p n r`) or its dual. -/
def DTListed (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p] (n e : ℕ) {V : Type} [AddCommGroup V] [Module F V]
    (ρ : Representation F (GL (Fin n) K) V) : Prop :=
  (∃ (c : Component) (_ : 1 ≤ c.length ∧ c.length ≤ e)
      (φ : V ≃ₗ[F] (Fin (shapeDim (fun _ => n) [c]) → F)),
      ∀ g, φ.toLinearMap ∘ₗ ρ g = glTensorRep (K := K) (F := F) p n [c] g ∘ₗ φ.toLinearMap) ∨
    (2 ≤ e ∧ ∃ (r : ℕ) (φ : V ≃ₗ[F] (Matrix (Fin n) (Fin n) F ⧸ antiSub (F := F) n)),
      ∀ g, φ.toLinearMap ∘ₗ ρ g = symSqRep (K := K) (F := F) p n r g ∘ₗ φ.toLinearMap) ∨
    (2 ≤ e ∧ ∃ (r : ℕ) (φ : V ≃ₗ[F] Module.Dual F (Matrix (Fin n) (Fin n) F ⧸ antiSub (F := F) n)),
      ∀ g, φ.toLinearMap ∘ₗ ρ g = (symSqRep (K := K) (F := F) p n r).dual g ∘ₗ φ.toLinearMap)

/-- Triviality of `conjCoh` moves backwards along an equivariant isomorphism. -/
theorem conjCoh_eq_id_of_equiv' {G V V' : Type} [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V'] (ρ : Representation F G V) (ρ' : Representation F G V')
    (φ : V ≃ₗ[F] V') (hφ : ∀ g, φ.toLinearMap ∘ₗ ρ g = ρ' g ∘ₗ φ.toLinearMap) (N : Subgroup G)
    [N.Normal] (g : G) (i : ℕ) (h : conjCoh ρ' N g i = 𝟙 _) : conjCoh ρ N g i = 𝟙 _ := by
  refine conjCoh_eq_id_of_equiv ρ' ρ φ.symm (fun s => ?_) N g i h
  ext v
  obtain ⟨w, rfl⟩ := φ.surjective v
  apply φ.injective
  have := LinearMap.congr_fun (hφ s) w
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at this
  simp [← this]

/-- `GL(n, K)/SL_n(K)` acts trivially on `H^i(SL_n(K), M)` for a listed module `M`
(`family:general-linear-cohomology-intertwining-maps`), by `family_determinant_transfer`. -/
theorem conjCoh_listed [CharP F p] (n e i : ℕ) (he : 1 ≤ e) (hn : 2 * i + 2 * e + 2 ≤ n) {V : Type}
    [AddCommGroup V] [Module F V] (ρ : Representation F (GL (Fin n) K) V)
    (hρ : DTListed (K := K) p n e ρ) (g : GL (Fin n) K) : conjCoh ρ (slG K n) g i = 𝟙 _ := by
  have hdt := family_determinant_transfer (K := K) (F := F) (p := p) n e i he hn
  rcases hρ with ⟨c, hc, φ, hφ⟩ | ⟨he2, r, φ, hφ⟩ | ⟨he2, r, φ, hφ⟩
  · refine conjCoh_eq_id_of_equiv' ρ _ φ hφ _ g i ?_
    refine (hdt.1 [c] (List.cons_ne_nil _ _) fun c' hc' => ?_).1 g
    rw [List.mem_singleton.1 hc']
    exact hc
  · exact conjCoh_eq_id_of_equiv' ρ _ φ hφ _ g i ((hdt.2 he2 r).1.1 g)
  · exact conjCoh_eq_id_of_equiv' ρ _ φ hφ _ g i ((hdt.2 he2 r).2.1 g)

/-- **`family:determinant-transfer`, full statement** (`family:determinant-transfer`). Let `K` be a finite
field of characteristic `p`, `F ⊇ K` a field, `e ≥ 1`, `i ≥ 0` and `n ≥ 2i + 2e + 2`. Let `M` be a
finite direct sum `⊕_j M_j` of listed modules (`DTListed`): tensor products over `F` of between `1`
and `e` natural modules `F ⊗_K K^n`, their duals and Frobenius twists, and, if `e ≥ 2`, symmetric
squares of twisted natural modules and their duals, mixed in any way. Then `GL(n, K)/SL_n(K)` acts
trivially on `H^i(SL_n(K), M)`, and for every `SL_n(K) ≤ G' ≤ GL(n, K)` restriction gives
isomorphisms `H^i(GL(n, K), M) ≅ H^i(G', M) ≅ H^i(SL_n(K), M)` (`DetTransfer`).

This implies both parts of `family_determinant_transfer` up to equivariant isomorphism (a shape is
the direct sum of its components; one summand is a sum with one term). Proved: the conjugation
action is trivial on each summand (`conjCoh_listed`), hence on the sum
(`conjCoh_sumRep_eq_id`), and `detTransfer_of_conjCoh` (the averaging step of `family:determinant-transfer`) gives the restriction isomorphisms. -/
theorem family_determinant_transfer_full [CharP F p] (n e i : ℕ) (he : 1 ≤ e) (hn : 2 * i + 2 * e + 2 ≤ n)
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ j, AddCommGroup (V j)]
    [∀ j, Module F (V j)] (ρ : ∀ j, Representation F (GL (Fin n) K) (V j))
    (hρ : ∀ j, DTListed (K := K) p n e (ρ j)) :
    DetTransfer (sumRep ρ) (slG K n) i :=
  detTransfer_of_conjCoh _ _ (slG_index_cast_ne_zero (K := K) (F := F) (p := p) n) i fun g =>
    conjCoh_sumRep_eq_id _ ρ g i fun j => conjCoh_listed n e i he hn (ρ j) (hρ j) g

end Full

end GroupIso.Classical
