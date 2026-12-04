import GroupIso.MatrixGroup.Multiplicity

/-!
# The commutant of a semisimple action with large constituents

Generic linear algebra for `GroupIso.Deg2.R2b.selected_index` (`lem:multiplicity-bound`, the
centraliser bound, `lem:multiplicity-bound`, proof of `lem:multiplicity-bound`, with the isotypic coordinates of `app:matrix-factor-cover`). All proved.

Setting: a finite field `K`, a finite-dimensional `K`-space `V`, and endomorphisms `σ γ` of `V`
indexed by a type `Γ` (the action of a group). A submodule is *simple* (`SimpleSub`) if it is
invariant, nonzero and has no invariant submodule strictly between `⊥` and itself.

* `card_range_resAct_le`: the action of `Γ` on a simple `X` takes at most `|K|^{x (x / e)}`
  values, `x = dim X`, `e = dim End_Γ(X)` (the image commutes with the division algebra
  `End_Γ(X)`, `lem:multiplicity-bound`, as in `GroupIso.MatrixGroup.type_image_card_le`).
* `finrank_eqvMaps_mul_le`: `dim Hom_Γ(X, V) · dim X ≤ dim End_Γ(X) · dim V` (the evaluation map
  `X ⊗_{End(X)} Hom_Γ(X, V) → V` is injective, `app:matrix-factor-cover`).
* `finrank_eqvMaps_le`: if the image of `Γ` on `X` has more than `|K|^{dim V}` elements, then
  `dim Hom_Γ(X, V) ≤ dim X` (the multiplicity bound `b < a` of `lem:multiplicity-bound`).
* `exists_direct_family`: if `V` is spanned by simple submodules, a finite subfamily spans `V`
  with dimensions adding up to at most `dim V` (semisimplicity, `app:matrix-factor-cover`).
* `commutant_card_le`: if `V` is spanned by simple submodules on each of which `Γ` takes more
  than `|K|^{dim V}` values, then at most `|K|^{dim V}` endomorphisms of `V` commute with every
  `σ γ` (`lem:multiplicity-bound`: `|C(D)| = ∏_j |GL(b_j, K_j)| ≤ p^{Σ_j f_j b_j²}` with
  `Σ_j f_j b_j² ≤ Σ_j f_j a_j b_j = dim V`).
-/

namespace GroupIso.Deg2.R2bIndex

open Module GroupIso.MatrixGroup

section Generic

variable {K V Γ : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (σ : Γ → Module.End K V)

/-- `X` is invariant under every `σ γ`. -/
def Invar (X : Submodule K V) : Prop := ∀ γ, ∀ v ∈ X, σ γ v ∈ X

/-- `X` is a simple invariant submodule: invariant, nonzero, and every invariant submodule of
`X` is `⊥` or `X`. -/
def SimpleSub (X : Submodule K V) : Prop :=
  Invar σ X ∧ X ≠ ⊥ ∧ ∀ W : Submodule K V, Invar σ W → W ≤ X → W = ⊥ ∨ W = X

variable {σ}

/-- The action restricted to an invariant submodule. -/
def resAct {X : Submodule K V} (hX : Invar σ X) (γ : Γ) : Module.End K X :=
  (σ γ).restrict (hX γ)

omit [Finite K] [FiniteDimensional K V] in
theorem resAct_apply {X : Submodule K V} (hX : Invar σ X) (γ : Γ) (x : X) :
    ((resAct hX γ x : X) : V) = σ γ x := rfl

omit [Finite K] [FiniteDimensional K V] in
/-- The supremum of invariant submodules is invariant. -/
theorem invar_sSup {S : Set (Submodule K V)} (hS : ∀ X ∈ S, Invar σ X) : Invar σ (sSup S) := by
  intro γ v hv
  have hle : sSup S ≤ (sSup S).comap (σ γ) := sSup_le fun X hX w hw =>
    (le_sSup hX : X ≤ sSup S) (hS X hX γ w hw)
  exact hle hv

omit [Finite K] [FiniteDimensional K V] in
theorem invar_inf {X Y : Submodule K V} (hX : Invar σ X) (hY : Invar σ Y) : Invar σ (X ⊓ Y) :=
  fun γ v hv => ⟨hX γ v hv.1, hY γ v hv.2⟩

omit [Finite K] [FiniteDimensional K V] in
/-- A simple submodule is irreducible under the restricted action. -/
theorem SimpleSub.irred {X : Submodule K V} (hX : SimpleSub σ X) :
    ∀ W : Submodule K X, (∀ γ, ∀ v ∈ W, resAct hX.1 γ v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  have hc : (W.map X.subtype).comap X.subtype = W :=
    Submodule.comap_map_eq_of_injective X.injective_subtype W
  rcases hX.2.2 (W.map X.subtype) (by
      rintro γ _ ⟨w, hw, rfl⟩
      exact ⟨resAct hX.1 γ w, hW γ w hw, rfl⟩) (by
      rintro _ ⟨w, -, rfl⟩; exact w.2) with h | h
  · left
    rw [← hc, h, Submodule.comap_bot, Submodule.ker_subtype]
  · right
    rw [← hc, h, Submodule.comap_subtype_self]

/-- **The image on a simple submodule** (`lem:multiplicity-bound`: "its image on `X_j` lies in
`GL(a_j, K_j)`"): the restricted action takes at most `|K|^{x · (x / e)}` values, where `x = dim X`
and `e = dim End_Γ(X)`. The values commute with the division algebra `End_Γ(X)`, so each is
determined by its values on `x / e` vectors (`GroupIso.MatrixGroup.division_generators`). -/
theorem card_range_resAct_le {X : Submodule K V} (hX : SimpleSub σ X) :
    Nat.card (Set.range (resAct hX.1)) ≤
      Nat.card K ^ (finrank K X * (finrank K X / finrank K (intMaps (resAct hX.1)))) := by
  classical
  have : Nontrivial X := Submodule.nontrivial_iff_ne_bot.2 hX.2.1
  set ρ := resAct (σ := σ) hX.1 with hρ
  let A : Subalgebra K (Module.End K X) :=
    { carrier := intMaps ρ
      mul_mem' := fun {a b} ha hb => comp_mem_intMaps (ρ := ρ) ⟨b, hb⟩ ⟨a, ha⟩
      one_mem' := one_mem_intMaps
      add_mem' := fun ha hb => (intMaps ρ).add_mem ha hb
      zero_mem' := (intMaps ρ).zero_mem
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (intMaps ρ).smul_mem c one_mem_intMaps }
  have hsurj : ∀ T ∈ A, T ≠ 0 → Function.Surjective T := fun T hT h0 =>
    (intMaps_bijective hX.irred hT h0).2
  obtain ⟨-, φ, hφ⟩ := division_generators A hsurj
  have hfinA : finrank K A = finrank K (intMaps ρ) := by
    rw [← Subalgebra.finrank_toSubmodule]; rfl
  let Φ : Set.range ρ → (Fin (finrank K X / finrank K A) → X) := fun g i => g.1 (φ i)
  have hcommA : ∀ g : Set.range ρ, ∀ T ∈ A, g.1 * T = T * g.1 := by
    rintro ⟨_, γ, rfl⟩ T hT
    exact LinearMap.ext fun x => (hT γ x).symm
  have hΦ : Function.Injective Φ := by
    intro g g' h
    exact Subtype.ext (hφ _ _ (hcommA g) (hcommA g') fun i => congrFun h i)
  have : Finite X := Module.finite_of_finite K
  refine (Nat.card_le_card_of_injective Φ hΦ).trans (le_of_eq ?_)
  rw [Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := K), ← pow_mul, hfinA]

/-- The values of the action on `X`, as functions `X → V`, are as many as the restricted
endomorphisms. -/
theorem card_range_le_card_range_resAct {X : Submodule K V} (hX : Invar σ X) :
    Nat.card (Set.range fun γ => fun v : X => σ γ v) ≤ Nat.card (Set.range (resAct hX)) := by
  have : Finite (Module.End K X) := Module.finite_of_finite K
  let g : Set.range (resAct hX) → Set.range fun γ => fun v : X => σ γ v := fun T =>
    ⟨fun v => (T.1 v : V), by
      obtain ⟨γ, hγ⟩ := T.2
      exact ⟨γ, by funext v; rw [← hγ]; rfl⟩⟩
  refine Nat.card_le_card_of_surjective g ?_
  rintro ⟨_, γ, rfl⟩
  exact ⟨⟨resAct hX γ, γ, rfl⟩, rfl⟩

/-- **The multiplicity of a simple submodule** (`app:matrix-factor-cover`):
`dim Hom_Γ(X, V) · dim X ≤ dim End_Γ(X) · dim V`. `Hom_Γ(X, V)` has `b = dim Hom / e` elements
`φ_i` independent over `End_Γ(X)` (`GroupIso.MatrixGroup.schur_basis`), and the evaluation map
`X^b → V`, `(x_i) ↦ Σ_i φ_i(x_i)`, is injective: a minimal invariant submodule `Y` of its kernel
projects isomorphically onto `X` in some coordinate, and the coordinates of the inverse give an
`End_Γ(X)`-linear relation among the `φ_i` with a coefficient `1`. -/
theorem finrank_eqvMaps_mul_le {X : Submodule K V} (hX : SimpleSub σ X) :
    finrank K (eqvMaps (resAct hX.1) σ) * finrank K X ≤
      finrank K (intMaps (resAct hX.1)) * finrank K V := by
  classical
  set ρ := resAct (σ := σ) hX.1 with hρ
  set H := eqvMaps ρ σ
  set e := finrank K (intMaps ρ)
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [finrank_zero_of_subsingleton, zero_mul]; exact Nat.zero_le _
  have hXnt : Nontrivial X := Submodule.nontrivial_iff_ne_bot.2 hX.2.1
  have hirr := hX.irred
  let bE := Module.finBasis K (intMaps ρ)
  let B : Fin e → Module.End K X := fun i => (bE i : Module.End K X)
  have hB : LinearIndependent K B :=
    bE.linearIndependent.map' (intMaps ρ).subtype (Submodule.ker_subtype _)
  have hBint : ∀ i, B i ∈ intMaps ρ := fun i => (bE i).2
  have hspan : ∀ x ∈ intMaps ρ, x ∈ Submodule.span K (Set.range B) := by
    intro x hx
    have h1 : (⟨x, hx⟩ : intMaps ρ) ∈ Submodule.span K (Set.range bE) := by
      rw [bE.span_eq]; exact Submodule.mem_top
    have h2 := Submodule.mem_map_of_mem (f := (intMaps ρ).subtype) h1
    rw [Submodule.map_span, ← Set.range_comp] at h2
    exact h2
  obtain ⟨hdiv, -⟩ := schur_generators (σ := σ) hirr B hB hBint hspan
  set m := finrank K H / e with hm
  obtain ⟨φ, hφ⟩ := schur_basis (σ := σ) hirr B hB hBint hspan m hdiv
  let W := Fin m → X
  let Ψ : W →ₗ[K] V := ∑ i : Fin m, (φ i).1 ∘ₗ (LinearMap.proj i : W →ₗ[K] X)
  have hΨ : ∀ w, Ψ w = ∑ i, (φ i).1 (w i) := fun w => by
    simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  let act : Γ → W → W := fun g w i => ρ g (w i)
  let Inv : Submodule K W → Prop := fun Y => ∀ g, ∀ w ∈ Y, act g w ∈ Y
  have hΨeq : ∀ g w, Ψ (act g w) = σ g (Ψ w) := fun g w => by
    rw [hΨ, hΨ, map_sum]
    exact Finset.sum_congr rfl fun i _ => (φ i).2 g (w i)
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    have hKinv : Inv (LinearMap.ker Ψ) := fun g w hw => by
      rw [LinearMap.mem_ker] at hw ⊢
      rw [hΨeq, hw, map_zero]
    obtain ⟨Y, ⟨hYK, hYinv, hYne⟩, hmin⟩ := (wellFounded_lt (α := Submodule K W)).has_min
      {Y | Y ≤ LinearMap.ker Ψ ∧ Inv Y ∧ Y ≠ ⊥} ⟨_, le_rfl, hKinv, hne⟩
    have hYmin : ∀ Z : Submodule K W, Z ≤ Y → Inv Z → Z = ⊥ ∨ Z = Y := by
      intro Z hZY hZ
      by_cases hZb : Z = ⊥
      · exact Or.inl hZb
      · right
        by_contra hZne
        exact hmin Z ⟨hZY.trans hYK, hZ, hZb⟩ (lt_of_le_of_ne hZY hZne)
    obtain ⟨y, hyY, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hYne
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hy0 (funext h)
    let π : W →ₗ[K] X := LinearMap.proj i
    have hπ : ∀ w, π w = w i := fun w => rfl
    have hπinj : Y ⊓ LinearMap.ker π = ⊥ := by
      rcases hYmin (Y ⊓ LinearMap.ker π) inf_le_left (fun g w hw => ⟨hYinv g w hw.1,
        LinearMap.mem_ker.2 (by
          have h2 : w i = 0 := LinearMap.mem_ker.1 hw.2
          show ρ g (w i) = 0
          rw [h2, map_zero])⟩) with h | h
      · exact h
      · exfalso
        have : y ∈ Y ⊓ LinearMap.ker π := by rw [h]; exact hyY
        exact hi this.2
    have hπsurj : Y.map π = ⊤ := by
      rcases hirr (Y.map π) (by
        rintro g _ ⟨w, hw, rfl⟩
        exact ⟨act g w, hYinv g w hw, rfl⟩) with h | h
      · exfalso
        have : π y ∈ Y.map π := ⟨y, hyY, rfl⟩
        rw [h] at this
        exact hi this
      · exact h
    let πY : Y →ₗ[K] X := π.domRestrict Y
    have hπYinj : Function.Injective πY := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro w hw
      have : (w : W) ∈ Y ⊓ LinearMap.ker π := ⟨w.2, hw⟩
      rw [hπinj] at this
      exact (Submodule.mem_bot _).2 (Subtype.ext ((Submodule.mem_bot _).1 this))
    have hπYsurj : Function.Surjective πY := by
      intro x
      have : x ∈ Y.map π := hπsurj ▸ Submodule.mem_top
      obtain ⟨w, hw, rfl⟩ := this
      exact ⟨⟨w, hw⟩, rfl⟩
    let eY := LinearEquiv.ofBijective πY ⟨hπYinj, hπYsurj⟩
    let θ : X →ₗ[K] W := Y.subtype ∘ₗ eY.symm.toLinearMap
    have hθY : ∀ x, θ x ∈ Y := fun x => (eY.symm x).2
    have hπθ : ∀ x, π (θ x) = x := fun x => eY.apply_symm_apply x
    have hθeq : ∀ g x, θ (ρ g x) = act g (θ x) := by
      intro g x
      have h1 : act g (θ x) ∈ Y := hYinv g _ (hθY x)
      have h2 : π (act g (θ x)) = ρ g x := by
        show ρ g ((θ x) i) = _
        have := hπθ x
        rw [hπ] at this
        rw [this]
      have h3 : πY ⟨θ (ρ g x), hθY _⟩ = πY ⟨act g (θ x), h1⟩ := by
        simp only [πY, LinearMap.domRestrict_apply]
        rw [hπθ, h2]
      exact congrArg Subtype.val (hπYinj h3)
    let c : Fin m → Module.End K X := fun i' => (LinearMap.proj i' : W →ₗ[K] X) ∘ₗ θ
    have hcint : ∀ i', c i' ∈ intMaps ρ := by
      intro i' g x
      show (θ (ρ g x)) i' = ρ g ((θ x) i')
      rw [hθeq]
    have hrel : ∑ i', (φ i').1 ∘ₗ c i' = 0 := by
      apply LinearMap.ext
      intro x
      have h0 : Ψ (θ x) = 0 := hYK (hθY x)
      rw [hΨ] at h0
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      exact h0
    have hci := hφ c hcint hrel i
    have : c i = LinearMap.id := LinearMap.ext fun x => hπθ x
    rw [this] at hci
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    exact hv (LinearMap.congr_fun hci v)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hW : finrank K W = m * finrank K X := by
    simp [W, Module.finrank_pi_fintype]
  rw [hW] at hle
  calc finrank K H * finrank K X = e * m * finrank K X := by rw [hdiv]
    _ = e * (m * finrank K X) := by ring
    _ ≤ e * finrank K V := Nat.mul_le_mul_left _ hle

/-- **Large constituents have small multiplicity** (`lem:multiplicity-bound`: `b_j / a_j < κ / C_*`):
if the action on the simple submodule `X` takes more than `|K|^{dim V}` values, then
`dim Hom_Γ(X, V) ≤ dim X`. With `x = dim X`, `e = dim End_Γ(X)`: `|K|^{dim V} < |K|^{x (x/e)}`,
so `dim Hom · x ≤ e · dim V < e · x · (x / e) ≤ x · x`. -/
theorem finrank_eqvMaps_le {X : Submodule K V} (hX : SimpleSub σ X)
    (hlarge : Nat.card K ^ finrank K V < Nat.card (Set.range fun γ => fun v : X => σ γ v)) :
    finrank K (eqvMaps (resAct hX.1) σ) ≤ finrank K X := by
  have : Nontrivial X := Submodule.nontrivial_iff_ne_bot.2 hX.2.1
  set ρ := resAct (σ := σ) hX.1
  have hK : 1 < Nat.card K := Finite.one_lt_card
  have h1 := (hlarge.trans_le (card_range_le_card_range_resAct hX.1)).trans_le
    (card_range_resAct_le hX)
  have h2 : finrank K V < finrank K X * (finrank K X / finrank K (intMaps ρ)) :=
    (Nat.pow_lt_pow_iff_right hK).1 h1
  have he : 0 < finrank K (intMaps ρ) := by
    have : Nontrivial (intMaps ρ) := ⟨⟨⟨1, one_mem_intMaps⟩, 0, fun h => by
      have h' : (1 : Module.End K X) = 0 := congrArg Subtype.val h
      obtain ⟨v, hv⟩ := exists_ne (0 : X)
      exact hv (by simpa using LinearMap.congr_fun h' v)⟩⟩
    exact Module.finrank_pos
  have h3 := finrank_eqvMaps_mul_le hX
  have h4 : finrank K (intMaps ρ) * finrank K V <
      finrank K (intMaps ρ) * (finrank K X * (finrank K X / finrank K (intMaps ρ))) :=
    Nat.mul_lt_mul_of_pos_left h2 he
  have h5 : finrank K (intMaps ρ) * (finrank K X * (finrank K X / finrank K (intMaps ρ))) ≤
      finrank K X * finrank K X := by
    calc finrank K (intMaps ρ) * (finrank K X * (finrank K X / finrank K (intMaps ρ))) =
        finrank K X * (finrank K (intMaps ρ) * (finrank K X / finrank K (intMaps ρ))) := by ring
      _ ≤ finrank K X * finrank K X := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  exact (Nat.lt_of_mul_lt_mul_right (h3.trans_lt (h4.trans_le h5))).le

omit [Finite K] in
/-- **A direct family of simple submodules** (semisimplicity, `app:matrix-factor-cover`): if `V` is
spanned by a set `𝒮` of simple submodules, some finite subfamily spans `V` and has total
dimension at most `dim V`. Add members of `𝒮` not contained in the current sum one at a time;
such a member meets the (invariant) sum trivially, so the dimension grows by its own. -/
theorem exists_direct_family (𝒮 : Set (Submodule K V)) (h𝒮 : ∀ X ∈ 𝒮, SimpleSub σ X)
    (htop : sSup 𝒮 = ⊤) :
    ∃ s : Finset (Submodule K V), (↑s : Set (Submodule K V)) ⊆ 𝒮 ∧
      sSup (↑s : Set (Submodule K V)) = ⊤ ∧ ∑ X ∈ s, finrank K X ≤ finrank K V := by
  classical
  have key : ∀ n : ℕ, ∃ s : Finset (Submodule K V), (↑s : Set (Submodule K V)) ⊆ 𝒮 ∧
      ∑ X ∈ s, finrank K X = finrank K ↥(sSup (↑s : Set (Submodule K V))) ∧
      (n ≤ finrank K ↥(sSup (↑s : Set (Submodule K V))) ∨
        sSup (↑s : Set (Submodule K V)) = ⊤) := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅, by simp, ?_, Or.inl (Nat.zero_le _)⟩
      rw [Finset.sum_empty, Finset.coe_empty, sSup_empty, finrank_bot]
    | succ n ih =>
      obtain ⟨s, hs𝒮, hsum, hn⟩ := ih
      set S := sSup (↑s : Set (Submodule K V)) with hSdef
      by_cases hS : S = ⊤
      · exact ⟨s, hs𝒮, hsum, Or.inr hS⟩
      rcases hn with hn | hn
      swap
      · exact absurd hn hS
      obtain ⟨Y, hY𝒮, hYS⟩ : ∃ Y ∈ 𝒮, ¬ Y ≤ S := by
        by_contra hall
        simp only [not_exists, not_and, not_not] at hall
        exact hS (top_le_iff.1 (htop ▸ sSup_le hall))
      have hSinv : Invar σ S := invar_sSup fun X hX => (h𝒮 X (hs𝒮 hX)).1
      have hYS' : Y ⊓ S = ⊥ := by
        rcases (h𝒮 Y hY𝒮).2.2 (Y ⊓ S) (invar_inf (h𝒮 Y hY𝒮).1 hSinv) inf_le_left with h | h
        · exact h
        · exact absurd (h ▸ inf_le_right) hYS
      have hYnot : Y ∉ s := fun h => hYS (le_sSup (by exact_mod_cast h))
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq Y S
      rw [hYS', finrank_bot] at hdim
      have hY1 : finrank K Y ≠ 0 := fun h =>
        (h𝒮 Y hY𝒮).2.1 (Submodule.finrank_eq_zero.1 h)
      refine ⟨insert Y s, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset hY𝒮 hs𝒮
      · rw [Finset.sum_insert hYnot, Finset.coe_insert, sSup_insert, ← hSdef, hsum]
        omega
      · left
        rw [Finset.coe_insert, sSup_insert, ← hSdef]
        omega
  obtain ⟨s, hs𝒮, hsum, h⟩ := key (finrank K V + 1)
  refine ⟨s, hs𝒮, ?_, hsum ▸ Submodule.finrank_le _⟩
  rcases h with h | h
  · exact absurd (Submodule.finrank_le (sSup (↑s : Set (Submodule K V)))) (by omega)
  · exact h

/-- **The commutant bound** (`lem:multiplicity-bound`). If `V` is spanned by simple submodules `X ∈ 𝒮`
on each of which the action takes more than `|K|^{dim V}` values, then at most `|K|^{dim V}`
endomorphisms of `V` commute with every `σ γ`. Take a direct subfamily `X_1, …, X_N`
(`exists_direct_family`); a commuting endomorphism is determined by its restrictions, which lie
in the `Hom_Γ(X_j, V)`, and `dim Hom_Γ(X_j, V) ≤ dim X_j` (`finrank_eqvMaps_le`), so there are at
most `|K|^{Σ_j dim X_j} ≤ |K|^{dim V}` of them. -/
theorem commutant_card_le (𝒮 : Set (Submodule K V)) (h𝒮 : ∀ X ∈ 𝒮, SimpleSub σ X)
    (htop : sSup 𝒮 = ⊤)
    (hlarge : ∀ X ∈ 𝒮,
      Nat.card K ^ finrank K V < Nat.card (Set.range fun γ => fun v : X => σ γ v)) :
    Nat.card {c : Module.End K V // ∀ γ v, c (σ γ v) = σ γ (c v)} ≤
      Nat.card K ^ finrank K V := by
  classical
  obtain ⟨s, hs𝒮, hstop, hsum⟩ := exists_direct_family 𝒮 h𝒮 htop
  have hS : ∀ X : s, SimpleSub σ (X : Submodule K V) := fun X => h𝒮 X (hs𝒮 X.2)
  let Φ : {c : Module.End K V // ∀ γ v, c (σ γ v) = σ γ (c v)} →
      ((X : s) → eqvMaps (resAct (hS X).1) σ) := fun c X =>
    ⟨c.1 ∘ₗ (X : Submodule K V).subtype, fun γ x => c.2 γ x⟩
  have hΦ : Function.Injective Φ := by
    intro c c' h
    have h1 : ∀ X : s, ∀ x : (X : Submodule K V), c.1 x = c'.1 x := fun X x =>
      LinearMap.congr_fun (congrArg Subtype.val (congrFun h X)) x
    have h2 : (⊤ : Submodule K V) ≤ LinearMap.eqLocus c.1 c'.1 := by
      rw [← hstop]
      refine sSup_le fun X hX v hv => ?_
      exact h1 ⟨X, by exact_mod_cast hX⟩ ⟨v, hv⟩
    exact Subtype.ext (LinearMap.ext fun v => h2 (Submodule.mem_top (x := v)))
  have : ∀ X : s, Finite (eqvMaps (resAct (hS X).1) σ) := fun X => Module.finite_of_finite K
  refine (Nat.card_le_card_of_injective Φ hΦ).trans ?_
  rw [Nat.card_pi]
  calc ∏ X : s, Nat.card (eqvMaps (resAct (hS X).1) σ)
      = ∏ X : s, Nat.card K ^ finrank K (eqvMaps (resAct (hS X).1) σ) :=
        Finset.prod_congr rfl fun X _ => Module.natCard_eq_pow_finrank (K := K)
    _ ≤ ∏ X : s, Nat.card K ^ finrank K (X : Submodule K V) :=
        Finset.prod_le_prod fun X _ => Nat.pow_le_pow_right Finite.card_pos
          (finrank_eqvMaps_le (hS X) (hlarge X (hs𝒮 X.2)))
    _ = Nat.card K ^ ∑ X ∈ s, finrank K X := by
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        exact Finset.sum_coe_sort s (fun X => finrank K X)
    _ ≤ Nat.card K ^ finrank K V := Nat.pow_le_pow_right Finite.card_pos hsum

end Generic

end GroupIso.Deg2.R2bIndex
