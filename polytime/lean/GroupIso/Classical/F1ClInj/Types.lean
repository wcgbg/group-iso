import GroupIso.Classical.P6bC2Sq.InjGeneral
import Mathlib.RingTheory.Artinian.Module

/-!
# All indecomposable injective types over an enveloping algebra

Helpers for the completeness clauses ("its indecomposable injective types are …") of
`family:gl-square` and `family:su-square` (`family:general-linear-symplectic-unitary-tensor-squares`), in the
representation framework of `CharTwo/Common.lean` (`IsAInjectiveK`, `IsIndecK`): a module over the
enveloping algebra `𝒜 = Span_K ρA(G)` is a representation `σ` satisfying the linear relations of
`ρA`.

* `uniform_rep`: a finite-dimensional indecomposable injective `𝒜`-module is uniform (Fitting's
  lemma applied to an extended projection; the essential simple socle of `family:cogenerators`).
* `types_of_simple_maps`: if each listed model `N/P` is injective and indecomposable, and every
  simple `𝒜`-module has a nonzero map to some model, then every finite-dimensional indecomposable
  injective `𝒜`-module is isomorphic to a model (the comparison argument of `family:cogenerators`).
* `SubqData`, `SubqData.chain`, `SubqData.transfer`, `SubqData.base`, `subqData_of_simple`: a
  simple `𝒜`-module is a quotient of `𝒜 ⊆ End_K(W) ≅ W^d`, hence a quotient of a subquotient of `W`
  along any invariant chain, and finally isomorphic to a simple subquotient of the chain (a
  Jordan–Hölder argument by least index).

Namespace `GroupIso.F1ClInj`.
-/

namespace GroupIso.F1ClInj

open GroupIso.Classical GroupIso.Classical.P6bC2Sq

variable {K : Type} [Field K] {G : Type*} [Group G]

/-- `X` is `ρ(G)`-invariant. -/
def IsInv {W : Type*} [AddCommGroup W] [Module K W] (ρ : Representation K G W)
    (X : Submodule K W) : Prop :=
  ∀ g, ∀ x ∈ X, ρ g x ∈ X

/-- `S` is a simple invariant subspace. -/
def IsSimpleInv {U : Type*} [AddCommGroup U] [Module K U] (σ : Representation K G U)
    (S : Submodule K U) : Prop :=
  IsInv σ S ∧ S ≠ ⊥ ∧ ∀ Y : Submodule K U, IsInv σ Y → Y ≤ S → Y = ⊥ ∨ Y = S

theorem isInv_sup {W : Type*} [AddCommGroup W] [Module K W] {ρ : Representation K G W}
    {X Y : Submodule K W} (hX : IsInv ρ X) (hY : IsInv ρ Y) : IsInv ρ (X ⊔ Y) := by
  intro g z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add]
  exact Submodule.add_mem_sup (hX g x hx) (hY g y hy)

theorem isInv_inf {W : Type*} [AddCommGroup W] [Module K W] {ρ : Representation K G W}
    {X Y : Submodule K W} (hX : IsInv ρ X) (hY : IsInv ρ Y) : IsInv ρ (X ⊓ Y) :=
  fun g z hz => ⟨hX g z hz.1, hY g z hz.2⟩

/-- Every nonzero invariant subspace of a finite-dimensional representation contains a simple
invariant subspace (one of least dimension). -/
theorem exists_simpleInv {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (σ : Representation K G U) (X : Submodule K U) (hX : IsInv σ X) (hX0 : X ≠ ⊥) :
    ∃ S ≤ X, IsSimpleInv σ S := by
  classical
  have hex : ∃ d, ∃ S ≤ X, IsInv σ S ∧ S ≠ ⊥ ∧ Module.finrank K S = d :=
    ⟨_, X, le_rfl, hX, hX0, rfl⟩
  obtain ⟨S, hSX, hSinv, hS0, hSd⟩ := Nat.find_spec hex
  refine ⟨S, hSX, hSinv, hS0, fun Y hY hYS => ?_⟩
  by_cases hY0 : Y = ⊥
  · exact Or.inl hY0
  · right
    apply Submodule.eq_of_le_of_finrank_le hYS
    rw [hSd]
    exact Nat.find_min' hex ⟨Y, hYS.trans hSX, hY, hY0, rfl⟩

/-- `IsAInjectiveK`'s relation hypothesis in terms of `linRep`. -/
theorem rel_iff {WA U : Type*} [AddCommGroup WA] [Module K WA] [AddCommGroup U] [Module K U]
    (ρA : Representation K G WA) (σ : Representation K G U) :
    (∀ c : G →₀ K, (c.sum fun g k => k • ρA g) = 0 → (c.sum fun g k => k • σ g) = 0) ↔
      ∀ c : G →₀ K, linRep ρA c = 0 → linRep σ c = 0 := by
  simp only [linRep_apply]

/-! ## Uniformity -/

/-- **A finite-dimensional indecomposable injective module over the enveloping algebra is uniform**
(`family:cogenerators`): two nonzero invariant subspaces meet. -/
theorem uniform_rep {WA U : Type} [AddCommGroup WA] [Module K WA] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (ρA : Representation K G WA) (σ : Representation K G U)
    (hσ : ∀ c : G →₀ K, (c.sum fun g k => k • ρA g) = 0 → (c.sum fun g k => k • σ g) = 0)
    (hinj : IsAInjectiveK ρA σ ⊤ ⊥) (hind : IsIndecK σ ⊤ ⊥)
    (X Y : Submodule K U) (hX : IsInv σ X) (hY : IsInv σ Y) (hX0 : X ≠ ⊥) (hY0 : Y ≠ ⊥) :
    X ⊓ Y ≠ ⊥ := by
  intro hXY
  set Z := X ⊔ Y
  set X' := X.comap Z.subtype
  set Y' := Y.comap Z.subtype
  have hc : IsCompl X' Y' := by
    constructor
    · rw [Submodule.disjoint_def]
      intro z hzX hzY
      have : (z : U) ∈ X ⊓ Y := ⟨hzX, hzY⟩
      rw [hXY, Submodule.mem_bot] at this
      exact Subtype.ext this
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨z, hz⟩ -
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
      have hxZ : x ∈ Z := Submodule.mem_sup_left hx
      have hyZ : y ∈ Z := Submodule.mem_sup_right hy
      have : (⟨x + y, hz⟩ : Z) = ⟨x, hxZ⟩ + ⟨y, hyZ⟩ := rfl
      rw [this]
      exact Submodule.add_mem_sup (show (⟨x, hxZ⟩ : Z) ∈ X' from hx)
        (show (⟨y, hyZ⟩ : Z) ∈ Y' from hy)
  obtain ⟨f₀, hf₀⟩ := LinearMap.exists_extend (Z.subtype ∘ₗ X'.projection Y' hc)
  have hf₀X : ∀ x ∈ X, f₀ x = x := fun x hx => by
    have := LinearMap.congr_fun hf₀ ⟨x, Submodule.mem_sup_left hx⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [this, Submodule.projection_apply_of_mem_left hc (show (⟨x, _⟩ : Z) ∈ X' from hx)]
  have hf₀Y : ∀ y ∈ Y, f₀ y = 0 := fun y hy => by
    have := LinearMap.congr_fun hf₀ ⟨y, Submodule.mem_sup_right hy⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [this, (Submodule.projection_apply_eq_zero_iff hc).2 (show (⟨y, _⟩ : Z) ∈ Y' from hy)]
    rfl
  obtain ⟨φ, -, hφeq, hφZ⟩ := hinj U σ hσ Z (isInv_sup hX hY) f₀ (fun _ _ => trivial)
    (fun g u hu => by
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
      rw [map_add, map_add, map_add, hf₀X x hx, hf₀Y y hy, hf₀X _ (hX g x hx),
        hf₀Y _ (hY g y hy), add_zero, add_zero, sub_self]
      exact Submodule.zero_mem _)
  have hφX : ∀ x ∈ X, φ x = x := fun x hx => by
    have := hφZ x (Submodule.mem_sup_left hx)
    rw [Submodule.mem_bot, sub_eq_zero, hf₀X x hx] at this
    exact this
  have hφY : ∀ y ∈ Y, φ y = 0 := fun y hy => by
    have := hφZ y (Submodule.mem_sup_right hy)
    rw [Submodule.mem_bot, sub_eq_zero, hf₀Y y hy] at this
    exact this
  have hcomm : ∀ (k : ℕ) g u, (φ ^ k) (σ g u) = σ g ((φ ^ k) u) := by
    intro k; induction k with
    | zero => intro g u; rfl
    | succ k ih =>
      intro g u
      have h1 : φ (σ g ((φ ^ k) u)) = σ g (φ ((φ ^ k) u)) := by
        have := hφeq g ((φ ^ k) u)
        rwa [Submodule.mem_bot, sub_eq_zero] at this
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, h1]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (LinearMap.eventually_isCompl_ker_pow_range_pow φ)
  have hcompl := hN (N + 1) (Nat.le_succ N)
  have hpowX : ∀ k : ℕ, ∀ x ∈ X, (φ ^ k) x = x := by
    intro k; induction k with
    | zero => intro x _; rfl
    | succ k ih => intro x hx; rw [pow_succ, mul_apply_eq_comp, hφX x hx, ih x hx]
  have hker_inv : IsInv σ (LinearMap.ker (φ ^ (N + 1))) := fun g u hu => by
    rw [LinearMap.mem_ker] at hu ⊢; rw [hcomm, hu, map_zero]
  have hrange_inv : IsInv σ (LinearMap.range (φ ^ (N + 1))) := by
    rintro g _ ⟨u, rfl⟩
    exact ⟨σ g u, hcomm _ g u⟩
  rcases hind.2 _ _ bot_le bot_le hker_inv hrange_inv hcompl.inf_eq_bot hcompl.sup_eq_top
    with hk | hr
  · apply hY0
    rw [eq_bot_iff]
    intro y hy
    have : y ∈ LinearMap.ker (φ ^ (N + 1)) := by
      rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp, hφY y hy, map_zero]
    rw [hk] at this
    exact this
  · apply hX0
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ LinearMap.range (φ ^ (N + 1)) := ⟨x, hpowX _ x hx⟩
    rw [hr] at this
    exact this

/-! ## The comparison argument -/

/-- **Every indecomposable injective is a listed model** (the comparison argument of
`family:cogenerators`). Let `L` be a list of invariant subquotients `N/P` of a representation `ρ'`
satisfying the relations of `ρA`, each injective over `𝒜 = Span_K ρA(G)` and indecomposable, and
suppose every simple `𝒜`-module `S` has a nonzero map to some listed `N/P`. Then every
finite-dimensional indecomposable injective `𝒜`-module is isomorphic to some listed `N/P`. -/
theorem types_of_simple_maps {WA W' : Type} [AddCommGroup WA] [Module K WA] [AddCommGroup W']
    [Module K W'] (ρA : Representation K G WA) (ρ' : Representation K G W')
    (hrel' : ∀ c : G →₀ K, (c.sum fun g k => k • ρA g) = 0 → (c.sum fun g k => k • ρ' g) = 0)
    (L : List (Submodule K W' × Submodule K W'))
    (hL : ∀ NP ∈ L, IsAInjectiveK ρA ρ' NP.1 NP.2 ∧ IsIndecK ρ' NP.1 NP.2 ∧
      IsInv ρ' NP.1 ∧ IsInv ρ' NP.2)
    (hsimple : ∀ (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (σ : Representation K G U),
      (∀ c : G →₀ K, (c.sum fun g k => k • ρA g) = 0 → (c.sum fun g k => k • σ g) = 0) →
      ∀ S : Submodule K U, IsSimpleInv σ S →
        ∃ NP ∈ L, ∃ f : U →ₗ[K] W', (∀ s ∈ S, f s ∈ NP.1) ∧
          (∀ g, ∀ s ∈ S, f (σ g s) - ρ' g (f s) ∈ NP.2) ∧ ∃ s ∈ S, f s ∉ NP.2)
    (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U] (σ : Representation K G U)
    (hσ : ∀ c : G →₀ K, (c.sum fun g k => k • ρA g) = 0 → (c.sum fun g k => k • σ g) = 0)
    (hinj : IsAInjectiveK ρA σ ⊤ ⊥) (hind : IsIndecK σ ⊤ ⊥) :
    ∃ NP ∈ L, SubquotIso σ ⊤ ⊥ ρ' NP.1 NP.2 := by
  obtain ⟨S, -, hS⟩ := exists_simpleInv σ ⊤ (fun _ _ _ => trivial) hind.1.ne'
  obtain ⟨NP, hNP, f, hfN, hfeq, s₀, hs₀S, hs₀⟩ := hsimple U σ hσ S hS
  obtain ⟨hNPinj, hNPind, hNinv, hPinv⟩ := hL NP hNP
  obtain ⟨N, P⟩ := NP
  simp only at hfN hfeq hs₀ hNPinj hNPind hNinv hPinv ⊢
  -- `f` is injective modulo `P` on `S`
  have hK0 : ∀ s ∈ S, f s ∈ P → s = 0 := by
    let K₀ : Submodule K U := S ⊓ (P.comap f)
    have hK₀inv : IsInv σ K₀ := fun g u hu => by
      refine ⟨hS.1 g u hu.1, ?_⟩
      show f (σ g u) ∈ P
      have := hfeq g u hu.1
      have h2 : ρ' g (f u) ∈ P := hPinv g _ hu.2
      simpa using P.add_mem this h2
    rcases hS.2.2 K₀ hK₀inv inf_le_left with h | h
    · intro s hs hsP
      have : s ∈ K₀ := ⟨hs, hsP⟩
      rw [h] at this
      exact this
    · exact absurd (h ▸ (show s₀ ∈ S from hs₀S) : s₀ ∈ K₀).2 hs₀
  -- extend `f` to `U`
  obtain ⟨f', hf'N, hf'eq, hf'S⟩ := hNPinj U σ hσ S hS.1 f hfN hfeq
  have hKf : ∀ u, f' u ∈ P → u = 0 := by
    let Kf : Submodule K U := P.comap f'
    have hKfinv : IsInv σ Kf := fun g u hu => by
      show f' (σ g u) ∈ P
      have := hf'eq g u
      have h2 : ρ' g (f' u) ∈ P := hPinv g _ hu
      simpa using P.add_mem this h2
    have hKfS : Kf ⊓ S = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu, huS⟩
      apply hK0 u huS
      have := P.sub_mem hu (hf'S u huS)
      simpa using this
    by_cases hKf0 : Kf = ⊥
    · intro u hu
      have : u ∈ Kf := hu
      rw [hKf0] at this
      exact this
    · exact absurd hKfS (uniform_rep ρA σ hσ hinj hind Kf S hKfinv hS.1 hKf0 hS.2.1)
  -- a retraction `W' → U`
  have hinjQ : LinearMap.ker (P.mkQ ∘ₗ f') = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hu
    exact hKf u hu
  obtain ⟨linv, hlinv⟩ := LinearMap.exists_leftInverse_of_injective _ hinjQ
  set r := linv ∘ₗ P.mkQ
  have hr : ∀ u, r (f' u) = u := fun u => LinearMap.congr_fun hlinv u
  have hrP : ∀ p ∈ P, r p = 0 := fun p hp => by
    simp only [r, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero P).2 hp, map_zero]
  set U₁ := LinearMap.range f' ⊔ P
  have hU₁inv : IsInv ρ' U₁ := by
    intro g w hw
    obtain ⟨_, ⟨u, rfl⟩, p, hp, rfl⟩ := Submodule.mem_sup.1 hw
    have h1 := hf'eq g u
    have : ρ' g (f' u + p) = f' (σ g u) + (-(f' (σ g u) - ρ' g (f' u)) + ρ' g p) := by
      rw [map_add]; abel
    rw [this]
    exact Submodule.add_mem_sup ⟨σ g u, rfl⟩ (P.add_mem (P.neg_mem h1) (hPinv g p hp))
  obtain ⟨r', -, hr'eq, hr'U₁⟩ := hinj W' ρ' hrel' U₁ hU₁inv r (fun _ _ => trivial)
    (fun g w hw => by
      obtain ⟨_, ⟨u, rfl⟩, p, hp, rfl⟩ := Submodule.mem_sup.1 hw
      have h1 := hf'eq g u
      have : ρ' g (f' u + p) = f' (σ g u) + (-(f' (σ g u) - ρ' g (f' u)) + ρ' g p) := by
        rw [map_add]; abel
      have e1 : r (f' (σ g u) + (-(f' (σ g u) - ρ' g (f' u)) + ρ' g p)) = σ g u := by
        rw [map_add, map_add, hr, hrP _ (P.neg_mem h1), hrP _ (hPinv g p hp), add_zero, add_zero]
      have e2 : r (f' u + p) = u := by rw [map_add, hr, hrP p hp, add_zero]
      rw [this, e1, e2, sub_self]
      exact Submodule.zero_mem _)
  have hr'r : ∀ w ∈ U₁, r' w = r w := fun w hw => by
    have := hr'U₁ w hw
    rwa [Submodule.mem_bot, sub_eq_zero] at this
  have hr'f : ∀ u, r' (f' u) = u := fun u => by
    rw [hr'r _ (Submodule.mem_sup_left ⟨u, rfl⟩), hr]
  have hr'P : ∀ p ∈ P, r' p = 0 := fun p hp => by
    rw [hr'r _ (Submodule.mem_sup_right hp), hrP p hp]
  have hr'comm : ∀ g w, r' (ρ' g w) = σ g (r' w) := fun g w => by
    have := hr'eq g w
    rwa [Submodule.mem_bot, sub_eq_zero] at this
  -- decompose `N / P`
  have hPN : P ≤ N := hNPind.1.le
  set N₂ := LinearMap.ker r' ⊓ N
  have hU₁N : U₁ ≤ N := sup_le (by rintro _ ⟨u, rfl⟩; exact hf'N u) hPN
  rcases hNPind.2 U₁ N₂ le_sup_right (le_inf (fun p hp => hr'P p hp) hPN) hU₁inv
      (fun g w hw => ⟨by show r' _ = 0; rw [hr'comm, show r' w = 0 from hw.1, map_zero],
        hNinv g w hw.2⟩)
      (by
        apply le_antisymm _ (le_inf le_sup_right (le_inf (fun p hp => hr'P p hp) hPN))
        rintro w ⟨hw1, hw2, -⟩
        obtain ⟨_, ⟨u, rfl⟩, p, hp, rfl⟩ := Submodule.mem_sup.1 hw1
        have hu : u = 0 := by
          have : r' (f' u + p) = 0 := hw2
          rwa [map_add, hr'f, hr'P p hp, add_zero] at this
        subst hu
        simpa using hp)
      (by
        apply le_antisymm (sup_le hU₁N inf_le_right)
        intro w hw
        have hdec : w = f' (r' w) + (w - f' (r' w)) := by abel
        rw [hdec]
        refine Submodule.add_mem_sup (Submodule.mem_sup_left ⟨r' w, rfl⟩) ⟨?_, ?_⟩
        · show r' _ = 0; rw [map_sub, hr'f, sub_self]
        · exact N.sub_mem hw (hf'N _)) with h1 | h2
  · exfalso
    have := hind.1
    obtain ⟨u, -, hu⟩ := IsConcreteLE.exists_of_lt this
    apply hu
    have h' : f' u ∈ P := by rw [← h1]; exact Submodule.mem_sup_left ⟨u, rfl⟩
    rw [hKf u h']
    exact Submodule.zero_mem _
  · refine ⟨(N, P), hNP, f', fun x _ => hf'N x, fun x _ => ⟨fun h => by
      rw [hKf x h]; exact Submodule.zero_mem _, fun h => by
      rw [(Submodule.mem_bot K).1 h, map_zero]; exact Submodule.zero_mem _⟩, fun y hy => ?_,
      fun g x _ => hf'eq g x⟩
    refine ⟨r' y, trivial, ?_⟩
    have hmem : y - f' (r' y) ∈ N₂ := ⟨by show r' _ = 0; rw [map_sub, hr'f, sub_self],
      N.sub_mem hy (hf'N _)⟩
    rw [h2] at hmem
    have := P.neg_mem hmem
    simpa using this

/-! ## Simple modules as subquotients -/

section Subq

variable {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

/-- `S` is a quotient of an invariant subspace `X ≤ N` of `ρ` by a subspace containing `X ⊓ P`:
an equivariant `Φ : X → S`, onto, killing `X ⊓ P`. -/
def SubqData (σ : Representation K G U) (S : Submodule K U) (ρ : Representation K G W)
    (N P : Submodule K W) : Prop :=
  ∃ X : Submodule K W, X ≤ N ∧ IsInv ρ X ∧ ∃ Φ : W →ₗ[K] U, X.map Φ = S ∧
    (∀ x ∈ X, x ∈ P → Φ x = 0) ∧ ∀ g, ∀ x ∈ X, Φ (ρ g x) = σ g (Φ x)

theorem isInv_map {σ : Representation K G U} {ρ : Representation K G W} {X : Submodule K W}
    (hX : IsInv ρ X) {Φ : W →ₗ[K] U} (h : ∀ g, ∀ x ∈ X, Φ (ρ g x) = σ g (Φ x)) :
    IsInv σ (X.map Φ) := by
  rintro g _ ⟨x, hx, rfl⟩
  exact ⟨ρ g x, hX g x hx, h g x hx⟩

/-- **Least index along a chain** (Jordan–Hölder by least index): if `S` is a simple quotient of a
subquotient of `Y m / Y 0`, it is a quotient of a subquotient of some `Y (k + 1) / Y k`. -/
theorem SubqData.chain {σ : Representation K G U} {S : Submodule K U} {ρ : Representation K G W}
    (hS : IsSimpleInv σ S) (Y : ℕ → Submodule K W) (hY : ∀ k, IsInv ρ (Y k)) (m : ℕ)
    (hd : SubqData σ S ρ (Y m) (Y 0)) :
    ∃ k < m, SubqData σ S ρ (Y (k + 1)) (Y k) := by
  classical
  obtain ⟨X, hXN, hXinv, Φ, hmap, hkill, heq⟩ := hd
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      subst h
      apply hS.2.1
      rw [← hmap, eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      exact (Submodule.mem_bot K).2 (hkill x hx (hXN hx))
    · exact h
  have hex : ∃ k, (X ⊓ Y (k + 1)).map Φ ≠ ⊥ := by
    refine ⟨m - 1, ?_⟩
    rw [Nat.sub_add_cancel hm, inf_eq_left.2 hXN, hmap]
    exact hS.2.1
  set k := Nat.find hex
  have hk := Nat.find_spec hex
  have hkm : k < m := by
    have := Nat.find_min' hex (show (X ⊓ Y (m - 1 + 1)).map Φ ≠ ⊥ by
      rw [Nat.sub_add_cancel hm, inf_eq_left.2 hXN, hmap]; exact hS.2.1)
    omega
  refine ⟨k, hkm, X ⊓ Y (k + 1), inf_le_right, ?_, Φ, ?_, ?_, fun g x hx => heq g x hx.1⟩
  · exact isInv_inf hXinv (hY _)
  · apply le_antisymm
    · rw [← hmap]; exact Submodule.map_mono inf_le_left
    · rcases hS.2.2 _ (isInv_map (isInv_inf hXinv (hY _)) fun g x hx => heq g x hx.1)
        (by rw [← hmap]; exact Submodule.map_mono inf_le_left) with h | h
      · exact absurd h hk
      · exact h.ge
  · intro x hx hxk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0] at hxk; exact hkill x hx.1 hxk
    · have hmin := Nat.find_min hex (show k - 1 < k by omega)
      push Not at hmin
      rw [Nat.sub_add_cancel hpos] at hmin
      have : Φ x ∈ (X ⊓ Y k).map Φ := ⟨x, ⟨hx.1, hxk⟩, rfl⟩
      rw [hmin] at this
      exact this

/-- **Transfer along an equivariant map injective modulo the denominators.** -/
theorem SubqData.transfer {W₂ : Type*} [AddCommGroup W₂] [Module K W₂]
    {σ : Representation K G U} {S : Submodule K U} {ρ : Representation K G W}
    {ρ₂ : Representation K G W₂} {N P : Submodule K W} {N₂ P₂ : Submodule K W₂}
    (Lm : W →ₗ[K] W₂) (hL : ∀ g, ∀ x ∈ N, Lm (ρ g x) = ρ₂ g (Lm x))
    (hLN : ∀ x ∈ N, Lm x ∈ N₂) (hLP : ∀ x ∈ N, Lm x ∈ P₂ → x ∈ P)
    (hd : SubqData σ S ρ N P) : SubqData σ S ρ₂ N₂ P₂ := by
  obtain ⟨X, hXN, hXinv, Φ, hmap, hkill, heq⟩ := hd
  set f := Lm ∘ₗ X.subtype
  have hker : LinearMap.ker f ≤ LinearMap.ker (Φ ∘ₗ X.subtype) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact hkill x x.2 (hLP x (hXN x.2) (by rw [show Lm x = f x from rfl, hx]; exact P₂.zero_mem))
  let ψ : LinearMap.range f →ₗ[K] U :=
    ((LinearMap.ker f).liftQ (Φ ∘ₗ X.subtype) hker) ∘ₗ
      (f.quotKerEquivRange.symm : LinearMap.range f →ₗ[K] _)
  obtain ⟨Φ₂, hΦ₂⟩ := LinearMap.exists_extend ψ
  have hΦ₂L : ∀ x ∈ X, Φ₂ (Lm x) = Φ x := by
    intro x hx
    have := LinearMap.congr_fun hΦ₂ ⟨f ⟨x, hx⟩, LinearMap.mem_range_self f ⟨x, hx⟩⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [show Lm x = f ⟨x, hx⟩ from rfl, this]
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  refine ⟨X.map Lm, ?_, ?_, Φ₂, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hLN x (hXN hx)
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨ρ g x, hXinv g x hx, hL g x (hXN hx)⟩
  · rw [← hmap]
    ext u
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hΦ₂L x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨Lm x, ⟨x, hx, rfl⟩, hΦ₂L x hx⟩
  · rintro _ ⟨x, hx, rfl⟩ hP
    rw [hΦ₂L x hx]
    exact hkill x hx (hLP x (hXN hx) hP)
  · rintro g _ ⟨x, hx, rfl⟩
    rw [← hL g x (hXN hx), hΦ₂L _ (hXinv g x hx), hΦ₂L x hx, heq g x hx]

/-- **A simple quotient of a subquotient of a simple subquotient** maps nontrivially to it: if
`N/P` is simple, `SubqData σ S ρ N P` gives a map `S → N`, equivariant modulo `P`, not into `P`. -/
theorem SubqData.base {σ : Representation K G U} {S : Submodule K U} {ρ : Representation K G W}
    {N P : Submodule K W} (hS : IsSimpleInv σ S) (hP : IsInv ρ P) (hPN : P ≤ N)
    (hsimp : ∀ Y : Submodule K W, IsInv ρ Y → P ≤ Y → Y ≤ N → Y = P ∨ Y = N)
    (hd : SubqData σ S ρ N P) :
    ∃ ψ : U →ₗ[K] W, (∀ s ∈ S, ψ s ∈ N) ∧ (∀ g, ∀ s ∈ S, ψ (σ g s) - ρ g (ψ s) ∈ P) ∧
      ∃ s ∈ S, ψ s ∉ P := by
  obtain ⟨X, hXN, hXinv, Φ, hmap, hkill, heq⟩ := hd
  set Kx := X ⊓ LinearMap.ker Φ
  have hKxinv : IsInv ρ Kx := fun g x hx => ⟨hXinv g x hx.1, by
    show Φ _ = 0; rw [heq g x hx.1, show Φ x = 0 from hx.2, map_zero]⟩
  have hKxP : Kx ≤ P := by
    rcases hsimp (Kx ⊔ P) (isInv_sup hKxinv hP) le_sup_right
        (sup_le (inf_le_left.trans hXN) hPN) with h | h
    · rw [← h]; exact le_sup_left
    · exfalso
      apply hS.2.1
      rw [← hmap, eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      have hxN : x ∈ Kx ⊔ P := h ▸ hXN hx
      obtain ⟨k, hk, p, hp, rfl⟩ := Submodule.mem_sup.1 hxN
      have hpX : p ∈ X := by
        have := X.sub_mem hx hk.1
        simpa using this
      rw [Submodule.mem_bot, map_add, show Φ k = 0 from hk.2, hkill p hpX hp, add_zero]
  set f := Φ ∘ₗ X.subtype
  have hrange : LinearMap.range f = S := by
    rw [LinearMap.range_comp, Submodule.range_subtype, hmap]
  obtain ⟨h, hh⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (X.subtype ∘ₗ h)
  have hψS : ∀ s (hs : s ∈ S), ψ s = (h ⟨s, hrange ▸ hs⟩ : W) := fun s hs => by
    have := LinearMap.congr_fun hψ ⟨s, hrange ▸ hs⟩
    simpa using this
  have hψX : ∀ s ∈ S, ψ s ∈ X := fun s hs => by rw [hψS s hs]; exact (h _).2
  have hΦψ : ∀ s ∈ S, Φ (ψ s) = s := fun s hs => by
    rw [hψS s hs]
    have := congrArg Subtype.val (LinearMap.congr_fun hh ⟨s, hrange ▸ hs⟩)
    simpa [f] using this
  refine ⟨ψ, fun s hs => hXN (hψX s hs), fun g s hs => ?_, ?_⟩
  · apply hKxP
    refine ⟨X.sub_mem (hψX _ (hS.1 g s hs)) (hXinv g _ (hψX s hs)), ?_⟩
    show Φ _ = 0
    rw [map_sub, hΦψ _ (hS.1 g s hs), heq g _ (hψX s hs), hΦψ s hs, sub_self]
  · obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.2.1
    refine ⟨s, hs, fun hP' => hs0 ?_⟩
    rw [← hΦψ s hs]
    exact hkill _ (hψX s hs) hP'

/-- `G` acting on `End_K(W)` by left multiplication by `ρ(g)`. -/
def leftRep (ρ : Representation K G W) : Representation K G (Module.End K W) where
  toFun g := LinearMap.mulLeft K (ρ g)
  map_one' := by ext b : 1; simp
  map_mul' g h := by ext b : 1; simp

@[simp] theorem leftRep_apply (ρ : Representation K G W) (g : G) (b : Module.End K W) :
    leftRep ρ g b = ρ g * b := rfl

theorem envAlg_mul_mem {ρ : Representation K G W} {a b : Module.End K W} (ha : a ∈ envAlg ρ)
    (hb : b ∈ envAlg ρ) : a * b ∈ envAlg ρ := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hx
      obtain ⟨h, rfl⟩ := hy
      exact Submodule.subset_span ⟨g * h, map_mul ρ g h⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- **A simple module over the enveloping algebra is a quotient of a subquotient of `W`**: `S` is
a quotient of `𝒜 = Span_K ρ(G) ⊆ End_K(W)` (by `b ↦ b s`), and `End_K(W)` has the invariant
chain `Z_k = {b : b(w_j) = 0 for j ≥ k}` whose factors embed in `W` (evaluation at `w_k`). -/
theorem subqData_of_simple [FiniteDimensional K W] (ρ : Representation K G W)
    (σ : Representation K G U)
    (hσ : ∀ c : G →₀ K, (c.sum fun g k => k • ρ g) = 0 → (c.sum fun g k => k • σ g) = 0)
    {S : Submodule K U} (hS : IsSimpleInv σ S) : SubqData σ S ρ ⊤ ⊥ := by
  classical
  obtain ⟨act, hact⟩ := exists_act ρ σ ((rel_iff ρ σ).1 hσ)
  have hactg : ∀ g, act (ρ g) = σ g := fun g => by rw [← linRep_single, hact, linRep_single]
  have hgA : ∀ g, ρ g ∈ envAlg ρ := fun g => Submodule.subset_span ⟨g, rfl⟩
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.2.1
  let Φ : Module.End K W →ₗ[K] U :=
    { toFun := fun b => act b s
      map_add' := fun a b => by simp
      map_smul' := fun c b => by simp }
  -- step 1: `S` is a quotient of `𝒜 ≤ End_K(W)`
  have h1 : SubqData σ S (leftRep ρ) ⊤ ⊥ := by
    refine ⟨envAlg ρ, le_top, fun g b hb => envAlg_mul_mem (hgA g) hb, Φ, ?_, ?_, ?_⟩
    · have hle : (envAlg ρ).map Φ ≤ S := by
        rintro _ ⟨b, hb, rfl⟩
        exact act_mem ρ σ act hactg S hS.1 hb s hs
      rcases hS.2.2 _ (isInv_map (ρ := leftRep ρ) (fun g b hb => envAlg_mul_mem (hgA g) hb) fun g b hb => by
          show act (ρ g * b) s = σ g (act b s)
          rw [act_mul ρ σ act hactg (hgA g) hb, hactg]; rfl) hle with h | h
      · exfalso
        apply hs0
        have : Φ 1 ∈ (envAlg ρ).map Φ := ⟨1, by rw [← map_one ρ]; exact hgA 1, rfl⟩
        rw [h] at this
        have h1' : Φ 1 = s := by
          show act 1 s = s
          rw [← map_one ρ, hactg, map_one]; rfl
        rw [← h1']; exact this
      · exact h
    · intro x _ hx; rw [(Submodule.mem_bot K).1 hx, map_zero]
    · intro g b hb
      show act (ρ g * b) s = σ g (act b s)
      rw [act_mul ρ σ act hactg (hgA g) hb, hactg]; rfl
  -- step 2: the chain `Z_k`
  set d := Module.finrank K W
  let bW := Module.finBasis K W
  let Z : ℕ → Submodule K (Module.End K W) := fun k =>
    { carrier := {b | ∀ j : Fin d, k ≤ (j : ℕ) → b (bW j) = 0}
      add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
      zero_mem' := fun j _ => rfl
      smul_mem' := fun c b hb j hj => by simp [hb j hj] }
  have hZinv : ∀ k, IsInv (leftRep ρ) (Z k) := fun k g b hb j hj => by
    simp [show b (bW j) = 0 from hb j hj]
  have hZ0 : Z 0 = ⊥ := by
    rw [eq_bot_iff]
    intro b hb
    rw [Submodule.mem_bot]
    exact bW.ext fun j => hb j (Nat.zero_le _)
  have hZd : Z d = ⊤ := by
    rw [eq_top_iff]
    intro b _ j hj
    exact absurd j.2 (by omega)
  obtain ⟨k, hk, hdk⟩ := SubqData.chain hS Z hZinv d (by rw [hZd, hZ0]; exact h1)
  refine SubqData.transfer (LinearMap.applyₗ (bW ⟨k, hk⟩)) (fun g b _ => rfl)
    (fun _ _ => trivial) (fun b hb hb0 j hj => ?_) hdk
  rcases Nat.lt_or_ge k j with h | h
  · exact hb j h
  · have : j = ⟨k, hk⟩ := Fin.ext (le_antisymm h hj)
    subst this
    exact (Submodule.mem_bot K).1 hb0

end Subq

/-- An isomorphism `U ≅ W'/P` forces `dim W' = dim U + dim P`. -/
theorem finrank_of_subquotIso {U W' : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W'] [Module K W'] [FiniteDimensional K W'] {σ : Representation K G U}
    {ρ' : Representation K G W'} {P : Submodule K W'} (h : SubquotIso σ ⊤ ⊥ ρ' ⊤ P) :
    Module.finrank K W' = Module.finrank K U + Module.finrank K P := by
  obtain ⟨f, -, hfker, hfsurj, -⟩ := h
  let Lm : (U × P) →ₗ[K] W' := f.coprod P.subtype
  have hbij : Function.Bijective Lm := by
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨x, p⟩ hx
      have hx' : f x + p = 0 := hx
      have hxP : f x ∈ P := by
        rw [eq_neg_of_add_eq_zero_left hx']; exact P.neg_mem p.2
      have hx0 : x = 0 := (Submodule.mem_bot K).1 ((hfker x trivial).1 hxP)
      subst hx0
      have hp : (p : W') = 0 := by simpa using hx'
      rw [Submodule.mem_bot, Prod.ext_iff]
      exact ⟨rfl, Subtype.ext hp⟩
    · intro y
      obtain ⟨x, -, hx⟩ := hfsurj y trivial
      refine ⟨(x, ⟨-(f x - y), P.neg_mem hx⟩), ?_⟩
      show f x + -(f x - y) = y
      abel
  rw [← (LinearEquiv.ofBijective Lm hbij).finrank_eq, Module.finrank_prod]

end GroupIso.F1ClInj
