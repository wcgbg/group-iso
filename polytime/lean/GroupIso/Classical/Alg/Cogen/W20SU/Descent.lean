import GroupIso.Classical.Alg.Cogen.W20SU.ResSS

/-!
# Composition-disjointness descends from the defining field to the prime field

A helper for `W20CogenSU.su_fqOut_injective_models` (`family:combined-characteristic-two-action`, `family:binary-images`:
composition-disjoint blocks separate by the two-sided Chinese remainder argument, and scalar
restriction keeps the simple types apart), namespace `GroupIso.W20CogenSU`.

Let `K` be a finite field with `|K| = p^f` and `X`, `Y` finite-dimensional `K`-spaces with
`K`-linear actions of `G`. If `F_p`-simple subquotients `N/P` of `X` and `N'/P'` of `Y` are
isomorphic, then some `K`-simple subquotients `Z₁/Z₀` of `X` and `Z₁'/Z₀'` of `Y` are related by
an equivariant bijection that is semilinear for a Frobenius power `λ ↦ λ^{p^i}`
(`exists_semilin_iso`): the isomorphism, followed and preceded by the maps of `ResSS.lean`, is a
nonzero equivariant additive map `Z₁ → Z₁'/Z₀'`; one of its semilinear parts (`Semilin.lean`) is
nonzero, and its kernel and image are `K`-subspaces, hence trivial and everything by
`K`-simplicity. Consequently (`fp_disjoint_of_twists`), if `X` is composition-disjoint over `K`
from every Frobenius twist `Y^{[j]}` of `Y` (given by semilinear equivariant bijections
`τ_j : Y → Y_j`), then `X` and `Y` have no isomorphic `F_p`-simple subquotients.

* `exists_toSimple`, `exists_ofSimple`: maps from a `K`-simple subquotient onto an `F_p`-simple
  one lying over it, and from an `F_p`-simple subquotient into the `K`-simple one below it.
* `exists_semilin_iso`, `exists_twist_iso`, `fp_disjoint_of_twists`, and
  `fp_disjoint_of_twists_nontriv` (only nontrivial types, the form of
  `Cited.steinberg_eqTwist_disjoint`; a trivial `F_p`-simple subquotient lies over a trivial
  `K`-simple one).

All proved; no citation.
-/

namespace GroupIso.W20CogenSU

open GroupIso.Classical GroupIso.W6Cubic

section Maps

variable {K G X : Type*} [Field K] [Group G] [AddCommGroup X] [Module K X]

/-- **A nonzero map from a `K`-simple subquotient onto an `F_p`-simple subquotient lying over it**:
for `N ≤ P + Z₁` and `N ∩ (P + Z₀) = P`, an additive `π` with `π(Z₁) ⊆ N`, `π(Z₀) ⊆ P`,
equivariant modulo `P` on `Z₁` and nonzero modulo `P`. -/
theorem exists_toSimple (p : ℕ) [Fact p.Prime] [CharP K p] [Finite X]
    (ρ : Representation K G X) {N P : AddSubgroup X} (h : IsSimpleAdd (toIntRep ρ) N P)
    {Z₁ Z₀ : Submodule K X} (hS : IsSimpleSubquot ρ Z₁ Z₀) (hN : N ≤ P ⊔ Z₁.toAddSubgroup)
    (hNP : N ⊓ (P ⊔ Z₀.toAddSubgroup) = P) :
    ∃ π : X →+ X, (∀ x ∈ Z₁, π x ∈ N) ∧ (∀ x ∈ Z₀, π x ∈ P) ∧
      (∀ g, ∀ x ∈ Z₁, π (ρ g x) - ρ g (π x) ∈ P) ∧ ∃ x ∈ Z₁, π x ∉ P := by
  let _ : Module (ZMod p) X := Module.compHom X (ZMod.castHom (dvd_refl p) K)
  set Z0 := Z₀.toAddSubgroup with hZ0
  set Z1 := Z₁.toAddSubgroup with hZ1
  have hZ0i : IsInv (toIntRep ρ) Z0 := hS.invP
  have hZ1i : IsInv (toIntRep ρ) Z1 := hS.invN
  set N₁ := Z1 ⊓ (N ⊔ Z0) with hN₁
  have hN₁i : IsInv (toIntRep ρ) N₁ := isInv_inf' _ hZ1i (isInv_sup' _ h.invN hZ0i)
  have hZN₁ : Z0 ≤ N₁ := le_inf hS.le.le le_sup_right
  obtain ⟨C, hCi, hZC, hCZ, hNC, hNC'⟩ := exists_relCompl ρ hS N₁ hN₁i hZN₁ inf_le_left
  change Z0 ≤ C at hZC
  change C ≤ Z1 at hCZ
  change N₁ ⊓ C = Z0 at hNC
  change N₁ ⊔ C = Z1 at hNC'
  obtain ⟨C₀, hC₀C, hZC₀, hZC₀'⟩ := exists_addCompl_le p Z0 C hZC
  have hd1 : N₁ ⊓ C₀ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx0 : x ∈ Z0 := hNC ▸ ⟨hx.1, hC₀C hx.2⟩
    rw [← hZC₀]
    exact ⟨hx0, hx.2⟩
  obtain ⟨π₁, hπ₁N, hπ₁id, hπ₁0⟩ := exists_addProj p N₁ C₀ hd1
  have hπ₁C : ∀ c ∈ C, π₁ c ∈ Z0 := by
    intro c hc
    rw [← hZC₀'] at hc
    obtain ⟨z, hz, c₀, hc₀, rfl⟩ := AddSubgroup.mem_sup.1 hc
    rw [map_add, hπ₁id z (hZN₁ hz), hπ₁0 c₀ hc₀, add_zero]
    exact hz
  have hπ₁eq : ∀ g, ∀ x ∈ Z1, π₁ (ρ g x) - ρ g (π₁ x) ∈ Z0 := by
    intro g x hx
    rw [← hNC'] at hx
    obtain ⟨n, hn, c, hc, rfl⟩ := AddSubgroup.mem_sup.1 hx
    have hρn : ρ g n ∈ N₁ := hN₁i g n hn
    have hcC : π₁ c ∈ Z0 := hπ₁C c hc
    rw [map_add, map_add, map_add, hπ₁id _ hρn, hπ₁id _ hn, map_add]
    have : ρ g n + π₁ (ρ g c) - (ρ g n + ρ g (π₁ c)) = π₁ (ρ g c) - ρ g (π₁ c) := by abel
    rw [this]
    exact Z0.sub_mem (hπ₁C _ (hCi g c hc)) (hZ0i g _ hcC)
  obtain ⟨W₀, hW₀Z, hNW₀, hNW₀'⟩ := exists_addCompl_le p (N ⊓ Z0) Z0 inf_le_right
  have hd2 : N ⊓ W₀ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [← hNW₀]
    exact ⟨⟨hx.1, hW₀Z hx.2⟩, hx.2⟩
  obtain ⟨π₂, hπ₂N, hπ₂id, hπ₂0⟩ := exists_addProj p N W₀ hd2
  have hNZP : N ⊓ Z0 ≤ P := hNP ▸ inf_le_inf_left N le_sup_right
  have hπ₂Z : ∀ z ∈ Z0, π₂ z ∈ P := by
    intro z hz
    rw [← hNW₀'] at hz
    obtain ⟨m, hm, w, hw, rfl⟩ := AddSubgroup.mem_sup.1 hz
    rw [map_add, hπ₂id m hm.1, hπ₂0 w hw, add_zero]
    exact hNZP hm
  have hπ₂eq : ∀ g, ∀ y ∈ N ⊔ Z0, π₂ (ρ g y) - ρ g (π₂ y) ∈ P := by
    intro g y hy
    obtain ⟨n, hn, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hy
    have hρn : ρ g n ∈ N := h.invN g n hn
    rw [map_add, map_add, map_add, hπ₂id _ hρn, hπ₂id _ hn, map_add]
    have : ρ g n + π₂ (ρ g z) - (ρ g n + ρ g (π₂ z)) = π₂ (ρ g z) - ρ g (π₂ z) := by abel
    rw [this]
    exact P.sub_mem (hπ₂Z _ (hZ0i g z hz)) (h.invP g _ (hπ₂Z z hz))
  refine ⟨π₂.comp π₁, fun x _ => hπ₂N _, fun x hx => ?_, fun g x hx => ?_, ?_⟩
  · change π₂ (π₁ x) ∈ P
    rw [hπ₁id x (hZN₁ hx)]
    exact hπ₂Z x hx
  · change π₂ (π₁ (ρ g x)) - ρ g (π₂ (π₁ x)) ∈ P
    have e : π₂ (π₁ (ρ g x)) - ρ g (π₂ (π₁ x)) =
        π₂ (π₁ (ρ g x) - ρ g (π₁ x)) + (π₂ (ρ g (π₁ x)) - ρ g (π₂ (π₁ x))) := by
      rw [map_sub]; abel
    rw [e]
    exact P.add_mem (hπ₂Z _ (hπ₁eq g x hx)) (hπ₂eq g _ (hπ₁N x).2)
  · obtain ⟨x, hxN, hxP⟩ := IsConcreteLE.exists_of_lt h.lt
    obtain ⟨q, hq, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 (hN hxN)
    have hzN : z ∈ N := by
      have : z = (q + z) - q := by abel
      rw [this]
      exact N.sub_mem hxN (h.lt.le hq)
    have hzN₁ : z ∈ N₁ := ⟨hz, AddSubgroup.mem_sup_left hzN⟩
    refine ⟨z, hz, fun hzP => hxP (P.add_mem hq ?_)⟩
    change π₂ (π₁ z) ∈ P at hzP
    rwa [hπ₁id z hzN₁, hπ₂id z hzN] at hzP

/-- **An injective map from an `F_p`-simple subquotient into the `K`-simple subquotient below
it**: for `N ≤ P + Z₁` and `N ∩ (P + Z₀) = P`, an additive `κ` with `κ(N) ⊆ Z₁`, `κ(P) ⊆ Z₀`,
equivariant modulo `Z₀` on `N` and injective modulo `P` and `Z₀`. -/
theorem exists_ofSimple (p : ℕ) [Fact p.Prime] [CharP K p] [Finite X]
    (ρ : Representation K G X) {N P : AddSubgroup X} (h : IsSimpleAdd (toIntRep ρ) N P)
    {Z₁ Z₀ : Submodule K X} (hS : IsSimpleSubquot ρ Z₁ Z₀) (hN : N ≤ P ⊔ Z₁.toAddSubgroup)
    (hNP : N ⊓ (P ⊔ Z₀.toAddSubgroup) = P) :
    ∃ κ : X →+ X, (∀ y ∈ N, κ y ∈ Z₁) ∧ (∀ y ∈ P, κ y ∈ Z₀) ∧
      (∀ g, ∀ y ∈ N, κ (ρ g y) - ρ g (κ y) ∈ Z₀) ∧ ∀ y ∈ N, κ y ∈ Z₀ → y ∈ P := by
  let _ : Module (ZMod p) X := Module.compHom X (ZMod.castHom (dvd_refl p) K)
  set Z0 := Z₀.toAddSubgroup with hZ0
  set Z1 := Z₁.toAddSubgroup with hZ1
  have hZ0i : IsInv (toIntRep ρ) Z0 := hS.invP
  have hZ1i : IsInv (toIntRep ρ) Z1 := hS.invN
  have hPN : P ≤ N := h.lt.le
  -- first map: onto the `Z₁`-component
  obtain ⟨Q, hQP, hZQ, hZQ'⟩ := exists_addCompl_le p (Z1 ⊓ P) P inf_le_right
  have hd1 : Z1 ⊓ Q = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [← hZQ]
    exact ⟨⟨hx.1, hQP hx.2⟩, hx.2⟩
  obtain ⟨κ₁, hκ₁Z, hκ₁id, hκ₁0⟩ := exists_addProj p Z1 Q hd1
  set N₃ := Z1 ⊓ (N ⊔ Z0) with hN₃
  set P₃ := Z1 ⊓ (P ⊔ Z0) with hP₃
  have hκ₁P : ∀ y ∈ P, κ₁ y ∈ Z1 ⊓ P := by
    intro y hy
    rw [← hZQ'] at hy
    obtain ⟨m, hm, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 hy
    rw [map_add, hκ₁id m hm.1, hκ₁0 q hq, add_zero]
    exact hm
  have hdec : ∀ y ∈ N, ∃ q ∈ Q, κ₁ y = y - q := by
    intro y hy
    obtain ⟨a, ha, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 (hN hy)
    rw [← hZQ'] at ha
    obtain ⟨m, hm, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 ha
    have hmz : m + z ∈ Z1 := Z1.add_mem hm.1 hz
    refine ⟨q, hq, ?_⟩
    rw [show m + q + z = (m + z) + q by abel, map_add, hκ₁id _ hmz, hκ₁0 q hq]
    abel
  have hκ₁N : ∀ y ∈ N, κ₁ y ∈ N₃ := by
    intro y hy
    obtain ⟨q, hq, e⟩ := hdec y hy
    refine ⟨hκ₁Z y, AddSubgroup.mem_sup_left ?_⟩
    rw [e]
    exact N.sub_mem hy (hPN (hQP hq))
  have hκ₁P₃ : ∀ y ∈ P, κ₁ y ∈ P₃ := fun y hy =>
    ⟨(hκ₁P y hy).1, AddSubgroup.mem_sup_left (hκ₁P y hy).2⟩
  have hκ₁eq : ∀ g, ∀ y ∈ N, κ₁ (ρ g y) - ρ g (κ₁ y) ∈ P₃ := by
    intro g y hy
    obtain ⟨q, hq, e⟩ := hdec y hy
    have hyq : y - q ∈ Z1 := e ▸ hκ₁Z y
    have : y = (y - q) + q := by abel
    rw [e, this, map_add, map_add, hκ₁id (ρ g (y - q)) (hZ1i g _ hyq)]
    have e2 : ρ g (y - q) + κ₁ (ρ g q) - ρ g ((y - q) + q - q) = κ₁ (ρ g q) := by
      rw [add_sub_cancel_right]; abel
    rw [e2]
    exact hκ₁P₃ _ (h.invP g q (hQP hq))
  have hκ₁inj : ∀ y ∈ N, κ₁ y ∈ P₃ → y ∈ P := by
    intro y hy hP
    obtain ⟨q, hq, e⟩ := hdec y hy
    rw [← hNP]
    refine ⟨hy, ?_⟩
    have : y = (y - q) + q := by abel
    rw [this]
    exact AddSubgroup.add_mem _ (e ▸ hP.2) (AddSubgroup.mem_sup_left (hQP hq))
  -- second map: onto a complement of `P₃` in `N₃`
  have hP₃i : IsInv (toIntRep ρ) P₃ := isInv_inf' _ hZ1i (isInv_sup' _ h.invP hZ0i)
  have hN₃i : IsInv (toIntRep ρ) N₃ := isInv_inf' _ hZ1i (isInv_sup' _ h.invN hZ0i)
  have hZP₃ : Z0 ≤ P₃ := le_inf hS.le.le le_sup_right
  have hP₃N₃ : P₃ ≤ N₃ := inf_le_inf_left _ (sup_le_sup_right hPN _)
  obtain ⟨C, hCi, hZC, hCZ, hPC, hPC'⟩ := exists_relCompl ρ hS P₃ hP₃i hZP₃ inf_le_left
  change Z0 ≤ C at hZC
  change C ≤ Z1 at hCZ
  change P₃ ⊓ C = Z0 at hPC
  change P₃ ⊔ C = Z1 at hPC'
  set D := C ⊓ N₃ with hD
  have hDi : IsInv (toIntRep ρ) D := isInv_inf' _ hCi hN₃i
  obtain ⟨D₀, hD₀D, hZD₀, hZD₀'⟩ :=
    exists_addCompl_le p Z0 D (le_inf hZC (hZP₃.trans hP₃N₃))
  have hd2 : D₀ ⊓ P₃ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx0 : x ∈ Z0 := hPC ▸ ⟨hx.2, (hD₀D hx.1).1⟩
    rw [← hZD₀]
    exact ⟨hx0, hx.1⟩
  obtain ⟨κ₂, hκ₂D, hκ₂id, hκ₂0⟩ := exists_addProj p D₀ P₃ hd2
  have hdec2 : ∀ y ∈ N₃, ∃ a ∈ P₃, ∃ d ∈ D₀, y = a + d := by
    intro y hy
    have hyZ : y ∈ P₃ ⊔ C := hPC' ▸ hy.1
    obtain ⟨a, ha, c, hc, rfl⟩ := AddSubgroup.mem_sup.1 hyZ
    have hcD : c ∈ D := by
      refine ⟨hc, ?_⟩
      have : c = (a + c) - a := by abel
      rw [this]
      exact N₃.sub_mem hy (hP₃N₃ ha)
    rw [← hZD₀'] at hcD
    obtain ⟨z, hz, d, hd, rfl⟩ := AddSubgroup.mem_sup.1 hcD
    exact ⟨a + z, P₃.add_mem ha (hZP₃ hz), d, hd, by abel⟩
  have hκ₂eq : ∀ g, ∀ y ∈ N₃, κ₂ (ρ g y) - ρ g (κ₂ y) ∈ Z0 := by
    intro g y hy
    obtain ⟨a, ha, d, hd, rfl⟩ := hdec2 y hy
    have hρd : ρ g d ∈ D := hDi g d (hD₀D hd)
    rw [← hZD₀'] at hρd
    obtain ⟨z, hz, d', hd', hzd⟩ := AddSubgroup.mem_sup.1 hρd
    rw [map_add, map_add, map_add, hκ₂0 (ρ g a) (hP₃i g a ha), hκ₂0 a ha, hκ₂id d hd, zero_add,
      zero_add, ← hzd, map_add, hκ₂0 z (hZP₃ hz), hκ₂id d' hd']
    have : 0 + d' - (z + d') = -z := by abel
    rw [this]
    exact Z0.neg_mem hz
  have hκ₂inj : ∀ y ∈ N₃, κ₂ y ∈ Z0 → y ∈ P₃ := by
    intro y hy hZ
    obtain ⟨a, ha, d, hd, rfl⟩ := hdec2 y hy
    rw [map_add, hκ₂0 a ha, hκ₂id d hd, zero_add] at hZ
    have hd0 : d ∈ Z0 ⊓ D₀ := ⟨hZ, hd⟩
    rw [hZD₀] at hd0
    rw [(AddSubgroup.mem_bot).1 hd0, add_zero]
    exact ha
  refine ⟨κ₂.comp κ₁, fun y _ => hCZ (hD₀D (hκ₂D _)).1, fun y hy => ?_, fun g y hy => ?_,
    fun y hy hZ => hκ₁inj y hy (hκ₂inj _ (hκ₁N y hy) hZ)⟩
  · change κ₂ (κ₁ y) ∈ Z0
    rw [hκ₂0 _ (hκ₁P₃ y hy)]
    exact zero_mem _
  · change κ₂ (κ₁ (ρ g y)) - ρ g (κ₂ (κ₁ y)) ∈ Z0
    have e : κ₂ (κ₁ (ρ g y)) - ρ g (κ₂ (κ₁ y)) =
        κ₂ (κ₁ (ρ g y) - ρ g (κ₁ y)) + (κ₂ (ρ g (κ₁ y)) - ρ g (κ₂ (κ₁ y))) := by
      rw [map_sub]; abel
    rw [e, hκ₂0 _ (hκ₁eq g y hy), zero_add]
    exact hκ₂eq g _ (hκ₁N y hy)

end Maps

section Iso

variable {K : Type} {G X Y : Type*} [Field K] [Fintype K] [Group G] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- **Isomorphic `F_p`-simple subquotients give a semilinear isomorphism of `K`-simple
subquotients**: if `N/P` (of `X`) and `N'/P'` (of `Y`) are isomorphic `F_p`-simple subquotients,
then there are `K`-simple subquotients `Z₁/Z₀` of `X` and `Z₁'/Z₀'` of `Y`, an exponent `i < f`
and an additive `ψ` with `ψ(λ x) = λ^{p^i} ψ(x)` inducing an equivariant bijection
`Z₁/Z₀ → Z₁'/Z₀'`. -/
theorem exists_semilin_iso (p f : ℕ) [Fact p.Prime] [CharP K p] (hK : Fintype.card K = p ^ f)
    [Finite X] [Finite Y] (ρX : Representation K G X) (ρY : Representation K G Y)
    {N P : AddSubgroup X} {N' P' : AddSubgroup Y} (hs : IsSimpleAdd (toIntRep ρX) N P)
    (hs' : IsSimpleAdd (toIntRep ρY) N' P')
    (hiso : IsoAdd (toIntRep ρX) N P (toIntRep ρY) N' P') :
    ∃ (Z₁ Z₀ : Submodule K X) (Z₁' Z₀' : Submodule K Y) (i : Fin f) (ψ : X →+ Y),
      IsSimpleSubquot ρX Z₁ Z₀ ∧ IsSimpleSubquot ρY Z₁' Z₀' ∧
      (∀ (c : K) x, ψ (c • x) = fr p i c • ψ x) ∧ (∀ x ∈ Z₁, ψ x ∈ Z₁') ∧
      (∀ x ∈ Z₁, ψ x ∈ Z₀' ↔ x ∈ Z₀) ∧ (∀ y ∈ Z₁', ∃ x ∈ Z₁, ψ x - y ∈ Z₀') ∧
      (∀ g, ∀ x ∈ Z₁, ψ (ρX g x) - ρY g (ψ x) ∈ Z₀') ∧
      ((∃ g, ∃ x ∈ N, ρX g x - x ∉ P) → ∃ g, ∃ x ∈ Z₁, ρX g x - x ∉ Z₀) := by
  obtain ⟨Z₁, Z₀, hS, hN, hNP⟩ := exists_Kfactor ρX N P hs
  obtain ⟨Z₁', Z₀', hS', hN', hNP'⟩ := exists_Kfactor ρY N' P' hs'
  obtain ⟨π, hπN, hπP, hπeq, x₀, hx₀, hx₀P⟩ := exists_toSimple p ρX hs hS hN hNP
  obtain ⟨κ, hκZ, hκP, hκeq, hκinj⟩ := exists_ofSimple p ρY hs' hS' hN' hNP'
  obtain ⟨F, ⟨hFN, hFP, hFeq⟩, hFinj, -⟩ := hiso
  set φ : X →+ Y := κ.comp (F.comp π) with hφ
  have hφ1 : ∀ x ∈ Z₁, φ x ∈ Z₁' := fun x hx => hκZ _ (hFN _ (hπN x hx))
  have hφ0 : ∀ x ∈ Z₀, φ x ∈ Z₀' := fun x hx => hκP _ (hFP _ (hπP x hx))
  have hφeq : ∀ g, ∀ x ∈ Z₁, φ (ρX g x) - ρY g (φ x) ∈ Z₀' := by
    intro g x hx
    have ha : π (ρX g x) - ρX g (π x) ∈ P := hπeq g x hx
    have hb : F (ρX g (π x)) - ρY g (F (π x)) ∈ P' := hFeq g _ (hπN x hx)
    have hc := hκeq g _ (hFN _ (hπN x hx))
    have e : φ (ρX g x) - ρY g (φ x) =
        κ (F (π (ρX g x) - ρX g (π x))) + κ (F (ρX g (π x)) - ρY g (F (π x))) +
          (κ (ρY g (F (π x))) - ρY g (κ (F (π x)))) := by
      simp only [hφ, AddMonoidHom.comp_apply, map_sub]
      abel
    rw [e]
    exact Z₀'.add_mem (Z₀'.add_mem (hκP _ (hFP _ ha)) (hκP _ hb)) hc
  have hφx₀ : φ x₀ ∉ Z₀' := fun h0 =>
    hx₀P (hFinj _ (hπN x₀ hx₀) (hκinj _ (hFN _ (hπN x₀ hx₀)) h0))
  obtain ⟨S⟩ := exists_semilinData (p := p) hK
  obtain ⟨i, hi⟩ := exists_semi_not_mem S φ Z₀' x₀ hφx₀
  set ψ := semi S i φ with hψ
  have hψs : ∀ (c : K) x, ψ (c • x) = fr p i c • ψ x := semi_smul S i φ
  have hψ1 : ∀ x ∈ Z₁, ψ x ∈ Z₁' := semi_mem S i φ Z₁ Z₁' hφ1
  have hψ0 : ∀ x ∈ Z₀, ψ x ∈ Z₀' := semi_mem S i φ Z₀ Z₀' hφ0
  have hψeq : ∀ g, ∀ x ∈ Z₁, ψ (ρX g x) - ρY g (ψ x) ∈ Z₀' := fun g =>
    semi_comm S i φ (ρX g) (ρY g) Z₁ Z₀' (hφeq g)
  -- the kernel is `Z₀`
  let Kr : Submodule K X :=
    { carrier := {x | x ∈ Z₁ ∧ ψ x ∈ Z₀'}
      add_mem' := fun ha hb => ⟨Z₁.add_mem ha.1 hb.1, by rw [map_add]; exact Z₀'.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨Z₁.zero_mem, by rw [map_zero]; exact Z₀'.zero_mem⟩
      smul_mem' := fun c x hx => ⟨Z₁.smul_mem c hx.1, by rw [hψs]; exact Z₀'.smul_mem _ hx.2⟩ }
  have hKr : Kr = Z₀ := by
    have hinv : ∀ g, ∀ x ∈ Kr, ρX g x ∈ Kr := by
      intro g x hx
      refine ⟨hS.invN g x hx.1, ?_⟩
      have := Z₀'.add_mem (hψeq g x hx.1) (hS'.invP g _ hx.2)
      rwa [sub_add_cancel] at this
    rcases hS.simple Kr (fun x hx => ⟨hS.le.le hx, hψ0 x hx⟩) (fun x hx => hx.1) hinv with h | h
    · exact h
    · exfalso
      have : x₀ ∈ Kr := h ▸ hx₀
      exact hi this.2
  -- the image is `Z₁'`
  let Im : Submodule K Y :=
    { carrier := {y | ∃ x ∈ Z₁, ∃ z ∈ Z₀', y = ψ x + z}
      add_mem' := by
        rintro _ _ ⟨x, hx, z, hz, rfl⟩ ⟨x', hx', z', hz', rfl⟩
        exact ⟨x + x', Z₁.add_mem hx hx', z + z', Z₀'.add_mem hz hz', by rw [map_add]; abel⟩
      zero_mem' := ⟨0, Z₁.zero_mem, 0, Z₀'.zero_mem, by simp⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, z, hz, rfl⟩
        obtain ⟨μ, hμ⟩ := (fr_bijective (K := K) (p := p) i).2 c
        exact ⟨μ • x, Z₁.smul_mem μ hx, c • z, Z₀'.smul_mem c hz, by rw [hψs, hμ, smul_add]⟩ }
  have hIm : Im = Z₁' := by
    have hinv : ∀ g, ∀ y ∈ Im, ρY g y ∈ Im := by
      rintro g _ ⟨x, hx, z, hz, rfl⟩
      refine ⟨ρX g x, hS.invN g x hx, ρY g z - (ψ (ρX g x) - ρY g (ψ x)),
        Z₀'.sub_mem (hS'.invP g z hz) (hψeq g x hx), ?_⟩
      rw [map_add]; abel
    rcases hS'.simple Im (fun z hz => ⟨0, Z₁.zero_mem, z, hz, by simp⟩)
      (by rintro _ ⟨x, hx, z, hz, rfl⟩; exact Z₁'.add_mem (hψ1 x hx) (hS'.le.le hz)) hinv
      with h | h
    · exfalso
      have : ψ x₀ ∈ Im := ⟨x₀, hx₀, 0, Z₀'.zero_mem, by simp⟩
      rw [h] at this
      exact hi this
    · exact h
  refine ⟨Z₁, Z₀, Z₁', Z₀', i, ψ, hS, hS', hψs, hψ1, fun x hx => ⟨fun h => ?_, hψ0 x⟩,
    fun y hy => ?_, hψeq, fun hnt => ?_⟩
  rotate_left 2
  · -- a trivial `Z₁/Z₀` would make `N/P` trivial
    obtain ⟨g₀, w₀, hw₀, hw₀P⟩ := hnt
    by_contra hcon
    have htriv : ∀ g, ∀ x ∈ Z₁, ρX g x - x ∈ Z₀ := fun g x hx => by
      by_contra h
      exact hcon ⟨g, x, hx, h⟩
    let Y : AddSubgroup X :=
      { carrier := {w | w ∈ N ∧ ∀ g, ρX g w - w ∈ P}
        add_mem' := fun {a b} ha hb => ⟨N.add_mem ha.1 hb.1, fun g => by
          have : ρX g (a + b) - (a + b) = (ρX g a - a) + (ρX g b - b) := by rw [map_add]; abel
          rw [this]
          exact P.add_mem (ha.2 g) (hb.2 g)⟩
        zero_mem' := ⟨N.zero_mem, fun g => by rw [map_zero, sub_zero]; exact P.zero_mem⟩
        neg_mem' := fun {a} ha => ⟨N.neg_mem ha.1, fun g => by
          have : ρX g (-a) - -a = -(ρX g a - a) := by rw [map_neg]; abel
          rw [this]
          exact P.neg_mem (ha.2 g)⟩ }
    have hYinv : IsInv (toIntRep ρX) Y := by
      intro h w hw
      refine ⟨hs.invN h w hw.1, fun g => ?_⟩
      change ρX g (ρX h w) - ρX h w ∈ P
      have : ρX g (ρX h w) - ρX h w = (ρX (g * h) w - w) - (ρX h w - w) := by
        rw [map_mul, mul_apply_eq_comp]; abel
      rw [this]
      exact P.sub_mem (hw.2 _) (hw.2 h)
    have hπY : π x₀ ∈ Y := ⟨hπN x₀ hx₀, fun g => by
      have e : ρX g (π x₀) - π x₀ =
          π (ρX g x₀ - x₀) - (π (ρX g x₀) - ρX g (π x₀)) := by rw [map_sub]; abel
      rw [e]
      exact P.sub_mem (hπP _ (htriv g x₀ hx₀)) (hπeq g x₀ hx₀)⟩
    rcases hs.simple Y (fun w hw => ⟨hs.lt.le hw, fun g => P.sub_mem (hs.invP g w hw) hw⟩)
      (fun w hw => hw.1) hYinv with h | h
    · exact hx₀P (h ▸ hπY)
    · have : w₀ ∈ Y := h ▸ hw₀
      exact hw₀P (this.2 g₀)
  · have : x ∈ Kr := ⟨hx, h⟩
    rwa [hKr] at this
  · rw [← hIm] at hy
    obtain ⟨x, hx, z, hz, rfl⟩ := hy
    exact ⟨x, hx, by rw [sub_add_cancel_left]; exact Z₀'.neg_mem hz⟩

/-- `fr p j (fr p i c) = c` for `j = (f - i) mod f`, `|K| = p^f`. -/
theorem fr_fr_inv (p f : ℕ) [Fact p.Prime] [CharP K p] (hK : Fintype.card K = p ^ f) (i : Fin f)
    (c : K) : fr p ((f - i) % f) (fr p i c) = c := by
  rw [fr_apply, fr_apply, ← pow_mul, ← pow_add]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · rw [h0, Nat.sub_zero, Nat.mod_self, add_zero, pow_zero, pow_one]
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt (by omega) hpos), Nat.add_sub_cancel' i.2.le, ← hK,
      FiniteField.pow_card]

/-- **An isomorphism of `F_p`-simple subquotients gives an isomorphism of `K`-simple
subquotients with a Frobenius twist**: with `τ_j : Y → Y_j` equivariant bijections satisfying
`τ_j(λ y) = λ^{p^j} τ_j(y)` (`j < f`), isomorphic `F_p`-simple subquotients `N/P` of `X` and
`N'/P'` of `Y` yield isomorphic `K`-simple subquotients of `X` and of some `Y_j`, the first one
nontrivial when `N/P` is. -/
theorem exists_twist_iso (p f : ℕ) [Fact p.Prime] [CharP K p]
    (hK : Fintype.card K = p ^ f) [Finite X] [Finite Y] (ρX : Representation K G X)
    (ρY : Representation K G Y) (Yt : ℕ → Type*) [∀ j, AddCommGroup (Yt j)]
    [∀ j, Module K (Yt j)] (ρt : ∀ j, Representation K G (Yt j)) (τ : ∀ j, Y →+ Yt j)
    (hτb : ∀ j, Function.Bijective (τ j)) (hτs : ∀ j (c : K) y, τ j (c • y) = fr p j c • τ j y)
    (hτe : ∀ j g y, τ j (ρY g y) = ρt j g (τ j y))
    {N P : AddSubgroup X} {N' P' : AddSubgroup Y} (hs : IsSimpleAdd (toIntRep ρX) N P)
    (hs' : IsSimpleAdd (toIntRep ρY) N' P') (hiso : IsoAdd (toIntRep ρX) N P (toIntRep ρY) N' P') :
    ∃ j < f, ∃ (Z₁ Z₀ : Submodule K X) (Z₁' Z₀' : Submodule K (Yt j)),
      IsSimpleSubquot ρX Z₁ Z₀ ∧ IsSimpleSubquot (ρt j) Z₁' Z₀' ∧
      SubquotIso ρX Z₁ Z₀ (ρt j) Z₁' Z₀' ∧
      ((∃ g, ∃ x ∈ N, ρX g x - x ∉ P) → Cited.IsNontrivSubquot ρX Z₁ Z₀) := by
  obtain ⟨Z₁, Z₀, Z₁', Z₀', i, ψ, hS, hS', hψs, hψ1, hψ0, hψsurj, hψeq, hnt⟩ :=
    exists_semilin_iso p f hK ρX ρY hs hs' hiso
  set j := (f - i) % f with hj
  have hjf : j < f := Nat.mod_lt _ (by have := i.2; omega)
  have hinj := (hτb j).1
  -- the composite is `K`-linear
  let χ : X →ₗ[K] Yt j :=
    { toFun := fun x => τ j (ψ x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by
        rw [hψs, hτs, RingHom.id_apply, hj, fr_fr_inv p f hK i c] }
  -- images of `K`-subspaces under the twist
  let TZ : Submodule K Y → Submodule K (Yt j) := fun Z =>
    { carrier := τ j '' Z
      add_mem' := by
        rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
        exact ⟨y + y', Z.add_mem hy hy', map_add _ _ _⟩
      zero_mem' := ⟨0, Z.zero_mem, map_zero _⟩
      smul_mem' := by
        rintro c _ ⟨y, hy, rfl⟩
        obtain ⟨μ, hμ⟩ := (fr_bijective (K := K) (p := p) j).2 c
        exact ⟨μ • y, Z.smul_mem μ hy, by rw [hτs, hμ]⟩ }
  have memTZ : ∀ Z y, τ j y ∈ TZ Z ↔ y ∈ Z := fun Z y =>
    ⟨fun ⟨y', hy', e⟩ => hinj e ▸ hy', fun hy => ⟨y, hy, rfl⟩⟩
  have hsimp : IsSimpleSubquot (ρt j) (TZ Z₁') (TZ Z₀') := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine lt_of_le_of_ne (fun _ ⟨y, hy, e⟩ => ⟨y, hS'.le.le hy, e⟩) fun heq => ?_
      obtain ⟨y, hy1, hy0⟩ := IsConcreteLE.exists_of_lt hS'.le
      have : τ j y ∈ TZ Z₀' := heq ▸ (memTZ Z₁' y).2 hy1
      exact hy0 ((memTZ Z₀' y).1 this)
    · rintro g _ ⟨y, hy, rfl⟩
      rw [← hτe]
      exact ⟨_, hS'.invN g y hy, rfl⟩
    · rintro g _ ⟨y, hy, rfl⟩
      rw [← hτe]
      exact ⟨_, hS'.invP g y hy, rfl⟩
    · intro W' h0 h1 hW'
      let W : Submodule K Y :=
        { carrier := {y | τ j y ∈ W'}
          add_mem' := fun ha hb => by
            simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; exact W'.add_mem ha hb
          zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact W'.zero_mem
          smul_mem' := fun c y hy => by
            simp only [Set.mem_ofPred_eq, hτs] at hy ⊢; exact W'.smul_mem _ hy }
      have hW : W' = TZ W := by
        ext w
        constructor
        · intro hw
          obtain ⟨y, -, rfl⟩ := h1 hw
          exact ⟨y, hw, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact hy
      have hWinv : ∀ g, ∀ y ∈ W, ρY g y ∈ W := by
        intro g y hy
        change τ j (ρY g y) ∈ W'
        rw [hτe]
        exact hW' g _ hy
      rcases hS'.simple W (fun y hy => h0 ⟨y, hy, rfl⟩)
        (fun y hy => (memTZ Z₁' y).1 (h1 hy)) hWinv with h | h
      · left; rw [hW, h]
      · right; rw [hW, h]
  refine ⟨j, hjf, Z₁, Z₀, TZ Z₁', TZ Z₀', hS, hsimp, ?_, hnt⟩
  refine ⟨χ, fun x hx => ⟨ψ x, hψ1 x hx, rfl⟩, fun x hx => ?_, fun y hy => ?_, fun g x hx => ?_⟩
  · change τ j (ψ x) ∈ TZ Z₀' ↔ x ∈ Z₀
    rw [memTZ]
    exact hψ0 x hx
  · obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨x, hx, hxy⟩ := hψsurj y' hy'
    refine ⟨x, hx, ?_⟩
    change τ j (ψ x) - τ j y' ∈ TZ Z₀'
    rw [← map_sub]
    exact ⟨_, hxy, rfl⟩
  · change τ j (ψ (ρX g x)) - ρt j g (τ j (ψ x)) ∈ TZ Z₀'
    rw [← hτe, ← map_sub]
    exact ⟨_, hψeq g x hx, rfl⟩


/-- **Composition-disjointness descends to the prime field**: if `X` is composition-disjoint over
`K` from every Frobenius twist `Y_j` of `Y` (`τ_j : Y → Y_j` an equivariant bijection with
`τ_j(λ y) = λ^{p^j} τ_j(y)`, `j < f`), then no `F_p`-simple subquotient of `X` is isomorphic to an
`F_p`-simple subquotient of `Y`. -/
theorem fp_disjoint_of_twists (p f : ℕ) [Fact p.Prime] [CharP K p]
    (hK : Fintype.card K = p ^ f) [Finite X] [Finite Y] (ρX : Representation K G X)
    (ρY : Representation K G Y) (Yt : ℕ → Type*) [∀ j, AddCommGroup (Yt j)]
    [∀ j, Module K (Yt j)] (ρt : ∀ j, Representation K G (Yt j)) (τ : ∀ j, Y →+ Yt j)
    (hτb : ∀ j, Function.Bijective (τ j)) (hτs : ∀ j (c : K) y, τ j (c • y) = fr p j c • τ j y)
    (hτe : ∀ j g y, τ j (ρY g y) = ρt j g (τ j y))
    (hdisj : ∀ j < f, CompDisjoint ρX ⊤ (ρt j) ⊤)
    {N P : AddSubgroup X} {N' P' : AddSubgroup Y} (hs : IsSimpleAdd (toIntRep ρX) N P)
    (hs' : IsSimpleAdd (toIntRep ρY) N' P') :
    ¬IsoAdd (toIntRep ρX) N P (toIntRep ρY) N' P' := by
  intro hiso
  obtain ⟨j, hj, Z₁, Z₀, Z₁', Z₀', hS, hS', hiso', -⟩ :=
    exists_twist_iso p f hK ρX ρY Yt ρt τ hτb hτs hτe hs hs' hiso
  exact hdisj j hj Z₁ Z₀ Z₁' Z₀' le_top le_top hS hS' hiso'

/-- **Disjointness of the nontrivial types descends to the prime field**: if no nontrivial
`K`-simple subquotient of `X` is isomorphic to a `K`-simple subquotient of a Frobenius twist
`Y_j` of `Y` (the form of `Cited.steinberg_eqTwist_disjoint`), then no nontrivial `F_p`-simple
subquotient of `X` is isomorphic to an `F_p`-simple subquotient of `Y`. -/
theorem fp_disjoint_of_twists_nontriv (p f : ℕ) [Fact p.Prime] [CharP K p]
    (hK : Fintype.card K = p ^ f) [Finite X] [Finite Y] (ρX : Representation K G X)
    (ρY : Representation K G Y) (Yt : ℕ → Type*) [∀ j, AddCommGroup (Yt j)]
    [∀ j, Module K (Yt j)] (ρt : ∀ j, Representation K G (Yt j)) (τ : ∀ j, Y →+ Yt j)
    (hτb : ∀ j, Function.Bijective (τ j)) (hτs : ∀ j (c : K) y, τ j (c • y) = fr p j c • τ j y)
    (hτe : ∀ j g y, τ j (ρY g y) = ρt j g (τ j y))
    (hdisj : ∀ j < f, ∀ (Z₁ Z₀ : Submodule K X) (Z₁' Z₀' : Submodule K (Yt j)),
      IsSimpleSubquot ρX Z₁ Z₀ → Cited.IsNontrivSubquot ρX Z₁ Z₀ →
        IsSimpleSubquot (ρt j) Z₁' Z₀' → ¬SubquotIso ρX Z₁ Z₀ (ρt j) Z₁' Z₀')
    {N P : AddSubgroup X} {N' P' : AddSubgroup Y} (hs : IsSimpleAdd (toIntRep ρX) N P)
    (hnt : ∃ g, ∃ x ∈ N, ρX g x - x ∉ P) (hs' : IsSimpleAdd (toIntRep ρY) N' P') :
    ¬IsoAdd (toIntRep ρX) N P (toIntRep ρY) N' P' := by
  intro hiso
  obtain ⟨j, hj, Z₁, Z₀, Z₁', Z₀', hS, hS', hiso', hnt'⟩ :=
    exists_twist_iso p f hK ρX ρY Yt ρt τ hτb hτs hτe hs hs' hiso
  exact hdisj j hj Z₁ Z₀ Z₁' Z₀' hS (hnt' hnt) hS' hiso'

end Iso

end GroupIso.W20CogenSU
