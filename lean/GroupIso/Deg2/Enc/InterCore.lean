import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-!
# `transport:intersection` for images of originally encoded groups: the group-level core

`transport:intersection` (clause (ii) and "When the displayed groups are
images of originally encoded groups, the algorithm also computes the full kernels and lifts of the
comparison actions", `transport:intersection`) with its proof of `transport:intersection`.

When `G₁ = φ₁(H₁)` and `G₂ = φ₂(H₂)` are images of original groups under comparison
representations, the proof solves the transporter problem for `H₁ × H₂` (acting on
`W₁ ⊗ W₂^*` through `φ₁, φ₂`), whose complete answer is the coset
`T = {(h₁, h₂) : u φ₁(h₁) = v φ₂(h₂)} = (h₁⁰, h₂⁰) S` with source stabilizer
`S = {(h₁, h₂) : φ₁(h₁) = φ₂(h₂)}`. `transport_intersection_lifts` states what this answer
contains: `S` contains the full kernels `ker φ₁ × ker φ₂`, its image under `φ₁ ∘ pr₁` is
`G₁ ∩ G₂` (so `S` consists of lifts of `G₁ ∩ G₂`), and the image of `T` is `uG₁ ∩ vG₂`.

Algorithmically, the instance is a degree-2 instance for the original product `H₁ × H₂`; the
algorithm, with its answer `T = h⁰ S`, generators of `S` and of the full kernels in the original
encoding, is `transport_intersection_enc` (`Deg2/F4Transp/InterEncMain.lean`, for `H₁, H₂` given
as permutation groups).
-/

namespace GroupIso.Deg2

open Subgroup

theorem mem_eqLocus_iff {G M : Type*} [Group G] [Monoid M] (f g : G →* M) (x : G) :
    x ∈ f.eqLocus g ↔ f x = g x := Iff.rfl

/-- **`transport:intersection`, the lifts and kernels** (`transport:intersection`). For
comparison homomorphisms `φ₁ : H₁ → M`, `φ₂ : H₂ → M` and `u, v ∈ M`, let
`T = {(h₁, h₂) : u φ₁(h₁) = v φ₂(h₂)}` and `S = {(h₁, h₂) : φ₁(h₁) = φ₂(h₂)}`. Then
(i) `T = h⁰ S` for every `h⁰ ∈ T`; (ii) `ker φ₁ × ker φ₂ ≤ S`; (iii) `φ₁(pr₁(S)) = G₁ ∩ G₂`
with `G_i = φ_i(H_i)`; (iv) `{u φ₁(h₁) : (h₁, h₂) ∈ T} = uG₁ ∩ vG₂`. -/
theorem transport_intersection_lifts {H₁ H₂ M : Type*} [Group H₁] [Group H₂] [Group M]
    (φ₁ : H₁ →* M) (φ₂ : H₂ →* M) (u v : M) :
    (∀ h₀ : H₁ × H₂, u * φ₁ h₀.1 = v * φ₂ h₀.2 → ∀ h : H₁ × H₂,
      (u * φ₁ h.1 = v * φ₂ h.2 ↔
        h₀⁻¹ * h ∈ MonoidHom.eqLocus (φ₁.comp (MonoidHom.fst H₁ H₂)) (φ₂.comp (MonoidHom.snd H₁ H₂)))) ∧
    Subgroup.prod φ₁.ker φ₂.ker ≤
      MonoidHom.eqLocus (φ₁.comp (MonoidHom.fst H₁ H₂)) (φ₂.comp (MonoidHom.snd H₁ H₂)) ∧
    (MonoidHom.eqLocus (φ₁.comp (MonoidHom.fst H₁ H₂)) (φ₂.comp (MonoidHom.snd H₁ H₂))).map
        (φ₁.comp (MonoidHom.fst H₁ H₂)) = φ₁.range ⊓ φ₂.range ∧
    (fun h : H₁ × H₂ => u * φ₁ h.1) '' {h | u * φ₁ h.1 = v * φ₂ h.2} =
      {w | ∃ g₁ ∈ φ₁.range, w = u * g₁} ∩ {w | ∃ g₂ ∈ φ₂.range, w = v * g₂} := by
  refine ⟨fun h₀ h0T h => ?_, fun h hh => ?_, ?_, ?_⟩
  · rw [mem_eqLocus_iff]
    simp only [MonoidHom.coe_comp, MonoidHom.coe_fst, MonoidHom.coe_snd, Function.comp_apply,
      map_mul, map_inv]
    constructor
    · intro hT
      have e : φ₂ h₀.2 = v⁻¹ * u * φ₁ h₀.1 := by rw [mul_assoc, h0T]; group
      have e2 : φ₂ h.2 = v⁻¹ * u * φ₁ h.1 := by rw [mul_assoc, hT]; group
      rw [e, e2]; group
    · intro hS
      have e : φ₂ h.2 = φ₂ h₀.2 * ((φ₁ h₀.1)⁻¹ * φ₁ h.1) := by rw [hS]; group
      rw [e, ← mul_assoc, ← mul_assoc, ← h0T]; group
  · obtain ⟨h1, h2⟩ := hh
    rw [mem_eqLocus_iff]
    simp only [MonoidHom.coe_comp, MonoidHom.coe_fst, MonoidHom.coe_snd, Function.comp_apply]
    rw [MonoidHom.mem_ker.1 h1, MonoidHom.mem_ker.1 h2]
  · ext g
    simp only [Subgroup.mem_map, mem_eqLocus_iff, MonoidHom.coe_comp, MonoidHom.coe_fst,
      Function.comp_apply, Subgroup.mem_inf, MonoidHom.mem_range]
    constructor
    · rintro ⟨h, hS, rfl⟩
      exact ⟨⟨h.1, rfl⟩, ⟨h.2, hS.symm⟩⟩
    · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
      exact ⟨(a, b), hb.symm, rfl⟩
  · ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, MonoidHom.mem_range]
    constructor
    · rintro ⟨h, hT, rfl⟩
      exact ⟨⟨_, ⟨h.1, rfl⟩, rfl⟩, ⟨_, ⟨h.2, rfl⟩, hT⟩⟩
    · rintro ⟨⟨_, ⟨a, rfl⟩, rfl⟩, ⟨_, ⟨b, rfl⟩, hw⟩⟩
      exact ⟨(a, b), hw, rfl⟩

end GroupIso.Deg2
