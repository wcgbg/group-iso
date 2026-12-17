import GroupIso.Classical.CharTwo.OrthH1

/-!
# Odd-index restriction for quotient modules (wave 5, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_quot` and
`GroupIso.Classical.su_cubic_h1_quot_trivChar` (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`), namespace
`GroupIso.W5CubH1`: `group:restriction-average` in degree one for a quotient `W/J` of a module by
an invariant submodule, in the form `H1QuotZero ρ ⊤ J` used for the cubic quotients `T/J(T)`.
If `S ≤ G` has index invertible in `k`, then `H^1(S, W/J) = 0` implies `H^1(G, W/J) = 0`
(`h1QuotZero_of_subgroup_index`, through the quotient representation and
`GroupIso.Classical.h1Zero_of_subgroup_index`). No cited axiom.
-/

namespace GroupIso.W5CubH1

open GroupIso.Classical

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]

/-- `H^1(G, W/J) = 0` in the form `H1QuotZero ρ ⊤ J` is `H^1` of the quotient representation. -/
theorem h1QuotZero_top_iff (ρ : Representation k G W) (J : Submodule k W)
    (hJ : ∀ g, J ≤ J.comap (ρ g)) :
    H1QuotZero ρ ⊤ J.toAddSubgroup ↔ H1Zero (ρ.quotient J hJ) := by
  constructor
  · intro h c _ hcoc
    choose c' hc' using fun g => Submodule.Quotient.mk_surjective J (c g)
    obtain ⟨b, -, hb⟩ := h c' (fun _ => AddSubgroup.mem_top _) fun g g' => by
      have e := hcoc g g'
      rw [AddSubgroup.mem_bot] at e
      rw [← hc' (g * g'), ← hc' g, ← hc' g'] at e
      change _ ∈ J
      rw [← Submodule.Quotient.mk_eq_zero]
      simpa using e
    refine ⟨Submodule.Quotient.mk b, AddSubgroup.mem_top _, fun g => ?_⟩
    rw [AddSubgroup.mem_bot, ← hc' g]
    have e := hb g
    change _ ∈ J at e
    rw [← Submodule.Quotient.mk_eq_zero] at e
    simpa using e
  · intro h c _ hcoc
    obtain ⟨b, -, hb⟩ := h (fun g => Submodule.Quotient.mk (c g)) (fun _ => AddSubgroup.mem_top _)
      fun g g' => by
        rw [AddSubgroup.mem_bot]
        have e := hcoc g g'
        change _ ∈ J at e
        rw [← Submodule.Quotient.mk_eq_zero] at e
        simpa using e
    obtain ⟨b', rfl⟩ := Submodule.Quotient.mk_surjective J b
    refine ⟨b', AddSubgroup.mem_top _, fun g => ?_⟩
    have e := hb g
    rw [AddSubgroup.mem_bot] at e
    change _ ∈ J
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa using e

/-- **`group:restriction-average` for quotient modules** (`transport:fiber`, used at `tensor:su-cubic-cohomology` and
`tensor:omega-cubic-cohomology`): if `J ≤ W` is `G`-invariant and `S ≤ G` has index invertible in `k`, then
`H^1(S, W/J) = 0` implies `H^1(G, W/J) = 0`. -/
theorem h1QuotZero_of_subgroup_index [Finite G] (ρ : Representation k G W) (J : Submodule k W)
    (hJ : ∀ g, ∀ x ∈ J, ρ g x ∈ J) (S : Subgroup G) (hS : (S.index : k) ≠ 0)
    (h : H1QuotZero (ρ.comp S.subtype) ⊤ J.toAddSubgroup) : H1QuotZero ρ ⊤ J.toAddSubgroup := by
  have hJ' : ∀ g, J ≤ J.comap (ρ g) := fun g x hx => hJ g x hx
  rw [h1QuotZero_top_iff ρ J hJ']
  rw [h1QuotZero_top_iff (ρ.comp S.subtype) J fun s => hJ' s] at h
  exact h1Zero_of_subgroup_index _ S hS h

end GroupIso.W5CubH1
