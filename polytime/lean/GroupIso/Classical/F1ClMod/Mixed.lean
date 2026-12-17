import GroupIso.Classical.W4OddR.Emb.Chain

/-!
# Mixed families: the chain part inside the whole product (wave F1, key `ClMod`)

Helpers for `family:odd-image` (`family:matrix-enveloping-algebras-injective-quotients`), `family:chain-injectives` and
`family:binary-adjoint` for families in which only some factors have nonsplit chains
(`p ∣ n_i`, resp. `n_i` even). The paper's algebra on the nonsemisimple components is the
enveloping algebra of the whole product `D = ∏_i D_i` acting on `⊕_{j} M_{ι j}`, where `ι`
enumerates the factors with a chain. The other factors act trivially there, so `D` acts through the
surjection `D → D' = ∏_j D_{ι j}` (`W4OddR.subProj_surjective`), and:

* `envFp_comp_surjective`: the prime-field enveloping algebras of `D` and of `D'` on
  `⊕_j Mat(n_{ι j}, K_{ι j})` coincide;
* `isInv_comp_iff`: so do their invariant subgroups;
* `chainInjectives_pullback`: the injective modules of `ChainInjectives` for `D'` stay injective
  over the enveloping algebra of `D` (`W4OddR.isAInjective_comp`), with the same essential socles.

All proved, without axioms beyond Lean's core.
-/

namespace GroupIso.F1ClMod

open GroupIso.Classical GroupIso.Classical.W4OddR Matrix

section General

variable {D D' W : Type*} [Group D] [Group D'] [AddCommGroup W]

/-- The prime-field enveloping algebra is unchanged by a surjection of the acting groups. -/
theorem envFp_comp_surjective (ρ : Representation ℤ D' W) (π : D →* D')
    (hπ : Function.Surjective π) : envFp (ρ.comp π) = envFp ρ := by
  unfold envFp
  congr 1
  ext A
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨π g, rfl⟩
  · rintro ⟨g', rfl⟩
    obtain ⟨g, rfl⟩ := hπ g'
    exact ⟨g, rfl⟩

/-- Invariant subgroups are unchanged by a surjection of the acting groups. -/
theorem isInv_comp_iff (ρ : Representation ℤ D' W) (π : D →* D') (hπ : Function.Surjective π)
    (X : AddSubgroup W) : IsInv (ρ.comp π) X ↔ IsInv ρ X := by
  constructor
  · intro h g' x hx
    obtain ⟨g, rfl⟩ := hπ g'
    exact h g x hx
  · intro h g x hx
    exact h (π g) x hx

end General

variable {p t t' : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) (ι : Fin t' → Fin t)

/-- **The chain injectives for the whole product.** If the subfamily `F_{ι j}` has the injective
modules `ChainInjectives`, then over the enveloping algebra of the whole product `D` acting on
`⊕_j Mat(n_{ι j}, K_{ι j})` (`W4OddR.chainRep`), each `M_j/K_j I` and `(⊕_j M_j)/P_*` is injective,
and their essential socles are as in `ChainInjectives` (`D`-invariant subgroups are the
`D'`-invariant ones, `isInv_comp_iff`). -/
theorem chainInjectives_pullback (hι : Function.Injective ι)
    (h : ChainInjectives (subFam Fs ι)) :
    (∀ j, IsAInjective (chainRep Fs ι) (chainRep Fs ι)
        (atIdx (subFam Fs ι) j (adjM (Fs (ι j)).form))
        (atIdx (subFam Fs ι) j (scalM (Fs (ι j)).form)) ∧
      ∀ X : AddSubgroup (P6bC2Adj.JW (subFam Fs ι)), IsInv (chainRep Fs ι) X →
        atIdx (subFam Fs ι) j (scalM (Fs (ι j)).form) < X →
        X ≤ atIdx (subFam Fs ι) j (adjM (Fs (ι j)).form) →
        atIdx (subFam Fs ι) j (adjM0 (Fs (ι j)).form) ≤ X) ∧
    (IsAInjective (chainRep Fs ι) (chainRep Fs ι)
        (AddSubgroup.pi Set.univ fun j => adjM (Fs (ι j)).form) (traceDen (subFam Fs ι)) ∧
      ∀ X : AddSubgroup (P6bC2Adj.JW (subFam Fs ι)), IsInv (chainRep Fs ι) X →
        traceDen (subFam Fs ι) < X → X ≤ AddSubgroup.pi Set.univ (fun j => adjM (Fs (ι j)).form) →
        AddSubgroup.pi Set.univ (fun j => scalM (Fs (ι j)).form) ≤ X) := by
  have hπ := subProj_surjective Fs ι hι
  refine ⟨fun j => ⟨isAInjective_comp _ hπ (h.1 j).1, fun X hX => (h.1 j).2 X
      ((isInv_comp_iff _ _ hπ X).1 hX)⟩, isAInjective_comp _ hπ h.2.1.1, fun X hX =>
    h.2.1.2 X ((isInv_comp_iff _ _ hπ X).1 hX)⟩

end GroupIso.F1ClMod
