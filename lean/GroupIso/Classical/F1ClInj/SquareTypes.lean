import GroupIso.Classical.CharTwo.Squares
import GroupIso.Classical.F1ClInj.Types
import GroupIso.Classical.CharTwo.QuadCoords

/-!
# The indecomposable injective types of `End_{K[x]}(T)`

The completeness clauses of `family:gl-square` ("Its indecomposable injective
types are `T` and `Sym² V`") and of `family:su-square` ("the same two injective
types as Lemma `family:gl-square`").

* `sqX_injective_types`: for any group acting on `T = V ⊗ V` with enveloping algebra
  `End_{K[x]}(T)` (`n ≥ 3`), every finite-dimensional indecomposable injective module over the
  enveloping algebra is isomorphic to `T` or to `T/A = Sym² V`, and `T ≇ T/A`.
* `family_gl_square_types`, `family_su_square_types`: the instances for `GL_n(K)` and
  `U_n(K/K₀)`.

Proof: `GroupIso.F1ClInj.types_of_simple_maps` (the comparison argument of `family:cogenerators`)
reduces the claim to the simple modules. A simple module is a quotient of a subquotient of `T`
(`GroupIso.F1ClInj.subqData_of_simple`), hence, along the invariant chain `0 < A ≤ Γ < T`, of one
of `A`, `Γ/A`, `T/Γ ≅ A` (through `x`); these are simple by the socle facts of
`sqX_injective_models`, and embed in `T` (the socle `A`) or in `T/A` (the socle `Γ/A`). This is
the paper's count "exactly the two indecomposable injective types" (`family:gl-square`), obtained
from the two simple types instead of the two diagonal components.
-/

namespace GroupIso.Classical

open GroupIso.F1ClInj

section SquareTypes

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

omit [CharP K 2] in
theorem sqX_comm_rep {G : Type*} [Group G] (ρ : Representation K G (Matrix (Fin n) (Fin n) K))
    (hρ : envAlg ρ = commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))))
    (g : G) (X : Matrix (Fin n) (Fin n) K) : sqX (ρ g X) = ρ g (sqX X) := by
  have hg : ρ g ∈ envAlg ρ := Submodule.subset_span ⟨g, rfl⟩
  rw [hρ] at hg
  exact (LinearMap.congr_fun (hg sqX rfl) X).symm

/-- **The indecomposable injective types of `End_{K[x]}(T)`** (`family:gl-square`):
whenever a group acts on `T = V ⊗ V` (`n ≥ 3`) with enveloping algebra `End_{K[x]}(T)`, every
finite-dimensional module `U` over the enveloping algebra (a representation satisfying the linear
relations of `ρ`) that is injective and indecomposable is isomorphic to `T` or to `T/A = Sym² V`;
and `T`, `T/A` are not isomorphic. (`sqX_injective_models` shows that `T` and `T/A` are injective
and indecomposable, with simple socles `A = Λ² V` and `Γ/A ≅ V^{[1]}`.) -/
theorem sqX_injective_types {G : Type*} [Group G]
    (ρ : Representation K G (Matrix (Fin n) (Fin n) K)) (hn : 3 ≤ n)
    (hρ : envAlg ρ = commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K)))) :
    (∀ (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (σ : Representation K G U),
      (∀ c : G →₀ K, (c.sum fun g k => k • ρ g) = 0 → (c.sum fun g k => k • σ g) = 0) →
      IsAInjectiveK ρ σ ⊤ ⊥ → IsIndecK σ ⊤ ⊥ →
        SubquotIso σ ⊤ ⊥ ρ ⊤ ⊥ ∨ SubquotIso σ ⊤ ⊥ ρ ⊤ altSub) ∧
    ¬ SubquotIso ρ ⊤ ⊥ ρ ⊤ altSub := by
  obtain ⟨hinjT, hinjA, hindT, hindA, hsocA, hsocG⟩ := sqX_injective_models ρ hn hρ
  have hcomm := sqX_comm_rep ρ hρ
  have hAinv : F1ClInj.IsInv ρ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
    rintro g _ ⟨X, rfl⟩
    exact ⟨ρ g X, hcomm g X⟩
  have hGinv : F1ClInj.IsInv ρ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
    intro g X hX
    show sqX (ρ g X) = 0
    rw [hcomm, show sqX X = 0 from hX, map_zero]
  have hAG : (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ≤ symSub := altSub_le_symSub
  have hsimpA : ∀ Y : Submodule K (Matrix (Fin n) (Fin n) K), F1ClInj.IsInv ρ Y → ⊥ ≤ Y → Y ≤ altSub →
      Y = ⊥ ∨ Y = altSub := fun Y hY _ hYA => by
    by_cases hY0 : Y = ⊥
    · exact Or.inl hY0
    · exact Or.inr (le_antisymm hYA (hsocA Y hY hY0))
  have hsimpG : ∀ Y : Submodule K (Matrix (Fin n) (Fin n) K), F1ClInj.IsInv ρ Y → altSub ≤ Y →
      Y ≤ symSub → Y = altSub ∨ Y = symSub := fun Y hY hAY hYG => by
    rcases eq_or_lt_of_le hAY with h | h
    · exact Or.inl h.symm
    · exact Or.inr (le_antisymm hYG (hsocG Y hY h))
  have hbotinv : F1ClInj.IsInv ρ (⊥ : Submodule K (Matrix (Fin n) (Fin n) K)) := fun g x hx => by
    rw [(Submodule.mem_bot K).1 hx, map_zero]; exact Submodule.zero_mem _
  have htopinv : F1ClInj.IsInv ρ (⊤ : Submodule K (Matrix (Fin n) (Fin n) K)) := fun _ _ _ => trivial
  refine ⟨fun U _ _ _ σ hσ hinj hind => ?_, ?_⟩
  · obtain ⟨NP, hNP, hiso⟩ := types_of_simple_maps ρ ρ (fun c hc => hc)
      [(⊤, ⊥), (⊤, altSub)] (by
        intro NP hNP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hNP
        rcases hNP with rfl | rfl
        · exact ⟨hinjT, hindT, htopinv, hbotinv⟩
        · exact ⟨hinjA, hindA, htopinv, hAinv⟩)
      (by
        intro U _ _ _ σ hσ S hS
        have hd := subqData_of_simple ρ σ hσ hS
        let Y : ℕ → Submodule K (Matrix (Fin n) (Fin n) K) := fun k =>
          if k = 0 then ⊥ else if k = 1 then altSub else if k = 2 then symSub else ⊤
        have hYinv : ∀ k, F1ClInj.IsInv ρ (Y k) := by
          intro k
          simp only [Y]
          split_ifs
          exacts [hbotinv, hAinv, hGinv, htopinv]
        obtain ⟨k, hk, hdk⟩ := SubqData.chain hS Y hYinv 3 (by simpa [Y] using hd)
        -- the bottom factor `A`
        have caseA : SubqData σ S ρ altSub ⊥ → ∃ NP ∈ [((⊤ : Submodule K _), (⊥ : Submodule K _)),
            (⊤, altSub)], ∃ f : U →ₗ[K] Matrix (Fin n) (Fin n) K, (∀ s ∈ S, f s ∈ NP.1) ∧
              (∀ g, ∀ s ∈ S, f (σ g s) - ρ g (f s) ∈ NP.2) ∧ ∃ s ∈ S, f s ∉ NP.2 := by
          intro h
          obtain ⟨ψ, -, hψeq, hψ0⟩ := SubqData.base hS hbotinv bot_le hsimpA h
          exact ⟨(⊤, ⊥), List.mem_cons_self, ψ, fun _ _ => trivial, hψeq, hψ0⟩
        interval_cases k
        · exact caseA (by simpa [Y] using hdk)
        · obtain ⟨ψ, hψN, hψeq, hψ0⟩ := SubqData.base hS hAinv hAG hsimpG (by simpa [Y] using hdk)
          exact ⟨(⊤, altSub), List.mem_cons_of_mem _ List.mem_cons_self, ψ, fun _ _ => trivial,
            hψeq, hψ0⟩
        · refine caseA (SubqData.transfer (ρ₂ := ρ) sqX (fun g x _ => hcomm g x)
            (fun x _ => LinearMap.mem_range_self sqX x) (fun x _ hx => ?_)
            (by simpa [Y] using hdk))
          exact (Submodule.mem_bot K).1 hx)
      U σ hσ hinj hind
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hNP
    rcases hNP with rfl | rfl
    · exact Or.inl hiso
    · exact Or.inr hiso
  · -- `T ≇ T/A`: dimensions
    intro h
    have h1 := finrank_of_subquotIso h
    have h3 : Module.finrank K (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) = 0 := by omega
    exact P6bC2Sq.alt_ne_bot (by omega) (Submodule.finrank_eq_zero.1 h3)

/-- **`family:gl-square`, the injective types** (`family:gl-square`): for `n ≥ 3`, the
indecomposable injective modules over the enveloping algebra `End_{K[x]}(T)` of `GL_n(K)` on
`T = V ⊗ V` are, up to isomorphism, exactly `T` and `T/A = Sym² V` (two distinct types). With
`family_gl_square` (their injectivity, indecomposability and simple socles `Λ² V`, `Γ/A`) and
`gammaModA_equiv` (`Γ/A ≅ V^{[1]}`) this is the whole statement of the lemma. -/
theorem family_gl_square_types [Fintype K] (hn : 3 ≤ n) :
    let ρ := sqRep (⊤ : Subgroup (GL (Fin n) K))
    (∀ (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (σ : Representation K (⊤ : Subgroup (GL (Fin n) K)) U),
      (∀ c : (⊤ : Subgroup (GL (Fin n) K)) →₀ K,
        (c.sum fun g k => k • ρ g) = 0 → (c.sum fun g k => k • σ g) = 0) →
      IsAInjectiveK ρ σ ⊤ ⊥ → IsIndecK σ ⊤ ⊥ →
        SubquotIso σ ⊤ ⊥ ρ ⊤ ⊥ ∨ SubquotIso σ ⊤ ⊥ ρ ⊤ altSub) ∧
    ¬ SubquotIso ρ ⊤ ⊥ ρ ⊤ altSub :=
  sqX_injective_types _ hn (family_gl_square hn).1

/-- **`family:su-square`, the injective types** (`family:su-square`): in the stable range, the
indecomposable injective modules over the enveloping algebra `End_{K[x]}(T)` of `U_n(K/K₀)` on
`T = V ⊗ V` are, up to isomorphism, exactly `T` and `T/A` — the same two types as
`family:gl-square`. -/
theorem family_su_square_types [Fintype K] (σ₀ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ₀ H).Valid) (hS : (ClForm.unitary σ₀ H).Stable) :
    let ρ := sqRep (uG σ₀ H)
    (∀ (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (σ : Representation K (uG σ₀ H) U),
      (∀ c : uG σ₀ H →₀ K,
        (c.sum fun g k => k • ρ g) = 0 → (c.sum fun g k => k • σ g) = 0) →
      IsAInjectiveK ρ σ ⊤ ⊥ → IsIndecK σ ⊤ ⊥ →
        SubquotIso σ ⊤ ⊥ ρ ⊤ ⊥ ∨ SubquotIso σ ⊤ ⊥ ρ ⊤ altSub) ∧
    ¬ SubquotIso ρ ⊤ ⊥ ρ ⊤ altSub := by
  have hn : 64 ≤ n := hS.1
  exact sqX_injective_types _ (by omega) (family_su_square σ₀ H hV hS).1

end SquareTypes

end GroupIso.Classical
