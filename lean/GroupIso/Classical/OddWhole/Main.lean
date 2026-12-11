import GroupIso.Classical.OddWhole.Factor
import GroupIso.Classical.OddChainInj
import GroupIso.Classical.OddWhole.External
import GroupIso.Classical.P6bOddImg.OddCubic

/-!
# `family:odd-whole-hom` and `tensor:odd-cubic-cohomology`

`family:vanishing-full-matrix-spaces-their-quotients`, `tensor:odd-cubic-cohomology`. Split verbatim from `GroupIso/Classical/OddChar.lean` (2026-11-21, before the P6 wave); statements unchanged. `OddChar.lean` re-exports the whole development.
-/

namespace GroupIso.Classical

open Matrix

/-- The full-space part of `family:odd-whole-hom`: `H^1(G, B) = 0` (`family:vanishing-full-matrix-spaces-their-quotients`).
Reduced: `B` is a direct sum (`h1Zero_twoSided_of_forall`); a summand with trivial `X` and `Y` is
handled by `family:trivial-h2`, one with `X`, `Y` of one factor by `odd_whole_hom_oneFactor` and
`odd_whole_hom_factor`, one with `X`, `Y` of distinct factors by `odd_whole_hom_external`. -/
theorem family_odd_whole_hom_full {p t : ℕ} [Fact p.Prime] (hp : p ≠ 2) (Fs : Fin t → ClFactor p)
    (hF : ClProd.Stable Fs) (Hs : HomSum Fs) : H1Zero Hs.rep := by
  have htriv := (family_trivial_h2 Fs hF).1
  have hfac : ∀ i, FactorH1 (Fs i) := fun i => odd_whole_hom_factor hp (Fs i) (hF i).1 (hF i).2
  have hperf : ∀ i, ⁅(⊤ : Subgroup (Fs i).form.derived), (⊤ : Subgroup (Fs i).form.derived)⁆ = ⊤ :=
    fun i => stablePerfect p (Fs i).K (Fs i).n (Fs i).form (hF i).1 (hF i).2
  refine h1Zero_twoSided_of_forall Hs.ρY (fun j => (dualHom (Hs.b j)).comp (Hs.ρX j)) fun j => ?_
  rcases Hs.basicX j with hX | ⟨i, hX⟩ <;> rcases Hs.basicY j with hY | ⟨i', hY⟩
  · exact h1Zero_sideRep_trivial Fs _ _ hY (fun g => by simp [hX g]) htriv
  · exact odd_whole_hom_oneFactor Fs i' _ _ (Or.inr hY) (Or.inl hX) (hfac i') (hperf i') htriv
  · exact odd_whole_hom_oneFactor Fs i _ _ (Or.inl hY) (Or.inr hX) (hfac i) (hperf i) htriv
  · by_cases h : i = i'
    · subst h
      exact odd_whole_hom_oneFactor Fs i _ _ (Or.inr hY) (Or.inr hX) (hfac i) (hperf i) htriv
    · exact odd_whole_hom_external Fs hF h _ _ hY hX


/-- **`family:odd-whole-hom`**. Let `G` be a product of stable natural derived
classical groups in odd characteristic `p`, and `B` a direct sum of full spaces of linear maps
between natural, dual, Frobenius-twisted natural and trivial modules, viewed over `F_p`. For every
`F_p`-subspace `C ≤ B^G`, `H^1(G, B) = H^1(G, B/C) = 0`.

The quotient part is reduced to the full part and `family:trivial-h2` by
`h1QuotZero_of_h2_fixed`, the case of `family:quotient-cocycles` with `H^1(G, B) = 0` and
`H^2(G, C) = 0` (`family:odd-whole-hom`). -/
theorem family_odd_whole_hom {p t : ℕ} [Fact p.Prime] (hp : p ≠ 2) (Fs : Fin t → ClFactor p)
    (hF : ClProd.Stable Fs) (Hs : HomSum Fs) (C : AddSubgroup Hs.B) (hC : C ≤ fixedSub Hs.rep) :
    H1Zero Hs.rep ∧ H1QuotZero Hs.rep ⊤ C := by
  have h1 := family_odd_whole_hom_full hp Fs hF Hs
  refine ⟨h1, h1QuotZero_of_h2_fixed Hs.rep C h1 ?_⟩
  -- `C` is a finite `p`-torsion trivial module
  have hfin : Finite C := Finite.of_injective _ Subtype.val_injective
  have htor : ∀ x ∈ C, p • x = 0 := by
    intro x _
    funext j
    simp only [Pi.smul_apply, Pi.zero_apply]
    ext a b
    simp [Matrix.smul_apply, nsmul_eq_mul, CharP.cast_eq_zero]
  exact ((family_trivial_h2 Fs hF).1 _ Hs.rep C hfin htor fun g x hx => hC hx g).2

/-! ## `tensor:odd-cubic-cohomology` -/

/-- **`tensor:odd-cubic-cohomology`**. Let `K` have odd characteristic, `D` a
stable natural derived classical group, and `M` a sum of tensor products with an odd number (at
most three) of natural, dual or twisted factors. For `D`-invariant `P ≤ U ≤ M`,
`(U/P)^D = 0` and `H^1(D, U/P) = 0`. The Lean statement takes `D` to be one factor of a product
`ClProd Fs` of such groups, acting through that factor.

Reduced (P6, `Classical/P6bOddImg/`): the one-group proof (`tensor:odd-cubic-cohomology`) normalizes a
cocycle on a diagonal sign group of order prime to `p` (`P6bOddImg.quot_vanish_of_signs`) and
checks that no odd sign character of support at most three is trivial on the signs constant on a
block of at most five coordinates (`P6bOddImg.fixed_eq_zero_local`); the generators are
elementary matrices (`SL_n`), the coordinate `SU_3` groups of
`family:unitary-coordinate-generators` in an orthonormal basis (`SU_n`; `tensor:odd-cubic-cohomology` uses
coordinate `SU_2` groups, and blocks of three coordinates serve equally), or the elements of
`Ω(Q)` on at most five coordinates of an orthogonal basis (`P6bOddImg.omega_local_gens`); for `Sp`
the central `-I` acts by `-1` (`tensor:odd-cubic-cohomology`; averaging over `{±I}` replaces the explicit
coboundary). `P6bOddImg.omega_local_gens` proves the orthogonal generation step
(`tensor:odd-cubic-cohomology`). The frame statements `unitary_frame`, `orthogonal_frame` and
`signTorus_mem_omega` are in `Classical/DerivedTransfer.lean`. -/
theorem tensor_odd_cubic_cohomology {p t : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (Fs : Fin t → ClFactor p) (hF : ClProd.Stable Fs) (i : Fin t) (Z : TensorShape)
    (hZ : ∀ c ∈ Z, Odd (c.length) ∧ c.length ≤ 3)
    (P U : AddSubgroup (Fin (shapeDim (fun _ => (Fs i).n) Z) → (Fs i).K)) :
    let ρ : Representation (Fs i).K (ClProd Fs) (Fin (shapeDim (fun _ => (Fs i).n) Z) → (Fs i).K) :=
      (glTensorRep (K := (Fs i).K) (F := (Fs i).K) p (Fs i).n Z).comp
        ((Fs i).form.derived.subtype.comp (Pi.evalMonoidHom _ i))
    P ≤ U → IsInv ρ U → IsInv ρ P → H0QuotZero ρ U P ∧ H1QuotZero ρ U P := by
  intro ρ _ _ hP
  rcases P6bOddImg.signFrame_or_central hp (Fs i).form (hF i).1 (hF i).2 with h | h
  · exact P6bOddImg.quot_vanish_of_frame Fs i hp Z hZ h P U hP
  · exact P6bOddImg.quot_vanish_of_central Fs i hp Z hZ h P U hP

end GroupIso.Classical
