import GroupIso.ThreeTensor.TTI2.Deep.W18KerR.Call
import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.KerRun
import GroupIso.ThreeTensor.TTI2.Deep.W19KerR.Glue

/-!
# The translations of `R` lie in the pairing submodule: reduction to degree two

The paragraph "The restriction of `c` to `R`" of the proof of `tensor:affine-normalization`
(`tensor:restriction-c-r`), on the calls of a run.

* `kerR_insertion`: on a call reaching Step G6, an `H`-invariant subspace `E` of `Z` whose
  composition factors all occur in the conjugation module `∏_a End_{F_p}(U_a)` of the original
  spaces lies in `J(Z)` (`tensor:restriction-c-r`). Proved (wave 19, `W19KerR.kerR_insertion_glue`,
  `TTI2/Deep/W19KerR/Glue.lean`) from `W19KerR.kerR_degTwo` (`tensor:restriction-c-r`:
  `thm:large-component` makes the composition factors of the conjugation module on which the
  kernel on the arguments acts trivially occur in degree at most two for `D`; proved on calls
  listing three modules, and on calls listing six from `W19KerR.orig_layers`, `tensor:restriction-c-r`, since wave 20, itself proved since wave 21) and the proved prime-field form of
  `tensor:insertion-support`(ii) for the cover of the selected classical product
  (`W19KerR.fp_insertion`, `ThreeTensor/Alg3/W19KerR/`, `tensor:insertion-support`, used at
  `tensor:restriction-c-r`).
* `kerR_trans_core`: the statement of `W16RunFacts.kerR_trans` (with `OrigEq` unfolded), proved
  from `kerR_insertion` and the composition factors of the translations of `R`
  (`kerR_compFactors`, the composition-factor part of `struct:flag-translations`, proved).
-/

namespace GroupIso.W18KerR

open Matrix GroupIso.Classical
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W12Glue (OrigInv origSum)

/-- **A submodule of `Z` whose composition factors occur in the endomorphisms of the original
spaces lies in `J(Z)`, on a call reaching Step G6** (the last two steps of "The
restriction of `c` to `R`" in the proof of `tensor:affine-normalization`, `tensor:restriction-c-r`;
from `thm:large-component`, applied to the image of `H` on the composition factors
`X_{a,j}` of the original spaces, whose dimensions are at most `d₀/2` with `d₀ = 2 Σ_a dim U_a`
the stored original dimension, small compared with `T_cl = p^{C d₀}`, and the prime-field form
of `tensor:insertion-support`(ii), for the cover of the selected classical product
acting on `Z = V_0 ⊗ V_1 ⊗ V_2` by natural modules, `W11Deep.g6_cover`).

There is `C₁` such that for every threshold constant `C ≥ C₁`, on every call `f` with the
hypotheses of `W16RunFacts.kerR_trans` (the invariant `TInv`, the original spaces listed with
`d₀ = 2 Σ_a dim U_a`, the invariant `W13Glue.KerI`, initialized, `N ≠ 0`, irreducible primitive
arguments, failing the reset test, Step G5 not applicable, three large classical components), for
every representation `ρ` with the listed matrices: every `H`-invariant subspace `E` of `Z` such
that each simple subquotient of `E` (`H` acting by `QTMTInst.L`) is isomorphic to a simple
subquotient of the conjugation module `∏_{a<3} End_{F_p}(U_a)` (`origConj f ρ`) lies in the span
`J(Z)` of `W9Deep.jBasis C`.

Why it is true (`tensor:restriction-c-r`): the composition factors of the conjugation module are those
of the spaces `Hom_{F_p}(X_{a,j}, X_{a,i}) ≅ X_{a,j}^* ⊗ X_{a,i}` between composition factors of
the original spaces. The kernel `K` of the action on the arguments acts trivially on `Z`, hence on
the composition factors of `E` and on the matching composition factors `T` of the conjugation
module. The image of `H` on each `X_{a,j}` has dimension at most `d₀/2`, while each factor `S` of
the selected classical product `D` has `|S/Z(S)| > p^{C d₀}`; by `thm:large-component` (its items
1–4 for the action on the original flag quotients, and the dimension bound) each `X_{a,j}`,
restricted to the preimage of `D`, involves at most one factor of `D`, through natural, dual or
twisted natural modules, and trivial modules; so every composition factor of `T` on which `K`
acts trivially occurs in degree at most two for the cover of `D` acting on the arguments. The
prime-field form of `tensor:insertion-support`(ii) (applied componentwise after scalar extension
and descent, `tensor:insertion-support`) then gives `E ≤ J(Z)`.

Proof (wave 19, `W19KerR.kerR_insertion_glue`): the composition factors of `E` for the preimage
`D̂` of the selected classical product refine those for `H`, which are isomorphic to composition
factors of the conjugation module on which the kernel on the arguments acts trivially; by the
degree-two step `W19KerR.kerR_degTwo` (on calls listing six modules from `W19KerR.orig_layers`,
proved) they occur in degree at most two, also for the cover of `W11Deep.g6_cover`, and
`W19KerR.fp_insertion` (proved) gives `E ≤ J(Z)`. -/
theorem kerR_insertion : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt),
    TInv R f → OrigInv f → (Initialized f → ¬ ZeroN f → origDim f = 2 * origSum f) →
    GroupIso.W13Glue.KerI f →
    Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → (∀ k < 3, PrimArg f k) →
    ¬ SmallerNow f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    ∀ [Fact f.1.field.p.Prime]
      (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
      f.1.RepOK (decFp (pOf f)) ρ →
      ∀ E : Submodule (ZMod (pOf f)) (Fin f.1.D → ZMod (pOf f)),
        (∀ g, ∀ x ∈ E, zRep f ρ g x ∈ E) →
        (∀ N P : Submodule (ZMod (pOf f)) (Fin f.1.D → ZMod (pOf f)), N ≤ E →
          IsSimpleSubquot (zRep f ρ) N P →
          ∃ N' P' : Submodule (ZMod (pOf f)) (OrigEnd f), IsSimpleSubquot (origConj f ρ) N' P' ∧
            SubquotIso (k := ZMod (pOf f)) (W' := OrigEnd f) (zRep f ρ) N P (origConj f ρ)
              N' P') →
        E ≤ GroupIso.W10Deep.jSpan C f :=
  GroupIso.W19KerR.kerR_insertion_glue

/-- **The translations of the kernel on the composition factors of the original spaces lie in
`J(Z)` on a call reaching Step G6** (`tensor:restriction-c-r`): the statement of
`W16RunFacts.kerR_trans`, with `OrigEq` unfolded.

Proof (modulo `kerR_insertion`): `P = 0`; the span `E` of the translations of `R` is
`H`-invariant (`kerR_span_inv`, `tensor:restriction-c-r`), and its composition factors occur in the
conjugation module of the original spaces (`kerR_compFactors`: `struct:flag-translations`, as used at `tensor:restriction-c-r`); `kerR_insertion` gives `E ≤ J(Z)`. -/
theorem kerR_trans_core : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt),
    TInv R f → OrigInv f → (Initialized f → ¬ ZeroN f → origDim f = 2 * origSum f) →
    GroupIso.W13Glue.KerI f →
    Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → (∀ k < 3, PrimArg f k) →
    ¬ SmallerNow f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    ∀ [Fact f.1.field.p.Prime]
      (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
      f.1.RepOK (decFp (pOf f)) ρ → ∀ ch, f.1.CocycleOK (decFp (pOf f)) ρ ch →
      ∀ κ ∈ GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f), ch κ ∈ GroupIso.W10Deep.jSpan C f := by
  obtain ⟨C₁, hB⟩ := kerR_insertion
  refine ⟨C₁, fun C hC R f hf horig heq hkI hi hz hirr hprim hs h5 hnp hex => ?_⟩
  intro _ ρ hρ ch hch κ hκ
  have hP : f.1.Psp (decFp (pOf f)) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hf.P_nil _
  exact hB C hC R f hf horig heq hkI hi hz hirr hprim hs h5 hnp hex ρ hρ _
    (kerR_span_inv hf.shape hP hkI hρ hch hirr)
    (fun N P hN hsq => kerR_compFactors hf.shape hP hkI hρ hch hirr hN hsq)
    (Submodule.subset_span ⟨κ, hκ, rfl⟩)

end GroupIso.W18KerR
