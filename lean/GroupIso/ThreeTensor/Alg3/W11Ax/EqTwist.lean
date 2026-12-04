import GroupIso.ThreeTensor.Alg3.W11Ax.Witness
import GroupIso.ThreeTensor.Alg3.W12Ax.MLinear
import GroupIso.ThreeTensor.Alg3.W13Ax.UCube
import GroupIso.ThreeTensor.Alg3.W14Ax.SpCube
import GroupIso.ThreeTensor.Alg3.W15Ax.OCube
import GroupIso.ThreeTensor.Alg3.W17Ax.SLAll
import GroupIso.ThreeTensor.Alg3.W18Ax.SpCube2
import GroupIso.ThreeTensor.Alg3.W19Ax.UCubeLow
import GroupIso.ThreeTensor.Alg3.W20Ax.OCube3
import GroupIso.ThreeTensor.Alg3.W21Ax.OCube2
import GroupIso.ThreeTensor.Alg3.W22Ax.UCubeThree

/-!
# Cubes in one twist class

`cubic_witness_eqTwist` (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`; the step of
`cubic:detection` consumed by `GroupIso.W10Ax.cubic_witness`): for one stable classical factor
over its defining field and a cubic product of twisted natural or dual modules whose three
exponents are congruent modulo the twist period, every simple subquotient outside degree two lies
in an actual submodule with no other type outside degree two. Until wave 10 this was the
derived-form axiom `Cited.steinberg_cubic_witness_eqTwist` (same type).

Proof. For `SL_n(K)` in characteristic `p > 3` the statement is proved for all natural and dual
positions (`W12Ax.cubic_witness_linear_all`): with three natural or three dual positions the
tensor cube is semisimple and every simple subquotient is a simple submodule
(`W11Ax.cubic_witness_linear`, `cubic:detection` for `p > 3`); for the mixed products the
contraction kernels of the symmetric and alternating summands are the actual submodules
(`W12Ax.cubic_witness_linear_mixed`, `cubic:mixed-powers`). For `SU(σ, H)` in characteristic
`p > 3` it is proved as well (`W13Ax.cubic_witness_unitary`): after normalizing the exponents
(`V^{[a+f]} ≅ (V^{[a]})^*`, `cubic:finite-restriction`) the cube is the pure cube or the mixed product of
the twisted matrices, whose invariant subspaces are those of `SL_n(K)` (the twisted form of
Steinberg's restriction theorem used at `cubic:finite-restriction`, here proved by root elements). For
`Sp(J)` in characteristic `p > 3` it is proved as well (`W14Ax.cubic_witness_symplectic`): the cube
is, in a symplectic basis, the pure cube of the standard `Sp_{2m}`, and the contraction kernels of
its four position summands are the witnesses (`cubic:detection` for `p > 3`). For `Ω(Q)` in
characteristic `p > 3` it is proved as well (`W15Ax.cubic_witness_orthogonal`): in a basis of
hyperbolic pairs and an orthogonal anisotropic part the cube is the pure cube of the isometries of
the standard symmetric form, the commutators of isometries realize the root elements (`Ω(Q) =
[O(Q), O(Q)]`), and the contraction kernels of the four position summands are the witnesses. For
`SL_n(K)` in characteristic `2` and `3` it is proved for all positions and all finite fields
(`W17Ax.cubic_witness_linear_le3`, wave 17): the pure cubes (`W16Ax.cubic_witness_linear_low`,
wave 16) have the witnesses `Γ³V` and the image of `Λ³V` for `p = 3` (`cubic:ternary-pure-powers`), and
the position summands `e V^{⊗3}` and `(1 - e) V^{⊗3}`, `e = (123) + (132)`, for `p = 2` (`cubic:binary-pure-powers`), by a filtration of the cube with two explicit simple layers and quotients of degree
at most two; the mixed products have the contraction kernels of the symmetric and alternating
summands as witnesses for `p = 3` (`cubic:mixed-powers`) and the contraction kernel on the
alternating tensors for `p = 2` (`cubic:mixed-powers`), simple modulo a copy of the natural module
by root elements, without the torus. For `Sp(J)` in characteristic `2` and `3` it is proved over
every finite field (wave 18). For `p = 3` (`W18Ax.cubic_witness_symplectic_three`): in standard
coordinates the filtration of the cube by position operators has the layers `GamP` (the invariant
tensors with zero diagonal, simple: the type `ω₁ + ω₂`), the alternating tensors (a contraction onto
`V`, an insertion of `V` and the simple layer `KA / AA`: the type `ω₃`) and `V^{[1]}`, so `Γ³V` and
the image of `Λ³V` are the witnesses (`cubic:ternary-pure-powers`). For `p = 2`
(`W18Ax.cubic_witness_symplectic_two`): `e V^{⊗3}` has the layer `E1` twice (the contraction
`c₁₂` onto `V`, the insertion `ins₁₂ + ins₁₃` and the simple layer `K1 / A1`: the type
`ω₁ + ω₂`), and `(1 - e) V^{⊗3}` has the layers `V^{[1]} ⊗ V` and the alternating tensors (the type
`ω₃`), so the two position summands are the witnesses (`cubic:binary-pure-powers`). The simplicity is
proved by long root elements lowering partner letters, short root elements and signed
permutations, without weights. For `SU(σ, H)` in characteristic `2` and `3` it is proved when the fixed field
`K₀ = K^σ` has at least four elements (`W19Ax.cubic_witness_unitary_low`, wave 19): three distinct
nonzero scalars of `K₀` determine, by a Vandermonde system, the action of the root elements of
`SL_n(K)` on the normalized cube, so `SU` and `SL_n(K)` have the same invariant subspaces there
(`W19Ax.sl_pres_of_su_fix`) and the witnesses for `SL_n(K)` in characteristic `2` and `3` apply.
For `Ω(Q)` in characteristic `3` it is proved over every finite field
(`W20Ax.cubic_witness_orthogonal_three`, wave 20): the standard coordinates of wave 15 need only
`2 ≠ 0`, the position filtration of wave 18 has the layers `V^{[1]}`, the invariant tensors with zero
diagonal (the contraction `c₁₂` onto `V`, the symmetrized insertion of `V` and the simple layer of
type `ω₁ + ω₂`, `W20Ax.gamO_simple`) and the alternating tensors (simple, of type `ω₃`,
`W20Ax.altO_simple`), so `Γ³V` and the image of `Λ³V` are the witnesses (`cubic:ternary-pure-powers`);
the simplicity is proved by root elements of `Ω` as group elements, without weights.
For `Ω(Q)` in characteristic `2` it is proved over every finite field
(`W21Ax.cubic_witness_orthogonal_two`, wave 21): in a symplectic basis of the polar form in which
the quadratic form is standard with values off one class zero (`W21Ax.exists_coordsQ2`), the cube
is the pure cube of matrices that are symplectic and run over the commutators of isometries; the
filtration of `W18Ax.cubic_witness_symplectic_two` applies, and its two simple layers (the types
`ω₁ + ω₂` and `ω₃`) stay simple for `Ω` (`W21Ax.k1_simpleO`, `W21Ax.alt_simpleO`, by the Eichler
root elements of `Ω`), so the position summands `e V^{⊗3}` and `(1 - e) V^{⊗3}` are the witnesses
(`cubic:binary-pure-powers`). For `SU(σ, H)` over `F_4` and `F_9` (wave 22) the filtrations of the
type-`A` cubes are used in standard coordinates of the Hermitian form, with layers proved simple
for `SU` by root elements (`W22Ax.cubic_witness_unitary_two`, every finite field of characteristic
`2`, no citation; `W22Ax.cubic_witness_unitary_three`, where only the restriction of the layer
`Kp / Ap` to `SU_n(3)` is cited, `Cited.steinberg_su_mixed_restrict`, `cubic:finite-restriction`). Until
wave 21 these cases were the derived-form axiom `steinberg_cubic_witness_eqTwist_rest`.
-/

namespace GroupIso.W11Ax

open GroupIso.Classical
open scoped TensorProduct

/-- **Actual submodules with exactly one composition type outside degree two, one twist class**
(`cubic:detection`, `cubic:finite-restriction`, proof of `cubic:detection`). Let `D = F.derived` be a stable
derived classical group over a finite field `K` of characteristic `p`, viewed as the one-factor
product `KProd K ns Fm`, and `T = V_{s₁} ⊗_K V_{s₂} ⊗_K V_{s₃}` a product of three twisted natural
or dual modules whose exponents are congruent modulo the twist period. If a simple subquotient
`N/P` of `T` does not occur in degree at most two, there is a `D`-submodule `Q ≤ T` that has a
simple subquotient isomorphic to `N/P` and every simple subquotient of which occurs in degree at
most two or is isomorphic to `N/P`. -/
theorem cubic_witness_eqTwist {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    [CharP K p] {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (s₁ s₂ s₃ : Slot 1)
    (h₁₂ : s₁.2.1 ≡ s₂.2.1 [MOD Cited.twistPeriod p F])
    (h₁₃ : s₁.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p F]) :
    let ρT := cubeRep (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p s₃)
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
      IsSimpleSubquot ρT N P → ¬OccursDeg2 (p := p) ρT N P →
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
        (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
          OccursDeg2 (p := p) ρT N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  by_cases hp : 3 < p
  · cases F with
    | linear => exact W12Ax.cubic_witness_linear_all hp hS.1 s₁ s₂ s₃ h₁₂ h₁₃
    | unitary σ H => exact W13Ax.cubic_witness_unitary hp hV hS s₁ s₂ s₃ h₁₂ h₁₃
    | symplectic J => exact W14Ax.cubic_witness_symplectic hp hV hS s₁ s₂ s₃ h₁₂ h₁₃
    | orthogonal Q => exact W15Ax.cubic_witness_orthogonal hp hV hS s₁ s₂ s₃ h₁₂ h₁₃
  · by_cases hlin : F = ClForm.linear
    · subst hlin
      exact W17Ax.cubic_witness_linear_le3 (by omega) hS.1 s₁ s₂ s₃ h₁₂ h₁₃
    · by_cases hsp : ∃ J, F = ClForm.symplectic J
      · obtain ⟨J, rfl⟩ := hsp
        have h2 := (Fact.out : p.Prime).two_le
        by_cases hp3 : p = 3
        · exact W18Ax.cubic_witness_symplectic_three hp3 hV hS s₁ s₂ s₃ h₁₂ h₁₃
        · exact W18Ax.cubic_witness_symplectic_two (by omega) hV hS s₁ s₂ s₃ h₁₂ h₁₃
      · by_cases hsu : ∃ σ H, F = ClForm.unitary σ H ∧ 3 < Nat.card {x : K // σ x = x}
        · obtain ⟨σ, H, rfl, hc⟩ := hsu
          exact W19Ax.cubic_witness_unitary_low (by omega) hV hS (W19Ax.fix3_of_card hc) s₁ s₂ s₃
            h₁₂ h₁₃
        · by_cases hom : ∃ Q, F = ClForm.orthogonal Q
          · obtain ⟨Q, rfl⟩ := hom
            have h2 := (Fact.out : p.Prime).two_le
            by_cases hp3 : p = 3
            · exact W20Ax.cubic_witness_orthogonal_three hp3 hV hS s₁ s₂ s₃ h₁₂ h₁₃
            · exact W21Ax.cubic_witness_orthogonal_two (by omega) hV hS s₁ s₂ s₃ h₁₂ h₁₃
          · have h2 := (Fact.out : p.Prime).two_le
            by_cases hp2 : p = 2
            · cases F with
              | unitary σ H => exact W22Ax.cubic_witness_unitary_two hp2 hV hS s₁ s₂ s₃ h₁₂ h₁₃
              | linear => exact absurd rfl hlin
              | symplectic J => exact absurd ⟨J, rfl⟩ hsp
              | orthogonal Q => exact absurd ⟨Q, rfl⟩ hom
            · cases F with
              | unitary σ H =>
                exact W22Ax.cubic_witness_unitary_three (by omega) hV hS (by
                  by_contra hc
                  exact hsu ⟨σ, H, rfl, by omega⟩) s₁ s₂ s₃ h₁₂ h₁₃
              | linear => exact absurd rfl hlin
              | symplectic J => exact absurd ⟨J, rfl⟩ hsp
              | orthogonal Q => exact absurd ⟨Q, rfl⟩ hom

end GroupIso.W11Ax
