import GroupIso.Classical.Models
import GroupIso.Classical.TensorMaps
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.Trace.Defs
import GroupIso.Cited.Structural.GuralnickTiep2005
import GroupIso.Cited.Structural.SteinbergCoverings
import GroupIso.Cited.Textbook.Taylor92
import GroupIso.Classical.P6bOddImg.Dual
import GroupIso.Classical.P6bOddImg.FieldTrace

/-!
# Odd characteristic

Appendix C.3, `quadratic:combined-action`. This file holds the definitions and the proved steps of
`family:odd-image`, the definitions and the essential socles of `family:chain-injectives`, and the
shared vocabulary; the statements of `family:odd-image` are in `GroupIso/Classical/OddImage.lean`
and those of `family:chain-injectives` in `GroupIso/Classical/OddChainInj.lean` (both moved there
unchanged in wave 4); `family:unitary-coordinate-generators`, `family:odd-whole-hom` and
`tensor:odd-cubic-cohomology` are in `GroupIso/Classical/OddWhole/` (split from `OddChar.lean` with
statements unchanged; `OddChar.lean` imports everything):

* **`family:odd-image`**: `family_odd_image`, in `OddImage.lean`. Reduced only to the cited
  inputs, which enter through `oddFactorFacts`. The chain of one factor (`odd_image_chainProps`,
  `family:odd-image`) is proved (P6) from the split case `chain_split` and the steps
  `odd_image_chain_nonsplit` and `odd_image_chain_semisimple`, whose helpers are in the namespace
  `P6bOddImg` below and in `Classical/P6bOddImg/` (a root element of the group replaces the trace
  computation of the coefficient field, `family:odd-image`); the single-chain algebra
  (`odd_image_singleChain`, `family:odd-image`) is proved (P6) from the inclusion `augIdeal_isChainBlock`
  and `odd_image_singleChain_surj` (rank-one operators built from a root element, helpers in
  namespace `P6bOddImg`); the same-factor products `odd_image_sameFactor` (`family:odd-image`) are proved
  in wave 4 (`OddImage.lean`, helpers in `Classical/W4OddR/`); the joint algebra over distinct
  factors (`jointChainAlgebra_of_single`, `family:odd-image`) is proved.
* **`family:chain-injectives`**: `family_chain_injectives`, in `OddChainInj.lean`. Reduced
  to `family:odd-image` and the elementary step `chain_injectives_embedding` (embedding in target
  models with `family:cogenerator`, `family:chain-injectives`); `chain_injectives_injective` (the dual right
  ideals, `family:chain-injectives`) is proved in wave 4 and the essential socles (`P6bOddImg.socle_single`,
  `P6bOddImg.socle_trace`, below) in P6.
* **`family:unitary-coordinate-generators`**: `family_unitary_coordinate_generators`,
  proved (`OddWhole/UGen/`), without cited axioms.
* **`family:odd-whole-hom`**: `family_odd_whole_hom`; its quotient part is reduced to the
  full-space vanishing `family_odd_whole_hom_full` and `family:trivial-h2` by
  `h1QuotZero_of_h2_fixed` (the case of `family:quotient-cocycles` used, `family:odd-whole-hom`).
  `family_odd_whole_hom_full` is proved (P6), from the direct sum (`h1Zero_twoSided_of_forall`),
  trivial summands from `family:trivial-h2`, inflation from one factor, and the steps by type of
  factor in `OddWhole/` (linear, symplectic, orthogonal, unitary, restriction of scalars,
  independent factors).
* **`tensor:odd-cubic-cohomology`**: `tensor_odd_cubic_cohomology`, reduced (P6) by the sign
  argument of `Classical/P6bOddImg/` to `P6bOddImg.omega_local_gens` and three frame statements of
  `Classical/DerivedTransfer.lean`.

Everything is "viewed over `F_p`": modules are additive groups with `ℤ`-representations, and
`F_p`-subspaces are additive subgroups (`AddSubgroup`).

Cited inputs (`OddFactorFacts`, specialized by `oddFactorFacts`):
`GroupIso.Cited.guralnickTiep05_adjoint_absIrred`, `guralnickTiep05_formAdjoint_absIrred`,
`guralnickTiep05_square_absIrred` (`Cited/Structural/GuralnickTiep2005.lean`, derived form),
`steinberg_twistProduct_absIrred` and `steinberg_eqTwist_disjoint`
(`Cited/Structural/SteinbergLectures.lean`, derived form),
`steinberg81_derived_perfect_centralExt_split` (`Cited/Structural/SteinbergCoverings.lean`); for
`family:odd-whole-hom` also `taylor92_omega_odd` (the split orthogonal Levi) and
`taylor92_omega_siegel` (generation of the derived orthogonal group), both in
`Cited/Textbook/Taylor92.lean`. `steinberg_eqTwist_disjoint` enters only
through the coefficient field of the simple middle factor `H` (its Frobenius twists are not
isomorphic to it). No isomorphism between products of distinct Frobenius twists (`V ⊗ V^{[1]}`
against `V ⊗ V^{[2]}`) is used: the joint algebra of the Lean statement is over distinct factors
of a direct product, which act independently (`jointChainAlgebra_of_single`); Frobenius-conjugate,
dual and repeated occurrences of `M` are identified by explicit `F_p`-isomorphisms in
`SameFactorDecomp`; and distinct-twist products are absolutely irreducible, so they only enter
semisimple blocks, whose injective modules are the simple modules themselves, whatever their
isomorphism classes. The chain blocks and the semisimple blocks share no simple type, so the
two-sided splitting of the algebra applies: a simple module of a semisimple block is nontrivial on
a factor on which `H_i` is trivial, or its absolutely irreducible constituents have `K`-dimension
`n²` (distinct-twist products), `n` (natural), `n(n ± 1)/2` (squares) or `n(n ± 1)/2 - 1`
(form complements), while those of `H_i` have dimension `n² - 2` or `n(n ± 1)/2 - 2` and the
trivial module dimension `1`; for `n ≥ 64` these all differ.
-/

namespace GroupIso.Classical

open Matrix

/-! ## `F_p`-level module notions -/

section AddNotions

variable {D W : Type*} [Group D] [AddCommGroup W]

/-- `N/P` is a simple `F_p[D]`-subquotient. -/
structure IsSimpleAdd (ρ : Representation ℤ D W) (N P : AddSubgroup W) : Prop where
  lt : P < N
  invN : IsInv ρ N
  invP : IsInv ρ P
  simple : ∀ X : AddSubgroup W, P ≤ X → X ≤ N → IsInv ρ X → X = P ∨ X = N

/-- `P ≤ N` has an invariant complement in `N`: the extension `0 → P → N → N/P → 0` splits. -/
def SplitsAdd (ρ : Representation ℤ D W) (N P : AddSubgroup W) : Prop :=
  ∃ X : AddSubgroup W, IsInv ρ X ∧ X ≤ N ∧ X ⊓ P = ⊥ ∧ X ⊔ P = N

/-- `N` is semisimple: every invariant subgroup has an invariant complement in `N`. -/
def IsSemisimpleAdd (ρ : Representation ℤ D W) (N : AddSubgroup W) : Prop :=
  ∀ X : AddSubgroup W, X ≤ N → IsInv ρ X → SplitsAdd ρ N X

/-- `N/P` is an injective module over the enveloping algebra of `ρA` (the `F_p`-algebra `A`
spanned by `ρA(D)`): for every `D`-module `U` on which `D` acts through `A` (every relation
`Σ c_g ρA(g) = 0` holds on `U`), every map from a submodule `U₀ ≤ U` to `N/P` extends to `U`. -/
def IsAInjective {WA : Type*} [AddCommGroup WA] (ρA : Representation ℤ D WA)
    (ρ : Representation ℤ D W) (N P : AddSubgroup W) : Prop :=
  ∀ (U : Type) [AddCommGroup U] (σ : Representation ℤ D U),
    (∀ c : D →₀ ℤ, (c.sum fun g k => k • ρA g) = 0 → (c.sum fun g k => k • σ g) = 0) →
    ∀ (U₀ : AddSubgroup U), IsInv σ U₀ → ∀ f : U →+ W, (∀ u ∈ U₀, f u ∈ N) →
      (∀ g, ∀ u ∈ U₀, f (σ g u) - ρ g (f u) ∈ P) →
      ∃ f' : U →+ W, (∀ u, f' u ∈ N) ∧ (∀ g u, f' (σ g u) - ρ g (f' u) ∈ P) ∧
        ∀ u ∈ U₀, f' u - f u ∈ P

/-- An equivariant `F_p`-linear embedding of the subquotient `N/P` of `ρ` into the subquotient
`N'/P'` of `ρ'`. -/
def EmbedsAdd {W' : Type*} [AddCommGroup W'] (ρ : Representation ℤ D W) (N P : AddSubgroup W)
    (ρ' : Representation ℤ D W') (N' P' : AddSubgroup W') : Prop :=
  ∃ f : W →+ W', (∀ x ∈ N, f x ∈ N') ∧ (∀ x ∈ N, f x ∈ P' → x ∈ P) ∧ (∀ x ∈ P, f x ∈ P') ∧
    ∀ g, ∀ x ∈ N, f (ρ g x) - ρ' g (f x) ∈ P'

end AddNotions

/-! ## The adjoint-type modules `M` of the table in `family:odd-image` -/

section Adjoint

variable {K : Type*} [Field K] {n : ℕ}

/-- The Gram matrix of the polar form of `Q`. -/
def polarMat (Q : QuadraticForm K (Fin n → K)) : Matrix (Fin n) (Fin n) K :=
  fun i j => QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)

/-- The fixed points of an additive endomorphism. -/
def fixedOf {A : Type*} [AddCommGroup A] (f : A →+ A) : AddSubgroup A := (f - AddMonoidHom.id A).ker

/-- The matrix module `M` of `family:odd-image`: `End_K(V)` for `SL`; the Hermitian
(form-self-adjoint) matrices `H⁻¹ (X^σ)ᵀ H = X` for `SU`; the form-self-adjoint matrices
`B⁻¹ Xᵀ B = X` for `O` (`B` the polar Gram matrix) and `J⁻¹ Xᵀ J = X` for `Sp`. -/
noncomputable def adjM : ClForm K n → AddSubgroup (Matrix (Fin n) (Fin n) K)
  | .linear => ⊤
  | .unitary σ H => fixedOf
      { toFun := fun X => H⁻¹ * (X.map σ)ᵀ * H
        map_zero' := by simp
        map_add' := fun X Y => by simp [Matrix.map_add, Matrix.transpose_add, Matrix.mul_add,
          Matrix.add_mul] }
  | .symplectic J => fixedOf
      { toFun := fun X => J⁻¹ * Xᵀ * J
        map_zero' := by simp
        map_add' := fun X Y => by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul] }
  | .orthogonal Q => fixedOf
      { toFun := fun X => (polarMat Q)⁻¹ * Xᵀ * polarMat Q
        map_zero' := by simp
        map_add' := fun X Y => by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul] }

/-- The scalar line `K_i I ≤ M` (`K_i = K`, or the fixed field `K₀` for unitary groups). -/
noncomputable def scalM (F : ClForm K n) : AddSubgroup (Matrix (Fin n) (Fin n) K) :=
  adjM F ⊓ (Matrix.scalar (Fin n) : K →+* Matrix (Fin n) (Fin n) K).toAddMonoidHom.range

/-- The trace-zero part `M₀ = ker(tr : M → K_i)`. -/
noncomputable def adjM0 (F : ClForm K n) : AddSubgroup (Matrix (Fin n) (Fin n) K) :=
  adjM F ⊓ (Matrix.traceAddMonoidHom (Fin n) K).ker

/-- The scalars of the defining field `K_i` of `M` (all of `K`, or `K₀ = K^σ`). -/
def defField : ClForm K n → Set K
  | .unitary σ _ => {c | σ c = c}
  | _ => Set.univ

/-- `dim_{K_i} H_i` (`family:odd-image`): `n² - 2`, `n² - 2`, `n(n+1)/2 - 2`, `n(n-1)/2 - 2`. -/
def adjDimH : ClForm K n → ℕ
  | .linear => n ^ 2 - 2
  | .unitary _ _ => n ^ 2 - 2
  | .orthogonal _ => n * (n + 1) / 2 - 2
  | .symplectic _ => n * (n - 1) / 2 - 2

/-- Conjugation `X ↦ g X g⁻¹` of the derived group on matrices, over `ℤ`. -/
noncomputable def conjRep (F : ClForm K n) : Representation ℤ F.derived (Matrix (Fin n) (Fin n) K) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun X => ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        (((g⁻¹ : F.derived) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  map_one' := by ext X : 1; simp
  map_mul' g h := by ext X : 1; simp [Matrix.mul_assoc]

end Adjoint

/-! ## Cited inputs for one factor -/

section CitedFacts

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- The cited inputs of Appendix C.3 for one stable factor `F` in odd characteristic, specialized
from the axioms by `oddFactorFacts`. The elementary steps below take them as hypotheses, so that
every use of a citation is visible in the assembly proofs.

* `perfect`: the derived group is perfect ([SteinbergCoveringsII, Thm 1.1],
  `Cited.steinberg81_derived_perfect_centralExt_split`; used at `family:odd-image`);
* `twist`: products with twist exponents distinct modulo the twist period are absolutely
  irreducible ([SteinbergLectures, Thms 41, 43], `Cited.steinberg_twistProduct_absIrred`;
  `family:odd-image`);
* `eqTwist`: equal-twist products that are not linked share no nontrivial composition factor
  ([SteinbergLectures, Thms 41, 43], `Cited.steinberg_eqTwist_disjoint`; `family:odd-image`). The
  coefficient field of the simple middle factor `H` (`family:odd-image`, corrected on 2026-11-21
  to determinant-one elements) is obtained in Lean from a root element of the group
  (`P6bOddImg.simple_crit`, `P6bOddImg.rootData`), so neither `eqTwist` nor the trace
  computation is needed there;
* `adjoint`, `formAdjoint`, `square`: the nontrivial constituents of the adjoint, form-adjoint and
  square modules are absolutely irreducible ([GuralnickTiep2005, §3.2], [Lubeck01, Thm 5.1];
  `Cited.guralnickTiep05_adjoint_absIrred`, `Cited.guralnickTiep05_formAdjoint_absIrred`,
  `Cited.guralnickTiep05_square_absIrred`; `family:matrix-enveloping-algebras-injective-quotients`, `family:odd-image`). -/
structure OddFactorFacts (F : ClForm K n) : Prop where
  perfect : ⁅(⊤ : Subgroup F.derived), (⊤ : Subgroup F.derived)⁆ = ⊤
  twist : ∀ (r₁ r₂ : ℕ) (d₁ d₂ : Bool), ¬r₁ ≡ r₂ [MOD Cited.twistPeriod p F] →
    envAlg (Cited.clPairRep p F r₁ d₁ r₂ d₂) = ⊤
  eqTwist : ∀ (r : ℕ) (d₁ d₂ : Bool) (r' : ℕ) (d₁' d₂' : Bool),
    ¬Cited.eqTwistLinked p F r d₁ d₂ r' d₁' d₂' →
    ∀ (N P N' P' : Submodule K (Matrix (Fin n) (Fin n) K)),
      IsSimpleSubquot (Cited.clPairRep p F r d₁ r d₂) N P →
      Cited.IsNontrivSubquot (Cited.clPairRep p F r d₁ r d₂) N P →
      IsSimpleSubquot (Cited.clPairRep p F r' d₁' r' d₂') N' P' →
      ¬SubquotIso (Cited.clPairRep p F r d₁ r d₂) N P (Cited.clPairRep p F r' d₁' r' d₂') N' P'
  adjoint : (F = .linear ∨ ∃ σ H, F = .unitary σ H) → ∀ (r : ℕ) (d : Bool),
    Cited.IsAbsIrredSubquot (Cited.clPairRep p F r d r (!d)) Cited.traceZeroSub
      (Cited.traceZeroSub ⊓ Cited.scalarLine)
  formAdjoint : ((∃ J, F = .symplectic J) ∨ ∃ Q, F = .orthogonal Q) → ∀ (r : ℕ) (d : Bool)
    (B : Matrix (Fin n) (Fin n) K), IsUnit B.det →
    (∀ g, ((Cited.clBasicHom p F r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * B *
      ((Cited.clBasicHom p F r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = B) →
    Cited.IsAbsIrredSubquot (Cited.clPairRep p F r d r (!d))
        (LinearMap.ker (Cited.formAdjEnd B - 1) ⊓ Cited.traceZeroSub)
        (LinearMap.ker (Cited.formAdjEnd B - 1) ⊓ Cited.traceZeroSub ⊓ Cited.scalarLine) ∧
      Cited.IsAbsIrredSubquot (Cited.clPairRep p F r d r (!d))
        (LinearMap.ker (Cited.formAdjEnd B + 1)) ⊥
  square : (F = .linear ∨ ∃ σ H, F = .unitary σ H) → ∀ (r : ℕ) (d : Bool),
    Cited.IsAbsIrredSubquot (Cited.clPairRep p F r d r d)
        (LinearMap.ker (Cited.transposeEnd - 1)) ⊥ ∧
      Cited.IsAbsIrredSubquot (Cited.clPairRep p F r d r d)
        (LinearMap.ker (Cited.transposeEnd + 1)) ⊥

variable {p}

/-- The cited inputs hold for every valid stable factor in odd characteristic. -/
theorem oddFactorFacts (hp : p ≠ 2) (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) :
    OddFactorFacts p F where
  perfect := (Cited.steinberg81_derived_perfect_centralExt_split (p := p) F hV (Or.inl hS)).1
  twist r₁ r₂ d₁ d₂ h := Cited.steinberg_twistProduct_absIrred F hV hS r₁ r₂ d₁ d₂ h
  eqTwist r d₁ d₂ r' d₁' d₂' hl N P N' P' hNP hnt hNP' :=
    Cited.steinberg_eqTwist_disjoint F hV hS r d₁ d₂ r' d₁' d₂' hl N P N' P' hNP hnt hNP'
  adjoint h r d := Cited.guralnickTiep05_adjoint_absIrred F hV hS h r d
  formAdjoint h r d B hB hinv :=
    Cited.guralnickTiep05_formAdjoint_absIrred hp F hV hS h r d B hB hinv
  square h r d := Cited.guralnickTiep05_square_absIrred hp F hV hS h r d

end CitedFacts

/-! ## `family:odd-image` -/

/-- The block algebra `R_i` of `family:chain-algebra` (`family:odd-image`): `K_i`-linear
endomorphisms of `M_i` killing the scalar line and with image in `M_{i,0}`, i.e. the block
matrices `(0 b c; 0 D e; 0 0 0)` for `K_i I < M_{i,0} < M_i`. -/
def IsChainBlock {K : Type*} [Field K] {n : ℕ} (F : ClForm K n)
    (a : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ c ∈ defField F, ∀ X ∈ adjM F, a (c • X) = c • a X) ∧ (∀ X ∈ scalM F, a X = 0) ∧
    ∀ X ∈ adjM F, a X ∈ adjM0 F

/-- The chain properties of `M` for one factor (`family:odd-image`), with `div` the condition
`p ∣ n`:

1. if `div`: `K_i I < M₀ < M` with `M₀ = ker tr`, `H = M₀/K_i I` simple, both extensions nonsplit,
   and `|M₀| = |K_i I|^{dim H + 1}` with `dim H` as in the table;
2. otherwise the scalar line splits, `M = K_i I ⊕ M₀`, and `M` is semisimple. -/
def ChainProps {K : Type*} [Field K] {n : ℕ} (F : ClForm K n) (div : Prop) : Prop :=
  (div →
    scalM F < adjM0 F ∧ adjM0 F < adjM F ∧ IsSimpleAdd (conjRep F) (adjM0 F) (scalM F) ∧
    ¬SplitsAdd (conjRep F) (adjM0 F) (scalM F) ∧
    ¬(∃ X : AddSubgroup (Matrix (Fin n) (Fin n) K), IsInv (conjRep F) X ∧ X ≤ adjM F ∧
      X ⊓ adjM0 F = ⊥ ∧ X ⊔ adjM0 F = adjM F) ∧
    Nat.card (adjM0 F) = Nat.card (scalM F) ^ (adjDimH F + 1)) ∧
  (¬div → scalM F ⊓ adjM0 F = ⊥ ∧ scalM F ⊔ adjM0 F = adjM F ∧ IsSemisimpleAdd (conjRep F) (adjM F))

/-- The joint conjugation action of `D = ∏ D_i` on `⊕_i Mat(n_i, K_i)`. -/
noncomputable def jointConjRep {p t : ℕ} (Fs : Fin t → ClFactor p) :
    Representation ℤ (ClProd Fs) (∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun X i => conjRep (Fs i).form (g i) (X i)
      map_zero' := by ext i : 1; simp
      map_add' := fun X Y => by ext i : 1; simp }
  map_one' := by ext X i : 2; simp
  map_mul' g h := by ext X i : 2; simp

/-- The joint chain algebra `F_p I + ⊕_i R_i` (`family:odd-image`): an additive operator `T` on
`⊕_i M_i` is the action of an element of `Span_{F_p} ρ(D)` exactly when `T = c · id + ⊕ a_i` with
`c ∈ F_p` and `a_i ∈ R_i` (`IsChainBlock`). The scalar coordinate is shared. -/
def JointChainAlgebra {p t : ℕ} (Fs : Fin t → ClFactor p) : Prop :=
  ∀ T : (∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) →+
      (∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K),
    (∃ A ∈ envFp (jointConjRep Fs), ∀ X, (∀ i, X i ∈ adjM (Fs i).form) → A X = T X) ↔
      ∃ (c : ℤ) (a : ∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K →+
          Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K),
        (∀ i, IsChainBlock (Fs i).form (a i)) ∧
        ∀ X, (∀ i, X i ∈ adjM (Fs i).form) → T X = c • X + fun i => a i (X i)

/-- The second alternative of `IsBasicRep`: `ρ` is a natural, dual or Frobenius-twisted module of
the factor `i`, restricted along `e : L → K_i` and written in an `L`-basis. -/
def IsBasicOf {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) (i : Fin t) {L : Type} [Field L]
    {a : ℕ} (ρ : ClProd Fs →* GL (Fin a) L) : Prop :=
  ∃ (e : L →+* (Fs i).K) (r : ℕ) (dual : Bool),
    letI : Module L (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
    ∃ b : Module.Basis (Fin a) L (Fin (Fs i).n → (Fs i).K), ∀ (g : ClProd Fs) (c : Fin a → L),
      ∑ k, ((ρ g : Matrix (Fin a) (Fin a) L).mulVec c) k • b k =
        ((twistDualHom p (Fs i).n r dual (ClProd.nat Fs i g) : GL (Fin (Fs i).n) (Fs i).K) :
          Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K).mulVec (∑ k, c k • b k)

theorem isBasicRep_iff {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) {L : Type} [Field L]
    {a : ℕ} (ρ : ClProd Fs →* GL (Fin a) L) :
    IsBasicRep Fs ρ ↔ (∀ g, ρ g = 1) ∨ ∃ i, IsBasicOf Fs i ρ := Iff.rfl

/-- Clause (2) of `family:odd-image` for the factor `i` (`family:odd-image`, "the only
nonsemisimple same-factor components ... are the following modules `M`"): every same-factor tensor
product `X ⊗ Y` of two basic modules (in its tensor basis `Mat(a × b, L)`, `A ↦ ρ_X A ρ_Yᵀ`) is
the direct sum of a semisimple submodule `S` and independent submodules `R_1, …, R_k`, each
isomorphic (over `F_p`) to the matrix module `M` of the factor, and `k = 0` unless `p ∣ n`.

Several copies are needed for `SU_n(K/K₀)`: over `F_p`, `V ⊗_K V^* = End_K(V)` is the sum of the
Hermitian matrices `M` and of `θ M` (`θ^σ = -θ`), both isomorphic to `M`. -/
def SameFactorDecomp {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) (i : Fin t) : Prop :=
  ∀ (L : Type) [Field L] [Fintype L] (a b : ℕ) (ρX : ClProd Fs →* GL (Fin a) L)
    (ρY : ClProd Fs →* GL (Fin b) L), IsBasicRep Fs ρX → IsBasicRep Fs ρY →
    -- both basic modules belong to the factor `i` (or are trivial)
    (∀ g : ClProd Fs, g i = 1 → ρX g = 1 ∧ ρY g = 1) →
    let ρ := twoSidedRep (s := 1) (L := fun _ => L) (a := fun _ => a) (b := fun _ => b)
      (fun _ => ρX) (fun _ => ρY)
    ∃ (S : AddSubgroup (Fin 1 → Matrix (Fin a) (Fin b) L)) (k : ℕ)
      (R : Fin k → AddSubgroup (Fin 1 → Matrix (Fin a) (Fin b) L)),
      IsInv ρ S ∧ (∀ j, IsInv ρ (R j)) ∧ iSupIndep R ∧
      S ⊓ (⨆ j, R j) = ⊥ ∧ S ⊔ (⨆ j, R j) = ⊤ ∧ IsSemisimpleAdd ρ S ∧ (0 < k → p ∣ (Fs i).n) ∧
      ∀ j, ∃ f : (Fin 1 → Matrix (Fin a) (Fin b) L) →+
          Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K,
        (∀ x ∈ R j, f x = 0 → x = 0) ∧ (R j).map f = adjM (Fs i).form ∧
        ∀ (g : ClProd Fs), ∀ x ∈ R j, f (ρ g x) = conjRep (Fs i).form (g i) (f x)

/-- The augmentation ideal `Span_{F_p}{ρ(g) - 1 : g ∈ D}` of the conjugation action of one
factor on `Mat(n, K)`. -/
noncomputable def conjAugIdeal {K : Type*} [Field K] {n : ℕ} (F : ClForm K n) :
    AddSubgroup (Module.End ℤ (Matrix (Fin n) (Fin n) K)) :=
  AddSubgroup.closure (Set.range fun g => conjRep F g - 1)

/-- The single-chain algebra of `family:odd-image`: on `M`, the restrictions of the augmentation
ideal are exactly the blocks `R` of equation `family:chain-algebra` (`IsChainBlock`), so that the
prime-field enveloping algebra on `M` is `F_p I + R`. -/
def SingleChainAlgebra {K : Type*} [Field K] {n : ℕ} (F : ClForm K n) : Prop :=
  ∀ a : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K,
    (∃ A ∈ conjAugIdeal F, ∀ X ∈ adjM F, A X = a X) ↔ IsChainBlock F a

section ChainBlocks

variable {K : Type*} [Field K] {n : ℕ}

theorem mem_fixedOf {A : Type*} [AddCommGroup A] (f : A →+ A) (x : A) :
    x ∈ fixedOf f ↔ f x = x := by
  simp [fixedOf, sub_eq_zero]

/-- Conjugation by an isometry of `B` (`(g^σ)ᵀ B g = B`) preserves the `B`-self-adjoint matrices
`B⁻¹ (X^σ)ᵀ B = X`. -/
theorem formAdj_conj (σ : K →+* K) (B : Matrix (Fin n) (Fin n) K) (hB : IsUnit B.det)
    (g : GL (Fin n) K) (hg : ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * B * g = B)
    (X : Matrix (Fin n) (Fin n) K) (hX : B⁻¹ * (X.map σ)ᵀ * B = X) :
    B⁻¹ * (((g : Matrix (Fin n) (Fin n) K) * X *
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).map σ)ᵀ * B =
      (g : Matrix (Fin n) (Fin n) K) * X * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  set G : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) K)
  set Gi : Matrix (Fin n) (Fin n) K := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hGGi : G * Gi = 1 := by simp [G, Gi]
  have h1 : (G.map σ)ᵀ * B = B * Gi := by
    calc (G.map σ)ᵀ * B = (G.map σ)ᵀ * B * (G * Gi) := by rw [hGGi, Matrix.mul_one]
      _ = B * Gi := by rw [← Matrix.mul_assoc, hg]
  have hmap : (Gi.map σ)ᵀ * (G.map σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, hGGi, Matrix.map_one _ σ.map_zero σ.map_one,
      Matrix.transpose_one]
  have h2 : (Gi.map σ)ᵀ * B = B * G := by
    calc (Gi.map σ)ᵀ * B = (Gi.map σ)ᵀ * ((G.map σ)ᵀ * B * G) := by rw [hg]
      _ = ((Gi.map σ)ᵀ * (G.map σ)ᵀ) * B * G := by simp only [Matrix.mul_assoc]
      _ = B * G := by rw [hmap, Matrix.one_mul]
  have e1 : ((G * X * Gi).map σ)ᵀ * B = (Gi.map σ)ᵀ * (B * B⁻¹) * (X.map σ)ᵀ * B * Gi := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    rw [h1]
  calc B⁻¹ * ((G * X * Gi).map σ)ᵀ * B
      = (B⁻¹ * ((Gi.map σ)ᵀ * B)) * (B⁻¹ * (X.map σ)ᵀ * B) * Gi := by
        rw [Matrix.mul_assoc B⁻¹, e1]
        simp only [Matrix.mul_assoc]
    _ = G * X * Gi := by
        rw [h2, hX, ← Matrix.mul_assoc B⁻¹ B G, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]

theorem polarMat_eq (Q : QuadraticForm K (Fin n → K)) :
    polarMat Q = LinearMap.toMatrix₂' K (QuadraticMap.polarBilin Q) := by
  ext i j; simp [polarMat]

/-- The polar Gram matrix of a nondegenerate quadratic form is invertible. -/
theorem isUnit_polarMat_det (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) : IsUnit (polarMat Q).det := by
  rw [polarMat_eq, isUnit_iff_ne_zero]
  exact Matrix.nondegenerate_iff_det_ne_zero.1
    ((LinearMap.nondegenerate_toMatrix₂'_iff (R := K) (B := QuadraticMap.polarBilin Q)).2 hV)

/-- An isometry of `Q` preserves the polar Gram matrix: `gᵀ B g = B`. -/
theorem polarMat_isometry (Q : QuadraticForm K (Fin n → K)) (g : GL (Fin n) K) (hg : g ∈ oG Q) :
    ((g : Matrix (Fin n) (Fin n) K))ᵀ * polarMat Q * g = polarMat Q := by
  have hinv : (QuadraticMap.polarBilin Q).compl₁₂ (Matrix.toLin' (g : Matrix (Fin n) (Fin n) K))
      (Matrix.toLin' (g : Matrix (Fin n) (Fin n) K)) = QuadraticMap.polarBilin Q := by
    refine LinearMap.ext₂ fun u v => ?_
    have hg' : ∀ v, Q ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) = Q v := hg
    rw [LinearMap.compl₁₂_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      QuadraticMap.polar, ← Matrix.mulVec_add, hg', hg', hg']
  rw [polarMat_eq]
  conv_rhs => rw [← hinv]
  rw [LinearMap.toMatrix₂'_compl₁₂, LinearMap.toMatrix'_toLin']

/-- Conjugation by the derived group preserves the matrix module `M`. -/
theorem conjRep_mem_adjM (F : ClForm K n) (hV : F.Valid) (g : F.derived)
    {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ adjM F) : conjRep F g X ∈ adjM F := by
  cases F with
  | linear => exact AddSubgroup.mem_top _
  | unitary σ H =>
    rw [adjM, mem_fixedOf] at hX ⊢
    exact formAdj_conj (σ : K →+* K) H hV.2.2.2 g g.2.1 X hX
  | symplectic J =>
    rw [adjM, mem_fixedOf] at hX ⊢
    have hg : (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J *
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = J := g.2
    exact formAdj_conj (RingHom.id K) J hV.2.2 g hg X hX
  | orthogonal Q =>
    rw [adjM, mem_fixedOf] at hX ⊢
    have hg : (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ *
        polarMat Q * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = polarMat Q := by
      simpa using polarMat_isometry Q g (ClForm.derived_le_full _ g.2)
    exact formAdj_conj (RingHom.id K) (polarMat Q) (isUnit_polarMat_det Q hV) g hg X hX

/-- The matrix module `M` is a vector space over its defining field. -/
theorem smul_mem_adjM (F : ClForm K n) {c : K} (hc : c ∈ defField F)
    {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ adjM F) : c • X ∈ adjM F := by
  cases F with
  | linear => exact AddSubgroup.mem_top _
  | unitary σ H =>
    rw [adjM, mem_fixedOf] at hX ⊢
    have hc' : σ c = c := hc
    have e : (c • X).map σ = c • X.map σ := by
      ext i j; simp [hc']
    change H⁻¹ * ((c • X).map σ)ᵀ * H = c • X
    rw [e, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (c • ·) hX
  | symplectic J =>
    rw [adjM, mem_fixedOf] at hX ⊢
    change J⁻¹ * (c • X)ᵀ * J = c • X
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (c • ·) hX
  | orthogonal Q =>
    rw [adjM, mem_fixedOf] at hX ⊢
    change (polarMat Q)⁻¹ * (c • X)ᵀ * polarMat Q = c • X
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (c • ·) hX

/-- **The inclusion half of the single-chain algebra** (`family:odd-image`): every element of the
augmentation ideal acts on `M` by a block of `R` (`IsChainBlock`): `ρ(g) - 1` is linear, kills the
scalars, preserves `M` and has trace-zero image. Proved. -/
theorem augIdeal_isChainBlock (F : ClForm K n) (hV : F.Valid)
    {A : Module.End ℤ (Matrix (Fin n) (Fin n) K)} (hA : A ∈ conjAugIdeal F) :
    IsChainBlock F A.toAddMonoidHom := by
  induction hA using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    set G : Matrix (Fin n) (Fin n) K := ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    set Gi : Matrix (Fin n) (Fin n) K := (((g⁻¹ : F.derived) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K)
    have hc : ∀ X, conjRep F g X = G * X * Gi := fun X => rfl
    have hGiG : Gi * G = 1 := by
      simp [G, Gi]
    refine ⟨fun c _ X _ => ?_, fun X hX => ?_, fun X hX => ?_⟩
    · change conjRep F g (c • X) - c • X = c • (conjRep F g X - X)
      rw [hc, hc, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    · obtain ⟨-, c, rfl⟩ := hX
      change conjRep F g (Matrix.scalar (Fin n) c) - Matrix.scalar (Fin n) c = 0
      rw [hc, ← (Matrix.scalar_commute c (fun r => Commute.all c r) G).eq, Matrix.mul_assoc,
        show G * Gi = 1 by simp [G, Gi], Matrix.mul_one, sub_self]
    · refine ⟨(adjM F).sub_mem (conjRep_mem_adjM F hV g hX) hX, ?_⟩
      change Matrix.trace (conjRep F g X - X) = 0
      rw [Matrix.trace_sub, hc, Matrix.trace_mul_cycle, hGiG, Matrix.one_mul, sub_self]
  | zero => exact ⟨fun c _ X _ => by simp, fun X _ => by simp, fun X _ => by simp [zero_mem]⟩
  | add x y _ _ hx hy =>
    refine ⟨fun c hc X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩
    · change x (c • X) + y (c • X) = c • (x X + y X)
      rw [smul_add]
      exact congrArg₂ (· + ·) (hx.1 c hc X hX) (hy.1 c hc X hX)
    · change x X + y X = 0
      rw [show x X = 0 from hx.2.1 X hX, show y X = 0 from hy.2.1 X hX, add_zero]
    · exact add_mem (hx.2.2 X hX) (hy.2.2 X hX)
  | neg x _ hx =>
    refine ⟨fun c hc X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩
    · change -x (c • X) = c • -x X
      rw [smul_neg]
      exact congrArg Neg.neg (hx.1 c hc X hX)
    · change -x X = 0
      rw [show x X = 0 from hx.2.1 X hX, neg_zero]
    · exact neg_mem (hx.2.2 X hX)

/-- `IsChainBlock` depends only on the values on `M`. -/
theorem isChainBlock_congr (F : ClForm K n) {a a' : Matrix (Fin n) (Fin n) K →+
    Matrix (Fin n) (Fin n) K} (h : ∀ X ∈ adjM F, a X = a' X) (ha : IsChainBlock F a) :
    IsChainBlock F a' := by
  refine ⟨fun c hc X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩
  · rw [← h _ (smul_mem_adjM F hc hX), ← h X hX, ha.1 c hc X hX]
  · rw [← h X (inf_le_left (a := adjM F) hX), ha.2.1 X hX]
  · rw [← h X hX]; exact ha.2.2 X hX

end ChainBlocks

section ChainSplit

variable {K : Type*} [Field K] {n : ℕ}

theorem scalar_transpose' (c : K) : (Matrix.scalar (Fin n) c)ᵀ = Matrix.scalar (Fin n) c := by
  simp [Matrix.scalar_apply]

/-- Scalar matrices are fixed by conjugation. -/
theorem conjRep_scalar (F : ClForm K n) (g : F.derived) (c : K) :
    conjRep F g (Matrix.scalar (Fin n) c) = Matrix.scalar (Fin n) c := by
  change ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Matrix.scalar (Fin n) c *
    (((g⁻¹ : F.derived) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) c
  rw [← (Matrix.scalar_commute c (fun r => Commute.all c r) _).eq, Matrix.mul_assoc]
  simp

/-- The scalar line is fixed pointwise. -/
theorem scalM_le_fixedSub (F : ClForm K n) : scalM F ≤ fixedSub (conjRep F) := by
  rintro _ ⟨-, c, rfl⟩ g
  exact conjRep_scalar F g c

/-- The scalars of the defining field lie in `M`. -/
theorem scalar_mem_adjM (F : ClForm K n) (hV : F.Valid) {c : K} (hc : c ∈ defField F) :
    Matrix.scalar (Fin n) c ∈ adjM F := by
  cases F with
  | linear => exact AddSubgroup.mem_top _
  | unitary σ H =>
    rw [adjM, mem_fixedOf]
    have hc' : σ c = c := hc
    change H⁻¹ * ((Matrix.scalar (Fin n) c).map σ)ᵀ * H = Matrix.scalar (Fin n) c
    have e : (Matrix.scalar (Fin n) c).map σ = Matrix.scalar (Fin n) c := by
      ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h, hc']
    rw [e, scalar_transpose', Matrix.mul_assoc,
      (Matrix.scalar_commute c (fun r => Commute.all c r) H).eq, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hV.2.2.2, Matrix.one_mul]
  | symplectic J =>
    rw [adjM, mem_fixedOf]
    change J⁻¹ * (Matrix.scalar (Fin n) c)ᵀ * J = Matrix.scalar (Fin n) c
    rw [scalar_transpose', Matrix.mul_assoc,
      (Matrix.scalar_commute c (fun r => Commute.all c r) J).eq, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hV.2.2, Matrix.one_mul]
  | orthogonal Q =>
    rw [adjM, mem_fixedOf]
    change (polarMat Q)⁻¹ * (Matrix.scalar (Fin n) c)ᵀ * polarMat Q = Matrix.scalar (Fin n) c
    rw [scalar_transpose', Matrix.mul_assoc,
      (Matrix.scalar_commute c (fun r => Commute.all c r) (polarMat Q)).eq, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_polarMat_det Q hV), Matrix.one_mul]

/-- The trace of an element of `M` lies in the defining field. -/
theorem trace_mem_defField (F : ClForm K n) (hV : F.Valid) {X : Matrix (Fin n) (Fin n) K}
    (hX : X ∈ adjM F) : Matrix.trace X ∈ defField F := by
  cases F with
  | unitary σ H =>
    rw [adjM, mem_fixedOf] at hX
    change H⁻¹ * (X.map σ)ᵀ * H = X at hX
    change σ (Matrix.trace X) = Matrix.trace X
    conv_rhs => rw [← hX]
    rw [Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hV.2.2.2, Matrix.one_mul,
      Matrix.trace_transpose]
    exact AddMonoidHom.map_trace (σ : K →+ K) X
  | linear => trivial
  | symplectic J => trivial
  | orthogonal Q => trivial

/-- **The split case of the chain** (`family:odd-image`: "When `p ∤ n`, trace splits the
scalar line"): `M = K_i I ⊕ M₀`. Proved. -/
theorem chain_split {p : ℕ} [CharP K p] (F : ClForm K n) (hV : F.Valid) (hd : ¬p ∣ n) :
    scalM F ⊓ adjM0 F = ⊥ ∧ scalM F ⊔ adjM0 F = adjM F := by
  have hn : (n : K) ≠ 0 := fun h => hd ((CharP.cast_eq_zero_iff K p n).1 h)
  have htr : ∀ c : K, Matrix.trace (Matrix.scalar (Fin n) c) = n * c := fun c => by
    simp [Matrix.scalar_apply, Matrix.trace_diagonal]
  constructor
  · rw [eq_bot_iff]
    rintro X ⟨⟨-, c, rfl⟩, -, hX⟩
    have h0 : Matrix.trace (Matrix.scalar (Fin n) c) = 0 := hX
    rw [htr, mul_eq_zero] at h0
    rw [AddSubgroup.mem_bot]
    rcases h0 with h0 | h0
    · exact absurd h0 hn
    · simp [h0]
  · refine le_antisymm (sup_le inf_le_left inf_le_left) fun X hX => ?_
    set c : K := Matrix.trace X / n
    have hc : c ∈ defField F := by
      cases F with
      | unitary σ H =>
        have h := trace_mem_defField _ hV hX
        change σ (Matrix.trace X) = Matrix.trace X at h
        change σ (Matrix.trace X / n) = Matrix.trace X / n
        rw [map_div₀, h, map_natCast]
      | linear => trivial
      | symplectic J => trivial
      | orthogonal Q => trivial
    have hsc : Matrix.scalar (Fin n) c ∈ scalM F := ⟨scalar_mem_adjM F hV hc, c, rfl⟩
    have h0 : X - Matrix.scalar (Fin n) c ∈ adjM0 F := by
      refine ⟨(adjM F).sub_mem hX (scalar_mem_adjM F hV hc), ?_⟩
      change Matrix.trace (X - Matrix.scalar (Fin n) c) = 0
      rw [Matrix.trace_sub, htr, mul_div_cancel₀ _ hn, sub_self]
    have := AddSubgroup.add_mem_sup hsc h0
    rwa [add_sub_cancel] at this

end ChainSplit

/-! ## Root elements, simplicity and the chain (P6, helpers in namespace `P6bOddImg`)

The coefficient-field step of `family:odd-image` is done with a root element `1 + s N` of the
group instead of the trace computation: the combination `ρ(1 + (a+b) N) - ρ(1 + a N) -
ρ(1 + b N) + ρ(1)` is `-2ab (X ↦ N X N)`, so every scalar multiple of `X ↦ N X N` over the
defining field is in the prime-field enveloping algebra, and `P6bOddImg.simple_crit` gives the
simplicity of `H` over `F_p` from its absolute irreducibility. -/

namespace P6bOddImg

section ChainSimple

variable {K : Type} [Field K] {n : ℕ}

theorem conjRep_apply' (F : ClForm K n) (g : F.derived) (X : Matrix (Fin n) (Fin n) K) :
    conjRep F g X = ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      (((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := rfl

theorem conjRep_smul (F : ClForm K n) (g : F.derived) (c : K) (X : Matrix (Fin n) (Fin n) K) :
    conjRep F g (c • X) = c • conjRep F g X := by
  rw [conjRep_apply', conjRep_apply', Matrix.mul_smul, Matrix.smul_mul]

theorem trace_conjRep (F : ClForm K n) (g : F.derived) (X : Matrix (Fin n) (Fin n) K) :
    trace (conjRep F g X) = trace X := by
  rw [conjRep_apply', Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul]

theorem mem_adjM0 (F : ClForm K n) {X : Matrix (Fin n) (Fin n) K} :
    X ∈ adjM0 F ↔ X ∈ adjM F ∧ trace X = 0 := Iff.rfl

theorem mem_scalM (F : ClForm K n) {X : Matrix (Fin n) (Fin n) K} :
    X ∈ scalM F ↔ X ∈ adjM F ∧ ∃ c, Matrix.scalar (Fin n) c = X := Iff.rfl

theorem isInv_adjM (F : ClForm K n) (hV : F.Valid) : IsInv (conjRep F) (adjM F) :=
  fun g _ hX => conjRep_mem_adjM F hV g hX

theorem isInv_adjM0 (F : ClForm K n) (hV : F.Valid) : IsInv (conjRep F) (adjM0 F) :=
  fun g _ hX => ⟨conjRep_mem_adjM F hV g hX.1, by
    change trace (conjRep F g _) = 0; rw [trace_conjRep]; exact hX.2⟩

theorem isInv_scalM (F : ClForm K n) : IsInv (conjRep F) (scalM F) := fun g X hX => by
  rw [scalM_le_fixedSub F hX g]; exact hX

theorem one_mem_defField (F : ClForm K n) : (1 : K) ∈ defField F := by
  cases F <;> simp [defField]

theorem mul_mem_defField (F : ClForm K n) {a b : K} (ha : a ∈ defField F) (hb : b ∈ defField F) :
    a * b ∈ defField F := by
  cases F with
  | unitary σ H =>
    change σ (a * b) = a * b
    rw [map_mul, show σ a = a from ha, show σ b = b from hb]
  | _ => trivial

/-- A nontrivial involution of a field negates some nonzero element. -/
theorem exists_skew_of_ne (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K) (hσσ : ∀ x, σ (σ x) = x) :
    ∃ θ : K, θ ≠ 0 ∧ σ θ = -θ := by
  have hs : ∃ c, (σ : K →+* K) c ≠ c := by
    by_contra h
    push Not at h
    exact hσ (RingEquiv.ext h)
  exact GroupIso.MatrixGroup.LCCent.exists_skew hσσ hs

/-- **Root data of a factor** (`family:odd-image`): a square-zero matrix `N` such that every
multiple `c • (X ↦ N X N)`, `c` in the defining field, is a combination
`ρ(g₁) - ρ(g₂) - ρ(g₃) + ρ(1)` of the conjugation action, and an element `v ∈ M₀` with
`tr(v N v N) ≠ 0`. From the root elements of `P6bOddImg.sl_root`, `su_root`, `sp_root`,
`omega_root` and the four-term identity `P6bOddImg.root_four`. -/
theorem rootData (h2 : (2 : K) ≠ 0) (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) :
    ∃ Nm : Matrix (Fin n) (Fin n) K, Nm * Nm = 0 ∧
      (∀ c ∈ defField F, ∃ g₁ g₂ g₃ : F.derived, ∀ X,
        conjRep F g₁ X - conjRep F g₂ X - conjRep F g₃ X + X = c • (Nm * X * Nm)) ∧
      ∃ v ∈ adjM0 F, trace (v * (Nm * v * Nm)) ≠ 0 := by
  obtain ⟨hn, hW⟩ := hS
  have hc2 : ∀ c : K, -(2 * (-c / 2) * 1) = c := fun c => by field_simp
  cases F with
  | linear =>
    obtain ⟨Nm, hN, hmem, X, hX0, hXt⟩ := P6bOddImg.sl_root (K := K) (n := n) (by omega)
    refine ⟨Nm, hN, fun c _ => ?_, X, ⟨AddSubgroup.mem_top _, hX0⟩, hXt⟩
    obtain ⟨g₁, g₂, g₃, h⟩ := P6bOddImg.root_four (slG K n) Nm hN Set.univ (fun s _ => hmem s)
      (a := -c / 2) (b := 1) trivial trivial trivial
    refine ⟨g₁, g₂, g₃, fun X => ?_⟩
    have := h X
    rw [hc2] at this
    exact this
  | unitary σ H =>
    obtain ⟨Nm, hN, hmem, X, hXa, hX0, hXt⟩ := P6bOddImg.su_root σ h2 H hV hW
    have hXm : X ∈ adjM (.unitary σ H) := by rw [adjM, mem_fixedOf]; exact hXa
    refine ⟨Nm, hN, fun c hc => ?_, X, ⟨hXm, hX0⟩, hXt⟩
    · obtain ⟨θ, hθ, hσθ⟩ := exists_skew_of_ne σ hV.1 hV.2.1
      have hc' : σ c = c := hc
      have h2' : σ 2 = 2 := map_ofNat σ 2
      obtain ⟨g₁, g₂, g₃, h⟩ := P6bOddImg.root_four (suG σ H) Nm hN {s | σ s = -s} hmem
        (a := -c / (2 * θ)) (b := θ) (by
          change σ (-c / (2 * θ)) = -(-c / (2 * θ))
          rw [map_div₀, map_neg, map_mul, hc', h2', hσθ]
          field_simp) hσθ (by
          change σ (-c / (2 * θ) + θ) = -(-c / (2 * θ) + θ)
          rw [map_add, map_div₀, map_neg, map_mul, hc', h2', hσθ]
          field_simp
          ring)
      refine ⟨g₁, g₂, g₃, fun X => ?_⟩
      have := h X
      rw [show -(2 * (-c / (2 * θ)) * θ) = c by field_simp] at this
      exact this
  | symplectic J =>
    obtain ⟨Nm, hN, hmem, X, hXa, hX0, hXt⟩ := P6bOddImg.sp_root h2 J hV hW
    have hXm : X ∈ adjM (.symplectic J) := by rw [adjM, mem_fixedOf]; exact hXa
    refine ⟨Nm, hN, fun c _ => ?_, X, ⟨hXm, hX0⟩, hXt⟩
    · obtain ⟨g₁, g₂, g₃, h⟩ := P6bOddImg.root_four (spG J) Nm hN Set.univ (fun s _ => hmem s)
        (a := -c / 2) (b := 1) trivial trivial trivial
      refine ⟨g₁, g₂, g₃, fun X => ?_⟩
      have := h X
      rw [hc2] at this
      exact this
  | orthogonal Q =>
    obtain ⟨Nm, hN, hmem, X, hXa, hX0, hXt⟩ := P6bOddImg.omega_root h2 Q hV hW
    have hXm : X ∈ adjM (.orthogonal Q) := by rw [adjM, mem_fixedOf]; exact hXa
    refine ⟨Nm, hN, fun c _ => ?_, X, ⟨hXm, hX0⟩, hXt⟩
    · obtain ⟨g₁, g₂, g₃, h⟩ := P6bOddImg.root_four (omegaG Q) Nm hN Set.univ
        (fun s _ => hmem s) (a := -c / 2) (b := 1) trivial trivial trivial
      refine ⟨g₁, g₂, g₃, fun X => ?_⟩
      have := h X
      rw [hc2] at this
      exact this

theorem clPairRep_zero {p : ℕ} [Fact p.Prime] [CharP K p] (F : ClForm K n) (g : F.derived)
    (X : Matrix (Fin n) (Fin n) K) : Cited.clPairRep p F 0 false 0 true g X = conjRep F g X := by
  simp [Cited.clPairRep, Cited.clBasicHom, twistDualHom, twistHom, dualHom, conjRep_apply']

theorem mem_traceZeroSub {X : Matrix (Fin n) (Fin n) K} :
    X ∈ (Cited.traceZeroSub : Submodule K (Matrix (Fin n) (Fin n) K)) ↔ trace X = 0 := by
  simp [Cited.traceZeroSub]

theorem mem_scalarLine {X : Matrix (Fin n) (Fin n) K} :
    X ∈ (Cited.scalarLine : Submodule K (Matrix (Fin n) (Fin n) K)) ↔
      ∃ c, Matrix.scalar (Fin n) c = X := by
  rw [Cited.scalarLine, Submodule.mem_span_singleton]
  simp [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

theorem mem_formAdjKer {B X : Matrix (Fin n) (Fin n) K} :
    X ∈ LinearMap.ker (Cited.formAdjEnd B - 1) ↔ B⁻¹ * Xᵀ * B = X := by
  simp [Cited.formAdjEnd, sub_eq_zero]

/-- Conjugation by an isometry of `B` commutes with the form adjoint `X ↦ B⁻¹ (X^σ)ᵀ B`. -/
theorem formAdj_conj_eq (σ : K →+* K) (B : Matrix (Fin n) (Fin n) K) (hB : IsUnit B.det)
    (g : GL (Fin n) K) (hg : ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * B * g = B)
    (X : Matrix (Fin n) (Fin n) K) :
    B⁻¹ * (((g : Matrix (Fin n) (Fin n) K) * X *
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).map σ)ᵀ * B =
      (g : Matrix (Fin n) (Fin n) K) * (B⁻¹ * (X.map σ)ᵀ * B) *
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  set G : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) K)
  set Gi : Matrix (Fin n) (Fin n) K := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hGGi : G * Gi = 1 := by simp [G, Gi]
  have h1 : (G.map σ)ᵀ * B = B * Gi := by
    calc (G.map σ)ᵀ * B = (G.map σ)ᵀ * B * (G * Gi) := by rw [hGGi, Matrix.mul_one]
      _ = B * Gi := by rw [← Matrix.mul_assoc, hg]
  have hmap : (Gi.map σ)ᵀ * (G.map σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, hGGi, Matrix.map_one _ σ.map_zero σ.map_one,
      Matrix.transpose_one]
  have h2 : (Gi.map σ)ᵀ * B = B * G := by
    calc (Gi.map σ)ᵀ * B = (Gi.map σ)ᵀ * ((G.map σ)ᵀ * B * G) := by rw [hg]
      _ = ((Gi.map σ)ᵀ * (G.map σ)ᵀ) * B * G := by simp only [Matrix.mul_assoc]
      _ = B * G := by rw [hmap, Matrix.one_mul]
  have h3 : B⁻¹ * (Gi.map σ)ᵀ = G * B⁻¹ := by
    calc B⁻¹ * (Gi.map σ)ᵀ = B⁻¹ * ((Gi.map σ)ᵀ * B) * B⁻¹ := by
          rw [Matrix.mul_assoc (B⁻¹), Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB,
            Matrix.mul_one]
      _ = G * B⁻¹ := by
          rw [h2, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_mul, Matrix.transpose_mul]
  calc B⁻¹ * ((Gi.map σ)ᵀ * ((X.map σ)ᵀ * (G.map σ)ᵀ)) * B
      = (B⁻¹ * (Gi.map σ)ᵀ) * (X.map σ)ᵀ * ((G.map σ)ᵀ * B) := by simp only [Matrix.mul_assoc]
    _ = G * (B⁻¹ * (X.map σ)ᵀ * B) * Gi := by rw [h3, h1]; simp only [Matrix.mul_assoc]

/-- Transitivity on `M₀/(M₀ ∩ K_i I)` when the defining field is `K` and the cited module
`Nk/Pk` is `M₀/(M₀ ∩ K I)`. -/
theorem trans_of_iff {p : ℕ} [Fact p.Prime] [CharP K p] (F : ClForm K n)
    {Nk Pk : Submodule K (Matrix (Fin n) (Fin n) K)}
    (h : Cited.IsAbsIrredSubquot (Cited.clPairRep p F 0 false 0 true) Nk Pk)
    (hN : ∀ X, X ∈ Nk ↔ X ∈ adjM0 F) (hP : ∀ X, X ∈ Pk ↔ X ∈ adjM0 F ⊓ scalM F)
    (hK : ∀ c, c ∈ defField F) {x y : Matrix (Fin n) (Fin n) K} (hx : x ∈ adjM0 F)
    (hxP : x ∉ adjM0 F ⊓ scalM F) (hy : y ∈ adjM0 F) :
    ∃ c : F.derived →₀ K, (∀ g, c g ∈ defField F) ∧
      (c.sum fun g a => a • conjRep F g x) - y ∈ adjM0 F ⊓ scalM F := by
  obtain ⟨c, hc⟩ := P6bOddImg.trans_of_absIrred _ h ((hN x).2 hx) (fun h' => hxP ((hP x).1 h'))
    ((hN y).2 hy)
  refine ⟨c, fun g => hK _, (hP _).1 ?_⟩
  simpa only [clPairRep_zero] using hc

/-- **Transitivity on `H`** (from the absolute irreducibility of `H`, `hf.adjoint`,
`hf.formAdjoint`; for `SU` by descent to the Hermitian matrices, `P6bOddImg.trans_descent`):
the span of the conjugation action with coefficients in the defining field moves every
`x ∈ M₀ \ K_i I` to every `y ∈ M₀` modulo `K_i I`. -/
theorem adjM0_trans {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (h2 : (2 : K) ≠ 0)
    (F : ClForm K n) (hV : F.Valid) (hf : OddFactorFacts p F)
    {x y : Matrix (Fin n) (Fin n) K} (hx : x ∈ adjM0 F) (hxP : x ∉ adjM0 F ⊓ scalM F)
    (hy : y ∈ adjM0 F) :
    ∃ c : F.derived →₀ K, (∀ g, c g ∈ defField F) ∧
      (c.sum fun g a => a • conjRep F g x) - y ∈ adjM0 F ⊓ scalM F := by
  cases F with
  | linear =>
    refine trans_of_iff _ (hf.adjoint (Or.inl rfl) 0 false) (fun X => ?_) (fun X => ?_)
      (fun _ => trivial) hx hxP hy
    · rw [mem_traceZeroSub, mem_adjM0]
      exact ⟨fun h => ⟨AddSubgroup.mem_top _, h⟩, fun h => h.2⟩
    · rw [Submodule.mem_inf, mem_traceZeroSub, mem_scalarLine]
      exact ⟨fun h => ⟨⟨AddSubgroup.mem_top _, h.1⟩, AddSubgroup.mem_top _, h.2⟩,
        fun h => ⟨h.1.2, h.2.2⟩⟩
  | symplectic J =>
    have hinv : ∀ g, ((Cited.clBasicHom p (.symplectic J) 0 false g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)ᵀ * J *
        ((Cited.clBasicHom p (.symplectic J) 0 false g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = J := fun g => by
      have hg : (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J *
          ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = J := g.2
      simpa [Cited.clBasicHom, twistDualHom, twistHom] using hg
    refine trans_of_iff _ (hf.formAdjoint (Or.inl ⟨J, rfl⟩) 0 false J hV.2.2 hinv).1
      (fun X => ?_) (fun X => ?_) (fun _ => trivial) hx hxP hy
    · rw [Submodule.mem_inf, mem_formAdjKer, mem_traceZeroSub, mem_adjM0, adjM, mem_fixedOf]
      rfl
    · rw [Submodule.mem_inf, Submodule.mem_inf, mem_formAdjKer, mem_traceZeroSub,
        mem_scalarLine, AddSubgroup.mem_inf, mem_adjM0, mem_scalM, adjM, mem_fixedOf]
      exact ⟨fun h => ⟨⟨h.1.1, h.1.2⟩, h.1.1, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2⟩, h.2.2⟩⟩
  | orthogonal Q =>
    have hinv : ∀ g, ((Cited.clBasicHom p (.orthogonal Q) 0 false g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)ᵀ * polarMat Q *
        ((Cited.clBasicHom p (.orthogonal Q) 0 false g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = polarMat Q := fun g => by
      have hg := polarMat_isometry Q g (ClForm.derived_le_full _ g.2)
      simpa [Cited.clBasicHom, twistDualHom, twistHom] using hg
    refine trans_of_iff _ (hf.formAdjoint (Or.inr ⟨Q, rfl⟩) 0 false (polarMat Q)
      (isUnit_polarMat_det Q hV) hinv).1 (fun X => ?_) (fun X => ?_) (fun _ => trivial) hx hxP hy
    · rw [Submodule.mem_inf, mem_formAdjKer, mem_traceZeroSub, mem_adjM0, adjM, mem_fixedOf]
      rfl
    · rw [Submodule.mem_inf, Submodule.mem_inf, mem_formAdjKer, mem_traceZeroSub,
        mem_scalarLine, AddSubgroup.mem_inf, mem_adjM0, mem_scalM, adjM, mem_fixedOf]
      exact ⟨fun h => ⟨⟨h.1.1, h.1.2⟩, h.1.1, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2⟩, h.2.2⟩⟩
  | unitary σ H =>
    obtain ⟨-, hσσ, hH, hdet⟩ := id hV
    let adj : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K :=
      { toFun := fun X => H⁻¹ * (X.map σ)ᵀ * H
        map_zero' := by simp
        map_add' := fun X Y => by simp [Matrix.map_add, Matrix.transpose_add, Matrix.mul_add,
          Matrix.add_mul] }
    have hadj : ∀ X, X ∈ adjM (.unitary σ H) ↔ adj X = X := fun X => by
      rw [adjM, mem_fixedOf]
    have hadj_smul : ∀ (c : K) X, adj (c • X) = σ c • adj X := fun c X => by
      change H⁻¹ * ((c • X).map σ)ᵀ * H = σ c • (H⁻¹ * (X.map σ)ᵀ * H)
      rw [show (c • X).map σ = σ c • X.map σ by ext; simp, Matrix.transpose_smul,
        Matrix.mul_smul, Matrix.smul_mul]
    have hadj_ρ : ∀ g X, adj (Cited.clPairRep p (.unitary σ H) 0 false 0 true g X) =
        Cited.clPairRep p (.unitary σ H) 0 false 0 true g (adj X) := fun g X => by
      rw [clPairRep_zero, clPairRep_zero, conjRep_apply', conjRep_apply']
      exact formAdj_conj_eq (σ : K →+* K) H hdet g g.2.1 X
    have hPadj : ∀ X ∈ (Cited.traceZeroSub ⊓ Cited.scalarLine :
        Submodule K (Matrix (Fin n) (Fin n) K)), adj X ∈ (Cited.traceZeroSub ⊓ Cited.scalarLine :
          Submodule K (Matrix (Fin n) (Fin n) K)) := by
      intro X hX
      rw [Submodule.mem_inf, mem_traceZeroSub, mem_scalarLine] at hX ⊢
      obtain ⟨ht, d, rfl⟩ := hX
      have e : adj (Matrix.scalar (Fin n) d) = Matrix.scalar (Fin n) (σ d) := by
        change H⁻¹ * ((Matrix.scalar (Fin n) d).map σ)ᵀ * H = _
        have e1 : (Matrix.scalar (Fin n) d).map σ = Matrix.scalar (Fin n) (σ d) := by
          ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
        rw [e1, scalar_transpose', Matrix.mul_assoc,
          (Matrix.scalar_commute _ (fun r => Commute.all _ r) H).eq, ← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      refine ⟨?_, σ d, e.symm⟩
      have htr : ∀ c : K, trace (Matrix.scalar (Fin n) c) = n • c := fun c => by
        simp [Matrix.scalar_apply, Matrix.trace_diagonal]
      rw [e, htr, ← map_nsmul, ← htr, ht, map_zero]
    have hxN : x ∈ (Cited.traceZeroSub : Submodule K (Matrix (Fin n) (Fin n) K)) :=
      mem_traceZeroSub.2 hx.2
    have hyN : y ∈ (Cited.traceZeroSub : Submodule K (Matrix (Fin n) (Fin n) K)) :=
      mem_traceZeroSub.2 hy.2
    have hxP' : x ∉ (Cited.traceZeroSub ⊓ Cited.scalarLine :
        Submodule K (Matrix (Fin n) (Fin n) K)) := by
      intro h
      rw [Submodule.mem_inf, mem_traceZeroSub, mem_scalarLine] at h
      exact hxP ⟨hx, hx.1, h.2⟩
    obtain ⟨c, hcσ, hc⟩ := P6bOddImg.trans_descent _ σ h2 adj hadj_smul hadj_ρ hPadj
      ((hadj x).1 hx.1) ((hadj y).1 hy.1) hσσ
      (P6bOddImg.trans_of_absIrred _ (hf.adjoint (Or.inr ⟨σ, H, rfl⟩) 0 false) hxN hxP' hyN)
    simp only [clPairRep_zero] at hc
    refine ⟨c, hcσ, ?_⟩
    rw [Submodule.mem_inf, mem_traceZeroSub, mem_scalarLine] at hc
    have hz : (c.sum fun g a => a • conjRep (.unitary σ H) g x) - y ∈ adjM (.unitary σ H) := by
      refine sub_mem (sum_mem fun g _ => ?_) hy.1
      exact smul_mem_adjM _ (hcσ g) (conjRep_mem_adjM _ hV g hx.1)
    exact ⟨⟨hz, hc.1⟩, hz, hc.2⟩

/-- The map `X ↦ N X N`. -/
def sandwich (Nm : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K where
  toFun X := Nm * X * Nm
  map_zero' := by simp
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]

theorem sandwich_apply (Nm X : Matrix (Fin n) (Fin n) K) : sandwich Nm X = Nm * X * Nm := rfl

theorem scalar_mem_inf_iff (F : ClForm K n) {X : Matrix (Fin n) (Fin n) K} :
    X ∈ adjM0 F ⊓ scalM F ↔ X ∈ adjM0 F ∧ X ∈ scalM F := Iff.rfl

/-- `tr(v · s I) = 0` for `v ∈ M₀`. -/
theorem trace_mul_scalar_of_mem (F : ClForm K n) {v : Matrix (Fin n) (Fin n) K}
    (hv : v ∈ adjM0 F) (d : K) : trace (v * Matrix.scalar (Fin n) d) = 0 := by
  rw [show v * Matrix.scalar (Fin n) d = d • v by
    rw [← (Matrix.scalar_commute d (fun r => Commute.all d r) v).eq, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul], trace_smul,
    ((mem_adjM0 F).1 hv).2, smul_zero]

/-- **The simple middle factor `H`, over `F_p`** (`family:odd-image`): `M₀/(M₀ ∩ K_i I)`
is a nontrivial module, and every invariant additive subgroup between `M₀ ∩ K_i I` and `M₀` is
one of them. From `P6bOddImg.simple_crit` with the root data (`rootData`) and the transitivity
(`adjM0_trans`). -/
theorem adjM0_simple {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (h2 : (2 : K) ≠ 0)
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (hf : OddFactorFacts p F) :
    (∃ v ∈ adjM0 F, v ∉ scalM F) ∧
    (∃ g, ∃ x ∈ adjM0 F, conjRep F g x - x ∉ adjM0 F ⊓ scalM F) ∧
    ∀ X : AddSubgroup (Matrix (Fin n) (Fin n) K), adjM0 F ⊓ scalM F ≤ X → X ≤ adjM0 F →
      IsInv (conjRep F) X → X = adjM0 F ⊓ scalM F ∨ X = adjM0 F := by
  obtain ⟨Nm, hN, hfour, v, hv, hvt⟩ := rootData h2 F hV hS
  have hP : IsInv (conjRep F) (adjM0 F ⊓ scalM F) := fun g x hx =>
    ⟨isInv_adjM0 F hV g x hx.1, isInv_scalM F g x hx.2⟩
  have hNv : Nm * v * Nm ∈ adjM0 F := by
    obtain ⟨g₁, g₂, g₃, h⟩ := hfour 1 (one_mem_defField F)
    rw [← one_smul K (Nm * v * Nm), ← h v]
    exact add_mem (sub_mem (sub_mem (isInv_adjM0 F hV g₁ v hv) (isInv_adjM0 F hV g₂ v hv))
      (isInv_adjM0 F hV g₃ v hv)) hv
  have hNvP : Nm * v * Nm ∉ adjM0 F ⊓ scalM F := by
    rintro ⟨-, hs⟩
    obtain ⟨-, d, hd⟩ := (mem_scalM F).1 hs
    rw [← hd, trace_mul_scalar_of_mem F hv] at hvt
    exact hvt rfl
  refine ⟨⟨v, hv, fun h => ?_⟩, ?_, ?_⟩
  · obtain ⟨-, d, rfl⟩ := (mem_scalM F).1 h
    apply hNvP
    rw [Matrix.mul_assoc, (Matrix.scalar_commute d (fun r => Commute.all d r) Nm).eq,
      ← Matrix.mul_assoc, hN, Matrix.zero_mul]
    exact zero_mem _
  · by_contra hcon
    push Not at hcon
    obtain ⟨g₁, g₂, g₃, h⟩ := hfour 1 (one_mem_defField F)
    apply hNvP
    rw [← one_smul K (Nm * v * Nm), ← h v]
    have e : conjRep F g₁ v - conjRep F g₂ v - conjRep F g₃ v + v =
        (conjRep F g₁ v - v) - (conjRep F g₂ v - v) - (conjRep F g₃ v - v) := by abel
    rw [e]
    exact sub_mem (sub_mem (hcon g₁ v hv) (hcon g₂ v hv)) (hcon g₃ v hv)
  · intro X hPX hXN hX
    refine P6bOddImg.simple_crit (conjRep F) (defField F) (fun a ha b hb => mul_mem_defField F ha hb)
      (conjRep_smul F) (isInv_adjM0 F hV) hP ?_ (fun x hx hxP y hy => adjM0_trans h2 F hV hf hx hxP hy)
      (sandwich Nm) (fun c X => by
        rw [sandwich_apply, sandwich_apply, Matrix.mul_smul, Matrix.smul_mul]) ?_ hv hNv hNvP ?_
      X hPX hXN hX
    · rintro c hc x ⟨hx0, hxs⟩
      obtain ⟨-, d, rfl⟩ := (mem_scalM F).1 hxs
      refine ⟨(mem_adjM0 F).2 ⟨smul_mem_adjM F hc hx0.1, ?_⟩,
        (mem_scalM F).2 ⟨smul_mem_adjM F hc hx0.1, c * d, ?_⟩⟩
      · rw [trace_smul, ((mem_adjM0 F).1 hx0).2, smul_zero]
      · rw [map_mul, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul,
          Matrix.diagonal_mul_diagonal]
    · rintro x ⟨-, hs⟩
      obtain ⟨-, d, rfl⟩ := (mem_scalM F).1 hs
      rw [sandwich_apply, Matrix.mul_assoc,
        (Matrix.scalar_commute d (fun r => Commute.all d r) Nm).eq, ← Matrix.mul_assoc, hN,
        Matrix.zero_mul]
      exact zero_mem _
    · intro c hc
      obtain ⟨g₁, g₂, g₃, h⟩ := hfour c hc
      refine ⟨conjRep F g₁ - conjRep F g₂ - conjRep F g₃ + 1,
        P6bOddImg.four_mem_envFp _ _ _ _, fun x _ => ?_⟩
      have := h x
      simp only [LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self, this,
        sandwich_apply, sub_self]
      exact zero_mem _

theorem exponent_p_mat {p : ℕ} [CharP K p] (x : Matrix (Fin n) (Fin n) K) : p • x = 0 := by
  ext i j
  simp [nsmul_eq_mul, CharP.cast_eq_zero]

theorem scalM_le_adjM (F : ClForm K n) : scalM F ≤ adjM F := inf_le_left

theorem adjM0_le_adjM (F : ClForm K n) : adjM0 F ≤ adjM F := inf_le_left

/-- **Step of `family:odd-image`: the split chain is semisimple** (`family:odd-image`). -/
theorem chain_semisimple' {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (hp : p ≠ 2)
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (hf : OddFactorFacts p F) (hdiv : ¬p ∣ n) :
    IsSemisimpleAdd (conjRep F) (adjM F) := by
  have h2 : (2 : K) ≠ 0 := P6bOddImg.two_ne_zero' hp
  obtain ⟨hTS, hTS'⟩ := chain_split (p := p) F hV hdiv
  obtain ⟨-, ⟨g₀, x₀, hx₀, hx₀P⟩, hsimp⟩ := adjM0_simple h2 F hV hS hf
  have hbot : adjM0 F ⊓ scalM F = ⊥ := by rw [inf_comm]; exact hTS
  rw [hbot] at hsimp hx₀P
  have hW : ∀ x : Matrix (Fin n) (Fin n) K, p • x = 0 := exponent_p_mat
  have hT : IsInv (conjRep F) (scalM F) := isInv_scalM F
  have hS0 : IsInv (conjRep F) (adjM0 F) := isInv_adjM0 F hV
  -- `D` fixes no nonzero vector of `M₀`
  have hfix : ∀ s ∈ adjM0 F, (∀ g, conjRep F g s = s) → s = 0 := by
    have hX : IsInv (conjRep F) (adjM0 F ⊓ fixedSub (conjRep F)) := fun g x hx =>
      ⟨hS0 g x hx.1, fun h => by rw [hx.2 g, hx.2 h]⟩
    rcases hsimp _ bot_le inf_le_left hX with h | h
    · intro s hs hsf
      have : s ∈ adjM0 F ⊓ fixedSub (conjRep F) := ⟨hs, hsf⟩
      rwa [h] at this
    · exfalso
      apply hx₀P
      have : x₀ ∈ adjM0 F ⊓ fixedSub (conjRep F) := by rw [h]; exact hx₀
      rw [this.2 g₀, sub_self]
      exact zero_mem _
  intro X hXM hX
  rcases hsimp (X ⊓ adjM0 F) bot_le inf_le_right (P6bOddImg.isInv_inf _ hX hS0) with h | h
  · -- `X ⊓ M₀ = 0`, so `X` is fixed, hence `X ≤ K_i I`
    have hXT : X ≤ scalM F := by
      intro x hx
      have hx' := hXM hx
      rw [← hTS'] at hx'
      obtain ⟨t, ht, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 hx'
      have hs0 : s = 0 := hfix s hs fun g => by
        have h1 : conjRep F g (t + s) - (t + s) ∈ X ⊓ adjM0 F := by
          refine AddSubgroup.mem_inf.2 ⟨sub_mem (hX g _ hx) hx, ?_⟩
          rw [map_add, scalM_le_fixedSub F ht g, add_sub_add_left_eq_sub]
          exact sub_mem (hS0 g s hs) hs
        rw [h, AddSubgroup.mem_bot, map_add, scalM_le_fixedSub F ht g,
          add_sub_add_left_eq_sub, sub_eq_zero] at h1
        exact h1
      rw [hs0, add_zero]
      exact ht
    obtain ⟨Y₀, hY₀T, hY₀X, hY₀X'⟩ := P6bOddImg.exists_compl_le hW hXT
    refine ⟨Y₀ ⊔ adjM0 F, P6bOddImg.isInv_sup _ (fun g y hy => by
      rw [scalM_le_fixedSub F (hY₀T hy) g]; exact hy) hS0,
      sup_le (hY₀T.trans (scalM_le_adjM F)) (adjM0_le_adjM F), ?_, ?_⟩
    · have e : (Y₀ ⊔ adjM0 F) ⊓ scalM F = Y₀ := by
        rw [sup_inf_assoc_of_le _ hY₀T, inf_comm, hTS, sup_bot_eq]
      rw [eq_bot_iff, ← hY₀X]
      intro y hy
      exact ⟨e ▸ ⟨hy.1, hXT hy.2⟩, hy.2⟩
    · rw [sup_right_comm, hY₀X', hTS']
  · -- `M₀ ≤ X`
    have hSX : adjM0 F ≤ X := h ▸ inf_le_left
    obtain ⟨Y, hYT, hYX, hYX'⟩ := P6bOddImg.exists_compl_le hW (inf_le_right : X ⊓ scalM F ≤ scalM F)
    refine ⟨Y, fun g y hy => by rw [scalM_le_fixedSub F (hYT hy) g]; exact hy,
      hYT.trans (scalM_le_adjM F), ?_, ?_⟩
    · rw [eq_bot_iff, ← hYX]
      intro y hy
      exact ⟨hy.1, hy.2, hYT hy.1⟩
    · have eX : X = adjM0 F ⊔ scalM F ⊓ X := by
        rw [← sup_inf_assoc_of_le _ hSX, sup_comm, hTS', inf_eq_right.2 hXM]
      rw [eX, inf_comm (scalM F) X, sup_comm (adjM0 F), ← sup_assoc, hYX', hTS']

/-- The form adjoint `X ↦ B⁻¹ (X^σ)ᵀ B` reverses products. -/
theorem formAdj_mul (σ : K →+* K) (B : Matrix (Fin n) (Fin n) K) (hB : IsUnit B.det)
    (X Y : Matrix (Fin n) (Fin n) K) :
    B⁻¹ * ((X * Y).map σ)ᵀ * B = (B⁻¹ * (Y.map σ)ᵀ * B) * (B⁻¹ * (X.map σ)ᵀ * B) := by
  rw [Matrix.map_mul, Matrix.transpose_mul]
  calc B⁻¹ * ((Y.map σ)ᵀ * (X.map σ)ᵀ) * B
      = B⁻¹ * (Y.map σ)ᵀ * (B * B⁻¹) * (X.map σ)ᵀ * B := by
        rw [Matrix.mul_nonsing_inv _ hB]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **`M` is closed under the Jordan product** `X Y + Y X` (the form adjoint reverses products). -/
theorem jordan_mem_adjM (F : ClForm K n) (hV : F.Valid) {X Y : Matrix (Fin n) (Fin n) K}
    (hX : X ∈ adjM F) (hY : Y ∈ adjM F) : X * Y + Y * X ∈ adjM F := by
  have key : ∀ (σ : K →+* K) (B : Matrix (Fin n) (Fin n) K), IsUnit B.det →
      B⁻¹ * (X.map σ)ᵀ * B = X → B⁻¹ * (Y.map σ)ᵀ * B = Y →
      B⁻¹ * ((X * Y + Y * X).map σ)ᵀ * B = X * Y + Y * X := by
    intro σ B hB hXB hYB
    rw [Matrix.map_add _ (map_add σ), Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
      formAdj_mul σ B hB, formAdj_mul σ B hB, hXB, hYB, add_comm]
  have hid : ∀ Z : Matrix (Fin n) (Fin n) K, Z.map (RingHom.id K) = Z := fun Z => by ext; rfl
  cases F with
  | linear => exact AddSubgroup.mem_top _
  | unitary σ H =>
    rw [adjM, mem_fixedOf] at hX hY ⊢
    exact key (σ : K →+* K) H hV.2.2.2 hX hY
  | symplectic J =>
    rw [adjM, mem_fixedOf] at hX hY ⊢
    have := key (RingHom.id K) J hV.2.2 (by rw [hid]; exact hX) (by rw [hid]; exact hY)
    rwa [hid] at this
  | orthogonal Q =>
    rw [adjM, mem_fixedOf] at hX hY ⊢
    have := key (RingHom.id K) (polarMat Q) (isUnit_polarMat_det Q hV) (by rw [hid]; exact hX)
      (by rw [hid]; exact hY)
    rwa [hid] at this

/-- Two elements of `M₀` with `tr(v w) ≠ 0` (`v` and `N v N` of `rootData`). -/
theorem exists_trace_pair (h2 : (2 : K) ≠ 0) (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) :
    ∃ v ∈ adjM0 F, ∃ w ∈ adjM0 F, trace (v * w) ≠ 0 := by
  obtain ⟨Nm, -, hfour, v, hv, hvt⟩ := rootData h2 F hV hS
  refine ⟨v, hv, Nm * v * Nm, ?_, hvt⟩
  obtain ⟨g₁, g₂, g₃, h⟩ := hfour 1 (one_mem_defField F)
  rw [← one_smul K (Nm * v * Nm), ← h v]
  exact add_mem (sub_mem (sub_mem (isInv_adjM0 F hV g₁ v hv) (isInv_adjM0 F hV g₂ v hv))
    (isInv_adjM0 F hV g₃ v hv)) hv

/-- An element of `M` with nonzero trace: the Jordan product of `exists_trace_pair`. -/
theorem exists_trace_ne_zero (h2 : (2 : K) ≠ 0) (F : ClForm K n) (hV : F.Valid)
    (hS : F.Stable) : ∃ e ∈ adjM F, trace e ≠ 0 := by
  obtain ⟨v, hv, w, hw, hvw⟩ := exists_trace_pair h2 F hV hS
  refine ⟨v * w + w * v, jordan_mem_adjM F hV hv.1 hw.1, ?_⟩
  rw [trace_add, trace_mul_comm w v, ← two_mul]
  exact mul_ne_zero h2 hvw

/-- An element commuting with the derived group under conjugation commutes as a matrix. -/
theorem commute_of_conjRep_eq (F : ClForm K n) {x : Matrix (Fin n) (Fin n) K}
    (hx : ∀ g, conjRep F g x = x) :
    ∀ g ∈ F.derived, (g : Matrix (Fin n) (Fin n) K) * x = x * g := by
  intro g hg
  have h := hx ⟨g, hg⟩
  rw [conjRep_apply'] at h
  calc (g : Matrix (Fin n) (Fin n) K) * x
      = (g : Matrix (Fin n) (Fin n) K) * x *
          (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * g) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
    _ = x * g := by rw [← Matrix.mul_assoc, h]

/-- In characteristic dividing `n`, scalar matrices have trace zero. -/
theorem trace_scalar_of_dvd {p : ℕ} [CharP K p] (hdiv : p ∣ n) (c : K) :
    trace (Matrix.scalar (Fin n) c) = 0 := by
  have hn : (n : K) = 0 := (CharP.cast_eq_zero_iff K p n).2 hdiv
  simp [Matrix.scalar_apply, Matrix.trace_diagonal, hn]

/-- **The top extension is nonsplit** (`family:odd-image`): a complement of `M₀` in `M` would be
fixed pointwise, and contain a matrix of nonzero trace; but fixed matrices are scalar
(`P6bOddImg.derived_centralizer`), of trace zero when `p ∣ n`. -/
theorem chain_top_nonsplit {p : ℕ} [Fact p.Prime] [CharP K p] (hp : p ≠ 2) (F : ClForm K n)
    (hV : F.Valid) (hS : F.Stable) (hdiv : p ∣ n) :
    ¬(∃ X : AddSubgroup (Matrix (Fin n) (Fin n) K), IsInv (conjRep F) X ∧
        X ≤ adjM F ∧ X ⊓ adjM0 F = ⊥ ∧ X ⊔ adjM0 F = adjM F) := by
  rintro ⟨X, hX, hXM, hX0, hXM'⟩
  obtain ⟨e, he, het⟩ := exists_trace_ne_zero (P6bOddImg.two_ne_zero' hp) F hV hS
  rw [← hXM'] at he
  obtain ⟨x, hx, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 he
  have hxt : trace x ≠ 0 := by
    rwa [trace_add, ((mem_adjM0 F).1 hs).2, add_zero] at het
  have hfix : ∀ g, conjRep F g x = x := fun g => by
    have h1 : conjRep F g x - x ∈ X ⊓ adjM0 F := by
      refine AddSubgroup.mem_inf.2 ⟨sub_mem (hX g x hx) hx, (mem_adjM0 F).2 ⟨?_, ?_⟩⟩
      · exact sub_mem (conjRep_mem_adjM F hV g (hXM hx)) (hXM hx)
      · rw [trace_sub, trace_conjRep, sub_self]
    rw [hX0, AddSubgroup.mem_bot, sub_eq_zero] at h1
    exact h1
  obtain ⟨c, hc⟩ := P6bOddImg.derived_centralizer F hV hS (commute_of_conjRep_eq F hfix)
  apply hxt
  rw [hc, show c • (1 : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) c by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]]
  exact trace_scalar_of_dvd hdiv c

/-- The scalar line lies in `M₀` when `p ∣ n`. -/
theorem scalM_le_adjM0 {p : ℕ} [CharP K p] (F : ClForm K n) (hdiv : p ∣ n) :
    scalM F ≤ adjM0 F := fun x hx => by
  obtain ⟨hxM, c, rfl⟩ := (mem_scalM F).1 hx
  exact (mem_adjM0 F).2 ⟨hxM, trace_scalar_of_dvd hdiv c⟩

/-- **The chain and its simple middle factor** (`family:odd-image`), `p ∣ n`:
`K_i I < M₀ < M` and `H = M₀/K_i I` is simple over `F_p`. -/
theorem chain_simple_parts {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (hp : p ≠ 2)
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (hf : OddFactorFacts p F) (hdiv : p ∣ n) :
    scalM F < adjM0 F ∧ adjM0 F < adjM F ∧ IsSimpleAdd (conjRep F) (adjM0 F) (scalM F) := by
  have h2 : (2 : K) ≠ 0 := P6bOddImg.two_ne_zero' hp
  have hle := scalM_le_adjM0 F hdiv
  have hP : adjM0 F ⊓ scalM F = scalM F := inf_eq_right.2 hle
  obtain ⟨⟨v, hv, hvs⟩, -, hsimp⟩ := adjM0_simple h2 F hV hS hf
  rw [hP] at hsimp
  have hlt : scalM F < adjM0 F := lt_of_le_of_ne hle fun h => hvs (h ▸ hv)
  refine ⟨hlt, lt_of_le_of_ne (adjM0_le_adjM F) fun h => ?_, ⟨hlt, isInv_adjM0 F hV,
    isInv_scalM F, hsimp⟩⟩
  obtain ⟨e, he, het⟩ := exists_trace_ne_zero h2 F hV hS
  rw [← h] at he
  exact het ((mem_adjM0 F).1 he).2

/-- **Step 1: an invariant complement of `K_i I` in `M₀` is a `K_i`-subspace** (`family:odd-image`).
It is its own `[D, Y]`, since `H` is simple and nontrivial; and `c [D, Y] ⊆ Y` because the
`K_i I`-component of `c y` is killed by `[D, ·]`. -/
theorem compl_smul_mem {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (hp : p ≠ 2)
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (hf : OddFactorFacts p F) (hdiv : p ∣ n)
    {Y : AddSubgroup (Matrix (Fin n) (Fin n) K)} (hY : IsInv (conjRep F) Y) (hYN : Y ≤ adjM0 F)
    (hYP : Y ⊓ scalM F = ⊥) (hYP' : Y ⊔ scalM F = adjM0 F) {c : K} (hc : c ∈ defField F)
    {y : Matrix (Fin n) (Fin n) K} (hy : y ∈ Y) : c • y ∈ Y := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero' hp
  have hle := scalM_le_adjM0 F hdiv
  have hP : adjM0 F ⊓ scalM F = scalM F := inf_eq_right.2 hle
  obtain ⟨-, ⟨g₀, x₀, hx₀, hx₀P⟩, hsimp⟩ := adjM0_simple h2 F hV hS hf
  rw [hP] at hsimp hx₀P
  set S := {x | ∃ g, ∃ y ∈ Y, conjRep F g y - y = x}
  set A := AddSubgroup.closure S
  have hAY : A ≤ Y := (AddSubgroup.closure_le _).2 fun x ⟨g, y, hy, hx⟩ => hx ▸ sub_mem (hY g y hy) hy
  have hA : IsInv (conjRep F) A := by
    intro h x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, y, hy, rfl⟩ := hx
      have e : conjRep F h (conjRep F g y - y) =
          (conjRep F (h * g) y - y) - (conjRep F h y - y) := by
        rw [map_sub, map_mul, mul_apply_eq_comp]; abel
      rw [e]
      exact sub_mem (AddSubgroup.subset_closure ⟨_, y, hy, rfl⟩)
        (AddSubgroup.subset_closure ⟨_, y, hy, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | neg a _ ha => rw [map_neg]; exact neg_mem ha
  have hYA : Y ≤ A := by
    rcases hsimp (A ⊔ scalM F) le_sup_right (sup_le (hAY.trans hYN) hle)
      (isInv_sup _ hA (isInv_scalM F)) with h | h
    · -- `D` would act trivially on `M₀`
      exfalso
      apply hx₀P
      rw [← hYP'] at hx₀
      obtain ⟨y, hy, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 hx₀
      have hyA : conjRep F g₀ y - y ∈ Y ⊓ scalM F :=
        AddSubgroup.mem_inf.2 ⟨sub_mem (hY g₀ y hy) hy, h ▸ AddSubgroup.mem_sup_left
          (AddSubgroup.subset_closure ⟨g₀, y, hy, rfl⟩)⟩
      rw [hYP, AddSubgroup.mem_bot] at hyA
      rw [map_add, scalM_le_fixedSub F hs g₀, add_sub_add_right_eq_sub, hyA]
      exact zero_mem _
    · intro y hy
      have : y ∈ A ⊔ scalM F := h ▸ hYN hy
      obtain ⟨a, ha, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 this
      have hs0 : s ∈ Y ⊓ scalM F := AddSubgroup.mem_inf.2 ⟨by
        have := sub_mem hy (hAY ha); rwa [add_sub_cancel_left] at this, hs⟩
      rw [hYP, AddSubgroup.mem_bot] at hs0
      rw [hs0, add_zero]
      exact ha
  -- `c A ⊆ Y`
  have hcA : ∀ a ∈ A, c • a ∈ Y := by
    intro a ha
    induction ha using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, y, hy, rfl⟩ := hx
      have hcy : c • y ∈ Y ⊔ scalM F := by
        rw [hYP']
        exact (mem_adjM0 F).2 ⟨smul_mem_adjM F hc (hYN hy).1, by
          rw [trace_smul, ((mem_adjM0 F).1 (hYN hy)).2, smul_zero]⟩
      obtain ⟨y', hy', s, hs, hys⟩ := AddSubgroup.mem_sup.1 hcy
      rw [smul_sub, ← conjRep_smul, ← hys, map_add, scalM_le_fixedSub F hs g,
        add_sub_add_right_eq_sub]
      exact sub_mem (hY g y' hy') hy'
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | neg a _ ha => rw [smul_neg]; exact neg_mem ha
  exact hcA y (hYA hy)

theorem scalar_inj {c d : K} (hn : 0 < n) (h : Matrix.scalar (Fin n) c = Matrix.scalar (Fin n) d) :
    c = d := by
  have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  simpa [Matrix.scalar_apply] using this

theorem conjRep_inv_apply (F : ClForm K n) (g : F.derived) (m : Matrix (Fin n) (Fin n) K) :
    conjRep F g⁻¹ m = (((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * m *
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  rw [conjRep_apply']
  simp

theorem trace_conjRep_mul (F : ClForm K n) (g : F.derived) (w m : Matrix (Fin n) (Fin n) K) :
    trace (conjRep F g w * m) = trace (w * conjRep F g⁻¹ m) := by
  rw [conjRep_apply', conjRep_inv_apply, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **Steps 2–4 of the bottom extension** (`family:odd-image`): an element `z ∈ M` of nonzero
trace orthogonal to an invariant complement `Y` of `K_i I` in `M₀` cannot exist. `D` moves `z`
inside the radical of the trace form on `M₀`, which is `K_i I`; the resulting homomorphism
`D → K_i` is trivial (`hf.perfect`), so `z` is fixed, hence scalar, of trace `0`. -/
theorem bottom_contra {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (hp : p ≠ 2)
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (hf : OddFactorFacts p F) (hdiv : p ∣ n)
    {Y : AddSubgroup (Matrix (Fin n) (Fin n) K)} (hY : IsInv (conjRep F) Y)
    (hYP' : Y ⊔ scalM F = adjM0 F) {z : Matrix (Fin n) (Fin n) K} (hz : z ∈ adjM F)
    (hzY : ∀ y ∈ Y, trace (z * y) = 0) (hzt : trace z ≠ 0) : False := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero' hp
  have hn : 0 < n := by have := hS.1; omega
  have hle := scalM_le_adjM0 F hdiv
  have hP : adjM0 F ⊓ scalM F = scalM F := inf_eq_right.2 hle
  obtain ⟨-, -, hsimp⟩ := adjM0_simple h2 F hV hS hf
  rw [hP] at hsimp
  -- the radical `R` of the trace form on `M₀`
  let R : AddSubgroup (Matrix (Fin n) (Fin n) K) :=
    { carrier := {w | w ∈ adjM0 F ∧ ∀ m ∈ adjM0 F, trace (w * m) = 0}
      zero_mem' := ⟨zero_mem _, fun m _ => by simp⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun m hm => by
        rw [Matrix.add_mul, trace_add, ha.2 m hm, hb.2 m hm, add_zero]⟩
      neg_mem' := fun {a} ha => ⟨neg_mem ha.1, fun m hm => by
        rw [Matrix.neg_mul, trace_neg, ha.2 m hm, neg_zero]⟩ }
  have hRinv : IsInv (conjRep F) R := fun g w hw =>
    ⟨isInv_adjM0 F hV g w hw.1, fun m hm => by
      rw [trace_conjRep_mul]; exact hw.2 _ (isInv_adjM0 F hV g⁻¹ m hm)⟩
  have hscalR : scalM F ≤ R := fun x hx => ⟨hle hx, fun m hm => by
    obtain ⟨-, c, rfl⟩ := (mem_scalM F).1 hx
    rw [trace_mul_comm, trace_mul_scalar_of_mem F hm]⟩
  have hR : R = scalM F := by
    rcases hsimp R hscalR (fun w hw => hw.1) hRinv with h | h
    · exact h
    · exfalso
      obtain ⟨v, hv, w, hw, hvw⟩ := exists_trace_pair h2 F hV hS
      have hvR : v ∈ R := h ▸ hv
      exact hvw (hvR.2 w hw)
  -- `g z g⁻¹ - z ∈ K_i I`
  have hmove : ∀ g, ∃ c : K, Matrix.scalar (Fin n) c = conjRep F g z - z := by
    intro g
    have hw : conjRep F g z - z ∈ R := by
      refine ⟨(mem_adjM0 F).2 ⟨sub_mem (conjRep_mem_adjM F hV g hz) hz, by
        rw [trace_sub, trace_conjRep, sub_self]⟩, fun m hm => ?_⟩
      rw [← hYP'] at hm
      obtain ⟨y, hy, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 hm
      rw [Matrix.mul_add, trace_add, Matrix.sub_mul, trace_sub, trace_conjRep_mul,
        hzY _ (hY _ y hy), hzY y hy, sub_self, zero_add]
      obtain ⟨-, c, rfl⟩ := (mem_scalM F).1 hs
      have hw0 : conjRep F g z - z ∈ adjM0 F := (mem_adjM0 F).2 ⟨sub_mem
        (conjRep_mem_adjM F hV g hz) hz, by rw [trace_sub, trace_conjRep, sub_self]⟩
      exact trace_mul_scalar_of_mem F hw0 c
    rw [hR] at hw
    exact ((mem_scalM F).1 hw).2
  choose lam hlam using hmove
  have hlam_mul : ∀ g h, lam (g * h) = lam g + lam h := by
    intro g h
    have e1 : conjRep F h z = z + Matrix.scalar (Fin n) (lam h) := by rw [hlam]; abel
    have e2 : conjRep F g z = z + Matrix.scalar (Fin n) (lam g) := by rw [hlam]; abel
    refine scalar_inj hn ?_
    rw [hlam, map_mul, mul_apply_eq_comp, e1, map_add, conjRep_scalar, e2, map_add]
    abel
  have hlam_one : lam 1 = 0 := by
    refine scalar_inj hn ?_
    rw [hlam, map_one, one_apply_eq_self, sub_self, map_zero]
  let φ : F.derived →* Multiplicative K :=
    { toFun := fun g => Multiplicative.ofAdd (lam g)
      map_one' := by simp [hlam_one]
      map_mul' := fun g h => by simp [hlam_mul] }
  have hfix : ∀ g, conjRep F g z = z := by
    intro g
    have hg : g ∈ commutator F.derived := by
      show g ∈ ⁅(⊤ : Subgroup F.derived), ⊤⁆
      rw [hf.perfect]
      trivial
    have h0 : lam g = 0 := by
      have := Group.Abelianization.commutator_le_ker φ hg
      rw [MonoidHom.mem_ker] at this
      simpa [φ] using this
    have := hlam g
    rw [h0, map_zero] at this
    exact (sub_eq_zero.1 this.symm)
  obtain ⟨c, hc⟩ := derived_centralizer F hV hS (commute_of_conjRep_eq F hfix)
  apply hzt
  rw [hc, show c • (1 : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) c by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]]
  exact trace_scalar_of_dvd hdiv c

/-- **Step 2 of the bottom extension**: an element of `M` of trace `1` orthogonal to an invariant
complement `Y` of `K_i I` in `M₀` (`exists_dual_scalar` on `Mat(n, K)`, symmetrized by the form
adjoint: `exists_dual_symm`, `exists_dual_herm`). -/
theorem exists_dual_elt {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (hp : p ≠ 2)
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (hf : OddFactorFacts p F) (hdiv : p ∣ n)
    {Y : AddSubgroup (Matrix (Fin n) (Fin n) K)} (hY : IsInv (conjRep F) Y) (hYN : Y ≤ adjM0 F)
    (hYP : Y ⊓ scalM F = ⊥) (hYP' : Y ⊔ scalM F = adjM0 F) :
    ∃ z ∈ adjM F, (∀ y ∈ Y, trace (z * y) = 0) ∧ trace z ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero' hp
  have hn : 0 < n := by have := hS.1; omega
  have hsm : ∀ c ∈ defField F, ∀ y ∈ Y, c • y ∈ Y := fun c hc y hy =>
    compl_smul_mem hp F hV hS hf hdiv hY hYN hYP hYP' hc hy
  have hYM : ∀ y ∈ Y, y ∈ adjM F := fun y hy => ((mem_adjM0 F).1 (hYN hy)).1
  have hY0 : ∀ y ∈ Y, trace y = 0 := fun y hy => ((mem_adjM0 F).1 (hYN hy)).2
  have hYsc : ∀ c, Matrix.scalar (Fin n) c ∈ Y → c = 0 := fun c hc => by
    have h : Matrix.scalar (Fin n) c ∈ Y ⊓ scalM F :=
      AddSubgroup.mem_inf.2 ⟨hc, (mem_scalM F).2 ⟨hYM _ hc, c, rfl⟩⟩
    rw [hYP, AddSubgroup.mem_bot] at h
    exact scalar_inj hn (h.trans (map_zero _).symm)
  have hYspan : ∀ m ∈ adjM F, trace m = 0 → ∃ c, m - Matrix.scalar (Fin n) c ∈ Y := by
    intro m hm hmt
    have : m ∈ Y ⊔ scalM F := hYP' ▸ (mem_adjM0 F).2 ⟨hm, hmt⟩
    obtain ⟨y, hy, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 this
    obtain ⟨-, c, rfl⟩ := (mem_scalM F).1 hs
    exact ⟨c, by rw [add_sub_cancel_right]; exact hy⟩
  have hid : ∀ X : Matrix (Fin n) (Fin n) K, X.map (RingHom.id K) = X := fun X => by ext; rfl
  cases F with
  | linear =>
    obtain ⟨z₁, hz₁Y, hz₁t⟩ := exists_dual_scalar hdiv hn Y (fun c y hy => hsm c trivial y hy)
      hY0 hYsc (fun m hmt => hYspan m (AddSubgroup.mem_top _) hmt)
    exact ⟨z₁, AddSubgroup.mem_top _, hz₁Y, by rw [hz₁t]; exact one_ne_zero⟩
  | unitary σ H =>
    obtain ⟨hσ, hσσ, hH, hdet⟩ := id hV
    obtain ⟨θ, hθ, hσθ⟩ := exists_skew_of_ne σ hσ hσσ
    set adj := formAdjHom (σ : K →+* K) H
    have hadj : ∀ X, X ∈ adjM (.unitary σ H) ↔ adj X = X := fun X => by
      rw [adjM, mem_fixedOf]; rfl
    obtain ⟨z, hz, hzY, hzt⟩ := exists_dual_herm hdiv hn h2 σ hσσ θ hθ hσθ adj
      (formAdjHom_smul _ H) (formAdjHom_inv _ hσσ H hdet 1 (one_mul 1) (by rw [one_smul]; exact hH))
      (formAdjHom_mul _ H hdet) (formAdjHom_trace _ H hdet) (formAdjHom_scalar _ H hdet) Y
      (fun y hy => (hadj y).1 (hYM y hy)) hY0 (fun c hc y hy => hsm c hc y hy) hYsc
      (fun m hm hmt => hYspan m ((hadj m).2 hm) hmt)
    exact ⟨z, (hadj z).2 hz, hzY, by rw [hzt]; exact one_ne_zero⟩
  | symplectic J =>
    obtain ⟨hskew, -, hdet⟩ := id hV
    set adj := formAdjHom (RingHom.id K) J
    have hadj : ∀ X, X ∈ adjM (.symplectic J) ↔ adj X = X := fun X => by
      rw [adjM, mem_fixedOf, formAdjHom_apply, hid]; rfl
    obtain ⟨z, hz, hzY, hzt⟩ := exists_dual_symm hdiv hn h2 adj
      (fun c X => by rw [formAdjHom_smul, RingHom.id_apply])
      (formAdjHom_inv _ (fun _ => rfl) J hdet (-1) (by norm_num)
        (by rw [hid, hskew, neg_one_smul]))
      (formAdjHom_mul _ J hdet) (fun X => by rw [formAdjHom_trace _ J hdet, RingHom.id_apply])
      (fun c => by rw [formAdjHom_scalar _ J hdet, RingHom.id_apply]) Y
      (fun y hy => (hadj y).1 (hYM y hy)) hY0 (fun c y hy => hsm c trivial y hy) hYsc
      (fun m hm hmt => hYspan m ((hadj m).2 hm) hmt)
    exact ⟨z, (hadj z).2 hz, hzY, by rw [hzt]; exact one_ne_zero⟩
  | orthogonal Q =>
    have hdet := isUnit_polarMat_det Q hV
    set adj := formAdjHom (RingHom.id K) (polarMat Q)
    have hadj : ∀ X, X ∈ adjM (.orthogonal Q) ↔ adj X = X := fun X => by
      rw [adjM, mem_fixedOf, formAdjHom_apply, hid]; rfl
    obtain ⟨z, hz, hzY, hzt⟩ := exists_dual_symm hdiv hn h2 adj
      (fun c X => by rw [formAdjHom_smul, RingHom.id_apply])
      (formAdjHom_inv _ (fun _ => rfl) (polarMat Q) hdet 1 (one_mul 1)
        (by rw [hid, one_smul]; exact pm_transpose Q))
      (formAdjHom_mul _ _ hdet) (fun X => by rw [formAdjHom_trace _ _ hdet, RingHom.id_apply])
      (fun c => by rw [formAdjHom_scalar _ _ hdet, RingHom.id_apply]) Y
      (fun y hy => (hadj y).1 (hYM y hy)) hY0 (fun c y hy => hsm c trivial y hy) hYsc
      (fun m hm hmt => hYspan m ((hadj m).2 hm) hmt)
    exact ⟨z, (hadj z).2 hz, hzY, by rw [hzt]; exact one_ne_zero⟩

theorem chain_bottom_nonsplit' {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (hp : p ≠ 2)
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (hf : OddFactorFacts p F) (hdiv : p ∣ n) :
    ¬SplitsAdd (conjRep F) (adjM0 F) (scalM F) := by
  rintro ⟨Y, hY, hYN, hYP, hYP'⟩
  obtain ⟨z, hz, hzY, hzt⟩ := exists_dual_elt hp F hV hS hf hdiv hY hYN hYP hYP'
  exact bottom_contra hp F hV hS hf hdiv hY hYP' hz hzY hzt

/-- **Step of `family:odd-image`: the bottom extension `K_i I < M₀` is nonsplit** (`family:odd-image`), `p ∣ n`: no invariant additive subgroup `Y ≤ M₀` has `Y ⊓ K_i I = 0` and
`Y + K_i I = M₀`. Proved (`chain_bottom_nonsplit'`), by the paper's trace pairing argument: such
a `Y` is a `K_i`-subspace (`compl_smul_mem`: `[D, Y] = Y` since `H` is simple and nontrivial);
the trace form represents, by some `z ∈ M`, the `K_i`-linear form that kills `Y` and takes the
value `1` at `I` (`exists_dual_elt`); `g ↦ g z g⁻¹ - z` lies in the radical `K_i I` of the trace
form on `M₀`, so it is a homomorphism `D → K_i`, trivial since `D` is perfect (`hf.perfect`);
then `z` commutes with `D`, so it is scalar (`derived_centralizer`) and has trace `0`, while
`tr z = 1` (`bottom_contra`). -/
theorem chain_bottom_nonsplit {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (hp : p ≠ 2)
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (hf : OddFactorFacts p F) (hdiv : p ∣ n) :
    ¬SplitsAdd (conjRep F) (adjM0 F) (scalM F) :=
  chain_bottom_nonsplit' hp F hV hS hf hdiv

theorem inv_mem_defField (F : ClForm K n) {c : K} (hc : c ∈ defField F) : c⁻¹ ∈ defField F := by
  cases F with
  | unitary σ H =>
    change σ c⁻¹ = c⁻¹
    rw [map_inv₀, show σ c = c from hc]
  | _ => trivial

theorem mem_defField_of_scalar (F : ClForm K n) (hV : F.Valid) (hn : 0 < n) {c : K}
    (h : Matrix.scalar (Fin n) c ∈ adjM F) : c ∈ defField F := by
  cases F with
  | unitary σ H =>
    rw [adjM, mem_fixedOf] at h
    change H⁻¹ * ((Matrix.scalar (Fin n) c).map σ)ᵀ * H = Matrix.scalar (Fin n) c at h
    have e1 : (Matrix.scalar (Fin n) c).map σ = Matrix.scalar (Fin n) (σ c) := by
      ext i j; by_cases h' : i = j <;> simp [Matrix.scalar_apply, h']
    rw [e1, scalar_transpose', Matrix.mul_assoc,
      (Matrix.scalar_commute _ (fun r => Commute.all _ r) H).eq, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hV.2.2.2, Matrix.one_mul] at h
    have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    change σ c = c
    simpa [Matrix.scalar_apply] using this
  | _ => trivial

/-- `K_i I ≃ K_i`. -/
theorem card_scalM (F : ClForm K n) (hV : F.Valid) (hn : 0 < n) :
    Nat.card (scalM F) = Nat.card (defField F) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨Classical.choose ((mem_scalM F).1 x.2).2, mem_defField_of_scalar F hV hn
        (by rw [Classical.choose_spec ((mem_scalM F).1 x.2).2]; exact ((mem_scalM F).1 x.2).1)⟩
      invFun := fun c => ⟨Matrix.scalar (Fin n) c.1,
        (mem_scalM F).2 ⟨scalar_mem_adjM F hV c.2, c.1, rfl⟩⟩
      left_inv := fun x => Subtype.ext (Classical.choose_spec ((mem_scalM F).1 x.2).2)
      right_inv := fun c => Subtype.ext ?_ }
  have h := Classical.choose_spec ((mem_scalM F).1 (mem_scalM F |>.2
    ⟨scalar_mem_adjM F hV c.2, c.1, rfl⟩)).2
  have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  simpa [Matrix.scalar_apply] using this

/-- `M ≃ M₀ × K_i` via the trace, using an element `e₀ ∈ M` of trace `1`. -/
theorem card_adjM_eq (h2 : (2 : K) ≠ 0) (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) :
    Nat.card (adjM F) = Nat.card (adjM0 F) * Nat.card (defField F) := by
  obtain ⟨e, he, het⟩ := exists_trace_ne_zero h2 F hV hS
  have hte : trace e ∈ defField F := trace_mem_defField F hV he
  set e₀ := (trace e)⁻¹ • e
  have he₀ : e₀ ∈ adjM F := smul_mem_adjM F (inv_mem_defField F hte) he
  have he₀t : trace e₀ = 1 := by rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ het]
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x => (⟨x.1 - trace x.1 • e₀, (mem_adjM0 F).2 ⟨sub_mem x.2
          (smul_mem_adjM F (trace_mem_defField F hV x.2) he₀), by
          rw [trace_sub, trace_smul, he₀t, smul_eq_mul, mul_one, sub_self]⟩⟩,
        ⟨trace x.1, trace_mem_defField F hV x.2⟩)
      invFun := fun y => ⟨y.1.1 + y.2.1 • e₀, add_mem ((mem_adjM0 F).1 y.1.2).1
        (smul_mem_adjM F y.2.2 he₀)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => ?_ }
  have ht : trace (y.1.1 + y.2.1 • e₀) = y.2.1 := by
    rw [trace_add, ((mem_adjM0 F).1 y.1.2).2, trace_smul, he₀t, smul_eq_mul, mul_one, zero_add]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ht)
  simp only [ht, add_sub_cancel_right]

/-- `|M| = |K_i|^{dim H + 2}`: `|K|^{n²}` (`SL`), `|K₀|^{n²}` (`SU`), `|K|^{n(n+1)/2}` (`O`,
`X ↦ B X` onto the symmetric matrices), `|K|^{n(n-1)/2}` (`Sp`, `X ↦ J X` onto the
skew-symmetric matrices). -/
theorem card_adjM_pow [Fintype K] (h2 : (2 : K) ≠ 0) (F : ClForm K n) (hV : F.Valid)
    (hS : F.Stable) : Nat.card (adjM F) = Nat.card (defField F) ^ (adjDimH F + 2) := by
  have hn := hS.1
  cases F with
  | linear =>
    rw [show adjM (.linear : ClForm K n) = ⊤ from rfl, AddSubgroup.card_top,
      show defField (.linear : ClForm K n) = Set.univ from rfl, Nat.card_univ, card_mat, adjDimH]
    congr 1
    have : 2 ≤ n * n := by nlinarith
    rw [sq]; omega
  | unitary σ H =>
    obtain ⟨hσ, hσσ, hH, hdet⟩ := id hV
    obtain ⟨θ, hθ, hσθ⟩ := exists_skew_of_ne σ hσ hσσ
    let adj : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K :=
      { toFun := fun X => H⁻¹ * (X.map σ)ᵀ * H
        map_zero' := by simp
        map_add' := fun X Y => by simp [Matrix.map_add, Matrix.transpose_add, Matrix.mul_add,
          Matrix.add_mul] }
    have hadj_smul : ∀ (c : K) X, adj (c • X) = σ c • adj X := fun c X => by
      change H⁻¹ * ((c • X).map σ)ᵀ * H = σ c • (H⁻¹ * (X.map σ)ᵀ * H)
      rw [show (c • X).map σ = σ c • X.map σ by ext; simp, Matrix.transpose_smul,
        Matrix.mul_smul, Matrix.smul_mul]
    have hct : ∀ A B : Matrix (Fin n) (Fin n) K, ((A * B).map σ)ᵀ = (B.map σ)ᵀ * (A.map σ)ᵀ :=
      fun A B => by rw [Matrix.map_mul, Matrix.transpose_mul]
    have hcc : ∀ A : Matrix (Fin n) (Fin n) K, (((A.map σ)ᵀ).map σ)ᵀ = A := fun A => by
      ext i j; simp [hσσ]
    have hHi : ((H⁻¹).map σ)ᵀ * H = 1 := by
      have := hct H H⁻¹
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.map_one _ (map_zero σ) (map_one σ),
        Matrix.transpose_one] at this
      conv_rhs at this => rw [hH]
      exact this.symm
    have hinv : ∀ X, adj (adj X) = X := fun X => by
      change H⁻¹ * ((H⁻¹ * (X.map σ)ᵀ * H).map σ)ᵀ * H = X
      rw [hct, hct, hcc, hH, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hHi,
        Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    have hM := card_fixed_sq σ θ hθ hσθ h2 adj hadj_smul hinv
    have hK := card_fixed_sq (A := K) σ θ hθ hσθ h2 σ.toAddMonoidHom
      (fun c x => by simp [smul_eq_mul]) hσσ
    have e1 : Nat.card (adjM (.unitary σ H)) = Nat.card {X // adj X = X} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun X => by rw [adjM, mem_fixedOf])
    have e2 : Nat.card (defField (.unitary σ H)) = Nat.card {c : K // σ.toAddMonoidHom c = c} :=
      rfl
    rw [e1, e2, adjDimH]
    rw [card_mat, ← hK, ← pow_mul] at hM
    have hexp : n ^ 2 - 2 + 2 = n * n := by
      have : 2 ≤ n * n := by nlinarith
      rw [sq]; omega
    rw [hexp]
    refine Nat.pow_left_injective two_ne_zero ?_
    simp only
    rw [hM, ← pow_mul, mul_comm]
  | symplectic J =>
    obtain ⟨hskew, -, hdet⟩ := hV
    have e1 : Nat.card (adjM (.symplectic J)) =
        Nat.card {Y : Matrix (Fin n) (Fin n) K // Yᵀ = -Y} := by
      refine Nat.card_congr
        { toFun := fun X => ⟨J * X.1, ?_⟩
          invFun := fun Y => ⟨J⁻¹ * Y.1, ?_⟩
          left_inv := fun X => Subtype.ext (by
            simp only; rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul])
          right_inv := fun Y => Subtype.ext (by
            simp only; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]) }
      · have h : J⁻¹ * (X.1)ᵀ * J = X.1 := (mem_fixedOf _ _).1 X.2
        rw [Matrix.transpose_mul, hskew, Matrix.mul_neg]
        conv_rhs => rw [← h]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      · rw [adjM, mem_fixedOf]
        change J⁻¹ * (J⁻¹ * Y.1)ᵀ * J = J⁻¹ * Y.1
        have hJi : (J⁻¹)ᵀ = -J⁻¹ := by
          rw [Matrix.transpose_nonsing_inv, hskew]
          refine Matrix.inv_eq_right_inv ?_
          rw [neg_mul_neg, Matrix.mul_nonsing_inv _ hdet]
        rw [Matrix.transpose_mul, Y.2, hJi, neg_mul_neg, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    rw [e1, card_skew h2, show defField (.symplectic J : ClForm K n) = Set.univ from rfl,
      Nat.card_univ, adjDimH]
    congr 1
    have : 4 ≤ n * (n - 1) / 2 := by
      have h1 : 8 ≤ n * (n - 1) := by
        have : 1 ≤ n - 1 := by omega
        nlinarith
      omega
    omega
  | orthogonal Q =>
    set B := polarMat Q
    have hdet : IsUnit B.det := isUnit_polarMat_det Q hV
    have hBT : Bᵀ = B := pm_transpose Q
    have e1 : Nat.card (adjM (.orthogonal Q)) =
        Nat.card {Y : Matrix (Fin n) (Fin n) K // Yᵀ = Y} := by
      refine Nat.card_congr
        { toFun := fun X => ⟨B * X.1, ?_⟩
          invFun := fun Y => ⟨B⁻¹ * Y.1, ?_⟩
          left_inv := fun X => Subtype.ext (by
            simp only; rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul])
          right_inv := fun Y => Subtype.ext (by
            simp only; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]) }
      · have h : B⁻¹ * (X.1)ᵀ * B = X.1 := (mem_fixedOf _ _).1 X.2
        rw [Matrix.transpose_mul, hBT]
        conv_rhs => rw [← h]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      · rw [adjM, mem_fixedOf]
        change B⁻¹ * (B⁻¹ * Y.1)ᵀ * B = B⁻¹ * Y.1
        rw [Matrix.transpose_mul, Y.2, Matrix.transpose_nonsing_inv, hBT, Matrix.mul_assoc,
          Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    rw [e1, card_sym, show defField (.orthogonal Q : ClForm K n) = Set.univ from rfl,
      Nat.card_univ, adjDimH]
    congr 1
    have : 4 ≤ n * (n + 1) / 2 := by
      have h1 : 8 ≤ n * (n + 1) := by nlinarith
      omega
    omega

/-- **`|M₀| = |K_i I|^{dim H + 1}`** (`family:odd-image`): from `card_adjM_eq`, `card_adjM_pow`
and `card_scalM`. -/
theorem chain_card' [Fintype K] (h2 : (2 : K) ≠ 0) (F : ClForm K n) (hV : F.Valid)
    (hS : F.Stable) : Nat.card (adjM0 F) = Nat.card (scalM F) ^ (adjDimH F + 1) := by
  have h1 := card_adjM_eq h2 F hV hS
  rw [card_adjM_pow h2 F hV hS, pow_succ] at h1
  rw [card_scalM F hV (by have := hS.1; omega)]
  have : Nonempty (defField F) := ⟨⟨1, one_mem_defField F⟩⟩
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h1).symm

/-- **Step of `family:odd-image`: `|M₀| = |K_i I|^{dim H + 1}`** (`family:odd-image`). Proved
(`chain_card'`): the trace maps `M` onto `K_i` (`exists_trace_ne_zero`) with kernel `M₀`
(`card_adjM_eq`), `c ↦ c I` is a bijection `K_i → K_i I` (`card_scalM`), and `|M|` is
`|K|^{n²}` (`SL`), `|K₀|^{n²}` (`SU`: `M` and `θ M` are complementary in `Mat(n, K)`, and
`|K| = |K₀|²`), `|K|^{n(n+1)/2}` (`O`: `X ↦ B X` onto the symmetric matrices) and
`|K|^{n(n-1)/2}` (`Sp`: `X ↦ J X` onto the skew-symmetric matrices) (`card_adjM_pow`). -/
theorem chain_card {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (hp : p ≠ 2)
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) :
    Nat.card (adjM0 F) = Nat.card (scalM F) ^ (adjDimH F + 1) :=
  chain_card' (two_ne_zero' hp) F hV hS

end ChainSimple

end P6bOddImg

/-- **Step of `family:odd-image`: the nonsplit chain** (`family:odd-image`; proof of `family:odd-image`), for
`p ∣ n`. Proved (P6, without new cited axioms):

* `K_i I < M₀ < M` and the simplicity of `H = M₀/K_i I` over `F_p` (`P6bOddImg.chain_simple_parts`):
  `H` is absolutely irreducible over `K` (`hf.adjoint`, `hf.formAdjoint` at `r = 0`, `d = false`,
  with `B = J` or the polar Gram matrix; for `SU`, descent to the Hermitian matrices by averaging
  the coefficients with their conjugates, `P6bOddImg.trans_descent`), and the coefficient field
  is the defining field `K_i` because a root element `1 + s N` of the group puts every
  `K_i`-multiple of `X ↦ N X N` into the prime-field enveloping algebra (`P6bOddImg.rootData`,
  `P6bOddImg.simple_crit`; this replaces the adjoint traces of diagonal elements of `family:odd-image`);
* the top extension is nonsplit (`P6bOddImg.chain_top_nonsplit`): a complement would be fixed
  and contain a matrix of nonzero trace, but the centralizer of the group is the scalars
  (`P6bOddImg.derived_centralizer`, "its fixed space is `K_i I`", `family:odd-image`), of trace `0`
  when `p ∣ n`. (`family:odd-image` derives it "by duality" from the bottom extension; Lean proves
  it directly.)
* the bottom extension is nonsplit by the paper's trace pairing argument
  (`P6bOddImg.chain_bottom_nonsplit`);
* the cardinality is a count of (`σ`-)symmetric and skew-symmetric matrices
  (`P6bOddImg.chain_card`). -/
theorem odd_image_chain_nonsplit {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (F : ClFactor p)
    (hV : F.form.Valid) (hS : F.form.Stable) (hf : OddFactorFacts p F.form) (hdiv : p ∣ F.n) :
    scalM F.form < adjM0 F.form ∧ adjM0 F.form < adjM F.form ∧
      IsSimpleAdd (conjRep F.form) (adjM0 F.form) (scalM F.form) ∧
      ¬SplitsAdd (conjRep F.form) (adjM0 F.form) (scalM F.form) ∧
      ¬(∃ X : AddSubgroup (Matrix (Fin F.n) (Fin F.n) F.K), IsInv (conjRep F.form) X ∧
        X ≤ adjM F.form ∧ X ⊓ adjM0 F.form = ⊥ ∧ X ⊔ adjM0 F.form = adjM F.form) ∧
      Nat.card (adjM0 F.form) = Nat.card (scalM F.form) ^ (adjDimH F.form + 1) :=
  ⟨(P6bOddImg.chain_simple_parts hp F.form hV hS hf hdiv).1,
    (P6bOddImg.chain_simple_parts hp F.form hV hS hf hdiv).2.1,
    (P6bOddImg.chain_simple_parts hp F.form hV hS hf hdiv).2.2,
    P6bOddImg.chain_bottom_nonsplit hp F.form hV hS hf hdiv,
    P6bOddImg.chain_top_nonsplit hp F.form hV hS hdiv, P6bOddImg.chain_card hp F.form hV hS⟩

/-- **Step of `family:odd-image`: the split chain is semisimple** (`family:odd-image`), for
`p ∤ n`. Proved (P6, `P6bOddImg.chain_semisimple'`): `M = K_i I ⊕ M₀` (`chain_split`), `K_i I` is
a trivial module, and `M₀ ≅ H` is simple and nontrivial over `F_p` (`P6bOddImg.adjM0_simple`, from
the absolute irreducibility `hf.adjoint`, `hf.formAdjoint` and a root element); so an invariant
subgroup either meets `M₀` trivially, and then is fixed and lies in `K_i I`, or contains `M₀`, and
in both cases has an invariant complement built from an `F_p`-complement inside `K_i I`
(`P6bOddImg.exists_compl_le`). -/
theorem odd_image_chain_semisimple {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (F : ClFactor p)
    (hV : F.form.Valid) (hS : F.form.Stable) (hf : OddFactorFacts p F.form) (hdiv : ¬p ∣ F.n) :
    IsSemisimpleAdd (conjRep F.form) (adjM F.form) :=
  P6bOddImg.chain_semisimple' hp F.form hV hS hf hdiv

/-- **Step of `family:odd-image`: the chain of one factor** (`family:odd-image`; proof of `family:odd-image`): `ChainProps` with `div = (p ∣ n)`, from `odd_image_chain_nonsplit`,
`odd_image_chain_semisimple` and the splitting `chain_split`. Proved. -/
theorem odd_image_chainProps {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (F : ClFactor p)
    (hV : F.form.Valid) (hS : F.form.Stable) (hf : OddFactorFacts p F.form) :
    ChainProps F.form (p ∣ F.n) :=
  ⟨fun hd => odd_image_chain_nonsplit hp F hV hS hf hd, fun hd =>
    ⟨(chain_split (p := p) F.form hV hd).1, (chain_split (p := p) F.form hV hd).2,
      odd_image_chain_semisimple hp F hV hS hf hd⟩⟩

/-! ## The single-chain algebra (P6, helpers in namespace `P6bOddImg`)

`family:odd-image`. The augmentation ideal is a two-sided ideal of the prime-field enveloping
algebra (`aug_mul_left`, `aug_mul_right`, `aug_mul_envFp`). For `y₀ = N v N` from the root data,
`Σ_g (c_g B) ρ(g) B` (with `B X = N X N` and `Σ_g c_g ρ(g)` acting on `H` as the rank-one operator
`Y ↦ tr(v Y) c v`, by absolute irreducibility, `absIrr_coeffs`) is the rank-one operator
`X ↦ tr(y₀ X) c y₀` on `M` (`rankOne_root`). Left and right multiplication by the group spread it
to every `X ↦ tr(w X) y`, `w, y ∈ M₀`, since `M₀` is uniserial by the nonsplit bottom extension
(`rankOneAug'_all`; for the column direction the trace form identifies the dual of `M/K_i I` with
`M₀`, which replaces the top extension of `family:odd-image`). Dual families for the trace form
(`dual_family`) write every chain block as a sum of such operators (`surj_of_rankOne`). This
replaces the idempotent `e = z^{p^k}` and the corners of `family:odd-image` by explicit rank-one
operators. -/

namespace P6bOddImg

section Surj

variable {K : Type} [Field K] {n : ℕ}

theorem sub_one_mem_aug (F : ClForm K n) (g : F.derived) : conjRep F g - 1 ∈ conjAugIdeal F :=
  AddSubgroup.subset_closure ⟨g, rfl⟩

theorem aug_mul_left (F : ClForm K n) (g : F.derived) {A : Module.End ℤ (Matrix (Fin n) (Fin n) K)}
    (hA : A ∈ conjAugIdeal F) : conjRep F g * A ∈ conjAugIdeal F := by
  induction hA using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    have e : conjRep F g * (conjRep F h - 1) = (conjRep F (g * h) - 1) - (conjRep F g - 1) := by
      rw [map_mul, mul_sub, mul_one]; abel
    rw [e]
    exact sub_mem (sub_one_mem_aug F _) (sub_one_mem_aug F _)
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | neg a _ ha => rw [mul_neg]; exact neg_mem ha

theorem aug_mul_right (F : ClForm K n) (g : F.derived) {A : Module.End ℤ (Matrix (Fin n) (Fin n) K)}
    (hA : A ∈ conjAugIdeal F) : A * conjRep F g ∈ conjAugIdeal F := by
  induction hA using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    have e : (conjRep F h - 1) * conjRep F g = (conjRep F (h * g) - 1) - (conjRep F g - 1) := by
      rw [map_mul, sub_mul, one_mul]; abel
    rw [e]
    exact sub_mem (sub_one_mem_aug F _) (sub_one_mem_aug F _)
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | neg a _ ha => rw [neg_mul]; exact neg_mem ha

theorem aug_mul_envFp (F : ClForm K n) {A e : Module.End ℤ (Matrix (Fin n) (Fin n) K)}
    (hA : A ∈ conjAugIdeal F) (he : e ∈ envFp (conjRep F)) : A * e ∈ conjAugIdeal F := by
  induction he using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact aug_mul_right F g hA
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | neg a _ ha => rw [mul_neg]; exact neg_mem ha

theorem four_mem_aug (F : ClForm K n) (g₁ g₂ g₃ : F.derived) :
    conjRep F g₁ - conjRep F g₂ - conjRep F g₃ + 1 ∈ conjAugIdeal F := by
  have e : conjRep F g₁ - conjRep F g₂ - conjRep F g₃ + 1 =
      (conjRep F g₁ - 1) - (conjRep F g₂ - 1) - (conjRep F g₃ - 1) := by abel
  rw [e]
  exact sub_mem (sub_mem (sub_one_mem_aug F _) (sub_one_mem_aug F _)) (sub_one_mem_aug F _)

/-- The rank-one operator `X ↦ tr(w X) y` on `M` is attained by the augmentation ideal. -/
def RankOneAug (F : ClForm K n) (w y : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ A ∈ conjAugIdeal F, ∀ X ∈ adjM F, A X = trace (w * X) • y

/-- `RankOneAug` for every multiple of `y` over the defining field. -/
def RankOneAug' (F : ClForm K n) (w y : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ c ∈ defField F, RankOneAug F w (c • y)

theorem rankOneAug_zero (F : ClForm K n) (w : Matrix (Fin n) (Fin n) K) : RankOneAug F w 0 :=
  ⟨0, zero_mem _, fun X _ => by simp⟩

theorem rankOneAug_add (F : ClForm K n) {w y y' : Matrix (Fin n) (Fin n) K}
    (h : RankOneAug F w y) (h' : RankOneAug F w y') : RankOneAug F w (y + y') := by
  obtain ⟨A, hA, hAe⟩ := h
  obtain ⟨A', hA', hAe'⟩ := h'
  exact ⟨A + A', add_mem hA hA', fun X hX => by
    rw [LinearMap.add_apply, hAe X hX, hAe' X hX, smul_add]⟩

theorem rankOneAug_neg (F : ClForm K n) {w y : Matrix (Fin n) (Fin n) K}
    (h : RankOneAug F w y) : RankOneAug F w (-y) := by
  obtain ⟨A, hA, hAe⟩ := h
  exact ⟨-A, neg_mem hA, fun X hX => by rw [LinearMap.neg_apply, hAe X hX, smul_neg]⟩

theorem rankOneAug_add_left (F : ClForm K n) {w w' y : Matrix (Fin n) (Fin n) K}
    (h : RankOneAug F w y) (h' : RankOneAug F w' y) : RankOneAug F (w + w') y := by
  obtain ⟨A, hA, hAe⟩ := h
  obtain ⟨A', hA', hAe'⟩ := h'
  exact ⟨A + A', add_mem hA hA', fun X hX => by
    rw [LinearMap.add_apply, hAe X hX, hAe' X hX, Matrix.add_mul, trace_add, add_smul]⟩

theorem rankOneAug_neg_left (F : ClForm K n) {w y : Matrix (Fin n) (Fin n) K}
    (h : RankOneAug F w y) : RankOneAug F (-w) y := by
  obtain ⟨A, hA, hAe⟩ := h
  exact ⟨-A, neg_mem hA, fun X hX => by
    rw [LinearMap.neg_apply, hAe X hX, Matrix.neg_mul, trace_neg, neg_smul]⟩

theorem rankOneAug_conj (F : ClForm K n) (g : F.derived) {w y : Matrix (Fin n) (Fin n) K}
    (h : RankOneAug F w y) : RankOneAug F w (conjRep F g y) := by
  obtain ⟨A, hA, hAe⟩ := h
  exact ⟨conjRep F g * A, aug_mul_left F g hA, fun X hX => by
    rw [mul_apply_eq_comp, hAe X hX, conjRep_smul]⟩


theorem rankOneAug_conj_left (F : ClForm K n) (hV : F.Valid) (g : F.derived)
    {w y : Matrix (Fin n) (Fin n) K} (h : RankOneAug F w y) :
    RankOneAug F (conjRep F g w) y := by
  obtain ⟨A, hA, hAe⟩ := h
  exact ⟨A * conjRep F g⁻¹, aug_mul_right F g⁻¹ hA, fun X hX => by
    rw [mul_apply_eq_comp, hAe _ (conjRep_mem_adjM F hV _ hX), trace_conjRep_mul]⟩

theorem rankOneAug'_smul (F : ClForm K n) {w y : Matrix (Fin n) (Fin n) K} {c : K}
    (hc : c ∈ defField F) (h : RankOneAug' F w y) : RankOneAug' F w (c • y) := fun d hd => by
  rw [smul_smul]; exact h _ (mul_mem_defField F hd hc)

theorem rankOneAug'_smul_left (F : ClForm K n) {w y : Matrix (Fin n) (Fin n) K} {c : K}
    (hc : c ∈ defField F) (h : RankOneAug' F w y) : RankOneAug' F (c • w) y := fun d hd => by
  obtain ⟨A, hA, hAe⟩ := h _ (mul_mem_defField F hc hd)
  exact ⟨A, hA, fun X hX => by
    rw [hAe X hX, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_smul, mul_smul, smul_comm]⟩

/-- The `y` with `RankOneAug' F w y`, inside `M₀`. -/
def rightSet (F : ClForm K n) (w : Matrix (Fin n) (Fin n) K) :
    AddSubgroup (Matrix (Fin n) (Fin n) K) where
  carrier := {y | y ∈ adjM0 F ∧ RankOneAug' F w y}
  zero_mem' := ⟨zero_mem _, fun c _ => by rw [smul_zero]; exact rankOneAug_zero F w⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun c hc => by
    rw [smul_add]; exact rankOneAug_add F (ha.2 c hc) (hb.2 c hc)⟩
  neg_mem' := fun ha => ⟨neg_mem ha.1, fun c hc => by
    rw [smul_neg]; exact rankOneAug_neg F (ha.2 c hc)⟩

/-- The `w` with `RankOneAug' F w y`, inside `M₀`. -/
def leftSet (F : ClForm K n) (y : Matrix (Fin n) (Fin n) K) :
    AddSubgroup (Matrix (Fin n) (Fin n) K) where
  carrier := {w | w ∈ adjM0 F ∧ RankOneAug' F w y}
  zero_mem' := ⟨zero_mem _, fun c _ => ⟨0, zero_mem _, fun X _ => by simp⟩⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun c hc =>
    rankOneAug_add_left F (ha.2 c hc) (hb.2 c hc)⟩
  neg_mem' := fun ha => ⟨neg_mem ha.1, fun c hc => rankOneAug_neg_left F (ha.2 c hc)⟩

/-- **`M₀` is uniserial** (`p ∣ n`): an invariant `K_i`-subspace of `M₀` not inside `K_i I` is
`M₀`, by the simplicity of `H` and the nonsplit bottom extension. -/
theorem uniserial (F : ClForm K n) (hV : F.Valid) (hn : 0 < n)
    (hsimp : IsSimpleAdd (conjRep F) (adjM0 F) (scalM F))
    (hns : ¬SplitsAdd (conjRep F) (adjM0 F) (scalM F))
    {Y : AddSubgroup (Matrix (Fin n) (Fin n) K)} (hYN : Y ≤ adjM0 F) (hY : IsInv (conjRep F) Y)
    (hYk : ∀ c ∈ defField F, ∀ y ∈ Y, c • y ∈ Y) {y₁ : Matrix (Fin n) (Fin n) K} (hy₁ : y₁ ∈ Y)
    (hy₁S : y₁ ∉ scalM F) : adjM0 F ≤ Y := by
  have hsup : Y ⊔ scalM F = adjM0 F := by
    rcases hsimp.simple (Y ⊔ scalM F) le_sup_right (sup_le hYN hsimp.lt.le)
      (isInv_sup _ hY hsimp.invP) with h | h
    · exact absurd (h ▸ AddSubgroup.mem_sup_left hy₁) hy₁S
    · exact h
  have hSY : scalM F ≤ Y := by
    by_contra hcon
    have hbot : Y ⊓ scalM F = ⊥ := by
      rw [eq_bot_iff]
      rintro s ⟨hsY, hsS⟩
      rw [AddSubgroup.mem_bot]
      by_contra hs0
      apply hcon
      intro x hx
      obtain ⟨hsM, c, rfl⟩ := (mem_scalM F).1 hsS
      obtain ⟨-, d, rfl⟩ := (mem_scalM F).1 hx
      have hc : c ∈ defField F := mem_defField_of_scalar F hV hn hsM
      have hd : d ∈ defField F := mem_defField_of_scalar F hV hn ((mem_scalM F).1 hx).1
      have hc0 : c ≠ 0 := fun h => hs0 (by rw [h, map_zero])
      have e : Matrix.scalar (Fin n) d = (d * c⁻¹) • Matrix.scalar (Fin n) c := by
        rw [← scalar_mul_eq_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
      rw [e]
      exact hYk _ (mul_mem_defField F hd (inv_mem_defField F hc)) _ hsY
    exact hns ⟨Y, hY, hYN, hbot, hsup⟩
  rw [← hsup]
  exact sup_le le_rfl hSY


theorem smul_mem_adjM0 (F : ClForm K n) {c : K} (hc : c ∈ defField F)
    {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ adjM0 F) : c • X ∈ adjM0 F :=
  (mem_adjM0 F).2 ⟨smul_mem_adjM F hc hX.1, by rw [trace_smul, ((mem_adjM0 F).1 hX).2, smul_zero]⟩

/-- **Spreading a rank-one operator** (`family:odd-image`, the full row and column blocks): if
`X ↦ tr(y₀ X) c y₀` is attained for one `y₀ ∈ M₀ \ K_i I` and all `c ∈ K_i`, then so is
`X ↦ tr(w X) y` for all `w, y ∈ M₀`. Left and right multiplication by the group move `y` and `w`
inside `M₀`, which is uniserial (`uniserial`). -/
theorem rankOneAug'_all (F : ClForm K n) (hV : F.Valid) (hn : 0 < n)
    (hsimp : IsSimpleAdd (conjRep F) (adjM0 F) (scalM F))
    (hns : ¬SplitsAdd (conjRep F) (adjM0 F) (scalM F))
    {y₀ : Matrix (Fin n) (Fin n) K} (hy₀ : y₀ ∈ adjM0 F) (hy₀S : y₀ ∉ scalM F)
    (h₀ : RankOneAug' F y₀ y₀) {w y : Matrix (Fin n) (Fin n) K} (hw : w ∈ adjM0 F)
    (hy : y ∈ adjM0 F) : RankOneAug' F w y := by
  have hR : adjM0 F ≤ rightSet F y₀ :=
    uniserial F hV hn hsimp hns (fun x hx => hx.1)
      (fun g x hx => ⟨isInv_adjM0 F hV g x hx.1, fun c hc => by
        rw [← conjRep_smul]; exact rankOneAug_conj F g (hx.2 c hc)⟩)
      (fun c hc x hx => ⟨smul_mem_adjM0 F hc hx.1, rankOneAug'_smul F hc hx.2⟩)
      (show y₀ ∈ rightSet F y₀ from ⟨hy₀, h₀⟩) hy₀S
  have hL : adjM0 F ≤ leftSet F y :=
    uniserial F hV hn hsimp hns (fun x hx => hx.1)
      (fun g x hx => ⟨isInv_adjM0 F hV g x hx.1, fun c hc =>
        rankOneAug_conj_left F hV g (hx.2 c hc)⟩)
      (fun c hc x hx => ⟨smul_mem_adjM0 F hc hx.1, rankOneAug'_smul_left F hc hx.2⟩)
      (show y₀ ∈ leftSet F y from ⟨hy₀, (hR hy).2⟩) hy₀S
  exact (hL hw).2


theorem trace_single_one_mul (i j : Fin n) (X : Matrix (Fin n) (Fin n) K) :
    trace (Matrix.single j i (1 : K) * X) = X i j := by
  rw [trace_single_mul, one_smul]

theorem sum_single_smul (X : Matrix (Fin n) (Fin n) K) :
    X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : K) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [Matrix.smul_single, smul_eq_mul, mul_one]

/-- **Dual families for the trace form, `K`-linear projection** (`SL`, `Sp`, `O`): if `P` is a
`K`-linear projection onto `M` with `tr(P(Z) X) = tr(Z X)` on `M`, then `X = Σ tr(w_k X) z_k` on
`M` for `w = P(E_{ji})`, `z = P(E_{ij})`. -/
theorem dual_family_lin (M : AddSubgroup (Matrix (Fin n) (Fin n) K))
    (P : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K) (hPK : ∀ (c : K) Z, P (c • Z) = c • P Z)
    (hPM : ∀ X ∈ M, P X = X) (hPmem : ∀ Z, P Z ∈ M)
    (hPtr : ∀ Z, ∀ X ∈ M, trace (P Z * X) = trace (Z * X)) :
    ∃ (ι : Type) (_ : Fintype ι) (w z : ι → Matrix (Fin n) (Fin n) K), (∀ i, w i ∈ M ∧ z i ∈ M) ∧
      ∀ X ∈ M, X = ∑ i, trace (w i * X) • z i := by
  refine ⟨Fin n × Fin n, inferInstance, fun ij => P (Matrix.single ij.2 ij.1 1),
    fun ij => P (Matrix.single ij.1 ij.2 1), fun _ => ⟨hPmem _, hPmem _⟩, fun X hX => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [hPtr _ X hX, trace_single_one_mul]
  conv_lhs => rw [← hPM X hX, sum_single_smul X]
  simp only [map_sum, hPK]

/-- **Dual families for the trace form, Hermitian case** (`SU`): `P(Z) = (Z + Z*)/2` for a
`σ`-semilinear involutive adjoint, `σ θ = -θ ≠ 0`; the coefficients `tr(P(E_{ji}) X)` and
`tr(P(θ⁻¹ E_{ji}) X)` are the `K₀`-coordinates of `X_{ij} = α + θ β`. -/
theorem dual_family_herm (h2 : (2 : K) ≠ 0) (σ : K ≃+* K) (hσσ : ∀ c, σ (σ c) = c) {θ : K}
    (hθ : θ ≠ 0) (hσθ : σ θ = -θ)
    (adj : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K)
    (hsmul : ∀ (c : K) X, adj (c • X) = σ c • adj X) (hinv : ∀ X, adj (adj X) = X)
    (hmul : ∀ X Y, adj (X * Y) = adj Y * adj X) (htr : ∀ X, trace (adj X) = σ (trace X)) :
    ∃ (ι : Type) (_ : Fintype ι) (w z : ι → Matrix (Fin n) (Fin n) K),
      (∀ i, adj (w i) = w i ∧ adj (z i) = z i) ∧
      ∀ X, adj X = X → X = ∑ i, trace (w i * X) • z i := by
  set P : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K := fun Z => (2 : K)⁻¹ • (Z + adj Z)
  have hσ2 : σ 2 = 2 := map_ofNat σ 2
  have hP : ∀ Z, adj (P Z) = P Z := fun Z => by
    simp only [P, hsmul, map_add, hinv, map_inv₀, hσ2, add_comm]
  have hPtr : ∀ Z X, adj X = X → trace (P Z * X) = (2 : K)⁻¹ * (trace (Z * X) + σ (trace (Z * X))) :=
    fun Z X hX => by
      simp only [P, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, smul_eq_mul,
        trace_adj_mul (σ : K →+* K) adj hmul htr Z X hX]
      rfl
  have hPsmul : ∀ c Z, σ c = c → P (c • Z) = c • P Z := fun c Z hc => by
    simp only [P, hsmul, hc, smul_add, smul_smul, mul_comm c]
  refine ⟨Fin n × Fin n × Bool, inferInstance,
    fun x => P ((if x.2.2 then θ⁻¹ else 1) • Matrix.single x.2.1 x.1 1),
    fun x => P ((if x.2.2 then θ else 1) • Matrix.single x.1 x.2.1 1),
    fun _ => ⟨hP _, hP _⟩, fun X hX => ?_⟩
  rw [Fintype.sum_prod_type, Fintype.sum_congr _ _ (fun i => Fintype.sum_prod_type _)]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_smul, hPtr _ X hX, Matrix.smul_mul,
    trace_smul, trace_single_one_mul, smul_eq_mul]
  have hfix1 : ∀ x : K, σ ((2 : K)⁻¹ * (x + σ x)) = (2 : K)⁻¹ * (x + σ x) := fun x => by
    rw [map_mul, map_add, hσσ, map_inv₀, hσ2, add_comm]
  have hfix2 : ∀ x : K, σ ((2 : K)⁻¹ * (θ⁻¹ * x + σ (θ⁻¹ * x))) =
      (2 : K)⁻¹ * (θ⁻¹ * x + σ (θ⁻¹ * x)) := fun x => hfix1 _
  simp only [← hPsmul _ _ (hfix1 _), smul_smul]
  have key : ∀ x : K, (2 : K)⁻¹ * (θ⁻¹ * x + σ (θ⁻¹ * x)) * θ + (2 : K)⁻¹ * (x + σ x) = x := by
    intro x
    rw [map_mul, map_inv₀, hσθ]
    field_simp
    ring
  have hPadd : ∀ A B, P (A + B) = P A + P B := fun A B => by
    simp only [P, map_add, smul_add]; abel
  have hPsum : ∀ (s : Finset (Fin n)) (f : Fin n → Matrix (Fin n) (Fin n) K),
      P (∑ j ∈ s, f j) = ∑ j ∈ s, P (f j) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [P]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hPadd, ih]
  conv_lhs => rw [show X = P X by simp only [P, hX, ← two_smul K X, smul_smul,
    inv_mul_cancel₀ h2, one_smul], sum_single_smul X]
  rw [hPsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hPsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hPadd, ← add_smul]
  congr 2
  simp only [one_mul]
  linear_combination -(key (X i j))


/-- `dual_family_lin` for the fixed points of a `K`-linear involutive anti-automorphism
preserving the trace, with `P(Z) = (Z + Z*)/2`. -/
theorem dual_family_adj (h2 : (2 : K) ≠ 0) (M : AddSubgroup (Matrix (Fin n) (Fin n) K))
    (adj : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K) (hM : ∀ X, X ∈ M ↔ adj X = X)
    (hsmul : ∀ (c : K) X, adj (c • X) = c • adj X) (hinv : ∀ X, adj (adj X) = X)
    (hmul : ∀ X Y, adj (X * Y) = adj Y * adj X) (htr : ∀ X, trace (adj X) = trace X) :
    ∃ (ι : Type) (_ : Fintype ι) (w z : ι → Matrix (Fin n) (Fin n) K), (∀ i, w i ∈ M ∧ z i ∈ M) ∧
      ∀ X ∈ M, X = ∑ i, trace (w i * X) • z i := by
  refine dual_family_lin M
    { toFun := fun Z => (2 : K)⁻¹ • (Z + adj Z)
      map_zero' := by simp
      map_add' := fun A B => by simp only [map_add, smul_add]; abel }
    (fun c Z => by simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, hsmul, smul_add, smul_comm c])
    (fun X hX => by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, (hM X).1 hX, ← two_smul K X, smul_smul,
        inv_mul_cancel₀ h2, one_smul])
    (fun Z => (hM _).2 (by simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, hsmul, map_add, hinv,
      add_comm]))
    (fun Z X hX => by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.smul_mul, Matrix.add_mul,
        trace_smul, trace_add, trace_adj_mul (RingHom.id K) adj hmul htr Z X ((hM X).1 hX),
        RingHom.id_apply, ← two_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul])

/-- **Dual families for the trace form on `M`**: `X = Σ_k tr(w_k X) z_k` for `X ∈ M`, with
`w_k, z_k ∈ M`. -/
theorem dual_family (h2 : (2 : K) ≠ 0) (F : ClForm K n) (hV : F.Valid) :
    ∃ (ι : Type) (_ : Fintype ι) (w z : ι → Matrix (Fin n) (Fin n) K),
      (∀ i, w i ∈ adjM F ∧ z i ∈ adjM F) ∧ ∀ X ∈ adjM F, X = ∑ i, trace (w i * X) • z i := by
  have hid : ∀ X : Matrix (Fin n) (Fin n) K, X.map (RingHom.id K) = X := fun X => by ext; rfl
  cases F with
  | linear =>
    exact dual_family_lin _ (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => AddSubgroup.mem_top _) (fun _ _ _ => rfl)
  | unitary σ H =>
    obtain ⟨hσ, hσσ, hH, hdet⟩ := id hV
    obtain ⟨θ, hθ, hσθ⟩ := exists_skew_of_ne σ hσ hσσ
    have hadj : ∀ X, X ∈ adjM (.unitary σ H) ↔ formAdjHom (σ : K →+* K) H X = X := fun X => by
      rw [adjM, mem_fixedOf]; rfl
    obtain ⟨ι, hι, w, z, hwz, hX⟩ := dual_family_herm h2 σ hσσ hθ hσθ (formAdjHom (σ : K →+* K) H)
      (formAdjHom_smul _ H) (formAdjHom_inv _ hσσ H hdet 1 (one_mul 1) (by rw [one_smul]; exact hH))
      (formAdjHom_mul _ H hdet) (formAdjHom_trace _ H hdet)
    exact ⟨ι, hι, w, z, fun i => ⟨(hadj _).2 (hwz i).1, (hadj _).2 (hwz i).2⟩,
      fun X hXM => hX X ((hadj X).1 hXM)⟩
  | symplectic J =>
    obtain ⟨hskew, -, hdet⟩ := id hV
    refine dual_family_adj h2 _ (formAdjHom (RingHom.id K) J) (fun X => ?_)
      (fun c X => by rw [formAdjHom_smul, RingHom.id_apply])
      (formAdjHom_inv _ (fun _ => rfl) J hdet (-1) (by norm_num)
        (by rw [hid, hskew, neg_one_smul]))
      (formAdjHom_mul _ J hdet) (fun X => by rw [formAdjHom_trace _ J hdet, RingHom.id_apply])
    rw [adjM, mem_fixedOf, formAdjHom_apply, hid]; rfl
  | orthogonal Q =>
    have hdet := isUnit_polarMat_det Q hV
    refine dual_family_adj h2 _ (formAdjHom (RingHom.id K) (polarMat Q)) (fun X => ?_)
      (fun c X => by rw [formAdjHom_smul, RingHom.id_apply])
      (formAdjHom_inv _ (fun _ => rfl) (polarMat Q) hdet 1 (one_mul 1)
        (by rw [hid, one_smul]; exact pm_transpose Q))
      (formAdjHom_mul _ _ hdet) (fun X => by rw [formAdjHom_trace _ _ hdet, RingHom.id_apply])
    rw [adjM, mem_fixedOf, formAdjHom_apply, hid]; rfl


/-- The trace form on `M` takes values in the defining field. -/
theorem trace_mul_mem_defField (h2 : (2 : K) ≠ 0) (F : ClForm K n) (hV : F.Valid)
    {w X : Matrix (Fin n) (Fin n) K} (hw : w ∈ adjM F) (hX : X ∈ adjM F) :
    trace (w * X) ∈ defField F := by
  have h := trace_mem_defField F hV (jordan_mem_adjM F hV hw hX)
  rw [trace_add, trace_mul_comm X w, ← two_mul] at h
  cases F with
  | unitary σ H =>
    change σ (2 * trace (w * X)) = 2 * trace (w * X) at h
    change σ (trace (w * X)) = trace (w * X)
    rw [map_mul, map_ofNat] at h
    exact mul_left_cancel₀ h2 h
  | _ => trivial

/-- **Assembly of the single-chain algebra from rank-one operators**: if every
`X ↦ tr(w X) y` (`w, y ∈ M₀`) is attained on `M` by the augmentation ideal, so is every chain
block `a`: by `dual_family`, `a(X) = Σ_k tr(w_k' X) a(z_k)` with `w_k' = w_k - tr(w_k) t ∈ M₀`
(`tr t = 1`), since `a` kills `I`. -/
theorem surj_of_rankOne (h2 : (2 : K) ≠ 0) (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hall : ∀ w ∈ adjM0 F, ∀ y ∈ adjM0 F, RankOneAug F w y)
    (a : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K) (ha : IsChainBlock F a) :
    ∃ A ∈ conjAugIdeal F, ∀ X ∈ adjM F, A X = a X := by
  obtain ⟨ι, hι, w, z, hwz, hX⟩ := dual_family h2 F hV
  obtain ⟨e, he, het⟩ := exists_trace_ne_zero h2 F hV hS
  have hte : trace e ∈ defField F := trace_mem_defField F hV he
  set t := (trace e)⁻¹ • e
  have ht : t ∈ adjM F := smul_mem_adjM F (inv_mem_defField F hte) he
  have htt : trace t = 1 := by rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ het]
  have h1 : (1 : Matrix (Fin n) (Fin n) K) ∈ adjM F := by
    simpa using scalar_mem_adjM F hV (one_mem_defField F)
  have h1S : (1 : Matrix (Fin n) (Fin n) K) ∈ scalM F :=
    (mem_scalM F).2 ⟨h1, 1, by simp⟩
  have htr : ∀ i, trace (w i) ∈ defField F := fun i => trace_mem_defField F hV (hwz i).1
  set w' := fun i => w i - trace (w i) • t
  have hw' : ∀ i, w' i ∈ adjM0 F := fun i => (mem_adjM0 F).2
    ⟨sub_mem (hwz i).1 (smul_mem_adjM F (htr i) ht), by
      rw [trace_sub, trace_smul, htt, smul_eq_mul, mul_one, sub_self]⟩
  have hlin : ∀ X ∈ adjM F, a X = ∑ i, trace (w i * X) • a (z i) := fun X hXM => by
    conv_lhs => rw [hX X hXM]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      ha.1 _ (trace_mul_mem_defField h2 F hV (hwz i).1 hXM) _ (hwz i).2
  have ha1 : ∑ i, trace (w i) • a (z i) = 0 := by
    have := hlin 1 h1
    simp only [Matrix.mul_one] at this
    rw [← this]
    exact ha.2.1 _ h1S
  choose A hA hAe using fun i => hall (w' i) (hw' i) (a (z i)) (ha.2.2 _ (hwz i).2)
  refine ⟨∑ i, A i, sum_mem fun i _ => hA i, fun X hXM => ?_⟩
  rw [LinearMap.sum_apply, hlin X hXM]
  simp only [hAe _ X hXM, w', Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, sub_smul,
    Finset.sum_sub_distrib, smul_eq_mul, mul_smul]
  simp only [smul_comm _ (trace (t * X)) (a _), ← Finset.smul_sum, ha1, smul_zero, sub_zero]


end Surj

section Coeffs

variable {D W K : Type*} [Group D] [AddCommGroup W] [Field K] [Module K W]

/-- Absolute irreducibility, uniformly: a `K`-linear `φ` preserving `N` and `P` agrees on `N`
modulo `P` with one combination `Σ d_g ρ(g)`. -/
theorem coeffs_of_absIrred (ρ : Representation K D W) {N P : Submodule K W}
    (h : Cited.IsAbsIrredSubquot ρ N P) (φ : Module.End K W) (hφN : ∀ x ∈ N, φ x ∈ N)
    (hφP : ∀ x ∈ P, φ x ∈ P) : ∃ d : D →₀ K, ∀ x ∈ N, (d.sum fun g a => a • ρ g x) - φ x ∈ P := by
  obtain ⟨-, -, -, hall⟩ := h
  obtain ⟨a, ha, hax⟩ := hall φ hφN hφP
  obtain ⟨d, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ha
  refine ⟨d, fun x hx => ?_⟩
  convert hax x hx using 2
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]

omit [Group D] in
/-- The averaged coefficients `(d_g + σ(d_g))/2`. -/
noncomputable def descentCoeffs (σ : K ≃+* K) (d : D →₀ K) : D →₀ K :=
  d.mapRange (fun a => (2 : K)⁻¹ * (a + σ a)) (by simp)

omit [Group D] in
theorem descentCoeffs_fixed (σ : K ≃+* K) (hσσ : ∀ c, σ (σ c) = c) (d : D →₀ K) (g : D) :
    σ (descentCoeffs σ d g) = descentCoeffs σ d g := by
  simp only [descentCoeffs, Finsupp.mapRange_apply, map_mul, map_add, hσσ, map_inv₀, map_ofNat]
  ring

/-- **Uniform descent** (as `trans_descent`, with explicit averaged coefficients): if
`Σ d_g ρ(g) x ≡ y` modulo `P` for `adj`-fixed `x`, `y`, the averaged coefficients do the same. -/
theorem descentCoeffs_spec (ρ : Representation ℤ D W)
    (σ : K ≃+* K) (h2 : (2 : K) ≠ 0) (adj : W →+ W) (hadj_smul : ∀ (c : K) x, adj (c • x) = σ c • adj x)
    (hadj_ρ : ∀ g x, adj (ρ g x) = ρ g (adj x)) {P : AddSubgroup W}
    (hPadj : ∀ x ∈ P, adj x ∈ P) (hP2 : ∀ x ∈ P, (2 : K)⁻¹ • x ∈ P) (d : D →₀ K) {x y : W}
    (hx : adj x = x) (hy : adj y = y) (h : (d.sum fun g a => a • ρ g x) - y ∈ P) :
    ((descentCoeffs σ d).sum fun g a => a • ρ g x) - y ∈ P := by
  set z := (d.sum fun g a => a • ρ g x) - y
  have hadjz : adj z = (d.sum fun g a => σ a • ρ g x) - y := by
    simp only [z, map_sub, hy, map_finsuppSum, hadj_smul, hadj_ρ, hx]
  have e2 : (2 : K) • (((descentCoeffs σ d).sum fun g a => a • ρ g x) - y) = z + adj z := by
    rw [hadjz]
    simp only [z, descentCoeffs]
    rw [Finsupp.sum_mapRange_index (h := fun g a => a • ρ g x) (fun g => zero_smul K (ρ g x))]
    simp only [Finsupp.sum, smul_sub, Finset.smul_sum, smul_smul, ← mul_assoc,
      mul_inv_cancel₀ h2, one_mul, add_smul, Finset.sum_add_distrib, two_smul]
    abel
  have e : ((descentCoeffs σ d).sum fun g a => a • ρ g x) - y = (2 : K)⁻¹ • (z + adj z) := by
    rw [← e2, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [e]
  exact hP2 _ (add_mem h (hPadj _ h))

end Coeffs

section Surj2

variable {K : Type} [Field K] {n : ℕ}

/-- The rank-one `K`-linear operator `Y ↦ tr(w Y) v`. -/
noncomputable def rankOneEnd (w v : Matrix (Fin n) (Fin n) K) : Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun Y := trace (w * Y) • v
  map_add' Y Y' := by rw [Matrix.mul_add, trace_add, add_smul]
  map_smul' c Y := by rw [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_smul]; rfl

theorem rankOneEnd_apply (w v Y : Matrix (Fin n) (Fin n) K) : rankOneEnd w v Y = trace (w * Y) • v :=
  rfl

/-- **The full matrix algebra on `H` over the defining field, for one rank-one operator**
(`family:odd-image`; cited absolute irreducibility `hf.adjoint`, `hf.formAdjoint`, with descent to
the Hermitian matrices for `SU`): for `w, v ∈ M₀`, one combination `Σ d_g ρ(g)` with coefficients
in the defining field acts on `M₀` as `Y ↦ tr(w Y) v` modulo scalars. -/
theorem absIrr_coeffs {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (h2 : (2 : K) ≠ 0)
    (F : ClForm K n) (hV : F.Valid) (hf : OddFactorFacts p F) {w v : Matrix (Fin n) (Fin n) K}
    (hw : w ∈ adjM0 F) (hv : v ∈ adjM0 F) :
    ∃ d : F.derived →₀ K, (∀ g, d g ∈ defField F) ∧ ∀ Y ∈ adjM0 F, ∃ s : K,
      (d.sum fun g a => a • conjRep F g Y) - trace (w * Y) • v = Matrix.scalar (Fin n) s := by
  have hP0 : ∀ Y ∈ (Cited.traceZeroSub ⊓ Cited.scalarLine : Submodule K (Matrix (Fin n) (Fin n) K)),
      rankOneEnd w v Y = 0 := by
    intro Y hY
    rw [Submodule.mem_inf, mem_scalarLine] at hY
    obtain ⟨-, c, rfl⟩ := hY
    rw [rankOneEnd_apply, trace_mul_scalar_of_mem F hw, zero_smul]
  have hsum : ∀ (d : F.derived →₀ K) Y, (d.sum fun g a => a • Cited.clPairRep p F 0 false 0 true g Y) =
      d.sum fun g a => a • conjRep F g Y := fun d Y => by simp only [clPairRep_zero]
  have hscal : ∀ X ∈ (Cited.traceZeroSub ⊓ Cited.scalarLine : Submodule K (Matrix (Fin n) (Fin n) K)),
      ∃ s, X = Matrix.scalar (Fin n) s := fun X hX => by
    obtain ⟨c, hc⟩ := (mem_scalarLine.1 (Submodule.mem_inf.1 hX).2)
    exact ⟨c, hc.symm⟩
  cases F with
  | linear =>
    obtain ⟨d, hd⟩ := coeffs_of_absIrred _ (hf.adjoint (Or.inl rfl) 0 false) (rankOneEnd w v)
      (fun Y _ => by rw [mem_traceZeroSub, rankOneEnd_apply, trace_smul, ((mem_adjM0 _).1 hv).2, smul_zero])
      (fun Y hY => by rw [hP0 Y hY]; exact zero_mem _)
    refine ⟨d, fun _ => trivial, fun Y hY => ?_⟩
    rw [← hsum]
    exact hscal _ (hd Y (mem_traceZeroSub.2 hY.2))
  | symplectic J =>
    have hinv : ∀ g, ((Cited.clBasicHom p (.symplectic J) 0 false g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)ᵀ * J *
        ((Cited.clBasicHom p (.symplectic J) 0 false g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = J := fun g => by
      have hg : (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J *
          ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = J := g.2
      simpa [Cited.clBasicHom, twistDualHom, twistHom] using hg
    have hN : ∀ X, X ∈ (LinearMap.ker (Cited.formAdjEnd J - 1) ⊓ Cited.traceZeroSub :
        Submodule K (Matrix (Fin n) (Fin n) K)) ↔ X ∈ adjM0 (.symplectic J) := fun X => by
      rw [Submodule.mem_inf, mem_formAdjKer, mem_traceZeroSub, mem_adjM0, adjM, mem_fixedOf]
      rfl
    obtain ⟨d, hd⟩ := coeffs_of_absIrred _ (hf.formAdjoint (Or.inl ⟨J, rfl⟩) 0 false J hV.2.2 hinv).1
      (rankOneEnd w v) (fun Y _ => (hN _).2 (by rw [rankOneEnd_apply]; exact smul_mem_adjM0 (.symplectic J) (c := trace (w * Y)) trivial hv))
      (fun Y hY => by rw [hP0 Y ⟨hY.1.2, hY.2⟩]; exact zero_mem _)
    refine ⟨d, fun _ => trivial, fun Y hY => ?_⟩
    rw [← hsum]
    obtain ⟨h1, h2'⟩ := Submodule.mem_inf.1 (hd Y ((hN Y).2 hY))
    exact hscal _ ⟨h1.2, h2'⟩
  | orthogonal Q =>
    have hinv : ∀ g, ((Cited.clBasicHom p (.orthogonal Q) 0 false g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)ᵀ * polarMat Q *
        ((Cited.clBasicHom p (.orthogonal Q) 0 false g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = polarMat Q := fun g => by
      have hg := polarMat_isometry Q g (ClForm.derived_le_full _ g.2)
      simpa [Cited.clBasicHom, twistDualHom, twistHom] using hg
    have hN : ∀ X, X ∈ (LinearMap.ker (Cited.formAdjEnd (polarMat Q) - 1) ⊓ Cited.traceZeroSub :
        Submodule K (Matrix (Fin n) (Fin n) K)) ↔ X ∈ adjM0 (.orthogonal Q) := fun X => by
      rw [Submodule.mem_inf, mem_formAdjKer, mem_traceZeroSub, mem_adjM0, adjM, mem_fixedOf]
      rfl
    obtain ⟨d, hd⟩ := coeffs_of_absIrred _ (hf.formAdjoint (Or.inr ⟨Q, rfl⟩) 0 false (polarMat Q)
      (isUnit_polarMat_det Q hV) hinv).1
      (rankOneEnd w v) (fun Y _ => (hN _).2 (by rw [rankOneEnd_apply]; exact smul_mem_adjM0 (.orthogonal Q) (c := trace (w * Y)) trivial hv))
      (fun Y hY => by rw [hP0 Y ⟨hY.1.2, hY.2⟩]; exact zero_mem _)
    refine ⟨d, fun _ => trivial, fun Y hY => ?_⟩
    rw [← hsum]
    obtain ⟨h1, h2'⟩ := Submodule.mem_inf.1 (hd Y ((hN Y).2 hY))
    exact hscal _ ⟨h1.2, h2'⟩
  | unitary σ H =>
    obtain ⟨-, hσσ, hH, hdet⟩ := id hV
    obtain ⟨d, hd⟩ := coeffs_of_absIrred _ (hf.adjoint (Or.inr ⟨σ, H, rfl⟩) 0 false) (rankOneEnd w v)
      (fun Y _ => by rw [mem_traceZeroSub, rankOneEnd_apply, trace_smul, ((mem_adjM0 _).1 hv).2, smul_zero])
      (fun Y hY => by rw [hP0 Y hY]; exact zero_mem _)
    set adj := formAdjHom (σ : K →+* K) H
    have hadj : ∀ X, X ∈ adjM (.unitary σ H) ↔ adj X = X := fun X => by
      rw [adjM, mem_fixedOf]; rfl
    let Psc : AddSubgroup (Matrix (Fin n) (Fin n) K) :=
      (Matrix.scalar (Fin n) : K →+* Matrix (Fin n) (Fin n) K).toAddMonoidHom.range
    refine ⟨descentCoeffs σ d, fun g => descentCoeffs_fixed σ hσσ d g, fun Y hY => ?_⟩
    have hYP := hd Y (mem_traceZeroSub.2 hY.2)
    rw [Bool.not_false, hsum] at hYP
    obtain ⟨s, hs⟩ := hscal _ hYP
    have key := descentCoeffs_spec (P := Psc) (conjRep (.unitary σ H)) σ h2 adj
      (formAdjHom_smul _ H) (fun g X => by
        rw [conjRep_apply', conjRep_apply']
        exact formAdj_conj_eq (σ : K →+* K) H hdet g g.2.1 X)
      (fun X hX => by
        obtain ⟨c, rfl⟩ := hX
        exact ⟨σ c, (formAdjHom_scalar (σ : K →+* K) H hdet c).symm⟩)
      (fun X hX => by
        obtain ⟨c, rfl⟩ := hX
        exact ⟨(2 : K)⁻¹ * c, scalar_mul_eq_smul _ _⟩)
      d ((hadj Y).1 hY.1) (by
        show adj (trace (w * Y) • v) = _
        rw [formAdjHom_smul, (hadj v).1 hv.1]
        congr 1
        exact trace_mul_mem_defField h2 _ hV hw.1 hY.1) ⟨s, hs.symm⟩
    obtain ⟨s', hs'⟩ := key
    exact ⟨s', hs'.symm⟩


/-- **A rank-one operator from the root element** (`family:odd-image`): for `y₀ = N v N`
(`rootData`), every `X ↦ tr(y₀ X) c y₀` (`c ∈ K_i`) is attained on `M` by the augmentation ideal,
as `Σ_g (c_g B) ρ(g) B` with `B X = N X N`, where `Σ_g c_g ρ(g)` acts on `M₀` as
`Y ↦ tr(v Y) c v` modulo scalars (`absIrr_coeffs`) and `B` kills the scalars. -/
theorem rankOne_root {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (h2 : (2 : K) ≠ 0)
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (hf : OddFactorFacts p F) :
    ∃ y₀ ∈ adjM0 F, y₀ ∉ scalM F ∧ RankOneAug' F y₀ y₀ := by
  obtain ⟨Nm, hN, hfour, v, hv, hvt⟩ := rootData h2 F hV hS
  have hB0 : ∀ X ∈ adjM F, Nm * X * Nm ∈ adjM0 F := by
    intro X hX
    obtain ⟨g₁, g₂, g₃, h⟩ := hfour 1 (one_mem_defField F)
    refine (mem_adjM0 F).2 ⟨?_, ?_⟩
    · rw [← one_smul K (Nm * X * Nm), ← h X]
      exact add_mem (sub_mem (sub_mem (conjRep_mem_adjM F hV g₁ hX) (conjRep_mem_adjM F hV g₂ hX))
        (conjRep_mem_adjM F hV g₃ hX)) hX
    · rw [Matrix.trace_mul_cycle, hN, Matrix.zero_mul, trace_zero]
  have hNv : Nm * v * Nm ∈ adjM0 F := hB0 v hv.1
  have hNvP : Nm * v * Nm ∉ scalM F := by
    intro hs
    obtain ⟨-, d, hd⟩ := (mem_scalM F).1 hs
    rw [← hd, trace_mul_scalar_of_mem F hv] at hvt
    exact hvt rfl
  refine ⟨Nm * v * Nm, hNv, hNvP, fun c hc => ?_⟩
  obtain ⟨d, hdk, hd⟩ := absIrr_coeffs h2 F hV hf hv (smul_mem_adjM0 F hc hv)
  choose g₁ g₂ g₃ hg using fun g => hfour (d g) (hdk g)
  obtain ⟨b₁, b₂, b₃, hb⟩ := hfour 1 (one_mem_defField F)
  set T : F.derived → Module.End ℤ (Matrix (Fin n) (Fin n) K) := fun g =>
    conjRep F (g₁ g) - conjRep F (g₂ g) - conjRep F (g₃ g) + 1
  set B : Module.End ℤ (Matrix (Fin n) (Fin n) K) :=
    conjRep F b₁ - conjRep F b₂ - conjRep F b₃ + 1
  have hT : ∀ g X, T g X = d g • (Nm * X * Nm) := fun g X => by
    simp only [T, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self]
    exact hg g X
  have hBX : ∀ X, B X = Nm * X * Nm := fun X => by
    simp only [B, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self]
    rw [hb X, one_smul]
  refine ⟨∑ g ∈ d.support, T g * conjRep F g * B, sum_mem fun g _ =>
    aug_mul_envFp F (aug_mul_right F g (four_mem_aug F _ _ _)) (four_mem_envFp _ _ _ _),
    fun X hX => ?_⟩
  obtain ⟨s, hs⟩ := hd (Nm * X * Nm) (hB0 X hX)
  have e1 : (∑ g ∈ d.support, T g * conjRep F g * B) X =
      sandwich Nm (d.sum fun g a => a • conjRep F g (Nm * X * Nm)) := by
    rw [LinearMap.sum_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hT, hBX, sandwich_apply, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [e1, ← sub_add_cancel (d.sum fun g a => a • conjRep F g (Nm * X * Nm))
    (trace (v * (Nm * X * Nm)) • c • v), hs, map_add, sandwich_apply, sandwich_apply,
    Matrix.mul_assoc, (Matrix.scalar_commute s (fun r => Commute.all s r) Nm).eq,
    ← Matrix.mul_assoc, hN, Matrix.zero_mul, zero_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

/-- **`odd_image_singleChain_surj`, over a field** (`family:odd-image`). -/
theorem singleChain_surj' {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (hp : p ≠ 2)
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (hf : OddFactorFacts p F)
    (hsimp : IsSimpleAdd (conjRep F) (adjM0 F) (scalM F))
    (hns : ¬SplitsAdd (conjRep F) (adjM0 F) (scalM F))
    (a : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K) (ha : IsChainBlock F a) :
    ∃ A ∈ conjAugIdeal F, ∀ X ∈ adjM F, A X = a X := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero' hp
  have hn : 0 < n := by have := hS.1; omega
  obtain ⟨y₀, hy₀, hy₀S, h₀⟩ := rankOne_root h2 F hV hS hf
  refine surj_of_rankOne h2 F hV hS (fun w hw y hy => ?_) a ha
  have := rankOneAug'_all F hV hn hsimp hns hy₀ hy₀S h₀ hw hy 1 (one_mem_defField F)
  rwa [one_smul] at this

end Surj2

end P6bOddImg

/-- **Step of `family:odd-image`: the single-chain algebra, equality** (`family:odd-image`;
proof of `family:odd-image`). Every block of `R` is attained on `M` by the augmentation ideal. Proved (P6,
`P6bOddImg.singleChain_surj'`, from the cited absolute irreducibility in `hf` and the simple,
nonsplit bottom of the chain `hc`), with explicit rank-one operators in place of the paper's
idempotent and corners: the root element of `P6bOddImg.rootData` and the full matrix algebra on
`H` over `K_i` give the rank-one operator `X ↦ tr(y₀ X) c y₀` for `y₀ = N v N` and every
`c ∈ K_i` (`P6bOddImg.rankOne_root`); left and right multiplication by the group spread it to all
`X ↦ tr(w X) y` with `w, y ∈ M₀`, because `M₀` is uniserial (`P6bOddImg.rankOneAug'_all`; the
trace form identifies the column direction with `M₀`, so the top extension is not used
separately); and every chain block is a sum of these (`P6bOddImg.surj_of_rankOne`, by dual
families for the trace form). -/
theorem odd_image_singleChain_surj {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (F : ClFactor p)
    (hV : F.form.Valid) (hS : F.form.Stable) (hf : OddFactorFacts p F.form) (hdiv : p ∣ F.n)
    (hc : ChainProps F.form (p ∣ F.n))
    (a : Matrix (Fin F.n) (Fin F.n) F.K →+ Matrix (Fin F.n) (Fin F.n) F.K)
    (ha : IsChainBlock F.form a) : ∃ A ∈ conjAugIdeal F.form, ∀ X ∈ adjM F.form, A X = a X :=
  P6bOddImg.singleChain_surj' hp F.form hV hS hf (hc.1 hdiv).2.2.1 (hc.1 hdiv).2.2.2.1 a ha

/-- **Step of `family:odd-image`: the single-chain algebra** (`family:odd-image`; proof of `family:odd-image`): the prime-field enveloping algebra on `M` is `F_p I + R`. The inclusion is
`augIdeal_isChainBlock` (proved: `ρ(g) - 1` is linear, kills the scalars and maps `M` into `M₀`);
the equality is `odd_image_singleChain_surj` (proved). Proved. -/
theorem odd_image_singleChain {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (F : ClFactor p)
    (hV : F.form.Valid) (hS : F.form.Stable) (hf : OddFactorFacts p F.form) (hdiv : p ∣ F.n)
    (hc : ChainProps F.form (p ∣ F.n)) : SingleChainAlgebra F.form := by
  intro a
  constructor
  · rintro ⟨A, hA, hAa⟩
    exact isChainBlock_congr F.form hAa (augIdeal_isChainBlock F.form hV hA)
  · exact odd_image_singleChain_surj hp F hV hS hf hdiv hc a

section JointAlgebra

variable {p t : ℕ} (Fs : Fin t → ClFactor p)

/-- The endomorphism `X ↦ Pi.single i (A (X i))` of `⊕_j Mat(n_j, K_j)`. -/
noncomputable def liftEnd (i : Fin t) :
    Module.End ℤ (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) →+
      Module.End ℤ (∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) where
  toFun A := LinearMap.single ℤ (fun j => Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) i ∘ₗ
    A ∘ₗ LinearMap.proj i
  map_zero' := by simp
  map_add' A B := by simp [LinearMap.add_comp, LinearMap.comp_add]

theorem liftEnd_apply (i : Fin t) (A : Module.End ℤ (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K))
    (X : ∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) :
    liftEnd Fs i A X = Pi.single i (A (X i)) := rfl

/-- Every element of the joint prime-field enveloping algebra of the product is a common integer
scalar plus one element of the augmentation ideal of each factor (`family:odd-image`: distinct
factors of the product act independently). -/
theorem envFp_jointConjRep_decomp {A : Module.End ℤ (∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)}
    (hA : A ∈ envFp (jointConjRep Fs)) :
    ∃ (c : ℤ) (As : ∀ i, Module.End ℤ (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)),
      (∀ i, As i ∈ conjAugIdeal (Fs i).form) ∧ ∀ X, A X = c • X + fun i => As i (X i) := by
  induction hA using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    refine ⟨1, fun i => conjRep (Fs i).form (g i) - 1,
      fun i => AddSubgroup.subset_closure ⟨g i, rfl⟩, fun X => ?_⟩
    funext i
    simp [jointConjRep]
  | zero => exact ⟨0, 0, fun i => zero_mem _, fun X => by funext i; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, As, hAs, h⟩ := hx
    obtain ⟨c', As', hAs', h'⟩ := hy
    refine ⟨c + c', As + As', fun i => add_mem (hAs i) (hAs' i), fun X => ?_⟩
    rw [LinearMap.add_apply, h, h']
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, LinearMap.add_apply, add_smul]
    abel
  | neg x _ hx =>
    obtain ⟨c, As, hAs, h⟩ := hx
    refine ⟨-c, -As, fun i => neg_mem (hAs i), fun X => ?_⟩
    rw [LinearMap.neg_apply, h]
    funext i
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, LinearMap.neg_apply, neg_smul]
    abel

/-- The lift of an element of the augmentation ideal of one factor lies in the joint prime-field
enveloping algebra: `ρ_i(g) - 1` is `ρ(g e_i) - ρ(1)`. -/
theorem liftEnd_mem (i : Fin t) {A : Module.End ℤ (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)}
    (hA : A ∈ conjAugIdeal (Fs i).form) : liftEnd Fs i A ∈ envFp (jointConjRep Fs) := by
  induction hA using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    have e : liftEnd Fs i (conjRep (Fs i).form g - 1) =
        jointConjRep Fs (Pi.mulSingle i g) - jointConjRep Fs 1 := by
      refine LinearMap.ext fun X => ?_
      funext j
      by_cases h : j = i
      · subst h
        simp [liftEnd_apply, jointConjRep]
      · simp [liftEnd_apply, jointConjRep, h]
    rw [e]
    exact sub_mem (AddSubgroup.subset_closure ⟨_, rfl⟩) (AddSubgroup.subset_closure ⟨_, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- **Step of `family:odd-image`: the joint algebra from the single chains** (`family:odd-image`). For distinct factors of the product `D = ∏ D_i`, the prime-field enveloping algebra on
`⊕_i M_i` is `F_p I + ⊕_i R_i` once each single-chain algebra is `F_p I + R_i`: the factors act
independently, so `ρ(g) - 1 = Σ_i (ρ_i(g_i) - 1)` and `ρ_i(g) - 1 = ρ(g e_i) - ρ(1)`. Proved. -/
theorem jointChainAlgebra_of_single (h : ∀ i, SingleChainAlgebra (Fs i).form) :
    JointChainAlgebra Fs := by
  intro T
  constructor
  · rintro ⟨A, hA, hAT⟩
    obtain ⟨c, As, hAs, hdec⟩ := envFp_jointConjRep_decomp Fs hA
    have hb : ∀ i, IsChainBlock (Fs i).form (As i).toAddMonoidHom := by
      intro i
      have hi := h i (As i).toAddMonoidHom
      exact hi.1 ⟨As i, hAs i, fun X _ => rfl⟩
    refine ⟨c, fun i => (As i).toAddMonoidHom, hb, fun X hX => ?_⟩
    rw [← hAT X hX, hdec X]
    rfl
  · rintro ⟨c, a, ha, hT⟩
    choose As hAs hAa using fun i => (h i (a i)).2 (ha i)
    have h1 : (1 : Module.End ℤ (∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)) ∈
        envFp (jointConjRep Fs) := AddSubgroup.subset_closure ⟨1, map_one _⟩
    refine ⟨c • 1 + ∑ i, liftEnd Fs i (As i), add_mem (zsmul_mem h1 c)
        (sum_mem fun i _ => liftEnd_mem Fs i (hAs i)), fun X hX => ?_⟩
    rw [hT X hX, LinearMap.add_apply, LinearMap.sum_apply]
    simp only [liftEnd_apply, LinearMap.smul_apply, one_apply_eq_self, Finset.univ_sum_single]
    congr 1
    funext i
    exact hAa i (X i) (hX i)

end JointAlgebra

/-! ## `family:chain-injectives` -/

/-- The field trace `Tr_{K/F_p} : K → F_p`. -/
noncomputable def trZ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : K →+ ZMod p :=
  letI := ZMod.algebra K p
  (Algebra.trace (ZMod p) K).toAddMonoidHom

/-- The defining field `K_i` of `M` as an additive subgroup of `K`: `K`, or `K₀ = K^σ`. -/
def defFieldSub {K : Type*} [Field K] {n : ℕ} : ClForm K n → AddSubgroup K
  | .unitary σ _ => ((σ : K →+* K).toAddMonoidHom - AddMonoidHom.id K).ker
  | _ => ⊤

/-- An element `θ` with `θ + σ(θ) = 1` (it exists for a nontrivial involution of a finite field;
`0` otherwise). -/
noncomputable def halfElt {K : Type*} [Field K] (σ : K ≃+* K) : K :=
  open _root_.Classical in if h : ∃ θ : K, θ + σ θ = 1 then Classical.choose h else 0

/-- `Tr_{K_i/F_p}` on the defining field: `Tr_{K/F_p}`, or for a unitary factor
`Tr_{K₀/F_p}(c) = Tr_{K/F_p}(θ c)` on `K₀` (`θ + σ θ = 1`). -/
noncomputable def trDef {p : ℕ} [Fact p.Prime] (F : ClFactor p) : F.K →+ ZMod p :=
  match F.form with
  | .unitary σ _ => (trZ p F.K).comp (AddMonoidHom.mulLeft (halfElt σ))
  | _ => trZ p F.K

/-- The trace denominator `P_* = {(c_i I)_i : c_i ∈ K_i, Σ_i Tr_{K_i/F_p}(c_i) = 0}`
(`family:chain-injectives`). -/
noncomputable def traceDen {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) :
    AddSubgroup (∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) :=
  (AddSubgroup.pi Set.univ (fun i => defFieldSub (Fs i).form) ⊓
      (∑ i, (trDef (Fs i)).comp (Pi.evalAddMonoidHom (fun i => (Fs i).K) i)).ker).map
    { toFun := fun c i => Matrix.scalar (Fin (Fs i).n) (c i)
      map_zero' := by ext i : 1; simp
      map_add' := fun c c' => by ext i : 1; simp }

/-- The subgroup of `⊕_j Mat(n_j, K_j)` that is `S` in the `i`-th summand and `0` elsewhere. -/
def atIdx {p t : ℕ} (Fs : Fin t → ClFactor p) (i : Fin t)
    (S : AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)) :
    AddSubgroup (∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) :=
  AddSubgroup.pi Set.univ fun j => if h : j = i then h ▸ S else ⊥

/-- The injective modules of the joint chain algebra (`family:chain-injectives`), all factors with a
nonsplit chain:

1. each `M_i/K_i I` is injective over the enveloping algebra, with essential simple socle
   `H_i = M_{i,0}/K_i I` (every invariant subgroup strictly above `K_i I` contains `M_{i,0}`);
2. the single trivial-type injective is `(⊕_i M_i)/P_*`, with essential socle
   `(⊕_i K_i I)/P_*`;
3. these are submodules of full matrix modules `End(V_i)` modulo fixed scalar subspaces. -/
def ChainInjectives {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) : Prop :=
  let ρ := jointConjRep Fs
  let N := AddSubgroup.pi Set.univ fun i => adjM (Fs i).form
  (∀ i, IsAInjective ρ ρ (atIdx Fs i (adjM (Fs i).form)) (atIdx Fs i (scalM (Fs i).form)) ∧
    ∀ X : AddSubgroup (∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K), IsInv ρ X →
      atIdx Fs i (scalM (Fs i).form) < X → X ≤ atIdx Fs i (adjM (Fs i).form) →
      atIdx Fs i (adjM0 (Fs i).form) ≤ X) ∧
  (IsAInjective ρ ρ N (traceDen Fs) ∧
    ∀ X : AddSubgroup (∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K), IsInv ρ X →
      traceDen Fs < X → X ≤ N → AddSubgroup.pi Set.univ (fun i => scalM (Fs i).form) ≤ X) ∧
  (traceDen Fs ≤ fixedSub ρ ∧ ∀ i, scalM (Fs i).form ≤ fixedSub (conjRep (Fs i).form))

/-- Parts (1) and (2) of `ChainInjectives`: the injectivity and the essential socles. -/
def ChainInjectivesCore {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) : Prop :=
  let ρ := jointConjRep Fs
  let N := AddSubgroup.pi Set.univ fun i => adjM (Fs i).form
  (∀ i, IsAInjective ρ ρ (atIdx Fs i (adjM (Fs i).form)) (atIdx Fs i (scalM (Fs i).form)) ∧
    ∀ X : AddSubgroup (∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K), IsInv ρ X →
      atIdx Fs i (scalM (Fs i).form) < X → X ≤ atIdx Fs i (adjM (Fs i).form) →
      atIdx Fs i (adjM0 (Fs i).form) ≤ X) ∧
  (IsAInjective ρ ρ N (traceDen Fs) ∧
    ∀ X : AddSubgroup (∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K), IsInv ρ X →
      traceDen Fs < X → X ≤ N → AddSubgroup.pi Set.univ (fun i => scalM (Fs i).form) ≤ X)

/-- The trace denominator `P_*` consists of scalar tuples, fixed by conjugation. Proved. -/
theorem traceDen_le_fixedSub {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) :
    traceDen Fs ≤ fixedSub (jointConjRep Fs) := by
  intro x hx g
  obtain ⟨c, -, rfl⟩ := AddSubgroup.mem_map.1 hx
  funext i
  exact conjRep_scalar (Fs i).form (g i) (c i)

/-- Part (3) of `ChainInjectives` (the denominators are fixed scalar subspaces) holds, so
`ChainInjectives` follows from its parts (1) and (2). Proved. -/
theorem chainInjectives_of_core {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)
    (h : ChainInjectivesCore Fs) : ChainInjectives Fs :=
  ⟨h.1, h.2, traceDen_le_fixedSub Fs, fun i => scalM_le_fixedSub (Fs i).form⟩

/-! ## The essential socles of the chain injectives (P6, helpers in namespace `P6bOddImg`)

`family:chain-injectives`. With the single-chain algebras (`odd_image_singleChain`), the
joint enveloping algebra moves a vector of `M_i \ K_i I` to every element of `M_{i,0}` in the
summand `i` (`exists_envFp_move`, with the trace form, `exists_trace_ne`). Hence an invariant
subgroup strictly above `K_i I` in `M_i` contains `M_{i,0}` (`socle_single`), and one strictly
above `P_*` in `⊕_i M_i` contains `⊕_i K_i I` (`socle_trace`; the trace `Tr_{K_i/F_p}` does not
vanish on the defining field, `trDef_exists_ne`). -/

namespace P6bOddImg

section Socle

variable {p t : ℕ}

theorem mem_atIdx (Fs : Fin t → ClFactor p) (i : Fin t)
    (S : AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K))
    (x : ∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) :
    x ∈ atIdx Fs i S ↔ x i ∈ S ∧ ∀ j, j ≠ i → x j = 0 := by
  simp only [atIdx, AddSubgroup.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨by simpa using h i, fun j hj => ?_⟩
    simpa [hj] using h j
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · subst hj; simpa using h1
    · simp [hj, h2 j hj]

end Socle

section Field

variable {K : Type} [Field K] {n : ℕ}

/-- **The trace form detects `M` modulo the scalars**: for `x ∈ M \ K_i I` some `w ∈ M₀` has
`tr(w x) ≠ 0` (from the dual families of `dual_family`). -/
theorem exists_trace_ne (h2 : (2 : K) ≠ 0) (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    {x : Matrix (Fin n) (Fin n) K} (hx : x ∈ adjM F) (hxS : x ∉ scalM F) :
    ∃ w ∈ adjM0 F, trace (w * x) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ι, hι, w, z, hwz, hX⟩ := dual_family h2 F hV
  obtain ⟨e, he, het⟩ := exists_trace_ne_zero h2 F hV hS
  have hte : trace e ∈ defField F := trace_mem_defField F hV he
  set t := (trace e)⁻¹ • e
  have ht : t ∈ adjM F := smul_mem_adjM F (inv_mem_defField F hte) he
  have htt : trace t = 1 := by rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ het]
  have h1 : (1 : Matrix (Fin n) (Fin n) K) ∈ adjM F := by
    simpa using scalar_mem_adjM F hV (one_mem_defField F)
  have htr : ∀ i, trace (w i) ∈ defField F := fun i => trace_mem_defField F hV (hwz i).1
  have hw0 : ∀ i, trace (w i * x) = trace (w i) * trace (t * x) := fun i => by
    have h0 := hcon (w i - trace (w i) • t) ((mem_adjM0 F).2
      ⟨sub_mem (hwz i).1 (smul_mem_adjM F (htr i) ht), by
        rw [trace_sub, trace_smul, htt, smul_eq_mul, mul_one, sub_self]⟩)
    rw [Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, smul_eq_mul, sub_eq_zero] at h0
    exact h0
  have hone := hX 1 h1
  simp only [Matrix.mul_one] at hone
  have hxe : x = Matrix.scalar (Fin n) (trace (t * x)) := by
    conv_lhs => rw [hX x hx]
    simp only [hw0, mul_comm (trace (w _)), mul_smul, ← Finset.smul_sum, ← hone]
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  apply hxS
  rw [hxe]
  exact (mem_scalM F).2 ⟨hxe ▸ hx, _, rfl⟩

/-- The rank-one operator `z ↦ tr(w z) v` with `w, v ∈ M₀` is a chain block. -/
theorem isChainBlock_rankOne (h2 : (2 : K) ≠ 0) (F : ClForm K n) (hV : F.Valid)
    {w v : Matrix (Fin n) (Fin n) K} (hw : w ∈ adjM0 F) (hv : v ∈ adjM0 F) :
    IsChainBlock F (rankOneEnd w v).toAddMonoidHom := by
  refine ⟨fun c _ X _ => (rankOneEnd w v).map_smul c X, fun X hX => ?_, fun X hX => ?_⟩
  · obtain ⟨-, d, rfl⟩ := (mem_scalM F).1 hX
    change trace (w * _) • v = 0
    rw [trace_mul_scalar_of_mem F hw, zero_smul]
  · change trace (w * X) • v ∈ adjM0 F
    exact smul_mem_adjM0 F (trace_mul_mem_defField h2 F hV hw.1 hX) hv

end Field

section Socle2

variable {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)

/-- **Moving within one chain** (`family:chain-injectives`): if the single-chain algebra of factor `i`
is `F_p I + R_i`, then for `x ∈ M_i \ K_i I` and `y ∈ M_{i,0}` some element of the joint
prime-field enveloping algebra maps every `X ∈ ⊕_j M_j` with `X_i = x` to `y` in the summand
`i` (`liftEnd` of the rank-one chain block `z ↦ tr(w z) tr(w x)⁻¹ y`). -/
theorem exists_envFp_move (hp : p ≠ 2) (hF : ClProd.Stable Fs) (i : Fin t)
    (hs : SingleChainAlgebra (Fs i).form) {x y : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K}
    (hx : x ∈ adjM (Fs i).form) (hxS : x ∉ scalM (Fs i).form) (hy : y ∈ adjM0 (Fs i).form) :
    ∃ B ∈ envFp (jointConjRep Fs), ∀ X : ∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K,
      X i = x → B X = Pi.single i y := by
  have h2 : (2 : (Fs i).K) ≠ 0 := two_ne_zero' hp
  obtain ⟨w, hw, hwx⟩ := exists_trace_ne h2 (Fs i).form (hF i).1 (hF i).2 hx hxS
  have hc : (trace (w * x))⁻¹ ∈ defField (Fs i).form :=
    inv_mem_defField _ (trace_mul_mem_defField h2 _ (hF i).1 hw.1 hx)
  have hv : (trace (w * x))⁻¹ • y ∈ adjM0 (Fs i).form := smul_mem_adjM0 _ hc hy
  obtain ⟨A, hA, hAa⟩ := (hs _).2 (isChainBlock_rankOne h2 _ (hF i).1 hw hv)
  refine ⟨liftEnd Fs i A, liftEnd_mem Fs i hA, fun X hX => ?_⟩
  have e : (rankOneEnd w ((trace (w * x))⁻¹ • y)).toAddMonoidHom x = y := by
    change trace (w * x) • _ = y
    rw [smul_smul, mul_inv_cancel₀ hwx, one_smul]
  rw [liftEnd_apply, hX, hAa x hx, e]

/-- **Essential simple socle of `M_i / K_i I`** (`family:chain-injectives`): an invariant subgroup
strictly above `K_i I` inside `M_i` (in the summand `i`) contains `M_{i,0}`. -/
theorem socle_single (hp : p ≠ 2) (hF : ClProd.Stable Fs) (i : Fin t)
    (hs : SingleChainAlgebra (Fs i).form)
    (X : AddSubgroup (∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K))
    (hX : IsInv (jointConjRep Fs) X) (hlt : atIdx Fs i (scalM (Fs i).form) < X)
    (hle : X ≤ atIdx Fs i (adjM (Fs i).form)) : atIdx Fs i (adjM0 (Fs i).form) ≤ X := by
  obtain ⟨x, hxX, hxS⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨hxi, hx0⟩ := (mem_atIdx Fs i _ x).1 (hle hxX)
  have hxiS : x i ∉ scalM (Fs i).form := fun h => hxS ((mem_atIdx Fs i _ x).2 ⟨h, hx0⟩)
  intro y hy
  obtain ⟨hyi, hy0⟩ := (mem_atIdx Fs i _ y).1 hy
  obtain ⟨B, hB, hBx⟩ := exists_envFp_move Fs hp hF i hs hxi hxiS hyi
  have hyx : y = Pi.single i (y i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hy0 j hj]
  rw [hyx, ← hBx x rfl]
  exact envFp_apply_mem _ hX hB hxX


end Socle2

section Trace

theorem trZ_exists_ne {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [Fintype K] [CharP K p] :
    ∃ y : K, trZ p K y ≠ 0 :=
  letI := ZMod.algebra K p
  trace_zmod_exists_ne (p := p)

theorem trZ_ringEquiv {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] (σ : K ≃+* K)
    (y : K) : trZ p K (σ y) = trZ p K y :=
  letI := ZMod.algebra K p
  trace_zmod_ringEquiv σ y

theorem halfElt_spec {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (σ : K ≃+* K) :
    halfElt σ + σ (halfElt σ) = 1 := by
  have h : ∃ θ : K, θ + σ θ = 1 := ⟨2⁻¹, by rw [map_inv₀, map_ofNat]; field_simp; norm_num⟩
  rw [halfElt, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

theorem mem_defFieldSub {K : Type} [Field K] {n : ℕ} (F : ClForm K n) (c : K) :
    c ∈ defFieldSub F ↔ c ∈ defField F := by
  cases F with
  | unitary σ H =>
    change c ∈ ((σ : K →+* K).toAddMonoidHom - AddMonoidHom.id K).ker ↔ σ c = c
    rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, sub_eq_zero]; rfl
  | _ => exact ⟨fun _ => trivial, fun _ => AddSubgroup.mem_top _⟩

/-- `Tr_{K_i/F_p}` does not vanish on the defining field: for a unitary factor,
`trDef(y + σ y) = Tr(θ y) + Tr(σ(σθ y)) = Tr((θ + σθ) y) = Tr(y)`. -/
theorem trDef_exists_ne {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (F : ClFactor p)
    (hV : F.form.Valid) : ∃ c ∈ defFieldSub F.form, trDef F c ≠ 0 := by
  cases F with
  | mk K n form =>
  obtain ⟨y, hy⟩ := trZ_exists_ne (p := p) K
  cases form with
  | unitary σ H =>
    have h2 : (2 : K) ≠ 0 := two_ne_zero' hp
    refine ⟨y + σ y, ?_, ?_⟩
    · rw [mem_defFieldSub]
      change σ (y + σ y) = y + σ y
      rw [map_add, hV.2.1, add_comm]
    · change trZ p K (halfElt σ * (y + σ y)) ≠ 0
      have e : halfElt σ * σ y = σ (σ (halfElt σ) * y) := by rw [map_mul, hV.2.1]
      rw [mul_add, map_add, e, trZ_ringEquiv, ← map_add, ← add_mul, halfElt_spec h2, one_mul]
      exact hy
  | linear => exact ⟨y, AddSubgroup.mem_top _, hy⟩
  | symplectic J => exact ⟨y, AddSubgroup.mem_top _, hy⟩
  | orthogonal Q => exact ⟨y, AddSubgroup.mem_top _, hy⟩


end Trace

section Socle3

variable {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)

theorem mem_traceDen (z : ∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) :
    z ∈ traceDen Fs ↔ ∃ c : ∀ j, (Fs j).K, (∀ j, c j ∈ defFieldSub (Fs j).form) ∧
      ∑ j, trDef (Fs j) (c j) = 0 ∧ (fun j => Matrix.scalar (Fin (Fs j).n) (c j)) = z := by
  simp only [traceDen, AddSubgroup.mem_map, AddSubgroup.mem_inf, AddSubgroup.mem_pi, Set.mem_univ,
    true_implies, AddMonoidHom.mem_ker, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, Pi.evalAddMonoidHom_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, h3⟩; exact ⟨c, h1, h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨c, ⟨h1, h2⟩, h3⟩

/-- A scalar tuple outside the trace denominator generates `⊕_i K_i I` modulo `P_*`. -/
theorem socle_of_gen (hF : ClProd.Stable Fs)
    (X : AddSubgroup (∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K))
    (hPX : traceDen Fs ≤ X) {c₀ : ∀ j, (Fs j).K} (hc₀ : ∀ j, c₀ j ∈ defFieldSub (Fs j).form)
    (hσ₀ : ∑ j, trDef (Fs j) (c₀ j) ≠ 0)
    (hX₀ : (fun j => Matrix.scalar (Fin (Fs j).n) (c₀ j)) ∈ X) :
    AddSubgroup.pi Set.univ (fun j => scalM (Fs j).form) ≤ X := by
  intro z hz
  have hz' : ∀ j, ∃ c, c ∈ defFieldSub (Fs j).form ∧ Matrix.scalar (Fin (Fs j).n) c = z j := by
    intro j
    obtain ⟨hzM, c, hc⟩ := (mem_scalM _).1 (hz j trivial)
    have hn : 0 < (Fs j).n := by have := (hF j).2.1; omega
    exact ⟨c, (mem_defFieldSub _ c).2 (mem_defField_of_scalar _ (hF j).1 hn (hc ▸ hzM)), hc⟩
  choose c hc hcz using hz'
  set m : ZMod p := (∑ j, trDef (Fs j) (c j)) * (∑ j, trDef (Fs j) (c₀ j))⁻¹
  have hk : ((m.val : ℕ) : ZMod p) = m := ZMod.natCast_zmod_val m
  have hmem : z - m.val • (fun j => Matrix.scalar (Fin (Fs j).n) (c₀ j)) ∈ X := by
    refine hPX ((mem_traceDen Fs _).2 ⟨fun j => c j - m.val • c₀ j,
      fun j => sub_mem (hc j) (nsmul_mem (hc₀ j) _), ?_, ?_⟩)
    · simp only [map_sub, map_nsmul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [nsmul_eq_mul, hk, mul_assoc, inv_mul_cancel₀ hσ₀, mul_one, sub_self]
    · funext j
      simp only [map_sub, map_nsmul, Pi.sub_apply, Pi.smul_apply, hcz]
  have := add_mem hmem (nsmul_mem hX₀ m.val)
  rwa [sub_add_cancel] at this

/-- **Essential socle of the trivial-type injective** (`family:chain-injectives`): an invariant
subgroup of `⊕_i M_i` strictly above `P_*` contains `⊕_i K_i I`. A vector outside `P_*` either
has a component outside `K_i I`, which the joint algebra moves to every element of `K_i I`
(`exists_envFp_move`, `trDef_exists_ne`), or is a scalar tuple of nonzero total trace. -/
theorem socle_trace (hp : p ≠ 2) (hF : ClProd.Stable Fs) (hdiv : ∀ i, p ∣ (Fs i).n)
    (hs : ∀ i, SingleChainAlgebra (Fs i).form)
    (X : AddSubgroup (∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K))
    (hX : IsInv (jointConjRep Fs) X) (hlt : traceDen Fs < X)
    (hle : X ≤ AddSubgroup.pi Set.univ fun i => adjM (Fs i).form) :
    AddSubgroup.pi Set.univ (fun i => scalM (Fs i).form) ≤ X := by
  obtain ⟨x, hxX, hxP⟩ := IsConcreteLE.exists_of_lt hlt
  have hxM : ∀ j, x j ∈ adjM (Fs j).form := fun j => hle hxX j trivial
  by_cases hall : ∀ j, x j ∈ scalM (Fs j).form
  · have hz' : ∀ j, ∃ c, c ∈ defFieldSub (Fs j).form ∧ Matrix.scalar (Fin (Fs j).n) c = x j := by
      intro j
      obtain ⟨hzM, c, hc⟩ := (mem_scalM _).1 (hall j)
      have hn : 0 < (Fs j).n := by have := (hF j).2.1; omega
      exact ⟨c, (mem_defFieldSub _ c).2 (mem_defField_of_scalar _ (hF j).1 hn (hc ▸ hzM)), hc⟩
    choose c hc hcx using hz'
    have hxc : (fun j => Matrix.scalar (Fin (Fs j).n) (c j)) = x := funext hcx
    refine socle_of_gen Fs hF X hlt.le hc (fun h0 => hxP ((mem_traceDen Fs x).2
      ⟨c, hc, h0, hxc⟩)) (hxc ▸ hxX)
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨c₀, hc₀, hc₀t⟩ := trDef_exists_ne hp (Fs i) (hF i).1
    have hy : Matrix.scalar (Fin (Fs i).n) c₀ ∈ adjM0 (Fs i).form :=
      scalM_le_adjM0 (p := p) _ (hdiv i) ((mem_scalM _).2
        ⟨scalar_mem_adjM _ (hF i).1 ((mem_defFieldSub _ c₀).1 hc₀), c₀, rfl⟩)
    obtain ⟨B, hB, hBx⟩ := exists_envFp_move Fs hp hF i (hs i) (hxM i) hi hy
    have hmem := envFp_apply_mem _ hX hB hxX
    rw [hBx x rfl] at hmem
    have e : (Pi.single i (Matrix.scalar (Fin (Fs i).n) c₀) :
        ∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) =
        fun j => Matrix.scalar (Fin (Fs j).n) ((Pi.single i c₀ : ∀ j, (Fs j).K) j) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    refine socle_of_gen Fs hF X hlt.le (c₀ := Pi.single i c₀) (fun j => ?_) ?_ (e ▸ hmem)
    · by_cases hj : j = i
      · subst hj; simpa using hc₀
      · simp [hj]
    · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simpa using hc₀t

end Socle3

end P6bOddImg

end GroupIso.Classical
