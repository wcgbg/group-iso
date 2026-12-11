import GroupIso.Classical.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Steinberg: restriction and tensor-product theorems, in derived form

**Citation.** [SteinbergLectures] R. Steinberg, *Lectures on Chevalley Groups*, Yale University,
1967 (theorem numbering of the original Yale notes):

* **Theorem 41** (tensor-product theorem): for a simply connected simple algebraic group `G` in
  characteristic `p`, every irreducible rational representation is uniquely `⊗_j φ_j ∘ Fr^j` with
  each `φ_j` of restricted highest weight (`0 ≤ ⟨λ, α_i⟩ ≤ p - 1`).
* **Theorem 43**: for a finite universal Chevalley group, or one of its twisted analogues, the
  irreducible rational representations of the algebraic group (over the algebraic closure) whose
  highest weights satisfy `0 ≤ ⟨λ, α⟩ ≤ q(α) - 1` for all simple `α` remain irreducible and
  distinct on restriction to the finite group, and form a complete set.

**Why derived form.** Both theorems are statements about rational modules of algebraic groups and
their highest weights. Mathlib has neither algebraic groups, nor rational modules, nor highest
weights. Following `conventions.md` (kind 4, derived form), the axioms below state only the
consequences the manuscript draws for its finite groups and its concrete modules: tensor products
of two natural, dual or Frobenius-twisted natural modules (`family:representation-reduction`, `family:odd-target-models`), in the
tensor basis `Mat(n × n, K)`, `X ↦ A(g) X B(g)ᵀ`. The derivation from the cited theorems is
trusted, not verified; it is recorded in each docstring.

**Use in the paper.**

* `family:odd-image`: "products with distinct Frobenius-twist exponents are
  simple, and the equal-twist weights are restricted even at `p = 3`";
* `family:binary-adjoint` (`family:adjoint-modules`): finite restrictions of the adjoint constituents;
* `family:sp-square`: the three Siegel-Levi components of `T = V ⊗ V` have disjoint
  composition types for `m ≥ 5`; (`family:sp-square`): the Frobenius conjugates `L(2^i ω_2)`, `V^{[i+1]}`
  of the square constituents are pairwise distinct;
* `family:su-square` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:su-square`): the unitary Levi components are composition-disjoint,
  the mixed grade being a simple product with distinct exponents;
* `family:orthogonal-image` (`family:orthogonal-statements`, `family:orthogonal-image`): the Frobenius conjugates of the square
  constituents are pairwise distinct;
* `family:binary-images` (`family:combined-characteristic-two-action`, `family:binary-images`): distinct-twist products are
  simple, relative `SU` twists are taken modulo `2f` ("difference `f` gives an adjoint and difference
  zero gives an ordinary square"), and distinct Frobenius conjugates share no nontrivial simple type;
* `cubic:detection` (`cubic:different-twists`, `cubic:finite-restriction`): squares with distinct twists are simple, through
  `GroupIso.W10Ax.square_witness_distinct` (since wave 10, for `steinberg_twistProduct_absIrred`).

**Statements.**

* `steinberg_twistProduct_absIrred`: a product `V^{[r₁]} ⊗ V^{[r₂]}` (either factor possibly
  dualized) of one stable classical factor whose two twist exponents differ modulo the twist period
  is absolutely irreducible.
* `steinberg_eqTwist_disjoint`: two equal-twist products `V_{d₁}^{[r]} ⊗ V_{d₂}^{[r]}` and
  `V_{d₁'}^{[r']} ⊗ V_{d₂'}^{[r']}` of one stable classical factor (`V_d` is `V` or `V^*`) that are
  not *linked* (`eqTwistLinked`) have no nontrivial composition factor in common. This covers
  Frobenius conjugates, squares against dual squares (`SL`, and `SU` with relative twists modulo
  `2f`), and squares against adjoints.
* `steinberg_leviSquare_disjoint`: for a Levi `SL_m(K) ≤ G ≤ GL_m(K)`, `m ≥ 5`, characteristic 2,
  the natural modules `E` and `F = (E^{[c]})^*` are composition-disjoint, and the three
  tensor-square components `E ⊗ E`, `E ⊗ F`, `F ⊗ F` are pairwise composition-disjoint.
* `steinberg_spSquare_twist_disjoint`: for `Sp_{2m}(K)`, `m ≥ 5`, characteristic 2, the Frobenius
  twists `T^{[i]}` and `T^{[j]}` (`0 ≤ i < j < e`) of the tensor square `T = V ⊗ V` share no
  nontrivial composition factor over an algebraically closed field. This is the input of
  `family:augmentation-descent` in `family:sp-square`, whose range `m ≥ 5` is
  below the stable range of `steinberg_eqTwist_disjoint`.

The *twist period* `twistPeriod` is `e = [K : F_p]`, except for unitary groups, where it is
`f = e/2 = [K₀ : F_p]`: there `V^{[f]} ≅ V^*`, so a dual is a twist by `f`, and two twists
`V^{[a]}, V^{[b]}` of `SU_n(K/K₀)` combine to a product with distinct `q₀`-restricted digits
exactly when `a ≢ b (mod f)`.

**Separations that are not axioms.** The `Z`-components of the odd-dimensional unitary Levi
`GL_m(K) × U_1` (`family:su-square`: `E ⊗ Z`, `F ⊗ Z`, `Z ⊗ Z`) and of the non-split orthogonal
Levi `GL_m(K) × T_0` (`family:orthogonal-density`: grades one and three) are separated from the other
components by the central character of `U_1` (order `q₀ + 1 ≥ 3`, odd) or of `T_0` (order `q + 1`),
which acts trivially on `E`, `F` and nontrivially on `Z`: an elementary eigenvalue argument for a
group of order prime to `p`, left to P2. The remaining separations there are between `E` and `F`
(`E ⊗ Z` against `F ⊗ Z`, grade one against grade three), which is the first clause of
`steinberg_leviSquare_disjoint`, and between the trivial `GL_m`-type of `Z ⊗ Z` and the
components `E ⊗ E`, `F ⊗ F`, which have no trivial composition factor (its other clauses, with
`E ⊗ F ⊇` trivial when `c ≡ 0`).

**Formalization status.** Axioms (derived form); the derivations are trusted.
-/

namespace GroupIso.Cited

open GroupIso.Classical Matrix

section Defs

variable {K : Type*} [Field K] {G : Type*} [Group G] {n : ℕ}

/-- The tensor product `V_A ⊗ V_B` of two matrix representations of degree `n`, in its tensor basis:
`Mat(n × n, K)` with `g · X = A(g) X B(g)ᵀ` (`v ⊗ w ↦ v wᵀ`). With `B = A` this is the tensor
square `X ↦ g X gᵀ`; with `B` the contragredient of `A` it is `End_K(V_A)` under conjugation. -/
noncomputable def matPairRep (A B : G →* GL (Fin n) K) :
    Representation K G (Matrix (Fin n) (Fin n) K) where
  toFun g :=
    { toFun := fun X => ((A g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        ((B g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  map_one' := by ext X : 1; simp
  map_mul' g h := by ext X : 1; simp [Matrix.mul_assoc, Matrix.transpose_mul]

@[simp] theorem matPairRep_apply (A B : G →* GL (Fin n) K) (g : G) (X : Matrix (Fin n) (Fin n) K) :
    matPairRep A B g X = ((A g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      ((B g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := rfl

/-- The transpose `X ↦ Xᵀ`, as a linear endomorphism of `Mat(n, K)`. -/
def transposeEnd : Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun X := Xᵀ
  map_add' X Y := Matrix.transpose_add X Y
  map_smul' c X := Matrix.transpose_smul c X

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- `N/P` is an **absolutely irreducible** subquotient of `ρ`: `P < N` are invariant and the
enveloping algebra `Span_K ρ(G)` induces every `K`-linear endomorphism of `N/P` (every map `φ`
preserving `N` and `P` agrees modulo `P`, on `N`, with an element of `envAlg ρ`). For
finite-dimensional `W` this is equivalent to `N/P` being irreducible after every extension of
scalars (Burnside's theorem), and it implies `IsSimpleSubquot ρ N P`. -/
def IsAbsIrredSubquot (ρ : Representation K G W) (N P : Submodule K W) : Prop :=
  P < N ∧ (∀ g, ∀ x ∈ N, ρ g x ∈ N) ∧ (∀ g, ∀ x ∈ P, ρ g x ∈ P) ∧
    ∀ φ : Module.End K W, (∀ x ∈ N, φ x ∈ N) → (∀ x ∈ P, φ x ∈ P) →
      ∃ a ∈ envAlg ρ, ∀ x ∈ N, a x - φ x ∈ P

/-- The subquotient `N/P` is a nontrivial `G`-module: some `g` moves some `x ∈ N` modulo `P`. -/
def IsNontrivSubquot (ρ : Representation K G W) (N P : Submodule K W) : Prop :=
  ∃ g, ∃ x ∈ N, ρ g x - x ∉ P

end Defs

section Classical

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

variable (p) in
/-- The basic module `V^{[r]}` (`d = false`) or its dual `(V^{[r]})^*` (`d = true`) of the derived
classical group `F.derived ≤ GL(n, K)` (`family:representation-reduction`, `family:cohomology-conventions`). -/
noncomputable def clBasicHom (F : ClForm K n) (r : ℕ) (d : Bool) : F.derived →* GL (Fin n) K :=
  (twistDualHom p n r d).comp F.derived.subtype

variable (p) in
/-- The same-factor tensor product of two basic modules, `X ↦ A₁(g) X A₂(g)ᵀ` on `Mat(n, K)`.
`clPairRep p F 0 false 0 false` is the tensor square `X ↦ g X gᵀ`, and
`clPairRep p F 0 false 0 true` is `End_K(V)` under conjugation `X ↦ g X g⁻¹`. -/
noncomputable def clPairRep (F : ClForm K n) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) :
    Representation K F.derived (Matrix (Fin n) (Fin n) K) :=
  matPairRep (clBasicHom p F r₁ d₁) (clBasicHom p F r₂ d₂)

variable (p) in
/-- The twist period: `e = [K : F_p]` for special linear, symplectic and orthogonal groups, and
`f = e / 2 = [K₀ : F_p]` for special unitary groups (where `V^{[f]} ≅ V^*`). -/
noncomputable def twistPeriod [Fintype K] : ClForm K n → ℕ
  | .unitary _ _ => Nat.log p (Fintype.card K) / 2
  | _ => Nat.log p (Fintype.card K)

variable (p) in
/-- Two equal-twist products `V_{d₁}^{[r]} ⊗ V_{d₂}^{[r]}` and `V_{d₁'}^{[r']} ⊗ V_{d₂'}^{[r']}`
(`V_d = V` or `V^*`) are **linked** when they may share a nontrivial composition factor. With
`e = [K : F_p]`:

* `SL`: both squares (`d₁ = d₂`, `d₁' = d₂'`) with `d₁ = d₁'` and `r ≡ r' (mod e)`, or both
  adjoints (`d₁ ≠ d₂`, `d₁' ≠ d₂'`) with `r ≡ r' (mod e)`;
* `SU` (`f = e/2`, `V^* ≅ V^{[f]}`): both squares with `r + [d₁] f ≡ r' + [d₁'] f (mod e)`, or
  both adjoints with `r ≡ r' (mod f)` (the adjoint is self-dual);
* `Sp`, `Ω` (`V ≅ V^*`, so every equal-twist product at `r` is the square of `V^{[r]}`):
  `r ≡ r' (mod e)`. -/
noncomputable def eqTwistLinked [Fintype K] (F : ClForm K n) (r : ℕ) (d₁ d₂ : Bool) (r' : ℕ)
    (d₁' d₂' : Bool) : Prop :=
  match F with
  | .linear => (d₁ = d₂ ↔ d₁' = d₂') ∧ r ≡ r' [MOD Nat.log p (Fintype.card K)] ∧
      (d₁ = d₂ → d₁ = d₁')
  | .unitary _ _ => (d₁ = d₂ ↔ d₁' = d₂') ∧
      if d₁ = d₂ then
        r + (if d₁ then Nat.log p (Fintype.card K) / 2 else 0) ≡
          r' + (if d₁' then Nat.log p (Fintype.card K) / 2 else 0) [MOD Nat.log p (Fintype.card K)]
      else r ≡ r' [MOD Nat.log p (Fintype.card K) / 2]
  | _ => r ≡ r' [MOD Nat.log p (Fintype.card K)]

end Classical

/-- **Steinberg's tensor-product and restriction theorems, distinct twists** (derived form of
[SteinbergLectures, Thms 41 and 43]).

Let `D = F.derived` be a stable derived classical group (`SL_n(K)`, `Sp(J)`, `SU(σ, H)`, or
`Ω(Q) = [O(Q), O(Q)]`) over a finite field `K` of characteristic `p`, `|K| = p^e`. If the twist
exponents `r₁, r₂` differ modulo the twist period (`e`, or `f = e/2` for unitary groups), then
`V^{[r₁]} ⊗ V^{[r₂]}`, with either factor possibly replaced by its dual, is absolutely irreducible:
its defining-field enveloping algebra is all of `End_K(Mat(n, K))`.

*Derivation (trusted).* Normalize the exponents to `0 ≤ a, b < e` (unitary: `0 ≤ a, b < f`, using
`V^{[f]} ≅ V^*`, so that each factor is `L(p^a ω)` with `ω ∈ {ω_1, ω_{n-1}}`; for symplectic and
orthogonal groups `V ≅ V^*`). Since `a ≠ b`, Theorem 41 makes `L(p^a ω) ⊗ L(p^b ω')` the simple
module `L(p^a ω + p^b ω')` of the simply connected algebraic group, and its highest weight is
`q`-restricted (`q = p^e`, resp. `q(α) = p^f` for the twisted group `²A_{n-1}`). Theorem 43 (which
covers the twisted analogues `SU_n` and `Ω^-_{2m}`) keeps it irreducible over the algebraic
closure on the finite universal group (`SL_n(q)`, `Sp_n(q)`, `SU_n(q₀)`, `Spin_n^±(q)`, the latter
acting through its image `Ω_n^±(q)`); a representation defined over `K` that is irreducible over
the algebraic closure has full enveloping algebra over `K`.

*Used at* `family:odd-image`, `family:binary-images`,
`cubic:different-twists` and `cubic:finite-restriction` (`cubic:detection`, through `GroupIso.W10Ax.square_witness_distinct`). -/
axiom steinberg_twistProduct_absIrred {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    [CharP K p] {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (r₁ r₂ : ℕ) (d₁ d₂ : Bool) (hr : ¬r₁ ≡ r₂ [MOD twistPeriod p F]) :
    envAlg (clPairRep p F r₁ d₁ r₂ d₂) = ⊤

/-- **Equal-twist products that are not linked share no nontrivial simple type** (derived form of
[SteinbergLectures, Thms 41 and 43], with the square and adjoint constituents of
[GuralnickTiep2005, §3.2] and [Lubeck01, Thm 5.1, Table 2]).

Let `D = F.derived` be a stable derived classical group over a finite field `K` of characteristic
`p`, `|K| = p^e`. Consider two equal-twist products `P = V_{d₁}^{[r]} ⊗ V_{d₂}^{[r]}` and
`P' = V_{d₁'}^{[r']} ⊗ V_{d₂'}^{[r']}` (`V_d` is `V` or `V^*`; in the tensor basis,
`clPairRep p F r d₁ r d₂`). If they are not linked (`eqTwistLinked`), then no nontrivial simple
subquotient of `P` is isomorphic to a simple subquotient of `P'`.

*Derivation (trusted).* The nontrivial composition factors of `P` are single-digit Frobenius twists
of restricted constituents:

* square of `V` (`d₁ = d₂ = false`): `L(ω_2)` and `L(2ω_1)` (`p` odd), resp. `L(ω_2)` and
  `V^{[1]} = L(2ω_1)` (`p = 2`); square of `V^*`: the duals `L(ω_{n-2})`, `L(2ω_{n-1})`;
* adjoint (`d₁ ≠ d₂`): `L(ω_1 + ω_{n-1})` ([GuralnickTiep2005, §3.2]);
* `Sp`, `Ω`: `V ≅ V^*`, and the factors are those of the square, `L(ω_2)` and `L(2ω_1)`
  (resp. `V^{[1]}` for `p = 2`).

Twisting by `r` moves the digit to position `r`. After normalization to `q`-restricted weights
(`q = p^e`; for `SU_n(q₀)`, `q₀ = p^f`, a twist by `f` is the dual, so the square of `V^{[a]}` with
`a = a₀ + εf`, `a₀ < f`, has the digit `ω_2` or `ω_{n-2}` at `a₀`), products that are not linked
have disjoint sets of highest weights: the digit positions differ, or the occupied weights differ
(`ω_2 ≠ ω_{n-2}`, `ω_1 ≠ ω_{n-1}`, `2ω_1 ≠ 2ω_{n-1}` for `n ≥ 5`, and square weights never equal
`ω_1 + ω_{n-1}`). [SteinbergLectures, Thm 43] (including the twisted groups `SU_n`, `Ω^-_{2m}`)
makes the restrictions of distinct `q`-restricted weights to the finite group non-isomorphic,
already over the algebraic closure.

*Used at* `family:sp-square` (`L(2^i ω_2)` and `V^{[i+1]}` for distinct `i`),
`family:orthogonal-image`, `family:binary-images` (relative twists of
`SU` modulo `2f`, "difference `f` gives an adjoint and difference zero gives an ordinary square",
and separation of square, dual-square and adjoint blocks), and for the Frobenius-conjugate chains
and the separation of composition-disjoint types in `family:odd-image` and
`family:binary-adjoint`. -/
axiom steinberg_eqTwist_disjoint {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    [CharP K p] {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (r : ℕ) (d₁ d₂ : Bool) (r' : ℕ) (d₁' d₂' : Bool)
    (hl : ¬eqTwistLinked p F r d₁ d₂ r' d₁' d₂')
    (N P N' P' : Submodule K (Matrix (Fin n) (Fin n) K))
    (hNP : IsSimpleSubquot (clPairRep p F r d₁ r d₂) N P)
    (hnt : IsNontrivSubquot (clPairRep p F r d₁ r d₂) N P)
    (hNP' : IsSimpleSubquot (clPairRep p F r' d₁' r' d₂') N' P') :
    ¬SubquotIso (clPairRep p F r d₁ r d₂) N P (clPairRep p F r' d₁' r' d₂') N' P'

/-- **The Levi natural and tensor-square components are composition-disjoint** (derived form of
[SteinbergLectures, Thms 41 and 43]).

Let `K` be a finite field of characteristic 2, `m ≥ 5`, `G` a group with
`SL_m(K) ≤ G ≤ GL_m(K)`, `E = K^m` its natural module and `F = (E^{[c]})^*`
(`g ↦ (g^{[c]})^{-t}`). Then

1. `E` and `F` are composition-disjoint (non-isomorphic simple modules);
2. on `Mat(m, K)` the three modules `E ⊗ E` (`X ↦ g X gᵀ`), `E ⊗ F` and `F ⊗ F` are pairwise
   composition-disjoint. (The fourth component `F ⊗ E` is isomorphic to `E ⊗ F` by transposition.)

*Derivation (trusted).* It suffices to treat `G = SL_m(K)`: a `G`-composition factor restricts to a
sum of `SL_m(K)`-composition factors of the same module, and a `G`-isomorphism is an
`SL_m(K)`-isomorphism. `E = L(ω_1)` and `F = L(2^c ω_{m-1})`. The composition factors of `E ⊗ E` are
`Λ²E = L(ω_2)` and `E^{[1]} = L(2ω_1)`; those of `F ⊗ F` are `L(2^c ω_{m-2})` and
`L(2^{c+1} ω_{m-1})`; `E ⊗ F` is `E ⊗ E^*` (trivial and adjoint `L(ω_1 + ω_{m-1})`) when
`c ≡ 0 (mod e)`, and otherwise the simple module `L(ω_1 + 2^c ω_{m-1})` of dimension `m²`
(Theorem 41). After reducing exponents modulo `e = [K : F_2]` the highest weights are
`q`-restricted, and the lists are pairwise disjoint for `m ≥ 5` (`ω_1 ≠ ω_{m-1}`, `ω_2 ≠ ω_{m-2}`),
so Theorem 43 makes the restrictions to `SL_m(K)` pairwise non-isomorphic; in particular over `F_2`
the type `L(2ω_1)` restricts to the natural module and its dual to the dual natural module, and the
lists stay disjoint.

*Used at* `family:sp-square` (Siegel Levi, `c = 0`), `family:orthogonal-density`
(`family:orthogonal-density`, split type, `c = 0`; non-split type `family:orthogonal-density`, grades one and three
are `E^*`- and `E`-isotypic), and `family:su-square` (the conjugate-dual
`E^{\bar *}` of the unitary Levi, `c = f`; `E ⊗ Z` against `F ⊗ Z` in odd dimension), and
`family:binary-images` (`G = SL_n(K)`, `c = 0`: the square `E ⊗ E` and the dual square
`F ⊗ F` have no trivial composition factor, since `E ⊗ F` contains the scalars, so they separate
from the adjoint products; Lean: `W20CogenSL.slSquare_nontriv`, used by
`W20CogenSL.sq_compDisjoint` and `W20CogenSL.sq_idem`, on the path of `GroupIso.headline` since
wave 20). -/
axiom steinberg_leviSquare_disjoint {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}
    (hm : 5 ≤ m) (c : ℕ) (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G) :
    let E : G →* GL (Fin m) K := G.subtype
    let Fd : G →* GL (Fin m) K := (twistDualHom 2 m c true).comp G.subtype
    CompDisjoint (matRep E) ⊤ (matRep Fd) ⊤ ∧
      CompDisjoint (matPairRep E E) ⊤ (matPairRep E Fd) ⊤ ∧
      CompDisjoint (matPairRep E E) ⊤ (matPairRep Fd Fd) ⊤ ∧
      CompDisjoint (matPairRep E Fd) ⊤ (matPairRep Fd Fd) ⊤

/-- **The Frobenius twists of the symplectic tensor square share no nontrivial composition factor**
(derived form of [SteinbergLectures, Thms 41 and 43]; `family:sp-square`, proof of
`family:sp-square`).

Let `K` be a finite field of characteristic 2, `|K| = 2^e`, `m ≥ 5`, `J` a nondegenerate alternating
Gram matrix of size `2m`, and `F ⊇ K` algebraically closed. For `0 ≤ r < e` let `A_r` be the
representation `g ↦ g^{[r]}` of `Sp(J)` over `F` (entrywise `2^r`-th powers, then extension of
scalars). For `0 ≤ i < j < e`, every isomorphism between a simple subquotient of
`T^{[i]} = V_{A_i} ⊗ V_{A_i}` and a simple subquotient of `T^{[j]}` (in the tensor basis
`Mat(2m, F)`, `X ↦ A(g) X A(g)ᵀ`) is between trivial modules.

*Derivation (trusted).* Over `F`, `T = V ⊗ V` has the filtration `A < Γ < T` with `A ≅ T/Γ ≅ Λ²V`
and `Γ/A ≅ V^{[1]}` (`family:general-linear-symplectic-unitary-tensor-squares`), and in characteristic 2 the composition factors of `Λ²V`
for the algebraic group `Sp_{2m}` are `L(ω_2)` and trivial modules. This list is not taken from
Steinberg: the paper reads it off the contraction kernel and the block centralizer of
`family:sp-square` just computed (`family:sp-square`, i.e. [DipperDotyHu] with the paper's argument,
`Cited.dipperDotyHu_sp_schurWeyl_two` and `sp_square_envAlg_of_cited`). So the nontrivial composition
factors of `T^{[r]}` are `L(2^r ω_2)` and `L(2^{r+1} ω_1)` (`family:sp-square`). Since
`F_{2^e}`-points are fixed by the `e`-th power of the Frobenius, on the finite group the second is
`L(2^{(r+1) mod e} ω_1)`. For `0 ≤ r < e` these weights are `q`-restricted (`q = 2^e`) and nonzero,
so [SteinbergLectures, Thm 43] (`Sp_{2m}` is simply connected) keeps them irreducible and pairwise
non-isomorphic on `Sp_{2m}(q)` over `F`, and they exhaust the nontrivial composition factors of the
restriction. For `i ≠ j` in `[0, e)` the lists `{2^i ω_2, 2^{(i+1) mod e} ω_1}` and
`{2^j ω_2, 2^{(j+1) mod e} ω_1}` are disjoint (the fundamental-weight positions distinguish the two
families, `family:sp-square`). The Steinberg input proper is this last step, the irreducibility and
pairwise non-isomorphism of the `q`-restricted restrictions (Thms 41, 43). Once the defining-field
algebra is known, the non-isomorphism could also be shown elementarily (dimensions, and traces such as
`e₂(g)^{2^i}` against `e₂(g)^{2^j}`), so this axiom may later be replaced by a proof.

*Used at* `family:sp-square` (the prime-field assertion through
`family:augmentation-descent`). -/
axiom steinberg_spSquare_twist_disjoint {K F : Type} [Field K] [Fintype K] [CharP K 2] [Field F]
    [IsAlgClosed F] [Algebra K F] {m e : ℕ} (hm : 5 ≤ m) (hK : Fintype.card K = 2 ^ e)
    (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (hJ : (ClForm.symplectic J).Valid)
    (i j : ℕ) (hij : i < j) (hje : j < e) :
    let A : ℕ → spG J →* GL (Fin (2 * m)) F := fun r =>
      (Matrix.GeneralLinearGroup.map (algebraMap K F)).comp
        ((twistHom 2 (2 * m) r).comp (spG J).subtype)
    ∀ N P N' P', IsSimpleSubquot (matPairRep (A i) (A i)) N P →
      IsSimpleSubquot (matPairRep (A j) (A j)) N' P' →
      SubquotIso (matPairRep (A i) (A i)) N P (matPairRep (A j) (A j)) N' P' →
      ∀ g, ∀ x ∈ N, matPairRep (A i) (A i) g x - x ∈ P

end GroupIso.Cited
