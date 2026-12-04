import GroupIso.ThreeTensor.TTI2.Deep.G7P.Alt

/-!
# Step G7: the charges of the outputs of the remaining alternatives

The facts about one output of the remaining alternatives of Step G7 on which the path bound of
`tensor:g7-image-budget` (statement of `tensor:paying-repeated-choices-marked-images`, proof of `tensor:g7-image-budget`) rests, stated
from `tensor:affine-reduction`, the proof of `tensor:g7-image-budget`
(`tensor:g7-image-budget`) and the measure `ν` of `tensor:tensor-details`:

> Only the marked contraction alternatives produce a family of recursive candidate cosets: each
> uses at most six marks in arguments of minimum current dimension. The other exits produce at
> most one recursive coset or complete all their cases locally. (`tensor:affine-reduction`)

> At a contraction comparison let `c = min_i dim A_i ≤ c_0`. [...] A same-type tuple uses at most
> three marks in a smallest argument, or six marks on paired arguments of that dimension. [...]
> The bad-tuple alternative of Lemma `tensor:field-quotient-alternative`, with `r = ⌊n/32⌋` and
> `n ≥ 64`, bounds every new natural constituent of its operator argument by
> `f(n - r) ≤ (63/64) fn`. (`tensor:g7-image-budget`)

> [the high-rank marked family of `tensor:g7-unbalanced-pairing`(iii):] at
> most `p^{2b}` necessary transporter cosets, each with a proper subgroup of `H`, obtained from a
> compressed contraction of rank `r ≥ b/64`. The decrease of the distinct-natural-type dimension
> sum is at least `r/2`, as in Lemma `tensor:g7-offdiagonal-progress`.

Definitions:

* `SimpleSQ`, `IsoSQ`, `typeSum`: for a family `σ` of linear maps of a vector space `W`, the
  nontrivial simple invariant subquotients `U/L`, their isomorphism (an intertwiner `U/L ≅ U'/L'`,
  given by a linear map of `W`), and the sum of the dimensions of a family of pairwise
  non-isomorphic ones, maximized (`typeSum σ`): the sum of the dimensions of the distinct
  nontrivial simple constituents, each counted once.
* `nuSel C q`: **the measure `ν`** of `tensor:tensor-details` at the call `q`: `typeSum` for the
  selected classical product `D` of `thm:large-component` for the joint action on the three
  current arguments (`W10Deep.GJ`, `W9Deep.dG`, as computed by Step G6) acting on the arguments
  and their duals, `V_0 ⊕ V_1 ⊕ V_2 ⊕ (V_0 ⊕ V_1 ⊕ V_2)^*`. The nontrivial simple constituents of
  `D` there are the natural modules of the selected blocks and their duals (the other factors and
  `O_p(H)` act trivially on a selected block, `FactorSpec.supp`), so `ν` is the sum of the
  prime-field dimensions of the distinct selected natural types and duals, each counted once
  ("`ν(E)` is the dimension of one copy of each distinct selected natural module; repeated
  occurrences are counted once", `tensor:tensor-details`; with the required duals, `tensor:g7-offdiagonal-progress`). Taking all
  duals counts each type of `E` and its dual: the argument of `tensor:g7-offdiagonal-progress`
  (`tensor:g7-offdiagonal-progress`) gives `ν - ν' ≥ ρ` for any such `W` containing the two types.
* `NatSmall C g q k`: every large natural constituent of the argument `k` for the group of the
  call `q` has prime-field dimension at most `63/64` of the dimension of that argument at `g`:
  read, as in `W11Deep.LargeCl`, on the local data of `thm:large-component` for the image of the
  group of `q` on `V_k`, for every block whose local component is classical with
  `|S/Z(S)| > T_cl = p^{C d}`.
* `G7Charge C g o`: the charge of the output `o` at `g`: a plan has at most one candidate coset;
  or it is a bad-tuple family (at most `p^{6c}` cosets, `c` the least current argument dimension,
  and an argument `k` on which every child has `NatSmall`, `tensor:g7-image-budget`); or it is a
  high-rank marked family (at most `p^{2c}` cosets, and every child has `ν` smaller by at least
  `2c/256`, `tensor:g7-image-budget`, `tensor:g7-unbalanced-pairing`).
-/

namespace GroupIso.W14G7P

open GroupIso.Deg2.Alg (CallSt grp tr pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot TLoc plQ)
open GroupIso.ThreeTensor.TTI2
open GroupIso.MatrixGroup (IsClassicalLocal localS blockKer centralQuotCard FlagOut liftGroup
  coordN GLin Vec)
open GroupIso.W12G7 (minDim)

/-! ### Distinct simple constituents -/

section Types

variable {K W ι : Type*} [CommRing K] [AddCommGroup W] [Module K W] (σ : ι → (W →ₗ[K] W))

/-- **A nontrivial simple invariant subquotient** `U/L` for the family of linear maps `σ`: `L < U`
are invariant, no invariant subspace lies strictly between them, and some `σ i` acts
nontrivially on `U/L`. -/
structure SimpleSQ (L U : Submodule K W) : Prop where
  invL : ∀ i, ∀ u ∈ L, σ i u ∈ L
  invU : ∀ i, ∀ u ∈ U, σ i u ∈ U
  lt : L < U
  simple : ∀ M : Submodule K W, (∀ i, ∀ u ∈ M, σ i u ∈ M) → L ≤ M → M ≤ U → M = L ∨ M = U
  nontriv : ∃ i, ∃ u ∈ U, σ i u - u ∉ L

/-- **Two subquotients are isomorphic**: a linear map `φ` of `W` induces a bijection
`U/L → U'/L'` commuting with every `σ i`. -/
def IsoSQ (L U L' U' : Submodule K W) : Prop :=
  ∃ φ : W →ₗ[K] W, (∀ u ∈ U, φ u ∈ U') ∧ (∀ u ∈ U, φ u ∈ L' ↔ u ∈ L) ∧
    (∀ u' ∈ U', ∃ u ∈ U, u' - φ u ∈ L') ∧ ∀ i, ∀ u ∈ U, φ (σ i u) - σ i (φ u) ∈ L'

/-- **The sum of the dimensions of the distinct nontrivial simple constituents**, each counted
once: the largest total dimension of a family of pairwise non-isomorphic nontrivial simple
invariant subquotients. -/
noncomputable def typeSum : ℕ :=
  sSup {n | ∃ (k : ℕ) (L U : Fin k → Submodule K W), (∀ j, SimpleSQ σ (L j) (U j)) ∧
    (∀ j j', IsoSQ σ (L j) (U j) (L j') (U j') → j = j') ∧
    n = ∑ j, (Module.finrank K (U j) - Module.finrank K (L j))}

end Types

/-! ### The measure `ν` -/

/-- The contragredient action on `V ⊕ V^*` of an invertible linear map of `V`. -/
noncomputable def withDual {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (g : GLin K V) : (V × Module.Dual K V) →ₗ[K] (V × Module.Dual K V) :=
  LinearMap.prodMap (g : V →ₗ[K] V) (((g⁻¹ : GLin K V) : V →ₗ[K] V).dualMap)

/-- **The selected classical product of the call `q`** (item 3 of `thm:large-component` for the
joint action of `H` on `V_0 ⊕ V_1 ⊕ V_2`, as computed by Step G6, `W9Deep.dG`), as a subgroup of
the joint matrix group. -/
noncomputable def selD (C : ℕ) (q : CallSt) :
    Subgroup (GLin (ZMod q.1.field.p) (Vec q.1.field.p (GroupIso.W9Deep.jDim q.1))) :=
  liftGroup (GroupIso.W10Deep.GJ q.1) (GroupIso.W9Deep.dG C q.1)

/-- **The measure `ν` at the call `q`** (`tensor:tensor-details`; `tensor:g7-offdiagonal-progress`): the sum of the prime-field dimensions of the distinct nontrivial simple
constituents of the selected classical product `D` on the three current arguments and their
duals, each counted once. -/
noncomputable def nuSel (C : ℕ) (q : CallSt) : ℕ :=
  typeSum (fun δ : selD C q => withDual (δ : GLin (ZMod q.1.field.p)
    (Vec q.1.field.p (GroupIso.W9Deep.jDim q.1))))

/-! ### Small natural constituents -/

/-- **Every large natural constituent of the argument `k` of the call `q` is small** compared with
the argument `k` of the call `g` (`tensor:g7-image-budget`: "bounds every new natural constituent of
its operator argument by `f(n - r) ≤ (63/64) fn`"): for every block of the flag of
`thm:group-1` for the image of the group of `q` on `V_k` whose local component (from
`thm:large-component`) is classical with `|S/Z(S)| > T_cl = p^{C d}` (`d` the stored original
dimension; as in `W11Deep.LargeCl`), the natural module `X` (`V_k`-block `≅ X^{⊕ m}`) has
`64 dim_{F_p} X ≤ 63 dim V_k`. -/
def NatSmall (C : ℕ) (g q : CallSt) (k : ℕ) : Prop :=
  ∀ s < FlagOut.t (GroupIso.W5Deep.flagA (GroupIso.W5Deep.matK q.1 k)), ∀ sg w,
    (GroupIso.W9Deep.lcAlg C (GroupIso.W6Deep.jK q.1 k)).1.getD s none = some (sg, w) →
    IsClassicalLocal (GroupIso.W5Deep.matK q.1 k).H
      (GroupIso.W5Deep.flagA (GroupIso.W5Deep.matK q.1 k))
      (GroupIso.W9Deep.lcAlg C (GroupIso.W6Deep.jK q.1 k)).1 s →
    pOf q ^ (C * origDim q) <
      centralQuotCard
        (localS (GroupIso.W5Deep.matK q.1 k).H (GroupIso.W5Deep.flagA (GroupIso.W5Deep.matK q.1 k))
          (GroupIso.W9Deep.lcAlg C (GroupIso.W6Deep.jK q.1 k)).1 s)
        (blockKer (GroupIso.W5Deep.matK q.1 k).H
          (FlagOut.L (GroupIso.W5Deep.matK q.1 k).p (GroupIso.W5Deep.matK q.1 k).d
            (GroupIso.W5Deep.flagA (GroupIso.W5Deep.matK q.1 k)) s)
          (FlagOut.U (GroupIso.W5Deep.matK q.1 k).p (GroupIso.W5Deep.matK q.1 k).d
            (GroupIso.W5Deep.flagA (GroupIso.W5Deep.matK q.1 k)) s)) →
    64 * coordN w ≤ 63 * g.1.d k

/-! ### The charges -/

/-- **A bad-tuple family** (the marked alternative of `tensor:affine-reduction`, with `tensor:field-quotient-alternative`(ii) and `tensor:g7-centralizer-progress`;
its charge, `tensor:g7-image-budget`): at most `p^{6c}` candidate cosets, `c` the least current
argument dimension (at most six marks in arguments of that dimension, `tensor:affine-reduction`), and an
argument `k` (the operator argument) on which every child has only large natural constituents of
dimension at most `63/64 dim V_k` (`NatSmall`), so that the ensuing group reductions complete the
comparison or reach a reset (a final charge, `tensor:g7-image-budget`). -/
def TupleCharge (C : ℕ) (g : CallSt) (pl : GroupIso.ThreeTensor.TTI.TPlan) : Prop :=
  pl.1.length ≤ pOf g ^ (6 * minDim g) ∧
    ∃ k < 3, ∀ j < pl.1.length, NatSmall C g (plQ g pl j) k

/-- **A high-rank marked family** (`tensor:g7-unbalanced-pairing`(iii), with
`tensor:g7-offdiagonal-progress`; its charge, `tensor:g7-image-budget`): at most `p^{2c}`
candidate cosets, `c` the least current argument dimension (the paired arguments, of dimension
`b = c`), and in every child the measure `ν` is smaller by at least `r/2 ≥ c/128`, that is
`2c ≤ 256 (ν - ν')` ("its exponent is at most `2c` and at most `256(ν - ν')`", `tensor:g7-image-budget`). -/
def NuCharge (C : ℕ) (g : CallSt) (pl : GroupIso.ThreeTensor.TTI.TPlan) : Prop :=
  pl.1.length ≤ pOf g ^ (2 * minDim g) ∧
    ∀ j < pl.1.length, 2 * minDim g + 256 * nuSel C (plQ g pl j) ≤ 256 * nuSel C g

/-- **The charge of an output of the remaining alternatives of Step G7** (`tensor:affine-reduction`; `tensor:g7-image-budget`): every plan of the output `o` at `g`
has at most one candidate coset ("The other exits produce at most one recursive coset or complete
all their cases locally"), or is a marked contraction family: a bad-tuple family (`TupleCharge`)
or a high-rank marked family (`NuCharge`). -/
def G7Charge (C : ℕ) (g : CallSt) (o : TLoc) : Prop :=
  ∀ pl, o.1 = some pl → pl.1.length ≤ 1 ∨ TupleCharge C g pl ∨ NuCharge C g pl

/-- **The charge bounds the number of candidate cosets by `p^{6c}`** (`W12G7.CountOut`, `tensor:affine-reduction`). -/
theorem countOut_of_charge {C : ℕ} {g : CallSt} {o : TLoc} (hp : 0 < pOf g)
    (h : G7Charge C g o) : GroupIso.W12G7.CountOut g o := by
  intro pl hpl
  rcases h pl hpl with h1 | ⟨h6, -⟩ | ⟨h2, -⟩
  · exact h1.trans (Nat.one_le_pow _ _ hp)
  · exact h6
  · exact h2.trans (Nat.pow_le_pow_right hp (by omega))

end GroupIso.W14G7P
