import GroupIso.Classical.W4OddR.ChainInjSep
import GroupIso.Classical.W4OddR.Emb.HomDecomp
import GroupIso.Classical.OddImage
import GroupIso.Classical.F1ClMod.OddDim
import GroupIso.Classical.F1ClMod.Mixed
import GroupIso.Classical.F2ClMod.Joint

/-!
# `family:chain-injectives` (odd characteristic)

`family:matrix-enveloping-algebras-injective-quotients`. Moved from `GroupIso/Classical/OddCharBase.lean` in wave 4 (statements
unchanged, docstrings updated), so that the proofs can use the helpers of `Classical/P6bC2Adj/` and
`Classical/W4OddR/`, which import `OddCharBase`. `OddWhole/Main.lean` imports this module, so
`OddChar.lean` still re-exports it.

* **`family:chain-injectives`**: `family_chain_injectives`. Proved modulo the cited inputs
  of `family:odd-image` (`OddImage.lean`); its last elementary sub-step,
  `W4OddR.crossFactor_semisimple` (products of basic modules of distinct factors are semisimple),
  was proved in wave 5.
  Part (1): `chain_injectives_models` from the essential socles (`P6bOddImg.socle_single`,
  `P6bOddImg.socle_trace`) and the injectivity `chain_injectives_injective` (wave 4: the
  separating element `W4OddR.exists_joint_sep` and the dual right ideals of
  `W4OddR/ChainInjSep.lean`). Part (2): `chain_injectives_embedding` (wave 4,
  helpers in `W4OddR/Emb/`), the embedding of every subquotient `N/P` of a `HomSum` in a target
  model (`family:chain-injectives`).

Wave F1 (key `ClMod`, helpers in `Classical/F1ClMod/`): `family_chain_injectives_full` adds the
missing clauses: the polynomial auxiliary dimension (`chain_injectives_embedding_dim`, `family:chain-injectives`) and mixed families in which only some factors have `p ∣ n_i`
(`family_chain_injectives_mixed`); `family_odd_image_mixed` is the corresponding clause of
`family:odd-image` (`family:matrix-enveloping-algebras-injective-quotients`), placed here because it uses the subfamily machinery of
`W4OddR/Emb/Chain.lean`.

Wave F2 (key `ClMod`, helpers in `Classical/F2ClMod/`): `family_odd_image_separate` states and
proves the last clause of `family:odd-image` ("the remaining nontrivial simple
module types give separate semisimple algebra factors"), and `family_odd_image_full` collects all
clauses of `family:odd-image` (it implies `family_odd_image`).
-/

namespace GroupIso.Classical

open Matrix

/-- **Step of `family:chain-injectives`: injectivity of the chain models** (`family:chain-injectives`;
proof of `family:chain-injectives`), all factors with a nonsplit chain (`p ∣ n_i`, at least one factor). Over the
prime-field enveloping algebra `A` of the joint conjugation action on `⊕_i Mat(n_i, K_i)`,
`M_i/K_i I` (in the summand `i`) and `(⊕_i M_i)/P_*` are injective (`IsAInjective`).

Proved (wave 4, helpers in `Classical/W4OddR/`), from the cited facts `hf`, the chain `hc` and the
joint chain algebra `hj`:

* `A` separates `⊕_i M_i` from the rest of `⊕_i Mat(n_i, K_i)` (`family:odd-image`):
  an element `z ∈ A` is the identity on `⊕_i M_i` and annihilates every element of `A` vanishing
  there (`W4OddR.exists_joint_sep`). For `SL` and `SU` nothing is left (`Mat(n, K)` is the
  `K`-span of `M`); for `Sp` and `Ω`, `Mat(n, K) = M ⊕ Sk` with `Sk` absolutely irreducible
  (`hf.formAdjoint`) of dimension different from `dim H`, and the two-sided Chinese remainder
  argument is `W4OddR.exists_sep` over `K`, brought into the prime-field algebra by a root
  element;
* the dual right ideals (equation `family:dual-right-evaluation`, `family:cogenerators`): for the
  idempotents `e₀` (identity on both scalar positions of every chain, zero on every `H_i`) and
  `e_i` (a rank-one element of the middle matrix algebra), realized in `A` by `hj` and multiplied
  by `z`, the field-trace pairings identify `D(z e₀ A)` with `(⊕_i M_i)/P_*` and `D(z e_i A)` with
  `M_i/K_i I` (`W4OddR.jN_injective_sep`, `W4OddR.atIdx_injective_sep`, the proofs of
  `P6bC2Adj.jN_injective` and `P6bC2Adj.atIdx_injective` for every type); injectivity of such a
  dual is `P6bC2Adj.isAInjective_of_pairing`.

`ht`, `hsame` and `hs` are not used. -/
theorem chain_injectives_injective {p t : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (Fs : Fin t → ClFactor p) (hF : ClProd.Stable Fs) (hdiv : ∀ i, p ∣ (Fs i).n) (ht : 0 < t)
    (hf : ∀ i, OddFactorFacts p (Fs i).form) (hc : ∀ i, ChainProps (Fs i).form (p ∣ (Fs i).n))
    (hsame : ∀ i, SameFactorDecomp Fs i) (hs : ∀ i, SingleChainAlgebra (Fs i).form)
    (hj : JointChainAlgebra Fs) :
    (∀ i, IsAInjective (jointConjRep Fs) (jointConjRep Fs) (atIdx Fs i (adjM (Fs i).form))
      (atIdx Fs i (scalM (Fs i).form))) ∧
    IsAInjective (jointConjRep Fs) (jointConjRep Fs)
      (AddSubgroup.pi Set.univ fun i => adjM (Fs i).form) (traceDen Fs) := by
  -- `ht`, `hsame` and `hs` are not needed
  have _ := ht
  have _ := hsame
  have _ := hs
  obtain ⟨z, hzE, hzN, hz0⟩ := W4OddR.exists_joint_sep Fs hp hF hdiv hf
  have hsc : ∀ i, scalM (Fs i).form < adjM0 (Fs i).form := fun i => ((hc i).1 (hdiv i)).1
  exact ⟨fun i => W4OddR.atIdx_injective_sep Fs hp hF hj z hzE hzN hz0 i (hsc i),
    W4OddR.jN_injective_sep Fs hp hF hj z hzE hzN hz0 hsc⟩

/-- **Step of `family:chain-injectives`: the injective modules** (`family:chain-injectives`; proof of `family:chain-injectives`). Proved: the injectivity of `M_i/K_i I` and of `(⊕_i M_i)/P_*` over the enveloping
algebra is `chain_injectives_injective` (the dual right ideals `D(eA)`). The essential socles: an
invariant subgroup strictly above `K_i I` in `M_i` contains
`M_{i,0}` (`P6bOddImg.socle_single`), and one strictly above `P_*` in `⊕_i M_i` contains
`⊕_i K_i I` (`P6bOddImg.socle_trace`), because the single-chain algebras (`hs`) move a vector of
`M_i \ K_i I` to every element of `M_{i,0}`, and the trace `Tr_{K_i/F_p}` does not vanish on the
defining field. (Part (3) of `ChainInjectives`, the fixed denominators, is
`chainInjectives_of_core`, proved.) -/
theorem chain_injectives_models {p t : ℕ} [Fact p.Prime] (hp : p ≠ 2) (Fs : Fin t → ClFactor p)
    (hF : ClProd.Stable Fs) (hdiv : ∀ i, p ∣ (Fs i).n) (ht : 0 < t)
    (hf : ∀ i, OddFactorFacts p (Fs i).form) (hc : ∀ i, ChainProps (Fs i).form (p ∣ (Fs i).n))
    (hsame : ∀ i, SameFactorDecomp Fs i) (hs : ∀ i, SingleChainAlgebra (Fs i).form)
    (hj : JointChainAlgebra Fs) : ChainInjectivesCore Fs := by
  obtain ⟨hinj, hinj'⟩ := chain_injectives_injective hp Fs hF hdiv ht hf hc hsame hs hj
  exact ⟨fun i => ⟨hinj i, fun X hX hlt hle =>
      P6bOddImg.socle_single Fs hp hF i (hs i) X hX hlt hle⟩, hinj', fun X hX hlt hle => P6bOddImg.socle_trace Fs hp hF hdiv hs X hX hlt hle⟩

/-- **Step of `family:chain-injectives`: embedding in target models** (`family:chain-injectives`; proof of `family:chain-injectives`). For every `HomSum` `B` and invariant `P ≤ N ≤ B`, the subquotient `N/P` embeds
equivariantly in an odd-characteristic target model `B'/C'`.

Proved (wave 4, `W4OddR.embeds_of_odd_image`, helpers in `Classical/W4OddR/Emb/`; its sub-step
`W4OddR.crossFactor_semisimple` was proved in wave 5):

* `B = S ⊕ Σ_k R_k` with `S` semisimple and `R_k ≅ M_{i_k}`, `p ∣ n_{i_k}` (`W4OddR.homSum_decomp`):
  each summand `Hom(X, Y) = Y ⊗ X^*` is a same-factor product (`hsame`), a product of basic modules
  of distinct factors (`crossFactor_semisimple`) or trivial;
* the targets are the chain injectives `M_j/K_j I` and `(⊕_j M_j)/P_*` of the factors with
  `p ∣ n_j`, in the target model `⊕_j Hom(V_j, V_j)` with fixed scalar denominators
  (`W4OddR.chainModel`), injective over their enveloping algebra (`W4OddR.isAInjective_chain`, the
  proof of `chain_injectives_injective` for that subfamily);
* the simple submodules of `S` that embed in a target are split off; what remains, `S_o`, is a
  direct summand meeting no linked constituent, so every invariant subgroup splits along
  `B = X ⊕ S_o` (`W4OddR.goursat`; the semisimple blocks of `family:odd-image`);
* each `x ∈ N \ P` is detected either by a projection onto a submodule of `S_o ≤ B` (the
  semisimple factors embed in their original tensor summands, `family:chain-injectives`), or, through a
  maximal `P' ≥ P` avoiding `x`, by an embedding of a simple subquotient of `X` in a chain
  injective, extended to `X` by injectivity (`family:chain-injectives`); the maps for all `x` form one
  target model (`W4OddR.embeds_of_local`; `family:cogenerator`, `family:chain-injectives`, with one copy
  per vector; `chain_injectives_embedding_dim` uses only `dim(N/P)` copies and bounds the size). -/
theorem chain_injectives_embedding {p t : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (Fs : Fin t → ClFactor p) (hF : ClProd.Stable Fs) (hf : ∀ i, OddFactorFacts p (Fs i).form)
    (hc : ∀ i, ChainProps (Fs i).form (p ∣ (Fs i).n)) (hsame : ∀ i, SameFactorDecomp Fs i)
    (hs : ∀ i, p ∣ (Fs i).n → SingleChainAlgebra (Fs i).form) :
    ∀ (Hs : HomSum Fs) (Nq Pq : AddSubgroup Hs.B), Pq ≤ Nq → IsInv Hs.rep Nq → IsInv Hs.rep Pq →
      ∃ Mo : OddTargetModel Fs, EmbedsAdd Hs.rep Nq Pq Mo.rep ⊤ Mo.C :=
  fun Hs Nq Pq hPN hN hP => W4OddR.embeds_of_odd_image hp hF hf hc hsame hs Hs Nq Pq hPN hN hP

/-- **`family:chain-injectives`**, `p` odd, stable range, for the joint algebra
of `family:odd-image`:

1. if all factors have nonsplit chains (`p ∣ n_i`, at least one factor), `ChainInjectives`: the
   injectives `M_i/K_i I` for the nontrivial simple socles and the single trivial-type injective
   `(⊕_i M_i)/P_*`, as submodules of full matrix modules modulo fixed scalar subspaces;
2. consequently every quotient `N/P` of invariant subspaces of a direct sum of full matrix modules
   of basic modules (a `HomSum`) embeds equivariantly in an odd-characteristic target model `B'/C'`
   (the polynomial auxiliary dimension and mixed families are in `family_chain_injectives_full`).
   If no chain is present, the trivial-type injective is `F_p` (or is omitted); this case is
   covered by (2). -/
theorem family_chain_injectives {p t : ℕ} [Fact p.Prime] (hp : p ≠ 2) (Fs : Fin t → ClFactor p)
    (hF : ClProd.Stable Fs) :
    ((∀ i, p ∣ (Fs i).n) → 0 < t → ChainInjectives Fs) ∧
    ∀ (Hs : HomSum Fs) (Nq Pq : AddSubgroup Hs.B), Pq ≤ Nq → IsInv Hs.rep Nq → IsInv Hs.rep Pq →
      ∃ Mo : OddTargetModel Fs, EmbedsAdd Hs.rep Nq Pq Mo.rep ⊤ Mo.C := by
  have hf : ∀ i, OddFactorFacts p (Fs i).form := fun i =>
    oddFactorFacts hp (Fs i).form (hF i).1 (hF i).2
  have hodd := family_odd_image hp Fs hF
  have hc : ∀ i, ChainProps (Fs i).form (p ∣ (Fs i).n) := fun i => (hodd.1 i).1
  have hsame : ∀ i, SameFactorDecomp Fs i := fun i => (hodd.1 i).2
  have hs : ∀ i, p ∣ (Fs i).n → SingleChainAlgebra (Fs i).form := fun i hdiv =>
    odd_image_singleChain hp (Fs i) (hF i).1 (hF i).2 (hf i) hdiv (hc i)
  exact ⟨fun hdiv ht => chainInjectives_of_core Fs (chain_injectives_models hp Fs hF hdiv ht hf
      hc hsame (fun i => hs i (hdiv i)) (hodd.2 hdiv)),
    chain_injectives_embedding hp Fs hF hf hc hsame hs⟩

/-! ## Wave F1: mixed families and the auxiliary dimension -/

/-- **`family:odd-image`, mixed families** (`family:matrix-enveloping-algebras-injective-quotients`: "the prime-field joint algebra on
the nonsemisimple components is `F_p I + ⊕_i R_i`"). For an arbitrary stable family `Fs` in odd
characteristic and an injective enumeration `ι` of some factors with `p ∣ n_{ι j}` (in the paper:
all of them, the factors carrying the nonsemisimple components `M_{ι j}`), the joint algebra of the
subfamily is `F_p I + ⊕_j R_j` (`JointChainAlgebra`), and it is the enveloping algebra of the
*whole* product `D = ∏_i D_i` on `⊕_j Mat(n_{ι j}, K_{ι j})`: the prime-field enveloping algebras
of `D` (`W4OddR.chainRep`) and of the subproduct coincide. So the existing clause (3) of
`family_odd_image`, stated for families with `p ∣ n_i` for all `i`, holds without cutting down the
group.

Proved (wave F1) from `family_odd_image` for the subfamily and `F1ClMod.envFp_comp_surjective`
(the factors outside `ι` act trivially, so `D` acts through the surjection
`W4OddR.subProj`). -/
theorem family_odd_image_mixed {p t t' : ℕ} [Fact p.Prime] (hp : p ≠ 2) (Fs : Fin t → ClFactor p)
    (hF : ClProd.Stable Fs) (ι : Fin t' → Fin t) (hι : Function.Injective ι)
    (hdiv : ∀ j, p ∣ (Fs (ι j)).n) :
    JointChainAlgebra (W4OddR.subFam Fs ι) ∧
      envFp (W4OddR.chainRep Fs ι) = envFp (jointConjRep (W4OddR.subFam Fs ι)) :=
  ⟨(family_odd_image hp (W4OddR.subFam Fs ι) fun j => hF (ι j)).2 hdiv,
    F1ClMod.envFp_comp_surjective _ _ (W4OddR.subProj_surjective Fs ι hι)⟩

/-- **`family:odd-image`, the remaining simple types** (`family:odd-image`: "The remaining
nontrivial simple module types give separate semisimple algebra factors"; proof of `family:odd-image`). For an
arbitrary stable family `Fs` in odd characteristic, an injective enumeration `ι` of the factors
with `p ∣ n_{ι j}` (the factors carrying the nonsemisimple components `M_{ι j}`), and a finite
`F_p`-module `S` for the whole product `D = ∏_i D_i` whose composition factors are nontrivial and
not isomorphic to any middle factor `H_j = M_{j,0}/K_j I` (`F2ClMod.RemainingTypes`): the
prime-field enveloping algebra of `D` on `(⊕_j M_{ι j}) ⊕ S` is the product of the chain algebra
`F_p I + ⊕_j R_j` and the enveloping algebra of `S`, which is a semisimple ring when `S` is
semisimple (`F2ClMod.JointSeparate`).

In the paper `S` is the sum of the other (semisimple) components of the joint sum of degree-two
tensor products; trivial and `H_j`-isomorphic occurrences are identified with the chain part
before this step (`family:odd-image`), so they are excluded here.

Proved (wave F2) from `F2ClMod.jointChain_separate`: the chain part and `S` are
composition-disjoint (`F2ClMod.compDisjZ_chain`, a Jordan–Hölder step along the chains), so the
two-sided Chinese remainder theorem `family_joint_enveloping_splitting` gives a separating
idempotent; the inputs are the chains (`family_odd_image`) and the joint chain algebra of the
subfamily (`family_odd_image_mixed`). -/
theorem family_odd_image_separate {p t t' : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (Fs : Fin t → ClFactor p) (hF : ClProd.Stable Fs) (ι : Fin t' → Fin t)
    (hι : Function.Injective ι) (hdiv : ∀ j, p ∣ (Fs (ι j)).n) {S : Type*} [AddCommGroup S]
    [Finite S] (σ : Representation ℤ (ClProd Fs) S) (hpS : ∀ x : S, p • x = 0)
    (htypes : F2ClMod.RemainingTypes (W4OddR.subFam Fs ι) (W4OddR.subProj Fs ι) σ) :
    F2ClMod.JointSeparate (W4OddR.subFam Fs ι) (W4OddR.subProj Fs ι) σ :=
  F2ClMod.jointChain_separate _ _ σ (fun j => (hF (ι j)).1)
    (W4OddR.subProj_surjective Fs ι hι)
    (fun j => (((family_odd_image hp Fs hF).1 (ι j)).1.1 (hdiv j)).2.2.1)
    (family_odd_image_mixed hp Fs hF ι hι hdiv).1 hpS htypes

/-- **`family:odd-image`, full statement** (`family:matrix-enveloping-algebras-injective-quotients`), `p` odd, stable range:

1. for each factor, the chain or splitting of `M` (`ChainProps`) and the same-factor products
   (`SameFactorDecomp`): the `M` of the table are the only nonsemisimple same-factor components;
2. for every injective enumeration `ι` of factors with `p ∣ n_{ι j}`, the joint algebra on
   `⊕_j M_{ι j}` is `F_p I + ⊕_j R_j`, and it is the enveloping algebra of the whole product;
3. for such `ι` and every finite `F_p`-module `S` of the whole product whose composition factors
   are the remaining nontrivial simple types, the joint algebra on `(⊕_j M_{ι j}) ⊕ S` is
   `(F_p I + ⊕_j R_j) × envFp S`, with a semisimple second factor when `S` is semisimple.

It implies `family_odd_image` (take `ι = id` in (2)). Proved from `family_odd_image`,
`family_odd_image_mixed` and `family_odd_image_separate`. -/
theorem family_odd_image_full {p t : ℕ} [Fact p.Prime] (hp : p ≠ 2) (Fs : Fin t → ClFactor p)
    (hF : ClProd.Stable Fs) :
    (∀ i : Fin t, ChainProps (Fs i).form (p ∣ (Fs i).n) ∧ SameFactorDecomp Fs i) ∧
    (∀ (t' : ℕ) (ι : Fin t' → Fin t), Function.Injective ι → (∀ j, p ∣ (Fs (ι j)).n) →
      (JointChainAlgebra (W4OddR.subFam Fs ι) ∧
        envFp (W4OddR.chainRep Fs ι) = envFp (jointConjRep (W4OddR.subFam Fs ι))) ∧
      ∀ (S : Type) [AddCommGroup S] [Finite S] (σ : Representation ℤ (ClProd Fs) S),
        (∀ x : S, p • x = 0) →
        F2ClMod.RemainingTypes (W4OddR.subFam Fs ι) (W4OddR.subProj Fs ι) σ →
        F2ClMod.JointSeparate (W4OddR.subFam Fs ι) (W4OddR.subProj Fs ι) σ) :=
  ⟨(family_odd_image hp Fs hF).1, fun _ ι hι hdiv =>
    ⟨family_odd_image_mixed hp Fs hF ι hι hdiv, fun _ _ _ σ hpS htypes =>
      family_odd_image_separate hp Fs hF ι hι hdiv σ hpS htypes⟩⟩

/-- **`family:chain-injectives`, mixed families** (`family:chain-injectives`). For an arbitrary stable
family in odd characteristic and an injective enumeration `ι` of factors with `p ∣ n_{ι j}`, at
least one (`0 < t'`; `family:chain-injectives`: "assumes that at least one nonsimple chain is present"):
the subfamily has the injective modules `ChainInjectives`, and over the enveloping algebra of the
whole product `D` on `⊕_j Mat(n_{ι j}, K_{ι j})` each `M_j/K_j I` and `(⊕_j M_j)/P_*` is injective,
with the essential socles of `ChainInjectives`.

Proved (wave F1) from `family_chain_injectives` for the subfamily and
`F1ClMod.chainInjectives_pullback`. -/
theorem family_chain_injectives_mixed {p t t' : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (Fs : Fin t → ClFactor p) (hF : ClProd.Stable Fs) (ι : Fin t' → Fin t)
    (hι : Function.Injective ι) (hdiv : ∀ j, p ∣ (Fs (ι j)).n) (ht : 0 < t') :
    ChainInjectives (W4OddR.subFam Fs ι) ∧
    (∀ j, IsAInjective (W4OddR.chainRep Fs ι) (W4OddR.chainRep Fs ι)
        (atIdx (W4OddR.subFam Fs ι) j (adjM (Fs (ι j)).form))
        (atIdx (W4OddR.subFam Fs ι) j (scalM (Fs (ι j)).form)) ∧
      ∀ X : AddSubgroup (P6bC2Adj.JW (W4OddR.subFam Fs ι)), IsInv (W4OddR.chainRep Fs ι) X →
        atIdx (W4OddR.subFam Fs ι) j (scalM (Fs (ι j)).form) < X →
        X ≤ atIdx (W4OddR.subFam Fs ι) j (adjM (Fs (ι j)).form) →
        atIdx (W4OddR.subFam Fs ι) j (adjM0 (Fs (ι j)).form) ≤ X) ∧
    (IsAInjective (W4OddR.chainRep Fs ι) (W4OddR.chainRep Fs ι)
        (AddSubgroup.pi Set.univ fun j => adjM (Fs (ι j)).form) (traceDen (W4OddR.subFam Fs ι)) ∧
      ∀ X : AddSubgroup (P6bC2Adj.JW (W4OddR.subFam Fs ι)), IsInv (W4OddR.chainRep Fs ι) X →
        traceDen (W4OddR.subFam Fs ι) < X →
        X ≤ AddSubgroup.pi Set.univ (fun j => adjM (Fs (ι j)).form) →
        AddSubgroup.pi Set.univ (fun j => scalM (Fs (ι j)).form) ≤ X) := by
  have h := (family_chain_injectives hp (W4OddR.subFam Fs ι) fun j => hF (ι j)).1 hdiv ht
  exact ⟨h, F1ClMod.chainInjectives_pullback Fs ι hι h⟩

/-- **Step of `family:chain-injectives`: embedding with polynomial auxiliary dimension** (`family:chain-injectives`, "with polynomial auxiliary dimension"; proof of `family:chain-injectives`). Every invariant subquotient
`N/P` of a `HomSum` `B` embeds equivariantly in an odd-characteristic target model `B'/C'` with
`|B'| ≤ (|B| · |⊕_i Mat(n_i, K_i)|)^k` for some `k` with `p^k |P| ≤ |N|`. In dimensions over
`F_p`: `k ≤ dim(N/P)` and
`dim B' ≤ dim(N/P) · (dim B + Σ_i [K_i : F_p] n_i²) ≤ dim(N/P) · (dim B + d²)`, polynomial in the
input.

Proved (wave F1, `F1ClMod.embeds_of_odd_image_dim`): the local targets of the proof of
`chain_injectives_embedding` are a chain model `⊕_j Hom(V_j, V_j)` or `B` itself
(`W4OddR.localEmbB_of_decomp`), and `dim(N/P)` of them suffice, since each new detecting map lowers
the dimension of the common kernel (`F1ClMod.exists_small_detecting`). -/
theorem chain_injectives_embedding_dim {p t : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (Fs : Fin t → ClFactor p) (hF : ClProd.Stable Fs) :
    ∀ (Hs : HomSum Fs) (Nq Pq : AddSubgroup Hs.B), Pq ≤ Nq → IsInv Hs.rep Nq → IsInv Hs.rep Pq →
      ∃ Mo : OddTargetModel Fs, EmbedsAdd Hs.rep Nq Pq Mo.rep ⊤ Mo.C ∧
        ∃ k : ℕ, p ^ k * Nat.card Pq ≤ Nat.card Nq ∧
          Nat.card Mo.B ≤ (Nat.card Hs.B * ∏ i, Nat.card (Fs i).K ^ ((Fs i).n * (Fs i).n)) ^ k := by
  have hf : ∀ i, OddFactorFacts p (Fs i).form := fun i =>
    oddFactorFacts hp (Fs i).form (hF i).1 (hF i).2
  have hodd := family_odd_image hp Fs hF
  have hc : ∀ i, ChainProps (Fs i).form (p ∣ (Fs i).n) := fun i => (hodd.1 i).1
  have hsame : ∀ i, SameFactorDecomp Fs i := fun i => (hodd.1 i).2
  have hs : ∀ i, p ∣ (Fs i).n → SingleChainAlgebra (Fs i).form := fun i hdiv =>
    odd_image_singleChain hp (Fs i) (hF i).1 (hF i).2 (hf i) hdiv (hc i)
  exact fun Hs Nq Pq hPN hN hP =>
    F1ClMod.embeds_of_odd_image_dim hp hF hf hc hsame hs Hs Nq Pq hPN hN hP

/-- **`family:chain-injectives`, full statement** (`family:chain-injectives`), `p` odd, stable range.

1. If all factors have nonsplit chains (`p ∣ n_i`, at least one factor): `ChainInjectives`.
2. Mixed families: for any injective enumeration `ι` of factors with `p ∣ n_{ι j}` (at least one),
   the subfamily has `ChainInjectives`, and these modules are injective over the enveloping algebra
   of the whole product, with the same essential socles (`family_chain_injectives_mixed`).
3. Every quotient `N/P` of invariant subspaces of a `HomSum` embeds in a target model "with
   polynomial auxiliary dimension": `|B'| ≤ (|B| · |⊕_i Mat(n_i, K_i)|)^k` with
   `p^k |P| ≤ |N|` (`chain_injectives_embedding_dim`). This also covers the case with no chain,
   where the trivial-type injective is `F_p` or is omitted (`family:chain-injectives`).
   `F4Inj.family_chain_injectives_noChain` proves this case for a semisimple joint module.

Implies `family_chain_injectives`. Proved (wave F1). -/
theorem family_chain_injectives_full {p t : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (Fs : Fin t → ClFactor p) (hF : ClProd.Stable Fs) :
    ((∀ i, p ∣ (Fs i).n) → 0 < t → ChainInjectives Fs) ∧
    (∀ (t' : ℕ) (ι : Fin t' → Fin t), Function.Injective ι → (∀ j, p ∣ (Fs (ι j)).n) → 0 < t' →
      ChainInjectives (W4OddR.subFam Fs ι) ∧
      (∀ j, IsAInjective (W4OddR.chainRep Fs ι) (W4OddR.chainRep Fs ι)
          (atIdx (W4OddR.subFam Fs ι) j (adjM (Fs (ι j)).form))
          (atIdx (W4OddR.subFam Fs ι) j (scalM (Fs (ι j)).form))) ∧
      IsAInjective (W4OddR.chainRep Fs ι) (W4OddR.chainRep Fs ι)
        (AddSubgroup.pi Set.univ fun j => adjM (Fs (ι j)).form) (traceDen (W4OddR.subFam Fs ι))) ∧
    ∀ (Hs : HomSum Fs) (Nq Pq : AddSubgroup Hs.B), Pq ≤ Nq → IsInv Hs.rep Nq → IsInv Hs.rep Pq →
      ∃ Mo : OddTargetModel Fs, EmbedsAdd Hs.rep Nq Pq Mo.rep ⊤ Mo.C ∧
        ∃ k : ℕ, p ^ k * Nat.card Pq ≤ Nat.card Nq ∧
          Nat.card Mo.B ≤ (Nat.card Hs.B * ∏ i, Nat.card (Fs i).K ^ ((Fs i).n * (Fs i).n)) ^ k :=
  ⟨(family_chain_injectives hp Fs hF).1, fun _ ι hι hdiv ht =>
    let h := family_chain_injectives_mixed hp Fs hF ι hι hdiv ht
    ⟨h.1, fun j => (h.2.1 j).1, h.2.2.1⟩, chain_injectives_embedding_dim hp Fs hF⟩

end GroupIso.Classical
