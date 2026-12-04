import GroupIso.Classical.CharTwo.Common
import GroupIso.Classical.P6bC2Adj.ChainInj
import GroupIso.Classical.P6bC2Adj.AdjSteps
import GroupIso.Classical.F1ClMod.Mixed
import GroupIso.Classical.F2ClMod.Joint

/-!
# Characteristic two (Appendix C.4): part Adjoint

Split verbatim from `GroupIso/Classical/CharTwo.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.

`family:binary-adjoint` (`family:adjoint-modules`): `chainInjectives_of_jointChainAlgebra` is proved
(P6, wave 2; helpers in `Classical/P6bC2Adj/Inj.lean`, `Factor.lean`, `Joint.lean`,
`ChainInj.lean`); `binary_adjoint_chainProps` and `binary_adjoint_jointChainAlgebra` are proved from
the steps `P6bC2Adj.binary_adjoint_chain_nonsplit`, `P6bC2Adj.binary_adjoint_chain_semisimple` and
`P6bC2Adj.binary_adjoint_singleChain_surj` (`Classical/P6bC2Adj/AdjSteps.lean`, proved in wave 4).
Mixed families (other factor types, odd `n_i`): `family_binary_adjoint_mixed` (wave F1). The
separate semisimple factors of composition-disjoint simple types (`family:binary-adjoint`):
`family_binary_adjoint_separate`, and the full statement `family_binary_adjoint_full` (wave F2,
helpers in `Classical/F2ClMod/`). `family_binary_adjoint_types`
(`Classical/F4Inj/BinaryTypes.lean`) gives the simple-type classification.
-/

namespace GroupIso.Classical

open Matrix

/-! ## Adjoint modules -/

/-- **The chain of one adjoint module** (`family:binary-adjoint`; proof of `family:binary-adjoint`): the first paragraph
of the proof of `family:binary-adjoint` with the coefficient fields of its second paragraph, for
one stable special linear or special unitary factor in characteristic 2. The input `hGT` is the
absolute irreducibility of the adjoint constituent `M₀/(M₀ ∩ K I)` of `End_K(V)` under conjugation
([GuralnickTiep2005, §3.2] with [SteinbergLectures, Thm 43];
`Cited.guralnickTiep05_adjoint_absIrred`), and `hperf` is perfectness of the stable factor
(`Cited.steinberg81_derived_perfect_centralExt_split`), which gives `H¹(D, K) = 0` for the nonsplit
clauses.

Proved: for `n` odd the trace splits the scalar line (`chain_split`) and the semisimplicity is
the step `P6bC2Adj.binary_adjoint_chain_semisimple`; for `n` even the strict chain
`K_i I < M₀ < M` is `P6bC2Adj.binary_adjoint_chain_strict` and the simple middle factor with the
nonsplit extensions and the cardinality is the step `P6bC2Adj.binary_adjoint_chain_nonsplit` (all
proved, in `Classical/P6bC2Adj/AdjSteps.lean`; the coefficient field comes from torus averages of
root elements instead of the trace computation of `family:binary-adjoint`). -/
theorem binary_adjoint_chainProps {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hGT : Cited.IsAbsIrredSubquot (Cited.clPairRep 2 F 0 false 0 true) Cited.traceZeroSub
      (Cited.traceZeroSub ⊓ Cited.scalarLine))
    (hperf : ⁅(⊤ : Subgroup F.derived), (⊤ : Subgroup F.derived)⁆ = ⊤) :
    ChainProps F (Even n) := by
  refine ⟨fun heven => ?_, fun hodd => ?_⟩
  · have hst := P6bC2Adj.binary_adjoint_chain_strict F hV (by have := hS.1; omega) hF heven
    exact ⟨hst.1, hst.2, P6bC2Adj.binary_adjoint_chain_nonsplit F hV hS hF hGT hperf heven⟩
  have hd : ¬2 ∣ n := fun h => hodd (even_iff_two_dvd.2 h)
  exact ⟨(chain_split (p := 2) F hV hd).1, (chain_split (p := 2) F hV hd).2,
    P6bC2Adj.binary_adjoint_chain_semisimple F hV hS hF hGT hperf hodd⟩

/-- **The joint chain algebra in characteristic 2** (`family:binary-adjoint`; proof of `family:binary-adjoint`), all
factors with even natural dimension. The inputs are the chains of `binary_adjoint_chainProps`,
perfectness of the stable factors (`Cited.steinberg81_derived_perfect_centralExt_split`), the
absolute irreducibility of all Frobenius twists of the adjoint constituents
(`Cited.guralnickTiep05_adjoint_absIrred`), and the composition-disjointness of adjoint twists that
are not linked (`Cited.steinberg_eqTwist_disjoint`; for `SL` twists distinct modulo
`e = [K : F_2]`, for `SU` modulo `f = [K₀ : F_2]`).

Proved. The factors of the Lean statement are distinct factors of the direct product
`D = ∏ D_i`, which act independently, so the joint algebra is assembled from the single-chain
algebras (`jointChainAlgebra_of_single`, proved; `ρ(g) - 1 = Σ_i (ρ_i(g_i) - 1)` and
`ρ_i(g) - 1 = ρ(g e_i) - ρ(1)`), and the Frobenius-descent separation of `family:binary-adjoint`
(`family:augmentation-descent`) is not needed. For one factor the inclusion of the augmentation
ideal in `R_i` is `augIdeal_isChainBlock` and the equality is the step
`P6bC2Adj.binary_adjoint_singleChain_surj` (`family:binary-adjoint`; both proved; `hST` is not used
there). -/
theorem binary_adjoint_jointChainAlgebra {t : ℕ} (Fs : Fin t → ClFactor 2)
    (hF : ClProd.Stable Fs)
    (hlin : ∀ i, (Fs i).form = .linear ∨ ∃ σ H, (Fs i).form = .unitary σ H)
    (heven : ∀ i, Even (Fs i).n) (hch : ∀ i, ChainProps (Fs i).form (Even (Fs i).n))
    (hperf : ∀ i, ⁅(⊤ : Subgroup (Fs i).form.derived), (⊤ : Subgroup (Fs i).form.derived)⁆ = ⊤)
    (hGT : ∀ i r d, Cited.IsAbsIrredSubquot (Cited.clPairRep 2 (Fs i).form r d r (!d))
      Cited.traceZeroSub (Cited.traceZeroSub ⊓ Cited.scalarLine))
    (hST : ∀ i r r', ¬Cited.eqTwistLinked 2 (Fs i).form r false true r' false true →
      ∀ N P N' P', IsSimpleSubquot (Cited.clPairRep 2 (Fs i).form r false r true) N P →
        Cited.IsNontrivSubquot (Cited.clPairRep 2 (Fs i).form r false r true) N P →
        IsSimpleSubquot (Cited.clPairRep 2 (Fs i).form r' false r' true) N' P' →
        ¬SubquotIso (Cited.clPairRep 2 (Fs i).form r false r true) N P
          (Cited.clPairRep 2 (Fs i).form r' false r' true) N' P') :
    JointChainAlgebra Fs :=
  jointChainAlgebra_of_single Fs fun i a =>
    ⟨fun ⟨_, hA, hAa⟩ => isChainBlock_congr _ hAa (augIdeal_isChainBlock _ (hF i).1 hA),
      fun ha => P6bC2Adj.binary_adjoint_singleChain_surj (Fs i) (hF i).1 (hF i).2 (hlin i)
        (heven i) (hch i) (hperf i) (hGT i) (hST i) a ha⟩

/-- **Dual primitive right ideals of the joint chain algebra** (`family:binary-adjoint`, with the
argument of `family:chain-injectives`): for special linear and special unitary
factors whose chains are nonsplit (`ChainProps` with `div` true), the joint enveloping algebra
`F_p I + ⊕_i R_i` (`JointChainAlgebra`) has the injective modules `ChainInjectives`.

Proved (P6, wave 2), in any characteristic. `M_i/K_i I` and `(⊕_i M_i)/P_*` are injective as duals
of the right ideals `e_i A` and `e_0 A` through the field-trace pairings of `family:chain-injectives`
(`P6bC2Adj.atIdx_injective`, `P6bC2Adj.jN_injective`, from the perfect-pairing criterion
`P6bC2Adj.isAInjective_of_pairing`); nondegeneracy on the side of the right ideal uses that
`Mat(n_i, K_i)` is the `K_i`-span of `M_i` (`P6bC2Adj.envFp_eq_zero_of_adjM`). The essential
socles come from the full row blocks of `R_i` (`P6bC2Adj.atIdx_socle`, `P6bC2Adj.jN_socle`). Only
`K_i I < M_{i,0}` is used from `ChainProps`; the hypothesis `0 < t` is not needed. -/
theorem chainInjectives_of_jointChainAlgebra {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)
    (hF : ClProd.Stable Fs)
    (hlin : ∀ i, (Fs i).form = .linear ∨ ∃ σ H, (Fs i).form = .unitary σ H)
    (div : Fin t → Prop) (hdiv : ∀ i, div i) (hch : ∀ i, ChainProps (Fs i).form (div i))
    (hJ : JointChainAlgebra Fs) (ht : 0 < t) : ChainInjectives Fs := by
  -- `0 < t` is not needed: for `t = 0` the trivial-type injective is `0/0`
  have _hpos : 0 < t := ht
  have hsc : ∀ i, scalM (Fs i).form < adjM0 (Fs i).form := fun i => ((hch i).1 (hdiv i)).1
  exact chainInjectives_of_core Fs
    ⟨fun i => ⟨P6bC2Adj.atIdx_injective Fs hF hJ hlin i (hsc i),
        fun X hX hlt hle => P6bC2Adj.atIdx_socle Fs hF hJ i X hX hlt hle⟩,
      P6bC2Adj.jN_injective Fs hF hJ hlin hsc,
      fun X hX hlt hle => P6bC2Adj.jN_socle Fs hF hJ hlin X hX hsc hlt hle⟩

/-- **`family:binary-adjoint`**, `p = 2`, stable range, special linear or special
unitary factors (`M = End_K(K^n)` over `K`, resp. the Hermitian matrices over `K₀`):

1. if `n` is even, the nonsplit chain `K_i I < M₀ < M` with `H = M₀/K_i I` simple of
   `K_i`-dimension `n² - 2`; if `n` is odd, `M = K_i I ⊕ M₀` is semisimple (`ChainProps`);
2. on a joint sum of the nonsimple components (all `n_i` even), the prime-field enveloping algebra
   is `F_2 I + ⊕_i R_i` (`JointChainAlgebra`);
3. the indecomposable injectives are the quotient models of `family:chain-injectives` with
   `p = 2` (`ChainInjectives`).

Proved from the steps `binary_adjoint_chainProps` (1), `binary_adjoint_jointChainAlgebra` (2) and
`chainInjectives_of_jointChainAlgebra` (3), with the cited inputs
`Cited.guralnickTiep05_adjoint_absIrred`, `Cited.steinberg_eqTwist_disjoint` and
`Cited.steinberg81_derived_perfect_centralExt_split`; (1) and (2) rest on the steps
`P6bC2Adj.binary_adjoint_chain_nonsplit`, `P6bC2Adj.binary_adjoint_chain_semisimple` and
`P6bC2Adj.binary_adjoint_singleChain_surj` (proved in wave 4).

`Cited.steinberg_eqTwist_disjoint` is still passed along (as the hypothesis `hST` of
`binary_adjoint_jointChainAlgebra`), so the proof term mentions it, but it is logically unused:
`binary_adjoint_singleChain_surj` does not use `hST`, and of `hGT` only the twist `r = 0`. A later
cleanup may drop this dependency. -/
theorem family_binary_adjoint {t : ℕ} (Fs : Fin t → ClFactor 2)
    (hF : ClProd.Stable Fs)
    (hlin : ∀ i, (Fs i).form = .linear ∨ ∃ σ H, (Fs i).form = .unitary σ H) :
    (∀ i, ChainProps (Fs i).form (Even (Fs i).n)) ∧
    ((∀ i, Even (Fs i).n) → JointChainAlgebra Fs) ∧
    ((∀ i, Even (Fs i).n) → 0 < t → ChainInjectives Fs) := by
  have hGT : ∀ i r d, Cited.IsAbsIrredSubquot (Cited.clPairRep 2 (Fs i).form r d r (!d))
      Cited.traceZeroSub (Cited.traceZeroSub ⊓ Cited.scalarLine) := fun i r d =>
    Cited.guralnickTiep05_adjoint_absIrred (p := 2) (Fs i).form (hF i).1 (hF i).2 (hlin i) r d
  have hperf : ∀ i, ⁅(⊤ : Subgroup (Fs i).form.derived), (⊤ : Subgroup (Fs i).form.derived)⁆ = ⊤ :=
    fun i => (Cited.steinberg81_derived_perfect_centralExt_split (p := 2) (Fs i).form (hF i).1
      (Or.inl (hF i).2)).1
  have hch : ∀ i, ChainProps (Fs i).form (Even (Fs i).n) := fun i =>
    binary_adjoint_chainProps (Fs i).form (hF i).1 (hF i).2 (hlin i) (hGT i 0 false) (hperf i)
  have hJ : (∀ i, Even (Fs i).n) → JointChainAlgebra Fs := fun heven =>
    binary_adjoint_jointChainAlgebra Fs hF hlin heven hch hperf hGT (fun i r r' hl N P N' P' h₁ h₂ h₃ =>
        Cited.steinberg_eqTwist_disjoint (p := 2) (Fs i).form (hF i).1 (hF i).2 r false true r'
          false true hl N P N' P' h₁ h₂ h₃)
  exact ⟨hch, hJ, fun heven ht =>
    chainInjectives_of_jointChainAlgebra Fs hF hlin (fun i => Even (Fs i).n) heven hch (hJ heven) ht⟩

/-- **`family:binary-adjoint`, mixed families** (`family:binary-adjoint`). For an arbitrary stable
family `Fs` in characteristic 2 (any classical types) and an injective enumeration `ι` of some
special linear or special unitary factors with `n_{ι j}` even (in the paper: all the adjoint
components with a nonsplit chain):

1. the joint algebra of the subfamily on `⊕_j M_j` is `F_2 I + ⊕_j R_j` (`JointChainAlgebra`), and
   it is the enveloping algebra of the *whole* product `D` on `⊕_j Mat(n_{ι j}, K_{ι j})`: the
   prime-field enveloping algebras of `D` (`W4OddR.chainRep`) and of the subproduct coincide;
2. if `0 < t'`, the subfamily has the injective modules `ChainInjectives`, and these are injective
   over the enveloping algebra of the whole product, with the same essential socles.

So clauses (2) and (3) of `family_binary_adjoint`, stated for families of special linear and
unitary factors all with even `n_i`, hold without cutting down the group. Proved (wave F1) from
`family_binary_adjoint` for the subfamily, `F1ClMod.envFp_comp_surjective` and
`F1ClMod.chainInjectives_pullback` (the factors outside `ι` act trivially on
`⊕_j Mat(n_{ι j}, K_{ι j})`, so `D` acts through the surjection `W4OddR.subProj`). -/
theorem family_binary_adjoint_mixed {t t' : ℕ} (Fs : Fin t → ClFactor 2) (hF : ClProd.Stable Fs)
    (ι : Fin t' → Fin t) (hι : Function.Injective ι)
    (hlin : ∀ j, (Fs (ι j)).form = .linear ∨ ∃ σ H, (Fs (ι j)).form = .unitary σ H)
    (heven : ∀ j, Even (Fs (ι j)).n) :
    (JointChainAlgebra (W4OddR.subFam Fs ι) ∧
      envFp (W4OddR.chainRep Fs ι) = envFp (jointConjRep (W4OddR.subFam Fs ι))) ∧
    (0 < t' → ChainInjectives (W4OddR.subFam Fs ι) ∧
      (∀ j, IsAInjective (W4OddR.chainRep Fs ι) (W4OddR.chainRep Fs ι)
          (atIdx (W4OddR.subFam Fs ι) j (adjM (Fs (ι j)).form))
          (atIdx (W4OddR.subFam Fs ι) j (scalM (Fs (ι j)).form)) ∧
        ∀ X : AddSubgroup (P6bC2Adj.JW (W4OddR.subFam Fs ι)), IsInv (W4OddR.chainRep Fs ι) X →
          atIdx (W4OddR.subFam Fs ι) j (scalM (Fs (ι j)).form) < X →
          X ≤ atIdx (W4OddR.subFam Fs ι) j (adjM (Fs (ι j)).form) →
          atIdx (W4OddR.subFam Fs ι) j (adjM0 (Fs (ι j)).form) ≤ X) ∧
      (IsAInjective (W4OddR.chainRep Fs ι) (W4OddR.chainRep Fs ι)
          (AddSubgroup.pi Set.univ fun j => adjM (Fs (ι j)).form)
          (traceDen (W4OddR.subFam Fs ι)) ∧
        ∀ X : AddSubgroup (P6bC2Adj.JW (W4OddR.subFam Fs ι)), IsInv (W4OddR.chainRep Fs ι) X →
          traceDen (W4OddR.subFam Fs ι) < X →
          X ≤ AddSubgroup.pi Set.univ (fun j => adjM (Fs (ι j)).form) →
          AddSubgroup.pi Set.univ (fun j => scalM (Fs (ι j)).form) ≤ X)) := by
  have h := family_binary_adjoint (W4OddR.subFam Fs ι) (fun j => hF (ι j)) hlin
  refine ⟨⟨h.2.1 heven, F1ClMod.envFp_comp_surjective _ _ (W4OddR.subProj_surjective Fs ι hι)⟩,
    fun ht => ?_⟩
  have hc := h.2.2 heven ht
  exact ⟨hc, F1ClMod.chainInjectives_pullback Fs ι hι hc⟩

/-- **`family:binary-adjoint`, composition-disjoint simple types** (`family:binary-adjoint`: "The scalar
coordinate is shared; composition-disjoint nontrivial simple types give separate semisimple
factors"). For an arbitrary stable family `Fs` in characteristic 2, an injective enumeration `ι`
of special linear or special unitary factors with `n_{ι j}` even (the adjoint components with a
nonsplit chain), and a finite `F_2`-module `S` for the whole product whose composition factors are
nontrivial and not isomorphic to any middle factor `H_j = M_{j,0}/K_j I`
(`F2ClMod.RemainingTypes`): the prime-field enveloping algebra on `(⊕_j M_{ι j}) ⊕ S` is the
product of `F_2 I + ⊕_j R_j` and the enveloping algebra of `S`, which is a semisimple ring when `S`
is semisimple (`F2ClMod.JointSeparate`).

Proved (wave F2) from `F2ClMod.jointChain_separate` (two-sided Chinese remainder theorem
`family_joint_enveloping_splitting` on composition-disjoint summands), with the chains of
`family_binary_adjoint` and the joint chain algebra of `family_binary_adjoint_mixed`. -/
theorem family_binary_adjoint_separate {t t' : ℕ} (Fs : Fin t → ClFactor 2)
    (hF : ClProd.Stable Fs) (ι : Fin t' → Fin t) (hι : Function.Injective ι)
    (hlin : ∀ j, (Fs (ι j)).form = .linear ∨ ∃ σ H, (Fs (ι j)).form = .unitary σ H)
    (heven : ∀ j, Even (Fs (ι j)).n) {S : Type*} [AddCommGroup S] [Finite S]
    (σ : Representation ℤ (ClProd Fs) S) (hpS : ∀ x : S, 2 • x = 0)
    (htypes : F2ClMod.RemainingTypes (W4OddR.subFam Fs ι) (W4OddR.subProj Fs ι) σ) :
    F2ClMod.JointSeparate (W4OddR.subFam Fs ι) (W4OddR.subProj Fs ι) σ :=
  F2ClMod.jointChain_separate _ _ σ (fun j => (hF (ι j)).1)
    (W4OddR.subProj_surjective Fs ι hι)
    (fun j => (((family_binary_adjoint (W4OddR.subFam Fs ι) (fun j => hF (ι j)) hlin).1 j).1
      (heven j)).2.2.1)
    (family_binary_adjoint_mixed Fs hF ι hι hlin heven).1.1 hpS htypes

/-- **`family:binary-adjoint`, full statement** (`family:binary-adjoint`), `p = 2`, stable range: the
clauses of `family_binary_adjoint` for special linear and unitary families, and for an arbitrary
stable family and every injective enumeration `ι` of special linear or unitary factors with even
`n_{ι j}`: the joint algebra `F_2 I + ⊕_j R_j` as the enveloping algebra of the whole product
(`family_binary_adjoint_mixed`), and the separate factors of the remaining composition-disjoint
simple types (`family_binary_adjoint_separate`). It implies `family_binary_adjoint`. -/
theorem family_binary_adjoint_full {t : ℕ} (Fs : Fin t → ClFactor 2) (hF : ClProd.Stable Fs) :
    ((∀ i, (Fs i).form = .linear ∨ ∃ σ H, (Fs i).form = .unitary σ H) →
      (∀ i, ChainProps (Fs i).form (Even (Fs i).n)) ∧
      ((∀ i, Even (Fs i).n) → JointChainAlgebra Fs) ∧
      ((∀ i, Even (Fs i).n) → 0 < t → ChainInjectives Fs)) ∧
    ∀ (t' : ℕ) (ι : Fin t' → Fin t), Function.Injective ι →
      (∀ j, (Fs (ι j)).form = .linear ∨ ∃ σ H, (Fs (ι j)).form = .unitary σ H) →
      (∀ j, Even (Fs (ι j)).n) →
      (JointChainAlgebra (W4OddR.subFam Fs ι) ∧
        envFp (W4OddR.chainRep Fs ι) = envFp (jointConjRep (W4OddR.subFam Fs ι))) ∧
      ∀ (S : Type) [AddCommGroup S] [Finite S] (σ : Representation ℤ (ClProd Fs) S),
        (∀ x : S, 2 • x = 0) →
        F2ClMod.RemainingTypes (W4OddR.subFam Fs ι) (W4OddR.subProj Fs ι) σ →
        F2ClMod.JointSeparate (W4OddR.subFam Fs ι) (W4OddR.subProj Fs ι) σ :=
  ⟨fun hlin => family_binary_adjoint Fs hF hlin, fun _ ι hι hlin heven =>
    ⟨(family_binary_adjoint_mixed Fs hF ι hι hlin heven).1, fun _ _ _ σ hpS htypes =>
      family_binary_adjoint_separate Fs hF ι hι hlin heven σ hpS htypes⟩⟩

end GroupIso.Classical
