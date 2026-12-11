import GroupIso.Classical.Algorithms
import GroupIso.Classical.Alg.Cogen.W8.TwoTarget
import GroupIso.Classical.Alg.Cogen.W8.TwoSpec
import GroupIso.Classical.Alg.Cogen.W8.TwoPolyTime

/-!
# `family:representation-reduction` (i) for `p = 2`: the tensor quotient presentation of `I`

Clause (i) of `family:representation-reduction` asks that "both modules have
explicit matrix and tensor-square quotient presentations: each quotient `A/B` is specified by bases
for `B ≤ A` in the ambient matrix or tensor space, together with its coordinate maps". For odd `p`,
`I = E` and the specification `ReprRedInst.Spec` already gives `E` in the matrix coordinates of an
odd target model (`ReprRedInst.ModelOK`). For `p = 2`, `E` is given in the coordinates of a binary
target model (`ModelOK`), but `ReprRedOut.modI` is only a span quotient of `F_p^{dim I}`.

The characteristic-two construction of the Lean proof takes `I = Q^s = (N/P)^s` (the injectivity of
the paper's `I` is not used; `W8Cogen.twoOut`, `Alg.embAlg`). This file proves that the answer
indeed presents `I` in tensor coordinates: `I = N^{⊕s} / P^{⊕s}` inside the ambient tensor space
`M^{⊕s}`, `s` copies of the input degree-two tensor module `M` (itself a degree-two tensor module,
of `s` times the input shape), the coordinates of `I` being the tensor coordinates of `M^{⊕s}`
(`ReprRedInst.TensorQuotPres`).

* `ReprRedInst.TensorQuotPres`: the tensor quotient presentation.
* `F3ReprRed.tensorQuotPres_powQ`: the powers of `Q` in the coordinates of `M` have it.
* `F3ReprRed.twoAlg`: the characteristic-two algorithm (the steps of `reprRed_twoModel_alg`,
  `reprRed_cogenerator_two` and `reprRed_embed_alg`, assembled here so that the module `I` of the
  answer is visible).
* `Classical.family_representation_reduction_presI`: `family:representation-reduction` with the
  tensor quotient presentation of `I` for `p = 2`.
-/

namespace GroupIso.Classical

open Matrix Turing.MultiTapeTM

namespace ReprRedInst

variable (I : ReprRedInst)

/-- **`I` in tensor coordinates** (`family:representation-reduction`, clause (i)): the presented subquotient
`Q = span A / span B` is `N^{⊕s} / P^{⊕s}` inside the ambient tensor space `M^{⊕s}` of `s`
copies of the input degree-two tensor module `M` (block `i` of `F_p^{s D}`, the coordinates
`i D + a`, is the `i`-th copy of `M` in its tensor coordinates). The listed action matrices act on
every block by the tensor action `genMat j` of the generator on `M`, and the bases of the numerator
and denominator are the block copies of the listed bases of `N` and `P`. -/
def TensorQuotPres (Q : QuotPres) : Prop :=
  ∃ s : ℕ, Q.dim = s * I.D ∧
    (∀ j < I.gens.length, ∀ (v : Fin (s * I.D) → ZMod I.p) (i : Fin s),
      Alg.blk i (decMat (decFp I.p) (s * I.D) (s * I.D) (Q.act.getD j []) *ᵥ v) =
        I.genMat j *ᵥ Alg.blk i v) ∧
    Q.A = (List.range s).flatMap (fun i => I.N.map (Alg.blockVecL s I.D i)) ∧
    Q.B = (List.range s).flatMap (fun i => I.P.map (Alg.blockVecL s I.D i))

end ReprRedInst

end GroupIso.Classical

namespace GroupIso.F3ReprRed

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.GroupIsoSec.CohomAlg2 Matrix
  Turing.MultiTapeTM

/-- **Powers of `Q` are tensor quotient presentations.** For a valid instance, every power
`Q^s` of `Q = N/P` presented in the coordinates of `M` (`W8Cogen.qPres`) presents `I = Q^s` as
`N^{⊕s}/P^{⊕s}` in `M^{⊕s}`. When no vector of `P` or `N` is listed, `Q = 0` and the presentation
is the one with no copies. -/
theorem tensorQuotPres_powQ (I : ReprRedInst) (hI : I.Valid) (s : ℕ) :
    I.TensorQuotPres (powQ s (W8Cogen.qPres I)) := by
  have : Fact I.p.Prime := ⟨hI.prime⟩
  by_cases h0 : I.P ++ I.N = []
  · have hP : I.P = [] := (List.append_eq_nil_iff.1 h0).1
    have hN : I.N = [] := (List.append_eq_nil_iff.1 h0).2
    have hm : dimML I.P I.N = 0 := by simp [dimML, h0]
    refine ⟨0, ?_, fun _ _ _ i => i.elim0, ?_, ?_⟩
    · simp [powQ, W8Cogen.qPres, W8Cogen.qPresM, hm]
    · simp [powQ, W8Cogen.qPres, W8Cogen.qPresM, hN]
    · simp [powQ, W8Cogen.qPres, W8Cogen.qPresM, hP]
  · have hD : dimML I.P I.N = I.D := dimML_eq I hI h0
    have hq : W8Cogen.qPres I =
        ⟨I.D, genMatsL I.p I.D I.dims I.gens (shapeT I.shape), I.N, I.P⟩ := by
      rw [W8Cogen.qPres, W8Cogen.qPresM, hD]
    rw [hq]
    refine ⟨s, rfl, fun j hj v i => ?_, rfl, rfl⟩
    have h1 := decMat_powQ_act I s
      ⟨I.D, genMatsL I.p I.D I.dims I.gens (shapeT I.shape), I.N, I.P⟩ j
    simp only at h1
    rw [h1, blk_blockDiagL, decMat_genMatsL I hI hj]

/-- **The characteristic-two algorithm, assembled** (`family:representation-reduction`, `family:cogenerator`): the
field data (`W4Cogen.fieldData_alg`), the target model `E₀` (`W8Cogen.twoTarget_alg`), the
answer with `I = Q` (`W8Cogen.twoOut`), its kernel presentation (`W7Cogen.kerPres_alg`), and the
embedding of `family:cogenerator` (`Alg.embAlg`), which replaces `I` by `I^s = Q^s`. This is the
characteristic-two branch of `family_representation_reduction` (`reprRed_twoModel_alg`,
`reprRed_cogenerator_two`, `reprRed_embed_alg`), with the module `I` of the answer visible: it is
`Q^s` in the coordinates of `M`. -/
theorem twoAlg_exists :
    ∃ alg : ReprRedInst → ReprRedOut,
      ComputableInPolyTime alg ReprRedInst.enc ReprRedOut.enc ∧
        ∀ I : ReprRedInst, ∀ hI : I.Valid, haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          I.p = 2 → I.Spec (alg I) ∧ ∃ s, (alg I).modI = powQ s (W8Cogen.qPres I) := by
  obtain ⟨fda, hfda, hfdS⟩ := W4Cogen.fieldData_alg
  obtain ⟨tgt, ht, htS⟩ := W8Cogen.twoTarget_alg
  obtain ⟨ker, hk, hkS⟩ := W7Cogen.kerPres_alg
  -- the answer with `I = Q`, before the kernel presentation
  let o₁ : ReprRedInst → ReprRedOut := fun I => W8Cogen.twoOut I (tgt (I, fda I))
  have h₁ : ComputableInPolyTime o₁ ReprRedInst.enc ReprRedOut.enc :=
    W8Cogen.twoOut_polyTime.comp (g := fun I : ReprRedInst => (I, tgt (I, fda I)))
      (ComputableInPolyTime.id'.prod (ht.comp (ComputableInPolyTime.id'.prod hfda)))
  -- the cogenerator `C = Q` with its kernel presentation
  let cog : ReprRedInst → ReprRedOut := fun I => { o₁ I with ker := ker (I, o₁ I) }
  have hc : ComputableInPolyTime cog ReprRedInst.enc ReprRedOut.enc :=
    W7Cogen.setKer_polyTime.comp (g := fun I : ReprRedInst => (o₁ I, ker (I, o₁ I)))
      (h₁.prod (hk.comp (ComputableInPolyTime.id'.prod h₁)))
  refine ⟨fun I => embAlg (I, cog I), embAlg_polyTime.comp (ComputableInPolyTime.id'.prod hc),
    fun I hI => ?_⟩
  have : Fact I.p.Prime := ⟨hI.prime⟩
  intro hp
  obtain ⟨hT, hJ⟩ := htS I (fda I) hI (hfdS I hI) hp
  have hcore : I.SpecCore (cog I) :=
    hkS I (o₁ I) hI (W8Cogen.specCore_twoOut I hI hp (tgt (I, fda I)) hT hJ)
  have hcog : I.Cogenerates (cog I) := W8Cogen.cogenerates_twoOut I hI (tgt (I, fda I))
  exact ⟨embAlg_spec I hI (cog I) (fun s => W3Cogen.specCore_powOut I _ hcore s) hcog,
    (embSols I (cog I)).length, rfl⟩

end GroupIso.F3ReprRed

namespace GroupIso.Classical

open Matrix Turing.MultiTapeTM

/-- **`family:representation-reduction` with the tensor quotient presentation of `I`** (`family:representation-reduction`; clause (i) at `family:representation-reduction`). An algorithm running in polynomial time (with the unary
budget `≥ p^{Σ d_i}`, so in time `p^{O(d)} poly(ℓ)`) computes an answer satisfying the
specification of `family_representation_reduction` (`ReprRedInst.Spec`: `Q ↪ I → E`,
`H^1(D, E) = 0`, the odd and binary target models of `E` in explicit coordinates, and the
degree-one presentation of `ker π`), and, for `p = 2`, the module `I` is given by an explicit
tensor quotient presentation: `I = N^{⊕s}/P^{⊕s}` inside the ambient tensor space `M^{⊕s}`, with
the bases of numerator and denominator listed and the coordinates of `I` the tensor coordinates
(`ReprRedInst.TensorQuotPres`). For odd `p`, `I = E` is given in the matrix coordinates of an odd
target model (`ReprRedInst.ModelOK`, part of `Spec`). Together with `Spec` this is clause (i) in
full: both modules have explicit matrix or tensor quotient presentations.

Deviation (recorded; the paper is unaffected): the paper's `I` for `p = 2` is an injective
cogenerator assembled from the matrix and tensor-square injective models of Appendix C; the Lean
construction uses `I = Q^s` (`family:cogenerator` with the cogenerator `Q` itself), whose ambient is
the input tensor module. Clause (iii)'s explicit actions of the containing full classical groups
are not part of this statement.

Proof: odd `p` is the algorithm of `family_representation_reduction`; `p = 2` is
`F3ReprRed.twoAlg_exists` (the same steps, assembled so that `I = Q^s` is visible) with
`F3ReprRed.tensorQuotPres_powQ`. -/
theorem family_representation_reduction_presI :
    ∃ alg : ReprRedInst → ReprRedOut,
      ComputableInPolyTime alg ReprRedInst.enc ReprRedOut.enc ∧
        ∀ I : ReprRedInst, ∀ hI : I.Valid, haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          I.Spec (alg I) ∧ (I.p = 2 → I.TensorQuotPres (alg I).modI) := by
  obtain ⟨algO, hO, hOS⟩ := family_representation_reduction
  obtain ⟨algT, hT, hTS⟩ := F3ReprRed.twoAlg_exists
  have ht : ComputableInPolyTime ReprRedInst.equivTuple ReprRedInst.enc
      (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList QTMTInst.encFMat))
        (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
          (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec) encUnary)))))) :=
    ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]
  have hc : ComputableInPolyTime (fun I : ReprRedInst => I.p == 2) ReprRedInst.enc encBool := by
    have h2 : ComputableInPolyTime (fun t : ReprRedInst.Tuple => t.1 == 2)
        (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList QTMTInst.encFMat))
          (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
            (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec) encUnary))))))
        encBool := by
      polytime
    exact h2.comp ht
  refine ⟨fun I => if I.p == 2 then algT I else algO I, ComputableInPolyTime.ite hc hT hO,
    fun I hI => ?_⟩
  have : Fact I.p.Prime := ⟨hI.prime⟩
  by_cases hp : I.p = 2
  · simp only [hp, beq_self_eq_true, ite_true]
    obtain ⟨hS, s, hs⟩ := hTS I hI hp
    exact ⟨hS, fun _ => hs ▸ F3ReprRed.tensorQuotPres_powQ I hI s⟩
  · simp only [beq_iff_eq, hp, ite_false]
    exact ⟨hOS I hI, fun h => h.elim⟩

end GroupIso.Classical
