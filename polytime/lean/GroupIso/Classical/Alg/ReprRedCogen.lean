import GroupIso.Classical.Alg.Cogen.PowMain
import GroupIso.Classical.Alg.Cogen.W4.FieldMain
import GroupIso.Classical.Alg.Cogen.W5.OddAlg
import GroupIso.Classical.Alg.Cogen.W7.KerMain
import GroupIso.Classical.Alg.Cogen.W7.TwoCore

/-!
# Step 1 of `family:representation-reduction`: the explicit injective cogenerator

Step 1 of the proof of `family:representation-reduction` (proof of `family:representation-reduction`,
Step 1 at `family:representation-reduction`): from the input, compute one module `C` (an answer `out₀` of the type
`ReprRedOut`, its `ι` unused) that cogenerates `Q = N/P` (`ReprRedInst.Cogenerates`), together with
`π₀ : C → E₀` and the degree-one presentation of `ker π₀`, such that every power `C^s`
(`powOut`) satisfies the specification apart from `ι` (`ReprRedInst.SpecCore`). The three
statements were moved here, unchanged, from `ReprRed.lean`, so that they can use the tools of
`Classical/Alg/Cogen/`.

* `reprRed_cogenerator_odd` (`family:representation-reduction`) is proved from `W3Cogen.reprRed_oddModel_alg`:
  the computation of an odd-characteristic target model in explicit coordinates that cogenerates
  `Q`. The rest of the paper's argument is proved:
  `H^1(D, I) = 0` from `family:odd-whole-hom`, `E = I`, `π = id`, the empty kernel presentation,
  clause (ii) from the explicit coordinates (`W3Cogen.specCore_of_oddModelFacts`), and the passage
  to the powers `C^s` (`W3Cogen.specCore_powOut`).
* `reprRed_cogenerator_two` (`family:representation-reduction`) is proved from
  `W3Cogen.reprRed_twoModel_alg`, which asks for the specification apart from `ι` for `C` itself;
  the passage to the powers is `W3Cogen.specCore_powOut`.
* `reprRed_cogenerator_alg` combines the two cases.

`W3Cogen.reprRed_oddModel_alg` and `W3Cogen.reprRed_twoModel_alg` are proved from the field data
of the factors and the constructions of the models given these field data. The paper's input
lists the classical factors with their fields ("All constructions use the input fields",
`family:representation-reduction`); the Lean input lists only the `F_p`-matrices of the generators, so the
fields, natural coordinates and dual coordinates are first computed from them
(`W4Cogen.fieldData_alg`, proved in `Classical/Alg/Cogen/W4/`, by the method of
`thm:large-component`, `matrix:local-structural-input-its-construction`).

`W3Cogen.oddModel_of_fieldData` is proved (waves 5 and 6, helpers in `Classical/Alg/Cogen/W5/`
and `Classical/Alg/Cogen/W6/`): the explicit universal model is computed in polynomial time and is
an odd-characteristic target model in explicit coordinates containing `M` and the chain injectives
of the factors with `p ∣ n_i` (`W5Cogen.oddModel_univ_alg`, with `W5Cogen.univEmb_chain` proved in
wave 6). The cogeneration of `Q` by a target model that contains the universal model
(`W5Cogen.UnivEmb`) is proved: `W5Cogen.cogenerates_of_univEmb`, from `W4OddR.univ_detect` (the
detection argument of `family:chain-injectives`, `family:matrix-enveloping-algebras-injective-quotients`, with the cited inputs of
`family:odd-image`). Hence `reprRed_cogenerator_odd` is proved.

`W3Cogen.twoModel_of_fieldData` is proved (wave 7, helpers in `Classical/Alg/Cogen/W7/`) from
the construction apart from the kernel presentation (`W7Cogen.twoModel_core`) and the computation
of the kernel presentation (`W7Cogen.kerPres_alg`, `family:representation-reduction`: intertwining equations
for `Hom_D(U, ker π)` for the trivial, natural and dual types, and a greedy choice of maps whose
images are not in the sum already constructed; the types are simple over `F_p`).
`W7Cogen.twoModel_core` is proved (wave 8, helpers in `Classical/Alg/Cogen/W8/`) with `I = Q`
and `π` the stack of a basis of the admissible maps `Q → E₀` into a target model `E₀`
(`W8Cogen.twoOut`), from the computation of `E₀` (`W8Cogen.twoTarget_alg`).

## Remaining sub-step

* `W8Cogen.twoTarget_alg` (`Classical/Alg/Cogen/W8/TwoTarget.lean`) — algorithmic sub-step
  (`family:representation-reduction`): given the field data, a characteristic-two target model `E₀` in
  explicit coordinates with `H^1(D, E₀) = 0` such that the admissible maps `Q → E₀` detect `Q`
  modulo a sum of natural, dual and trivial modules (the paper's target `E` of the projection
  `π = 0 ⊕ π_rem`, `family:representation-reduction`, with the kernel analysis of `family:representation-reduction`).

Through `W4OddR.univ_detect`, the odd case also uses `W4OddR.crossFactor_semisimple` (products
of basic modules of distinct factors are semisimple), proved in wave 5 (`W5Cogen.crossFactor_ss`,
`Classical/Alg/Cogen/W5/CrossProof.lean`).
-/

namespace GroupIso.Classical

open Matrix Turing.MultiTapeTM

namespace W3Cogen

/-- **The explicit injective cogenerator, odd characteristic: the construction from the field
data** (`family:representation-reduction`, with the models of `family:odd-target-models`).
For odd `p`, given the field data of the factors (`W4Cogen.FieldDataOK`: for every factor `i` its
defining field `L_i` as a presented field, natural coordinates `E_i` and dual coordinates `E_i^*`
of basic modules in the sense of `ReprRedInst.BasicOK`), compute `I = B/C`, an odd-characteristic
target model in explicit coordinates that contains a copy of every indecomposable injective of the
joint enveloping algebra of `M` ("Proposition `family:odd-image` and Lemma
`family:chain-injectives` give the injective types and their embeddings in full matrix spaces
modulo fixed scalar subspaces. The semisimple types are already summands of the input matrix
spaces"), so that it cogenerates `Q = N/P`. The answer has `E = I`, `π` the identity matrix and an
empty kernel presentation, and carries the explicit coordinates of `I` (`OddModelFacts`: a
representation of `D` on `I` agreeing with the listed generator matrices, an invariant numerator
and denominator, and `ReprRedInst.ModelOK`).

Proof (`family:representation-reduction`): compute an odd-characteristic target model in explicit coordinates
that contains the universal model (`W5Cogen.oddModel_univ_alg`); it cogenerates `Q`
(`W5Cogen.cogenerates_of_univEmb`): every vector of `N \ P` is detected by a map into `M` itself
or into a chain injective (`W4OddR.univ_detect`, from `family:odd-image` and the injectivity of
the chain injectives of `family:chain-injectives`). -/
theorem oddModel_of_fieldData :
    ∃ cog : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime cog (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p ≠ 2 →
            OddModelFacts I (cog (I, fd)) ∧ I.Cogenerates (cog (I, fd)) := by
  obtain ⟨cog, hc, hS⟩ := W5Cogen.oddModel_univ_alg
  refine ⟨cog, hc, fun I fd hI => ?_⟩
  have := Fact.mk hI.prime
  intro hfd hp
  obtain ⟨hF, hU⟩ := hS I fd hI hfd hp
  exact ⟨hF, W5Cogen.cogenerates_of_univEmb I hI hp _ hU⟩

/-- **The explicit injective cogenerator, characteristic two: the construction from the field
data** (`family:representation-reduction`: the embedding, the projection, the target coordinates and the kernel
presentation). For `p = 2`, given the field data of the factors (`W4Cogen.FieldDataOK`), compute
`C = C_lin ⊕ C_rem` containing a copy of every indecomposable injective of the joint enveloping
algebra of `M` (`family:binary-images` with `family:gl-square`, `family:sp-injectives`,
`family:su-square`, `family:orthogonal-image`, `family:binary-adjoint`), the projection
`π₀ = 0 ⊕ π_rem : C → E₀` onto characteristic-two target models (the maps of
`family:orthogonal-projection` and the trace relation `R₀`), and the degree-one presentation of
`ker π₀`, so that `C` cogenerates `Q = N/P` and `C` itself satisfies the specification apart from
`ι` (`ReprRedInst.SpecCore`, including `H^1(D, E₀) = 0` by `family:binary-acyclic` and
`family:orthogonal-h1`, and the explicit coordinates of `E₀`, `ReprRedInst.ModelOK`).

Proof: the construction apart from the kernel presentation is `W7Cogen.twoModel_core`
(proved from the algorithmic sub-step `W8Cogen.twoTarget_alg`; `family:representation-reduction`: it yields an answer satisfying the specification
apart from `ι` for some kernel presentation, since `ker π` is a direct sum of natural, dual and
trivial modules); the kernel presentation is then computed by `W7Cogen.kerPres_alg` (`family:representation-reduction`: intertwining equations for `Hom_D(U, ker π)` and a greedy choice of maps whose images
are not in the sum already constructed, proved in `Classical/Alg/Cogen/W7/`). Replacing the
kernel presentation does not change the cogeneration of `Q`, which does not involve it. -/
theorem twoModel_of_fieldData :
    ∃ cog : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime cog (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 →
            I.SpecCore (cog (I, fd)) ∧ I.Cogenerates (cog (I, fd)) := by
  obtain ⟨cog, hc, hS⟩ := W7Cogen.twoModel_core
  obtain ⟨ker, hk, hkS⟩ := W7Cogen.kerPres_alg
  refine ⟨fun x => { cog x with ker := ker (x.1, cog x) }, ?_, fun I fd hI => ?_⟩
  · have h1 : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData => (x.1, cog x))
        (encPair ReprRedInst.enc W4Cogen.encFD) (encPair ReprRedInst.enc ReprRedOut.enc) :=
      (ComputableInPolyTime.fst _ _).prod hc
    exact W7Cogen.setKer_polyTime.comp (g := fun x : ReprRedInst × W4Cogen.FieldData =>
      (cog x, ker (x.1, cog x))) (hc.prod (hk.comp h1))
  · have := Fact.mk hI.prime
    intro hfd hp
    obtain ⟨hcore, hcog⟩ := hS I fd hI hfd hp
    exact ⟨hkS I (cog (I, fd)) hI hcore, hcog⟩

/-- **The explicit injective cogenerator, odd characteristic: the construction** (`family:representation-reduction`, with the models of `family:odd-target-models`). For odd `p`,
compute `I = B/C`, an odd-characteristic target model in explicit coordinates that contains a
copy of every indecomposable injective of the joint enveloping algebra of `M`, so that it
cogenerates `Q = N/P`; the answer has `E = I`, `π` the identity matrix and an empty kernel
presentation, and carries the explicit coordinates of `I` (`OddModelFacts`).

Proof: compute the field data of the factors (`W4Cogen.fieldData_alg`, `matrix:local-structural-input-its-construction`; the
paper's input lists the factors with their fields) and then the model
(`oddModel_of_fieldData`). -/
theorem reprRed_oddModel_alg :
    ∃ cog : ReprRedInst → ReprRedOut,
      ComputableInPolyTime cog ReprRedInst.enc ReprRedOut.enc ∧
        ∀ I : ReprRedInst, ∀ hI : I.Valid, haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          I.p ≠ 2 → OddModelFacts I (cog I) ∧ I.Cogenerates (cog I) := by
  obtain ⟨fda, hfda, hfdS⟩ := W4Cogen.fieldData_alg
  obtain ⟨cog, hc, hS⟩ := oddModel_of_fieldData
  refine ⟨fun I => cog (I, fda I), hc.comp (ComputableInPolyTime.id'.prod hfda), fun I hI => ?_⟩
  have := Fact.mk hI.prime
  exact hS I (fda I) hI (hfdS I hI)

/-- **The explicit injective cogenerator, characteristic two: the construction** (`family:representation-reduction`: the embedding, the projection, the target coordinates and the kernel presentation).
For `p = 2`, compute `C = C_lin ⊕ C_rem` containing a copy of every indecomposable injective of the
joint enveloping algebra of `M`, the projection `π₀ = 0 ⊕ π_rem : C → E₀` onto characteristic-two
target models and the degree-one presentation of `ker π₀`, so that `C` cogenerates `Q = N/P` and
`C` itself satisfies the specification apart from `ι` (`ReprRedInst.SpecCore`). The powers are
handled by `specCore_powOut`.

Proof: compute the field data of the factors (`W4Cogen.fieldData_alg`) and then the construction
(`twoModel_of_fieldData`). -/
theorem reprRed_twoModel_alg :
    ∃ cog : ReprRedInst → ReprRedOut,
      ComputableInPolyTime cog ReprRedInst.enc ReprRedOut.enc ∧
        ∀ I : ReprRedInst, ∀ hI : I.Valid, haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          I.p = 2 → I.SpecCore (cog I) ∧ I.Cogenerates (cog I) := by
  obtain ⟨fda, hfda, hfdS⟩ := W4Cogen.fieldData_alg
  obtain ⟨cog, hc, hS⟩ := twoModel_of_fieldData
  refine ⟨fun I => cog (I, fda I), hc.comp (ComputableInPolyTime.id'.prod hfda), fun I hI => ?_⟩
  have := Fact.mk hI.prime
  exact hS I (fda I) hI (hfdS I hI)

end W3Cogen

namespace Alg

/-- **Step 1, odd characteristic** (`family:representation-reduction`): the explicit injective cogenerator for
odd `p`. Compute a target model `C = B/C₀` of `family:odd-target-models` that contains a copy of
every indecomposable injective of the joint enveloping algebra of `M` (`family:odd-image`,
`family:chain-injectives`), with `E₀ = C`, `π₀ = id` and an empty kernel presentation, so that
`C` cogenerates `Q = N/P` and every power `C^s` satisfies the specification apart from `ι`
(including `H^1(D, C^s) = 0`, `family:odd-whole-hom`).

`C` is given in explicit coordinates, as the paper constructs it (`family:representation-reduction`, `family:odd-target-models`:
"an explicit presentation includes the field and action data, quotient coordinate maps, and one
`F_p`-basis for `C`"): the answer lists the presented model (`ReprRedOut.model`: fields, sizes,
the coordinates of the basic modules `Y_j` and `X_j^*` relative to the input modules, a basis of
the scalar relations) and the matrix `toModel` of the isomorphism onto it
(`ReprRedInst.ModelOK`). The `s`-th power of such a presentation (`powModel`, block-diagonal
`toModel`) presents `C^s`, so the statement asks for nothing beyond the paper's construction.

Proof: reduced to the computation of the model, the algorithmic sub-step
`W3Cogen.reprRed_oddModel_alg`. "Writing this presentation as `I = B/C`, its denominator satisfies
`C ≤ B^D`. Theorem `family:odd-whole-hom` therefore gives `H^1(D, I) = 0`, so set `E = I` and
`π = id_I`. The kernel is zero and has the empty degree-one presentation" (`family:representation-reduction`):
`W3Cogen.specCore_of_oddModelFacts`, which also reads clause (ii) off the explicit coordinates.
The powers: `W3Cogen.specCore_powOut`. -/
theorem reprRed_cogenerator_odd :
    ∃ cog : ReprRedInst → ReprRedOut,
      ComputableInPolyTime cog ReprRedInst.enc ReprRedOut.enc ∧
        ∀ I : ReprRedInst, ∀ hI : I.Valid, haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          I.p ≠ 2 → (∀ s, I.SpecCore (powOut s (cog I))) ∧ I.Cogenerates (cog I) := by
  obtain ⟨cog, hc, hS⟩ := W3Cogen.reprRed_oddModel_alg
  refine ⟨cog, hc, fun I hI hp => ?_⟩
  have := Fact.mk hI.prime
  obtain ⟨hF, hcog⟩ := hS I hI hp
  exact ⟨fun s => W3Cogen.specCore_powOut I _ (W3Cogen.specCore_of_oddModelFacts I hI hp _ hF) s,
    hcog⟩

/-- **Step 1, characteristic two** (`family:representation-reduction`): the explicit injective cogenerator for
`p = 2`. Compute `C = C_lin ⊕ C_rem` containing a copy of every indecomposable injective of the
joint enveloping algebra of `M` (`family:binary-images` with `family:gl-square`,
`family:sp-injectives`, `family:su-square`, `family:orthogonal-image`, `family:binary-adjoint`),
the projection `π₀ = 0 ⊕ π_rem : C → E₀` onto characteristic-two target models (the maps of
`family:orthogonal-projection` and the trace relation `R₀`), and the degree-one presentation of
`ker π₀`, so that `C` cogenerates `Q = N/P` and every power satisfies the specification apart
from `ι` (including `H^1(D, E₀^s) = 0`, `family:binary-acyclic`, `family:orthogonal-h1`).

`E₀` is given in explicit coordinates, as the paper constructs it (`family:representation-reduction`, `family:binary-target-models`): the answer lists the presented characteristic-two target model
(`ReprRedOut.model`: fields, sizes, basic-module coordinates, the square kinds and forms, the
Hermitian summands, a basis of the scalar relations) and the matrix `toModel` of the isomorphism
of `E₀` onto it (`ReprRedInst.ModelOK`). Powers replicate the presentation (`powModel`).

Proof: reduced to the construction for `C` itself, the algorithmic sub-step
`W3Cogen.reprRed_twoModel_alg`; the powers by `W3Cogen.specCore_powOut`. -/
theorem reprRed_cogenerator_two :
    ∃ cog : ReprRedInst → ReprRedOut,
      ComputableInPolyTime cog ReprRedInst.enc ReprRedOut.enc ∧
        ∀ I : ReprRedInst, ∀ hI : I.Valid, haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          I.p = 2 → (∀ s, I.SpecCore (powOut s (cog I))) ∧ I.Cogenerates (cog I) := by
  obtain ⟨cog, hc, hS⟩ := W3Cogen.reprRed_twoModel_alg
  refine ⟨cog, hc, fun I hI hp => ?_⟩
  have := Fact.mk hI.prime
  obtain ⟨hC, hcog⟩ := hS I hI hp
  exact ⟨fun s => W3Cogen.specCore_powOut I _ hC s, hcog⟩

/-- **Step 1: the explicit injective cogenerator** (`family:representation-reduction`), from the odd and
characteristic-two cases. In time `p^{O(d)} poly(ℓ)`, compute a module `C` (with `π₀ : C → E₀` and
the degree-one presentation of `ker π₀`) that cogenerates `Q = N/P`, such that every power `C^s`
satisfies the specification of `family:representation-reduction` apart from `ι`. -/
theorem reprRed_cogenerator_alg :
    ∃ cog : ReprRedInst → ReprRedOut,
      ComputableInPolyTime cog ReprRedInst.enc ReprRedOut.enc ∧
        ∀ I : ReprRedInst, ∀ hI : I.Valid, haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          (∀ s, I.SpecCore (powOut s (cog I))) ∧ I.Cogenerates (cog I) := by
  obtain ⟨cogO, hO, hOS⟩ := reprRed_cogenerator_odd
  obtain ⟨cogT, hT, hTS⟩ := reprRed_cogenerator_two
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
  refine ⟨fun I => if I.p == 2 then cogT I else cogO I, ComputableInPolyTime.ite hc hT hO,
    fun I hI => ?_⟩
  have := Fact.mk hI.prime
  by_cases hp : I.p = 2
  · simp only [hp, beq_self_eq_true, ite_true]
    exact hTS I hI hp
  · simp only [beq_iff_eq, hp, ite_false]
    exact hOS I hI hp

end Alg

end GroupIso.Classical
