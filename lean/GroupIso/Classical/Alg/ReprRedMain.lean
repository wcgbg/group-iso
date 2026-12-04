import GroupIso.Classical.Alg.EmbedPolyTime
import GroupIso.Classical.Alg.ReprRedCogen

/-!
# `family:representation-reduction` from its two steps

`family:representation-reduction`, proof of `family:representation-reduction`. Step 1, the explicit injective cogenerator, is
`reprRed_cogenerator_alg` (`ReprRedCogen.lean`), from the odd and characteristic-two cases
`reprRed_cogenerator_odd` and `reprRed_cogenerator_two`, which are reduced there to the computation
of the cogenerator (`W3Cogen.reprRed_oddModel_alg`, `W3Cogen.reprRed_twoModel_alg`, reduced to
the field data of the factors, proved, and the constructions given them,
`W3Cogen.oddModel_of_fieldData`, proved, and `W3Cogen.twoModel_of_fieldData`, proved modulo the
algorithmic sub-step `W8Cogen.twoTarget_alg`). Step 2, the embedding of
`family:cogenerator` by linear algebra, is `reprRed_embed_alg` (proved here from `Embed.lean` and
`EmbedPolyTime.lean`). `reprRed_of_steps` composes them.
-/

namespace GroupIso.Classical.Alg

open Turing.MultiTapeTM

/-- **Step 2: the embedding by linear algebra** (`family:cogenerator`, used at
`family:representation-reduction` and `family:representation-reduction`). Given a module `C` that cogenerates `Q` and whose powers satisfy the
specification apart from `ι`, compute by linear equations a spanning set `f_1, …, f_s` of the
equivariant maps `Q → C`, and return `I = C^s` with `ι = (f_1, …, f_s)`.

The algorithm is `embAlg` (`Embed.lean`), with correctness `embAlg_spec` and polynomial time
`embAlg_polyTime` (`EmbedPolyTime.lean`). -/
theorem reprRed_embed_alg :
    ∃ emb : ReprRedInst × ReprRedOut → ReprRedOut,
      ComputableInPolyTime emb (encPair ReprRedInst.enc ReprRedOut.enc) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (out₀ : ReprRedOut), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          (∀ s, I.SpecCore (powOut s out₀)) → I.Cogenerates out₀ → I.Spec (emb (I, out₀)) :=
  ⟨embAlg, embAlg_polyTime, fun I o hI => by
    have := Fact.mk hI.prime
    exact fun hcore hcog => embAlg_spec I hI o hcore hcog⟩

/-- **`family:representation-reduction` from the two steps.** -/
theorem reprRed_of_steps :
    ∃ alg : ReprRedInst → ReprRedOut,
      ComputableInPolyTime alg ReprRedInst.enc ReprRedOut.enc ∧
        ∀ I : ReprRedInst, ∀ hI : I.Valid, haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          I.Spec (alg I) := by
  obtain ⟨cog, hcog, hcogS⟩ := reprRed_cogenerator_alg
  obtain ⟨emb, hemb, hembS⟩ := reprRed_embed_alg
  refine ⟨fun I => emb (I, cog I), hemb.comp (ComputableInPolyTime.id'.prod hcog), fun I hI => ?_⟩
  have := Fact.mk hI.prime
  exact hembS I (cog I) hI (hcogS I hI).1 (hcogS I hI).2

end GroupIso.Classical.Alg
