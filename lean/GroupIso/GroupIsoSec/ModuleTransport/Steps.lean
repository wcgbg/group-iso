import GroupIso.GroupIsoSec.ModuleTransport.Recursion
import GroupIso.GroupIsoSec.ModuleTransport.SocleCorrect
import GroupIso.GroupIsoSec.ModuleTransport.LayerTheory
import GroupIso.GroupIsoSec.ModuleTransport.Semisimple
import GroupIso.GroupIsoSec.ModuleTransport.SubsetData
import GroupIso.GroupIsoSec.ModuleTransport.LiftSteps
import GroupIso.GroupIsoSec.ModuleTransport.AutGens
import GroupIso.GroupIsoSec.ModuleTransport.Intertwiner

/-!
# `group:module-transport`: the steps of one level

`group:module-transport`. The three operations of one level of the recursion of
`GroupIsoSec/ModuleTransport/Recursion.lean`, as polynomial-time sub-algorithms in the standard
form, and their assembly into `ModOps`:

* `socle_step`: the socles of both modules, with adapted bases and the actions on the quotients
  (`group:finding-the-socle`, `group:matching-socle-its-quotient`);
* `semisimple_step`: the comparison of sums of simple modules (`group:matching-sums-simple-modules`), proved in
  `Semisimple.lean` from `group:small-subset` and three sub-steps;
* `layer_step`: from the coset of the quotient instance to the coset of the instance, through the
  semisimple comparison on the socles with the allowed group `K_V` and `group:h1-transport` on
  `Hom(V, U) = U ⊗ V^*` (`group:module-transport`); the nonempty case `layer_some_step` is in
  `LiftSteps.lean`.
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Turing.MultiTapeTM GroupIso.CayleyTable

/-- **Finding the socle** (`group:finding-the-socle`, `group:matching-socle-its-quotient`). The socles `U ≤ M` and `U' ≤ M'`,
with invertible matrices whose first `dim U` columns span `U` (respectively `U'`), and the actions
on `M/U`, `M'/U'` on the generators of `Q`, are computable in time `p^{O(a)} · poly(InSize)`:
the algorithm `soc` of `SocleAlg.lean` lists the cyclic submodules `L_v` of the at most `p^a`
vectors `v`, keeps the inclusion-minimal ones, and takes an adapted basis and linear solves over
`F_p` (correctness in `SocleCorrect.lean`). -/
theorem socle_step : ∃ soc : ModuleCompatInst → SocleOut × SocleOut,
    ComputableInPolyTime soc ModuleCompatInst.enc SocleOut.encPair' ∧
      ∀ I, I.Valid → InstSocleSpec I (soc I) :=
  ⟨soc, soc_polyTime, soc_spec⟩

/-- **Matching sums of simple modules** (`group:matching-sums-simple-modules`). When both modules are sums of
simple modules, the complete coset of compatible pairs is computable in time
`p^{O(a)} · poly(InSize)`: the multiplicity data are matched by `group:small-subset`
(`group_small_subset`), and the answer is assembled from intertwiners and generators of
`Aut_Q(M)` (`semiOf_spec`, from `subsetData_step`, `intertwiner_step` and `autGens_step`). -/
theorem semisimple_step : ∃ semi : ModuleCompatInst → ModuleCompatInst.Out,
    ComputableInPolyTime semi ModuleCompatInst.enc ModuleCompatInst.encOut ∧
      ∀ I, I.Valid → Semisimple I → I.Spec (semi I) := by
  obtain ⟨sub, hsubP, hsub⟩ := subsetData_step
  obtain ⟨small, hsmallP, hsmall⟩ := group_small_subset
  obtain ⟨inter, hinterP, hinter⟩ := intertwiner_step
  obtain ⟨auts, hautsP, hauts⟩ := autGens_step
  exact ⟨semiOf sub small inter auts, semiOf_polyTime hsubP hsmallP hinterP hautsP,
    semiOf_spec hsub hsmall hinter hauts⟩

/-- **Matching the socle and its quotient, and lifting the triples** (`group:module-transport`). Given
socle data with `0 < dim U = dim U' < a` and the complete coset of compatible pairs of the
quotient instance, the complete coset of compatible pairs of the instance is computable in time
`p^{O(a)} · poly(InSize)`, and its encoding is polynomial in the size of the instance alone. An
empty quotient answer gives the empty answer (`layer_none`); otherwise `layer_some_step`. -/
theorem layer_step : ∃ layer : (ModuleCompatInst × (SocleOut × SocleOut)) × ModuleCompatInst.Out →
      ModuleCompatInst.Out,
    ComputableInPolyTime layer encLayerIn ModuleCompatInst.encOut ∧
    (∃ c k, ∀ x, (ModuleCompatInst.encOut (layer x)).length ≤
      c * ((ModuleCompatInst.enc x.1.1).length + 1) ^ k) ∧
    ∀ I d r, I.Valid → InstSocleSpec I d → d.1.s = d.2.s → 0 < d.1.s → d.1.s < I.a →
      (quotInst I d).Spec r → I.Spec (layer ((I, d), r)) := by
  obtain ⟨layer, hpoly, ⟨c, k, hsize⟩, hspec⟩ := layer_some_step
  refine ⟨fun x => if x.2.isSome then layer x else none, ?_, ⟨c, k, fun x => ?_⟩,
    fun I d r hI hd hs h0 hlt hr => ?_⟩
  · have hsome : ComputableInPolyTime
        (fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × ModuleCompatInst.Out => x.2.isSome)
        encLayerIn encBool := by
      polytime
    exact ComputableInPolyTime.ite hsome hpoly (ComputableInPolyTime.const _)
  · dsimp only
    split
    · exact hsize x
    · exact Nat.zero_le _
  · dsimp only
    split
    · next h => exact hspec I d r hI hd hs h0 hlt h hr
    · next h =>
      have h' : r = none := by
        cases r with
        | none => rfl
        | some _ => exact absurd rfl h
      subst h'
      exact layer_none hI hd hs hr

/-- The operations of one level of the recursion exist. -/
theorem modOps_exists : ∃ O : ModOps, O.Spec := by
  obtain ⟨soc, hsocP, hsoc⟩ := socle_step
  obtain ⟨semi, hsemiP, hsemi⟩ := semisimple_step
  obtain ⟨layer, hlayerP, hlayerS, hlayer⟩ := layer_step
  exact ⟨⟨soc, semi, layer⟩, ⟨hsocP, hsemiP, hlayerP, hlayerS, hsoc, hsemi, hlayer⟩⟩

end GroupIso.GroupIsoSec.ModAlg
