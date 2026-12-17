import GroupIso.Deg2.Cl.Access
import GroupIso.Deg2.Cl2.MergeDataPolyTime
import GroupIso.Deg2.Cl2.MergePolyTime
import GroupIso.Deg2.Cl2.MergeCorrect

/-!
# The setup step of the classical solver: one argument space per factor

The proof of `Cl.cl_merge` (`sec:deg2-classical`, `app:classical-transporter`) from two sub-steps, both proved:

* `merge_data` (reading off the identifications): for every pair of argument spaces that are the
  natural module `V_i` and the dual `V_k` of the same factor, an explicit `F_p H`-isomorphism
  `T : V_k → V_i^*` (`MergeOK`, defined in `Cl2/MergeDefs.lean`). As in the paper (`sec:deg2-classical`: "with all changes of coordinates and twist data supplied"), the coordinates of `V_i`
  and `V_k` in the natural module are part of the input (`ClassicalQTMTInst.ActionOK`), and `T`
  is the Gram matrix of the pairing they induce. Proved (`Cl2/MergeData.lean`,
  `Cl2/MergeDataPolyTime.lean`).
* `merge_rewrite` (the rewriting of the paper): given the identifications, replace each such
  `V_k` by `V_i^*`: remove `V_k` from the argument spaces, relabel the factors of the tensor shape
  (a factor `V_k^{(δ)}` becomes `V_i^{(¬δ)}`), and change the coordinates of `Z`, `N`, `P`, the
  translations and the points by the tensor matrix of `T` (`T` on `V_k`, `T^{-t}` on `V_k^*`).
  Proved: the algorithm `W3Cl.mgAlg` (`Cl2/MergeAlg.lean`), its polynomial-time certificate
  `W3Cl.mgAlg_polyTime` (`Cl2/MergePolyTime.lean`) and its correctness `W3Cl.mgAlg_correct`
  (`Cl2/MergeIdx.lean`, `MergeTensor.lean`, `MergeRep.lean`, `MergeMat.lean`, `MergeAct.lean`,
  `MergeSpec.lean`, `MergeValid.lean`, `MergeCorrect.lean`).

`cl_merge_of_steps` composes them, so `Cl.cl_merge` is proved.
-/

namespace GroupIso.Deg2.Cl2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical Matrix

/-- **The identifications of natural and dual argument spaces** (`sec:deg2-classical`, `app:classical-transporter`). Compute, for every pair of argument spaces that are the natural module `V_i` and the
dual `V_k` of the same factor `G ≤ GL(n, K)`, an invertible matrix `T` with
`T ρ_k(g) = ρ_i(g)^{-t} T` on the generators.

`T` is read off from the supplied coordinates `e_i : V_i → K^n`, `e_k : V_k → K^n` with their
twists `r_i`, `r_k` (`ClassicalQTMTInst.ActionOK`): it is the Gram matrix of the invariant
nondegenerate pairing `B(v, w) = λ(Σ_a e_i(v)_a^{p^c} e_k(w)_a)`, with `λ` the constant coefficient
in the power basis and `c + r_i ≡ r_k` modulo `[K : F_p]` (a trace-form pairing). The algorithm is
`mdAlg` (`Cl2/MergeData.lean`), with correctness `mdAlg_spec` and polynomial time
`mdAlg_polyTime` (`Cl2/MergeDataPolyTime.lean`). -/
theorem merge_data : ∃ md : ClassicalQTMTInst → MergeData,
    ComputableInPolyTime md ClassicalQTMTInst.enc encMD ∧
      ∀ I : ClassicalQTMTInst, I.Valid → MergeOK I (md I) :=
  ⟨mdAlg, mdAlg_polyTime, mdAlg_spec⟩

/-- **The merge** (`sec:deg2-classical`, `app:classical-transporter`). Given correct merge data, compute a valid
instance with the same group, generators and complete transporter in which distinct argument
spaces belong to distinct factors: each listed `V_k` is removed, a factor `V_k^{(δ)}` of the tensor
shape becomes `V_i^{(¬δ)}`, the other argument spaces are renumbered, and `Z`, `N`, `P`, the
translations and the points are rewritten in the new coordinates by the tensor matrix of
`(T at k, 1 elsewhere)` (which is `T` on `V_k` and `T^{-t}` on `V_k^*`). The labels, twists and
coordinate matrices of the remaining argument spaces are kept: their representations do not
change, so their supplied coordinates stay correct. This is the paper's rewriting of the supplied
coordinates.

Proved: the algorithm is `W3Cl.mgAlg`, with polynomial time `W3Cl.mgAlg_polyTime` and
correctness `W3Cl.mgAlg_correct`. -/
theorem merge_rewrite : ∃ mg : ClassicalQTMTInst × MergeData → ClassicalQTMTInst,
    ComputableInPolyTime mg (encPair ClassicalQTMTInst.enc encMD) ClassicalQTMTInst.enc ∧
      ∀ (I : ClassicalQTMTInst) (md : MergeData), I.Valid → MergeOK I md →
        (mg (I, md)).Valid ∧ ((mg (I, md)).factorOf.map Prod.fst).Nodup ∧
          ∀ out, (mg (I, md)).qtmt.SpecFp out → I.qtmt.SpecFp out :=
  ⟨W3Cl.mgAlg, W3Cl.mgAlg_polyTime, W3Cl.mgAlg_correct⟩

/-- **`cl_merge` from its two sub-steps.** -/
theorem cl_merge_of_steps : ∃ mg : ClassicalQTMTInst → ClassicalQTMTInst,
    ComputableInPolyTime mg ClassicalQTMTInst.enc ClassicalQTMTInst.enc ∧
      ∀ I : ClassicalQTMTInst, I.Valid →
        (mg I).Valid ∧ ((mg I).factorOf.map Prod.fst).Nodup ∧
          ∀ out, (mg I).qtmt.SpecFp out → I.qtmt.SpecFp out := by
  obtain ⟨md, hmd, smd⟩ := merge_data
  obtain ⟨mg, hmg, smg⟩ := merge_rewrite
  exact ⟨fun I => mg (I, md I), hmg.comp (g := fun I => (I, md I)) (id'.prod hmd),
    fun I hI => smg I (md I) hI (smd I hI)⟩

end GroupIso.Deg2.Cl2
