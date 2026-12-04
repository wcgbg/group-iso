import GroupIso.Deg2.R4b.TransKernel
import GroupIso.Deg2.R4b.ReduceBack

/-!
# Steps L2 and L3: the classical call of a coset (`R4.classical_reduce`, `R4.core_reduce`)

`quadratic:completion` (Steps L1–L3 of `quadratic:completion` and the proof of
`transport:quadratic-terminal`), `rewrite:common-algorithm` (R4(b)–(d)). The statements were moved here from
`Deg2/R4/Core.lean`, unchanged, so that `core_reduce` can use the proof of `trans_kernel`
(`Deg2/R4b/TransKernel.lean`), which imports the definitions of `Deg2/R4/Core.lean`.

* `classical_reduce` (Step L2 and the lifting part of Step L3; reduced in
  `Deg2/R4b/ReduceBack.lean` to `GroupIso.Deg2.W3R4.classical_instance_mats`, the instance, the
  images of its generators and the coordinate change of Step L2, itself proved (wave 5,
  `Deg2/R4b/W5*.lean`) from `GroupIso.W5R4.core_recognition`, the recognition of the classical
  factors with natural coordinates (proved in wave 6, `Deg2/W6R4/`); the rest of Step L2 and the
  lifting part of Step L3 are proved there). All proved.
* `core_reduce` (proved from `trans_kernel` and `classical_reduce`).
-/

namespace GroupIso.Deg2.R4

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-- **The classical call of a coset, reduced to `prop:deg2-classical`** (algorithmic sub-step:
Step L2 and the lifting part of Step L3 of `quadratic:completion`; R4(c),
`rewrite:step-local`; proof of `transport:quadratic-terminal`). On a
classical core call `φ` with two positions (`CoreGrp`) whose kernel fixes `Q` (`KerFree`), so
that the affine action factors through `G/K ≅ D = π(∏ G_i)`: `red` recognizes the classical
factors of `D` with their natural coordinates (`thm:large-component`(4)), expands the auxiliary
modules and multiplicity spaces fixed by `D` in their bases (each tensor summand becomes a sum
of tensor products of at most two natural or dual modules, repeated copies of one module merged),
lists for every argument space its factor, its twist and the matrix of its coordinates in the
natural module of that factor (`ClassicalQTMTInst.coords`, read off from the recognition, as in
`sec:deg2-classical`),
presents `∏ G_i` faithfully as a permutation group (on the vectors of the natural modules,
degree `p^{O(d)}`) with the factor generators in factor order and `C = 1`, and takes for each
factor generator the translation of a lift in `G` (`Cited.sims71_membership` in the permutation
action on the vectors of the factor modules). `back` lifts the witness and the stabilizer
generators of a complete answer to `G` (straight-line programs in the factor generators,
evaluated on their lifts), adds generators of `K`, and compresses the generating set.

Why it is true. Every `p^{O(d)}` quantity is polynomial in the budget of the call
(`p^{Σ dims} ≤ budget`). The instance is valid: `∏ G_i` acts on the expanded spaces through
`π` by natural or dual modules (`NatAct`), in the coordinates computed by the recognition (so
the listed coordinate matrices satisfy `ClassicalQTMTInst.ActionOK`), with stable factors, and the affine action of `G`
descends to `D` (`KerFree`). The transporter of the instance is the full preimage of that of `D`
(`atrans_pullback`, `transport:quadratic-terminal`), and the transporter of `G` is the full preimage of
that of `D` under `G ↠ D`, whose kernel `K` lies in every stabilizer.

Reduced (`GroupIso.Deg2.W3R4.classical_reduce_main`, `Deg2/R4b/ReduceBack.lean`) to the
statement `GroupIso.Deg2.W3R4.classical_instance` (Step L2: the instance `red φ` together with
lifts to `G` of its generators, with the transporter of the instance the preimage of that of the
call, `InstOK`; proved from `GroupIso.Deg2.W3R4.classical_instance_mats`, which lists the
instance, the images of its generators and the change of coordinates of the expanded tensor
module, and is proved from `GroupIso.W5R4.core_recognition`, itself proved in wave 6), with the
cited `Cited.sims71_membership`,
`Cited.sims71_pointwiseStabilizer` and `Cited.sims71_succinctGens`: `back` is `W3R4.backOf`, proved
correct for every complete answer (`W3R4.post_backOf`, the group theory in
`W3R4.back_abstract`). -/
theorem classical_reduce :
    ∃ (red : CallSt → ClassicalQTMTInst) (back : CallSt × TransOut → TransOut),
      ComputableInPolyTime red encCallSt ClassicalQTMTInst.enc ∧
      ComputableInPolyTime back (encPair encCallSt QTMTInst.encOut) QTMTInst.encOut ∧
      ∀ R : RootPar, R.r = 2 → R.Bounds → ∀ φ, Pre φ R → CoreGrp R φ → KerFree R φ →
        (red φ).Valid ∧ ∀ out, (red φ).qtmt.SpecFp out → Post φ R (back (φ, out)) :=
  GroupIso.Deg2.W3R4.classical_reduce_main

/-- **The classical call of a coset** (steps R4(b)–(d) of `rewrite:common-algorithm` for one coset
of `D`, `rewrite:common-algorithm`; Steps L1–L3 of `quadratic:completion`): a
classical core call with two positions reduces in polynomial time to one instance of
`prop:deg2-classical`, from whose complete answer the complete answer of the call is read off.
Proved from `trans_kernel` (L1, L3) and `classical_reduce` (L2, L3). -/
theorem core_reduce : ∃ (red : CallSt → ClassicalQTMTInst) (back : CallSt × TransOut → TransOut),
    ComputableInPolyTime red encCallSt ClassicalQTMTInst.enc ∧
    ComputableInPolyTime back (encPair encCallSt QTMTInst.encOut) QTMTInst.encOut ∧
    ∀ R : RootPar, R.r = 2 → R.Bounds → ∀ φ, Pre φ R → CoreGrp R φ →
      (red φ).Valid ∧ ∀ out, (red φ).qtmt.SpecFp out → Post φ R (back (φ, out)) := by
  obtain ⟨tk, tkBack, htkPT, htkBackPT, htk⟩ := trans_kernel
  obtain ⟨red, back, hredPT, hbackPT, hred⟩ := classical_reduce
  refine ⟨fun φ => red (tk φ), fun x => tkBack (x.1, back (tk x.1, x.2)), hredPT.comp htkPT,
    ?_, fun R hr hB φ hφ hcg => ?_⟩
  · have h1 : ComputableInPolyTime (fun x : CallSt × TransOut => (tk x.1, x.2))
        (encPair encCallSt QTMTInst.encOut) (encPair encCallSt QTMTInst.encOut) :=
      (htkPT.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
    exact htkBackPT.comp (g := fun x : CallSt × TransOut => (x.1, back (tk x.1, x.2)))
      ((ComputableInPolyTime.fst _ _).prod (hbackPT.comp h1))
  · obtain ⟨hpre, hcore, hfree, hpost⟩ := htk R hB φ hφ hcg
    obtain ⟨hval, hback⟩ := hred R hr hB (tk φ) hpre hcore hfree
    exact ⟨hval, fun out hout => hpost _ (hback out hout)⟩

end GroupIso.Deg2.R4
