import GroupIso.Deg2.R4b.KerPolyTime

/-!
# Steps L1 and L3 of `quadratic:completion` (`R4.trans_kernel`)

`quadratic:completion` (Steps L1 and L3), `rewrite:step-local` and `rewrite:common-algorithm` (R4(b) and the restoration in
R4(d)), `transport:translation-kernel` and `struct:additive-kernel`. The statement
`GroupIso.Deg2.R4.trans_kernel`, proved from the cited permutation-group algorithms
(`Cited.sims71_membership`, `Cited.sims71_pointwiseStabilizer`, `Cited.sims71_normalClosure`
through `struct:additive-kernel`, and `Cited.sims71_succinctGens`):

* `tkOf` (`Deg2/R4b/KerTrans.lean`): the kernel `K` of the action on the factor modules is the
  pointwise stabilizer of the vectors in the joint action on `F_p^{Σ d_i} ⊔ Ω`
  (`Deg2/R4b/KerGens.lean`), and `P` is replaced by a basis of `P + ĉ(K)`;
* `tkBack` (`Deg2/R4b/KerBack.lean`): the witness and stabilizer generators are corrected by
  elements of `K` (`Deg2/R4b/KerCorr.lean`), and generators of `ker(c|_K)` are added.
-/

namespace GroupIso.Deg2.R4

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4b Turing.MultiTapeTM

/-- **Removing the translations of the kernel** (Step L1 and the lifting part of Step L3 of
`quadratic:completion`, `quadratic:step-kernel`, `quadratic:completion`; R4(b) and the restoration in R4(d),
`rewrite:step-local`, `rewrite:common-algorithm`; `transport:translation-kernel`, with
`struct:additive-kernel`). `tk` computes generators of the kernel `K` of the
action of the group `G` on the factor modules (the pointwise stabilizer of the vectors in the
joint permutation action on `F_p^{Σ d_i} ⊔ Ω`, of degree `p^{Σ d_i} + m ≤ budget + m`, by the
block-diagonal matrices of the generators, `Cited.sims71_pointwiseStabilizer`), the translations
of these generators (straight-line programs, `Cited.sims71_membership`), and replaces `P` by a
basis of `P + q⁻¹(Δ)`, `Δ = c(K)`; the group, factors and points are unchanged. `tkBack` turns a
complete answer `w ⟨gs⟩` of the new call into one of `φ`: it corrects `w` and each generator by
an element of `K` with the same translation modulo `P` (words in lifts of a basis of `Π(Δ)`,
`Π` the coordinates of `Z/P`), adds generators of `ker (c|_K)`
(`GroupIso.GroupIsoSec.struct_additive_kernel`), and compresses the generating set
(`Cited.sims71_succinctGens`).

Why it is true. `K` acts trivially on `Z`, so `c|_K` is a homomorphism modulo `P` and `Δ` is
`G`-invariant (`L_g c_k ≡ c_{g k g⁻¹}`); after the replacement, `K` fixes `Q/Δ` (`KerFree`).
The corrected witness lies in the transporter, the corrected generators and `ker(c|_K)` lie in
the stabilizer, and every element of the stabilizer is a product of a kernel element with
trivial translation and a word in the corrected generators (`R4b.back_spec`, the reconstruction
of `transport:translation-kernel`). The statement holds for every call; it is used for classical
core calls, whose group, factors and representations it leaves unchanged. -/
theorem trans_kernel : ∃ (tk : CallSt → CallSt) (tkBack : CallSt × TransOut → TransOut),
    ComputableInPolyTime tk encCallSt encCallSt ∧
    ComputableInPolyTime tkBack (encPair encCallSt QTMTInst.encOut) QTMTInst.encOut ∧
    ∀ R : RootPar, R.Bounds → ∀ φ, Pre φ R → CoreGrp R φ →
      Pre (tk φ) R ∧ CoreGrp R (tk φ) ∧ KerFree R (tk φ) ∧
        ∀ out, Post (tk φ) R out → Post φ R (tkBack (φ, out)) := by
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  obtain ⟨pws, hpwsPT, hpws⟩ := Cited.sims71_pointwiseStabilizer
  obtain ⟨nc, hncPT, hnc⟩ := Cited.sims71_normalClosure
  obtain ⟨sgA, hsgPT, hsgS⟩ := Cited.sims71_succinctGens
  let sg : ℕ × List (List ℕ) → List ℕ := fun p => sgA ⟨p.1, p.2⟩
  have hmkSg : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp))
      (encPair encUnary encPermLs) PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hsg_pt : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary) :=
    hsgPT.comp hmkSg
  refine ⟨tkOf memb pws, tkBack memb pws (GroupIso.GroupIsoSec.AddKer.addKerAlg nc) sg,
    tkOf_polyTime hmembPT hpwsPT,
    tkBack_polyTime hmembPT hpwsPT (GroupIso.GroupIsoSec.AddKer.addKerAlg_polyTime hncPT) hsg_pt,
    fun R hB φ hφ hcg => ?_⟩
  exact trans_kernel_spec (fun G σ hG hσ => hmemb G σ hG hσ) (fun G A hG hA => hpws G A hG hA)
    (fun A hA => GroupIso.GroupIsoSec.AddKer.addKerAlg_spec hnc A hA)
    (fun m gs h => hsgS ⟨m, gs⟩ h) hB hφ hcg

end GroupIso.Deg2.R4
