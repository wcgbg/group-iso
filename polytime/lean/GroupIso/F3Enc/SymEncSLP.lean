import GroupIso.F3Enc.SymSLPPT
import GroupIso.F3Enc.Deg1Fq
import GroupIso.Deg2.Enc.Sym

/-!
# Answers in the original encoding with an additive kernel, with straight-line programs

`prelim:group-encoding`: "All subgroup generators, witnesses, and kernel
elements are returned in the original group encoding, with straight-line programs in `𝒮`"
(straight-line programs: `prelim:permutation-model`), for groups given in the original encoding of
`prelim:group-encoding` with a possibly nontrivial additive kernel (`QTMTSymInst`).

* `F3Enc.sym_slp_of_perm_Fp`: the reduction `F2Enc.sym_of_perm_Fp` together with one
  straight-line program in the generators `𝒮` for each listed element of the answer
  (`F3Enc.SymSLPSpec`); the programs are built along the computation (`F3Enc.symSLP`,
  `GroupIso/F3Enc/SymSLP.lean`).
* `Deg2.thm_deg2_symEnc_slp`, `MTC.thm_deg1_symEnc_prime_slp`, `MTC.thm_deg1_symEnc_slp`:
  **`thm:deg2`** and **`thm:deg1`** (over `F_p`, and over `F_q` by restriction of scalars, which
  keeps the group encoding) in this encoding, with straight-line programs.
-/

namespace GroupIso

open Turing.MultiTapeTM

namespace F3Enc

/-- **Transporters over `F_p` in the original encoding with an additive kernel, with
straight-line programs** (`prelim:group-encoding`, `prelim:permutation-model`): `F2Enc.sym_of_perm_Fp`
with one well-formed straight-line program in the generators `𝒮` for the witness and for each
source-stabilizer generator, each computing that element from the decoded generators. -/
theorem sym_slp_of_perm_Fp (S : GrpEncScheme) (k : ℕ) {A : QTMTInst → TransOut}
    (hA : ComputableInPolyTime A QTMTInst.enc QTMTInst.encOut)
    (hs : ∀ J : QTMTInst, J.ValidFp k → J.SpecFp (A J)) :
    ∃ alg : QTMTSymInst S → QTMTSymInst.Out S × List SLP,
      ComputableInPolyTime alg (QTMTSymInst.encI S)
          (encPair (QTMTSymInst.encOut S) (encList SLP.enc)) ∧
        ∀ I : QTMTSymInst S, I.ValidFp k → I.SpecFp (alg I).1 ∧ SymSLPSpec I (alg I).1 (alg I).2 := by
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  obtain ⟨pres, hpresPT, hpres⟩ := Cited.kl90_presentation
  exact ⟨fun I => (F2Enc.symAlg memb pres A I, symSLP memb pres A I),
    (F2Enc.symAlg_polyTime hmembPT hpresPT hA).prod (symSLP_polyTime hmembPT hpresPT hA),
    fun I hI => ⟨F2Enc.symAlg_specFp hmemb hpres hs I hI, symSLP_spec memb pres A I⟩⟩

end F3Enc

namespace Deg2

/-- **`thm:deg2`** in the original group encoding with an additive kernel, **with straight-line
programs** (`thm:deg2` with the encoding and output conventions of `prelim:group-encoding`):
`thm_deg2_symEnc`, together with one straight-line program in the generators `𝒮` for the
witness and for each source-stabilizer generator, computing that element (`F3Enc.SymSLPSpec`). -/
theorem thm_deg2_symEnc_slp (S : GrpEncScheme) :
    ∃ alg : QTMTSymInst S → QTMTSymInst.Out S × List SLP,
      ComputableInPolyTime alg (QTMTSymInst.encI S)
          (encPair (QTMTSymInst.encOut S) (encList SLP.enc)) ∧
        ∀ I : QTMTSymInst S, I.ValidFp 2 →
          I.SpecFp (alg I).1 ∧ F3Enc.SymSLPSpec I (alg I).1 (alg I).2 := by
  obtain ⟨A, hA, hs⟩ := thm_deg2
  exact F3Enc.sym_slp_of_perm_Fp S 2 hA hs

end Deg2

namespace MTC

/-- **`thm:deg1`** over a prime field in the original group encoding with an additive kernel,
**with straight-line programs** (`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter` with `prelim:group-encoding`, for `q = p`):
`thm_deg1_symEnc_prime` with the programs of `F3Enc.SymSLPSpec`. -/
theorem thm_deg1_symEnc_prime_slp (S : GrpEncScheme) :
    ∃ alg : QTMTSymInst S → QTMTSymInst.Out S × List SLP,
      ComputableInPolyTime alg (QTMTSymInst.encI S)
          (encPair (QTMTSymInst.encOut S) (encList SLP.enc)) ∧
        ∀ I : QTMTSymInst S, I.ValidFp 1 →
          I.SpecFp (alg I).1 ∧ F3Enc.SymSLPSpec I (alg I).1 (alg I).2 := by
  obtain ⟨A, hA, hs⟩ := Deg2.thm_deg2
  refine F3Enc.sym_slp_of_perm_Fp S 1 hA fun J hJ => hs J ?_
  obtain ⟨hp, hf, hv⟩ := hJ
  exact ⟨hp, hf, { hv with degree := hv.degree.trans (by norm_num) }⟩

/-- **`thm:deg1`** over `F_q` in the original group encoding with an additive kernel, **with
straight-line programs** (`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter` with the encoding and output conventions of `prelim:group-encoding`): `thm_deg1_symEnc` (restriction of scalars `F3Enc.resI`, which keeps the group
encoding and its generators) with one straight-line program in the generators `𝒮` for each
listed element of the answer (`F3Enc.SymSLPSpec`). -/
theorem thm_deg1_symEnc_slp (S : GrpEncScheme) :
    ∃ alg : QTMTSymInst S → QTMTSymInst.Out S × List SLP,
      ComputableInPolyTime alg (QTMTSymInst.encI S)
          (encPair (QTMTSymInst.encOut S) (encList SLP.enc)) ∧
        ∀ I : QTMTSymInst S, I.ValidFq 1 →
          I.SpecFq (alg I).1 ∧ F3Enc.SymSLPSpec I (alg I).1 (alg I).2 := by
  obtain ⟨A, hA, hs⟩ := thm_deg1_symEnc_prime_slp S
  refine ⟨fun I => A (F3Enc.resI I), hA.comp (F3Enc.resI_polyTime S), fun I hI => ?_⟩
  obtain ⟨h1, h2⟩ := hs _ (F3Enc.resI_valid hI)
  exact ⟨F3Enc.resI_spec hI h1, h2⟩

end MTC

end GroupIso
