import GroupIso.Deg2.Enc.SymDefs
import GroupIso.F2Enc.SpecMain
import GroupIso.F2Enc.AlgPT
import GroupIso.Deg2.Problem
import GroupIso.Cited.Algorithmic.Sims71
import GroupIso.Cited.Algorithmic.KantorLuks90

/-!
# `thm:deg2` (and `thm:deg1` over prime fields) in the original encoding with an additive kernel

`thm:deg2` and `linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter` (`thm:deg1`), with the encoding convention of
`prelim:group-encoding` in full generality: the input group is given in an
explicit encoding (`GrpEncScheme`) with matrix and permutation coordinates `π` and a nontrivial
elementary abelian kernel `A = ker π` with additive coordinates `η` (`QTMTSymInst`,
`Deg2/Enc/SymDefs.lean`). The case `a = 0` is `thm_deg2_enc` (`Deg2/Enc/Main.lean`).

* `F2Enc.sym_of_perm_Fp`: a polynomial-time algorithm for the permutation-group form of the
  transporter of degree at most `k` over `F_p` gives one in the original encoding with an
  additive kernel. The reduction (`F2Enc.symAlg`, `GroupIso/F2Enc/`) follows the paper:
  the visible image `J = λ(H)` of `H` in its matrix, representation and permutation actions is a
  permutation group within the budget (`prelim:matrix-to-permutation`); its kernel `K = ker λ ≤ A` is
  computed in the additive coordinates from a presentation of `J` (`prelim:homomorphism-kernels`, `transport:local-size`); `J` acts on `N / (P + E)`, `E = c(K)`, and its transporter is lifted to `H`
  by `transport:translation-kernel` (`prelim:translations-from-linear-kernel`).
* `Deg2.thm_deg2_symEnc`: `thm:deg2` in the original encoding with an additive kernel.
* `MTC.thm_deg1_symEnc_prime`: `thm:deg1` in that encoding, for `q = p` prime.

Cited algorithms used: `Cited.sims71_membership` and `Cited.kl90_presentation` (`prelim:permutation-model`, `prelim:quotient-model`, the latter with `K = 1`, as `prelim:quotient-model` notes), besides those of
`thm_deg2`.

**Over a proper prime power.** For `thm:deg1` over `F_q` with `q` a proper prime power and
`a > 0`, the subgroup `E = c(K)` of translations of the kernel is only an `F_p`-subspace of the
`F_q`-space `Q`, so the action of `J` on `Q/E` is not an `F_q`-instance. That case is
`MTC.thm_deg1_symEnc` (`GroupIso/F3Enc/Deg1Fq.lean`): the degree-one instance is first rewritten
over `F_p` by restriction of scalars (`F3Enc.resI`) and then solved by `thm_deg1_symEnc_prime`.
-/

namespace GroupIso

open Turing.MultiTapeTM

namespace F2Enc

/-- **Transporters over `F_p` in the original encoding with an additive kernel, from
permutation groups** (`prelim:group-encoding`, `prelim:homomorphism-kernels`, `prelim:translations-from-linear-kernel`). -/
theorem sym_of_perm_Fp (S : GrpEncScheme) (k : ℕ) {A : QTMTInst → TransOut}
    (hA : ComputableInPolyTime A QTMTInst.enc QTMTInst.encOut)
    (hs : ∀ J : QTMTInst, J.ValidFp k → J.SpecFp (A J)) :
    ∃ alg : QTMTSymInst S → QTMTSymInst.Out S,
      ComputableInPolyTime alg (QTMTSymInst.encI S) (QTMTSymInst.encOut S) ∧
        ∀ I : QTMTSymInst S, I.ValidFp k → I.SpecFp (alg I) := by
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  obtain ⟨pres, hpresPT, hpres⟩ := Cited.kl90_presentation
  exact ⟨symAlg memb pres A, symAlg_polyTime hmembPT hpresPT hA,
    fun I hI => symAlg_specFp hmemb hpres hs I hI⟩

end F2Enc

namespace Deg2

/-- **`thm:deg2`** in the original group encoding with an additive kernel (`thm:deg2`,
with the encoding convention of `prelim:group-encoding`). For every explicit group encoding scheme
`S`, and every degree-2 quotient tensor module transporter instance over `F_p` whose group
`H = ⟨S⟩` is given in that encoding, with matrix and permutation coordinates
`π : H → GL(c, q') × Sym(Ω)` and an elementary abelian kernel `A = ker π` with additive
coordinates `η : A → F_p^a` (`QTMTSymInst.ValidFp 2`; the budget bounds `q'^c` and `p^d`, and
`a` counts in the input length), the complete transporter, as emptiness or a witness and
generators of the source stabilizer in the original encoding, is computable in time
`p^{O(d)} poly(ℓ, log p)`. Proved from `thm_deg2` by `F2Enc.sym_of_perm_Fp`. -/
theorem thm_deg2_symEnc (S : GrpEncScheme) :
    ∃ alg : QTMTSymInst S → QTMTSymInst.Out S,
      ComputableInPolyTime alg (QTMTSymInst.encI S) (QTMTSymInst.encOut S) ∧
        ∀ I : QTMTSymInst S, I.ValidFp 2 → I.SpecFp (alg I) := by
  obtain ⟨A, hA, hs⟩ := thm_deg2
  exact F2Enc.sym_of_perm_Fp S 2 hA hs

end Deg2

namespace MTC

/-- **`thm:deg1`** in the original group encoding with an additive kernel, over a prime field
(`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter` with `prelim:group-encoding`, for `q = p`): the degree-one instances are degree-two
instances, so `Deg2.thm_deg2_symEnc`'s reduction applies. The case of a proper prime power `q`
is `MTC.thm_deg1_symEnc` (`GroupIso/F3Enc/Deg1Fq.lean`), by restriction of scalars to this
theorem. -/
theorem thm_deg1_symEnc_prime (S : GrpEncScheme) :
    ∃ alg : QTMTSymInst S → QTMTSymInst.Out S,
      ComputableInPolyTime alg (QTMTSymInst.encI S) (QTMTSymInst.encOut S) ∧
        ∀ I : QTMTSymInst S, I.ValidFp 1 → I.SpecFp (alg I) := by
  obtain ⟨A, hA, hs⟩ := Deg2.thm_deg2
  refine F2Enc.sym_of_perm_Fp S 1 hA fun J hJ => hs J ?_
  obtain ⟨hp, hf, hv⟩ := hJ
  exact ⟨hp, hf, { hv with degree := hv.degree.trans (by norm_num) }⟩

end MTC

end GroupIso
