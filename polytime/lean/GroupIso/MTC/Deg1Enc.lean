import GroupIso.MTC.Deg1
import GroupIso.Deg2.Enc.Generic

/-!
# `thm:deg1` in the original group encoding

`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter` (`thm:deg1`) with the encoding convention of `prelim:group-encoding`
(`prelim:group-encoding`), for groups with matrix and permutation coordinates and trivial additive
kernel (`a = 0`). The reduction to `thm_deg1` is `F1Deg2.enc_of_perm_Fq`
(`Deg2/Enc/Generic.lean`). The case of a nontrivial additive kernel (`a > 0`) over a prime
field is `thm_deg1_symEnc_prime` (`Deg2/Enc/Sym.lean`); over any `F_q`, including a proper
prime power `q`, it is `thm_deg1_symEnc` (`F3Enc/Deg1Fq.lean`, by restriction of scalars).
-/

namespace GroupIso.MTC

open Turing.MultiTapeTM

/-- **`thm:deg1`** in the original group encoding (`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`, with the encoding
convention of `prelim:group-encoding` for `a = 0`). For a degree-1 quotient tensor module transporter
instance over `F_q` whose group `H = ⟨(M_s, σ_s)⟩ ≤ GL(c, F_{q'}) × Sym(Ω)` is given by matrix and
permutation coordinates (`QTMTEncInst.ValidFq 1`; the budget bounds `q'^c` and `q^d`, so the
matrix coordinates count in `d`, `thm:deg1`: `c ≤ d`), the complete transporter, as emptiness
or a witness and generators of the source stabilizer in the original encoding, is computable in
time `q^{O(d)} poly(ℓ, log q)`. Proved from `thm_deg1` by `F1Deg2.enc_of_perm_Fq`. -/
theorem thm_deg1_enc : ∃ alg : QTMTEncInst → QTMTEncInst.Out,
    ComputableInPolyTime alg QTMTEncInst.enc QTMTEncInst.encOut ∧
      ∀ I : QTMTEncInst, I.ValidFq 1 → I.SpecFq (alg I) := by
  obtain ⟨A, hA, hs⟩ := thm_deg1
  exact F1Deg2.enc_of_perm_Fq 1 hA hs

end GroupIso.MTC
