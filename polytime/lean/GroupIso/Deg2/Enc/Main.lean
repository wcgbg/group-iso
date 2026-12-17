import GroupIso.Deg2.Enc.Generic
import GroupIso.Deg2.Problem

/-!
# `thm:deg2` in the original group encoding

`thm:deg2` with the encoding convention of `prelim:group-encoding`
(`prelim:group-encoding`), for groups with matrix and permutation coordinates and trivial additive
kernel (`a = 0`). The reduction to `thm_deg2` is `F1Deg2.enc_of_perm_Fp`
(`Deg2/Enc/Generic.lean`). The case of a nontrivial additive kernel (`a > 0`) is
`thm_deg2_symEnc` (`Deg2/Enc/Sym.lean`).
-/

namespace GroupIso.Deg2

open Turing.MultiTapeTM

/-- **`thm:deg2`** in the original group encoding (`thm:deg2`, with the encoding
convention of `prelim:group-encoding` for `a = 0`). For a degree-2 quotient tensor module transporter
instance over `F_p` whose group `H = ⟨(M_s, σ_s)⟩ ≤ GL(c, F_{q'}) × Sym(Ω)` is given by matrix and
permutation coordinates (`QTMTEncInst.ValidFp 2`; the budget bounds `q'^c` and `p^d`, so the
matrix coordinates count in `d`), the complete transporter, as emptiness or a witness and
generators of the source stabilizer in the original encoding, is computable in time
`p^{O(d)} poly(ℓ, log p)`. Proved from `thm_deg2` by `F1Deg2.enc_of_perm_Fp`. The case of a
nontrivial additive kernel (`a > 0`) is `thm_deg2_symEnc` (`Deg2/Enc/Sym.lean`). -/
theorem thm_deg2_enc : ∃ alg : QTMTEncInst → QTMTEncInst.Out,
    ComputableInPolyTime alg QTMTEncInst.enc QTMTEncInst.encOut ∧
      ∀ I : QTMTEncInst, I.ValidFp 2 → I.SpecFp (alg I) := by
  obtain ⟨A, hA, hs⟩ := thm_deg2
  exact F1Deg2.enc_of_perm_Fp 2 hA hs

end GroupIso.Deg2
