import GroupIso.F3Enc.ResValid
import GroupIso.F3Enc.ResPT
import GroupIso.Deg2.Enc.Sym

/-!
# `thm:deg1` over `F_q` in the original encoding with an additive kernel

`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter` (`thm:deg1`) for instances of `def:QTMT-deg1` over
`F_q`, `q = p^f` with `f ≥ 1`, whose group is given in the original encoding of `prelim:group-encoding`
(`prelim:group-encoding`) with matrix and permutation coordinates and a possibly nontrivial
elementary abelian kernel `A = ker π` with additive coordinates `η : A → F_p^a`
(`QTMTSymInst.ValidFq 1`, `Deg2/Enc/SymDefs.lean` and `F3Enc/ResDefs.lean`).

The case `q = p` is `MTC.thm_deg1_symEnc_prime` (`Deg2/Enc/Sym.lean`). For a proper prime power
`q`, the kernel's translations `E = c(K)` used by that reduction form only an `F_p`-subspace of the
`F_q`-space `Q`, so the instance is first viewed over `F_p`, as `thm:deg1` does for `Q` when
`d = 0` ("View `Q` as an `F_p`-vector space of dimension `f dim_{F_q} Q`"): `F3Enc.resI` rewrites
the degree-one tensor data over `F_p` (each `V_i` becomes `F_p^{f d_i}`; a twisted or dual summand
is untwisted by the `F_p`-linear coordinate map of `F3Enc.phi`), with the same group encoding and
the same budget `p^{f Σ d_i} = q^d`, so that the transporter is unchanged (`F3Enc.resI_valid`,
`F3Enc.resI_spec`), and then `thm_deg1_symEnc_prime` applies. The running time is polynomial in
the encoded input with `q^d` bounded by the unary budget, i.e. `q^{O(d)} poly(ℓ)`, within the paper's
`q^{O(d)} poly(ℓ, log q)` under the conventions of `conventions.md` (field elements in unary).
-/

namespace GroupIso.MTC

open Turing.MultiTapeTM

/-- **`thm:deg1`** in the original group encoding with an additive kernel, over `F_q`
(`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`, with the encoding convention of `prelim:group-encoding`). For every explicit group
encoding scheme `S` and every degree-one quotient tensor module transporter instance over
`F_q`, `q = p^f`, whose group `H = ⟨S⟩` is given in that encoding, with matrix and permutation
coordinates `π : H → GL(c, q') × Sym(Ω)` and an elementary abelian kernel `A = ker π` with
additive coordinates `η : A → F_p^a` (`QTMTSymInst.ValidFq 1`; the budget bounds `q'^c` and
`q^d`, and `a` counts in the input length), the complete transporter, as emptiness or a witness
and generators of the source stabilizer in the original encoding, is computable in time
`q^{O(d)} poly(ℓ, log q)`. Proved from `thm_deg1_symEnc_prime` by restriction of scalars
(`F3Enc.resI`). -/
theorem thm_deg1_symEnc (S : GrpEncScheme) :
    ∃ alg : QTMTSymInst S → QTMTSymInst.Out S,
      ComputableInPolyTime alg (QTMTSymInst.encI S) (QTMTSymInst.encOut S) ∧
        ∀ I : QTMTSymInst S, I.ValidFq 1 → I.SpecFq (alg I) := by
  obtain ⟨A, hA, hs⟩ := thm_deg1_symEnc_prime S
  exact ⟨fun I => A (F3Enc.resI I), hA.comp (F3Enc.resI_polyTime S),
    fun I hI => F3Enc.resI_spec hI (hs _ (F3Enc.resI_valid hI))⟩

end GroupIso.MTC
