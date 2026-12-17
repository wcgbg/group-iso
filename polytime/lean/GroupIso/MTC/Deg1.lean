import GroupIso.MTC.Deg1Flag
import GroupIso.MTC.Alg.Deg1Red

/-!
# The degree-1 quotient tensor module transporter

`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter` (§4.6): `def:QTMT-deg1`, `lem:deg1-invariant-flag` and
`thm:deg1`.

* **`def:QTMT-deg1`** is the instance format `GroupIso.QTMTInst` with validity
  `QTMTInst.ValidFq 1` (tensor modules of degree at most `1` over `F_q`) and specification
  `QTMTInst.SpecFq`. Its budget field bounds `q^d = p^{f·Σ dim V_i}`; every representation used to
  encode `H` is one of the listed `V_i`, as `linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter` requires.
* `lem_deg1_invariant_flag` (**`lem:deg1-invariant-flag`**): in `MTC/Deg1Flag.lean`.
* `thm_deg1` (**`thm:deg1`**): the algorithm, `Alg.deg1_alg_exists` (`MTC/Alg/Deg1Red.lean`).
  For `d ≥ 1` the instance is translated into one of `prop:affine-transporter-flag` by
  `Alg.deg1Red`, whose validity (`Alg.deg1Red_validFq`) and transporter (`Alg.deg1Red_spec`) are
  proved; the case `d = 0` (`Alg.deg1_dim_zero`) uses `struct:additive-kernel`.
-/

namespace GroupIso.MTC

open Turing.MultiTapeTM Matrix

/-- **`thm:deg1`**. The complete transporter of a degree-`1` quotient tensor
module transporter instance over `F_q` (`def:QTMT-deg1`) is computable deterministically in time
`q^{O(d)} poly(ℓ, log q)`. -/
theorem thm_deg1 : ∃ alg : QTMTInst → TransOut,
    ComputableInPolyTime alg QTMTInst.enc QTMTInst.encOut ∧
      ∀ x : QTMTInst, x.ValidFq 1 → x.SpecFq (alg x) :=
  Alg.deg1_alg_exists

end GroupIso.MTC
