import GroupIso.GroupIsoSec.CohomTransport.Restrict.ArithPolyTime

/-!
# The linear combination `comboP`

`comboP p D Nb a = Σ_i a_i u_i` for the vectors `u_i` of `Nb`, with its decoding and its
polynomial-time certificate. Split off from `Alg3/CubicHomDefs.lean`, `CubicHomDec.lean` and
`CubicHomPoly.lean` (unchanged names and statements) so that it can be used without importing
the cubic detection chain.
-/

namespace GroupIso.ThreeTensor.W3Cubic

open Turing.MultiTapeTM ComputableInPolyTime GroupIso Matrix GroupIso.GroupIsoSec.CohomAlg2

/-- `Σ_i a_i u_i`. -/
def comboP (p D : ℕ) (Nb : List FVec) (a : FVec) : FVec :=
  (List.range D).map fun t => [dotP p Nb.length a (colL Nb.length t Nb)]

section Dec

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v

theorem decVec_comboP (D : ℕ) (Nb : List FVec) (a : FVec) :
    (V[D] (comboP p D Nb a)) =
      ∑ i : Fin Nb.length, (V[Nb.length] a) i • (V[D] (Nb.getD i [])) := by
  funext t
  simp only [decVec, comboP, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [getD_map_range _ _ t.2, decFp_singleton, cast_dotP]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [vel, colL]
  rw [getD_map_range _ _ i.2]
  rfl

end Dec

theorem comboP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × FVec => comboP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) encFVec))) encFVec := by
  unfold comboP; polytime

end GroupIso.ThreeTensor.W3Cubic
