import GroupIso.Deg2.Enc.Spec
import GroupIso.Deg2.Enc.PT

/-!
# Transporters in the original group encoding: the generic reduction

`struct:permutation-operations` (`prelim:group-encoding`; matrix groups as permutation groups on their vectors).
Used for `thm:deg2` (`Deg2/Enc/Main.lean`) and `thm:deg1` (`MTC/Deg1Enc.lean`).

* `enc_of_perm_Fp`, `enc_of_perm_Fq`: a polynomial-time algorithm for the permutation-group form
  (`QTMTInst.ValidFp k` / `ValidFq k`) gives one for instances in the original encoding with
  matrix and permutation coordinates (`QTMTEncInst.ValidFp k` / `ValidFq k`), answering in the
  original encoding. The reduction is `redInst` / `outE` (`Deg2/Enc/Reduce.lean`): `H` acts
  faithfully on the `q'^c ≤ budget` vectors of its matrix coordinates and on `Ω`.

## The additive kernel (`a > 0`)

The paper's encoding also allows a nontrivial elementary abelian kernel `A = ker π` with additive
coordinates `η : A → F_p^a`, `a` counted in the input length `ℓ` and not in `d` (`prelim:group-encoding`). Such inputs are not covered by this reduction, since `H` need not have a faithful
permutation representation of degree `poly(ℓ, p^d)` (for example, an extraspecial group of order
`p^{1+2n}` with `A` its centre and `π(H) = F_p^{2n}` unitriangular in `GL(O(√n), p)` has minimal
faithful permutation degree `p^{n+1}`). They are covered over `F_p` by a different reduction
that handles `A` by linear algebra (`prelim:homomorphism-kernels`, `prelim:translations-from-linear-kernel`, `transport:local-size`):
`F2Enc.sym_of_perm_Fp` for the instances `QTMTSymInst` of `Deg2/Enc/SymDefs.lean`, with the
group law supplied by an encoding scheme (`GrpEncScheme`); see `Deg2/Enc/Sym.lean`.

Outputs are given in the original encoding as pairs (matrix, image list), which determine the
elements when `a = 0`. The reductions here produce no straight-line programs; the versions with
straight-line programs in the generators (`prelim:group-encoding`) are `F3Enc.enc_slp_of_perm_Fp` /
`enc_slp_of_perm_Fq` (`GroupIso/F3Enc/EncSLP.lean`, `a = 0`) and `F3Enc.sym_slp_of_perm_Fp`
(`GroupIso/F3Enc/SymEncSLP.lean`, `a ≥ 0`).
-/

namespace GroupIso.F1Deg2

open Turing.MultiTapeTM ComputableInPolyTime

/-- The budget condition for the vectors of the matrix coordinates. -/
theorem hb_of_valid {I : QTMTEncInst} {K : Type*} [CommRing K] {dec : FElt → K} {k : ℕ}
    (hv : I.ValidOver dec k) : I.ef.p ^ (eA I) ≤ I.base.budget := by
  have h := hv.encBudget
  rwa [mul_comm] at h

/-- The algorithm in the original encoding built from an algorithm for permutation groups. -/
theorem enc_alg_polyTime {A : QTMTInst → TransOut}
    (hA : ComputableInPolyTime A QTMTInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (fun I : QTMTEncInst => outE I (A (redInst I))) QTMTEncInst.enc
      QTMTEncInst.encOut :=
  outE_polyTime.comp (g := fun I : QTMTEncInst => (I, A (redInst I)))
    (ComputableInPolyTime.id'.prod (hA.comp redInst_polyTime))

/-- **Transporters over `F_p` in the original encoding from permutation groups** (`prelim:matrix-to-permutation`). A polynomial-time algorithm for the permutation-group form of the quotient tensor
module transporter of degree at most `k` over `F_p` gives one for instances whose group is given
by matrix and permutation coordinates, with answers in that encoding. -/
theorem enc_of_perm_Fp (k : ℕ) {A : QTMTInst → TransOut}
    (hA : ComputableInPolyTime A QTMTInst.enc QTMTInst.encOut)
    (hs : ∀ J : QTMTInst, J.ValidFp k → J.SpecFp (A J)) :
    ∃ alg : QTMTEncInst → QTMTEncInst.Out,
      ComputableInPolyTime alg QTMTEncInst.enc QTMTEncInst.encOut ∧
        ∀ I : QTMTEncInst, I.ValidFp k → I.SpecFp (alg I) := by
  refine ⟨fun I => outE I (A (redInst I)), enc_alg_polyTime hA, fun I hI => ?_⟩
  obtain ⟨hp, hf, hv⟩ := hI
  have hb := hb_of_valid hv
  exact specOver_of_red hv hb (hs _ ⟨hp, hf, redInst_validOver hv hb⟩)

/-- **Transporters over `F_q` in the original encoding from permutation groups**, as
`enc_of_perm_Fp`. -/
theorem enc_of_perm_Fq (k : ℕ) {A : QTMTInst → TransOut}
    (hA : ComputableInPolyTime A QTMTInst.enc QTMTInst.encOut)
    (hs : ∀ J : QTMTInst, J.ValidFq k → J.SpecFq (A J)) :
    ∃ alg : QTMTEncInst → QTMTEncInst.Out,
      ComputableInPolyTime alg QTMTEncInst.enc QTMTEncInst.encOut ∧
        ∀ I : QTMTEncInst, I.ValidFq k → I.SpecFq (alg I) := by
  refine ⟨fun I => outE I (A (redInst I)), enc_alg_polyTime hA, fun I hI => ?_⟩
  obtain ⟨hF, hv⟩ := hI
  have hb := hb_of_valid hv
  exact specOver_of_red hv hb (hs _ ⟨hF, redInst_validOver hv hb⟩)

end GroupIso.F1Deg2

