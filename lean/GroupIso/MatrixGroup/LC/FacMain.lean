import GroupIso.MatrixGroup.LC.FacCorrect
import GroupIso.MatrixGroup.LC.FacTest
import GroupIso.MatrixGroup.LC.FacDerived
import GroupIso.MatrixGroup.LC.FacCentMain
import GroupIso.MatrixGroup.LC.FacMblkMain

/-!
# `app:matrix-links`: the construction

`app:matrix-links`, proof of `app:matrix-links`. `app_matrix_links` moved here unchanged from
`GroupIso.MatrixGroup.Components`.

`app_matrix_links` (proved): the algorithm `LCLinks.facAlg` (`GroupIso.MatrixGroup.LC.FacAlgo`)
with `c₁ = 11`, its polynomial time (`LCLinks.facAlg_polyTime`) and its correctness
(`LCLinks.facAlg_spec`), from the proved sub-steps `LCLinks.fac_mblk`
(`GroupIso.MatrixGroup.LC.FacMblkMain`), `LCLinks.fac_central`
(`GroupIso.MatrixGroup.LC.FacCentMain`), `LCLinks.fac_derived`
(`GroupIso.MatrixGroup.LC.FacDerived`) and `LCLinks.fac_central_test`
(`GroupIso.MatrixGroup.LC.FacTest`). Cited inputs: `Cited.sims71_normalClosure`,
`Cited.sims71_pointwiseStabilizer`, `Cited.sims71_succinctGens` (none depends on CFSG).
-/

namespace GroupIso.MatrixGroup

open Turing.MultiTapeTM

/-- **`app:matrix-links`**, construction (`app:matrix-links`). The factors of `C`, their centres
and the diagonal identifications are computable in time `p^{O(d)}·poly(insize)`.

Proof (`c₁ = 11`): the algorithm `LCLinks.facAlg` (`app:matrix-links`) computes `M_blk`, the
blocks where it is noncentral, the kernels `J_s`, the diagonal classes by generator tests, and
for each class `R_I`, `Q_I = O_p(H)·[R_I, R_I]` and its centre; `LCLinks.facAlg_spec` identifies
these with the explicit factors of `GroupIso.MatrixGroup.LinksAbstract`. The diagonal
identifications are the equalities of kernels recorded by `FactorSpec.diagonal`. -/
theorem app_matrix_links : ∃ c₁ : ℕ, ∀ c₀ ≥ c₁, ∃ alg : LinksInst → List FactorOut,
    ComputableInPolyTime alg LinksInst.enc (encList (encPair (encList encUnary)
      (encPair (encList QTMTInst.encFMat) (encList QTMTInst.encFMat)))) ∧
    ∀ J : LinksInst, J.Valid c₀ → FactorSpec J.base.base.H J.base.flag c₀ J.loc (alg J) := by
  refine ⟨11, fun c₀ hc₀ => ?_⟩
  obtain ⟨mblkA, hmP, hmS⟩ := LCLinks.fac_mblk c₀
  obtain ⟨centA, hcP, hcS⟩ := LCLinks.fac_central c₀
  obtain ⟨derA, hdP, hdS⟩ := LCLinks.fac_derived
  obtain ⟨cenT, htP, htS⟩ := LCLinks.fac_central_test c₀
  have hsub : LCLinks.SubSpec c₀ mblkA centA derA cenT := ⟨hmS, hcS, hdS, htS⟩
  exact ⟨LCLinks.facAlg mblkA centA derA cenT, LCLinks.facAlg_polyTime hmP hcP hdP htP,
    fun J hJ => LCLinks.facAlg_spec hsub hc₀ hJ⟩

end GroupIso.MatrixGroup
