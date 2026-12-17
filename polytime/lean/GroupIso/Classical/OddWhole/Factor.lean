import GroupIso.Classical.OddWhole.Symplectic
import GroupIso.Classical.OddWhole.Orthogonal
import GroupIso.Classical.OddWhole.Unitary
import GroupIso.Classical.OddWhole.UnitaryGen

/-!
# `family:odd-whole-hom`: one factor, by type

`family:vanishing-full-matrix-spaces-their-quotients`. Split verbatim from `GroupIso/Classical/OddChar.lean` (2026-11-21, before the P6 wave); statements unchanged. `OddChar.lean` re-exports the whole development.
-/

namespace GroupIso.Classical

open Matrix

/-- The full-matrix-module vanishing for one factor (`family:vanishing-full-matrix-spaces-their-quotients`), by type, from the steps
above, `family:finite-gl` (i), `family:unitary-coordinate-generators`, [Taylor92, Thms 11.46,
11.50–11.51] and [SteinbergCoveringsII, Thm 1.1]. The unitary case does not use [Taylor92,
Thms 10.20, 10.23]. -/
theorem odd_whole_hom_factor {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (F : ClFactor p)
    (hV : F.form.Valid) (hS : F.form.Stable) : FactorH1 F := by
  have hgl := finiteGLH1 p F.K
  have hperf := stablePerfect p F.K
  rcases hform : F.form with _ | J | ⟨σ, H⟩ | Q
  · exact odd_whole_hom_linear F hform hS hgl
  · exact odd_whole_hom_symplectic hp F J hform hV hS hgl
  · exact odd_whole_hom_unitary hp F σ H hform hV hS hgl hperf
      (fun m hm hv => family_unitary_coordinate_generators hm σ hv)
  · exact odd_whole_hom_orthogonal hp F Q hform hV hS hgl
      (fun Q' hQ' hS' => Cited.taylor92_omega_odd hp Q' hQ' hS') hperf
      (omegaG_le_siegel_of_stable Q (hform ▸ hV) (hform ▸ hS))

end GroupIso.Classical
