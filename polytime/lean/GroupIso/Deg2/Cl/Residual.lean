import GroupIso.Deg2.Cl.Origin
import GroupIso.Deg2.Cl.ResSpec

/-!
# Step C5: the residual degree-one transporter and the projection to `H`

`transport:two-reductions-before-solving-matrices` (Step C5), `prop:deg2-classical` and `prop:deg2-classical`, with `family:affine-projection`
(`family:affine-projection`, `Classical.family_affine_projection`) and `prop:affine-transporter-flag`
(`MTC.prop_affine_transporter_flag`).

The residual instance and its algorithm are `resAT` and `resAlg` (`Cl/ResDefs.lean`), in
polynomial time by `resAlg_polyTime` (`Cl/ResPolyTime.lean`) and correct by `resAlg_spec`
(`Cl/ResSpec.lean`).
-/

namespace GroupIso.Deg2.Cl

open Turing.MultiTapeTM GroupIso.Classical

/-- **Step C5: the residual affine transporter** (`transport:two-reductions-before-solving-matrices`, `prop:deg2-classical`). Given the complete projected transporter `a S` (with straight-line programs), solve
the residual affine equation `β_s(0) = w` in `ker π` under `S`, with `β_s(u) = L^I_s u + ι(α_s(x) -
x)` and `w = ι(α_{a⁻¹}(y) - x)` (`family:affine-projection`), by
`prop:affine-transporter-flag` along the flag of the degree-one presentation of `ker π`, and
return `a h₀ S_x`. -/
theorem cl_residual : ∃ rs : QTMTInst × ReprRedOut × (TransOut × SLP) → TransOut,
    ComputableInPolyTime rs encResIn QTMTInst.encOut ∧
      ∀ (J : QTMTInst) (o : ReprRedOut) (b : FVec) (pr : TransOut × SLP) (hG : Good J),
        (haveI : Fact (toRR J).p.Prime := ⟨hG.rr.prime⟩; (toRR J).Spec o) →
        OriginOK J o b → ProjSpec J o (ptE J o b J.x) (ptE J o b J.y) pr →
        J.SpecFp (rs (J, o, pr)) := by
  obtain ⟨atA, hatPT, hatS⟩ := MTC.prop_affine_transporter_flag
  exact ⟨resAlg atA, resAlg_polyTime hatPT,
    fun J o b pr hG ho hb hpr => resAlg_spec hatS J o b pr hG ho hb hpr⟩

end GroupIso.Deg2.Cl
