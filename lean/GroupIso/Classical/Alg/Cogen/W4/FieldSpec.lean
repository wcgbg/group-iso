import GroupIso.Classical.Alg.Cogen.W4.FieldInst
import GroupIso.Classical.Alg.Cogen.W4.FieldTrace

/-!
# The field data of an instance: the specification

`fieldData_ok`: for a valid instance of `family:representation-reduction`, `fieldData` satisfies
`FieldDataOK`. For each factor, the natural coordinates are `basicOK_nat` and `isBasicRep_nat`
(`FieldInst.lean`); the dual coordinates `E_i^*` carry the contragredient action `g ↦ g^{-T}` on
`F_p^{d_i}` to `ρ_i^{-T}` (`basicOK_dual`, from the trace pairing `trace_pairing` and
`dual_mulVec`).
-/

namespace GroupIso.W4Cogen

open Matrix Module GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.MatrixGroup.W3Coords GroupIso.Classical

variable (I : ReprRedInst)

/-- The dual coordinate matrix of the factor `i`. -/
abbrev iE' (i : ℕ) : FMat :=
  dualCoord I.p (I.d i) (coordField I.p (iPoly I i)).deg (iN I i)
    (invL I.p (coordField I.p (iPoly I i)).deg (trMat (coordField I.p (iPoly I i))))
    (fKb I.p (I.d i) I.budget (facMats I.gens i)).2

/-- **`E_i^*` gives dual coordinates** (`BasicOK` with source `(i, true)` and the contragredient
`ρ_i^{-T}`). -/
theorem basicOK_dual [Fact I.p.Prime] (hI : I.Valid) {i : ℕ} (hi : i < I.t)
    [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] :
    I.BasicOK (coordField I.p (iPoly I i)) (iN I i) (some (i, true)) (iE' I i)
      ((dualHom (iN I i)).comp (natRep I hI hi)) := by
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  let _ : Algebra (ZMod I.p) (Fs ⟨i, hi⟩).K := ZMod.algebra (Fs ⟨i, hi⟩).K I.p
  obtain ⟨-, -, -, hV, -, hd, hU, -⟩ := witness_key I hI hw hi
  refine ⟨hi, dual_bijective hV hd hU, fun g v => ?_⟩
  simp only [↓reduceIte, MonoidHom.comp_apply]
  have hA : ((dualHomR (I.d i) (I.natGL i g) : GL _ _) : Matrix _ _ (ZMod I.p)) =
      (((I.natGL i g⁻¹ : GL _ _) : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)))ᵀ := by
    rw [map_inv]; rfl
  have hB : ((dualHom (iN I i) (natRep I hI hi g) : GL _ _) :
      Matrix _ _ (coordField I.p (iPoly I i)).K) =
      (((natRep I hI hi g⁻¹ : GL _ _) :
        Matrix (Fin (iN I i)) (Fin (iN I i)) (coordField I.p (iPoly I i)).K))ᵀ := by
    rw [map_inv]; rfl
  rw [hA, hB]
  exact dual_mulVec hV hd hU (coordOK I hI hi).bij.2 (fun y => natRep_mulVec I hI hi g⁻¹ y) v

/-- **The field data of a valid instance are correct.** -/
theorem fieldData_ok [Fact I.p.Prime] (hI : I.Valid) : FieldDataOK I (fieldData I) := by
  refine ⟨by simp [fieldData], fun i hi => ?_⟩
  have hat : (fieldData I).getD i ([], 0, [], []) =
      fieldOf I.p (I.d i) I.budget (facMats I.gens i) := by
    rw [fieldData, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getElem_range]
  unfold fdField fdAt
  rw [hat]
  refine ⟨field_valid I hI hi, ?_⟩
  intro hirr
  have : Fact (Irreducible (coordField I.p (iPoly I i)).toPoly) := hirr
  exact ⟨natRep I hI hi, basicOK_nat I hI hi, basicOK_dual I hI hi, isBasicRep_nat I hI hi⟩

end GroupIso.W4Cogen
