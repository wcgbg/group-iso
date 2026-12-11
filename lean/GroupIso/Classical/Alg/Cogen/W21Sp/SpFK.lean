import GroupIso.Classical.Alg.Cogen.W21Sp.SpElem
import Mathlib.RingTheory.Trace.Basic

/-!
# The square of a symplectic factor: maps from the dual of `A_ρ` to `T/Kω` and `T/A`

A helper for `W21CogenSp.envCover0_spSquare` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:binary-images`, `family:representation-reduction`),
namespace `GroupIso.W21CogenSp`. For the square component of a symplectic factor (`SpSq`, `p = 2`),
`𝒜₀ = {b ∈ End_C(T) : b ω = 0}` lies in `A_ρ` (`liftS`). For `w ∈ D(A_ρ)` the `L`-linear functional
`fK w` on `𝒜₀` with `Tr(λ · fK w (b)) = w(lift(λ b))` ("its `F_2`-dual is identified with the same
defining-field injective by the field-trace pairing", `family:binary-images`) is compatible with the
actions (`fK_equivariant`), so the maps `piH`, `piW` of `SpDual.lean` give maps from `D(A_ρ)` to `T`,
equivariant modulo the scalar line `Kω` (`piHF`, the model `I_H = T/Kω`) and modulo the alternating
matrices `A` (`piWF`, the model `I_W = T/A`) of `family:sp-injectives`.

* `fK`, `trace_fK`, `fK_equivariant`;
* `piHF`, `piHF_equivariant`, `piWF`, `piWF_equivariant`;
* `lift_zero_of_piF`: if all `piHF w` lie in `Kω` and all `piWF w` in `A`, then `w` vanishes on the
  lift of `𝒜₀` (`b0Dual_jointKer`);
* `piHF_fixed`, `piWF_fixed`: the maps vanish on the fixed vectors of `D(A_ρ)`.

All proved; the cited inputs are those of `SpElem.lean`.
-/

namespace GroupIso.W21CogenSp

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL GroupIso.Classical.P6bC2Sq

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {L : Type} [Field L] [Fintype L]
  [CharP L I.p] [Algebra (ZMod I.p) L]

local notation "𝒥" => sqJ I a false 0 0

variable (hp : I.p = 2) (S : SpSq I a L)

theorem algebraMap_smul_b0 (r : ZMod I.p) (c : L) (b : spB0 S.B) :
    (r • c) • b = cL (p := I.p) (L := L) r • (c • b) := by
  rw [Algebra.smul_def, ← cL_eq_algebraMap, mul_smul]

/-- `λ ↦ w(lift(λ b))`. -/
noncomputable def phiS (w : DualA 𝒥) (b : spB0 S.B) : Module.Dual (ZMod I.p) L where
  toFun c := w.toDual (liftS hp S (c • b))
  map_add' c c' := by rw [add_smul, liftS_add, map_add]
  map_smul' r c := by
    rw [algebraMap_smul_b0, liftS_smulF, map_smul]
    rfl

theorem phiS_add_b (w : DualA 𝒥) (b b' : spB0 S.B) :
    phiS hp S w (b + b') = phiS hp S w b + phiS hp S w b' :=
  LinearMap.ext fun c => by
    simp only [phiS, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, smul_add, liftS_add,
      map_add]

theorem phiS_smul_b (w : DualA 𝒥) (c : L) (b : spB0 S.B) (y : L) :
    phiS hp S w (c • b) y = phiS hp S w b (y * c) := by
  simp only [phiS, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]

/-- **The defining-field functional of `w ∈ D(A_ρ)`** on `𝒜₀`. -/
noncomputable def fK (w : DualA 𝒥) : Module.Dual L (spB0 S.B) where
  toFun b := sharp (phiS hp S w b)
  map_add' b b' := by rw [phiS_add_b, sharp_add]
  map_smul' c b := by
    refine sharp_eq fun y => ?_
    rw [phiS_smul_b, ← trace_sharp_mul (phiS hp S w b) (y * c), RingHom.id_apply, smul_eq_mul]
    ring_nf

theorem fK_apply (w : DualA 𝒥) (b : spB0 S.B) : fK hp S w b = sharp (phiS hp S w b) := rfl

/-- `Tr(fK w (b)) = w(lift b)`. -/
theorem trace_fK (w : DualA 𝒥) (b : spB0 S.B) :
    Algebra.trace (ZMod I.p) L (fK hp S w b) = w.toDual (liftS hp S b) := by
  have := trace_sharp_mul (phiS hp S w b) 1
  rw [mul_one] at this
  rw [fK_apply, this]
  simp [phiS]

theorem fK_add (w w' : DualA 𝒥) : fK hp S (w + w') = fK hp S w + fK hp S w' := by
  refine LinearMap.ext fun b => ?_
  rw [LinearMap.add_apply, fK_apply, fK_apply, fK_apply, ← sharp_add]
  congr 1

theorem fK_zero : fK hp S (0 : DualA 𝒥) = 0 := by
  refine LinearMap.ext fun b => ?_
  rw [LinearMap.zero_apply, fK_apply]
  have : phiS hp S 0 b = 0 := LinearMap.ext fun c => DualReg.zero_apply _
  rw [this, sharp_zero]

/-- **`fK` is equivariant**: `fK (g w) (b) = fK w (b ∘ g|_T)`. -/
theorem fK_equivariant (g : (𝒥).grp) (w : DualA 𝒥) (b : spB0 S.B) :
    fK hp S (σA 𝒥 g w) b = fK hp S w (mulS hp S b (MonoidAlgebra.of _ _ g)) := by
  rw [fK_apply, fK_apply]
  congr 1
  refine LinearMap.ext fun c => ?_
  simp only [phiS, LinearMap.coe_mk, AddHom.coe_mk, σA_apply, DualReg.smul_apply]
  rw [← elemOf_of, liftS_mul_elemOf, mulS_smul]

/-- If `fK w = 0` then `w` vanishes on the lift of `𝒜₀`. -/
theorem lift_zero_of_fK {w : DualA 𝒥} (h : fK hp S w = 0) (b : spB0 S.B) :
    w.toDual (liftS hp S b) = 0 := by
  rw [← trace_fK, h, LinearMap.zero_apply, map_zero]

/-- A fixed vector `w` has `fK w = 0`. -/
theorem fK_fixed {w : DualA 𝒥} (hw : ∀ g, σA 𝒥 g w = w) : fK hp S w = 0 := by
  refine LinearMap.ext fun b => ?_
  rw [LinearMap.zero_apply, fK_apply]
  have : phiS hp S w b = 0 := LinearMap.ext fun c => fixed_lift_zero hp S hw (c • b)
  rw [this, sharp_zero]

/-! ### The maps to `T/Kω` and `T/A` -/

omit [Algebra (ZMod I.p) L] in
theorem exists_lamS : ∃ lam : Module.Dual L (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L),
    lam (omegaMat S.B) = 1 :=
  @exists_lam L _ S.m S.B S.hB (by have := S.hm; omega)

/-- A functional with `λ(ω) = 1`. -/
noncomputable def lamS : Module.Dual L (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) :=
  Classical.choose (exists_lamS S)

omit [Algebra (ZMod I.p) L] in
theorem lamS_omega : lamS S (omegaMat S.B) = 1 := Classical.choose_spec (exists_lamS S)

/-- `f ↦ piH M f` (into `T`, a representative of `T/Kω`), for `ℓ(x M) = 0`. -/
noncomputable def piHS {M : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L}
    (hM : ellMat S.B (sqX M) = 0) (f : Module.Dual L (spB0 S.B)) :
    Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L :=
  @piH L _ (charP_two_of hp) S.m S.B S.hB (lamS S) (lamS_omega S) M hM f

/-- `f ↦ piW S' f` (into `T`, a representative of `T/A`), for a symmetric `S'`. -/
noncomputable def piWS (S' : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) (hS' : S'ᵀ = S')
    (f : Module.Dual L (spB0 S.B)) : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L :=
  @piW L _ (charP_two_of hp) S.m S.B S.hB S' hS' f

omit [Algebra (ZMod I.p) L] in
theorem piHS_add {M : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L} (hM : ellMat S.B (sqX M) = 0)
    (u v : Module.Dual L (spB0 S.B)) : piHS hp S hM (u + v) = piHS hp S hM u + piHS hp S hM v := by
  ext i j
  simp [piHS, piH]

omit [Algebra (ZMod I.p) L] in
theorem piHS_zero {M : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L} (hM : ellMat S.B (sqX M) = 0) :
    piHS hp S hM 0 = 0 := by
  ext i j
  simp [piHS, piH]

omit [Algebra (ZMod I.p) L] in
theorem piWS_add (S' : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) (hS' : S'ᵀ = S')
    (u v : Module.Dual L (spB0 S.B)) : piWS hp S S' hS' (u + v) = piWS hp S S' hS' u + piWS hp S S' hS' v := by
  ext i j
  simp only [piWS, piW, Matrix.of_apply, Matrix.add_apply, LinearMap.add_apply]
  split_ifs <;> simp

omit [Algebra (ZMod I.p) L] in
theorem piWS_zero (S' : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) (hS' : S'ᵀ = S') :
    piWS hp S S' hS' 0 = 0 := by
  ext i j
  simp only [piWS, piW, Matrix.of_apply, LinearMap.zero_apply, Matrix.zero_apply]
  split_ifs <;> rfl

/-- `w ↦ piH M (fK w)`. -/
noncomputable def piHF {M : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L}
    (hM : ellMat S.B (sqX M) = 0) : DualA 𝒥 →+ Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L where
  toFun w := piHS hp S hM (fK hp S w)
  map_zero' := by rw [fK_zero, piHS_zero]
  map_add' w w' := by rw [fK_add, piHS_add]

/-- `w ↦ piW S' (fK w)`. -/
noncomputable def piWF (S' : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) (hS' : S'ᵀ = S') :
    DualA 𝒥 →+ Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L where
  toFun w := piWS hp S S' hS' (fK hp S w)
  map_zero' := by rw [fK_zero, piWS_zero]
  map_add' w w' := by rw [fK_add, piWS_add]

omit [Algebra (ZMod I.p) L] in
theorem actTL_of_omega (g : (𝒥).grp) :
    actTL S.ρ false 0 (MonoidAlgebra.of _ _ g) (omegaMat S.B) ∈ L ∙ omegaMat S.B := by
  rw [actTL_apply, actT0_omega]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **`piHF` is equivariant modulo `Kω`.** -/
theorem piHF_equivariant {M : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L}
    (hM : ellMat S.B (sqX M) = 0) (g : (𝒥).grp) (w : DualA 𝒥) :
    piHF hp S hM (σA 𝒥 g w) - actT S.ρ false 0 (MonoidAlgebra.of _ _ g) (piHF hp S hM w) ∈
      L ∙ omegaMat S.B := by
  change piHS hp S hM (fK hp S (σA 𝒥 g w)) -
    actTL S.ρ false 0 (MonoidAlgebra.of _ _ g) (piHS hp S hM (fK hp S w)) ∈ _
  exact @piH_equivariant L _ (charP_two_of hp) S.m S.B S.hB (lamS S) (lamS_omega S) M hM
    _ _ _ (actTL_mem_spComm hp S _) (actTL_of_omega S g) fun b hb => by
      rw [fK_equivariant]
      rfl

/-- **`piWF` is equivariant modulo `A`.** -/
theorem piWF_equivariant (S' : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) (hS' : S'ᵀ = S')
    (g : (𝒥).grp) (w : DualA 𝒥) :
    piWF hp S S' hS' (σA 𝒥 g w) -
        actT S.ρ false 0 (MonoidAlgebra.of _ _ g) (piWF hp S S' hS' w) ∈
      (altSub : Submodule L (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)) := by
  change piWS hp S S' hS' (fK hp S (σA 𝒥 g w)) -
    actTL S.ρ false 0 (MonoidAlgebra.of _ _ g) (piWS hp S S' hS' (fK hp S w)) ∈ _
  exact @piW_equivariant L _ (charP_two_of hp) S.m S.B S.hB S' hS' _ _ _
    (actTL_mem_spComm hp S _) (actTL_of_omega S g) fun b hb => by
      rw [fK_equivariant]
      rfl

/-- **The common kernel**: if every `piHF w` lies in `Kω` and every `piWF w` in `A`, then `w`
vanishes on the lift of `𝒜₀`. -/
theorem lift_zero_of_piF {w : DualA 𝒥}
    (hH : ∀ (M : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) (hM : ellMat S.B (sqX M) = 0),
      piHF hp S hM w ∈ L ∙ omegaMat S.B)
    (hW : ∀ (S' : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) (hS' : S'ᵀ = S'),
      piWF hp S S' hS' w ∈ (altSub : Submodule L (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)))
    (b : spB0 S.B) : w.toDual (liftS hp S b) = 0 :=
  lift_zero_of_fK hp S (@b0Dual_jointKer L _ (charP_two_of hp) S.m S.B S.hB (lamS S)
    (lamS_omega S) (by have := S.hm; omega) (fK hp S w) hH hW) b

theorem piHF_fixed {M : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L} (hM : ellMat S.B (sqX M) = 0)
    {w : DualA 𝒥} (hw : ∀ g, σA 𝒥 g w = w) : piHF hp S hM w = 0 := by
  change piHS hp S hM (fK hp S w) = 0
  rw [fK_fixed hp S hw, piHS_zero]

theorem piWF_fixed (S' : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) (hS' : S'ᵀ = S')
    {w : DualA 𝒥} (hw : ∀ g, σA 𝒥 g w = w) : piWF hp S S' hS' w = 0 := by
  change piWS hp S S' hS' (fK hp S w) = 0
  rw [fK_fixed hp S hw, piWS_zero]

end GroupIso.W21CogenSp
