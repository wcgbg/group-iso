import GroupIso.ThreeTensor.Alg3.W5Cubic.TraceDual
import GroupIso.ThreeTensor.Alg3.W5Cubic.SlotBase
import GroupIso.ThreeTensor.Alg3.W5Cubic.Coord
import GroupIso.Cited.Structural.SteinbergCubicMixed

/-!
# Contragredient matrix representations and the prime-field dual of a natural module

Helpers for the degree-two modules of "The restriction of `c` to `R`" in the proof of
`tensor:affine-normalization` (`tensor:restriction-c-r`: "each of its composition factors occurs in
a tensor product of at most two such natural modules, including their duals and twists").

* `dualMat M`: the contragredient `g ↦ (M g⁻¹)ᵀ` of a matrix representation.
* `slotM M b`: the representation `M` (`b = false`) or its contragredient (`b = true`) on `F^n`.
* `isNatFp_slot`: if `F_p^n` is, through an additive isomorphism, the natural (`b = false`) or
  dual (`b = true`) module of a factor `G_j` of the cover of a valid explicit central product,
  then its prime-field contragredient is the dual (resp. natural) module of `G_j`, through the
  trace pairing (`W5Cubic.exists_trace_dual`).
-/

namespace GroupIso.W19KerR

open Matrix GroupIso.Deg2

section Mat

variable {F G : Type} [Field F] [Group G] {n : ℕ}

/-- **The contragredient** `g ↦ (M g⁻¹)ᵀ` of a matrix representation. -/
def dualMat (M : G →* Matrix (Fin n) (Fin n) F) : G →* Matrix (Fin n) (Fin n) F where
  toFun g := (M g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by simp [_root_.mul_inv_rev, Matrix.transpose_mul]

theorem dualMat_apply (M : G →* Matrix (Fin n) (Fin n) F) (g : G) :
    dualMat M g = (M g⁻¹)ᵀ := rfl

/-- The representation `M` (`b = false`) or its contragredient (`b = true`). -/
noncomputable def slotM (M : G →* Matrix (Fin n) (Fin n) F) (b : Bool) :
    Representation F G (Fin n → F) :=
  GroupIso.W5Cubic.mRep (if b then dualMat M else M)

theorem slotM_apply (M : G →* Matrix (Fin n) (Fin n) F) (b : Bool) (g : G) (v : Fin n → F) :
    slotM M b g v = (if b then dualMat M else M) g *ᵥ v := rfl

/-- Two matrix representations agreeing at `g` and `x` agree at `g⁻¹` and `x⁻¹`. -/
theorem mat_inv_eq {G' : Type} [Group G'] (M : G →* Matrix (Fin n) (Fin n) F)
    (M' : G' →* Matrix (Fin n) (Fin n) F) {g : G} {x : G'} (h : M g = M' x) :
    M g⁻¹ = M' x⁻¹ := by
  have h1 : M g⁻¹ * M g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : M' x * M' x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  calc M g⁻¹ = M g⁻¹ * (M' x * M' x⁻¹) := by rw [h2, mul_one]
    _ = (M g⁻¹ * M g) * M' x⁻¹ := by rw [h, mul_assoc]
    _ = M' x⁻¹ := by rw [h1, one_mul]

/-- Related elements act in the same way on the slot modules. -/
theorem slotM_eq_of {G' : Type} [Group G'] (M : G →* Matrix (Fin n) (Fin n) F)
    (M' : G' →* Matrix (Fin n) (Fin n) F) {g : G} {x : G'} (h : M g = M' x) (b : Bool) :
    slotM M b g = slotM M' b x := by
  refine LinearMap.ext fun v => ?_
  cases b
  · simp [slotM_apply, h]
  · simp [slotM_apply, dualMat_apply, mat_inv_eq M M' h]

end Mat

section Cover

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres}

theorem natMatC_inv_transpose (j : cp.ι) (b : Bool) (x : cp.Cover) :
    (Cited.natMatC cp j b x⁻¹)ᵀ = Cited.natMatC cp j (!b) x := by
  cases b
  · simp [Cited.natMatC]
  · simp [Cited.natMatC]

/-- **The slot modules of a natural module are natural or dual modules over `F_p`**: if `M` on
`F_p^n` is, through `e`, the natural (`b = false`) or dual (`b = true`) module of the factor
`G_j`, then `slotM M d` is the module of `G_j` with bit `b` (for `d = false`) or `!b` (for
`d = true`, through the trace pairing, `W5Cubic.exists_trace_dual`). -/
theorem isNatFp_slot (hcp : cp.Valid p) {n : ℕ} {j : cp.ι} {b : Bool}
    (M : cp.Cover →* Matrix (Fin n) (Fin n) (ZMod p))
    (e : (Fin n → ZMod p) ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K))
    (he : ∀ x v, e (M x *ᵥ v) = Alg.natActD cp j b x *ᵥ e v) (d : Bool) :
    Cited.IsNatFp cp j (if d then !b else b) (slotM M d) := by
  cases d
  · exact ⟨e, fun x v => he x v⟩
  · obtain ⟨hFv, -⟩ := hcp.factors _ (List.getElem_mem j.2)
    have : Fact (cp.factors[j]).field.p.Prime := ⟨hFv.field.prime⟩
    have : Fact (Irreducible (cp.factors[j]).field.toPoly) := ⟨hFv.field.irreducible⟩
    obtain ⟨hfin, hchar⟩ := GroupIso.W5Cubic.factor_field cp hcp j
    let _ : Fintype (cp.factors[j]).K := Fintype.ofFinite _
    obtain ⟨e', he'⟩ := GroupIso.W5Cubic.exists_trace_dual (p := p) e
    refine ⟨e', fun x w => ?_⟩
    have h := he' (M x⁻¹) (Alg.natActD cp j b x⁻¹) (fun v => he x⁻¹ v) w
    simp only [slotM_apply, ite_true, dualMat_apply]
    rw [h]
    exact congrArg (· *ᵥ e' w) (natMatC_inv_transpose j b x)

end Cover

end GroupIso.W19KerR
