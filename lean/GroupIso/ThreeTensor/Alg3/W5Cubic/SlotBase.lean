import GroupIso.Deg2.Alg.State
import GroupIso.Algo.FqLinAlg.Spec
import Mathlib.Algebra.CharP.Algebra

/-!
# The natural action of the cover of an explicit central product

Basic facts used by `cubic:detection` and by the prime-field form of
`tensor:cubic-cohomology` (`FpStep.lean`): the natural or dual action
`Alg.natActD` of the cover `∏ G_i` of an explicit central product
(`def:explicit-classical-central-product`) is a homomorphism (`natActD_mul`,
`natActD_one`), the dual action is the inverse transpose (`natActD_not`), and the fields of the
factors of a valid central product in characteristic `p` are finite of characteristic `p`
(`factor_field`). Moved unchanged from `Slot.lean`, which imports the head instances of
`cubic:detection` and hence the 3-tensor algorithm. Not a numbered environment; all proved.
-/

namespace GroupIso.W5Cubic

open Matrix GroupIso GroupIso.Deg2

/-! ### The natural action of the cover -/

section NatAct

variable (cp : CentralProductPres) (j : cp.ι)

theorem natActD_mul (d : Bool) (x x' : cp.Cover) :
    Alg.natActD cp j d (x * x') = Alg.natActD cp j d x * Alg.natActD cp j d x' := by
  cases d <;> simp [Alg.natActD, Matrix.transpose_mul]

theorem natActD_one (d : Bool) : Alg.natActD cp j d 1 = 1 := by
  cases d <;> simp [Alg.natActD]

theorem natActD_not (d : Bool) (x : cp.Cover) :
    Alg.natActD cp j (!d) x = (Alg.natActD cp j d x⁻¹)ᵀ := by
  cases d <;> simp [Alg.natActD]

end NatAct

theorem mat_ext {R : Type} [CommRing R] {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext h)

/-- The finite field of a factor of a valid central product: finite, of characteristic `p`. -/
theorem factor_field (cp : CentralProductPres) {p : ℕ} (hcp : cp.Valid p) (j : cp.ι) :
    Finite (cp.factors[j]).K ∧ CharP (cp.factors[j]).K p := by
  have hF : cp.factors[j] ∈ cp.factors := List.getElem_mem _
  obtain ⟨hFv, hFp⟩ := hcp.factors _ hF
  have : Fact (cp.factors[j]).field.p.Prime := ⟨hFv.field.prime⟩
  have : Fact (Irreducible (cp.factors[j]).field.toPoly) := ⟨hFv.field.irreducible⟩
  have : Module.Finite (ZMod (cp.factors[j]).field.p) (cp.factors[j]).K :=
    Module.Finite.of_basis (FqLA.powBasis hFv.field)
  refine ⟨Module.finite_of_finite (ZMod (cp.factors[j]).field.p), ?_⟩
  have : CharP (cp.factors[j]).K (cp.factors[j]).field.p :=
    charP_of_injective_algebraMap (algebraMap (ZMod (cp.factors[j]).field.p)
      (cp.factors[j]).K).injective _
  subst hFp
  exact this

end GroupIso.W5Cubic
