import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Algebra

/-!
# The field trace of a finite field (helper for `family:chain-injectives`)

`family:chain-injectives` (the trace denominator `P_*`). Over the prime field, the trace of a finite field
does not vanish identically (`trace_zmod_exists_ne`, separability) and is invariant under every
ring automorphism (`trace_zmod_ringEquiv`).

All proved.
-/

namespace GroupIso.Classical.P6bOddImg

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]

/-- The trace `Tr_{K/F_p}` of a finite field is not identically zero. -/
theorem trace_zmod_exists_ne : ∃ y : K, Algebra.trace (ZMod p) K y ≠ 0 := by
  by_contra h
  push Not at h
  exact Algebra.trace_ne_zero (ZMod p) K (LinearMap.ext fun y => h y)

omit [Fintype K] in
/-- The trace `Tr_{K/F_p}` is invariant under ring automorphisms. -/
theorem trace_zmod_ringEquiv (σ : K ≃+* K) (y : K) :
    Algebra.trace (ZMod p) K (σ y) = Algebra.trace (ZMod p) K y := by
  let e : K ≃ₐ[ZMod p] K := AlgEquiv.ofRingEquiv (f := σ) fun x => by
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
    simp [map_natCast]
  exact Algebra.trace_eq_of_algEquiv e y

end GroupIso.Classical.P6bOddImg
