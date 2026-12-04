import GroupIso.ThreeTensor.F1Tens.CanonPoly

/-!
# `tensor:g7-canonical-boundary`: the computation over every finite field

`tensor:g7-canonical-boundary`, running time proved at `tensor:g7-canonical-boundary`. `GroupIso.ThreeTensor.tensor_g7_canonical_boundary` (`ThreeTensor/ZeroBlock.lean`)
states the bound, the uniqueness and the covariance over every finite field. This file adds the
computation over `F_q` (`FieldPres`): `tensor_g7_canonical_boundary_alg`, and the combined
statement `tensor_g7_canonical_boundary_full`.
-/

namespace GroupIso.ThreeTensor

open Turing.MultiTapeTM GroupIso Module
open F1Tens (BoundaryInst canonAlg canonAlg_spec canonAlg_polyTime)

/-- **`tensor:g7-canonical-boundary`, the computation** (`tensor:g7-canonical-boundary`, proof of `tensor:g7-canonical-boundary`). Over every finite field `F_q`, given `m × n` matrices spanning
`𝓑 ≤ Hom(F_q^n, F_q^m)`, the canonical pair `(U, 𝓑(U))` (`U` the smallest minimizer of
`codim U + dim 𝓑(U)`) is computable deterministically in time polynomial in the input length and
a unary budget `≥ q`, i.e. in `q^{O(1)} poly(dim V, dim W, dim 𝓑, log q)` time (the budget
convention of `conventions.md` for a `q^{O(1)}` factor). One call of the cited
maximum-deficiency algorithm [IQS18, Theorem 1.5 and Corollary 1.7(2)]
(`Cited.iqs18_maxDeficiency`), on the amplified space with `k = 1 + dim V` copies padded to
square size, as in the manuscript. -/
theorem tensor_g7_canonical_boundary_alg :
    ∃ alg : BoundaryInst → List FVec × List FVec,
      ComputableInPolyTime alg BoundaryInst.enc BoundaryInst.encOut ∧
        ∀ I : BoundaryInst, I.Valid → I.Spec (alg I) := by
  obtain ⟨iqs, hpoly, hspec⟩ := Cited.iqs18_maxDeficiency
  exact ⟨canonAlg iqs, canonAlg_polyTime hpoly, fun I hI => canonAlg_spec hspec I hI⟩

/-- **`tensor:g7-canonical-boundary`, full statement** (`tensor:g7-canonical-boundary`). Over every finite
field `F_q` (no lower bound on `q`), there is a polynomial-time algorithm (with a unary budget
`≥ q`: time `q^{O(1)} poly(dim V, dim W, dim 𝓑, log q)`) which, from matrices spanning
`𝓑 ≤ Hom(F_q^n, F_q^m)`, outputs spanning lists of the uniquely specified pair `(U, 𝓑(U))`: `U`
is the smallest minimizer of `codim U + dim 𝓑(U)`, unique with this property, and if every matrix
in `𝓑` has rank at most `R`, then `codim U + dim 𝓑(U) ≤ 4R`. The covariance of the pair under
invertible changes of domain and codomain is the last clause of
`tensor_g7_canonical_boundary`. -/
theorem tensor_g7_canonical_boundary_full :
    ∃ alg : BoundaryInst → List FVec × List FVec,
      ComputableInPolyTime alg BoundaryInst.enc BoundaryInst.encOut ∧
        ∀ I : BoundaryInst, I.Valid → ∀ [Fact I.field.p.Prime] [Fact (Irreducible I.field.toPoly)]
          [Fintype I.field.K] (R : ℕ),
          (∀ B ∈ I.space, finrank I.field.K (LinearMap.range B) ≤ R) →
          IsSmallestMin I.space (spanVecs I.field.dec I.n (alg I).1) ∧
          bnum I.space (spanVecs I.field.dec I.n (alg I).1) ≤ 4 * R ∧
          (∀ U', IsSmallestMin I.space U' → U' = spanVecs I.field.dec I.n (alg I).1) ∧
          spanVecs I.field.dec I.m (alg I).2 = img I.space (spanVecs I.field.dec I.n (alg I).1) := by
  obtain ⟨alg, hpoly, hspec⟩ := tensor_g7_canonical_boundary_alg
  refine ⟨alg, hpoly, fun I hI _ _ _ R hR => ?_⟩
  obtain ⟨hmin, himg⟩ := hspec I hI
  obtain ⟨U, hU, hbound, huniq, -⟩ := tensor_g7_canonical_boundary.{0, 0, 0, 0, 0} I.space R hR
  have hEq : spanVecs I.field.dec I.n (alg I).1 = U := huniq _ hmin
  refine ⟨hmin, hEq ▸ hbound, fun U' hU' => ?_, himg⟩
  rw [hEq]
  exact huniq U' hU'

end GroupIso.ThreeTensor
