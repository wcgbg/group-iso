import GroupIso.Classical.OddCharBase
import GroupIso.Classical.OddWhole.UGen.Gen

/-!
# `family:unitary-coordinate-generators` (proof of `family:unitary-coordinate-generators`). Split verbatim from `GroupIso/Classical/OddChar.lean` (2026-11-21, before the P6 wave); statements unchanged. `OddChar.lean` re-exports the whole development.

Proved (P6, 2026-11-21) in `GroupIso/Classical/OddWhole/UGen/`, without cited axioms: the
embedding of `3 × 3` matrices on three coordinates (`Embed.lean`), the moves on two and three
coordinates with the surjectivity of the norm (`Moves.lean`), and the induction (`Gen.lean`).
-/

namespace GroupIso.Classical

open Matrix

/-! ## `family:unitary-coordinate-generators` -/

/-- **`family:unitary-coordinate-generators`**. For a quadratic extension `K/K₀` of
finite fields (`σ` the involution, `K₀` its fixed field) and `n ≥ 3`, the subgroups `SU_3` on
coordinate triples in an orthonormal basis (Gram matrix `1`) generate `SU_n(K/K₀)`. The subgroup
on a triple `I` consists of the elements of `SU_n` that agree with the identity matrix outside the
`I × I` block.

The proof (`family:unitary-coordinate-generators`) reduces the support of a norm-one vector inside blocks of two or
three coordinates, using the surjectivity of the norm `K → K₀` and orthonormal completion of
finite-field Hermitian forms (`family:unitary-coordinate-generators` gives the argument since 2026-11-21; it previously
pointed to `linear:unitary-norm-construction`, which does not contain it). Proved
(`P6UGen.closure_gens_eq`): an induction on the coordinate set `S`, `|S| ≥ 3`, of the elements of
`SU_n` that agree with the identity outside `S × S`, with moves of determinant one on three
coordinates (`P6UGen.pair_move`, `P6UGen.triple_move`), whose orthonormal completions are written
out; so the paper's passage through `U_n` and the diagonal torus (`family:unitary-coordinate-generators`) is not
needed. -/
theorem family_unitary_coordinate_generators {K : Type} [Field K] [Fintype K] {n : ℕ}
    (hn : 3 ≤ n) (σ : K ≃+* K) (hσ : (ClForm.unitary σ (1 : Matrix (Fin n) (Fin n) K)).Valid) :
    Subgroup.closure (⋃ I : Finset (Fin n), ⋃ (_ : I.card = 3),
      {g : GL (Fin n) K | g ∈ suG σ 1 ∧ ∀ i j, (i ∉ I ∨ j ∉ I) →
        (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j}) = suG σ 1 :=
  P6UGen.closure_gens_eq hn σ hσ.1 hσ.2.1

end GroupIso.Classical
