import GroupIso.Classical.Alg.Defs
import GroupIso.Classical.Alg.CharactersPolyTime
import GroupIso.Classical.Alg.ShiftsPolyTime
import GroupIso.Classical.Alg.ReprRedMain

/-!
# Algorithmic statements of §6

The instance and answer types, with their specifications, are in `Classical/Alg/Defs.lean`.

* **`family:representation-reduction`** (proof of `family:representation-reduction`):
  `family_representation_reduction`, with the instance type `ReprRedInst` and the answer type
  `ReprRedOut`. `Classical/Alg/ReprRedMain.lean` combines `Alg.reprRed_cogenerator_alg`,
  which supplies the odd and characteristic-two target models using `ReprRedCogen.lean`, and
  `Alg.reprRed_embed_alg`, which computes the embedding by linear algebra.
* **`family:scalar-shifts`**, algorithmic part (`family:scalar-shifts`): `family_scalar_shifts_alg`
  (`ShiftInst`).
* **`family:classical-characters`**, algorithmic part (`family:classical-characters`):
  `family_classical_characters_alg` (`CharInst`).

The computations "by linear algebra" in `family:cogenerator` and `tensor:insertion-support` (iii)
are steps of `family_representation_reduction` (and of the §8 algorithms that cite them).
-/

namespace GroupIso.Classical

open Matrix Turing.MultiTapeTM

/-- **`family:representation-reduction`**, the constructive reduction of
degree-two subquotients. For `D = ∏_i Cl(n_i, K_i)` a product of stable derived classical groups
in characteristic `p`, a degree-two tensor module `M` over the natural modules (viewed over
`F_p`), and invariant `P ≤ N ≤ M`, `Q = N/P`, an algorithm running in time `p^{O(d)} poly(ℓ)`
constructs `Q ↪ I → E` with `H^1(D, E) = 0`, `E = I` for odd `p` (an odd target model), `E` a
characteristic-two target model for `p = 2`, the target model in explicit coordinates with the
explicit isomorphism of `E` onto it (`ReprRedInst.ModelOK`), and an explicit degree-one
presentation of `ker π` (`ReprRedInst.Spec`). -/
theorem family_representation_reduction :
    ∃ alg : ReprRedInst → ReprRedOut,
      ComputableInPolyTime alg ReprRedInst.enc ReprRedOut.enc ∧
        ∀ I : ReprRedInst, ∀ hI : I.Valid, haveI : Fact I.p.Prime := ⟨hI.prime⟩; I.Spec (alg I) :=
  Alg.reprRed_of_steps

/-- **`family:scalar-shifts`**, algorithmic part (`family:scalar-shifts`): all tuples of scalar
shifts that occur can be found in `|K| poly(n, s, log |K|)` operations (polynomial in the
encoding with a unary budget `≥ |K|`). The bound `4^d` on joint choices for independent factors
is in `family_scalar_shifts`; the joint computation is the product of these. -/
theorem family_scalar_shifts_alg :
    ∃ alg : ShiftInst → List FVec,
      ComputableInPolyTime alg ShiftInst.enc ShiftInst.encOut ∧
        ∀ I : ShiftInst, ∀ hI : I.Valid,
          haveI : Fact I.field.p.Prime := ⟨hI.1.prime⟩
          haveI : Fact (Irreducible I.field.toPoly) := ⟨hI.1.irreducible⟩
          I.Spec (alg I) :=
  ⟨Alg.shiftAlg, Alg.shiftAlg_polyTime, fun I hI =>
    have := Fact.mk hI.1.prime
    have := Fact.mk hI.1.irreducible
    Alg.shiftAlg_spec I hI⟩

/-- **`family:classical-characters`**, algorithmic part (`family:classical-characters`): the characters
(determinant, spinor norm via the Wall form, Dickson parity) are computable in polynomial time
from the matrices. -/
theorem family_classical_characters_alg :
    ∃ alg : CharInst → FElt × Bool,
      ComputableInPolyTime alg CharInst.enc CharInst.encOut ∧
        ∀ I : CharInst, I.Valid → ∀ [Fact I.field.p.Prime] [Fact (Irreducible I.field.toPoly)]
          [CharP I.field.K I.field.p] [Fintype I.field.K], I.Spec (alg I) := by
  refine ⟨Alg.charAlg, Alg.charAlg_polyTime, fun I hI => ?_⟩
  intros
  exact Alg.charAlg_spec I hI

end GroupIso.Classical
