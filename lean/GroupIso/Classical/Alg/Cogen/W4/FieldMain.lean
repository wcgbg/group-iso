import GroupIso.Classical.Alg.Cogen.W4.FieldSpec
import GroupIso.Classical.Alg.Cogen.W4.FieldPolyTime

/-!
# The field data of the factors of `family:representation-reduction`

`fieldData_alg`: in polynomial time, compute for every factor of a valid instance its defining
field, natural coordinates and dual coordinates (`FieldDataOK`). This is the computation of "the
field data of the classical factors from the input matrices" that Step 1 of the proof
(`family:representation-reduction`) uses, the input fields of the paper ("All constructions use the input
fields", `family:representation-reduction`), recovered from the `F_p`-matrices of `ReprRedInst` as in
`thm:large-component` (`matrix:local-structural-input-its-construction`).
-/

namespace GroupIso.W4Cogen

open Turing.MultiTapeTM GroupIso.Classical

/-- **The field data of the factors** (`matrix:local-structural-input-its-construction`, used at `family:representation-reduction` and `family:representation-reduction`):
for every factor `i` of a valid instance, the defining field `L_i ≅ K_i` as a presented field, the
natural coordinates `E_i` and the dual coordinates `E_i^*`, with a representation `ρ_i` of `D`
over `L_i` in which the factor is a basic module for every classical witness (`FieldDataOK`).
The algorithm is `fieldData`: the commutant of the listed matrices by linear equations, a
primitive element found by enumeration (`p^{d_i} ≤ budget` candidates), its minimal polynomial, a
greedy basis, and the dual basis for the trace form. -/
theorem fieldData_alg :
    ∃ fda : ReprRedInst → FieldData,
      ComputableInPolyTime fda ReprRedInst.enc encFD ∧
        ∀ I : ReprRedInst, ∀ hI : I.Valid, haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          FieldDataOK I (fda I) :=
  ⟨fieldData, fieldData_polyTime, fun I hI => by
    have := Fact.mk hI.prime
    exact fieldData_ok I hI⟩

end GroupIso.W4Cogen
