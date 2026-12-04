import GroupIso.Deg2.Cl.Steps
import GroupIso.Deg2.Cl.OriginSpec
import GroupIso.Deg2.Cl2.Origin

/-!
# Step C2: the change of origin

`transport:two-reductions-before-solving-matrices`, `family:embedding-projection-construction` (Step C2 of the classical solver). The translation part
`g ↦ πι(c_g)` of the projected action is a cocycle of `D` with values in `E`, and
`H^1(D, E) = 0`, so the equations `πι(c_g) = (L^E_g - 1) b` on the generators have a solution
`b ∈ E`; it is found by solving one linear system over `F_p` (`originAlg`,
`Cl/OriginDefs.lean`, in polynomial time by `originAlg_polyTime`).
-/

namespace GroupIso.Deg2.Cl

open Turing.MultiTapeTM GroupIso.Classical Matrix

/-- **The linear system of the change of origin is solvable** (elementary: `transport:two-reductions-before-solving-matrices`, `family:embedding-projection-construction`). The map `h ↦ πι(c_h)` is a cocycle of `H` modulo the denominator of
`E` (through `κ : H → D`, by the equivariance of `ι` and `π`); it vanishes on the kernel of `κ`
modulo `P` (`Good`), so it is a cocycle of `D`; by `H^1(D, E) = 0` (`ReprRedInst.Spec`) it is
`d ↦ L^E_d b₀ - b₀` modulo the denominator, for some `b₀ = Σ_k β_k A_k` in the numerator; then
`β` and the coefficients of the differences `πι(c_j) - (L^E_{g_j} - 1) b₀` in the denominator
`span(B_l)` solve the system of `originAlg`.

Proved in `Cl2/Origin.lean` (`Cl2.origin_solvable'`). -/
theorem origin_solvable (J : QTMTInst) (o : ReprRedOut) (hG : Good J)
    (ho : haveI : Fact (toRR J).p.Prime := ⟨hG.rr.prime⟩; (toRR J).Spec o) :
    haveI : Fact J.field.p.Prime := ⟨hG.rr.prime⟩
    ∃ x : Fin ((colsA J o).length + (colsB J o).length) → ZMod J.field.p,
      decMat (decFp J.field.p) (J.gens.length * o.modE.dim)
          ((colsA J o).length + (colsB J o).length)
          (GroupIsoSec.CohomAlg3.repMat (J.gens.length * o.modE.dim)
            ((colsA J o).length + (colsB J o).length) (colsA J o ++ colsB J o)) *ᵥ x =
        decVec (decFp J.field.p) (J.gens.length * o.modE.dim)
          (rhsO J.field.p o.modE.dim o.modI.dim J.x.length J.gens.length o.pi o.iota J.c) := by
  have : Fact J.field.p.Prime := ⟨hG.rr.prime⟩
  exact Cl2.origin_solvable' hG ho

/-- **Correctness of the change of origin** (`transport:two-reductions-before-solving-matrices`, `family:embedding-projection-construction`): the system of
`originAlg` is solvable (`origin_solvable`), and every solution gives a change of origin
(`originOK_of_solve`). -/
theorem originAlg_spec (J : QTMTInst) (o : ReprRedOut) (hG : Good J)
    (ho : haveI : Fact (toRR J).p.Prime := ⟨hG.rr.prime⟩; (toRR J).Spec o) :
    OriginOK J o (originAlg (J, o)) := by
  have : Fact J.field.p.Prime := ⟨hG.rr.prime⟩
  have hxl : J.x.length = J.D := (hG.valid.2.2.vecs_wf J.x (by simp)).1
  rcases hs : FpLA.solve J.field.p (J.gens.length * o.modE.dim)
      ((colsA J o).length + (colsB J o).length)
      (GroupIsoSec.CohomAlg3.repMat (J.gens.length * o.modE.dim)
        ((colsA J o).length + (colsB J o).length) (colsA J o ++ colsB J o))
      (rhsO J.field.p o.modE.dim o.modI.dim J.x.length J.gens.length o.pi o.iota J.c) with _ | x
  · exact absurd (origin_solvable J o hG ho) ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
  · exact originOK_of_solve J o hxl hs

/-- **Step C2: the change of origin** (`transport:two-reductions-before-solving-matrices`, `family:embedding-projection-construction`). Solve the generator
equations `πι(c_g) = (L^E_g - 1) b` modulo the denominator of `E`, for `b` in the numerator of
`E`; a solution exists because `H^1(D, E) = 0` and the cocycle vanishes on the kernel of
`H → D`. -/
theorem cl_origin : ∃ og : QTMTInst × ReprRedOut → FVec,
    ComputableInPolyTime og encJO QTMTInst.encFVec ∧
      ∀ (J : QTMTInst) (o : ReprRedOut) (hG : Good J),
        (haveI : Fact (toRR J).p.Prime := ⟨hG.rr.prime⟩; (toRR J).Spec o) →
        OriginOK J o (og (J, o)) :=
  ⟨originAlg, originAlg_polyTime, fun J o hG ho => originAlg_spec J o hG ho⟩

end GroupIso.Deg2.Cl
