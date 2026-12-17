import GroupIso.MTC.Leaves.W8.GenAlgSpec
import GroupIso.MTC.Leaves.W8.GenPolyTime

/-!
# Generators of the isometry groups of the normal forms

For `GroupIso.W8MTC.form_isom` (`lem:semisimple-quotient`): `normal_gens` lists generators of the
isometry group `{g : g^{σt} N g = N}` of the normal form `N = nfMat σ B` (`FormInst.lean`): the
symplectic group of `hypMat r`, the unitary group of `I_r` (`σ ≠ 1`) and the orthogonal group of
`I_r` (`σ = 1`, nonalternating). Proved, from the algorithm `ngAlg` (`GenAlg.lean`,
`GenAlgSpec.lean`, `GenPolyTime.lean`) and the cited unit generators of `struct:algebra`
(`GroupIso.Cited.ron90_unitGenerators`, cited at `lem:semisimple-quotient`):

* `GenBlock.lean`, `GenStep.lean`: one hyperbolic plane `⟨e, f⟩ ⊥ W`; the stabilizer of `e`
  (`lem:semisimple-quotient`), the generation of the `u_{z,t}` (`lem:semisimple-quotient`), the transitivity on
  isotropic lines (`lem:semisimple-quotient`), and the even nonalternating symmetric case through
  `v_0 = e` (`lem:semisimple-quotient`);
* `GenFin.lean`, `GenInd.lean`: the induction on hyperbolic planes in coordinates, for the form
  `hypT r` (hyperbolic planes, plus a line of norm `1` for odd `r`; `lem:semisimple-quotient` for odd `r` with `σ = 1`) and the form `hypE r` (`lem:semisimple-quotient`);
* `GenList.lean`, `GenKGens.lean`, `GenAlg.lean`: the lists, the generators of `K^×`, and the
  change of basis to `nfMat σ B` by `form_normal` (`lem:semisimple-quotient`).
-/

namespace GroupIso.W8MTC

open Turing.MultiTapeTM

/-- **Generators of the isometry group of the normal form** (`lem:semisimple-quotient`). For a valid
instance `x` and the normal form `N = nfMat σ B` of its first form (`hypMat r` when `B` is
alternating, `I_r` otherwise), one can in polynomial time list invertible matrices generating the
isometry group `{g : g^{σt} N g = N}`.

Proof (`ngAlg`): the symplectic group of `hypMat r` and the unitary group of a Hermitian form by
induction on hyperbolic planes, with the swap, the scalings by generators of `K^×` from
`struct:algebra` (`GroupIso.Cited.ron90_unitGenerators`, cited at `lem:semisimple-quotient`), the maps
`u_{z,t}`, the transitivity on isotropic lines and the stabilizer of a line, and `t/σ(t)` on a
Hermitian line (`lem:semisimple-quotient`); the orthogonal group in characteristic two through the
vector `v_0` fixed by every isometry: `Sp(v_0^⊥)` for odd `r`, and the maps fixing `v_0` and
moving `v_1` for even `r` (`lem:semisimple-quotient`). The generators are listed for a convenient form
`N'` congruent to `N` (`hypT r` or `hypE r`) and conjugated back by the change of basis of
`form_normal` (`lem:semisimple-quotient`). -/
theorem normal_gens : ∃ alg : HermInst → List FMat,
    ComputableInPolyTime alg HermInst.enc (encList QTMTInst.encFMat) ∧
      ∀ x : HermInst, x.Valid → ∀ σ, x.SigOK σ →
        ∃ gs : List (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ,
          List.Forall₂
            (fun (A : FMat) (g : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ) => x.dM A = g) (alg x) gs ∧
          (∀ g ∈ gs, conjT σ (g : Matrix _ _ _) * nfMat σ (x.dM x.B) * (g : Matrix _ _ _) =
            nfMat σ (x.dM x.B)) ∧
          ∀ g : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ,
            conjT σ (g : Matrix _ _ _) * nfMat σ (x.dM x.B) * (g : Matrix _ _ _) =
              nfMat σ (x.dM x.B) → g ∈ Subgroup.closure {v | v ∈ gs} := by
  obtain ⟨ronU, hronP, hronS⟩ := Cited.ron90_unitGenerators
  exact ⟨ngAlg ronU, ngAlg_polyTime hronP, fun x hx σ hσ => ngAlg_spec hronS x hx σ hσ⟩

end GroupIso.W8MTC
