import GroupIso.MTC.Leaves.W8.FormGlue
import GroupIso.MTC.Leaves.W8.FormNF
import GroupIso.MTC.Leaves.W8.FormGens

/-!
# Isometries of `σ`-Hermitian forms over `F_{2^k}`

For `GroupIso.W7MTC.starq_fixed` (`lem:semisimple-quotient`). After the involution of a fixed factor
`Mat(r, K)` has been written as `Y^* = D⁻¹ Y^{σt} D` with `D^{σt} = D` (`lem:semisimple-quotient`), the
two tasks of `lem:semisimple-quotient` on that factor become questions about the forms `D` and
`D h_S` (`lem:semisimple-quotient`): decide whether they are isometric, with an isometry, and list
generators of the isometry group of `D`.

* `HermInst`, `HermInst.Spec` (`FormInst.lean`): an isometry `P` (`P^{σt} B P = B'`) or `none`
  when there is none, and invertible matrices generating `{g : g^{σt} B g = B}`.
* `form_isom` (proved, wave 8): from `form_normal` (`FormNF.lean`: `P` with `P^{σt} B P = nfMat σ B`, `lem:semisimple-quotient`) and `normal_gens` (`FormGens.lean`: generators of the isometry group of the normal
  form, `lem:semisimple-quotient`), through `isomAlg` (`FormGlue.lean`:
  comparison of the normal forms and conjugation back, `lem:semisimple-quotient`).
-/

namespace GroupIso.W8MTC

open Turing.MultiTapeTM

/-- **Isometries of `σ`-Hermitian forms over `F_{2^k}`** (`lem:semisimple-quotient`). For invertible
`σt`-symmetric matrices `B`, `B'` over `K = F_{2^k}` (`σ` an involutive automorphism of `K`,
given by its values on the power basis), one can in polynomial time find `P` with
`P^{σt} B P = B'` or determine that none exists, and compute generators of the isometry group
`{g : g^{σt} B g = B}`.

Proved from `form_normal` (normal forms, `lem:semisimple-quotient`) and `normal_gens` (generators of the isometry groups of the normal forms, `lem:semisimple-quotient`): forms
with different normal forms are not isometric, and `P_B P_{B'}⁻¹` is an isometry otherwise
(`lem:semisimple-quotient`); the generators are conjugated back through `P_B` (`lem:semisimple-quotient`). -/
theorem form_isom : ∃ alg : HermInst → HermOut,
    ComputableInPolyTime alg HermInst.enc HermInst.encOut ∧
      ∀ x : HermInst, x.Valid → x.Spec (alg x) := by
  obtain ⟨fN, hNPT, hNS⟩ := form_normal
  obtain ⟨fG, hGPT, hGS⟩ := normal_gens
  exact ⟨isomAlg fN fG, isomAlg_polyTime hNPT hGPT, fun x hx => isomAlg_spec hNS hGS hx⟩

end GroupIso.W8MTC
