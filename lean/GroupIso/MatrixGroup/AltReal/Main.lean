import GroupIso.MatrixGroup.AltReal.Sound
import GroupIso.MatrixGroup.AltReal.PolyCand
import GroupIso.MatrixGroup.AltReal.Complete

/-!
# `app:matrix-alternating-realization`

`app:matrix-alternating-dominant`. The theorem `app_matrix_alternating_realization` moved here unchanged from
`GroupIso.MatrixGroup.Alternating` (its proof uses the algorithm of
`GroupIso.MatrixGroup.AltReal.Defs`, whose files import that module). It is proved from:

* the algorithm `W4AltDom.realize` with an order algorithm (`Cited.sims71_order`), which tries every
  pair of vectors as a candidate and outputs the data of the first accepted one;
* its polynomial time (`W4AltDom.realize_polyTime`, `GroupIso.MatrixGroup.AltReal.PolyCand`);
* the soundness of the tests (`W4AltDom.sound`, `GroupIso.MatrixGroup.AltReal.Sound`);
* the completeness `W4AltDom.realize_accepts` (`GroupIso.MatrixGroup.AltReal.Complete`): the
  genuine coordinate differences `ε((e_0 - e_1) ⊗ x)`, `ε((e_0 - e_2) ⊗ x)` are accepted.
-/

namespace GroupIso.W4AltDom

open Turing.MultiTapeTM GroupIso.MatrixGroup

/-- **`realize` is correct**, given an order algorithm. -/
theorem realize_spec {ordA : GroupIso.PermGrp → ℕ}
    (hordA : ∀ I : GroupIso.PermGrp, I.Valid → ordA I = Nat.card I.G)
    (J : AltRealInst) (hV : AltRealValid J) :
    AltRealSpec J.base.H J.Sg J.S J.base.gens (realize ordA J) := by
  obtain ⟨vw, hmem, hok⟩ := realize_accepts hordA J hV
  have hne : (cands J).filter (fun vw => okAll J vw.1 vw.2 ordA) ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.2 ⟨hmem, hok⟩)
  unfold realize
  generalize hL : (cands J).filter (fun vw => okAll J vw.1 vw.2 ordA) = L at hne
  cases L with
  | nil => exact absurd rfl hne
  | cons x xs =>
    simp only [List.map_cons, List.headD_cons]
    have hx : x ∈ (cands J).filter (fun vw => okAll J vw.1 vw.2 ordA) := by
      rw [hL]; exact List.mem_cons_self
    exact sound hordA J hV (List.mem_filter.1 hx).2

end GroupIso.W4AltDom

namespace GroupIso.MatrixGroup

open Turing.MultiTapeTM

/-- **`app:matrix-alternating-realization`**. In time
`p^{O(dim W)}·poly(insize)` one can construct the letter action of `S`, coordinates
`W ≅ U_a ⊗ M`, and an action `h ↦ perm(π_h) ⊗ μ_h` of `P` on `A = F_p^a ⊗ M` with `μ` trivial on
`S`, presenting `W` as a quotient of `P_aug ⊗ M`, with `dim A ≤ 4 dim W / 3`.

Moved unchanged from `GroupIso.MatrixGroup.Alternating`. Proof (`app:matrix-alternating-realization`): the algorithm
`W4AltDom.realize` (`W4AltDom.realize_polyTime`, `W4AltDom.realize_spec`), with the order algorithm
of `Cited.sims71_order` (the test `|⟨σ⟩| = a!/2` of `app:matrix-alternating-realization`). Deviation (equivalent): the
letters are recovered from the orbital of the pair of coordinate differences
`(ε((e_0 - e_1) ⊗ x), ε((e_0 - e_2) ⊗ x))` rather than from a simple submodule with an invariant
form and its pairing graph (`app:matrix-alternating-realization`); every pair of vectors is tried, and a candidate is
accepted only if the resulting coordinates pass all the tests of the lemma, so no structural fact
is needed for soundness. Completeness (`W4AltDom.realize_accepts`, `app:matrix-alternating-realization`): the genuine
candidate passes, by the Hom-space argument proved without citing [KL90] (`W4AltDom.hom_lemma`)
and by [Wil09, Thm 2.3] for the letter permutations of the generators of `P` (`app:matrix-alternating-realization`;
`Cited.wil09_aut_alternating` is proved from vendored code, not an axiom). -/
theorem app_matrix_alternating_realization : ∃ alg : AltRealInst → AltRealOut,
    ComputableInPolyTime alg HomogInst.enc encAltRealOut ∧
      ∀ J : AltRealInst, AltRealValid J →
        AltRealSpec J.base.H J.Sg J.S J.base.gens (alg J) := by
  obtain ⟨ordA, hordP, hordS⟩ := Cited.sims71_order
  exact ⟨W4AltDom.realize ordA, W4AltDom.realize_polyTime hordP,
    fun J hJ => W4AltDom.realize_spec hordS J hJ⟩

end GroupIso.MatrixGroup
