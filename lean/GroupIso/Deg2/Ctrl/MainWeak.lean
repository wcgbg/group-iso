import GroupIso.Deg2.Ctrl.Main
import GroupIso.Deg2.Ctrl.TreeWeak

/-!
# `transport:degree-two-evaluation` under the weaker separation hypothesis

`evaluation:weaker-exclusion`: "Theorem `transport:degree-two-evaluation`
still holds if alternating-dominance is replaced by the requirement that, at every local call,
`B₀/K ≇ C_i/Z(C_i)` for all `i`, `B₀ ≤ B`, `K ⊴ B₀`. … The dimension and summand-stabilizer bounds
are still required."

The proof is that of `transport_degree_two_evaluation` (`Deg2/Ctrl/Main.lean`), with the run of
the weaker kind: `tree_general_eval_weak` (`Deg2/Ctrl/TreeWeak.lean`) and the local step
`W3Eval.local_evalW` for `weak = true`, whose only use of the condition on the auxiliary image is
`lem:joint-separation` (`R4.quasisimple_sep_good`: `B₀/K ≇ C_i/Z(C_i)` gives `D × 1 ≤ J`, `evaluation:weaker-exclusion`).

The input condition (`EvalQTMTInst.ValidW`, `CatalogueOKW`) asks that no simple section of the
joint catalogue image be a selected classical simple group (a simple central quotient of a
classical group over characteristic `p` in the stable range, nonalternating, of order above
`p^{C d}`). It implies the remark's requirement at every local call: the joint auxiliary image of
a call is built from sections of the joint catalogue image and of alternating-dominant images
(`transport:hereditary`), and the selected factors of every call are such groups
(`Alg.Prepared`). It is implied by alternating-dominance (`EvalQTMTInst.Valid.toW`), so
`transport_degree_two_evaluation_weak` contains `transport_degree_two_evaluation`.
-/

namespace GroupIso.Deg2

open Turing.MultiTapeTM

/-- **`transport:degree-two-evaluation` under the weaker separation hypothesis**
(`evaluation:weaker-exclusion`; the theorem is `transport:degree-two-evaluation`, proof of `transport:alternating-dominance-inherited-control`). For fixed `r`, `κ`, `β` and a sufficiently large threshold constant `C`, the
complete transporter of the degree-2 problem with controlled evaluation arguments is computable in
time `p^{O(d)} poly(ℓ, log p)` (polynomial through the unary budget `p^d`) also when the
catalogue satisfies, in place of alternating-dominance, only the weaker hypothesis that no simple
section of its joint image is a selected classical simple group of order above `p^{C d}`
(`EvalQTMTInst.ValidW`); the dimension and summand-stabilizer bounds are still required. -/
theorem transport_degree_two_evaluation_weak (r κ β : ℕ) : ∃ C₀ : ℕ, ∀ C ≥ C₀,
    ∃ alg : EvalQTMTInst → TransOut,
      ComputableInPolyTime alg EvalQTMTInst.enc QTMTInst.encOut ∧
        ∀ I : EvalQTMTInst, I.ValidW r κ β C → I.base.SpecFp (alg I) := by
  obtain ⟨C₁, hA⟩ := tree_general_eval_weak (max r 2) κ β (le_max_right _ _)
  obtain ⟨C₂, hL⟩ := W3Eval.local_evalW
  refine ⟨max C₁ C₂, fun C hC => ?_⟩
  obtain ⟨Cstar, cst, kap, cstab, hCs, h⟩ := hA C (le_of_max_le_left hC)
  obtain ⟨loc, hloc⟩ := hL Cstar ((le_of_max_le_right hC).trans hCs) true (max r 2)
    (3 * max r 2) cst kap cstab (by omega)
  obtain ⟨alg, hpt, hspec⟩ := h (3 * max r 2) (by omega) loc hloc
  exact ⟨alg, hpt, fun I hI => hspec I (hI.mono (le_max_left _ _))⟩

end GroupIso.Deg2
