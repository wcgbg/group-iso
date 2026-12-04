import GroupIso.Deg2.Ctrl.LocalLarge
import GroupIso.Deg2.Ctrl.Tree

/-!
# `transport:degree-two-evaluation` (statement), `transport:alternating-dominance-inherited-control` (restatement and proof). The theorem was moved here,
unchanged, from `Deg2/Controlled.lean`, which holds the definitions of the problem (`EvalQTMTInst`)
and is imported by the modules of the algorithm.

The proof follows the paper: "Apply Proposition `transport:tree-general` with at most two active
factors" (`transport:degree-two-evaluation`) — `W3Eval.tree_general_eval` (`Deg2/Ctrl/Tree.lean`, proved from the
recursion with the invariant "at most two active factors per summand", the root call
`W4Eval.eval_root` and the steps `W4Eval.step_flag_act`, `step_prepare_act`, `step_split_act`;
step R2 rests on the sub-steps of `Alg.step_prepare`) — and "We verify the local-solver hypothesis" (`transport:degree-two-evaluation`) —
`W4R4.local_eval_large` (`Deg2/Ctrl/LocalLarge.lean`: the statement of `W3Eval.local_eval`, for
every large threshold constant `C_*`, proved from `R4.joint_core`, `R4.core_reduce`,
`prop_deg2_classical` and the evaluation of the argument factors on their bases,
`Deg2/Ctrl/Expand*.lean`). The threshold constant is taken large, as in the paper (`matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`).
-/

namespace GroupIso.Deg2

open Turing.MultiTapeTM

/-- **`transport:degree-two-evaluation`** (proof of `transport:alternating-dominance-inherited-control`): for fixed `r`,
`κ`, `β` and a sufficiently large threshold constant `C`, the complete transporter of the
degree-2 problem with controlled evaluation arguments is computable in time
`p^{O(d)} poly(ℓ, log p)`.

Proved from `W3Eval.tree_general_eval` (`transport:tree-general` on the evaluation problem, with
`max r 2` positions, which provides a threshold constant `C_* ≥ C`) and the local step
`W4R4.local_eval_large` (for `C_*` above its constant `C₂`). -/
theorem transport_degree_two_evaluation (r κ β : ℕ) : ∃ C₀ : ℕ, ∀ C ≥ C₀,
    ∃ alg : EvalQTMTInst → TransOut,
      ComputableInPolyTime alg EvalQTMTInst.enc QTMTInst.encOut ∧
        ∀ I : EvalQTMTInst, I.Valid r κ β C → I.base.SpecFp (alg I) := by
  obtain ⟨C₁, hA⟩ := W3Eval.tree_general_eval (max r 2) κ β (le_max_right _ _)
  obtain ⟨C₂, hL⟩ := W4R4.local_eval_large
  refine ⟨max C₁ C₂, fun C hC => ?_⟩
  obtain ⟨Cstar, cst, kap, cstab, hCs, h⟩ := hA C (le_of_max_le_left hC)
  obtain ⟨loc, hloc⟩ := hL Cstar ((le_of_max_le_right hC).trans hCs) (max r 2) (3 * max r 2) cst
    kap cstab (by omega)
  obtain ⟨alg, hpt, hspec⟩ := h (3 * max r 2) (by omega) loc hloc
  exact ⟨alg, hpt, fun I hI => hspec I (W3Eval.valid_mono hI (le_max_left _ _))⟩

end GroupIso.Deg2
