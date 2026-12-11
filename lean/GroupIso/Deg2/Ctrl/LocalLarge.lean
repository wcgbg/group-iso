import GroupIso.Deg2.Ctrl.Local
import GroupIso.Deg2.R4.TerminalLarge

/-!
# The local step of controlled degree-2 transport for a large threshold constant

`transport:degree-two-evaluation` (proof of `transport:degree-two-evaluation`: "We verify the local-solver
hypothesis"), with `C_*` sufficiently large (`matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`). Not a numbered
environment.

`local_eval_large` (wave 4) was the statement of `W3Eval.local_eval` for every `C_* ≥ C₂`, when
`W3Eval.local_eval` quantified over every `C_*`. Since wave 8 `W3Eval.local_eval` itself is
stated for every `C_*` above a universal constant, as the paper fixes `C_*` sufficiently large,
and `local_eval_large` is the same statement under its wave-4 name. It is consumed by
`transport_degree_two_evaluation` (`Deg2/Ctrl/Main.lean`), which takes from
`W3Eval.tree_general_eval` a threshold constant `C_* ≥ C` and chooses `C` above `C₂` (wave 5).
-/

namespace GroupIso.W4R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.R4 GroupIso.Deg2.W3Eval Turing.MultiTapeTM

/-- **`W3Eval.local_eval` for a large threshold constant** (`transport:degree-two-evaluation`): the statement
of `W3Eval.local_eval`. -/
theorem local_eval_large : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ r b0 cst kap cstab : ℕ, 1 ≤ r →
    ∃ loc : CallSt → Option (List ℕ × CallSt) × TransOut,
      LocalOK2 r b0 cst Cstar kap cstab loc :=
  W3Eval.local_eval

end GroupIso.W4R4
