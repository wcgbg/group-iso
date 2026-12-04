import GroupIso.Deg2.R2.Prepare

/-!
# Step R2 of the recursive transporter

`rewrite:step-evaluate` (step R2 of `rewrite:common-algorithm`). The statement of `step_prepare`
(used by `recursion_template`, `Deg2/Alg/Main.lean`), with the definitions of
`Deg2/Alg/Steps.lean`. It is proved in `Deg2/R2/Prepare.lean` from the §5 algorithms
(`thm:group-1`, `thm:large-component`, `thm:alternating-dominant-actions`) and the sub-steps
`convert` (`Deg2/R2/ConvMain.lean`), `selected_structure` and `selected_index`
(`Deg2/R2b/SelSplit.lean`, through `selected_classical` in `Deg2/R2/Selected.lean`);
`classical_nonalternating` (`Deg2/R2/Selected.lean`) is proved in `Deg2/R2b/`.
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

/-- **Step R2 of `rewrite:common-algorithm`** (with `thm:group-1`(2),
`thm:large-component`, `thm:alternating-dominant-actions`, the conversion of Appendix
`rewrite:conversion` and the substitution of `transport:preimage-quotient`). On a call whose
active factors are irreducible: compute the systems of imprimitivity, the module types and the
selected classical product `D`, keep in `U` the factors on which `D` acts nontrivially, and
replace every other factor by an auxiliary presentation with permuted summands. The equation is
unchanged (the same group and transporter, `m` unchanged); converting active dimension `v - v'`
adds at most `a (v - v')` selected indices (`transport:the-recursion-tree-bound`), and the result is `Prepared`
with index constant `c` for the threshold `T_cl = p^{C_* d}`, for every `C_* ≥ C₁`. The new
auxiliary summands have stabilizer images of order at most `p^{c₁ d}` (`quadratic:flow`). The
threshold and these bounds use the original dimension `d` stored in the call (`origDim`, `transport:separate-actions-current-factors`: "Both `d` and `C_*` remain fixed when the current dimensions decrease"), which the
step copies. Proved from the §5 algorithms and the sub-steps `GroupIso.Deg2.R2.convert`,
`GroupIso.Deg2.R2b.selected_structure` and `GroupIso.Deg2.R2b.selected_index`
(`GroupIso.Deg2.R2.step_prepare'`). -/
theorem step_prepare (r : ℕ) (hr : 2 ≤ r) : ∃ C₁ : ℕ, ∀ Cstar ≥ C₁, ∃ a cst c₁ : ℕ,
    ∃ prep : CallSt → CallSt, ComputableInPolyTime prep encCallSt encCallSt ∧
      ∀ R : RootPar, R.r = r → R.Cstar = Cstar → a + 1 ≤ R.kap → c₁ ≤ R.cstab → R.Bounds →
        ∀ f, Pre f R → IrredActive f R → 1 ≤ mOf f → PrepOK R a cst f (prep f) :=
  GroupIso.Deg2.R2.step_prepare' r hr

end GroupIso.Deg2.Alg
