import GroupIso.Deg2.R4.Terminal

/-!
# Step R4 for a large threshold constant

`matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data` (`C_*` is chosen sufficiently large), `rewrite:common-algorithm` (step R4 of
`rewrite:common-algorithm`), `transport:quadratic-terminal`. Not a numbered environment.

Since wave 8, `R4.joint_gens`, `R4.joint_core` and `Alg.quadratic_terminal` are themselves stated
for every threshold constant `C_*` above a universal constant `C₂`, as the paper fixes `C_*`
sufficiently large. The theorems below, introduced in wave 3 when those statements quantified over
every `C_*`, are the same statements under their wave-3 names; `Alg.thm_deg2_alg` uses
`quadratic_terminal_large` with `C_* = max(C₁, C₂)` (`recursion_template` allows every `C_*`
above its own constant `C₁`).
-/

namespace GroupIso.Deg2.W3R4

open GroupIso.Deg2.Alg GroupIso.Deg2.R4 Turing.MultiTapeTM

/-- **`R4.joint_core` for a large threshold constant**: the statement of `R4.joint_core`. -/
theorem joint_core_large : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ r b0 cst kap cstab : ℕ, 1 ≤ r →
    ∃ joint : CallSt → List (List ℕ) × List (List ℕ),
      ComputableInPolyTime joint encCallSt (encPair encPermLs encPermLs) ∧
      ∀ R : RootPar, R.r = r → R.kap = kap → R.cstab = cstab → R.Cstar = Cstar → R.Bounds →
        ∀ f, Pre f R → Prepared f R cst → bnum f ≤ b0 → JointOut R f (joint f) :=
  R4.joint_core

/-- **`transport:quadratic-terminal` for a large threshold constant** (`transport:quadratic-terminal`, proof of `transport:quadratic-terminal`): the statement of `Alg.quadratic_terminal`. -/
theorem quadratic_terminal_large : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ b0 cst kap cstab : ℕ,
    ∃ loc : CallSt → TransOut, ComputableInPolyTime loc encCallSt QTMTInst.encOut ∧
      ∀ R : RootPar, R.r = 2 → R.kap = kap → R.cstab = cstab → R.Cstar = Cstar → R.Bounds →
        ∀ f, Pre f R → Prepared f R cst → bnum f ≤ b0 → 1 ≤ mOf f → Post f R (loc f) :=
  Alg.quadratic_terminal

end GroupIso.Deg2.W3R4
