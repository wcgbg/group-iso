import GroupIso.Deg2.Controlled
import GroupIso.Deg2.Alg.Steps

/-!
# Controlled degree-2 transport: the two steps of the proof

`transport:tree-general` (restated and proved `transport:alternating-dominance-inherited-control`) and `transport:degree-two-evaluation`
(proof of `transport:degree-two-evaluation`). The proof applies the recursion
`transport:tree-general` to the input, with the argument modules entering as auxiliary modules
("they are not reclassified as unrestricted active factors", `transport:degree-two-evaluation`), and verifies its
local-solver hypothesis (`transport:degree-two-evaluation`). In the Lean formalization of the recursion
(`Deg2/Alg/`), a call state is a `CallSt`, whose factor modules are active (kind `0`) or
auxiliary (kind `1`).

* `ActiveLe2 f`: every tensor summand of the call `f` has at most two active factors
  ("Apply Proposition `transport:tree-general` with at most two active factors", `transport:degree-two-evaluation`).
* `LocalOK2`: the local-solver hypothesis of `transport:tree-general` for these calls: a
  polynomial-time local step, correct (`LocSpec`) on every prepared call with `b ≤ b₀`, `Q ≠ 0`
  and at most two active factors per summand, whose remaining fibre (if any) again has at most two
  active factors per summand. It is `Alg.LocalOK` restricted to calls with `ActiveLe2`.
* `tree_general_eval`: `transport:tree-general` on the data of `quadratic:evaluation-problem`:
  a local step meeting `LocalOK2` gives the complete transporter. It is stated and proved in
  `Deg2/Ctrl/Tree.lean` (moved there so that it can import the recursion; since wave 5 it also
  states `C ≤ C_*`).

The local step itself is `local_eval` (`Deg2/Ctrl/Local.lean`), proved, and for a large threshold
constant `W4R4.local_eval_large` (`Deg2/Ctrl/LocalLarge.lean`), which the theorem
`transport_degree_two_evaluation` uses; it is assembled in `Deg2/Ctrl/Main.lean`.
-/

namespace GroupIso.Deg2.W3Eval

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-- **At most two active factors per summand** (`quadratic:evaluation-problem`, `b_σ ≤ 2`, and `transport:degree-two-evaluation`): every
tensor summand of the call `f` has at most two factors whose module is active (kind `0`). -/
def ActiveLe2 (f : CallSt) : Prop :=
  ∀ c ∈ f.1.shape, (c.filter fun x => kindOf f x.idx == 0).length ≤ 2

/-- **The local-solver hypothesis of `transport:tree-general` for the evaluation problem** (`transport:tree-general`, `transport:degree-two-evaluation`): a polynomial-time local step which, on every prepared call (`Prepared`)
with `b ≤ b₀`, `Q ≠ 0` and at most two active factors per summand, returns the complete answer or
a witness and one smaller fibre (`LocSpec`), and whose fibre again has at most two active factors
per summand ("returns exactly one remaining affine fiber in the original presentation",
`transport:tree-general`). This is `Alg.LocalOKW` for the calls with `ActiveLe2`, in a run of kind `weak`
(`false`: alternating-dominant catalogue; `true`: the weaker separation hypothesis of
`evaluation:weaker-exclusion`). -/
def LocalOK2W (weak : Bool) (r b0 cst Cstar kap cstab : ℕ)
    (loc : CallSt → Option (List ℕ × CallSt) × TransOut) : Prop :=
  ComputableInPolyTime loc encCallSt encLocOut ∧
    ∀ R : RootPar, R.r = r → R.kap = kap → R.cstab = cstab → R.Cstar = Cstar → R.weak = weak →
      R.Bounds → ∀ f, Pre f R → Prepared f R cst → bnum f ≤ b0 → 1 ≤ mOf f → ActiveLe2 f →
        LocSpec R f (loc f) ∧ ∀ w φ, (loc f).1 = some (w, φ) → ActiveLe2 φ

/-- `LocalOK2W` for the run with alternating-dominant catalogue (`R.weak = false`), the
local-solver hypothesis of `transport:tree-general` for `transport:degree-two-evaluation`. This is
`Alg.LocalOK` for the calls with `ActiveLe2`. -/
abbrev LocalOK2 (r b0 cst Cstar kap cstab : ℕ)
    (loc : CallSt → Option (List ℕ × CallSt) × TransOut) :
    Prop :=
  LocalOK2W false r b0 cst Cstar kap cstab loc

/-- Validity of an evaluation instance is monotone in the number `r` of positions. -/
theorem valid_mono {I : EvalQTMTInst} {r r' κ β C : ℕ} (hI : I.Valid r κ β C) (hr : r ≤ r') :
    I.Valid r' κ β C := by
  obtain ⟨⟨hp, hf, hv⟩, hact, hcat⟩ := hI
  exact ⟨⟨hp, hf, { hv with degree := hv.degree.trans hr }⟩, hact, hcat⟩

end GroupIso.Deg2.W3Eval
