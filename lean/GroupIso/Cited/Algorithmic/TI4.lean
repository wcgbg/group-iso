import GroupIso.ThreeTensor.PolyProblems

/-!
# Grochow–Qiao IV: linear-length reductions to 3-tensor isomorphism

**Citation.** [TI4] J. A. Grochow, Y. Qiao, *On the complexity of isomorphism problems for
tensors, groups, and polynomials IV: linear-length reductions and their applications*, CoRR
abs/2306.16317, 2023. The reductions to 3-tensor isomorphism of cubic form equivalence (in
characteristic not 2 or 3), of quadratic form tuples as quadratic maps (polynomial isomorphism
with two secrets, characteristic not 2) and of algebra (bilinear map) isomorphism, all with
linear blow-up of the dimensions (the main reduction theorems of [TI4, §1]; their combination
with [IMQSZ] is [TI4, Corollary 1.6]).

**Use in the paper.** The corollary at `cor:ti-complete-problems` ("By the linear-length reductions in
[TI4], Theorem `thm:tensor-iso` implies the following", `intro:implications-other-isomorphism-problems`).

**Statement used.** A polynomial-time map from instances of the source problem over `F_q` to
pairs of 3-way arrays over the same `F_q`, whose total side length `ℓ + m + n` is at most a
constant times the number of variables (resp. `n + m`), such that the source instance is a yes
instance exactly when the arrays are isomorphic. The budget field of the output instance is
irrelevant (it is not constrained). The imports of this file are the problem definitions of
`GroupIso.ThreeTensor.PolyProblems`, since the reductions concern those problems.

**Formalization status.** Axioms; to be formalized.
-/

namespace GroupIso.Cited

open Turing.MultiTapeTM GroupIso.ThreeTensor

/-- [TI4]: cubic form equivalence over `F_q`, `char F_q ∉ {2, 3}`, reduces to 3-tensor
isomorphism with linear blow-up. -/
axiom ti4_cubicForm_reduction : ∃ (C : ℕ) (red : CubicFormInst → TI3Inst),
  ComputableInPolyTime red CubicFormInst.enc TI3Inst.enc ∧
    ∀ x : CubicFormInst, x.WellFormed →
      (red x).WellFormed ∧ (red x).field = x.field ∧
        (red x).l + (red x).m + (red x).n ≤ C * x.n ∧ (x.Equiv ↔ (red x).Iso)

/-- [TI4]: isomorphism of quadratic form tuples as quadratic maps (polynomial isomorphism with
two secrets) over `F_q`, `char F_q ≠ 2`, reduces to 3-tensor isomorphism with linear blow-up. -/
axiom ti4_quadMap_reduction : ∃ (C : ℕ) (red : QuadMapInst → TI3Inst),
  ComputableInPolyTime red QuadMapInst.enc TI3Inst.enc ∧
    ∀ x : QuadMapInst, x.WellFormed →
      (red x).WellFormed ∧ (red x).field = x.field ∧
        (red x).l + (red x).m + (red x).n ≤ C * (x.n + x.m) ∧ (x.Iso ↔ (red x).Iso)

/-- [TI4]: algebra (bilinear map) isomorphism over `F_q` reduces to 3-tensor isomorphism with
linear blow-up. -/
axiom ti4_algebra_reduction : ∃ (C : ℕ) (red : ThreeTensor.AlgInst → TI3Inst),
  ComputableInPolyTime red ThreeTensor.AlgInst.enc TI3Inst.enc ∧
    ∀ x : ThreeTensor.AlgInst, x.WellFormed →
      (red x).WellFormed ∧ (red x).field = x.field ∧
        (red x).l + (red x).m + (red x).n ≤ C * x.n ∧ (x.Iso ↔ (red x).Iso)

end GroupIso.Cited
