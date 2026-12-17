import GroupIso.Algo.FpLinAlg.Defs
import GroupIso.Algo.FpLinAlg.Echelon
import GroupIso.Algo.FpLinAlg.Spec
import GroupIso.Algo.FpLinAlg.PolyTime
import GroupIso.Algo.Budget
import GroupIso.Algo.BudgetTree
import GroupIso.Algo.FqLinAlg.Defs
import GroupIso.Algo.FqLinAlg.Spec
import GroupIso.Algo.FqLinAlg.PolyTime
import GroupIso.Algo.FpArith.PolyTime

/-!
# The algorithmic toolkit (step P4 of Phase 2)

Not a section of the paper: polynomial-time building blocks for the paper's algorithms.

* `Algo/FpLinAlg/`: linear algebra over `F_p` (rank, kernel, solving, span membership, bases of
  spans), on the list representation of `Repr/LinAlg.lean`.
* `Algo/Budget.lean`: loops (`loopFuel`) and linear recursion (`linRecFuel`) run with a unary
  budget as fuel, for the paper's chains of layers and recursions whose length is bounded only by
  the analysis. Their `_spec` rules give polynomial time on every input from an invariant that
  bounds the states, and the postcondition on valid inputs from a measure bounded by the budget.
* `Algo/BudgetTree.lean`: branching recursion run as a table of subproblems (memoization), with a
  unary count bounded by the budget: entry `i` is computed from all earlier entries
  (cslib-frontier's course-of-values recursion). Its `_spec` rule gives polynomial time from an
  invariant of the entries that bounds their size, and the invariant of every entry.
* `Algo/FqLinAlg/`: the same five operations over `F_q = F_p[X]/(g)`, for a presentation
  `F : FieldPres` with `F.Valid`. Field elements are reduced modulo `g` by Horner's rule; a vector
  over `F_q` is expanded to its coordinates over `F_p`, and every operation is reduced to its
  counterpart in `Algo/FpLinAlg/`. The field is encoded as the pair `(p, poly)`.
-/
