import GroupIso.ThreeTensor.Alg2.Steps
import GroupIso.ThreeTensor.Alg.Recursion

/-!
# The degree-3 transporter: assembly

The proof of `thm:deg3`: the case `d = 0` (`deg3_dim_zero`), and for
`d > 0` the recursive template with three positions (`deg3_recursion`) run with the local step
(`deg3_local_step`). `deg3_alg_exists` assembles them, given solvers for `cubic:pairing-transport`
and `thm:deg2`; `GroupIso.ThreeTensor.thm_deg3` (`ThreeTensor/Deg3.lean`) applies it to
`cubic_pairing_transport` and `GroupIso.Deg2.thm_deg2`.
-/

namespace GroupIso.ThreeTensor.Alg

open Turing.MultiTapeTM GroupIso

/-- **`thm:deg3`, assembled** (`thm:deg3`) from `deg3_dim_zero`, `deg3_recursion` and
`deg3_local_step`, given solvers for `cubic:pairing-transport` and `thm:deg2`. -/
theorem deg3_alg_exists (hP : PairingSolver) (h2 : Deg2Solver) : ∃ alg : QTMTInst → TransOut,
    ComputableInPolyTime alg QTMTInst.enc QTMTInst.encOut ∧
      ∀ I : QTMTInst, I.ValidFp 3 → I.SpecFp (alg I) := by
  obtain ⟨loc, hloc⟩ := deg3_local_step hP h2
  obtain ⟨a1, h1, s1⟩ := deg3_recursion loc hloc
  obtain ⟨a0, h0, s0⟩ := deg3_dim_zero
  refine ⟨fun I => if decide (0 < MTC.Alg.sumL I.dims) = true then a1 I else a0 I,
    ComputableInPolyTime.ite MTC.Alg.dimsPos_polyTime h1 h0, fun I hI => ?_⟩
  by_cases hd : 0 < I.dims.sum
  · have hd' : decide (0 < MTC.Alg.sumL I.dims) = true := by
      rw [MTC.Alg.sumL_eq]; exact decide_eq_true hd
    simp only [hd', ↓reduceIte]
    exact s1 I hI hd
  · have hd' : decide (0 < MTC.Alg.sumL I.dims) = false := by
      rw [MTC.Alg.sumL_eq]; exact decide_eq_false hd
    simp only [hd', Bool.false_eq_true, ↓reduceIte]
    exact s0 I hI (by omega)

end GroupIso.ThreeTensor.Alg
