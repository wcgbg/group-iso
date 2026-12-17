import GroupIso.ThreeTensor.TTI2.Deep.G7.Main
import GroupIso.ThreeTensor.TTI2.Deep.Steps
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 12, key `G7`: Step G7 of `tensor:algorithm` (`tensor:group-reductions`, with
`tensor:affine-direct-exits`, `tensor:G7-proof`, and the first step of the proof of
`tensor:affine-reduction`), standalone in `GroupIso/ThreeTensor/TTI2/Deep/G7/`:

* the local step `GroupIso.W12G7.g7With tred core` with fibre builder `fib7With fibR fibC core`
  from the tensor reductions `tred` and the remaining alternatives `core`: an ordinary input, or
  the ordinary comparison of the direct test (ii) of `tensor:affine-direct-exits`, is passed to the tensor reductions (`self_ordOK`, `exitC_ordOK`); otherwise the
  outcome of `core` is used;
* its correctness (`g7With_spec`, with the transfer `locSpec_transfer` from an equivalent ordinary
  comparison), the two kinds of output (`g7With_out`: the output of the tensor reductions at an
  equivalent ordinary comparison, or at most `p^{6c}` candidate cosets of `core`, `tensor:affine-reduction`) and polynomial time (`g7With_polyTime`, `fib7With_polyTime`).

`g7_exists` (the assembled Step G7) rests on the remaining sub-step `g7_core` (the remaining
alternatives of `tensor:affine-reduction`, algorithmic). None of these is on the path of
`GroupIso.headline`. `g7_exists` gives the conclusions of `W3Deep.G7OK.correct`, `keep` and
`shape` under `G7Hyp` (which adds `ArgFactor3` and `TransFactor`: they hold at an initial call,
`argFactor3_of_isRoot`, `transFactor_of_isRoot`, and pass across Step G6, `argFactor3_tCall`,
`transFactor_tCall`). The run proof `W3Deep.g7_run_facts` supplies the kernel invariant and
the path bounds of `tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`). The `example`s check that the unfolded progress conclusions
are `W3Deep.G5Keep` and `W3Deep.G5Shape`, and how `G7Hyp` relates to the hypotheses of
`G7OK.correct`.
-/

namespace GroupIso.Verification

open GroupIso.W12G7 in
-- `G7/ExitC`, `G7/Spec`, `G7/PolyTime`, `G7/Main`: the local step of Step G7.
#assert_proved tC_zero tInst_withPts exitC_ordOK self_ordOK plQ_two locSpec_transfer
  locSpec_congr ordOf_ordOK ordOf_none g7With_spec g7With_out coreOK7_of_tcore sysMatC_polyTime solC_polyTime
  exitC_polyTime ordOf_polyTime g7With_polyTime fib7With_polyTime ordOK_book ordOK_pOf ordOK_grp
  ordOK_d ordOK_init ordOK_irred ordOK_argFactor3 argFactor3_tCall irred_tCall

open GroupIso.W12G7 in
-- `G7/Main`: the input conditions `ArgFactor3`, `TransFactor` hold at an initial call and pass
-- across Step G6.
#assert_proved tInst_cocycle_eq transFactor_tCall argFactor3_of_isRoot transFactor_of_isRoot

-- The assembled Step G7 rests on the remaining alternatives of `tensor:affine-reduction`.
#assert_proved_modulo GroupIso.W12G7.g7_exists [GroupIso.W12G7.g7_core]

/-- `KeepOut` for the output of a local step is `W3Deep.G5Keep`. -/
example {R : GroupIso.ThreeTensor.TTI.TRoot} {g7 : GroupIso.Deg2.Alg.CallSt →
      GroupIso.ThreeTensor.TTI.TLoc} {fib7 : GroupIso.ThreeTensor.TTI.FibIn →
      GroupIso.Deg2.Alg.CallSt} {g : GroupIso.Deg2.Alg.CallSt}
    (h : GroupIso.W12G7.KeepOut R fib7 g (g7 g)) : GroupIso.ThreeTensor.W3Deep.G5Keep R g7 fib7 g :=
  h

/-- `ShapeOut` for the output of a local step is `W3Deep.G5Shape`. -/
example {R : GroupIso.ThreeTensor.TTI.TRoot} {g7 : GroupIso.Deg2.Alg.CallSt →
      GroupIso.ThreeTensor.TTI.TLoc} {fib7 : GroupIso.ThreeTensor.TTI.FibIn →
      GroupIso.Deg2.Alg.CallSt} {g : GroupIso.Deg2.Alg.CallSt}
    (h : GroupIso.W12G7.ShapeOut R fib7 g (g7 g)) :
    GroupIso.ThreeTensor.W3Deep.G5Shape R g7 fib7 g :=
  h

/-- The hypotheses of `G7OK.correct` (without the run) with `ArgFactor3` and `TransFactor` give
`G7Hyp`. -/
example {R : GroupIso.ThreeTensor.TTI.TRoot} {C : ℕ} {A : GroupIso.ThreeTensor.TTI2.Algs}
    {f : GroupIso.Deg2.Alg.CallSt} (hf : GroupIso.ThreeTensor.TTI2.TInv R f)
    (hs : GroupIso.ThreeTensor.W3Deep.G5Stage A f) (h5 : GroupIso.W6Deep.g5A C f = none)
    (hnp : ∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) (hex : GroupIso.W11Deep.G2Exit C f)
    (hin : GroupIso.W10Deep.G7Input C f) (harg : GroupIso.W12G7.ArgFactor3 R f)
    (htr : GroupIso.W12G7.TransFactor R f) :
    GroupIso.W12G7.G7Hyp R C f :=
  ⟨hf, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2, hs.2.2.2.2.1, h5, hnp, hex, hin, harg, htr⟩

end GroupIso.Verification
