import GroupIso.ThreeTensor.TTI2.Deep.T.RotPoly
import GroupIso.ThreeTensor.TTI2.Deep.T.T4Exists

/-!
# Step T0: the permutation of the positions, and the route of Steps T1 and T4

Step T0 of Algorithm `tensor:algorithm` (`tensor:T0`) begins: "Permute the argument
positions, their presentations, and the reference dimensions `a_i` together so that
`dim_{F_p} A_1 = min_i dim_{F_p} A_i`." This permutation is formalized in
`TTI2/Deep/T/Rot*.lean` (`reord`, `reord_ok`). Here it is combined with the proved Steps T1
(`W11DeepT.t1With`) and T4 (`W13T.t4_exists`):

* `core14 t1 t4`: Step T1, then Step T4 when Step T1 finds no high-rank contraction (`tensor:T1`, `tensor:tensor-reductions`). `core14_ok`: on an input of the tensor reductions with nonzero tensors and
  `dim A₁ = min_i dim A_i`, its outcome is correct; the rank bound of Step T1's exit,
  `rank C_v < dim A₁/64`, gives the rank bound `4 rank C_v < min(dim A₂, dim A₃)` used by Step T4
  (`tensor:ordinary-contraction`: "every rank is less than `dim A₁/64 ≤ min(dim A₂, dim A₃)/32`").
* `t0Route t1 t4`: the outcome function of Step T0 in the shape of `W12Glue.TSpec`: `none` when
  `dim A₁` is already least (the tensor reductions continue at Step T1), and otherwise the
  outcome of `core14` on the call with permuted positions.
* `tspec_route`: for every polynomial-time algorithm of `transport:degree-two-evaluation`
  (`r = 2`, `κ = β = 0`) there are polynomial-time `t0`, `t4` meeting `W12Glue.TSpec` on every
  input of the tensor reductions (`W12Glue.TIn`).

**What this does not contain.** After the permutation, the paper compares the action types of
`A₂` and `A₃^*` under the selected classical product `D` and, when they agree, runs Steps T2 and
T3 (the contraction algebras, their field quotients and the field-value maps, `tensor:tensor-reductions`, `tensor:ordinary-tuples`, `tensor:ordinary-field-maps`,
`tensor:ordinary-kernel-reduction`). `t0Route` always takes the route of different types (Steps T1
and T4). That route is correct for both types (the correctness of Steps T1 and T4 does not use the
type test, `W11DeepT.t1_spec`, `W12T.t4_spec`), so `t0Route` meets the local specification
`W12Glue.TSpec`. The type test and Steps T2–T3 are needed only for the cost argument (the
decrease of `ν` in `tensor:ordinary-tuples`, `tensor:T2-proof`, and `tensor:g7-image-budget`,
`tensor:paying-repeated-choices-marked-images`): with equal types, a high-rank contraction need not make the progress that
`tensor:g7-offdiagonal-progress` gives for different types. So `t0Route` is not offered as the
`t0` of `W11Deep.g7_run`, whose `RunOK` includes the cost bound. Step T0 with the type test and
Steps T2–T3 is `W14T23.t0With` (`TTI2/Deep/T/T0Full.lean`, wave 14).
-/

namespace GroupIso.W13T

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (Ordinary TCore encTCore CoreOK contr t1With)
open GroupIso.W12Glue (TIn TSpec)
open GroupIso.W12T (ArgFactorAt)

/-- **Step T1, then Step T4** when Step T1 finds no high-rank contraction (`tensor:T1`, `tensor:tensor-reductions`). -/
noncomputable def core14 (t1 : CallSt → Option TCore) (t4 : CallSt → TCore) (g : CallSt) : TCore :=
  (t1 g).elim (t4 g) id

/-- **The outcome function of Step T0** in the shape of `W12Glue.TSpec`, on the route of different
types: `none` (continue at Step T1) when `dim A₁` is least, otherwise Steps T1 and T4 on the call
with permuted positions (`tensor:T0`). -/
noncomputable def t0Route (t1 : CallSt → Option TCore) (t4 : CallSt → TCore) (f : CallSt) :
    Option TCore :=
  if f.1.d 0 ≤ f.1.d 1 ∧ f.1.d 0 ≤ f.1.d 2 then none else some (reord (core14 t1 t4) f)

/-- The specification of Step T4 (`W13T.t4_exists`). -/
def T4OK (t4 : CallSt → TCore) : Prop :=
  ∀ (R : TRoot) (f : CallSt), TInv R f → Ordinary f → IrredArg f 1 → IrredArg f 2 →
    ArgFactorAt R f 1 → ArgFactorAt R f 2 →
    decVec (decFp (pOf f)) f.1.D f.1.x ≠ 0 →
    (∀ a : Fin (f.1.d 0) → ZMod (pOf f),
      4 * (contr f.1.d a (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x)).rank <
        f.1.d 1 ∧
      4 * (contr f.1.d a (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x)).rank <
        f.1.d 2) →
    CoreOK R f (t4 f)

variable {R : TRoot} {C : ℕ}

/-- **The rank bound of Step T4 from that of Step T1** when `dim A₁` is least (`tensor:ordinary-contraction`). -/
theorem t4_of_t1_bound {t4 : CallSt → TCore} (h4 : T4OK t4) {g : CallSt} (hT : TIn R C g)
    (h01 : g.1.d 0 ≤ g.1.d 1) (h02 : g.1.d 0 ≤ g.1.d 2)
    (hx : decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0)
    (hrk : ∀ a : Fin (g.1.d 0) → ZMod (pOf g),
      64 * (contr g.1.d a (decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) g.1.x)).rank <
        g.1.d 0 ∧
      64 * (contr g.1.d a (decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) g.1.y)).rank <
        g.1.d 0) :
    CoreOK R g (t4 g) := by
  refine h4 R g hT.tinv hT.ord (hT.irr 1 (by norm_num)) (hT.irr 2 (by norm_num))
    (hT.fac 1 (by norm_num)) (hT.fac 2 (by norm_num)) hx fun a => ?_
  have := (hrk a).1
  constructor <;> omega

/-- **Steps T1 and T4 give a correct outcome** on an input of the tensor reductions with nonzero
tensors whose first argument has the least dimension (`tensor:T1`, `tensor:tensor-reductions`; Step T1 by
`W11DeepT.t1_spec`, Step T4 by `T4OK`). -/
theorem core14_ok {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {t4 : CallSt → TCore} (h4 : T4OK t4) {g : CallSt} (hT : TIn R C g)
    (h01 : g.1.d 0 ≤ g.1.d 1) (h02 : g.1.d 0 ≤ g.1.d 2)
    (hx : decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0) :
    CoreOK R g (core14 (t1With alg2) t4 g) := by
  have : Fact (pOf g).Prime := ⟨hT.tinv.ok.1.1⟩
  have hnf := GroupIso.W11DeepT.noFixed_of_irred (hT.irr 0 (by norm_num))
    (GroupIso.W12Glue.two_le_of_largeCl hT.tinv (hT.pos 0 (by norm_num))
      (hT.exit 0 (by norm_num)))
  have h1 := GroupIso.W11DeepT.t1_spec C₀ halg hT.tinv hT.ord (hT.pos 0 (by norm_num)) hnf
    (GroupIso.W12Glue.argFactor_of_all hT.fac)
  unfold core14
  rcases e : t1With alg2 g with _ | o
  · exact t4_of_t1_bound h4 hT h01 h02 hx (h1.2 e)
  · exact h1.1 o e

/-- **`t0Route` and Step T4 meet the specification of the tensor reductions** (`W12Glue.TSpec`,
`tensor:tensor-reductions`) on every input of the tensor reductions. -/
theorem tSpec_route {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {t4 : CallSt → TCore} (h4 : T4OK t4) {g : CallSt} (hT : TIn R C g) :
    TSpec R (t0Route (t1With alg2) t4) t4 g := by
  intro hx hy
  refine ⟨fun o ho => ?_, fun ho hrk => ?_⟩
  · unfold t0Route at ho
    split_ifs at ho with hmin
    simp only [Option.some.injEq] at ho
    subst ho
    exact reord_ok (fun g' hT' h01 h02 hx' _ => core14_ok halg h4 hT' h01 h02 hx') hT hx hy
  · unfold t0Route at ho
    split_ifs at ho with hmin
    exact t4_of_t1_bound h4 hT hmin.1 hmin.2 hx hrk

/-- **The route of Steps T0 (permutation), T1 and T4 meets `W12Glue.TSpec`**: for every
polynomial-time algorithm `alg2` of `transport:degree-two-evaluation` (`r = 2`, `κ = β = 0`,
threshold `C₀`), there are polynomial-time outcome functions `t0` (Step T0's permutation of the
positions followed by Steps T1 and T4 on the permuted call, `none` when no permutation is
needed) and `t4` (Step T4) meeting the specification of Steps T0, T2–T4 (`W12Glue.TSpec`, `tensor:tensor-reductions`) on every input of the tensor reductions (`W12Glue.TIn`, `tensor:tensor-reductions`).

`t0` does not run the type test of Step T0 or Steps T2–T3 (see the module docstring), so it is
not the `t0` that the cost argument of `W11Deep.g7_run` needs. -/
theorem tspec_route (C₀ : ℕ) (alg2 : EvalQTMTInst → TransOut)
    (hpt : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)) :
    ∃ (t0 : CallSt → Option TCore) (t4 : CallSt → TCore),
      ComputableInPolyTime t0 encCallSt (encOption encTCore) ∧
      ComputableInPolyTime t4 encCallSt encTCore ∧
      ∀ (R : TRoot) (C : ℕ) (g : CallSt), TIn R C g → TSpec R t0 t4 g := by
  obtain ⟨t4, h4P, h4⟩ := t4_exists
  refine ⟨t0Route (t1With alg2) t4, t4, ?_, h4P, fun R C g hT => tSpec_route halg h4 hT⟩
  have h1 := GroupIso.W11DeepT.t1With_polyTime hpt
  have hc : ComputableInPolyTime (core14 (t1With alg2) t4) encCallSt encTCore :=
    optionElimWithInput (encB := encTCore) (body := fun _ o => o) h1 h4P (snd _ _)
  have hr := reord_polyTime hc
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have h0 := (GroupIso.W9Deep.qdk_polyTime 0).comp hI
  have h1' := (GroupIso.W9Deep.qdk_polyTime 1).comp hI
  have h2 := (GroupIso.W9Deep.qdk_polyTime 2).comp hI
  unfold t0Route
  clear hc h1 h4P
  polytime

end GroupIso.W13T
