import GroupIso.ThreeTensor.TTI2.Deep.T.T1
import GroupIso.ThreeTensor.TTI2.Deep.G2.PolyTime
import GroupIso.ThreeTensor.TTI2.Deep.G4.PolyOrbit
import GroupIso.Algo.FpLinAlg.PolyTime

/-!
# Step T1: polynomial time

Not a section of the paper: Step T1 (`t1With alg2`) is computed in polynomial time when the
algorithm `alg2` of `transport:degree-two-evaluation` is (`t1With_polyTime`). The marks are at
most `budget` vectors (`GroupIsoSec.ModAlg.allVecs`), each rank test is a rank computation over
`F_p`, and each degree-2 instance is a list-level edit of the call.
-/

namespace GroupIso.W11DeepT

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (EvalQTMTInst CataloguePres)
open GroupIso.Deg2.Alg (CallSt encCallSt encQT tuple_polyTime compress compress_polyTime)
open GroupIso.Deg2.Alg2 (qtmtOfTuple_polyTime)
open GroupIso.W10DeepG2 (unitRows unitRows_polyTime evalOfTuple_polyTime catOfTuple_polyTime)
open GroupIso.W5Deep (sgT sgT_polyTime)
open GroupIso.GroupIsoSec.ModAlg (velt velt_polyTime velt_polyTime' allVecs allVecs_polyTime'
  foldl_mod_le)

/-! ### Contractions -/

theorem cEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × FVec × FVec × ℕ) × ℕ => cEnt x.1.1 x.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec
      (encPair QTMTInst.encFVec encUnary)))) encUnary) encUnary := by
  unfold cEnt
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : (ℕ × ℕ × FVec × FVec × ℕ) × ℕ => x.1) (list := fun x => List.range x.2)
    (init := fun _ => 0)
    (step := fun q acc a => (acc + velt q.2.2.1 a * velt q.2.2.2.1 (q.2.2.2.2 + q.2.1 * a)) %
      max q.1 1)
    (by polytime) (by polytime) (by polytime) (by polytime)
    (B := fun x => x.1.1 + 1) ?_ ?_
  · refine PolyBounded.mono (PolyBounded.self.add (PolyBounded.const 1)) fun x => ?_
    have : x.1.1 ≤ (encPair (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec
        (encPair QTMTInst.encFVec encUnary)))) encUnary x).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    omega
  · intro x i _
    simp only [encUnary_apply, List.length_replicate]
    have := foldl_mod_le (max x.1.1 1) (by omega)
      (fun acc a => acc + velt x.1.2.2.1 a * velt x.1.2.2.2.1 (x.1.2.2.2.2 + x.1.2.1 * a))
      ((List.range x.2).take i) 0 (by omega)
    have h2 : max x.1.1 1 ≤ x.1.1 + 1 := by omega
    exact this.trans h2

theorem cEnt_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p d0 n j : γ → ℕ} {v T : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d0 enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hv : ComputableInPolyTime v enc QTMTInst.encFVec)
    (hT : ComputableInPolyTime T enc QTMTInst.encFVec) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => cEnt (p x) (d0 x) (n x) (v x) (T x) (j x)) enc encUnary :=
  cEnt_polyTime.comp (g := fun x => ((p x, n x, v x, T x, j x), d0 x))
    ((hp.prod (hn.prod (hv.prod (hT.prod hj)))).prod hd)

/-- The parameters of a contraction. -/
abbrev encCP : ℕ × ℕ × ℕ × ℕ × FVec × FVec ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    (encPair QTMTInst.encFVec QTMTInst.encFVec))))

theorem cV_polyTime : ComputableInPolyTime
    (fun q : ℕ × ℕ × ℕ × ℕ × FVec × FVec => cV q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
    encCP QTMTInst.encFVec := by
  unfold cV
  have hr : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ × FVec × FVec =>
      List.range (q.2.2.1 * q.2.2.2.1)) encCP (encList encUnary) := by polytime
  refine mapWithInput (f := fun (q : ℕ × ℕ × ℕ × ℕ × FVec × FVec) (j : ℕ) =>
    [cEnt q.1 q.2.1 (q.2.2.1 * q.2.2.2.1) q.2.2.2.2.1 q.2.2.2.2.2 j]) hr ?_
  have h := cEnt_polyTime' (enc := encPair encCP encUnary)
    (p := fun z => z.1.1) (d0 := fun z => z.1.2.1) (n := fun z => z.1.2.2.1 * z.1.2.2.2.1)
    (v := fun z => z.1.2.2.2.2.1) (T := fun z => z.1.2.2.2.2.2) (j := fun z => z.2)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  polytime

theorem cM_polyTime : ComputableInPolyTime
    (fun q : ℕ × ℕ × ℕ × ℕ × FVec × FVec => cM q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
    encCP QTMTInst.encFMat := by
  unfold cM
  have hr : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ × FVec × FVec => List.range q.2.2.1)
      encCP (encList encUnary) := by polytime
  refine mapWithInput (f := fun (q : ℕ × ℕ × ℕ × ℕ × FVec × FVec) (b : ℕ) =>
    (List.range q.2.2.2.1).map fun c =>
      [cEnt q.1 q.2.1 (q.2.2.1 * q.2.2.2.1) q.2.2.2.2.1 q.2.2.2.2.2 (c + q.2.2.2.1 * b)]) hr ?_
  have hr2 : ComputableInPolyTime (fun z : (ℕ × ℕ × ℕ × ℕ × FVec × FVec) × ℕ =>
      List.range z.1.2.2.2.1) (encPair encCP encUnary) (encList encUnary) := by polytime
  refine mapWithInput (f := fun (z : (ℕ × ℕ × ℕ × ℕ × FVec × FVec) × ℕ) (c : ℕ) =>
    [cEnt z.1.1 z.1.2.1 (z.1.2.2.1 * z.1.2.2.2.1) z.1.2.2.2.2.1 z.1.2.2.2.2.2
      (c + z.1.2.2.2.1 * z.2)]) hr2 ?_
  have h := cEnt_polyTime' (enc := encPair (encPair encCP encUnary) encUnary)
    (p := fun w => w.1.1.1) (d0 := fun w => w.1.1.2.1)
    (n := fun w => w.1.1.2.2.1 * w.1.1.2.2.2.1)
    (v := fun w => w.1.1.2.2.2.2.1) (T := fun w => w.1.1.2.2.2.2.2)
    (j := fun w => w.2 + w.1.1.2.2.2.1 * w.1.2)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  polytime

/-! ### The degree-2 instance -/

/-- The module `A₁ ⊕ (V₂ ⊗ V₃)` in tuple form. -/
def shape2T : List (List (ℕ × Bool × ℕ)) := [[(0, true, 0)], [(1, false, 0), (2, false, 0)]]

/-- `dim A₁ + dim V₂ · dim V₃` from the list of dimensions. -/
def nn (ds : List ℕ) : ℕ :=
  GroupIso.ThreeTensor.TTI2.natAt ds 0 +
    GroupIso.ThreeTensor.TTI2.natAt ds 1 * GroupIso.ThreeTensor.TTI2.natAt ds 2

/-- The zero translations. -/
def cList (gens : List (List ℕ)) (n : ℕ) : List FVec := gens.map fun _ => zeroV n

/-- The source or target vector `(w, C_w(F))`. -/
def xv (p : ℕ) (ds : List ℕ) (w F : FVec) : FVec :=
  vec2 p (GroupIso.ThreeTensor.TTI2.natAt ds 0) w (cV p (GroupIso.ThreeTensor.TTI2.natAt ds 0)
    (GroupIso.ThreeTensor.TTI2.natAt ds 1) (GroupIso.ThreeTensor.TTI2.natAt ds 2) w F)

/-- The degree-2 instance of a marked contraction, in tuple form. -/
def inst2T (t : QTMTInst.Tuple) (v w : FVec) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, shape2T, [], unitRows (nn t.2.2.2.1),
    cList t.2.2.1 (nn t.2.2.2.1), xv t.1.1 t.2.2.2.1 v t.2.2.2.2.2.2.2.2.2.1,
    xv t.1.1 t.2.2.2.1 w t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2)

theorem inst2_eq (I : QTMTInst) (v w : FVec) :
    inst2 I v w = QTMTInst.equivTuple.symm (inst2T (QTMTInst.equivTuple I) v w) := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  simp [inst2T, inst2, QTMTInst.equivTuple, shape2, shape2T, QTMTInst.d, nn, cList, xv,
    GroupIso.ThreeTensor.TTI2.natAt]

theorem zeroV_polyTime : ComputableInPolyTime zeroV encUnary QTMTInst.encFVec := by
  unfold zeroV
  polytime

theorem vec2_polyTime : ComputableInPolyTime
    (fun q : ℕ × ℕ × FVec × FVec => vec2 q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec QTMTInst.encFVec)))
    QTMTInst.encFVec := by
  have h1 := FpLA.vecN_polyTime
  have h2 := FpLA.toFVec_polyTime
  unfold vec2
  polytime

theorem nn_polyTime : ComputableInPolyTime nn (encList encUnary) encUnary := by
  have h := GroupIso.ThreeTensor.TTI2.natAt_polyTime
  have h0 := h.comp (g := fun ds : List ℕ => (ds, 0)) (by polytime)
  have h1 := h.comp (g := fun ds : List ℕ => (ds, 1)) (by polytime)
  have h2 := h.comp (g := fun ds : List ℕ => (ds, 2)) (by polytime)
  unfold nn
  exact unary_add' h0 (unary_mul' h1 h2)

theorem cList_polyTime : ComputableInPolyTime (fun q : List (List ℕ) × ℕ => cList q.1 q.2)
    (encPair encPermLs encUnary) (encList QTMTInst.encFVec) := by
  unfold cList
  exact mapWithInput (f := fun (q : List (List ℕ) × ℕ) (_ : List ℕ) => zeroV q.2) (fst _ _)
    (zeroV_polyTime.comp ((snd _ _).comp (fst _ _)))

theorem xv_polyTime : ComputableInPolyTime
    (fun q : ℕ × List ℕ × FVec × FVec => xv q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair QTMTInst.encFVec QTMTInst.encFVec)))
    QTMTInst.encFVec := by
  have h := GroupIso.ThreeTensor.TTI2.natAt_polyTime
  have hc := cV_polyTime
  have hv := vec2_polyTime
  unfold xv
  polytime

theorem inst2T_polyTime : ComputableInPolyTime
    (fun z : QTMTInst.Tuple × FVec × FVec => inst2T z.1 z.2.1 z.2.2)
    (encPair encQT (encPair QTMTInst.encFVec QTMTInst.encFVec)) encQT := by
  have hn := nn_polyTime
  have hu := unitRows_polyTime
  have hc := cList_polyTime
  have hx := xv_polyTime
  unfold inst2T shape2T
  polytime

theorem inst2_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × FVec => inst2 z.1 z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) QTMTInst.enc := by
  have e : (fun z : QTMTInst × FVec × FVec => inst2 z.1 z.2.1 z.2.2) =
      fun z => QTMTInst.equivTuple.symm (inst2T (QTMTInst.equivTuple z.1) z.2.1 z.2.2) :=
    funext fun z => inst2_eq z.1 z.2.1 z.2.2
  rw [e]
  refine qtmtOfTuple_polyTime.comp
    (g := fun z : QTMTInst × FVec × FVec => inst2T (QTMTInst.equivTuple z.1) z.2.1 z.2.2) ?_
  exact inst2T_polyTime.comp
    (g := fun z : QTMTInst × FVec × FVec => (QTMTInst.equivTuple z.1, z.2.1, z.2.2))
    ((tuple_polyTime.comp (fst _ _)).prod (snd _ _))

theorem evalInst2_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × FVec => evalInst2 z.1 z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) EvalQTMTInst.enc := by
  have e : (fun z : QTMTInst × FVec × FVec => evalInst2 z.1 z.2.1 z.2.2) =
      fun z => EvalQTMTInst.equivTuple.symm (inst2 z.1 z.2.1 z.2.2, z.1.dims.length, cat0) := rfl
  rw [e]
  have hl : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => z.1.dims.length)
      (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) encUnary := by
    have h := GroupIso.W9Deep.qdims_polyTime
    polytime
  exact evalOfTuple_polyTime.comp
    (g := fun z : QTMTInst × FVec × FVec => (inst2 z.1 z.2.1 z.2.2, z.1.dims.length, cat0))
    (inst2_polyTime.prod (hl.prod (const _)))

/-! ### Step T1 -/

theorem marks_polyTime : ComputableInPolyTime marks QTMTInst.enc (encList QTMTInst.encFVec) :=
  allVecs_polyTime' GroupIso.W9Deep.qp_polyTime (GroupIso.W9Deep.qdk_polyTime 0)
    GroupIso.W9Deep.qbudget_polyTime

theorem rkB_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => rkB z.1 z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) encBool := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => z.1)
      (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) QTMTInst.enc := fst _ _
  have hp := GroupIso.W9Deep.qp_polyTime.comp hI
  have h0 := (GroupIso.W9Deep.qdk_polyTime 0).comp hI
  have h1 := (GroupIso.W9Deep.qdk_polyTime 1).comp hI
  have h2 := (GroupIso.W9Deep.qdk_polyTime 2).comp hI
  have hM := cM_polyTime.comp (g := fun z : QTMTInst × FVec × FVec =>
    (z.1.field.p, z.1.d 0, z.1.d 1, z.1.d 2, z.2.2, z.2.1))
    (hp.prod (h0.prod (h1.prod (h2.prod ((snd _ _).comp (snd _ _) |>.prod
      ((fst _ _).comp (snd _ _)))))))
  have hr := FpLA.rank_polyTime.comp (g := fun z : QTMTInst × FVec × FVec =>
    (z.1.field.p, z.1.d 1, z.1.d 2, cM z.1.field.p (z.1.d 0) (z.1.d 1) (z.1.d 2) z.2.2 z.2.1))
    (hp.prod (h1.prod (h2.prod hM)))
  unfold rkB
  polytime

theorem firstMark_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec => firstMark z.1 z.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) (encOption QTMTInst.encFVec) := by
  unfold firstMark
  exact findWith (test := fun q : (QTMTInst × FVec) × FVec => rkB q.1.1 q.1.2 q.2)
    (par := fun z => z) (list := fun z => marks z.1)
    (rkB_polyTime.comp (g := fun q : (QTMTInst × FVec) × FVec => (q.1.1, q.1.2, q.2))
      (by polytime)) id' (marks_polyTime.comp (fst _ _))

variable {alg2 : EvalQTMTInst → TransOut}
  (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
include halg2

theorem ansT1_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec => ansT1 alg2 z.1 z.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) (encList (encPair encPermL encPermLs)) := by
  have e : (fun z : QTMTInst × FVec => ansT1 alg2 z.1 z.2) = fun z =>
      (marks z.1).flatMap fun w => (alg2 (evalInst2 z.1 z.2 w)).elim [] fun x => [x] := by
    funext z
    rw [ansT1, List.filterMap_eq_flatMap_toList]
    congr 1
    funext w
    cases alg2 (evalInst2 z.1 z.2 w) <;> rfl
  rw [e]
  have ha : ComputableInPolyTime (fun q : (QTMTInst × FVec) × FVec =>
      alg2 (evalInst2 q.1.1 q.1.2 q.2)) (encPair (encPair QTMTInst.enc QTMTInst.encFVec)
      QTMTInst.encFVec) QTMTInst.encOut :=
    halg2.comp (evalInst2_polyTime.comp (g := fun q : (QTMTInst × FVec) × FVec =>
      (q.1.1, q.1.2, q.2)) (by polytime))
  refine flatMapWithInput (marks_polyTime.comp (fst _ _)) ?_
  exact optionElimWithInput (value := fun q : (QTMTInst × FVec) × FVec =>
      alg2 (evalInst2 q.1.1 q.1.2 q.2)) (fallback := fun _ => [])
    (body := fun _ x => [x]) ha (const _) (by polytime)

theorem cosT1_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec => cosT1 alg2 z.1 z.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) encTCore := by
  have ha := ansT1_polyTime halg2
  have hm := GroupIso.W5Deep.qm_polyTime.comp (fst QTMTInst.enc QTMTInst.encFVec)
  have hc := compress_polyTime sgT_polyTime
  have hfst : ComputableInPolyTime (fun z : QTMTInst × FVec => (ansT1 alg2 z.1 z.2).map Prod.fst)
      (encPair QTMTInst.enc QTMTInst.encFVec) encPermLs := by polytime
  have hhd : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      ((ansT1 alg2 z.1 z.2).headD ([], [])).2) (encPair QTMTInst.enc QTMTInst.encFVec)
      encPermLs := (snd _ _).comp (listHeadDWithInput ha (const _))
  have hk := hc.comp (g := fun z : QTMTInst × FVec =>
    (z.1.m, ((ansT1 alg2 z.1 z.2).headD ([], [])).2)) (hm.prod hhd)
  exact (const _).prod (hfst.prod hk)

/-- **Step T1 is computed in polynomial time** when the degree-2 algorithm is. -/
theorem t1With_polyTime : ComputableInPolyTime (t1With alg2) encCallSt (encOption encTCore) := by
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hx := GroupIso.W9Deep.qx_polyTime.comp hI
  have hy : ComputableInPolyTime (fun f : CallSt => f.1.y) encCallSt QTMTInst.encFVec := by
    have h := tuple_polyTime
    exact (show ComputableInPolyTime
      (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.2.1) _ _ by polytime).comp hI
  have fx := firstMark_polyTime.comp (g := fun f : CallSt => (f.1, f.1.x)) (hI.prod hx)
  have fy := firstMark_polyTime.comp (g := fun f : CallSt => (f.1, f.1.y)) (hI.prod hy)
  have hcos := cosT1_polyTime halg2
  unfold t1With
  refine optionElimWithInput (value := fun f : CallSt => firstMark f.1 f.1.x)
    (fallback := fun f => (firstMark f.1 f.1.y).elim none fun _ => some (some none, [], []))
    (body := fun f v => (firstMark f.1 f.1.y).elim (some (some none, [], []))
      fun _ => some (cosT1 alg2 f.1 v)) fx ?_ ?_
  · exact optionElimWithInput (value := fun f : CallSt => firstMark f.1 f.1.y) (fallback := fun _ => none)
      (body := fun _ _ => some (some none, [], [])) fy (const _) (const _)
  · refine optionElimWithInput (value := fun p : CallSt × FVec => firstMark p.1.1 p.1.1.y)
      (fallback := fun _ => some (some none, [], []))
      (body := fun p _ => some (cosT1 alg2 p.1.1 p.2)) (fy.comp (fst _ _)) (const _) ?_
    exact (optionSome _).comp (hcos.comp (g := fun q : (CallSt × FVec) × FVec => (q.1.1.1, q.1.2))
      (by polytime))

end GroupIso.W11DeepT
