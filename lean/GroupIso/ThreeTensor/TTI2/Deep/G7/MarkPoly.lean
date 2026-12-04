import GroupIso.ThreeTensor.TTI2.Deep.G7.MarkSplit
import GroupIso.ThreeTensor.TTI2.Deep.T.PolyT1
import GroupIso.GroupIsoSec.ModuleTransport.SocleAlg
import GroupIso.ThreeTensor.TTI2.Deep.G7.PolyTime

/-!
# Step G7: polynomial time of the candidate cosets of one marked vector

Not a section of the paper: the candidate cosets of one marked vector (`W13G7.cos1 alg2`,
`TTI2/Deep/G7/MarkSplit.lean`) are computed in polynomial time when the algorithm `alg2` of
`transport:degree-two-evaluation` is (`cos1_polyTime`). The marks and the candidate images are at
most `budget` vectors (`GroupIsoSec.ModAlg.allVecs`), the test of a mark is one matrix-vector
product per listed generator, and each degree-one instance is a list-level edit of the call.
-/

namespace GroupIso.W13G7

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt encQT tuple_polyTime compress compress_polyTime)
open GroupIso.Deg2.Alg2 (qtmtOfTuple_polyTime)
open GroupIso.W10DeepG2 (unitRows unitRows_polyTime evalOfTuple_polyTime)
open GroupIso.W5Deep (sgT sgT_polyTime)
open GroupIso.W11DeepT (TCore encTCore zeroV cat0 cList cList_polyTime)
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_polyTime' mulVecF mulVecF_polyTime')
open GroupIso.ThreeTensor.TTI2 (natAt natAt_polyTime)

/-! ### The argument of least dimension -/

theorem kMin_eq (I : QTMTInst) : kMin I =
    if natAt I.dims 0 ≤ natAt I.dims 1 then (if natAt I.dims 0 ≤ natAt I.dims 2 then 0 else 2)
    else (if natAt I.dims 1 ≤ natAt I.dims 2 then 1 else 2) := rfl

theorem kMin_polyTime : ComputableInPolyTime kMin QTMTInst.enc encUnary := by
  have hd := GroupIso.W9Deep.qdims_polyTime
  have h := natAt_polyTime
  have h0 := h.comp (g := fun I : QTMTInst => (I.dims, 0)) (by polytime)
  have h1 := h.comp (g := fun I : QTMTInst => (I.dims, 1)) (by polytime)
  have h2 := h.comp (g := fun I : QTMTInst => (I.dims, 2)) (by polytime)
  rw [show kMin = fun I => _ from funext kMin_eq]
  clear h hd
  polytime

/-- `dim V_k` for `k = kMin I`. -/
theorem dk_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.d (kMin I)) QTMTInst.enc
    encUnary := by
  have e : (fun I : QTMTInst => I.d (kMin I)) = fun I => natAt I.dims (kMin I) := rfl
  rw [e]
  exact natAt_polyTime.comp (g := fun I : QTMTInst => (I.dims, kMin I))
    (GroupIso.W9Deep.qdims_polyTime.prod kMin_polyTime)

theorem marksK_polyTime : ComputableInPolyTime (fun I : QTMTInst => marks1 I (kMin I))
    QTMTInst.enc (encList QTMTInst.encFVec) :=
  allVecs_polyTime' GroupIso.W9Deep.qp_polyTime dk_polyTime GroupIso.W9Deep.qbudget_polyTime

/-! ### The mark -/

theorem movedB_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec => movedB z.1 (kMin z.1) z.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) encBool := by
  have e : (fun z : QTMTInst × FVec => movedB z.1 (kMin z.1) z.2) = fun z =>
      ((z.1.reps.find? fun r => !decide (mulVecF z.1.field.p (z.1.d (kMin z.1))
        (r.getD (kMin z.1) []) z.2 = z.2))).isSome := by
    funext z
    rw [movedB]
    cases h : z.1.reps.find? fun r => !decide (mulVecF z.1.field.p (z.1.d (kMin z.1))
        (r.getD (kMin z.1) []) z.2 = z.2) with
    | none =>
      rw [List.find?_eq_none] at h
      simp only [Option.isSome_none, List.any_eq_false]
      exact h
    | some r =>
      simp only [Option.isSome_some, List.any_eq_true]
      have h' := List.find?_some h
      exact ⟨r, List.mem_of_find?_eq_some h, h'⟩
  rw [e]
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec => z.1)
      (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.enc := fst _ _
  have hr := GroupIso.W9Deep.qreps_polyTime.comp hI
  have ht : ComputableInPolyTime (fun q : (QTMTInst × FVec) × List FMat =>
      !decide (mulVecF q.1.1.field.p (q.1.1.d (kMin q.1.1)) (q.2.getD (kMin q.1.1) []) q.1.2 =
        q.1.2))
      (encPair (encPair QTMTInst.enc QTMTInst.encFVec) (encList QTMTInst.encFMat)) encBool := by
    have hI2 : ComputableInPolyTime (fun q : (QTMTInst × FVec) × List FMat => q.1.1)
        (encPair (encPair QTMTInst.enc QTMTInst.encFVec) (encList QTMTInst.encFMat))
        QTMTInst.enc := (fst _ _).comp (fst _ _)
    have hp := GroupIso.W9Deep.qp_polyTime.comp hI2
    have hd := dk_polyTime.comp hI2
    have hk := kMin_polyTime.comp hI2
    have hA : ComputableInPolyTime (fun q : (QTMTInst × FVec) × List FMat =>
        q.2.getD (kMin q.1.1) [])
        (encPair (encPair QTMTInst.enc QTMTInst.encFVec) (encList QTMTInst.encFMat))
        QTMTInst.encFMat := by
      clear hp hd hI2
      polytime
    have hm := mulVecF_polyTime' hp hd hA ((snd _ _).comp (fst _ _))
    clear hI2 hA hp hd hk
    polytime
  have hf := findWith (test := fun q : (QTMTInst × FVec) × List FMat =>
      !decide (mulVecF q.1.1.field.p (q.1.1.d (kMin q.1.1)) (q.2.getD (kMin q.1.1) []) q.1.2 =
        q.1.2)) (par := fun z => z) (list := fun z : QTMTInst × FVec => z.1.reps) ht id' hr
  clear ht hI
  polytime

theorem findMark_polyTime : ComputableInPolyTime
    (fun I : QTMTInst => (marks1 I (kMin I)).find? (movedB I (kMin I)))
    QTMTInst.enc (encOption QTMTInst.encFVec) :=
  findWith (test := fun q : QTMTInst × FVec => movedB q.1 (kMin q.1) q.2)
    (par := fun I => I) (list := fun I => marks1 I (kMin I)) movedB_polyTime id' marksK_polyTime

theorem mark1_polyTime : ComputableInPolyTime mark1 QTMTInst.enc QTMTInst.encFVec := by
  have h := findMark_polyTime
  have e : mark1 = fun I => ((marks1 I (kMin I)).find? (movedB I (kMin I))).getD [] := rfl
  rw [e]
  polytime

/-! ### The degree-one instance -/

/-- The source or target vector of `V_k`. -/
def xv1 (p n : ℕ) (w : FVec) : FVec := FpLA.toFVec (FpLA.vecN p n w)

/-- The degree-one instance of a marked vector, in tuple form. -/
def inst1T (t : QTMTInst.Tuple) (k : ℕ) (v w : FVec) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, [[(k, false, 0)]], [],
    unitRows (natAt t.2.2.2.1 k), cList t.2.2.1 (natAt t.2.2.2.1 k),
    xv1 t.1.1 (natAt t.2.2.2.1 k) v, xv1 t.1.1 (natAt t.2.2.2.1 k) w,
    t.2.2.2.2.2.2.2.2.2.2.2)

theorem inst1_eq (I : QTMTInst) (k : ℕ) (v w : FVec) :
    inst1 I k v w = QTMTInst.equivTuple.symm (inst1T (QTMTInst.equivTuple I) k v w) := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  simp [inst1T, inst1, QTMTInst.equivTuple, shape1, QTMTInst.d, cList, xv1, natAt]

theorem xv1_polyTime : ComputableInPolyTime (fun q : ℕ × ℕ × FVec => xv1 q.1 q.2.1 q.2.2)
    (encPair encUnary (encPair encUnary QTMTInst.encFVec)) QTMTInst.encFVec := by
  have h1 := FpLA.vecN_polyTime
  have h2 := FpLA.toFVec_polyTime
  unfold xv1
  polytime

theorem inst1T_polyTime : ComputableInPolyTime
    (fun z : QTMTInst.Tuple × ℕ × FVec × FVec => inst1T z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair encQT (encPair encUnary (encPair QTMTInst.encFVec QTMTInst.encFVec))) encQT := by
  have hn := natAt_polyTime
  have hu := unitRows_polyTime
  have hc := cList_polyTime
  have hx := xv1_polyTime
  unfold inst1T
  polytime

theorem inst1_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × ℕ × FVec × FVec => inst1 z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair QTMTInst.enc (encPair encUnary (encPair QTMTInst.encFVec QTMTInst.encFVec)))
    QTMTInst.enc := by
  have e : (fun z : QTMTInst × ℕ × FVec × FVec => inst1 z.1 z.2.1 z.2.2.1 z.2.2.2) =
      fun z => QTMTInst.equivTuple.symm
        (inst1T (QTMTInst.equivTuple z.1) z.2.1 z.2.2.1 z.2.2.2) :=
    funext fun z => inst1_eq z.1 z.2.1 z.2.2.1 z.2.2.2
  rw [e]
  refine qtmtOfTuple_polyTime.comp
    (g := fun z : QTMTInst × ℕ × FVec × FVec =>
      inst1T (QTMTInst.equivTuple z.1) z.2.1 z.2.2.1 z.2.2.2) ?_
  exact inst1T_polyTime.comp
    (g := fun z : QTMTInst × ℕ × FVec × FVec =>
      (QTMTInst.equivTuple z.1, z.2.1, z.2.2.1, z.2.2.2))
    ((tuple_polyTime.comp (fst _ _)).prod (snd _ _))

theorem evalInst1_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × ℕ × FVec × FVec => evalInst1 z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair QTMTInst.enc (encPair encUnary (encPair QTMTInst.encFVec QTMTInst.encFVec)))
    EvalQTMTInst.enc := by
  have e : (fun z : QTMTInst × ℕ × FVec × FVec => evalInst1 z.1 z.2.1 z.2.2.1 z.2.2.2) =
      fun z => EvalQTMTInst.equivTuple.symm
        (inst1 z.1 z.2.1 z.2.2.1 z.2.2.2, z.1.dims.length, cat0) := rfl
  rw [e]
  have hl : ComputableInPolyTime (fun z : QTMTInst × ℕ × FVec × FVec => z.1.dims.length)
      (encPair QTMTInst.enc (encPair encUnary (encPair QTMTInst.encFVec QTMTInst.encFVec)))
      encUnary := by
    have h := GroupIso.W9Deep.qdims_polyTime
    polytime
  exact evalOfTuple_polyTime.comp
    (g := fun z : QTMTInst × ℕ × FVec × FVec =>
      (inst1 z.1 z.2.1 z.2.2.1 z.2.2.2, z.1.dims.length, cat0))
    (inst1_polyTime.prod (hl.prod (const _)))

/-! ### The candidate cosets -/

variable {alg2 : EvalQTMTInst → TransOut}
  (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
include halg2

theorem ans1_polyTime : ComputableInPolyTime
    (fun I : QTMTInst => ans1 alg2 I (kMin I) (mark1 I))
    QTMTInst.enc (encList (encPair encPermL encPermLs)) := by
  have e : (fun I : QTMTInst => ans1 alg2 I (kMin I) (mark1 I)) = fun I =>
      (marks1 I (kMin I)).flatMap fun w =>
        (alg2 (evalInst1 I (kMin I) (mark1 I) w)).elim [] fun x => [x] := by
    funext I
    rw [ans1, List.filterMap_eq_flatMap_toList]
    congr 1
    funext w
    cases alg2 (evalInst1 I (kMin I) (mark1 I) w) <;> rfl
  rw [e]
  have ha : ComputableInPolyTime (fun q : QTMTInst × FVec =>
      alg2 (evalInst1 q.1 (kMin q.1) (mark1 q.1) q.2))
      (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.encOut :=
    halg2.comp (evalInst1_polyTime.comp (g := fun q : QTMTInst × FVec =>
      (q.1, kMin q.1, mark1 q.1, q.2))
      ((fst _ _).prod ((kMin_polyTime.comp (fst _ _)).prod
        ((mark1_polyTime.comp (fst _ _)).prod (snd _ _)))))
  refine flatMapWithInput marksK_polyTime ?_
  exact optionElimWithInput (value := fun q : QTMTInst × FVec =>
      alg2 (evalInst1 q.1 (kMin q.1) (mark1 q.1) q.2)) (fallback := fun _ => [])
    (body := fun _ x => [x]) ha (const _) (by polytime)

/-- **The candidate cosets of one marked vector are computed in polynomial time** when the
algorithm of `transport:degree-two-evaluation` is. -/
theorem cos1_polyTime : ComputableInPolyTime (cos1 alg2) QTMTInst.enc encTCore := by
  have ha := ans1_polyTime halg2
  have hm := GroupIso.W5Deep.qm_polyTime
  have hc := compress_polyTime sgT_polyTime
  have hfst : ComputableInPolyTime (fun I : QTMTInst => (ans1 alg2 I (kMin I) (mark1 I)).map
      Prod.fst) QTMTInst.enc encPermLs := by polytime
  have hhd : ComputableInPolyTime (fun I : QTMTInst =>
      ((ans1 alg2 I (kMin I) (mark1 I)).headD ([], [])).2) QTMTInst.enc encPermLs :=
    (snd _ _).comp (listHeadDWithInput ha (const _))
  have hk := hc.comp (g := fun I : QTMTInst =>
    (I.m, ((ans1 alg2 I (kMin I) (mark1 I)).headD ([], [])).2)) (hm.prod hhd)
  exact (const _).prod (hfst.prod hk)

/-- **The remaining alternatives by one marked vector** (`core1 alg2 g`): the local output of the
candidate cosets of the mark, with trivial fibres. -/
noncomputable def core1 (alg2 : EvalQTMTInst → TransOut) (g : CallSt) :
    Option CallSt × GroupIso.ThreeTensor.TTI.TLoc :=
  (none, GroupIso.W11DeepT.locOf g (cos1 alg2 g.1))

omit halg2 in
theorem core1_eq (alg2 : EvalQTMTInst → TransOut) (g : CallSt) :
    core1 alg2 g = (none, GroupIso.W11DeepT.locOf g (cos1 alg2 g.1)) := rfl

theorem core1_polyTime : ComputableInPolyTime (core1 alg2) encCallSt GroupIso.W12G7.encCore := by
  have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hc := (cos1_polyTime halg2).comp hI
  have hl := GroupIso.W11DeepT.locOf_polyTime.comp
    (g := fun g : CallSt => (g, cos1 alg2 g.1)) (id'.prod hc)
  exact (const _).prod hl

end GroupIso.W13G7
