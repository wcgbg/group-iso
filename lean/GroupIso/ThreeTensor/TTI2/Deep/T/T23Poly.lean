import GroupIso.ThreeTensor.TTI2.Deep.T.T23Cos
import GroupIso.ThreeTensor.TTI2.Deep.T.PolyT1

/-!
# Step T2: polynomial time

Not a section of the paper: the cosets of a triple (`cosT2 alg2`) are computed in polynomial time
when the algorithm `alg2` of `transport:degree-two-evaluation` is (`cosT2_polyTime`). The triples
are at most `budget³` listed vectors (`triples`), and each degree-2 instance is a list-level edit
of the call (`inst6`).
-/

namespace GroupIso.W14T23

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (EvalQTMTInst CataloguePres)
open GroupIso.Deg2.Alg (CallSt encCallSt encQT tuple_polyTime compress compress_polyTime)
open GroupIso.Deg2.Alg2 (qtmtOfTuple_polyTime)
open GroupIso.W10DeepG2 (unitRows unitRows_polyTime evalOfTuple_polyTime)
open GroupIso.W5Deep (sgT sgT_polyTime)
open GroupIso.W11DeepT (TCore encTCore marks marks_polyTime vec2 cV zeroV cat0 vec2_polyTime
  cV_polyTime zeroV_polyTime)

/-- The degree-2 module of a triple, in tuple form. -/
def shape6T : List (List (ℕ × Bool × ℕ)) :=
  [[(0, true, 0)], [(1, false, 0), (2, false, 0)], [(0, true, 0)], [(1, false, 0), (2, false, 0)],
    [(0, true, 0)], [(1, false, 0), (2, false, 0)]]

/-- `3 (dim A₁ + dim V₂ · dim V₃)` from the list of dimensions. -/
def nn6 (ds : List ℕ) : ℕ := 3 * GroupIso.W11DeepT.nn ds

/-- The source or target vector of a triple. -/
def xv6 (p : ℕ) (ds : List ℕ) (F : FVec) (u : FVec × FVec × FVec) : FVec :=
  vec6 p (GroupIso.ThreeTensor.TTI2.natAt ds 0) (GroupIso.ThreeTensor.TTI2.natAt ds 1)
    (GroupIso.ThreeTensor.TTI2.natAt ds 2) F u u

/-- The degree-2 instance of a triple, in tuple form. -/
def inst6T (t : QTMTInst.Tuple) (v w : FVec × FVec × FVec) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, shape6T, [], unitRows (nn6 t.2.2.2.1),
    GroupIso.W11DeepT.cList t.2.2.1 (nn6 t.2.2.2.1), xv6 t.1.1 t.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1 v,
    xv6 t.1.1 t.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.1 w, t.2.2.2.2.2.2.2.2.2.2.2)

theorem inst6_eq (I : QTMTInst) (v w : FVec × FVec × FVec) :
    inst6 I v w = QTMTInst.equivTuple.symm (inst6T (QTMTInst.equivTuple I) v w) := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  simp [inst6T, inst6, QTMTInst.equivTuple, shape6, shape6T, GroupIso.W11DeepT.shape2,
    QTMTInst.d, nn6, GroupIso.W11DeepT.nn, GroupIso.W11DeepT.cList, xv6,
    GroupIso.ThreeTensor.TTI2.natAt]

theorem vec6_polyTime : ComputableInPolyTime
    (fun q : (ℕ × ℕ × ℕ × ℕ) × FVec × (FVec × FVec × FVec) =>
      vec6 q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2 q.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec
        QTMTInst.encFVec)))) QTMTInst.encFVec := by
  have hc := cV_polyTime
  have hv := vec2_polyTime
  unfold vec6
  polytime

theorem xv6_polyTime : ComputableInPolyTime
    (fun q : ℕ × List ℕ × FVec × (FVec × FVec × FVec) => xv6 q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair QTMTInst.encFVec
      (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec))))) QTMTInst.encFVec := by
  have h := GroupIso.ThreeTensor.TTI2.natAt_polyTime
  have hv := vec6_polyTime
  unfold xv6
  polytime

theorem inst6T_polyTime : ComputableInPolyTime
    (fun z : QTMTInst.Tuple × (FVec × FVec × FVec) × (FVec × FVec × FVec) => inst6T z.1 z.2.1 z.2.2)
    (encPair encQT (encPair (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec))
      (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec)))) encQT := by
  have hn := GroupIso.W11DeepT.nn_polyTime
  have hu := unitRows_polyTime
  have hc := GroupIso.W11DeepT.cList_polyTime
  have hx := xv6_polyTime
  unfold inst6T shape6T nn6
  polytime

theorem inst6_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) => inst6 z.1 z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec
      QTMTInst.encFVec)) (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec))))
    QTMTInst.enc := by
  have e : (fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) => inst6 z.1 z.2.1 z.2.2) =
      fun z => QTMTInst.equivTuple.symm (inst6T (QTMTInst.equivTuple z.1) z.2.1 z.2.2) :=
    funext fun z => inst6_eq z.1 z.2.1 z.2.2
  rw [e]
  refine qtmtOfTuple_polyTime.comp
    (g := fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) =>
      inst6T (QTMTInst.equivTuple z.1) z.2.1 z.2.2) ?_
  exact inst6T_polyTime.comp
    (g := fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) =>
      (QTMTInst.equivTuple z.1, z.2.1, z.2.2))
    ((tuple_polyTime.comp (fst _ _)).prod (snd _ _))

theorem evalInst6_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) => evalInst6 z.1 z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec
      QTMTInst.encFVec)) (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec))))
    EvalQTMTInst.enc := by
  have e : (fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) =>
      evalInst6 z.1 z.2.1 z.2.2) = fun z =>
      EvalQTMTInst.equivTuple.symm (inst6 z.1 z.2.1 z.2.2, z.1.dims.length, cat0) := rfl
  rw [e]
  have hl : ComputableInPolyTime
      (fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) => z.1.dims.length)
      (encPair QTMTInst.enc (encPair (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec
        QTMTInst.encFVec)) (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec))))
      encUnary := by
    have h := GroupIso.W9Deep.qdims_polyTime
    polytime
  exact evalOfTuple_polyTime.comp
    (g := fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) =>
      (inst6 z.1 z.2.1 z.2.2, z.1.dims.length, cat0))
    (inst6_polyTime.prod (hl.prod (const _)))

theorem triples_polyTime : ComputableInPolyTime triples QTMTInst.enc
    (encList (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec))) := by
  have hm := marks_polyTime
  unfold triples
  refine flatMapWithInput hm ?_
  refine flatMapWithInput (hm.comp (fst _ _)) ?_
  exact mapWithInput (f := fun (q : (QTMTInst × FVec) × FVec) (c : FVec) => (q.1.2, q.2, c))
    (hm.comp ((fst _ _).comp (fst _ _))) (by polytime)

variable {alg2 : EvalQTMTInst → TransOut}
  (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
include halg2

theorem ansT2_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × (FVec × FVec × FVec) => ansT2 alg2 z.1 z.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec)))
    (encList (encPair encPermL encPermLs)) := by
  have e : (fun z : QTMTInst × (FVec × FVec × FVec) => ansT2 alg2 z.1 z.2) = fun z =>
      (triples z.1).flatMap fun S' => (alg2 (evalInst6 z.1 z.2 S')).elim [] fun x => [x] := by
    funext z
    rw [ansT2, List.filterMap_eq_flatMap_toList]
    congr 1
    funext S'
    cases alg2 (evalInst6 z.1 z.2 S') <;> rfl
  rw [e]
  have ha : ComputableInPolyTime
      (fun q : (QTMTInst × (FVec × FVec × FVec)) × (FVec × FVec × FVec) =>
        alg2 (evalInst6 q.1.1 q.1.2 q.2))
      (encPair (encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec
        QTMTInst.encFVec))) (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec)))
      QTMTInst.encOut :=
    halg2.comp (evalInst6_polyTime.comp
      (g := fun q : (QTMTInst × (FVec × FVec × FVec)) × (FVec × FVec × FVec) =>
        (q.1.1, q.1.2, q.2)) (by polytime))
  refine flatMapWithInput (triples_polyTime.comp (fst _ _)) ?_
  exact optionElimWithInput (value := fun q : (QTMTInst × (FVec × FVec × FVec)) ×
      (FVec × FVec × FVec) => alg2 (evalInst6 q.1.1 q.1.2 q.2)) (fallback := fun _ => [])
    (body := fun _ x => [x]) ha (const _) (by polytime)

/-- **The cosets of Step T2 are computed in polynomial time** when the degree-2 algorithm is. -/
theorem cosT2_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × (FVec × FVec × FVec) => cosT2 alg2 z.1 z.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec)))
    encTCore := by
  have ha := ansT2_polyTime halg2
  have hm := GroupIso.W5Deep.qm_polyTime.comp
    (fst QTMTInst.enc (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec)))
  have hc := compress_polyTime sgT_polyTime
  have hfst : ComputableInPolyTime (fun z : QTMTInst × (FVec × FVec × FVec) =>
      (ansT2 alg2 z.1 z.2).map Prod.fst)
      (encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec)))
      encPermLs := by polytime
  have hhd : ComputableInPolyTime (fun z : QTMTInst × (FVec × FVec × FVec) =>
      ((ansT2 alg2 z.1 z.2).headD ([], [])).2)
      (encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec)))
      encPermLs := (snd _ _).comp (listHeadDWithInput ha (const _))
  have hk := hc.comp (g := fun z : QTMTInst × (FVec × FVec × FVec) =>
    (z.1.m, ((ansT2 alg2 z.1 z.2).headD ([], [])).2)) (hm.prod hhd)
  exact (const _).prod (hfst.prod hk)

end GroupIso.W14T23
