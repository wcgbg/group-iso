import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.Inst
import GroupIso.ThreeTensor.TTI2.Deep.T.T23Poly

/-!
# Step T3(b): polynomial time of the degree-2 instance of a list of pairs

Not a section of the paper: the degree-2 instance `instK I us ws` of a list of pairs is a
list-level edit of the call, computed in polynomial time (`evalInstK_polyTime`), as for the triple
instance of Step T2 (`W14T23.evalInst6_polyTime`).
-/

namespace GroupIso.W16T3b

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (encQT tuple_polyTime)
open GroupIso.Deg2.Alg2 (qtmtOfTuple_polyTime)
open GroupIso.W10DeepG2 (unitRows unitRows_polyTime evalOfTuple_polyTime)
open GroupIso.W11DeepT (shape2 shape2T vec2 cV cat0 nn cList xv nn_polyTime cList_polyTime
  xv_polyTime)

/-- The module `(A₁ ⊕ (V₂ ⊗ V₃))^k` in tuple form. -/
def shapeKT (k : ℕ) : List (List (ℕ × Bool × ℕ)) := (List.range k).flatMap fun _ => shape2T

theorem shapeKT_succ (k : ℕ) : shapeKT (k + 1) = shape2T ++ shapeKT k := by
  rw [shapeKT, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  rfl

theorem shapeKT_map (k : ℕ) :
    (shapeKT k).map (List.map fun f => (⟨f.1, f.2.1, f.2.2⟩ : Factor)) = shapeK k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [shapeKT_succ, List.map_append, ih]
    rfl

/-- The listed source or target vector of a list of pairs, from the list of dimensions. -/
def xvK (p : ℕ) (ds : List ℕ) (F : FVec) (us : List FVec) : FVec :=
  us.flatMap fun u => xv p ds u F

theorem vecK_eq_flatMap (p d0 d1 d2 : ℕ) (T : FVec) (us : List FVec) :
    vecK p d0 d1 d2 T us = us.flatMap fun u => vec2 p d0 u (cV p d0 d1 d2 u T) := by
  induction us with
  | nil => rfl
  | cons u us ih => rw [vecK, ih, List.flatMap_cons]

/-- The degree-2 instance of a list of pairs, in tuple form. -/
def instKT (t : QTMTInst.Tuple) (us ws : List FVec) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, shapeKT us.length, [],
    unitRows (us.length * nn t.2.2.2.1), cList t.2.2.1 (us.length * nn t.2.2.2.1),
    xvK t.1.1 t.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1 us,
    xvK t.1.1 t.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.1 (normL us.length ws), t.2.2.2.2.2.2.2.2.2.2.2)

theorem instK_eq (I : QTMTInst) (us ws : List FVec) :
    instK I us ws = QTMTInst.equivTuple.symm (instKT (QTMTInst.equivTuple I) us ws) := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  simp only [instK, instKT, QTMTInst.equivTuple, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
    shapeKT_map, vecK_eq_flatMap, xvK, xv, QTMTInst.d, nn, cList, GroupIso.ThreeTensor.TTI2.natAt]

theorem xvK_polyTime : ComputableInPolyTime
    (fun q : ℕ × List ℕ × FVec × List FVec => xvK q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair QTMTInst.encFVec
      (encList QTMTInst.encFVec)))) QTMTInst.encFVec := by
  have hx := xv_polyTime
  unfold xvK
  refine flatMapWithInput (f := fun (q : ℕ × List ℕ × FVec × List FVec) (u : FVec) =>
    xv q.1 q.2.1 u q.2.2.1) ((snd _ _).comp ((snd _ _).comp (snd _ _))) ?_
  exact hx.comp (g := fun z : (ℕ × List ℕ × FVec × List FVec) × FVec =>
    (z.1.1, z.1.2.1, z.2, z.1.2.2.1)) (by polytime)

theorem shapeKT_polyTime : ComputableInPolyTime shapeKT encUnary
    (encList (encList (encPair encUnary (encPair encBool encUnary)))) := by
  unfold shapeKT
  refine flatMapWithInput (f := fun (_ : ℕ) (_ : ℕ) => shape2T) (by polytime) ?_
  unfold shape2T
  polytime

theorem normL_polyTime : ComputableInPolyTime (fun q : ℕ × List FVec => normL q.1 q.2)
    (encPair encUnary (encList QTMTInst.encFVec)) (encList QTMTInst.encFVec) := by
  unfold normL
  refine mapWithInput (f := fun (q : ℕ × List FVec) (i : ℕ) => q.2.getD i []) (by polytime) ?_
  polytime

theorem instKT_polyTime : ComputableInPolyTime
    (fun z : QTMTInst.Tuple × List FVec × List FVec => instKT z.1 z.2.1 z.2.2)
    (encPair encQT (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec))) encQT := by
  have hn := nn_polyTime
  have hu := unitRows_polyTime
  have hc := cList_polyTime
  have hx := xvK_polyTime
  have hs := shapeKT_polyTime
  have hN := normL_polyTime
  unfold instKT
  polytime

theorem instK_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × List FVec × List FVec => instK z.1 z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec)))
    QTMTInst.enc := by
  have e : (fun z : QTMTInst × List FVec × List FVec => instK z.1 z.2.1 z.2.2) =
      fun z => QTMTInst.equivTuple.symm (instKT (QTMTInst.equivTuple z.1) z.2.1 z.2.2) :=
    funext fun z => instK_eq z.1 z.2.1 z.2.2
  rw [e]
  refine qtmtOfTuple_polyTime.comp
    (g := fun z : QTMTInst × List FVec × List FVec =>
      instKT (QTMTInst.equivTuple z.1) z.2.1 z.2.2) ?_
  exact instKT_polyTime.comp
    (g := fun z : QTMTInst × List FVec × List FVec => (QTMTInst.equivTuple z.1, z.2.1, z.2.2))
    ((tuple_polyTime.comp (fst _ _)).prod (snd _ _))

/-- **The degree-2 instance of a list of pairs is computed in polynomial time.** -/
theorem evalInstK_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × List FVec × List FVec => evalInstK z.1 z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec)))
    EvalQTMTInst.enc := by
  have e : (fun z : QTMTInst × List FVec × List FVec => evalInstK z.1 z.2.1 z.2.2) =
      fun z => EvalQTMTInst.equivTuple.symm (instK z.1 z.2.1 z.2.2, z.1.dims.length, cat0) := rfl
  rw [e]
  have hl : ComputableInPolyTime (fun z : QTMTInst × List FVec × List FVec => z.1.dims.length)
      (encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec)))
      encUnary := by
    have h := GroupIso.W9Deep.qdims_polyTime
    polytime
  exact evalOfTuple_polyTime.comp
    (g := fun z : QTMTInst × List FVec × List FVec => (instK z.1 z.2.1 z.2.2, z.1.dims.length, cat0))
    (instK_polyTime.prod (hl.prod (const _)))

end GroupIso.W16T3b
