import GroupIso.Deg2.Alg3.LblPT2
import GroupIso.Deg2.Alg2.FibPolyTime

/-!
# The label projection of a call: polynomial time

The child call state `lblCall r g i S` of a label projection (`rewrite:step-evaluate`) is computed in
polynomial time (`lblCall_polyTime`). Its instance is assembled through the tuple form of
instances (`lblTup`, `basTupT`), from the certificates of the plan in `Deg2/Alg3/LblPT1.lean` and
`Deg2/Alg3/LblPT2.lean`; `b` is the length of the concatenated label lists of
`Stab.lblsOf`.
-/

namespace GroupIso.Deg2.Alg3.LPT

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 Turing.MultiTapeTM
open ComputableInPolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

/-- The inputs `(g, i, S)` of a label projection. -/
noncomputable abbrev encIn : CallSt × ℕ × List (ℕ × ℕ) ↪ List Bool :=
  encPair encCallSt (encPair encUnary encLbls)

theorem lblData_eq (g : CallSt) : lblData g = ((QTMTInst.equivTuple g.1).2.2.2.2.2.1, g.2.2.2.2.1,
    (QTMTInst.equivTuple g.1).2.2.2.1, g.2.1, g.2.2.1) := rfl

theorem lblData_pt : ComputableInPolyTime lblData encCallSt encLD := by
  have h := tupleC_polyTime
  rw [show lblData = fun g : CallSt => ((QTMTInst.equivTuple g.1).2.2.2.2.2.1, g.2.2.2.2.1,
    (QTMTInst.equivTuple g.1).2.2.2.1, g.2.1, g.2.2.1) from funext lblData_eq]
  polytime

@[fun_prop]
theorem lblData_pt' {g : γ → CallSt} (hg : ComputableInPolyTime g enc encCallSt) :
    ComputableInPolyTime (fun a => lblData (g a)) enc encLD :=
  lblData_pt.comp hg

theorem selV_pt : ComputableInPolyTime (fun q : List ℕ × FVec => selV q.1 q.2)
    (encPair (encList encUnary) QTMTInst.encFVec) QTMTInst.encFVec := by
  unfold selV; polytime

@[fun_prop]
theorem selV_pt' {sl : γ → List ℕ} {v : γ → FVec} (hsl : ComputableInPolyTime sl enc (encList encUnary))
    (hv : ComputableInPolyTime v enc QTMTInst.encFVec) :
    ComputableInPolyTime (fun a => selV (sl a) (v a)) enc QTMTInst.encFVec :=
  selV_pt.comp (g := fun a => (sl a, v a)) (hsl.prod hv)

/-- The selected coordinates of each listed vector. -/
def selVs (sl : List ℕ) (vs : List FVec) : List FVec := vs.map (selV sl)

theorem selVs_pt : ComputableInPolyTime (fun q : List ℕ × List FVec => selVs q.1 q.2)
    (encPair (encList encUnary) (encList QTMTInst.encFVec)) (encList QTMTInst.encFVec) := by
  have h : ComputableInPolyTime (fun q : List ℕ × List FVec => q.2.map fun v => selV q.1 v)
      (encPair (encList encUnary) (encList QTMTInst.encFVec)) (encList QTMTInst.encFVec) :=
    mapWith (f := fun p : List ℕ × FVec => selV p.1 p.2) selV_pt (fst _ _) (snd _ _)
  exact h

@[fun_prop]
theorem selVs_pt' {sl : γ → List ℕ} {vs : γ → List FVec}
    (hsl : ComputableInPolyTime sl enc (encList encUnary))
    (hv : ComputableInPolyTime vs enc (encList QTMTInst.encFVec)) :
    ComputableInPolyTime (fun a => selVs (sl a) (vs a)) enc (encList QTMTInst.encFVec) :=
  selVs_pt.comp (g := fun a => (sl a, vs a)) (hsl.prod hv)

theorem capOf_eq (g : CallSt) : capOf g = (QTMTInst.equivTuple g.1).2.2.2.2.2.2.2.2.2.1.length + 1 :=
  rfl

theorem capOf_pt : ComputableInPolyTime capOf encCallSt encUnary := by
  have h := tupleC_polyTime
  rw [show capOf = fun g : CallSt => (QTMTInst.equivTuple g.1).2.2.2.2.2.2.2.2.2.1.length + 1 from
    funext capOf_eq]
  polytime

/-- The tuple form of the label projection `lblInst`. -/
def lblTup (g : CallSt) (i : ℕ) (S : List (ℕ × ℕ)) : QTMTInst.Tuple :=
  ((QTMTInst.equivTuple g.1).1, (QTMTInst.equivTuple g.1).2.1, (QTMTInst.equivTuple g.1).2.2.1,
    newDims (lblData g) i S, newReps (lblData g) i S (QTMTInst.equivTuple g.1).2.2.2.2.1,
    newShapeT (lblData g) i S,
    selVs (srcList (lblData g) i S (capOf g)) (QTMTInst.equivTuple g.1).2.2.2.2.2.2.1,
    selVs (srcList (lblData g) i S (capOf g)) (QTMTInst.equivTuple g.1).2.2.2.2.2.2.2.1,
    selVs (srcList (lblData g) i S (capOf g)) (QTMTInst.equivTuple g.1).2.2.2.2.2.2.2.2.1,
    selV (srcList (lblData g) i S (capOf g)) (QTMTInst.equivTuple g.1).2.2.2.2.2.2.2.2.2.1,
    selV (srcList (lblData g) i S (capOf g)) (QTMTInst.equivTuple g.1).2.2.2.2.2.2.2.2.2.2.1,
    (QTMTInst.equivTuple g.1).2.2.2.2.2.2.2.2.2.2.2)

theorem lblInst_eq (g : CallSt) (i : ℕ) (S : List (ℕ × ℕ)) :
    lblInst g i S = QTMTInst.equivTuple.symm (lblTup g i S) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := g
  rfl

theorem lblTup_pt : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => lblTup q.1 q.2.1 q.2.2)
    encIn encQT := by
  have h : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => QTMTInst.equivTuple q.1.1)
      encIn encQT := tupleC_polyTime.comp (fst _ _)
  have h2 : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => capOf q.1) encIn encUnary :=
    capOf_pt.comp (fst _ _)
  have h3 : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => lblData q.1) encIn encLD :=
    lblData_pt.comp (fst _ _)
  unfold lblTup
  polytime

/-- Bases of `N` and `P`, on tuples. -/
def basTupT (t : QTMTInst.Tuple) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    FpLA.spanBasis t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.2.2.2.1,
    FpLA.spanBasis t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2)

theorem basTupT_pt : ComputableInPolyTime basTupT encQT encQT := by
  have := FpLA.spanBasis_polyTime
  unfold basTupT
  polytime

theorem lblInstB_eq (g : CallSt) (i : ℕ) (S : List (ℕ × ℕ)) :
    lblInstB g i S = QTMTInst.equivTuple.symm (basTupT (lblTup g i S)) := by
  apply QTMTInst.equivTuple.injective
  rw [Equiv.apply_symm_apply, ← Equiv.apply_symm_apply QTMTInst.equivTuple (lblTup g i S),
    ← lblInst_eq]
  rfl

theorem lblInstB_pt : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) =>
    lblInstB q.1 q.2.1 q.2.2) encIn QTMTInst.enc := by
  have e : (fun q : CallSt × ℕ × List (ℕ × ℕ) => lblInstB q.1 q.2.1 q.2.2) =
      fun q => QTMTInst.equivTuple.symm (basTupT (lblTup q.1 q.2.1 q.2.2)) :=
    funext fun q => lblInstB_eq q.1 q.2.1 q.2.2
  rw [e]
  exact qtmtOfTuple_polyTime.comp (basTupT_pt.comp lblTup_pt)

theorem lblBook0_pt : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) =>
    lblBook0 q.1 q.2.1 q.2.2) encIn encBook := by
  unfold lblBook0 origDim
  polytime

theorem bnumC_pt (r : ℕ) : ComputableInPolyTime (bnumC r) encCallSt encUnary := by
  have h := Stab.lblsOf_polyTime r
  exact (length_list (encPair encUnary encUnary)).comp ((flatten (encPair encUnary encUnary)).comp h)

end GroupIso.Deg2.Alg3.LPT

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 Turing.MultiTapeTM

/-- **The label projection runs in polynomial time.** -/
theorem lblCall_polyTime (r : ℕ) :
    ComputableInPolyTime (fun x : CallSt × ℕ × List (ℕ × ℕ) => lblCall r x.1 x.2.1 x.2.2)
      (encPair encCallSt (encPair encUnary (encList (encPair encUnary encUnary)))) encCallSt := by
  have h1 := LPT.lblInstB_pt
  have h2 := LPT.lblBook0_pt
  have h3 := LPT.bnumC_pt r
  have h4 : ComputableInPolyTime (fun x : CallSt × ℕ × List (ℕ × ℕ) =>
      bnumC r (lblInstB x.1 x.2.1 x.2.2, lblBook0 x.1 x.2.1 x.2.2))
      (encPair encCallSt (encPair encUnary (encList (encPair encUnary encUnary)))) encUnary :=
    h3.comp (g := fun x : CallSt × ℕ × List (ℕ × ℕ) =>
      (lblInstB x.1 x.2.1 x.2.2, lblBook0 x.1 x.2.1 x.2.2)) (h1.prod h2)
  clear h3
  unfold lblCall origDim
  polytime

end GroupIso.Deg2.Alg3
