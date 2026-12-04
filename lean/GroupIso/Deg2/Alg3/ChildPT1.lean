import GroupIso.Deg2.Alg3.ChildDefs
import GroupIso.Deg2.Alg3.LblPT

/-!
# The children of step R3: polynomial time of the pieces

Polynomial-time certificates for the pieces of the children of step R3 (`rewrite:common-algorithm`,
`Deg2/Alg3/ChildDefs.lean`): the basis of `N`, the coordinates with label in `A`, the column
matrices and linear combinations over `F_p`, the spanning lists of `span(vs) ∩ ker pr`, the moved
points, the restriction `corrCall` (through the tuple form of instances), the basis of
`(N ∩ ker pr_A) + P`, and the labels `I_i \ A`. Each helper has a certificate on the tuple of its
arguments and a composed `@[fun_prop]` form.
-/

namespace GroupIso.Deg2.Alg3.CPT

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 Turing.MultiTapeTM
open ComputableInPolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

/-! ### Linear algebra on lists -/

theorem colsAt_pt : ComputableInPolyTime (fun q : List ℕ × List FVec => colsAt q.1 q.2)
    (encPair (encList encUnary) (encList QTMTInst.encFVec)) QTMTInst.encFMat := by
  unfold colsAt; polytime

@[fun_prop]
theorem colsAt_pt' {sl : γ → List ℕ} {vs : γ → List FVec}
    (hsl : ComputableInPolyTime sl enc (encList encUnary))
    (hvs : ComputableInPolyTime vs enc (encList QTMTInst.encFVec)) :
    ComputableInPolyTime (fun a => colsAt (sl a) (vs a)) enc QTMTInst.encFMat :=
  colsAt_pt.comp (g := fun a => (sl a, vs a)) (hsl.prod hvs)

theorem lincomb_pt : ComputableInPolyTime
    (fun q : ℕ × ℕ × List FVec × FVec => lincomb q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFVec) QTMTInst.encFVec)))
    QTMTInst.encFVec := by
  unfold lincomb; polytime

@[fun_prop]
theorem lincomb_pt' {p D : γ → ℕ} {vs : γ → List FVec} {lam : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList QTMTInst.encFVec))
    (hlam : ComputableInPolyTime lam enc QTMTInst.encFVec) :
    ComputableInPolyTime (fun a => lincomb (p a) (D a) (vs a) (lam a)) enc QTMTInst.encFVec :=
  lincomb_pt.comp (g := fun a => (p a, D a, vs a, lam a)) (hp.prod (hD.prod (hvs.prod hlam)))

@[fun_prop]
theorem kernel_pt' {p n m : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun a => FpLA.kernel (p a) (n a) (m a) (A a)) enc
      (encList QTMTInst.encFVec) :=
  FpLA.kernel_polyTime.comp (g := fun a => (p a, n a, m a, A a)) (hp.prod (hn.prod (hm.prod hA)))

@[fun_prop]
theorem solve_pt' {p n m : γ → ℕ} {A : γ → FMat} {b : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc QTMTInst.encFMat)
    (hb : ComputableInPolyTime b enc QTMTInst.encFVec) :
    ComputableInPolyTime (fun a => FpLA.solve (p a) (n a) (m a) (A a) (b a)) enc
      (encOption QTMTInst.encFVec) :=
  FpLA.solve_polyTime.comp (g := fun a => ((p a, n a, m a, A a), b a))
    ((hp.prod (hn.prod (hm.prod hA))).prod hb)

@[fun_prop]
theorem spanBasis_pt' {p n : γ → ℕ} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList QTMTInst.encFVec)) :
    ComputableInPolyTime (fun a => FpLA.spanBasis (p a) (n a) (vs a)) enc
      (encList QTMTInst.encFVec) :=
  FpLA.spanBasis_polyTime.comp (g := fun a => (p a, n a, vs a)) (hp.prod (hn.prod hvs))

theorem kerCombos_pt : ComputableInPolyTime
    (fun q : ℕ × ℕ × List ℕ × List FVec => kerCombos q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encList QTMTInst.encFVec))))
    (encList QTMTInst.encFVec) := by
  unfold kerCombos; polytime

@[fun_prop]
theorem kerCombos_pt' {p D : γ → ℕ} {sl : γ → List ℕ} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hsl : ComputableInPolyTime sl enc (encList encUnary))
    (hvs : ComputableInPolyTime vs enc (encList QTMTInst.encFVec)) :
    ComputableInPolyTime (fun a => kerCombos (p a) (D a) (sl a) (vs a)) enc
      (encList QTMTInst.encFVec) :=
  kerCombos_pt.comp (g := fun a => (p a, D a, sl a, vs a)) (hp.prod (hD.prod (hsl.prod hvs)))

theorem movedV_pt : ComputableInPolyTime
    (fun q : (ℕ × ℕ × List ℕ × List FVec) × FVec => movedV q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (encPair (encPair encUnary (encPair encUnary (encPair (encList encUnary)
      (encList QTMTInst.encFVec)))) QTMTInst.encFVec) QTMTInst.encFVec := by
  unfold movedV; polytime

@[fun_prop]
theorem movedV_pt' {p D : γ → ℕ} {sl : γ → List ℕ} {ps : γ → List FVec} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hsl : ComputableInPolyTime sl enc (encList encUnary))
    (hps : ComputableInPolyTime ps enc (encList QTMTInst.encFVec))
    (hv : ComputableInPolyTime v enc QTMTInst.encFVec) :
    ComputableInPolyTime (fun a => movedV (p a) (D a) (sl a) (ps a) (v a)) enc QTMTInst.encFVec :=
  movedV_pt.comp (g := fun a => ((p a, D a, sl a, ps a), v a))
    ((hp.prod (hD.prod (hsl.prod hps))).prod hv)

/-! ### Pieces of call states -/

theorem nbOf_eq (f : CallSt) : nbOf f = FpLA.spanBasis (QTMTInst.equivTuple f.1).1.1
    (QTMTInst.equivTuple f.1).2.2.2.2.2.2.2.2.2.1.length (QTMTInst.equivTuple f.1).2.2.2.2.2.2.2.1 :=
  rfl

theorem nbOf_pt : ComputableInPolyTime nbOf encCallSt (encList QTMTInst.encFVec) := by
  have h := tupleC_polyTime
  rw [show nbOf = fun f : CallSt => FpLA.spanBasis (QTMTInst.equivTuple f.1).1.1
    (QTMTInst.equivTuple f.1).2.2.2.2.2.2.2.2.2.1.length (QTMTInst.equivTuple f.1).2.2.2.2.2.2.2.1
    from funext nbOf_eq]
  polytime

@[fun_prop]
theorem nbOf_pt' {f : γ → CallSt} (hf : ComputableInPolyTime f enc encCallSt) :
    ComputableInPolyTime (fun a => nbOf (f a)) enc (encList QTMTInst.encFVec) :=
  nbOf_pt.comp hf

theorem srcAOf_pt : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => srcAOf q.1 q.2.1 q.2.2)
    LPT.encIn (encList encUnary) := by
  have h1 : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => lblData q.1) LPT.encIn
      LPT.encLD := LPT.lblData_pt.comp (fst _ _)
  have h2 : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => capOf q.1) LPT.encIn
      encUnary := LPT.capOf_pt.comp (fst _ _)
  unfold srcAOf
  exact LPT.srcList_pt' h1 (by polytime) (by polytime) h2

@[fun_prop]
theorem srcAOf_pt' {f : γ → CallSt} {i : γ → ℕ} {A : γ → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f enc encCallSt) (hi : ComputableInPolyTime i enc encUnary)
    (hA : ComputableInPolyTime A enc LPT.encLbls) :
    ComputableInPolyTime (fun a => srcAOf (f a) (i a) (A a)) enc (encList encUnary) :=
  srcAOf_pt.comp (g := fun a => (f a, i a, A a)) (hf.prod (hi.prod hA))

theorem fieldP_pt : ComputableInPolyTime (fun f : CallSt => f.1.field.p) encCallSt encUnary := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).1.1) encCallSt _ by
    polytime)

theorem xLen_pt : ComputableInPolyTime (fun f : CallSt => f.1.x.length) encCallSt encUnary := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime
    (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.2.2.2.2.2.1.length) encCallSt _ by
    polytime)

theorem P_pt : ComputableInPolyTime (fun f : CallSt => f.1.P) encCallSt
    (encList QTMTInst.encFVec) := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime
    (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.2.2.1) encCallSt _ by polytime)

theorem faOf_pt : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => faOf q.1 q.2.1 q.2.2)
    LPT.encIn (encList QTMTInst.encFVec) := by
  have h1 : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => q.1.1.field.p) LPT.encIn
      encUnary := fieldP_pt.comp (fst _ _)
  have h2 : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => q.1.1.x.length) LPT.encIn
      encUnary := xLen_pt.comp (fst _ _)
  have h3 : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => q.1.1.P) LPT.encIn
      (encList QTMTInst.encFVec) := P_pt.comp (fst _ _)
  have h4 := srcAOf_pt
  have h5 : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => nbOf q.1) LPT.encIn
      (encList QTMTInst.encFVec) := nbOf_pt.comp (fst _ _)
  unfold faOf
  polytime

@[fun_prop]
theorem faOf_pt' {f : γ → CallSt} {i : γ → ℕ} {A : γ → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f enc encCallSt) (hi : ComputableInPolyTime i enc encUnary)
    (hA : ComputableInPolyTime A enc LPT.encLbls) :
    ComputableInPolyTime (fun a => faOf (f a) (i a) (A a)) enc (encList QTMTInst.encFVec) :=
  faOf_pt.comp (g := fun a => (f a, i a, A a)) (hf.prod (hi.prod hA))

theorem compS_eq (f : CallSt) (i : ℕ) (A : List (ℕ × ℕ)) :
    compS f i A = (Stab.lblL (Stab.nOf f) f.2.1 (Stab.blensOf f) (Stab.idxsOf f) f.2.2.2.2.1 i).filter
      fun l => !memL A l := rfl

theorem compS_pt : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => compS q.1 q.2.1 q.2.2)
    LPT.encIn LPT.encLbls := by
  have h1 : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => Stab.nOf q.1) LPT.encIn
      encUnary := Stab.nOf_polyTime.comp (fst _ _)
  have h2 : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => Stab.blensOf q.1) LPT.encIn
      (encList encUnary) := Stab.blensOf_polyTime.comp (fst _ _)
  have h3 : ComputableInPolyTime (fun q : CallSt × ℕ × List (ℕ × ℕ) => Stab.idxsOf q.1) LPT.encIn
      (encList (encList encUnary)) := Stab.idxsOf_polyTime.comp (fst _ _)
  rw [show (fun q : CallSt × ℕ × List (ℕ × ℕ) => compS q.1 q.2.1 q.2.2) = fun q =>
    (Stab.lblL (Stab.nOf q.1) q.1.2.1 (Stab.blensOf q.1) (Stab.idxsOf q.1) q.1.2.2.2.2.1 q.2.1).filter
      fun l => !memL q.2.2 l from funext fun q => compS_eq q.1 q.2.1 q.2.2]
  polytime

@[fun_prop]
theorem compS_pt' {f : γ → CallSt} {i : γ → ℕ} {A : γ → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f enc encCallSt) (hi : ComputableInPolyTime i enc encUnary)
    (hA : ComputableInPolyTime A enc LPT.encLbls) :
    ComputableInPolyTime (fun a => compS (f a) (i a) (A a)) enc LPT.encLbls :=
  compS_pt.comp (g := fun a => (f a, i a, A a)) (hf.prod (hi.prod hA))

/-- The moved translations. -/
def movedVs (p D : ℕ) (sl : List ℕ) (ps cs : List FVec) : List FVec := cs.map (movedV p D sl ps)

theorem movedVs_pt : ComputableInPolyTime
    (fun q : (ℕ × ℕ × List ℕ × List FVec) × List FVec =>
      movedVs q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (encPair (encPair encUnary (encPair encUnary (encPair (encList encUnary)
      (encList QTMTInst.encFVec)))) (encList QTMTInst.encFVec)) (encList QTMTInst.encFVec) := by
  unfold movedVs
  exact mapWith (f := fun q : (ℕ × ℕ × List ℕ × List FVec) × FVec =>
    movedV q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) movedV_pt (fst _ _) (snd _ _)

@[fun_prop]
theorem movedVs_pt' {p D : γ → ℕ} {sl : γ → List ℕ} {ps cs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hsl : ComputableInPolyTime sl enc (encList encUnary))
    (hps : ComputableInPolyTime ps enc (encList QTMTInst.encFVec))
    (hcs : ComputableInPolyTime cs enc (encList QTMTInst.encFVec)) :
    ComputableInPolyTime (fun a => movedVs (p a) (D a) (sl a) (ps a) (cs a)) enc
      (encList QTMTInst.encFVec) :=
  movedVs_pt.comp (g := fun a => ((p a, D a, sl a, ps a), cs a))
    ((hp.prod (hD.prod (hsl.prod hps))).prod hcs)

/-- The tuple form of the instance of `corrCall`. -/
def corrTup (g : CallSt) (sl : List ℕ) : QTMTInst.Tuple :=
  let t := QTMTInst.equivTuple g.1
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    kerCombos t.1.1 t.2.2.2.2.2.2.2.2.2.1.length sl t.2.2.2.2.2.2.1,
    kerCombos t.1.1 t.2.2.2.2.2.2.2.2.2.1.length sl t.2.2.2.2.2.2.2.1,
    movedVs t.1.1 t.2.2.2.2.2.2.2.2.2.1.length sl t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1,
    movedV t.1.1 t.2.2.2.2.2.2.2.2.2.1.length sl t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1,
    movedV t.1.1 t.2.2.2.2.2.2.2.2.2.1.length sl t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2)

theorem corrCall_eq (g : CallSt) (sl : List ℕ) :
    corrCall g sl = (QTMTInst.equivTuple.symm (corrTup g sl), g.2) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := g
  simp [corrCall, corrTup, movedVs, withData, QTMTInst.equivTuple, Function.comp_def]

theorem corrTup_pt : ComputableInPolyTime (fun q : CallSt × List ℕ => corrTup q.1 q.2)
    (encPair encCallSt (encList encUnary)) encQT := by
  have h : ComputableInPolyTime (fun q : CallSt × List ℕ => QTMTInst.equivTuple q.1.1)
      (encPair encCallSt (encList encUnary)) encQT := tupleC_polyTime.comp (fst _ _)
  unfold corrTup
  polytime

theorem corrCall_pt : ComputableInPolyTime (fun q : CallSt × List ℕ => corrCall q.1 q.2)
    (encPair encCallSt (encList encUnary)) encCallSt := by
  rw [show (fun q : CallSt × List ℕ => corrCall q.1 q.2) = fun q =>
    (QTMTInst.equivTuple.symm (corrTup q.1 q.2), q.1.2) from funext fun q => corrCall_eq q.1 q.2]
  have h1 := qtmtOfTuple_polyTime.comp corrTup_pt
  have h2 : ComputableInPolyTime (fun q : CallSt × List ℕ => q.1.2)
      (encPair encCallSt (encList encUnary)) encBook := (snd _ _).comp (fst _ _)
  exact h1.prod h2

@[fun_prop]
theorem corrCall_pt' {g : γ → CallSt} {sl : γ → List ℕ} (hg : ComputableInPolyTime g enc encCallSt)
    (hsl : ComputableInPolyTime sl enc (encList encUnary)) :
    ComputableInPolyTime (fun a => corrCall (g a) (sl a)) enc encCallSt :=
  corrCall_pt.comp (g := fun a => (g a, sl a)) (hg.prod hsl)

end GroupIso.Deg2.Alg3.CPT
