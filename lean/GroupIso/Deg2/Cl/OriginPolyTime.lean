import GroupIso.Deg2.Cl.OriginDefs

/-!
# Step C2: polynomial time of the change of origin

`originAlg` builds one linear system of polynomial size and solves it with `FpLA.solve`.
-/

namespace GroupIso.Deg2.Cl

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.GroupIsoSec.CohomAlg3 GroupIso.GroupIsoSec.ModAlg GroupIso.Classical

/-- The parameters `(p, dim E, act, A)` of the columns of `β`. -/
abbrev encPA : (ℕ × ℕ × List FMat × List FVec) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat)
    (encList QTMTInst.encFVec)))

theorem colABlk_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat × List FVec) × ℕ × ℕ =>
      colABlk x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair encPA (encPair encUnary encUnary)) QTMTInst.encFVec := by
  unfold colABlk
  polytime

theorem colA_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat × List FVec) × ℕ × ℕ =>
      colA x.1.1 x.1.2.1 x.2.1 x.1.2.2.1 x.1.2.2.2 x.2.2)
    (encPair encPA (encPair encUnary encUnary)) QTMTInst.encFVec := by
  unfold colA
  refine flatMapWithInput (by polytime) ?_
  exact colABlk_polyTime.comp
    (g := fun q : ((ℕ × ℕ × List FMat × List FVec) × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.2, q.2))
    (by polytime)

/-- The parameters `(p, dim E, |B|, B)` of the columns of `γ`. -/
abbrev encPB : (ℕ × ℕ × ℕ × List FVec) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encList QTMTInst.encFVec)))

theorem colBBlk_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FVec) × ℕ × ℕ =>
      colBBlk x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair encPB (encPair encUnary encUnary)) QTMTInst.encFVec := by
  unfold colBBlk
  polytime

theorem colB_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FVec) × ℕ × ℕ =>
      colB x.1.1 x.1.2.1 x.2.1 x.1.2.2.1 x.1.2.2.2 x.2.2)
    (encPair encPB (encPair encUnary encUnary)) QTMTInst.encFVec := by
  unfold colB
  refine flatMapWithInput (by polytime) ?_
  exact colBBlk_polyTime.comp
    (g := fun q : ((ℕ × ℕ × ℕ × List FVec) × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.2, q.2))
    (by polytime)

/-- The parameters `(p, dim E, dim I, D, π, ι, c)` of the right-hand side. -/
abbrev encPR : (ℕ × ℕ × ℕ × ℕ × FMat × FMat × List FVec) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    (encPair QTMTInst.encFMat (encPair QTMTInst.encFMat (encList QTMTInst.encFVec))))))

theorem rhsO_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ × FMat × FMat × List FVec) × ℕ =>
      rhsO x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.2 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1 x.1.2.2.2.2.2.2)
    (encPair encPR encUnary) QTMTInst.encFVec := by
  unfold rhsO
  refine flatMapWithInput (by polytime) ?_
  unfold rhsBlk
  polytime

theorem originAlg_polyTime : ComputableInPolyTime originAlg encJO QTMTInst.encFVec := by
  have hJ : ComputableInPolyTime (fun x : QTMTInst × ReprRedOut => x.1) encJO QTMTInst.enc :=
    fst _ _
  have ho : ComputableInPolyTime (fun x : QTMTInst × ReprRedOut => x.2) encJO
    ReprRedOut.enc := snd _ _
  have hp := q_p' hJ
  have hdE := o_dimE' ho
  have hdI := o_dimI' ho
  have hg := (by polytime : ComputableInPolyTime (fun l : List (List ℕ) => l.length) encPermLs
    encUnary).comp (q_gens' hJ)
  have hA := o_AE' ho
  have hB := o_BE' ho
  have hnA := (by polytime : ComputableInPolyTime (fun l : List FVec => l.length)
    (encList QTMTInst.encFVec) encUnary).comp hA
  have hnB := (by polytime : ComputableInPolyTime (fun l : List FVec => l.length)
    (encList QTMTInst.encFVec) encUnary).comp hB
  have hact := o_actE' ho
  have hD := (by polytime : ComputableInPolyTime (fun w : FVec => w.length) QTMTInst.encFVec
    encUnary).comp (q_x' hJ)
  have hcA : ComputableInPolyTime (fun x : QTMTInst × ReprRedOut => colsA x.1 x.2) encJO
      (encList QTMTInst.encFVec) := by
    unfold colsA
    refine mapWithInput (range.comp hnA) ?_
    exact colA_polyTime.comp
      (g := fun q : (QTMTInst × ReprRedOut) × ℕ =>
        ((q.1.1.field.p, q.1.2.modE.dim, q.1.2.modE.act, q.1.2.modE.A), q.1.1.gens.length, q.2))
      (((hp.comp (fst _ _)).prod ((hdE.comp (fst _ _)).prod ((hact.comp (fst _ _)).prod
        (hA.comp (fst _ _))))).prod ((hg.comp (fst _ _)).prod (snd _ _)))
  have hcB : ComputableInPolyTime (fun x : QTMTInst × ReprRedOut => colsB x.1 x.2) encJO
      (encList QTMTInst.encFVec) := by
    unfold colsB
    refine mapWithInput (range.comp (unary_mul' hg hnB)) ?_
    exact colB_polyTime.comp
      (g := fun q : (QTMTInst × ReprRedOut) × ℕ =>
        ((q.1.1.field.p, q.1.2.modE.dim, q.1.2.modE.B.length, q.1.2.modE.B), q.1.1.gens.length,
          q.2))
      (((hp.comp (fst _ _)).prod ((hdE.comp (fst _ _)).prod ((hnB.comp (fst _ _)).prod
        (hB.comp (fst _ _))))).prod ((hg.comp (fst _ _)).prod (snd _ _)))
  have hrhs : ComputableInPolyTime (fun x : QTMTInst × ReprRedOut =>
      rhsO x.1.field.p x.2.modE.dim x.2.modI.dim x.1.x.length x.1.gens.length x.2.pi x.2.iota
        x.1.c) encJO QTMTInst.encFVec :=
    rhsO_polyTime.comp (g := fun x : QTMTInst × ReprRedOut =>
      ((x.1.field.p, x.2.modE.dim, x.2.modI.dim, x.1.x.length, x.2.pi, x.2.iota, x.1.c),
        x.1.gens.length))
      ((hp.prod (hdE.prod (hdI.prod (hD.prod ((o_pi' ho).prod ((o_iota' ho).prod
        (q_c' hJ))))))).prod hg)
  have hlA := (by polytime : ComputableInPolyTime (fun l : List FVec => l.length)
    (encList QTMTInst.encFVec) encUnary).comp hcA
  have hlB := (by polytime : ComputableInPolyTime (fun l : List FVec => l.length)
    (encList QTMTInst.encFVec) encUnary).comp hcB
  have hN := unary_mul' hg hdE
  have hs := unary_add' hlA hlB
  have hsol : ComputableInPolyTime (fun x : QTMTInst × ReprRedOut => solO x.1 x.2) encJO
      QTMTInst.encFVec := by
    unfold solO
    exact optionGetDWithInput
      (solve_polyTime' hp hN hs (repMat_polyTime' hN hs (listAppend' hcA hcB)) hrhs) (const [])
  unfold originAlg
  exact lincomb_polyTime' hp hdE hA
    (mapWithInput (range.comp hnA) (listGetDWithInput (hsol.comp (fst _ _)) (snd _ _) []))

end GroupIso.Deg2.Cl
