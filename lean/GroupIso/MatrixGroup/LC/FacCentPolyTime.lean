import GroupIso.MatrixGroup.LC.FacCentSpec

/-!
# `app:matrix-links`: the central elements of the local components, polynomial time

`centAlg_polyTime`: `centAlg` runs in polynomial time when the pointwise stabiliser and the
succinct generators do. Each piece of `centStep` is polynomial-time (`centStep_polyTime`); the
fold over the block indices keeps its state bounded because `compress` returns at most `(p^d)²`
matrices in normal form (`length_compress_le`), and `p^d ≤ budget`.
-/

namespace GroupIso.MatrixGroup.LCLinks

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.ModAlg

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

theorem cBas_polyTime' {p d j : γ → ℕ} {o : γ → FlagOut}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (ho : ComputableInPolyTime o enc encFlagOut) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => cBas (p x) (d x) (o x) (j x)) enc
      (encList QTMTInst.encFVec) := by
  have hL : ComputableInPolyTime (fun x => LCLink.lSpan (o x) (j x)) enc
      (encList QTMTInst.encFVec) :=
    LCLink.lSpan_polyTime.comp (g := fun x => (o x, j x)) (ho.prod hj)
  have hU : ComputableInPolyTime (fun x => uSpan (o x) (j x)) enc (encList QTMTInst.encFVec) :=
    uSpan_polyTime.comp (g := fun x => (o x, j x)) (ho.prod hj)
  unfold cBas
  exact Alg.selB_polyTime' (L := fun x => LCLink.lSpan (o x) (j x))
    (Ω := fun x => uSpan (o x) (j x)) hp hd hL hU

theorem cBlk_polyTime' {p d j : γ → ℕ} {o : γ → FlagOut} {M : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (ho : ComputableInPolyTime o enc encFlagOut) (hj : ComputableInPolyTime j enc encUnary)
    (hM : ComputableInPolyTime M enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => cBlk (p x) (d x) (o x) (j x) (M x)) enc QTMTInst.encFMat := by
  unfold cBlk
  exact LCLink.blockMat_polyTime.comp (g := fun x => ((p x, d x, cBas (p x) (d x) (o x) (j x),
      LCLink.lSpan (o x) (j x)), M x))
    ((hp.prod (hd.prod ((cBas_polyTime' hp hd ho hj).prod
      (LCLink.lSpan_polyTime.comp (ho.prod hj))))).prod hM)

theorem pairs_polyTime' {ys : γ → List FMat}
    (hys : ComputableInPolyTime ys enc (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun x => (ys x).map fun y => (y, y)) enc
      (encList (encPair QTMTInst.encFMat QTMTInst.encFMat)) := by
  have h : ComputableInPolyTime (fun y : FMat => (y, y)) QTMTInst.encFMat
      (encPair QTMTInst.encFMat QTMTInst.encFMat) := id'.prod id'
  exact (map h).comp hys

theorem eMats_polyTime' {p n : γ → ℕ} {ys : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hys : ComputableInPolyTime ys enc (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun x => eMats (p x) (n x) (ys x)) enc (encList QTMTInst.encFMat) := by
  unfold eMats
  exact mapWithInput (f := fun x v => Alg.vecToMatR (n x) (n x) v)
    (Alg.interBasis_polyTime' hp hn hn (pairs_polyTime' hys))
    (Alg.vecToMatR_polyTime' (hn.comp (fst _ _)) (hn.comp (fst _ _)) (snd _ _))

theorem fVecs_polyTime' {p n : γ → ℕ} {ys : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hys : ComputableInPolyTime ys enc (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun x => fVecs (p x) (n x) (ys x)) enc
      (encList QTMTInst.encFVec) := by
  unfold fVecs
  exact Alg.interBasis_polyTime' hp hn hn (pairs_polyTime' (ys := fun x => ys x ++ eMats (p x) (n x) (ys x))
    ((listAppend QTMTInst.encFMat).comp (hys.prod (eMats_polyTime' hp hn hys))))

theorem allVecs_polyTime : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ => allVecs t.1 t.2.1 t.2.2)
    (encPair encUnary (encPair encUnary encUnary)) (encList QTMTInst.encFVec) := by
  polytime

theorem allVecs_polyTime' {p a b : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => allVecs (p x) (a x) (b x)) enc (encList QTMTInst.encFVec) :=
  allVecs_polyTime.comp (g := fun x => (p x, a x, b x)) (hp.prod (ha.prod hb))

theorem mulU_polyTime' {a b : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => a x * b x) enc encUnary :=
  (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 * q.2) (encPair encUnary encUnary)
    encUnary).comp (g := fun x => (a x, b x)) (ha.prod hb)

theorem fAll_polyTime' {p n b : γ → ℕ} {ys : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hys : ComputableInPolyTime ys enc (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun x => fAll (p x) (n x) (b x) (ys x)) enc
      (encList QTMTInst.encFMat) := by
  have hfv := fVecs_polyTime' hp hn hys
  unfold fAll
  exact mapWithInput (f := fun x c => Alg.vecToMatR (n x) (n x)
      (combo (p x) (n x * n x) c (fVecs (p x) (n x) (ys x))))
    (allVecs_polyTime' hp ((length_list _).comp hfv) hb)
    (Alg.vecToMatR_polyTime' (hn.comp (fst _ _)) (hn.comp (fst _ _))
      (combo_polyTime' (hp.comp (fst _ _)) (mulU_polyTime' (hn.comp (fst _ _)) (hn.comp (fst _ _)))
        (snd _ _) (hfv.comp (fst _ _))))

theorem fUnits_polyTime' {p n b : γ → ℕ} {ys : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hys : ComputableInPolyTime ys enc (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun x => fUnits (p x) (n x) (b x) (ys x)) enc
      (encList QTMTInst.encFMat) := by
  have hbeq : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 == q.2) (encPair encUnary encUnary)
      encBool := by polytime
  have hrank : ComputableInPolyTime (fun q : γ × FMat =>
      FpLA.rank (p q.1) (n q.1) (n q.1) q.2) (encPair enc QTMTInst.encFMat) encUnary :=
    FpLA.rank_polyTime.comp (g := fun q : γ × FMat => (p q.1, n q.1, n q.1, q.2))
      ((hp.comp (fst _ _)).prod ((hn.comp (fst _ _)).prod ((hn.comp (fst _ _)).prod (snd _ _))))
  unfold fUnits
  exact filterWithInput (test := fun x X => FpLA.rank (p x) (n x) (n x) X == n x)
    (fAll_polyTime' hp hn hb hys)
    (hbeq.comp (g := fun q : γ × FMat => (FpLA.rank (p q.1) (n q.1) (n q.1) q.2, n q.1))
      (hrank.prod (hn.comp (fst _ _))))

theorem pairL_polyTime : ComputableInPolyTime (fun q : ℕ × List ℕ × List ℕ => pairL q.1 q.2.1 q.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
  unfold pairL
  polytime

theorem pairL_polyTime' {N : γ → ℕ} {l1 l2 : γ → List ℕ}
    (hN : ComputableInPolyTime N enc encUnary) (h1 : ComputableInPolyTime l1 enc (encList encUnary))
    (h2 : ComputableInPolyTime l2 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => pairL (N x) (l1 x) (l2 x)) enc (encList encUnary) :=
  pairL_polyTime.comp (g := fun x => (N x, l1 x, l2 x)) (hN.prod (h1.prod h2))

theorem vecPermL_polyTime' {p d b : γ → ℕ} {M : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hM : ComputableInPolyTime M enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => vecPermL (p x) (d x) (b x) (M x)) enc (encList encUnary) :=
  vecPermL_polyTime.comp (g := fun x => (p x, d x, b x, M x)) (hp.prod (hd.prod (hb.prod hM)))

theorem normF_polyTime' {p d : γ → ℕ} {M : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hM : ComputableInPolyTime M enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => normF (p x) (d x) (M x)) enc QTMTInst.encFMat :=
  normF_polyTime.comp (g := fun x => ((p x, d x), M x)) ((hp.prod hd).prod hM)

theorem permGrp_polyTime' {m : γ → ℕ} {gens : γ → List (List ℕ)}
    (hm : ComputableInPolyTime m enc encUnary) (hg : ComputableInPolyTime gens enc encPermLs) :
    ComputableInPolyTime (fun x => (⟨m x, gens x⟩ : PermGrp)) enc PermGrp.enc := by
  have h : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
      PermGrp.enc :=
    of_eq fun _ => by rw [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact h.comp (g := fun x => (m x, gens x)) (hm.prod hg)

/-- **Compression in polynomial time.** -/
theorem compress_polyTime' {sc : PermGrp → List ℕ}
    (hsc : ComputableInPolyTime sc PermGrp.enc (encList encUnary)) {p d b : γ → ℕ}
    {Ms : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hMs : ComputableInPolyTime Ms enc (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun x => compress sc (p x) (d x) (b x) (Ms x)) enc
      (encList QTMTInst.encFMat) := by
  have hN : ComputableInPolyTime (fun x => (allVecs (p x) (d x) (b x)).length) enc encUnary :=
    (length_list _).comp (allVecs_polyTime' hp hd hb)
  have hperms : ComputableInPolyTime (fun x => (Ms x).map (vecPermL (p x) (d x) (b x))) enc
      encPermLs :=
    mapWithInput (f := fun x M => vecPermL (p x) (d x) (b x) M) hMs
      (vecPermL_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _)) (hb.comp (fst _ _)) (snd _ _))
  have hks : ComputableInPolyTime (fun x => (sc ⟨(allVecs (p x) (d x) (b x)).length,
      (Ms x).map (vecPermL (p x) (d x) (b x))⟩).take
        ((allVecs (p x) (d x) (b x)).length * (allVecs (p x) (d x) (b x)).length)) enc
      (encList encUnary) :=
    listTakeWithInput (hsc.comp (permGrp_polyTime' hN hperms)) (mulU_polyTime' hN hN)
  unfold compress
  exact mapWithInput (f := fun x k => normF (p x) (d x) ((Ms x).getD k [])) hks
    (normF_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _))
      (listGetDWithInput (hMs.comp (fst _ _)) (snd _ _) []))

theorem addU_polyTime' {a b : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => a x + b x) enc encUnary :=
  (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + q.2) (encPair encUnary encUnary)
    encUnary).comp (g := fun x => (a x, b x)) (ha.prod hb)

end Compositional

/-! ### One block -/

/-- The encoding of the pairs `(J, j)`. -/
noncomputable abbrev encJj : LinksInst × ℕ ↪ List Bool := encPair LinksInst.enc encUnary

section JLevel

theorem jJ_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ => q.1) encJj LinksInst.enc :=
  fst _ _

theorem jp_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ => pOf q.1) encJj encUnary :=
  LC.p_polyTime.comp (linksBase_polyTime.comp jJ_polyTime)

theorem jd_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ => dOf q.1) encJj encUnary :=
  LC.d_polyTime.comp (linksBase_polyTime.comp jJ_polyTime)

theorem jbd_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ => bdOf q.1) encJj encUnary :=
  LC.budget_polyTime.comp (linksBase_polyTime.comp jJ_polyTime)

theorem jo_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ => q.1.base.flag) encJj
    encFlagOut :=
  LC.flag_polyTime.comp (linksBase_polyTime.comp jJ_polyTime)

theorem jloc_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ => q.1.loc) encJj
    (encList LC.encLocalOut) :=
  (snd _ _).comp (linksTuple_polyTime.comp jJ_polyTime)

theorem jn_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ => nOf q.1 q.2) encJj
    encUnary :=
  (length_list _).comp (cBas_polyTime' jp_polyTime jd_polyTime jo_polyTime (snd _ _))

theorem ysOf_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ => ysOf q.1 q.2) encJj
    (encList QTMTInst.encFMat) := by
  have hsg : ComputableInPolyTime (fun q : LinksInst × ℕ => sgOf q.1.loc q.2) encJj
      (encList QTMTInst.encFMat) :=
    sgOf_polyTime.comp (g := fun q : LinksInst × ℕ => (q.1.loc, q.2)) (jloc_polyTime.prod (snd _ _))
  have h := mapWithInput (f := fun (q : LinksInst × ℕ) (M : FMat) =>
      cBlk (pOf q.1) (dOf q.1) q.1.base.flag q.2 M) hsg
    (cBlk_polyTime' (jp_polyTime.comp (fst _ _)) (jd_polyTime.comp (fst _ _))
      (jo_polyTime.comp (fst _ _)) ((snd _ _).comp (fst _ _)) (snd _ _))
  exact h

theorem zsOf_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ => zsOf q.1 q.2) encJj
    (encList QTMTInst.encFMat) :=
  fUnits_polyTime' jp_polyTime jn_polyTime jbd_polyTime ysOf_polyTime

theorem n1Of_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ => n1Of q.1) encJj encUnary :=
  (length_list _).comp (allVecs_polyTime' jp_polyTime jd_polyTime jbd_polyTime)

theorem n2Of_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ => n2Of q.1 q.2) encJj
    encUnary :=
  (length_list _).comp (allVecs_polyTime' jp_polyTime jn_polyTime jbd_polyTime)

theorem ptsOf_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ => ptsOf q.1 q.2) encJj
    (encList encUnary) := by
  unfold ptsOf
  exact mapWithInput (f := fun (q : LinksInst × ℕ) (i : ℕ) => n1Of q.1 + i)
    (range.comp n2Of_polyTime) (addU_polyTime' (n1Of_polyTime.comp (fst _ _)) (snd _ _))

theorem gens2_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ =>
    (zsOf q.1 q.2).map fun Z => pairL (n1Of q.1) (List.range (n1Of q.1))
      (vecPermL (pOf q.1) (nOf q.1 q.2) (bdOf q.1) Z)) encJj encPermLs :=
  mapWithInput (f := fun (q : LinksInst × ℕ) Z => pairL (n1Of q.1) (List.range (n1Of q.1))
      (vecPermL (pOf q.1) (nOf q.1 q.2) (bdOf q.1) Z)) zsOf_polyTime
    (pairL_polyTime' (n1Of_polyTime.comp (fst _ _)) (range.comp (n1Of_polyTime.comp (fst _ _)))
      (vecPermL_polyTime' (jp_polyTime.comp (fst _ _)) (jn_polyTime.comp (fst _ _))
        (jbd_polyTime.comp (fst _ _)) (snd _ _)))

theorem lifts2_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ =>
    (zsOf q.1 q.2).map fun _ => idMatL (dOf q.1)) encJj (encList QTMTInst.encFMat) :=
  mapWithInput (f := fun (q : LinksInst × ℕ) (_ : FMat) => idMatL (dOf q.1)) zsOf_polyTime
    (idMatL_polyTime' (jd_polyTime.comp (fst _ _)))

/-- The generator for a listed lift `M`. -/
theorem gen1_polyTime : ComputableInPolyTime (fun q : (LinksInst × ℕ) × FMat =>
    pairL (n1Of q.1.1) (vecPermL (pOf q.1.1) (dOf q.1.1) (bdOf q.1.1) q.2)
      (vecPermL (pOf q.1.1) (nOf q.1.1 q.1.2) (bdOf q.1.1)
        (cBlk (pOf q.1.1) (dOf q.1.1) q.1.1.base.flag q.1.2 q.2)))
    (encPair encJj QTMTInst.encFMat) (encList encUnary) :=
  pairL_polyTime' (n1Of_polyTime.comp (fst _ _))
    (vecPermL_polyTime' (jp_polyTime.comp (fst _ _)) (jd_polyTime.comp (fst _ _))
      (jbd_polyTime.comp (fst _ _)) (snd _ _))
    (vecPermL_polyTime' (jp_polyTime.comp (fst _ _)) (jn_polyTime.comp (fst _ _))
      (jbd_polyTime.comp (fst _ _))
      (cBlk_polyTime' (jp_polyTime.comp (fst _ _)) (jd_polyTime.comp (fst _ _))
        (jo_polyTime.comp (fst _ _)) ((snd _ _).comp (fst _ _)) (snd _ _)))

end JLevel

end GroupIso.MatrixGroup.LCLinks
