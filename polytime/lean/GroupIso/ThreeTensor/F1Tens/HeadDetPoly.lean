import GroupIso.ThreeTensor.F1Tens.HeadDet
import GroupIso.Algo.FpLinAlg.PolyTime

/-!
# The detection map of `cubic:head-detection` is computed in polynomial time

`headDet` (`HeadDet.lean`) is polynomial-time (`headDet_polyTime`): the equation systems
`homRows` have `s c d` rows of length `c d` (`s` generators), and the Hom bases and the kernel are
computed by `FpLA.kernel` (`cubic:head-detection`).
-/

namespace GroupIso.ThreeTensor.F1Tens

open Turing.MultiTapeTM ComputableInPolyTime GroupIso

abbrev encHT : ℕ × ℕ × List FMat × List (ℕ × List FMat) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat)
    (encList (encPair encUnary (encList QTMTInst.encFMat)))))

theorem htuple_polyTime : ComputableInPolyTime HeadDetInst.equivTuple HeadDetInst.enc encHT :=
  of_eq fun _ => rfl

theorem cA_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × ℕ × FMat × ℕ => cA z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat
      encUnary))))) encUnary := by
  unfold cA
  polytime

theorem cC_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × ℕ × FMat × ℕ => cC z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat
      encUnary))))) encUnary := by
  unfold cC
  polytime

abbrev enc7 : ℕ × ℕ × ℕ × FMat × FMat × ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat (encPair encFMat
    (encPair encUnary encUnary)))))

theorem homRow_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × FMat × FMat × ℕ × ℕ =>
      homRow z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2) enc7 encFVec := by
  unfold homRow
  refine mapWithInput (f := fun (z : ℕ × ℕ × ℕ × FMat × FMat × ℕ × ℕ) (v : ℕ) => [cA z.1 z.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2 z.2.2.2.1 v +
    cC z.1 z.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2 z.2.2.2.2.1 v]) (by polytime) ?_
  have hz := fst enc7 encUnary
  have hv := snd enc7 encUnary
  have s1 := (snd _ _).comp hz
  have s2 := (snd _ _).comp s1
  have s3 := (snd _ _).comp s2
  have s4 := (snd _ _).comp s3
  have s5 := (snd _ _).comp s4
  have p1 := (fst _ _).comp hz
  have p2 := (fst _ _).comp s1
  have p4 := (fst _ _).comp s3
  have p5 := (fst _ _).comp s4
  have p6 := (fst _ _).comp s5
  have p7 := (snd _ _).comp s5
  have hA := cA_polyTime.comp (g := fun q : (ℕ × ℕ × ℕ × FMat × FMat × ℕ × ℕ) × ℕ =>
    (q.1.1, q.1.2.1, q.1.2.2.2.2.2.1, q.1.2.2.2.2.2.2, q.1.2.2.2.1, q.2))
    (p1.prod (p2.prod (p6.prod (p7.prod (p4.prod hv)))))
  have hC := cC_polyTime.comp (g := fun q : (ℕ × ℕ × ℕ × FMat × FMat × ℕ × ℕ) × ℕ =>
    (q.1.1, q.1.2.1, q.1.2.2.2.2.2.1, q.1.2.2.2.2.2.2, q.1.2.2.2.2.1, q.2))
    (p1.prod (p2.prod (p6.prod (p7.prod (p5.prod hv)))))
  exact cons' (unary_add' hA hC) (const [])

abbrev enc5 : ℕ × ℕ × ℕ × List FMat × List FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
    (encList encFMat))))

theorem homRows_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × List FMat × List FMat => homRows z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
      (encList encFMat))))) encFMat := by
  unfold homRows
  refine flatMapWithInput (f := fun (z : ℕ × ℕ × ℕ × List FMat × List FMat) (t : ℕ) =>
    (List.range z.2.2.1).flatMap fun a =>
    (List.range z.2.1).map fun b' =>
      homRow z.1 z.2.1 z.2.2.1 (z.2.2.2.1.getD t []) (z.2.2.2.2.getD t []) a b') (by polytime) ?_
  refine flatMapWithInput (f := fun (q : (ℕ × ℕ × ℕ × List FMat × List FMat) × ℕ) (a : ℕ) =>
      (List.range q.1.2.1).map fun b' =>
      homRow q.1.1 q.1.2.1 q.1.2.2.1 (q.1.2.2.2.1.getD q.2 []) (q.1.2.2.2.2.getD q.2 []) a b')
    (by polytime) ?_
  refine mapWithInput (f := fun (r : ((ℕ × ℕ × ℕ × List FMat × List FMat) × ℕ) × ℕ) (b' : ℕ) =>
      homRow r.1.1.1 r.1.1.2.1 r.1.1.2.2.1
      (r.1.1.2.2.2.1.getD r.1.2 []) (r.1.1.2.2.2.2.getD r.1.2 []) r.2 b') (by polytime) ?_
  have hr := fst (encPair (encPair enc5 encUnary) encUnary) encUnary
  have hb := snd (encPair (encPair enc5 encUnary) encUnary) encUnary
  have hq := (fst _ _).comp hr
  have ha := (snd _ _).comp hr
  have hz := (fst _ _).comp hq
  have ht := (snd _ _).comp hq
  have z1 := (fst _ _).comp hz
  have zs1 := (snd _ _).comp hz
  have z2 := (fst _ _).comp zs1
  have zs2 := (snd _ _).comp zs1
  have z3 := (fst _ _).comp zs2
  have zs3 := (snd _ _).comp zs2
  have z4 := (fst _ _).comp zs3
  have z5 := (snd _ _).comp zs3
  have g4 := listGetDWithInput z4 ht []
  have g5 := listGetDWithInput z5 ht []
  exact homRow_polyTime.comp (g := fun s : (((ℕ × ℕ × ℕ × List FMat × List FMat) × ℕ) × ℕ) × ℕ =>
    (s.1.1.1.1, s.1.1.1.2.1, s.1.1.1.2.2.1, s.1.1.1.2.2.2.1.getD s.1.1.2 [],
      s.1.1.1.2.2.2.2.getD s.1.1.2 [], s.1.2, s.2))
    (z1.prod (z2.prod (z3.prod (g4.prod (g5.prod (ha.prod hb))))))

theorem unflatR_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × FVec => unflatR z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary encFVec)) encFMat := by
  unfold unflatR
  polytime

theorem homBasis_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × List FMat × List FMat => homBasis z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    enc5 (encList encFMat) := by
  unfold homBasis
  have hp : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ × List FMat × List FMat => z.1) enc5
      encUnary := fst _ _
  have hd : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ × List FMat × List FMat => z.2.1) enc5
      encUnary := (fst _ _).comp (snd _ _)
  have hc : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ × List FMat × List FMat => z.2.2.1) enc5
      encUnary := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hR := homRows_polyTime
  have hK := FpLA.kernel_polyTime.comp (g := fun z : ℕ × ℕ × ℕ × List FMat × List FMat =>
    (z.1, (homRows z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).length, z.2.2.1 * z.2.1,
      homRows z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (hp.prod (((length_list _).comp hR).prod ((unary_mul' hc hd).prod hR)))
  have hU := unflatR_polyTime
  polytime

theorem homsAll_polyTime : ComputableInPolyTime homsAll HeadDetInst.enc
    (encList (encList encFMat)) := by
  have ht := htuple_polyTime
  have hp : ComputableInPolyTime (fun I : HeadDetInst => I.p) HeadDetInst.enc encUnary :=
    (fst _ _).comp ht
  have hd : ComputableInPolyTime (fun I : HeadDetInst => I.d) HeadDetInst.enc encUnary :=
    (fst _ _).comp ((snd _ _).comp ht)
  have hg : ComputableInPolyTime (fun I : HeadDetInst => I.gens) HeadDetInst.enc
      (encList encFMat) := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ht))
  have hT : ComputableInPolyTime (fun I : HeadDetInst => I.tgts) HeadDetInst.enc
      (encList (encPair encUnary (encList encFMat))) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ht))
  have hB := homBasis_polyTime
  unfold homsAll
  polytime

theorem rowsAll_polyTime : ComputableInPolyTime rowsAll HeadDetInst.enc (encList encFVec) := by
  have h := homsAll_polyTime
  unfold rowsAll
  polytime

/-- **`headDet` is polynomial-time.** -/
theorem headDet_polyTime : ComputableInPolyTime headDet HeadDetInst.enc HeadDetInst.encOut := by
  have ht := htuple_polyTime
  have hp : ComputableInPolyTime (fun I : HeadDetInst => I.p) HeadDetInst.enc encUnary :=
    (fst _ _).comp ht
  have hd : ComputableInPolyTime (fun I : HeadDetInst => I.d) HeadDetInst.enc encUnary :=
    (fst _ _).comp ((snd _ _).comp ht)
  have hR := rowsAll_polyTime
  have hK := FpLA.kernel_polyTime.comp (g := fun I : HeadDetInst =>
    (I.p, (rowsAll I).length, I.d, rowsAll I))
    (hp.prod (((length_list _).comp hR).prod (hd.prod hR)))
  exact homsAll_polyTime.prod hK

end GroupIso.ThreeTensor.F1Tens
