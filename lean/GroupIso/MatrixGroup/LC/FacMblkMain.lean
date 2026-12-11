import GroupIso.MatrixGroup.LC.FacMblkSpec

/-!
# `app:matrix-links`: generators of `M_blk`, the sub-step

`mblkAlg_polyTime`: polynomial time of `mblkAlg`; `fac_mblk` (moved here unchanged from
`GroupIso.MatrixGroup.LC.FacSteps`): proved, with the pointwise stabiliser
(`Cited.sims71_pointwiseStabilizer`) and succinct generators (`Cited.sims71_succinctGens`).
-/

namespace GroupIso.MatrixGroup.LCLinks

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.ModAlg

/-! ### The listed block permutation -/

theorem spanEqL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × List FVec × List FVec => spanEqL x.1.1 x.1.2 x.2.1 x.2.2)
    (encPair (encPair encUnary encUnary) (encPair (encList QTMTInst.encFVec)
      (encList QTMTInst.encFVec))) encBool := by
  have h1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × List FVec × List FVec =>
      x.2.1.all fun v => FpLA.memSpan x.1.1 x.1.2 x.2.2 v)
      (encPair (encPair encUnary encUnary) (encPair (encList QTMTInst.encFVec)
        (encList QTMTInst.encFVec))) encBool :=
    allWith (encP := encPair (encPair encUnary encUnary) (encList QTMTInst.encFVec))
      (encA := QTMTInst.encFVec)
      (test := fun q : ((ℕ × ℕ) × List FVec) × FVec => FpLA.memSpan q.1.1.1 q.1.1.2 q.1.2 q.2)
      (par := fun x : (ℕ × ℕ) × List FVec × List FVec => (x.1, x.2.2))
      (list := fun x => x.2.1)
      (FpLA.memSpan_polyTime.comp (g := fun q : ((ℕ × ℕ) × List FVec) × FVec =>
        (q.1.1.1, q.1.1.2, q.1.2, q.2)) (by polytime)) (by polytime) (by polytime)
  have h2 : ComputableInPolyTime (fun x : (ℕ × ℕ) × List FVec × List FVec =>
      x.2.2.all fun v => FpLA.memSpan x.1.1 x.1.2 x.2.1 v)
      (encPair (encPair encUnary encUnary) (encPair (encList QTMTInst.encFVec)
        (encList QTMTInst.encFVec))) encBool :=
    allWith (encP := encPair (encPair encUnary encUnary) (encList QTMTInst.encFVec))
      (encA := QTMTInst.encFVec)
      (test := fun q : ((ℕ × ℕ) × List FVec) × FVec => FpLA.memSpan q.1.1.1 q.1.1.2 q.1.2 q.2)
      (par := fun x : (ℕ × ℕ) × List FVec × List FVec => (x.1, x.2.1))
      (list := fun x => x.2.2)
      (FpLA.memSpan_polyTime.comp (g := fun q : ((ℕ × ℕ) × List FVec) × FVec =>
        (q.1.1.1, q.1.1.2, q.1.2, q.2)) (by polytime)) (by polytime) (by polytime)
  unfold spanEqL
  exact (by polytime : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
    (encPair encBool encBool) encBool).comp (h1.prod h2)

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

theorem blkPerm_polyTime' {p d : γ → ℕ} {o : γ → FlagOut} {M : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (ho : ComputableInPolyTime o enc encFlagOut) (hM : ComputableInPolyTime M enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => blkPerm (p x) (d x) (o x) (M x)) enc (encList encUnary) := by
  have ht : ComputableInPolyTime (fun x => FlagOut.t (o x)) enc encUnary := LC.t_polyTime.comp ho
  -- the test, with the block `s` and the candidate `s'`
  have htest : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
      spanEqL (p q.1.1) (d q.1.1) (uSpan (o q.1.1) q.2)
        ((uSpan (o q.1.1) q.1.2).map (mulVecF (p q.1.1) (d q.1.1) (M q.1.1))))
      (encPair (encPair enc encUnary) encUnary) encBool := by
    have hp' : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => p q.1.1)
        (encPair (encPair enc encUnary) encUnary) encUnary := hp.comp ((fst _ _).comp (fst _ _))
    have hd' : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => d q.1.1)
        (encPair (encPair enc encUnary) encUnary) encUnary := hd.comp ((fst _ _).comp (fst _ _))
    have ho' : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => o q.1.1)
        (encPair (encPair enc encUnary) encUnary) encFlagOut := ho.comp ((fst _ _).comp (fst _ _))
    have hM' : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => M q.1.1)
        (encPair (encPair enc encUnary) encUnary) QTMTInst.encFMat :=
      hM.comp ((fst _ _).comp (fst _ _))
    have hU1 : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => uSpan (o q.1.1) q.2)
        (encPair (encPair enc encUnary) encUnary) (encList QTMTInst.encFVec) :=
      uSpan_polyTime.comp (g := fun q : (γ × ℕ) × ℕ => (o q.1.1, q.2)) (ho'.prod (snd _ _))
    have hU2 : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => uSpan (o q.1.1) q.1.2)
        (encPair (encPair enc encUnary) encUnary) (encList QTMTInst.encFVec) :=
      uSpan_polyTime.comp (g := fun q : (γ × ℕ) × ℕ => (o q.1.1, q.1.2))
        (ho'.prod ((snd _ _).comp (fst _ _)))
    have hmap : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
        (uSpan (o q.1.1) q.1.2).map (mulVecF (p q.1.1) (d q.1.1) (M q.1.1)))
        (encPair (encPair enc encUnary) encUnary) (encList QTMTInst.encFVec) :=
      mapWithInput (f := fun (q : (γ × ℕ) × ℕ) v => mulVecF (p q.1.1) (d q.1.1) (M q.1.1) v) hU2
        (mulVecF_polyTime' (hp'.comp (fst _ _)) (hd'.comp (fst _ _)) (hM'.comp (fst _ _))
          (snd _ _))
    exact spanEqL_polyTime.comp (g := fun q : (γ × ℕ) × ℕ => ((p q.1.1, d q.1.1),
      uSpan (o q.1.1) q.2, (uSpan (o q.1.1) q.1.2).map (mulVecF (p q.1.1) (d q.1.1) (M q.1.1))))
      ((hp'.prod hd').prod (hU1.prod hmap))
  have hfind : ComputableInPolyTime (fun q : γ × ℕ =>
      ((List.range (FlagOut.t (o q.1))).find? fun s' =>
        spanEqL (p q.1) (d q.1) (uSpan (o q.1) s')
          ((uSpan (o q.1) q.2).map (mulVecF (p q.1) (d q.1) (M q.1)))).getD 0)
      (encPair enc encUnary) encUnary :=
    optionGetDWithInput (findWith (test := fun q : (γ × ℕ) × ℕ =>
        spanEqL (p q.1.1) (d q.1.1) (uSpan (o q.1.1) q.2)
          ((uSpan (o q.1.1) q.1.2).map (mulVecF (p q.1.1) (d q.1.1) (M q.1.1))))
      htest id' (range.comp (ht.comp (fst _ _)))) (const 0)
  unfold blkPerm blkImgL
  exact mapWithInput (f := fun x s => ((List.range (FlagOut.t (o x))).find? fun s' =>
      spanEqL (p x) (d x) (uSpan (o x) s') ((uSpan (o x) s).map (mulVecF (p x) (d x) (M x)))).getD 0)
    (range.comp ht) hfind

end Compositional

/-! ### `N_blk` -/

/-- **`nGens` runs in polynomial time.** -/
theorem nGens_polyTime {ps : PermGrp × List ℕ → ElemsOut}
    (hps : ComputableInPolyTime ps (encPair PermGrp.enc (encList encUnary)) encElemsOut)
    {sc : PermGrp → List ℕ} (hsc : ComputableInPolyTime sc PermGrp.enc (encList encUnary)) :
    ComputableInPolyTime (fun J : LinksInst => nGens J ps sc) LinksInst.enc
      (encList QTMTInst.encFMat) := by
  have hp := LC.p_polyTime.comp linksBase_polyTime
  dsimp only [Function.comp_def] at hp
  have hd := LC.d_polyTime.comp linksBase_polyTime
  dsimp only [Function.comp_def] at hd
  have hbd := LC.budget_polyTime.comp linksBase_polyTime
  dsimp only [Function.comp_def] at hbd
  have ho := LC.flag_polyTime.comp linksBase_polyTime
  dsimp only [Function.comp_def] at ho
  have ht := LC.t_polyTime.comp ho
  dsimp only [Function.comp_def] at ht
  have hgH : ComputableInPolyTime (fun J : LinksInst => J.base.base.gens) LinksInst.enc
      (encList QTMTInst.encFMat) :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((of_eq fun _ => rfl : ComputableInPolyTime
      MatGrpInst.equivTuple MatGrpInst.enc MatGrpInst.encTuple).comp matBase_polyTime)))
  have hn1 := (length_list _).comp (allVecs_polyTime' hp hd hbd)
  dsimp only [Function.comp_def] at hn1
  have hgens := mapWithInput (f := fun (J : LinksInst) M => pairL (n1Of J)
      (vecPermL (pOf J) (dOf J) (bdOf J) M) (blkPerm (pOf J) (dOf J) J.base.flag M)) hgH
    (pairL_polyTime' (hn1.comp (fst _ _))
      (vecPermL_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _)) (hbd.comp (fst _ _)) (snd _ _))
      (blkPerm_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _)) (ho.comp (fst _ _)) (snd _ _)))
  have hgrp := permGrp_polyTime' (addU_polyTime' hn1 ht) hgens
  have hpts := mapWithInput (f := fun (J : LinksInst) (i : ℕ) => n1Of J + i) (range.comp ht)
    (addU_polyTime' (hn1.comp (fst _ _)) (snd _ _))
  have hP' := hps.comp (hgrp.prod hpts)
  dsimp only [Function.comp_def] at hP'
  have hP := (snd _ _).comp hP'
  dsimp only [Function.comp_def] at hP
  have hraw := matOpsF_evalL_polyTime.comp (((hp.prod hd).prod hgH).prod hP)
  dsimp only [Function.comp_def] at hraw
  have hcs := compress_polyTime' hsc hp hd hbd hraw
  exact hcs

/-! ### One block -/

theorem mgens2_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ =>
    (ysOf q.1 q.2).map fun Y => pairL (n1Of q.1) (List.range (n1Of q.1))
      (vecPermL (pOf q.1) (nOf q.1 q.2) (bdOf q.1) Y)) encJj encPermLs :=
  mapWithInput (f := fun (q : LinksInst × ℕ) Y => pairL (n1Of q.1) (List.range (n1Of q.1))
      (vecPermL (pOf q.1) (nOf q.1 q.2) (bdOf q.1) Y)) ysOf_polyTime
    (pairL_polyTime' (n1Of_polyTime.comp (fst _ _)) (range.comp (n1Of_polyTime.comp (fst _ _)))
      (vecPermL_polyTime' (jp_polyTime.comp (fst _ _)) (jn_polyTime.comp (fst _ _))
        (jbd_polyTime.comp (fst _ _)) (snd _ _)))

theorem mlifts2_polyTime : ComputableInPolyTime (fun q : LinksInst × ℕ =>
    (ysOf q.1 q.2).map fun _ => idMatL (dOf q.1)) encJj (encList QTMTInst.encFMat) :=
  mapWithInput (f := fun (q : LinksInst × ℕ) (_ : FMat) => idMatL (dOf q.1)) ysOf_polyTime
    (idMatL_polyTime' (jd_polyTime.comp (fst _ _)))

/-- **`mStep` runs in polynomial time.** -/
theorem mStep_polyTime {ps : PermGrp × List ℕ → ElemsOut}
    (hps : ComputableInPolyTime ps (encPair PermGrp.enc (encList encUnary)) encElemsOut)
    {sc : PermGrp → List ℕ} (hsc : ComputableInPolyTime sc PermGrp.enc (encList encUnary)) :
    ComputableInPolyTime (fun q : (LinksInst × List FMat) × ℕ => mStep ps sc q.1.1 q.1.2 q.2)
      encCS (encList QTMTInst.encFMat) := by
  have hJj : ComputableInPolyTime (fun q : (LinksInst × List FMat) × ℕ => (q.1.1, q.2)) encCS
      encJj := ((fst _ _).comp (fst _ _)).prod (snd _ _)
  have hgs : ComputableInPolyTime (fun q : (LinksInst × List FMat) × ℕ => q.1.2) encCS
      (encList QTMTInst.encFMat) := (snd _ _).comp (fst _ _)
  have hp := jp_polyTime.comp hJj
  dsimp only [Function.comp_def] at hp
  have hd := jd_polyTime.comp hJj
  dsimp only [Function.comp_def] at hd
  have hbd := jbd_polyTime.comp hJj
  dsimp only [Function.comp_def] at hbd
  have hg1' := gen1_polyTime.comp (g := fun r : ((LinksInst × List FMat) × ℕ) × FMat =>
    ((r.1.1.1, r.1.2), r.2)) ((hJj.comp (fst _ _)).prod (snd _ _))
  dsimp only [Function.comp_def] at hg1'
  have hg1 := mapWithInput (f := fun (q : (LinksInst × List FMat) × ℕ) M =>
      pairL (n1Of q.1.1) (vecPermL (pOf q.1.1) (dOf q.1.1) (bdOf q.1.1) M)
        (vecPermL (pOf q.1.1) (nOf q.1.1 q.2) (bdOf q.1.1)
          (cBlk (pOf q.1.1) (dOf q.1.1) q.1.1.base.flag q.2 M))) hgs hg1'
  have hg2 := mgens2_polyTime.comp hJj
  dsimp only [Function.comp_def] at hg2
  have hgens' := (listAppend encPermL).comp (hg1.prod hg2)
  dsimp only [Function.comp_def] at hgens'
  have hn1 := n1Of_polyTime.comp hJj
  dsimp only [Function.comp_def] at hn1
  have hn2 := n2Of_polyTime.comp hJj
  dsimp only [Function.comp_def] at hn2
  have hm := addU_polyTime' hn1 hn2
  have hgrp := permGrp_polyTime' hm hgens'
  have hpts := ptsOf_polyTime.comp hJj
  dsimp only [Function.comp_def] at hpts
  have hP' := hps.comp (hgrp.prod hpts)
  dsimp only [Function.comp_def] at hP'
  have hP := (snd _ _).comp hP'
  dsimp only [Function.comp_def] at hP
  have hl2 := mlifts2_polyTime.comp hJj
  dsimp only [Function.comp_def] at hl2
  have hlifts := (listAppend QTMTInst.encFMat).comp (hgs.prod hl2)
  dsimp only [Function.comp_def] at hlifts
  have hraw := matOpsF_evalL_polyTime.comp (((hp.prod hd).prod hlifts).prod hP)
  dsimp only [Function.comp_def] at hraw
  have hcs := compress_polyTime' hsc hp hd hbd hraw
  exact hcs

/-! ### The fold over the blocks -/

/-- **`mblkAlg` runs in polynomial time.** -/
theorem mblkAlg_polyTime {ps : PermGrp × List ℕ → ElemsOut}
    (hps : ComputableInPolyTime ps (encPair PermGrp.enc (encList encUnary)) encElemsOut)
    {sc : PermGrp → List ℕ} (hsc : ComputableInPolyTime sc PermGrp.enc (encList encUnary)) :
    ComputableInPolyTime (mblkAlg ps sc) LinksInst.enc (encList QTMTInst.encFMat) := by
  have hp := LC.p_polyTime.comp linksBase_polyTime
  dsimp only [Function.comp_def] at hp
  have hd := LC.d_polyTime.comp linksBase_polyTime
  dsimp only [Function.comp_def] at hd
  have hbd := LC.budget_polyTime.comp linksBase_polyTime
  dsimp only [Function.comp_def] at hbd
  have hN := (length_list _).comp (allVecs_polyTime' hp hd hbd)
  dsimp only [Function.comp_def] at hN
  have hinit := nGens_polyTime hps hsc
  refine foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun J : LinksInst => J) (list := fun J => List.range (tOf J))
    (init := fun J => nGens J ps sc) (step := mStep ps sc) id' range_tOf_polyTime hinit
    (mStep_polyTime hps hsc) (B := fun J => (encList QTMTInst.encFMat (nGens J ps sc)).length +
      (allVecs (pOf J) (dOf J) (bdOf J)).length * (allVecs (pOf J) (dOf J) (bdOf J)).length *
        (2 * cleanMatSize (pOf J) (dOf J) + 1)) ?_ ?_
  · have hpB := hp.polyBounded_length
    have hdB := hd.polyBounded_length
    have hNB := hN.polyBounded_length
    have hiB := hinit.polyBounded_length
    simp only [encUnary_apply, List.length_replicate] at hpB hdB hNB
    unfold cleanMatSize
    exact hiB.add ((hNB.mul hNB).mul (((PolyBounded.const 2).mul
      (hdB.mul (((PolyBounded.const 2).mul (hdB.mul (((PolyBounded.const 2).mul
        (((PolyBounded.const 2).mul hpB).add (PolyBounded.const 1))).add
          (PolyBounded.const 1)))).add (PolyBounded.const 1)))).add (PolyBounded.const 1)))
  · intro J i _
    refine (foldl_size_le (QTMTInst.encFMat |> encList) (mStep ps sc) J _
      (fun acc a => length_compress_le sc _ _ _ _) _ _).trans ?_
    omega

/-- **Generators of `M_blk`** (`app:matrix-links`). For every constant `c₀`, given a valid
instance of `app:matrix-links` (the group `H`, the flag of `thm:group-1` and the local components
of item 1), lifts generating `M_blk = N_blk ∩ ⋂_s Ŝ_s` modulo `O_p(H)` are computable in time
`p^{O(d)}·poly(insize)`.

Proof: the algorithm `mblkAlg` (`mblkAlg_spec`, `mblkAlg_polyTime`). `N_blk` is the kernel of the
action of `H` on its blocks (`blkPermHom_eq_one_iff`): the pointwise stabiliser of the blocks in
the group generated by the pairs `(h, π h)` on `F_p^d ⊔ blocks` (`nGens_spec`). For each block
`s`, `Ŝ_s ∩ Stab_s` is the preimage of `S̄_s` under the block homomorphism `ψ_s`
(`exists_localS_of_mem_sbar`, `mem_sbar_of_localS`); as `S̄_s` is normal in the block group,
the group generated by the pairs `(a, ψ_s a)` and `(1, y)` (`y` the block matrices of the listed
lifts of `Ŝ_s`) consists of the `(a, ψ_s a · y)`, and its pointwise stabiliser of `F_p^{d_s}` is
`{(a, 1) : ψ_s a ∈ S̄_s}` (`pairs_stab_iff_norm`, `mStep_spec`). The pointwise stabilisers come
from `Cited.sims71_pointwiseStabilizer`, with straight-line programs evaluated on the listed
lifts, and `Cited.sims71_succinctGens` keeps at most `(p^d)²` generators. This replaces the
paper's coset enumeration of `P_s/S_s` (`app:matrix-links`) by preimages under the block
homomorphisms. -/
theorem fac_mblk : ∀ c₀ : ℕ, ∃ alg : LinksInst → List FMat,
    ComputableInPolyTime alg LinksInst.enc (encList QTMTInst.encFMat) ∧
    ∀ J : LinksInst, J.Valid c₀ →
      LiftsOK J.base.base.p J.base.base.d J.base.base.H (alg J) ∧
      liftGroup J.base.base.H (alg J) = mblk J.base.base.H J.base.flag J.loc := by
  intro c₀
  obtain ⟨ps, hpsP, hps⟩ := Cited.sims71_pointwiseStabilizer
  obtain ⟨sc, hscP, hsc⟩ := Cited.sims71_succinctGens
  exact ⟨mblkAlg ps sc, mblkAlg_polyTime hpsP hscP, fun J hJ => mblkAlg_spec hps hsc hJ⟩

end GroupIso.MatrixGroup.LCLinks
