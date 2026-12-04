import GroupIso.MatrixGroup.LC.FacCentPolyTime

/-!
# `app:matrix-links`: the central elements of the local components, the sub-step

`centStep_polyTime`, `centAlg_polyTime`: polynomial time of the algorithm; `fac_central` (moved
here unchanged from `GroupIso.MatrixGroup.LC.FacSteps`): proved, with the pointwise stabiliser
(`Cited.sims71_pointwiseStabilizer`) and succinct generators (`Cited.sims71_succinctGens`).
-/

namespace GroupIso.MatrixGroup.LCLinks

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.ModAlg

/-- The encoding of the inputs `((J, gs), j)` of `centStep`. -/
noncomputable abbrev encCS : (LinksInst × List FMat) × ℕ ↪ List Bool :=
  encPair (encPair LinksInst.enc (encList QTMTInst.encFMat)) encUnary

/-- **`centStep` runs in polynomial time**, for polynomial-time pointwise stabilisers and
succinct generators. -/
theorem centStep_polyTime {ps : PermGrp × List ℕ → ElemsOut}
    (hps : ComputableInPolyTime ps (encPair PermGrp.enc (encList encUnary)) encElemsOut)
    {sc : PermGrp → List ℕ} (hsc : ComputableInPolyTime sc PermGrp.enc (encList encUnary)) :
    ComputableInPolyTime (fun q : (LinksInst × List FMat) × ℕ => centStep ps sc q.1.1 q.1.2 q.2)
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
  have hg2 := gens2_polyTime.comp hJj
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
  have hl2 := lifts2_polyTime.comp hJj
  dsimp only [Function.comp_def] at hl2
  have hlifts := (listAppend QTMTInst.encFMat).comp (hgs.prod hl2)
  dsimp only [Function.comp_def] at hlifts
  have hraw := matOpsF_evalL_polyTime.comp (((hp.prod hd).prod hlifts).prod hP)
  dsimp only [Function.comp_def] at hraw
  have hcs := compress_polyTime' hsc hp hd hbd hraw
  exact hcs

/-! ### The fold over the blocks -/

/-- **The size of a compressed list**: at most `(p^d)²` matrices in normal form. -/
theorem length_compress_le (sc : PermGrp → List ℕ) (p d b : ℕ) (Ms : List FMat) :
    (encList QTMTInst.encFMat (compress sc p d b Ms)).length ≤
      (allVecs p d b).length * (allVecs p d b).length * (2 * cleanMatSize p d + 1) := by
  refine (length_encList_le _ _ (b := cleanMatSize p d) fun M hM => ?_).trans ?_
  · unfold compress at hM
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hM
    exact length_normF_le _ _ _
  · unfold compress
    rw [List.length_map]
    exact Nat.mul_le_mul_right _ (List.length_take_le _ _)

theorem foldl_size_le {β α π : Type} (enc : β ↪ List Bool) (step : π → β → α → β) (par : π)
    (C : ℕ) (hC : ∀ acc a, (enc (step par acc a)).length ≤ C) :
    ∀ (l : List α) (acc : β), (enc (l.foldl (step par) acc)).length ≤ max (enc acc).length C := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    rw [List.foldl_cons]
    exact (ih _).trans (by have := hC acc a; omega)

/-- The encoding of the inputs `((J, gs), js)` of `centAlg`. -/
noncomputable abbrev encCA : (LinksInst × List FMat) × List ℕ ↪ List Bool :=
  encPair (encPair LinksInst.enc (encList QTMTInst.encFMat)) (encList encUnary)

/-- **`centAlg` runs in polynomial time**. -/
theorem centAlg_polyTime {ps : PermGrp × List ℕ → ElemsOut}
    (hps : ComputableInPolyTime ps (encPair PermGrp.enc (encList encUnary)) encElemsOut)
    {sc : PermGrp → List ℕ} (hsc : ComputableInPolyTime sc PermGrp.enc (encList encUnary)) :
    ComputableInPolyTime (centAlg ps sc) encCA (encList QTMTInst.encFMat) := by
  have hJ : ComputableInPolyTime (fun x : (LinksInst × List FMat) × List ℕ => x.1.1) encCA
      LinksInst.enc := (fst _ _).comp (fst _ _)
  have hp := LC.p_polyTime.comp (linksBase_polyTime.comp hJ)
  dsimp only [Function.comp_def] at hp
  have hd := LC.d_polyTime.comp (linksBase_polyTime.comp hJ)
  dsimp only [Function.comp_def] at hd
  have hbd := LC.budget_polyTime.comp (linksBase_polyTime.comp hJ)
  dsimp only [Function.comp_def] at hbd
  have hN := (length_list _).comp (allVecs_polyTime' hp hd hbd)
  dsimp only [Function.comp_def] at hN
  have hstep := centStep_polyTime hps hsc
  refine foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : (LinksInst × List FMat) × List ℕ => x.1.1) (list := fun x => x.2)
    (init := fun x => x.1.2) (step := centStep ps sc) hJ (snd _ _) ((snd _ _).comp (fst _ _))
    hstep (B := fun x => (encCA x).length +
      (allVecs (pOf x.1.1) (dOf x.1.1) (bdOf x.1.1)).length *
        (allVecs (pOf x.1.1) (dOf x.1.1) (bdOf x.1.1)).length *
          (2 * cleanMatSize (pOf x.1.1) (dOf x.1.1) + 1)) ?_ ?_
  · have hpB := hp.polyBounded_length
    have hdB := hd.polyBounded_length
    have hNB := hN.polyBounded_length
    simp only [encUnary_apply, List.length_replicate] at hpB hdB hNB
    unfold cleanMatSize
    exact PolyBounded.self.add ((hNB.mul hNB).mul (((PolyBounded.const 2).mul
      (hdB.mul (((PolyBounded.const 2).mul (hdB.mul (((PolyBounded.const 2).mul
        (((PolyBounded.const 2).mul hpB).add (PolyBounded.const 1))).add
          (PolyBounded.const 1)))).add (PolyBounded.const 1)))).add (PolyBounded.const 1)))
  · intro x i _
    refine (foldl_size_le (QTMTInst.encFMat |> encList) (centStep ps sc) x.1.1 _
      (fun acc a => length_compress_le sc _ _ _ _) _ _).trans ?_
    have : (encList QTMTInst.encFMat x.1.2).length ≤ (encCA x).length := by
      simp only [encCA, length_encPair]
      omega
    omega

/-- **Central elements of the local components** (`app:matrix-links`). For every
constant `c₀`, given a valid instance of `app:matrix-links`, lifts `gs` of a subgroup
`A = ⟨gs⟩·O_p(H)` of `M_blk` and block indices `js`, lifts generating the subgroup of the
elements of `A` central modulo the block kernel in the local component preimage `Ŝ_j` for every
`j ∈ js` are computable in time `p^{O(d)}·poly(insize)`. For `js = [s]` this is the kernel `J_s`
of `A → S_s/Z(S_s)`; for longer lists, the intersection of these kernels.

Proof: the algorithm `centAlg` treats the blocks one after the other (`centAlg_spec`,
`centAlg_polyTime`). For a block `j`, with the block homomorphism `ψ` to `GL(F_p^n)`
(`n = d_j`) and the group `S̄` of the block matrices of the listed lifts of `Ŝ_j`, an element
`a ∈ A` is central modulo the block kernel iff `ψ a` centralises `S̄` (`cen_iff_comm`), iff
`ψ a` lies in the centre `F` of the commutant `E = End_{S̄}(F_p^n)` (`exists_fUnits_of_central`).
`F_p^n` is semisimple and homogeneous under `S̄` (`app:matrix-homogeneous`), so
`dim F ≤ n` (`finrank_center_le`) and the units of `F` are enumerated (`fUnits`). The group
generated by the pairs `(a, ψ a)` and `(1, z)`, `z ∈ F^×`, acting on `F_p^d ⊔ F_p^n`, has
pointwise stabiliser of `F_p^n` equal to `{(a, 1) : ψ a ∈ ⟨F^×⟩}` (`pairs_stab_iff`);
`Cited.sims71_pointwiseStabilizer` computes it with straight-line programs, which are evaluated on
the listed lifts (`rawOf_spec`), and `Cited.sims71_succinctGens` keeps at most `(p^d)²`
generators (`compress_spec`). This replaces the paper's actions on the natural projective space
of a classical factor and on the letters of an alternating factor (`app:matrix-links`) by one
construction that needs neither the type of the factor nor the standard module `X_j`. -/
theorem fac_central : ∀ c₀ : ℕ, ∃ alg : (LinksInst × List FMat) × List ℕ → List FMat,
    ComputableInPolyTime alg
      (encPair (encPair LinksInst.enc (encList QTMTInst.encFMat)) (encList encUnary))
      (encList QTMTInst.encFMat) ∧
    ∀ (J : LinksInst) (gs : List FMat) (js : List ℕ), J.Valid c₀ →
      LiftsOK J.base.base.p J.base.base.d J.base.base.H gs →
      liftGroup J.base.base.H gs ≤ mblk J.base.base.H J.base.flag J.loc →
      (∀ j ∈ js, j < FlagOut.t J.base.flag) →
      LiftsOK J.base.base.p J.base.base.d J.base.base.H (alg ((J, gs), js)) ∧
      ∀ g, g ∈ liftGroup J.base.base.H (alg ((J, gs), js)) ↔
        g ∈ liftGroup J.base.base.H gs ∧ ∀ j ∈ js,
          CentralMod (localS J.base.base.H J.base.flag J.loc j)
            (blockKer J.base.base.H (FlagOut.L J.base.base.p J.base.base.d J.base.flag j)
              (FlagOut.U J.base.base.p J.base.base.d J.base.flag j)) g := by
  intro c₀
  obtain ⟨ps, hpsP, hps⟩ := Cited.sims71_pointwiseStabilizer
  obtain ⟨sc, hscP, hsc⟩ := Cited.sims71_succinctGens
  exact ⟨centAlg ps sc, centAlg_polyTime hpsP hscP, fun J gs js hJ hgs hle hjs =>
    centAlg_spec hps hsc hJ js gs hgs hle hjs⟩

end GroupIso.MatrixGroup.LCLinks
