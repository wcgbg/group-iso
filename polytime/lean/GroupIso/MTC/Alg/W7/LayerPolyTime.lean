import GroupIso.MTC.Alg.W7.PolyTime

/-!
# One radical layer of the lifting: polynomial time of the whole step

The instance builder `atInst` (`atInst_polyTime`), the answer `finishL` (`finishT_polyTime`) and
the whole layer `layerAlg` (`layerAlg_polyTime`) are polynomial-time, for polynomial-time
algorithms `flA` (`layer_flag`), `atA` (`prop:affine-transporter-flag`) and `sg` (succinct
generating sets). The number `q^{2n} ≤ budget²` of numbered vectors and the number
`q ≤ budget` of field elements enter in unary through the budget.
-/

namespace GroupIso.W7MTC

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC
  GroupIso.W5MTC GroupIso.FqLA ComputableInPolyTime

theorem normInst_equivTuple_polyTime :
    ComputableInPolyTime NormInst.equivTuple NormInst.enc NormInst.encTuple :=
  ComputableInPolyTime.of_eq fun _ => by rw [NormInst.enc, encOfEquiv_apply]

/-- The encoding of the inputs of `atInst`, on tuples. -/
abbrev encAtIn : NormInst.Tuple × FlagOut × FPair × List FPair ↪ List Bool :=
  encPair NormInst.encTuple (encPair encFlagOut (encPair encFPair (encList encFPair)))

/-- The instance builder on tuples. -/
def atInstT (z : NormInst.Tuple × FlagOut × FPair × List FPair) : ATInst.Tuple :=
  ATInst.equivTuple (atInst (NormInst.equivTuple.symm z.1) z.2.1 z.2.2.1 z.2.2.2)

theorem atInstT_polyTime : ComputableInPolyTime atInstT encAtIn encATT := by
  have e : atInstT = fun z => ((z.1.1.1, z.1.1.2),
      numP ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2.2.2.2,
      z.2.2.2.map (permP ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 (numP ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1
        z.1.2.2.2.2.2)),
      DQ ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.1,
      z.2.2.2.map (LmL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.1),
      z.2.2.2.map (cvL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.1),
      z.2.1.2.2.2.map (fun L => L.map fun P =>
        lamQL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.1 (pairToVec z.1.2.1 P)),
      zeroV ⟨z.1.1.1, z.1.1.2⟩ (DQ ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.1),
      lamQL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.1 (pairToVec z.1.2.1
        (deltaL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2.2.2.1 z.2.2.1)),
      z.1.2.1 + z.1.2.1, z.1.2.2.2.2.2 * z.1.2.2.2.2.2) := rfl
  rw [e]
  polytime

theorem atInst_polyTime : ComputableInPolyTime
    (fun z : NormInst × FlagOut × FPair × List FPair => atInst z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair NormInst.enc (encPair encFlagOut (encPair encFPair (encList encFPair))))
    MTC.ATInst.enc := by
  have hin : ComputableInPolyTime (fun z : NormInst × FlagOut × FPair × List FPair =>
      (NormInst.equivTuple z.1, z.2))
      (encPair NormInst.enc (encPair encFlagOut (encPair encFPair (encList encFPair))))
      encAtIn := (normInst_equivTuple_polyTime.comp (fst _ _)).prod (snd _ _)
  have hout : ComputableInPolyTime MTC.ATInst.equivTuple.symm encATT MTC.ATInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [MTC.ATInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have h := hout.comp (atInstT_polyTime.comp hin)
  convert h using 1
  funext z
  simp [atInstT]

/-- The encoding of the inputs of `finishL`, on tuples. -/
abbrev encFinIn : (NormInst.Tuple × FlagOut × FPair) × (List ℕ × List (List ℕ)) ↪ List Bool :=
  encPair (encPair NormInst.encTuple (encPair encFlagOut encFPair))
    (encPair (encList encUnary) (encList (encList encUnary)))

theorem finishT_polyTime {sg : SgPAlg}
    (hsg : ComputableInPolyTime sg (encPair encUnary (encList (encList encUnary)))
      (encList encUnary)) :
    ComputableInPolyTime (fun z : (NormInst.Tuple × FlagOut × FPair) × (List ℕ × List (List ℕ)) =>
      finishL ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 z.1.2.1 sg
        (numP ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 z.1.1.2.2.2.2.2) z.1.1.2.2.2.2.2
        z.1.1.2.2.2.2.1 z.1.2.2 z.2) encFinIn SSQInst.encOut := by
  have hG : ComputableInPolyTime
      (fun z : (NormInst.Tuple × FlagOut × FPair) × (List ℕ × List (List ℕ)) =>
        gensT ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 z.1.2.1
          (numP ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 z.1.1.2.2.2.2.2) z.1.1.2.2.2.2.2 z.2.2)
      encFinIn (encList encFPair) := by polytime
  have hM : ComputableInPolyTime
      (fun z : (NormInst.Tuple × FlagOut × FPair) × (List ℕ × List (List ℕ)) =>
        numP ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 z.1.1.2.2.2.2.2) encFinIn encUnary := by polytime
  have hperm : ComputableInPolyTime
      (fun q : ((NormInst.Tuple × FlagOut × FPair) × (List ℕ × List (List ℕ))) × FPair =>
        permP ⟨q.1.1.1.1.1, q.1.1.1.1.2⟩ q.1.1.1.2.1
          (numP ⟨q.1.1.1.1.1, q.1.1.1.1.2⟩ q.1.1.1.2.1 q.1.1.1.2.2.2.2.2) q.2)
      (encPair encFinIn encFPair) (encList encUnary) := by polytime
  have hcall := hsg.comp (g := fun z : (NormInst.Tuple × FlagOut × FPair) ×
      (List ℕ × List (List ℕ)) => (numP ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 z.1.1.2.2.2.2.2,
        (gensT ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 z.1.2.1
          (numP ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 z.1.1.2.2.2.2.2) z.1.1.2.2.2.2.2 z.2.2).map
          (permP ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1
            (numP ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 z.1.1.2.2.2.2.2))))
    (hM.prod (mapWithInput hG hperm))
  have hget : ComputableInPolyTime
      (fun q : ((NormInst.Tuple × FlagOut × FPair) × (List ℕ × List (List ℕ))) × ℕ =>
        (gensT ⟨q.1.1.1.1.1, q.1.1.1.1.2⟩ q.1.1.1.2.1 q.1.1.2.1
          (numP ⟨q.1.1.1.1.1, q.1.1.1.1.2⟩ q.1.1.1.2.1 q.1.1.1.2.2.2.2.2) q.1.1.1.2.2.2.2.2
          q.1.2.2).getD q.2 ([], []))
      (encPair encFinIn encUnary) encFPair :=
    listGetDWithInput (hG.comp (fst _ _)) (snd _ _) _
  have hw : ComputableInPolyTime
      (fun z : (NormInst.Tuple × FlagOut × FPair) × (List ℕ × List (List ℕ)) =>
        some (mulP ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 (invP ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1
          (witL ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 z.1.2.1
            (numP ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 z.1.1.2.2.2.2.2) z.1.1.2.2.2.2.1 z.1.2.2 z.2.1))
          z.1.2.2)) encFinIn (encOption encFPair) := by polytime
  exact hw.prod (mapWithInput hcall hget)

/-- **Polynomial time of one layer**, for polynomial-time algorithms `flA`, `atA`, `sg`. -/
theorem layerAlg_polyTime {flA : NormInst × ℕ → FlagOut} {atA : MTC.ATInst → TransOut}
    {sg : SgPAlg} (hfl : ComputableInPolyTime flA encFlagIn encFlagOut)
    (hat : ComputableInPolyTime atA MTC.ATInst.enc QTMTInst.encOut)
    (hsg : ComputableInPolyTime sg (encPair encUnary (encList (encList encUnary)))
      (encList encUnary)) :
    ComputableInPolyTime (layerAlg flA atA sg) encLayerIn SSQInst.encOut := by
  have hx : ComputableInPolyTime (fun z : NormInst × ℕ × FPair × List FPair => z.1)
      encLayerIn NormInst.enc := fst _ _
  have hfo : ComputableInPolyTime (fun z : NormInst × ℕ × FPair × List FPair => flA (z.1, z.2.1))
      encLayerIn encFlagOut := hfl.comp (hx.prod (snd _ _).fst')
  have hAT := hat.comp (atInst_polyTime.comp (g := fun z : NormInst × ℕ × FPair × List FPair =>
    (z.1, flA (z.1, z.2.1), z.2.2.1, z.2.2.2)) (hx.prod (hfo.prod (snd _ _).snd')))
  have hfin := (finishT_polyTime hsg).comp (g := fun q : (NormInst × ℕ × FPair × List FPair) ×
      (List ℕ × List (List ℕ)) => ((NormInst.equivTuple q.1.1, flA (q.1.1, q.1.2.1), q.1.2.2.1),
        q.2))
    ((((normInst_equivTuple_polyTime.comp hx).comp (fst _ _)).prod ((hfo.comp (fst _ _)).prod
      (((snd _ _).snd'.fst').comp (fst _ _)))).prod (snd _ _))
  unfold layerAlg
  exact optionElimWithInput hAT (const (none, [])) hfin

end GroupIso.W7MTC
