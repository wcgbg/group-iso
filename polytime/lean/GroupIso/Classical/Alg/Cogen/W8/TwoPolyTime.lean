import GroupIso.Classical.Alg.Cogen.W8.TwoDefs

/-!
# Step 1 of `family:representation-reduction` in characteristic two: `twoOut` in polynomial time

A helper for `W7Cogen.twoModel_core` (`family:representation-reduction`), namespace `GroupIso.W8Cogen`.
`twoOut I E₀` rearranges the output of the embedding algorithm `Alg.embAlg (I, E₀)` (the admissible
maps `Q → E₀`, the power `E₀^s` and its target coordinates; polynomial time by
`Alg.embAlg_polyTime`) and adds the presentation of `Q` (`qPres`: the dimension of `M` and the
generator matrices of `M`, by `Alg.dimML_polyTime'` and `Alg.genMatsL_polyTime'`).
-/

namespace GroupIso.W8Cogen

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.GroupIsoSec.CohomAlg2
  Turing.MultiTapeTM ComputableInPolyTime

/-- `twoOut` on tuples, from the instance and the output of `embAlg`. -/
def twoOutT (x : ReprRedInst.Tuple × ReprRedOut.Tuple) : ReprRedOut.Tuple :=
  (((dimML x.1.2.2.2.2.1 x.1.2.2.2.2.2.1,
      genMatsL x.1.1 (dimML x.1.2.2.2.2.1 x.1.2.2.2.2.2.1) x.1.2.1 x.1.2.2.1 x.1.2.2.2.1,
      x.1.2.2.2.2.2.1, x.1.2.2.2.2.1), x.2.1.2),
    [], x.2.2.1, [], x.2.2.2.2.2.1, x.2.2.2.2.2.2)

theorem twoOutT_polyTime : ComputableInPolyTime twoOutT (encPair encTI encTO) encTO := by
  unfold twoOutT
  polytime

theorem equivTuple_twoOut (I : ReprRedInst) (o : ReprRedOut) :
    ReprRedOut.equivTuple (twoOut I o) =
      twoOutT (ReprRedInst.equivTuple I, ReprRedOut.equivTuple (embAlg (I, o))) := by
  obtain ⟨p, dims, gens, shape, P, N, budget⟩ := I
  rfl

/-- **`twoOut` runs in polynomial time.** -/
theorem twoOut_polyTime : ComputableInPolyTime (fun x : ReprRedInst × ReprRedOut => twoOut x.1 x.2)
    (encPair ReprRedInst.enc ReprRedOut.enc) ReprRedOut.enc := by
  have hI : ComputableInPolyTime ReprRedInst.equivTuple ReprRedInst.enc encTI :=
    ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]
  have hO : ComputableInPolyTime ReprRedOut.equivTuple ReprRedOut.enc encTO :=
    ComputableInPolyTime.of_eq fun _ => by rw [ReprRedOut.enc, encOfEquiv_apply]
  have hout : ComputableInPolyTime ReprRedOut.equivTuple.symm encTO ReprRedOut.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [ReprRedOut.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hin : ComputableInPolyTime
      (fun x : ReprRedInst × ReprRedOut => (ReprRedInst.equivTuple x.1,
        ReprRedOut.equivTuple (embAlg x))) (encPair ReprRedInst.enc ReprRedOut.enc)
      (encPair encTI encTO) :=
    (hI.comp (ComputableInPolyTime.fst _ _)).prod (hO.comp embAlg_polyTime)
  have heq : (fun x : ReprRedInst × ReprRedOut => twoOut x.1 x.2) = fun x =>
      ReprRedOut.equivTuple.symm (twoOutT (ReprRedInst.equivTuple x.1,
        ReprRedOut.equivTuple (embAlg x))) := by
    funext x
    rw [← equivTuple_twoOut, Equiv.symm_apply_apply]
  rw [heq]
  exact hout.comp (twoOutT_polyTime.comp hin)

end GroupIso.W8Cogen
