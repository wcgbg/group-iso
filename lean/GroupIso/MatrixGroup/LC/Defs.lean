import GroupIso.MatrixGroup.Components

/-!
# `thm:large-component`: encodings and projections

`thm:large-component`, proof `thm:large-component`. Shared vocabulary for the
reduction in `GroupIso.MatrixGroup.LC`:

* `encLocalOut`, `encFactorOut`, `encCoordOut`, `encLinkData`: the encodings of the components of
  `LargeCompOut` (the same as in `encLargeCompOut`).
* `base_polyTime`, `flag_polyTime`, `t_polyTime`: projections of an instance and the number of
  blocks, in polynomial time.
-/

namespace GroupIso.MatrixGroup.LC

open Turing.MultiTapeTM

/-- The encoding of a local output (item 1 for one block). -/
noncomputable abbrev encLocalOut : LocalOut ↪ List Bool :=
  encOption (encPair (encList QTMTInst.encFMat) (encList (encList QTMTInst.encFVec)))

/-- The encoding of a factor output (item 2 for one factor). -/
noncomputable abbrev encFactorOut : FactorOut ↪ List Bool :=
  encPair (encList encUnary) (encPair (encList QTMTInst.encFMat) (encList QTMTInst.encFMat))

/-- The encoding of a coordinate output (item 4 for one block). -/
noncomputable abbrev encCoordOut : CoordOut ↪ List Bool :=
  encOption (encPair (encList encUnary) (encPair encUnary
    (encPair QTMTInst.encFMat (encList QTMTInst.encFMat))))

/-- The data of a diagonal link without its two block indices: the image `θ'` of the generator,
the natural/dual alternative and the intertwiner. -/
abbrev LinkData : Type := FElt × Bool × FMat

/-- The encoding of `LinkData`. -/
noncomputable abbrev encLinkData : LinkData ↪ List Bool :=
  encPair QTMTInst.encElt (encPair encBool QTMTInst.encFMat)

/-- The encoding of a link output (item 4 for one link). -/
noncomputable abbrev encLinkOut : LinkOut ↪ List Bool :=
  encPair encUnary (encPair encUnary encLinkData)

theorem encLargeCompOut_eq : encLargeCompOut = encPair (encList encLocalOut)
    (encPair (encList encFactorOut) (encPair (encList QTMTInst.encFMat)
      (encPair (encList encCoordOut) (encList encLinkOut)))) := rfl

/-! ### Projections -/

theorem tuple_polyTime : ComputableInPolyTime LargeCompInst.equivTuple LargeCompInst.enc
    (encPair MatGrpInst.enc encFlagOut) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem base_polyTime : ComputableInPolyTime (fun J : LargeCompInst => J.base) LargeCompInst.enc
    MatGrpInst.enc :=
  (ComputableInPolyTime.fst _ _).comp tuple_polyTime

theorem flag_polyTime : ComputableInPolyTime (fun J : LargeCompInst => J.flag) LargeCompInst.enc
    encFlagOut :=
  (ComputableInPolyTime.snd _ _).comp tuple_polyTime

/-- The number of blocks as the length of a flattened list. -/
theorem t_eq (o : FlagOut) : FlagOut.t o =
    ((List.range o.1.length).flatMap fun i => List.range (o.2.getD i []).length).length := by
  simp [FlagOut.t, FlagOut.blockIdx, FlagOut.nblocks, FlagOut.len, List.length_flatMap]

theorem t_polyTime : ComputableInPolyTime (fun o : FlagOut => FlagOut.t o) encFlagOut encUnary := by
  have hlist : ComputableInPolyTime (fun o : FlagOut => List.range o.1.length) encFlagOut
      (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list _).comp (ComputableInPolyTime.fst _ _))
  have hf : ComputableInPolyTime (fun q : FlagOut × ℕ => List.range (q.1.2.getD q.2 []).length)
      (encPair encFlagOut encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list _).comp
      (ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) []))
  have h := (ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.flatMapWithInput (f := fun (o : FlagOut) (i : ℕ) =>
      List.range (o.2.getD i []).length) hlist hf)
  rw [show (fun o : FlagOut => FlagOut.t o) = _ from funext t_eq]
  exact h

end GroupIso.MatrixGroup.LC
