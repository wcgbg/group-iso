import GroupIso.Deg2.R2.ConvSubstPT
import GroupIso.Deg2.Alg3.CompHom
import GroupIso.Deg2.Alg3.Proj

/-!
# The conversion: deleting unused converted factors, the algorithm

`rewrite:step-flag` ("delete unused factors") and `transport:charge-conversion-dimension-it-removes`. The drop step of `conv_drop`
(`Deg2/R2/ConvDropMain.lean`) on a call `f` and flags `del` (the modules to delete):

* `keepIdx f del` (`Deg2/R2/ConvDrop.lean`): the kept modules, in order; the new module `j` is the
  old module `keepIdx[j]`, and the old module `i` gets the new index `newIdx del i`, the number of
  kept modules before it;
* `dropDims`, `dropReps`: the dimensions and generator matrices of the kept modules;
* `dropShape`: the tensor shape with the factor indices renumbered by `newIdx`;
* `dropInst`: the instance, as the coordinate projection `projInst` (`Deg2/Alg3/Proj.lean`) onto
  all coordinates `0, …, D - 1` (so `N`, `P`, `c`, `x`, `y` are unchanged on valid inputs);
* `dropBook`: the kinds, summands and parents of the kept modules; positions, `b` and `d` are
  copied;
* `dropCall` and its polynomial-time certificate `dropCall_polyTime`.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg3 GroupIso.Deg2.Alg2.FpA Turing.MultiTapeTM
  ComputableInPolyTime

/-! ### The kept modules -/

section Keep

variable {f : CallSt} {del : List Bool}

theorem mem_keepIdx {i : ℕ} : i ∈ keepIdx f del ↔ i < nmod f ∧ del.getD i false = false := by
  simp [keepIdx]

theorem keepIdx_lt {i : ℕ} (hi : i < (keepIdx f del).length) :
    (keepIdx f del).getD i 0 < nmod f := by
  rw [List.getD_eq_getElem _ _ hi]
  exact (mem_keepIdx.1 (List.getElem_mem hi)).1

theorem keepIdx_nodup : (keepIdx f del).Nodup := (List.nodup_range).filter _

theorem keepIdx_inj {i i' : ℕ} (hi : i < (keepIdx f del).length) (hi' : i' < (keepIdx f del).length)
    (h : (keepIdx f del).getD i 0 = (keepIdx f del).getD i' 0) : i = i' := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h
  exact (keepIdx_nodup.getElem_inj_iff).1 h

theorem exists_keepIdx {i : ℕ} (h : i ∈ keepIdx f del) :
    ∃ i' < (keepIdx f del).length, (keepIdx f del).getD i' 0 = i := by
  obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨i', hi', List.getD_eq_getElem _ _ hi'⟩

end Keep

/-! ### The dropped call -/

/-- The new index of the module `i`: the number of kept modules before it. -/
def newIdx (del : List Bool) (i : ℕ) : ℕ :=
  ((List.range i).filter fun k => !del.getD k false).length

/-- A factor with its module renumbered. -/
def dropFac (del : List Bool) (x : Factor) : Factor := ⟨newIdx del x.idx, x.dual, x.twist⟩

/-- The tensor shape with the factors renumbered. -/
def dropShape (del : List Bool) (Z : TensorShape) : TensorShape := Z.map (List.map (dropFac del))

/-- The dimensions of the kept modules. -/
def dropDims (f : CallSt) (del : List Bool) : List ℕ :=
  (keepIdx f del).map fun i => f.1.dims.getD i 0

/-- The generator matrices of the kept modules. -/
def dropReps (f : CallSt) (del : List Bool) : List (List FMat) :=
  f.1.reps.map fun r => (keepIdx f del).map fun i => r.getD i []

/-- **The instance of the dropped call**: the kept modules and the renumbered shape, with the
data read at all coordinates. -/
def dropInst (f : CallSt) (del : List Bool) : QTMTInst :=
  projInst f.1 (dropDims f del) (dropReps f del) (dropShape del f.1.shape)
    (List.range f.1.x.length)

/-- The bookkeeping of the dropped call. -/
def dropBook (f : CallSt) (del : List Bool) : Book :=
  ((keepIdx f del).map (kindOf f), (keepIdx f del).map (blocksOf f),
    (keepIdx f del).map (parentOf f), f.2.2.2.2.1, f.2.2.2.2.2.1, f.2.2.2.2.2.2)

/-- **The dropped call.** -/
def dropCall (x : CallSt × List Bool) : CallSt := (dropInst x.1 x.2, dropBook x.1 x.2)

/-! ### Polynomial time -/

section PolyTime

/-- The encoding of the input of the drop step. -/
noncomputable abbrev encDIn : CallSt × List Bool ↪ List Bool := encPair encCallSt (encList encBool)

theorem keepIdx_polyTime : ComputableInPolyTime (fun x : CallSt × List Bool => keepIdx x.1 x.2)
    encDIn (encList encUnary) := by
  have h2 := nmod_polyTime
  unfold keepIdx
  polytime

theorem newIdx_polyTime : ComputableInPolyTime (fun q : List Bool × ℕ => newIdx q.1 q.2)
    (encPair (encList encBool) encUnary) encUnary := by
  have ht : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => !q.1.1.getD q.2 false)
      (encPair (encPair (encList encBool) encUnary) encUnary) encBool := by polytime
  have hf := filterWithInput (test := fun (q : List Bool × ℕ) (k : ℕ) => !q.1.getD k false)
    (list := fun q => List.range q.2) (by polytime) ht
  unfold newIdx
  exact (length_list _).comp hf

theorem selV_polyTime : ComputableInPolyTime (fun q : List ℕ × FVec => selV q.1 q.2)
    (encPair (encList encUnary) encFVec) encFVec := by
  unfold selV
  polytime

/-- The tuple form of the dropped instance. -/
def dropTuple (x : CallSt × List Bool) : QTMTInst.Tuple :=
  ((QTMTInst.equivTuple x.1.1).1, (QTMTInst.equivTuple x.1.1).2.1,
    (QTMTInst.equivTuple x.1.1).2.2.1, dropDims x.1 x.2, dropReps x.1 x.2,
    (QTMTInst.equivTuple x.1.1).2.2.2.2.2.1.map
      (List.map fun t => (newIdx x.2 t.1, t.2.1, t.2.2)),
    x.1.1.P.map (selV (List.range x.1.1.x.length)), x.1.1.N.map (selV (List.range x.1.1.x.length)),
    x.1.1.c.map (selV (List.range x.1.1.x.length)), selV (List.range x.1.1.x.length) x.1.1.x,
    selV (List.range x.1.1.x.length) x.1.1.y, (QTMTInst.equivTuple x.1.1).2.2.2.2.2.2.2.2.2.2.2)

theorem dropInst_eq (x : CallSt × List Bool) :
    dropInst x.1 x.2 = QTMTInst.equivTuple.symm (dropTuple x) := by
  rcases x with ⟨⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, xx, yy, bud⟩, bk⟩, del⟩
  simp [dropInst, dropTuple, projInst, dropShape, dropFac, QTMTInst.equivTuple,
    Function.comp_def]

theorem dropTuple_polyTime : ComputableInPolyTime dropTuple encDIn encQT := by
  have ht := tupleC_polyTime.comp (fst encCallSt (encList encBool))
  have hk := keepIdx_polyTime
  have hn := newIdx_polyTime
  have hs := selV_polyTime
  have hd := dimsF_polyTime.comp (fst encCallSt (encList encBool))
  have hr := repsF_polyTime.comp (fst encCallSt (encList encBool))
  have hP := PF_polyTime.comp (fst encCallSt (encList encBool))
  have hN := NF_polyTime.comp (fst encCallSt (encList encBool))
  have hc := cF_polyTime.comp (fst encCallSt (encList encBool))
  have hx := xF_polyTime.comp (fst encCallSt (encList encBool))
  have hy := yF_polyTime.comp (fst encCallSt (encList encBool))
  have hdims : ComputableInPolyTime (fun x : CallSt × List Bool => dropDims x.1 x.2) encDIn
      (encList encUnary) := by
    have hd' := hd.comp (fst encDIn encUnary)
    unfold dropDims
    refine mapWithInput (f := fun (x : CallSt × List Bool) (i : ℕ) => x.1.1.dims.getD i 0) hk ?_
    exact listGetDWithInput hd' (snd _ _) 0
  have hreps : ComputableInPolyTime (fun x : CallSt × List Bool => dropReps x.1 x.2) encDIn
      (encList (encList QTMTInst.encFMat)) := by
    unfold dropReps
    refine mapWithInput hr ?_
    have hk' := hk.comp (fst encDIn (encList QTMTInst.encFMat))
    refine mapWithInput hk' ?_
    polytime
  have hsh : ComputableInPolyTime (fun x : CallSt × List Bool =>
      (QTMTInst.equivTuple x.1.1).2.2.2.2.2.1.map
        (List.map fun t => (newIdx x.2 t.1, t.2.1, t.2.2))) encDIn encShapeT := by
    have hl : ComputableInPolyTime (fun x : CallSt × List Bool =>
        (QTMTInst.equivTuple x.1.1).2.2.2.2.2.1) encDIn encShapeT := by polytime
    refine mapWithInput (f := fun (x : CallSt × List Bool) (c : List (ℕ × Bool × ℕ)) =>
      c.map fun t => (newIdx x.2 t.1, t.2.1, t.2.2)) hl ?_
    refine mapWithInput (f := fun (q : (CallSt × List Bool) × List (ℕ × Bool × ℕ))
      (t : ℕ × Bool × ℕ) => (newIdx q.1.2 t.1, t.2.1, t.2.2)) (snd _ _) ?_
    have h1 : ComputableInPolyTime (fun q : ((CallSt × List Bool) × List (ℕ × Bool × ℕ)) ×
        (ℕ × Bool × ℕ) => newIdx q.1.1.2 q.2.1)
        (encPair (encPair encDIn (encList (encPair encUnary (encPair encBool encUnary))))
          (encPair encUnary (encPair encBool encUnary)))
        encUnary :=
      hn.comp (g := fun q : ((CallSt × List Bool) × List (ℕ × Bool × ℕ)) × (ℕ × Bool × ℕ) =>
        (q.1.1.2, q.2.1)) (by polytime)
    polytime
  have hsrc : ComputableInPolyTime (fun x : CallSt × List Bool => List.range x.1.1.x.length)
      encDIn (encList encUnary) := by polytime
  have hsel : ∀ {v : CallSt × List Bool → FVec}, ComputableInPolyTime v encDIn encFVec →
      ComputableInPolyTime (fun x => selV (List.range x.1.1.x.length) (v x)) encDIn encFVec :=
    fun {v} hv => hs.comp (g := fun x : CallSt × List Bool => (List.range x.1.1.x.length, v x))
      (hsrc.prod hv)
  have hselL : ∀ {l : CallSt × List Bool → List FVec}, ComputableInPolyTime l encDIn
      (encList encFVec) → ComputableInPolyTime
        (fun x => (l x).map (selV (List.range x.1.1.x.length))) encDIn (encList encFVec) :=
    fun hl => mapWithInput (f := fun (x : CallSt × List Bool) (v : FVec) =>
      selV (List.range x.1.1.x.length) v) hl
      (hs.comp (g := fun q : (CallSt × List Bool) × FVec => (List.range q.1.1.1.x.length, q.2))
        ((hsrc.comp (fst _ _)).prod (snd _ _)))
  have hPs := hselL hP
  have hNs := hselL hN
  have hcs := hselL hc
  have hxs := hsel hx
  have hys := hsel hy
  unfold dropTuple
  polytime

/-- **Polynomial time of the drop step.** -/
theorem dropCall_polyTime : ComputableInPolyTime dropCall encDIn encCallSt := by
  have hk := keepIdx_polyTime
  have hi : ComputableInPolyTime (fun x : CallSt × List Bool => dropInst x.1 x.2) encDIn
      QTMTInst.enc := by
    have e : (fun x : CallSt × List Bool => dropInst x.1 x.2) =
        fun x => QTMTInst.equivTuple.symm (dropTuple x) := funext dropInst_eq
    rw [e]
    exact qtOfTuple_polyTime.comp dropTuple_polyTime
  have hb : ComputableInPolyTime (fun x : CallSt × List Bool => dropBook x.1 x.2) encDIn
      encBook := by
    have hkind : ComputableInPolyTime (fun q : (CallSt × List Bool) × ℕ => kindOf q.1.1 q.2)
        (encPair encDIn encUnary) encUnary := by unfold kindOf; polytime
    have hblk : ComputableInPolyTime (fun q : (CallSt × List Bool) × ℕ => blocksOf q.1.1 q.2)
        (encPair encDIn encUnary) (encList encUnary) := by unfold blocksOf; polytime
    have hpar : ComputableInPolyTime (fun q : (CallSt × List Bool) × ℕ => parentOf q.1.1 q.2)
        (encPair encDIn encUnary) encUnary := by unfold parentOf; polytime
    have h1 := mapWithInput (f := fun (x : CallSt × List Bool) (i : ℕ) => kindOf x.1 i) hk hkind
    have h2 := mapWithInput (f := fun (x : CallSt × List Bool) (i : ℕ) => blocksOf x.1 i) hk hblk
    have h3 := mapWithInput (f := fun (x : CallSt × List Bool) (i : ℕ) => parentOf x.1 i) hk hpar
    unfold dropBook
    polytime
  unfold dropCall
  exact hi.prod hb

end PolyTime

end GroupIso.Deg2.W3Convert
