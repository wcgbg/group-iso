import GroupIso.Deg2.R2.ConvSubstDef

/-!
# The substitution of the auxiliary presentations: polynomial time

`substCall_polyTime`: for every number `r` of positions, `substCall r` is computable in
polynomial time. The tensor matrices have the dimensions `oldD` and `newD`, which are bounded by
the length of `x` and by `(3^r · |x| + 1) · |shape|`.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2.FpA Turing.MultiTapeTM ComputableInPolyTime

variable (r : ℕ)

section Pieces

theorem dimsF'_polyTime : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => x.1.1.dims)
    encSIn (encList encUnary) := dimsF_polyTime.comp (fst _ _)

theorem elimPres_polyTime' {γ β : Type} {enc : γ ↪ List Bool} {encB : β ↪ List Bool}
    {l : γ → List (Option AuxPres)} {i : γ → ℕ} {fb : γ → β} {body : γ → AuxPres → β}
    (hl : ComputableInPolyTime l enc (encList (encOption encAuxPres)))
    (hi : ComputableInPolyTime i enc encUnary) (hfb : ComputableInPolyTime fb enc encB)
    (hbody : ComputableInPolyTime (fun q : γ × AuxPres => body q.1 q.2) (encPair enc encAuxPres)
      encB) :
    ComputableInPolyTime (fun a => ((l a).getD (i a) none).elim (fb a) (body a)) enc encB :=
  optionElimWithInput (getPres_polyTime' hl hi) hfb hbody

/-- The input with a module index. -/
noncomputable abbrev encSIdx : (CallSt × List (Option AuxPres)) × ℕ ↪ List Bool :=
  encPair encSIn encUnary

theorem presI_polyTime : ComputableInPolyTime
    (fun q : (CallSt × List (Option AuxPres)) × ℕ => q.1.2) encSIdx
    (encList (encOption encAuxPres)) := (snd _ _).comp (fst _ _)

theorem dimsI_polyTime : ComputableInPolyTime
    (fun q : (CallSt × List (Option AuxPres)) × ℕ => q.1.1.1.dims) encSIdx (encList encUnary) :=
  dimsF_polyTime.comp ((fst _ _).comp (fst _ _))

theorem pI_polyTime : ComputableInPolyTime
    (fun q : (CallSt × List (Option AuxPres)) × ℕ => q.1.1.1.field.p) encSIdx encUnary :=
  cpOf_polyTime.comp ((fst _ _).comp (fst _ _))

theorem rangeDims_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => List.range x.1.1.dims.length) encSIn
    (encList encUnary) := by
  have := dimsF'_polyTime
  polytime

/-- A list indexed by the modules whose entries are read from the presentations. -/
theorem modList_polyTime {β : Type} {encB : β ↪ List Bool}
    {fb : (CallSt × List (Option AuxPres)) × ℕ → β}
    {body : (CallSt × List (Option AuxPres)) × ℕ → AuxPres → β}
    (hfb : ComputableInPolyTime fb encSIdx encB)
    (hbody : ComputableInPolyTime (fun q : ((CallSt × List (Option AuxPres)) × ℕ) × AuxPres =>
      body q.1 q.2) (encPair encSIdx encAuxPres) encB) :
    ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) =>
      (List.range x.1.1.dims.length).map fun i => (x.2.getD i none).elim (fb (x, i)) (body (x, i)))
      encSIn (encList encB) :=
  mapWithInput rangeDims_polyTime
    (elimPres_polyTime' (l := fun q : (CallSt × List (Option AuxPres)) × ℕ => q.1.2)
      (i := fun q => q.2) presI_polyTime (snd _ _) hfb hbody)

theorem pF_polyTime : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => x.1.1.field.p)
    encSIn encUnary :=
  cpOf_polyTime.comp (fst _ _)

theorem ndim_polyTime : ComputableInPolyTime
    (fun x : (CallSt × List (Option AuxPres)) × ℕ => ndim x.1.1 x.1.2 x.2)
    (encPair encSIn encUnary) encUnary := by
  unfold ndim
  exact elimPres_polyTime' (l := fun q : (CallSt × List (Option AuxPres)) × ℕ => q.1.2)
    (i := fun q => q.2) presI_polyTime (snd _ _) (by have := dimsI_polyTime; polytime)
    (by polytime)

theorem dimsN_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => dimsN x.1 x.2) encSIn (encList encUnary) := by
  unfold dimsN
  exact mapWithInput rangeDims_polyTime ndim_polyTime

theorem repsN_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => repsN x.1 x.2) encSIn (encList (encList encFMat)) := by
  have hr : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => x.1.1.reps)
      encSIn (encList (encList encFMat)) := repsF_polyTime.comp (fst _ _)
  have hrange : ComputableInPolyTime
      (fun x : CallSt × List (Option AuxPres) => List.range x.1.1.reps.length) encSIn
      (encList encUnary) := by polytime
  have hrow : ComputableInPolyTime (fun q : (CallSt × List (Option AuxPres)) × ℕ =>
      (List.range q.1.1.1.dims.length).map fun i =>
        (q.1.2.getD i none).elim ((q.1.1.1.reps.getD q.2 []).getD i []) fun pr => pr.2.2.1.getD q.2 [])
      encSIdx (encList encFMat) := by
    have hrange' : ComputableInPolyTime (fun q : (CallSt × List (Option AuxPres)) × ℕ =>
        List.range q.1.1.1.dims.length) encSIdx (encList encUnary) := by
      have := dimsI_polyTime; polytime
    have hrI : ComputableInPolyTime (fun q : (CallSt × List (Option AuxPres)) × ℕ => q.1.1.1.reps)
        encSIdx (encList (encList encFMat)) := repsF_polyTime.comp ((fst _ _).comp (fst _ _))
    refine mapWithInput hrange' ?_
    have hfb : ComputableInPolyTime (fun q : ((CallSt × List (Option AuxPres)) × ℕ) × ℕ =>
        (q.1.1.1.1.reps.getD q.1.2 []).getD q.2 []) (encPair encSIdx encUnary) encFMat :=
      listGetDWithInput (listGetDWithInput (hrI.comp (fst _ _)) ((snd _ _).comp (fst _ _)) [])
        (snd _ _) []
    have hbody : ComputableInPolyTime
        (fun q : (((CallSt × List (Option AuxPres)) × ℕ) × ℕ) × AuxPres => q.2.2.2.1.getD q.1.1.2 [])
        (encPair (encPair encSIdx encUnary) encAuxPres) encFMat :=
      listGetDWithInput (by polytime) ((snd _ _).comp ((fst _ _).comp (fst _ _))) []
    exact elimPres_polyTime'
      (l := fun q : ((CallSt × List (Option AuxPres)) × ℕ) × ℕ => q.1.1.2) (i := fun q => q.2)
      (presI_polyTime.comp (fst _ _)) (snd _ _) hfb hbody
  unfold repsN
  exact mapWithInput hrange hrow

theorem etaN_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => etaN x.1 x.2) encSIn (encList encFMat) := by
  have hd := dimsI_polyTime
  have hp := pI_polyTime
  unfold etaN
  exact modList_polyTime (fb := fun q => idMatP q.1.1.1.field.p (q.1.1.1.dims.getD q.2 0))
    (body := fun _ pr => pr.2.2.2.1) (by polytime) (by polytime)

theorem etaD_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => etaD x.1 x.2) encSIn (encList encFMat) := by
  have hd := dimsI_polyTime
  have hp := pI_polyTime
  have hd' : ComputableInPolyTime (fun q : ((CallSt × List (Option AuxPres)) × ℕ) × AuxPres =>
      q.1.1.1.1.dims) (encPair encSIdx encAuxPres) (encList encUnary) :=
    dimsI_polyTime.comp (fst _ _)
  unfold etaD
  exact modList_polyTime (fb := fun q => idMatP q.1.1.1.field.p (q.1.1.1.dims.getD q.2 0))
    (body := fun q pr => transL pr.1 (q.1.1.1.dims.getD q.2 0) pr.2.2.2.2.1) (by polytime)
    (by polytime)

theorem sigN_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => sigN x.1 x.2) encSIn (encList encFMat) := by
  have hd := dimsI_polyTime
  have hp := pI_polyTime
  unfold sigN
  exact modList_polyTime (fb := fun q => idMatP q.1.1.1.field.p (q.1.1.1.dims.getD q.2 0))
    (body := fun _ pr => pr.2.2.2.2.1) (by polytime) (by polytime)

theorem sigD_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => sigD x.1 x.2) encSIn (encList encFMat) := by
  have hd := dimsI_polyTime
  have hp := pI_polyTime
  have hd' : ComputableInPolyTime (fun q : ((CallSt × List (Option AuxPres)) × ℕ) × AuxPres =>
      q.1.1.1.1.dims) (encPair encSIdx encAuxPres) (encList encUnary) :=
    dimsI_polyTime.comp (fst _ _)
  unfold sigD
  exact modList_polyTime (fb := fun q => idMatP q.1.1.1.field.p (q.1.1.1.dims.getD q.2 0))
    (body := fun q pr => transL (q.1.1.1.dims.getD q.2 0) pr.1 pr.2.2.2.1) (by polytime)
    (by polytime)

theorem iotN_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => iotN x.1 x.2) encSIn (encList encFMat) := by
  have hd := dimsI_polyTime
  have hp := pI_polyTime
  unfold iotN
  exact modList_polyTime (fb := fun q => idMatP q.1.1.1.field.p (q.1.1.1.dims.getD q.2 0))
    (body := fun _ pr => transL pr.1 pr.1 pr.2.2.2.2.2.1) (by polytime) (by polytime)

theorem iotD_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => iotD x.1 x.2) encSIn (encList encFMat) := by
  have hd := dimsI_polyTime
  have hp := pI_polyTime
  unfold iotD
  exact modList_polyTime (fb := fun q => idMatP q.1.1.1.field.p (q.1.1.1.dims.getD q.2 0))
    (body := fun _ pr => transL pr.1 pr.1 pr.2.2.2.2.2.2) (by polytime) (by polytime)

theorem oldD_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => oldD x.1) encSIn encUnary := by
  have h := xF_polyTime
  unfold oldD
  exact (length_list _).comp (h.comp (fst _ _))

theorem shapeF'_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => shapeT x.1.1.shape) encSIn encShapeT :=
  shapeF_polyTime.comp (fst _ _)

/-- One step of `newD`. -/
def newDStep (par : ℕ × List ℕ) (acc : ℕ) (c : List (ℕ × Bool × ℕ)) : ℕ :=
  acc + capDim par.1 par.2 c

theorem newDStep_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × List ℕ) × ℕ) × List (ℕ × Bool × ℕ) => newDStep q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encUnary (encList encUnary)) encUnary)
      (encList (encPair encUnary (encPair encBool encUnary)))) encUnary := by
  unfold newDStep; polytime

theorem capN_polyTime : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => capN x.1 r)
    encSIn encUnary := by
  have hD := oldD_polyTime
  unfold capN; polytime

theorem newD_eq (f : CallSt) (pres : List (Option AuxPres)) :
    newD f pres r = (shapeT f.1.shape).foldl (newDStep (capN f r, dimsN f pres)) 0 := rfl

theorem newD_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => newD x.1 x.2 r) encSIn encUnary := by
  have hgrowth : PolyBounded (fun x : CallSt × List (Option AuxPres) => (encSIn x).length)
      (fun x => capN x.1 r + 1) := by
    have h1 : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => capN x.1 r + 1)
        encSIn encUnary := by have := capN_polyTime r; polytime
    exact h1.polyBounded
  have e : (fun x : CallSt × List (Option AuxPres) => newD x.1 x.2 r) =
      fun x => (shapeT x.1.1.shape).foldl (newDStep (capN x.1 r, dimsN x.1 x.2)) 0 :=
    funext fun x => newD_eq r x.1 x.2
  rw [e]
  exact foldlWith_of_bounded_growth (encA := encList (encPair encUnary (encPair encBool encUnary)))
    (encL := encShapeT) (encB := encUnary) (encP := encPair encUnary (encList encUnary))
    (par := fun x : CallSt × List (Option AuxPres) => (capN x.1 r, dimsN x.1 x.2))
    (list := fun x : CallSt × List (Option AuxPres) => shapeT x.1.1.shape)
    (init := fun _ => 0) (step := newDStep)
    ((capN_polyTime r).prod dimsN_polyTime) shapeF'_polyTime (const 0) newDStep_polyTime hgrowth
    fun x acc c _ => by
      have := capDim_le (capN x.1 r) (dimsN x.1 x.2) c
      simp only [newDStep, encUnary_apply, List.length_replicate]
      omega

theorem etaM_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => etaM x.1 x.2 r) encSIn encFMat := by
  unfold etaM
  exact tensorMatR_polyTime' pF_polyTime oldD_polyTime (newD_polyTime r) dimsF'_polyTime
    dimsN_polyTime etaN_polyTime etaD_polyTime shapeF'_polyTime

theorem sigM_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => sigM x.1 x.2 r) encSIn encFMat := by
  unfold sigM
  exact tensorMatR_polyTime' pF_polyTime (newD_polyTime r) oldD_polyTime dimsN_polyTime
    dimsF'_polyTime sigN_polyTime sigD_polyTime shapeF'_polyTime

theorem iotM_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => iotM x.1 x.2 r) encSIn encFMat := by
  unfold iotM
  exact tensorMatR_polyTime' pF_polyTime (newD_polyTime r) (newD_polyTime r) dimsN_polyTime
    dimsN_polyTime iotN_polyTime iotD_polyTime shapeF'_polyTime

theorem sigV_polyTime : ComputableInPolyTime
    (fun x : (CallSt × List (Option AuxPres)) × FVec => sigV x.1.1 x.1.2 r x.2)
    (encPair encSIn encFVec) encFVec := by
  unfold sigV
  exact matVecR_polyTime' (pF_polyTime.comp (fst _ _)) ((newD_polyTime r).comp (fst _ _))
    (oldD_polyTime.comp (fst _ _)) ((sigM_polyTime r).comp (fst _ _)) (snd _ _)

theorem kerVs_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => kerVs x.1 x.2 r) encSIn (encList encFVec) := by
  have hp := pF_polyTime.comp (fst encSIn encUnary)
  have hn := (newD_polyTime r).comp (fst encSIn encUnary)
  have ho := oldD_polyTime.comp (fst encSIn encUnary)
  have he := (etaM_polyTime r).comp (fst encSIn encUnary)
  have hi := (iotM_polyTime r).comp (fst encSIn encUnary)
  have hcol : ComputableInPolyTime (fun x : (CallSt × List (Option AuxPres)) × ℕ =>
      colL (newD x.1.1 x.1.2 r) x.2 (iotM x.1.1 x.1.2 r)) (encPair encSIn encUnary) encFVec :=
    colL_polyTime' hn (snd _ _) hi
  have hmv : ComputableInPolyTime (fun x : (CallSt × List (Option AuxPres)) × ℕ =>
      matVecR x.1.1.1.field.p (oldD x.1.1) (newD x.1.1 x.1.2 r) (etaM x.1.1 x.1.2 r)
        (colL (newD x.1.1 x.1.2 r) x.2 (iotM x.1.1 x.1.2 r))) (encPair encSIn encUnary) encFVec :=
    matVecR_polyTime' hp ho hn he hcol
  have hs : ComputableInPolyTime
      (fun x : (CallSt × List (Option AuxPres)) × ℕ =>
        sigV x.1.1 x.1.2 r (matVecR x.1.1.1.field.p (oldD x.1.1) (newD x.1.1 x.1.2 r)
          (etaM x.1.1 x.1.2 r) (colL (newD x.1.1 x.1.2 r) x.2 (iotM x.1.1 x.1.2 r))))
      (encPair encSIn encUnary) encFVec :=
    (sigV_polyTime r).comp (g := fun x : (CallSt × List (Option AuxPres)) × ℕ =>
      (x.1, matVecR x.1.1.1.field.p (oldD x.1.1) (newD x.1.1 x.1.2 r)
          (etaM x.1.1 x.1.2 r) (colL (newD x.1.1 x.1.2 r) x.2 (iotM x.1.1 x.1.2 r))))
      ((fst _ _).prod hmv)
  have hk : ComputableInPolyTime (fun x : (CallSt × List (Option AuxPres)) × ℕ => kerV x.1.1 x.1.2 r x.2)
      (encPair encSIn encUnary) encFVec := by
    unfold kerV
    exact vecAddP_polyTime' hp hn hcol (vecNegP_polyTime' hp hn hs)
  unfold kerVs
  exact mapWithInput (range.comp (newD_polyTime r)) hk

theorem NN_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => NN x.1 x.2 r) encSIn (encList encFVec) := by
  have hp := pF_polyTime
  have hn := newD_polyTime r
  have hk := kerVs_polyTime r
  have hN : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => x.1.1.N) encSIn
      (encList encFVec) := NF_polyTime.comp (fst _ _)
  have hs := sigV_polyTime r
  have := FpLA.spanBasis_polyTime
  unfold NN
  polytime

theorem PN_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => PN x.1 x.2 r) encSIn (encList encFVec) := by
  have hp := pF_polyTime
  have hn := newD_polyTime r
  have hk := kerVs_polyTime r
  have hP : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => x.1.1.P) encSIn
      (encList encFVec) := PF_polyTime.comp (fst _ _)
  have hs := sigV_polyTime r
  have := FpLA.spanBasis_polyTime
  unfold PN
  polytime

theorem qtOfTuple_polyTime :
    ComputableInPolyTime QTMTInst.equivTuple.symm encQT QTMTInst.enc :=
  of_eq fun t => by simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem instN_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => instN x.1 x.2 r) encSIn QTMTInst.enc := by
  have ht := tupleC_polyTime.comp (fst encCallSt (encList (encOption encAuxPres)))
  have hdims := dimsN_polyTime
  have hreps := repsN_polyTime
  have hN := NN_polyTime r
  have hP := PN_polyTime r
  have hs := sigV_polyTime r
  have hc : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => x.1.1.c) encSIn
      (encList encFVec) := cF_polyTime.comp (fst _ _)
  have hx : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => x.1.1.x) encSIn
      encFVec := xF_polyTime.comp (fst _ _)
  have hy : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => x.1.1.y) encSIn
      encFVec := yF_polyTime.comp (fst _ _)
  have hcs : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) =>
      x.1.1.c.map (sigV x.1 x.2 r)) encSIn (encList encFVec) := by polytime
  have hxs : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) =>
      sigV x.1 x.2 r x.1.1.x) encSIn encFVec :=
    hs.comp (g := fun x : CallSt × List (Option AuxPres) => (x, x.1.1.x)) (id'.prod hx)
  have hys : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) =>
      sigV x.1 x.2 r x.1.1.y) encSIn encFVec :=
    hs.comp (g := fun x : CallSt × List (Option AuxPres) => (x, x.1.1.y)) (id'.prod hy)
  have e : (fun x : CallSt × List (Option AuxPres) => instN x.1 x.2 r) = fun x =>
      QTMTInst.equivTuple.symm (((QTMTInst.equivTuple x.1.1).1, (QTMTInst.equivTuple x.1.1).2.1,
        (QTMTInst.equivTuple x.1.1).2.2.1, dimsN x.1 x.2, repsN x.1 x.2,
        (QTMTInst.equivTuple x.1.1).2.2.2.2.2.1, PN x.1 x.2 r, NN x.1 x.2 r,
        x.1.1.c.map (sigV x.1 x.2 r), sigV x.1 x.2 r x.1.1.x, sigV x.1 x.2 r x.1.1.y,
        (QTMTInst.equivTuple x.1.1).2.2.2.2.2.2.2.2.2.2.2) : QTMTInst.Tuple) := by
    funext x
    rcases x with ⟨⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, xx, yy, bud⟩, bk⟩, pres⟩
    simp [instN, updI, QTMTInst.equivTuple, Function.comp_def]
  rw [e]
  refine qtOfTuple_polyTime.comp ?_
  polytime

end Pieces

theorem kindsF_polyTime : ComputableInPolyTime (fun x : CallSt × ℕ => x.1.2.1)
    (encPair encCallSt encUnary) (encList encUnary) := by polytime

theorem parentsF_polyTime : ComputableInPolyTime (fun x : CallSt × ℕ => x.1.2.2.2.1)
    (encPair encCallSt encUnary) (encList encUnary) := by polytime

theorem firstAux_polyTime : ComputableInPolyTime (fun x : CallSt × ℕ => firstAux x.1 x.2)
    (encPair encCallSt encUnary) encUnary := by
  have hd : ComputableInPolyTime (fun x : CallSt × ℕ => List.range x.1.1.dims.length)
      (encPair encCallSt encUnary) (encList encUnary) := by
    have := dimsF_polyTime.comp (fst encCallSt encUnary); polytime
  have ht : ComputableInPolyTime (fun q : (CallSt × ℕ) × ℕ =>
      q.1.1.2.1.getD q.2 0 == 1 && q.1.1.2.2.2.1.getD q.2 0 == q.1.2)
      (encPair (encPair encCallSt encUnary) encUnary) encBool := by
    have h1 := kindsF_polyTime.comp (fst (encPair encCallSt encUnary) encUnary)
    have h2 := parentsF_polyTime.comp (fst (encPair encCallSt encUnary) encUnary)
    polytime
  have hf := filterWithInput (test := fun (x : CallSt × ℕ) (k : ℕ) =>
    x.1.2.1.getD k 0 == 1 && x.1.2.2.2.1.getD k 0 == x.2) hd ht
  unfold firstAux
  exact listGetDWithInput hf (const 0) 0

theorem book0_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => book0 x.1 x.2) encSIn encBook := by
  have hf := firstAux_polyTime
  have hk : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => kindsN x.1 x.2) encSIn
      (encList encUnary) := by
    have hs : ComputableInPolyTime (fun q : (CallSt × List (Option AuxPres)) × ℕ =>
        (q.1.2.getD q.2 none).isSome) encSIdx encBool :=
      isSomePres_polyTime' presI_polyTime (snd _ _)
    unfold kindsN
    refine mapWithInput rangeDims_polyTime ?_
    polytime
  have hb : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => blocksN x.1 x.2) encSIn
      (encList (encList encUnary)) := by
    unfold blocksN
    exact modList_polyTime (fb := fun q => q.1.1.2.2.1.getD q.2 [])
      (body := fun _ pr => pr.2.1) (by polytime) (by polytime)
  have hpa : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => parentsN x.1 x.2) encSIn
      (encList encUnary) := by
    have hs : ComputableInPolyTime (fun q : (CallSt × List (Option AuxPres)) × ℕ =>
        (q.1.2.getD q.2 none).isSome) encSIdx encBool :=
      isSomePres_polyTime' presI_polyTime (snd _ _)
    have hfa : ComputableInPolyTime (fun q : (CallSt × List (Option AuxPres)) × ℕ =>
        firstAux q.1.1 (q.1.1.2.2.2.1.getD q.2 0)) encSIdx encUnary :=
      firstAux_polyTime.comp (g := fun q : (CallSt × List (Option AuxPres)) × ℕ =>
        (q.1.1, q.1.1.2.2.2.1.getD q.2 0)) (by polytime)
    have hk1 : ComputableInPolyTime (fun q : (CallSt × List (Option AuxPres)) × ℕ =>
        q.1.1.2.1.getD q.2 0 == 1) encSIdx encBool := by polytime
    unfold parentsN
    refine mapWithInput rangeDims_polyTime ?_
    exact ite hs (snd _ _) (ite hk1 hfa (snd _ _))
  unfold book0
  polytime

/-- **Polynomial time of the substitution.** -/
theorem substCall_polyTime : ComputableInPolyTime
    (fun x : CallSt × List (Option AuxPres) => substCall x.1 x.2 r) encSIn encCallSt := by
  have hi := instN_polyTime r
  have hb := book0_polyTime
  have hl := GroupIso.Deg2.Alg3.Stab.lblsOf_polyTime r
  have hbn : ComputableInPolyTime
      (fun x : CallSt × List (Option AuxPres) => bnumL r (instN x.1 x.2 r, book0 x.1 x.2)) encSIn
      encUnary := by
    unfold bnumL
    have h2 : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) =>
        GroupIso.Deg2.Alg3.Stab.lblsOf r (instN x.1 x.2 r, book0 x.1 x.2)) encSIn
        (encList (encList (encPair encUnary encUnary))) :=
      hl.comp (g := fun x : CallSt × List (Option AuxPres) => (instN x.1 x.2 r, book0 x.1 x.2))
        (hi.prod hb)
    exact (length_list _).comp ((flatten _).comp h2)
  have e : (fun x : CallSt × List (Option AuxPres) => substCall x.1 x.2 r) = fun x =>
      (instN x.1 x.2 r, ((book0 x.1 x.2).1, (book0 x.1 x.2).2.1, (book0 x.1 x.2).2.2.1,
        (book0 x.1 x.2).2.2.2.1, bnumL r (instN x.1 x.2 r, book0 x.1 x.2),
        (book0 x.1 x.2).2.2.2.2.2)) := rfl
  rw [e]
  polytime

end GroupIso.Deg2.W3Convert
