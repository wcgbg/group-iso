import GroupIso.GroupIsoSec.ModuleTransport.Decomp
import GroupIso.MatrixGroup.Alg.HomogPolyTime
import GroupIso.Deg2.Alg2.FibPolyTime
import GroupIso.Deg2.R4b.KerPolyTime
import GroupIso.Deg2.R4.CallBudget

/-!
# The natural modules of a classical core: the algorithm

The computation of `GroupIso.Deg2.W3Bridge.natural_modules` (`thm:deg3`, the natural
coordinates of `thm:large-component`(1),(4), `thm:large-component`, on the active
factors of a call). For a call and generators `gD` of a subgroup `H_D` of its group:

* the matrices of the generators of `H_D` on every factor module (`Alg2.elemData`, by membership
  programs, `Cited.sims71_membership`);
* for every active factor `U_i`, a decomposition into simple `H_D`-submodules
  (`GroupIsoSec.ModAlg.decomp`: simple submodules are added to a running sum when not contained
  in it, `group:finding-the-socle`; polynomial time since `p^{d_i} ≤ budget`);
* the natural modules are these simple summands, in the order of the active factors, and the
  matrices of the generators on them (`MatrixGroup.Alg.matOn`).

`nmAlg_polyTime`: polynomial time. Correctness is in `Deg2/W4Bridge/NatSpec.lean`.
-/

namespace GroupIso.W4Bridge

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg GroupIso.Deg2.Alg GroupIso.Deg2.Alg2
  Turing.MultiTapeTM ComputableInPolyTime

/-- The data of the computation: the prime, the dimensions, the budget, the kinds of the factor
modules, and the factor matrices of the generators of `H_D`. -/
abbrev NmIn : Type := ℕ × List ℕ × ℕ × List ℕ × List (List FMat)

/-- The encoding of the data. -/
abbrev encNmIn : NmIn ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair encUnary (encPair (encList encUnary)
    (encList (encList QTMTInst.encFMat)))))

/-- The basis vectors with label `j` of a decomposition state (the summand `j`). -/
def blkOf (st : DState) (j : ℕ) : List FVec :=
  ((List.range st.1.length).filter fun t => st.2.1.getD t 0 == j).map fun t => st.1.getD t []

/-- The summands of a decomposition state, tagged with the factor `i`. -/
def blocksAt (i : ℕ) (st : DState) : List (ℕ × List FVec) :=
  (List.range st.2.2).map fun j => (i, blkOf st j)

/-- The decomposition of the factor module `i` into simple submodules. -/
def facDec (x : NmIn) (i : ℕ) : DState :=
  decomp x.1 (x.2.1.getD i 0) x.2.2.1 (x.2.2.2.2.map fun r => r.getD i [])

/-- The active factors. -/
def actIdx (x : NmIn) : List ℕ :=
  (List.range x.2.1.length).filter fun i => x.2.2.2.1.getD i 0 == 0

/-- The natural modules: the summands of the active factors, in order. -/
def natBlocks (x : NmIn) : List (ℕ × List FVec) :=
  (actIdx x).flatMap fun i => blocksAt i (facDec x i)

/-- The matrices of one generator on the natural modules. -/
def natRepsOf (x : NmIn) (r : List FMat) : List FMat :=
  (natBlocks x).map fun ib => matOn x.1 (x.2.1.getD ib.1 0) ib.2 (r.getD ib.1 [])

/-- The dimensions of the natural modules and the matrices of the generators on them. -/
def nmCore (x : NmIn) : List ℕ × List (List FMat) :=
  ((natBlocks x).map fun ib => ib.2.length, x.2.2.2.2.map (natRepsOf x))

/-- The data of a call and generators of `H_D`. -/
def nmData (memb : PermGrp × List ℕ → Option SLP) (y : CallSt × List (List ℕ)) : NmIn :=
  (y.1.1.field.p, y.1.1.dims, y.1.1.budget, y.1.2.1, y.2.map fun l => (elemData memb y.1.1 l).1)

/-- **The natural modules of a classical core.** -/
def nmAlg (memb : PermGrp × List ℕ → Option SLP) (y : CallSt × List (List ℕ)) :
    List ℕ × List (List FMat) :=
  nmCore (nmData memb y)

/-! ### Polynomial time -/

section PolyTime

theorem blkOf_polyTime : ComputableInPolyTime (fun z : DState × ℕ => blkOf z.1 z.2)
    (encPair encDState encUnary) (encList encFVec) := by
  unfold blkOf
  have hl : ComputableInPolyTime (fun z : DState × ℕ =>
      (List.range z.1.1.length).filter fun t => z.1.2.1.getD t 0 == z.2)
      (encPair encDState encUnary) (encList encUnary) := by
    refine filterWithInput (by polytime) ?_
    have : ComputableInPolyTime (fun q : (DState × ℕ) × ℕ => q.1.1.2.1.getD q.2 0)
        (encPair (encPair encDState encUnary) encUnary) encUnary :=
      listGetDWithInput (by polytime) (by polytime) 0
    polytime
  have hg : ComputableInPolyTime (fun q : (DState × ℕ) × ℕ => q.1.1.1.getD q.2 [])
      (encPair (encPair encDState encUnary) encUnary) encFVec :=
    listGetDWithInput (by polytime) (by polytime) []
  exact mapWithInput hl hg

theorem blocksAt_polyTime : ComputableInPolyTime (fun z : ℕ × DState => blocksAt z.1 z.2)
    (encPair encUnary encDState) (encList (encPair encUnary (encList encFVec))) := by
  unfold blocksAt
  have hb : ComputableInPolyTime (fun q : (ℕ × DState) × ℕ => blkOf q.1.2 q.2)
      (encPair (encPair encUnary encDState) encUnary) (encList encFVec) :=
    blkOf_polyTime.comp (g := fun q : (ℕ × DState) × ℕ => (q.1.2, q.2))
      (((snd _ _).comp (fst _ _)).prod (snd _ _))
  exact mapWithInput (by polytime) (((fst _ _).comp (fst _ _)).prod hb)

theorem facDec_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => facDec z.1 z.2)
    (encPair encNmIn encUnary) encDState := by
  have hd : ComputableInPolyTime (fun z : NmIn × ℕ => z.1.2.1.getD z.2 0)
      (encPair encNmIn encUnary) encUnary := listGetDWithInput (by polytime) (by polytime) 0
  have hm : ComputableInPolyTime (fun z : NmIn × ℕ => z.1.2.2.2.2.map fun r => r.getD z.2 [])
      (encPair encNmIn encUnary) (encList QTMTInst.encFMat) := by
    have hg : ComputableInPolyTime (fun q : (NmIn × ℕ) × List FMat => q.2.getD q.1.2 [])
        (encPair (encPair encNmIn encUnary) (encList QTMTInst.encFMat)) QTMTInst.encFMat :=
      listGetDWithInput (by polytime) (by polytime) []
    exact mapWithInput (by polytime) hg
  have hpar : ComputableInPolyTime (fun z : NmIn × ℕ =>
      ((z.1.1, z.1.2.1.getD z.2 0, z.1.2.2.1), z.1.2.2.2.2.map fun r => r.getD z.2 []))
      (encPair encNmIn encUnary) (encPair (encPair encUnary (encPair encUnary encUnary))
        (encList encFMat)) := by
    have h1 : ComputableInPolyTime (fun z : NmIn × ℕ => z.1.1) (encPair encNmIn encUnary)
        encUnary := (fst _ _).comp (fst _ _)
    have h3 : ComputableInPolyTime (fun z : NmIn × ℕ => z.1.2.2.1) (encPair encNmIn encUnary)
        encUnary := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
    exact (h1.prod (hd.prod h3)).prod hm
  have e : (fun z : NmIn × ℕ => facDec z.1 z.2) = (fun x : (ℕ × ℕ × ℕ) × List FMat =>
      decomp x.1.1 x.1.2.1 x.1.2.2 x.2) ∘ (fun z : NmIn × ℕ =>
      ((z.1.1, z.1.2.1.getD z.2 0, z.1.2.2.1), z.1.2.2.2.2.map fun r => r.getD z.2 [])) := rfl
  rw [e]
  exact decomp_polyTime.comp hpar

theorem actIdx_polyTime : ComputableInPolyTime actIdx encNmIn (encList encUnary) := by
  unfold actIdx
  have hg : ComputableInPolyTime (fun q : NmIn × ℕ => q.1.2.2.2.1.getD q.2 0)
      (encPair encNmIn encUnary) encUnary := listGetDWithInput (by polytime) (by polytime) 0
  exact filterWithInput (by polytime) (by polytime)

theorem natBlocks_polyTime : ComputableInPolyTime natBlocks encNmIn
    (encList (encPair encUnary (encList encFVec))) := by
  unfold natBlocks
  have h : ComputableInPolyTime (fun q : NmIn × ℕ => blocksAt q.2 (facDec q.1 q.2))
      (encPair encNmIn encUnary) (encList (encPair encUnary (encList encFVec))) :=
    blocksAt_polyTime.comp (g := fun q : NmIn × ℕ => (q.2, facDec q.1 q.2))
      ((snd _ _).prod facDec_polyTime)
  exact flatMapWithInput actIdx_polyTime h

theorem natRepsOf_polyTime : ComputableInPolyTime (fun z : NmIn × List FMat => natRepsOf z.1 z.2)
    (encPair encNmIn (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat) := by
  unfold natRepsOf
  let E := encPair encNmIn (encList QTMTInst.encFMat)
  let E' := encPair E (encPair encUnary (encList encFVec))
  have hd : ComputableInPolyTime (fun q : (NmIn × List FMat) × (ℕ × List FVec) =>
      q.1.1.2.1.getD q.2.1 0) E' encUnary := listGetDWithInput (by polytime) (by polytime) 0
  have hr : ComputableInPolyTime (fun q : (NmIn × List FMat) × (ℕ × List FVec) =>
      q.1.2.getD q.2.1 []) E' QTMTInst.encFMat := listGetDWithInput (by polytime) (by polytime) []
  have hm : ComputableInPolyTime (fun q : (NmIn × List FMat) × (ℕ × List FVec) =>
      matOn q.1.1.1 (q.1.1.2.1.getD q.2.1 0) q.2.2 (q.1.2.getD q.2.1 [])) E' QTMTInst.encFMat :=
    matOn_polyTime.comp (g := fun q : (NmIn × List FMat) × (ℕ × List FVec) =>
      ((q.1.1.1, q.1.1.2.1.getD q.2.1 0, q.2.2), q.1.2.getD q.2.1 []))
      (((((fst _ _).comp ((fst _ _).comp (fst _ _))).prod (hd.prod ((snd _ _).comp
        (snd _ _))))).prod hr)
  exact mapWithInput (natBlocks_polyTime.comp (fst _ _)) hm

theorem nmCore_polyTime : ComputableInPolyTime nmCore encNmIn
    (encPair (encList encUnary) (encList (encList QTMTInst.encFMat))) := by
  unfold nmCore
  have h1 : ComputableInPolyTime (fun x : NmIn => (natBlocks x).map fun ib => ib.2.length)
      encNmIn (encList encUnary) :=
    mapWithInput natBlocks_polyTime (by polytime)
  have h2 : ComputableInPolyTime (fun x : NmIn => x.2.2.2.2.map (natRepsOf x)) encNmIn
      (encList (encList QTMTInst.encFMat)) :=
    mapWithInput (by polytime) natRepsOf_polyTime
  exact h1.prod h2

theorem nmData_polyTime {memb : PermGrp × List ℕ → Option SLP}
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (nmData memb) (encPair encCallSt encPermLs) encNmIn := by
  unfold nmData
  let E := encPair encCallSt encPermLs
  have hI : ComputableInPolyTime (fun y : CallSt × List (List ℕ) => y.1.1) E QTMTInst.enc :=
    (fst _ _).comp (fst _ _)
  have he : ComputableInPolyTime (fun q : (CallSt × List (List ℕ)) × List ℕ =>
      (elemData memb q.1.1.1 q.2).1) (encPair E encPermL) (encList QTMTInst.encFMat) :=
    (fst _ _).comp (elemData_polyTime' hmembPT (hI.comp (fst _ _)) (snd _ _))
  have hp : ComputableInPolyTime (fun y : CallSt × List (List ℕ) => y.1.1.field.p) E encUnary :=
    cpOf_polyTime.comp (fst _ _)
  have hdims : ComputableInPolyTime (fun y : CallSt × List (List ℕ) => y.1.1.dims) E
      (encList encUnary) := GroupIso.Deg2.R4b.qdims_polyTime.comp hI
  have hb : ComputableInPolyTime (fun y : CallSt × List (List ℕ) => y.1.1.budget) E encUnary :=
    GroupIso.Deg2.R4.cbudOf_polyTime.comp (fst _ _)
  have hk : ComputableInPolyTime (fun y : CallSt × List (List ℕ) => y.1.2.1) E
      (encList encUnary) := (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hl : ComputableInPolyTime (fun y : CallSt × List (List ℕ) =>
      y.2.map fun l => (elemData memb y.1.1 l).1) E (encList (encList QTMTInst.encFMat)) :=
    mapWithInput (snd _ _) he
  exact hp.prod (hdims.prod (hb.prod (hk.prod hl)))

/-- **The natural modules are computed in polynomial time.** -/
theorem nmAlg_polyTime {memb : PermGrp × List ℕ → Option SLP}
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (nmAlg memb) (encPair encCallSt encPermLs)
      (encPair (encList encUnary) (encList (encList QTMTInst.encFMat))) :=
  nmCore_polyTime.comp (nmData_polyTime hmembPT)

end PolyTime

end GroupIso.W4Bridge
