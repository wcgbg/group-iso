import GroupIso.Deg2.W6R4.Alg
import GroupIso.MatrixGroup.LC.CoordsPolyTime
import GroupIso.MatrixGroup.W5MG.FormPolyTime
import GroupIso.MatrixGroup.Alg.HomogPolyTime
import GroupIso.Algo.FqLinAlg.PolyTime
import GroupIso.Deg2.Alg2.FpArithPolyTime
import GroupIso.Deg2.R4b.KerPolyTime

/-!
# Step L2: the recognition algorithm in polynomial time

`rcg_polyTime`: the recognition algorithm `rcg` (`Deg2/W6R4/Alg.lean`) runs in polynomial time,
given polynomial-time membership programs and orders of permutation groups
(`Cited.sims71_membership`, `Cited.sims71_order`). Not a numbered environment.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.Deg2.R4b
  GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.MatrixGroup.W3Coords GroupIso.W4Bridge GroupIso.W5R4 Turing.MultiTapeTM
  ComputableInPolyTime

attribute [local irreducible] natCoords W5MG.formAlg interBasis primElt kBasis unitCoords

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem natBlocks_polyTime' {x : γ → NmIn} (hx : ComputableInPolyTime x enc encNmIn) :
    ComputableInPolyTime (fun a => natBlocks (x a)) enc
      (encList (encPair encUnary (encList encFVec))) :=
  natBlocks_polyTime.comp hx

@[fun_prop]
theorem matOn_polyTime' {p d : γ → ℕ} {b : γ → List FVec} {s : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc (encList encFVec)) (hs : ComputableInPolyTime s enc encFMat) :
    ComputableInPolyTime (fun a => matOn (p a) (d a) (b a) (s a)) enc encFMat :=
  matOn_polyTime.comp (g := fun a => ((p a, d a, b a), s a)) ((hp.prod (hd.prod hb)).prod hs)

@[fun_prop]
theorem permOf_polyTime' {p n b : γ → ℕ} {xs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hxs : ComputableInPolyTime xs enc (encList encFMat)) :
    ComputableInPolyTime (fun a => permOf (p a) (n a) (b a) (xs a)) enc PermGrp.enc :=
  permOf_polyTime.comp (g := fun a => (p a, n a, b a, xs a)) (hp.prod (hn.prod (hb.prod hxs)))

@[fun_prop]
theorem natCoords_polyTime' {p n b : γ → ℕ} {xs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hxs : ComputableInPolyTime xs enc (encList encFMat)) :
    ComputableInPolyTime (fun a => natCoords (p a) (n a) (b a) (xs a)) enc
      (encPair (encList encUnary) (encPair encUnary (encPair encFMat (encList encFMat)))) :=
  natCoords_polyTime.comp (g := fun a => (p a, n a, b a, xs a)) (hp.prod (hn.prod (hb.prod hxs)))

theorem formAlg_polyTime' {p : γ → ℕ} {c : γ → CoordOut}
    (hp : ComputableInPolyTime p enc encUnary) (hc : ComputableInPolyTime c enc LC.encCoordOut) :
    ComputableInPolyTime (fun a => W5MG.formAlg (p a, c a)) enc
      (encPair (encPair encBool encBool) QTMTInst.encFMat) :=
  by
  have h2 : ComputableInPolyTime (W5MG.formAlg ∘ fun a => (p a, c a)) enc
      (encPair (encPair encBool encBool) QTMTInst.encFMat) :=
    W5MG.formAlg_polyTime.comp (hp.prod hc)
  rwa [Function.comp_def] at h2

@[fun_prop]
theorem sumShapeT_polyTime' {s : γ → ℕ} (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun a => sumShapeT (s a)) enc encShapeT :=
  sumShapeT_polyTime.comp hs

@[fun_prop]
theorem dimSum_polyTime'' {l : γ → List ℕ} (hl : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun a => dimSum (l a)) enc encUnary :=
  dimSum_polyTime.comp hl

end Compositional

/-! ### The natural modules -/

theorem nbk_polyTime : ComputableInPolyTime nbk encNmIn encUnary := by
  unfold nbk; polytime

theorem blk_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => blk z.1 z.2)
    (encPair encNmIn encUnary) (encPair encUnary (encList encFVec)) := by
  unfold blk
  exact listGetDWithInput (natBlocks_polyTime.comp (fst _ _)) (snd _ _) (0, [])

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem nbk_polyTime' {x : γ → NmIn} (hx : ComputableInPolyTime x enc encNmIn) :
    ComputableInPolyTime (fun a => nbk (x a)) enc encUnary := nbk_polyTime.comp hx

@[fun_prop]
theorem blk_polyTime' {x : γ → NmIn} {k : γ → ℕ} (hx : ComputableInPolyTime x enc encNmIn)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => blk (x a) (k a)) enc (encPair encUnary (encList encFVec)) :=
  blk_polyTime.comp (g := fun a => (x a, k a)) (hx.prod hk)

end Compositional

theorem ndk_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => ndk z.1 z.2)
    (encPair encNmIn encUnary) encUnary := by
  unfold ndk; polytime

theorem dmod_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => dmod z.1 z.2)
    (encPair encNmIn encUnary) encUnary := by
  unfold dmod
  exact listGetDWithInput (by polytime) (snd _ _) 0

theorem ngen_polyTime : ComputableInPolyTime ngen encNmIn encUnary := by
  unfold ngen; polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem ndk_polyTime' {x : γ → NmIn} {k : γ → ℕ} (hx : ComputableInPolyTime x enc encNmIn)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => ndk (x a) (k a)) enc encUnary :=
  ndk_polyTime.comp (g := fun a => (x a, k a)) (hx.prod hk)

@[fun_prop]
theorem dmod_polyTime' {x : γ → NmIn} {i : γ → ℕ} (hx : ComputableInPolyTime x enc encNmIn)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => dmod (x a) (i a)) enc encUnary :=
  dmod_polyTime.comp (g := fun a => (x a, i a)) (hx.prod hi)

@[fun_prop]
theorem ngen_polyTime' {x : γ → NmIn} (hx : ComputableInPolyTime x enc encNmIn) :
    ComputableInPolyTime (fun a => ngen (x a)) enc encUnary := ngen_polyTime.comp hx

end Compositional

theorem gmk_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => gmk z.1 z.2)
    (encPair encNmIn encUnary) (encList encFMat) := by
  unfold gmk
  have hr : ComputableInPolyTime (fun q : (NmIn × ℕ) × List FMat => q.2.getD (blk q.1.1 q.1.2).1 [])
      (encPair (encPair encNmIn encUnary) (encList encFMat)) encFMat :=
    listGetDWithInput (snd _ _) (by polytime) []
  refine mapWithInput (by polytime) ?_
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem gmk_polyTime' {x : γ → NmIn} {k : γ → ℕ} (hx : ComputableInPolyTime x enc encNmIn)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => gmk (x a) (k a)) enc (encList encFMat) :=
  gmk_polyTime.comp (g := fun a => (x a, k a)) (hx.prod hk)

end Compositional

theorem cfMk_polyTime : ComputableInPolyTime cfMk
    (encPair (encPair encUnary (encList encUnary)) (encPair encUnary
      (encPair (encPair encBool encBool) (encPair QTMTInst.encFMat (encList QTMTInst.encFMat)))))
    ClassicalFactor.enc :=
  of_eq fun t => by
    simp only [ClassicalFactor.enc, encOfEquiv_apply,
      show cfMk t = ClassicalFactor.equivTuple.symm t from rfl, Equiv.apply_symm_apply]

theorem cpMk_polyTime : ComputableInPolyTime CentralProductPres.equivTuple.symm
    (encPair (encList ClassicalFactor.enc) (encList (encList QTMTInst.encFMat)))
    CentralProductPres.enc :=
  of_eq fun _ => by simp only [CentralProductPres.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem recMk_polyTime : ComputableInPolyTime RecOut.equivTuple.symm RecOut.encT RecOut.enc :=
  of_eq fun _ => by simp only [RecOut.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

section Ord

variable {ordA : PermGrp → ℕ} (hord : ComputableInPolyTime ordA PermGrp.enc encNat)
include hord

/-- `ordA` composed with a polynomial-time map. -/
theorem ord_comp {γ : Type} {enc : γ ↪ List Bool} {G : γ → PermGrp}
    (hG : ComputableInPolyTime G enc PermGrp.enc) :
    ComputableInPolyTime (fun a => ordA (G a)) enc encNat := by
  have h := hord.comp hG
  rwa [Function.comp_def] at h


end Ord

theorem bdEnt_polyTime : ComputableInPolyTime
    (fun z : (ℕ × FMat × FMat) × ℕ × ℕ => bdEnt z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2)
    (encPair (encPair encUnary (encPair encFMat encFMat)) (encPair encUnary encUnary)) encFElt := by
  unfold bdEnt; polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem bdEnt_polyTime' {n i j : γ → ℕ} {A B : γ → FMat} (hn : ComputableInPolyTime n enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) (hB : ComputableInPolyTime B enc encFMat)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => bdEnt (n a) (A a) (B a) (i a) (j a)) enc encFElt :=
  bdEnt_polyTime.comp (g := fun a => ((n a, A a, B a), i a, j a)) ((hn.prod (hA.prod hB)).prod (hi.prod hj))

end Compositional

theorem bdPair_polyTime : ComputableInPolyTime (fun z : (ℕ × ℕ) × FMat × FMat => bdPair z.1.1 z.1.2 z.2.1 z.2.2)
    (encPair (encPair encUnary encUnary) (encPair encFMat encFMat)) encFMat := by
  unfold bdPair; polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem bdPair_polyTime' {n m : γ → ℕ} {A B : γ → FMat} (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hB : ComputableInPolyTime B enc encFMat) :
    ComputableInPolyTime (fun a => bdPair (n a) (m a) (A a) (B a)) enc encFMat :=
  bdPair_polyTime.comp (g := fun a => ((n a, m a), A a, B a)) ((hn.prod hm).prod (hA.prod hB))

end Compositional

theorem pairMats_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ × ℕ => pairMats z.1 z.2.1 z.2.2)
    (encPair encNmIn (encPair encUnary encUnary)) (encList encFMat) := by
  unfold pairMats
  let E := encPair (encPair encNmIn (encPair encUnary encUnary)) encUnary
  have h1 : ComputableInPolyTime (fun q : (NmIn × ℕ × ℕ) × ℕ => (gmk q.1.1 q.1.2.1).getD q.2 [])
      E encFMat := listGetDWithInput (by polytime) (snd _ _) []
  have h2 : ComputableInPolyTime (fun q : (NmIn × ℕ × ℕ) × ℕ => (gmk q.1.1 q.1.2.2).getD q.2 [])
      E encFMat := listGetDWithInput (by polytime) (snd _ _) []
  have hl : ComputableInPolyTime (fun z : NmIn × ℕ × ℕ => List.range (ngen z.1))
      (encPair encNmIn (encPair encUnary encUnary)) (encList encUnary) := by polytime
  have hb : ComputableInPolyTime (fun q : (NmIn × ℕ × ℕ) × ℕ =>
      bdPair (ndk q.1.1 q.1.2.1) (ndk q.1.1 q.1.2.2) ((gmk q.1.1 q.1.2.1).getD q.2 [])
        ((gmk q.1.1 q.1.2.2).getD q.2 [])) E encFMat := by polytime
  exact mapWithInput hl hb

section Ord

variable {ordA : PermGrp → ℕ} (hord : ComputableInPolyTime ordA PermGrp.enc encNat)
include hord

theorem same_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ × ℕ => same ordA z.1 z.2.1 z.2.2)
    (encPair encNmIn (encPair encUnary encUnary)) encBool := by
  unfold same
  have hpm := pairMats_polyTime
  have ha : ComputableInPolyTime (fun z : NmIn × ℕ × ℕ =>
      ordA (permOf z.1.1 (ndk z.1 z.2.1 + ndk z.1 z.2.2) z.1.2.2.1 (pairMats z.1 z.2.1 z.2.2)))
      (encPair encNmIn (encPair encUnary encUnary)) encNat := ord_comp hord (by polytime)
  have hb : ComputableInPolyTime (fun z : NmIn × ℕ × ℕ =>
      ordA (permOf z.1.1 (ndk z.1 z.2.1) z.1.2.2.1 (gmk z.1 z.2.1)))
      (encPair encNmIn (encPair encUnary encUnary)) encNat := ord_comp hord (by polytime)
  have h1 := binary_lt' ha hb
  have h2 := binary_lt' hb ha
  polytime

theorem repOf_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => repOf ordA z.1 z.2)
    (encPair encNmIn encUnary) encUnary := by
  unfold repOf
  have hs : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => same ordA q.1.1 q.2 q.1.2)
      (encPair (encPair encNmIn encUnary) encUnary) encBool :=
    (same_polyTime hord).comp (g := fun q : (NmIn × ℕ) × ℕ => (q.1.1, q.2, q.1.2)) (by polytime)
  have hl : ComputableInPolyTime (fun z : NmIn × ℕ => List.range z.2) (encPair encNmIn encUnary)
      (encList encUnary) := by polytime
  have hf := filterWithInput (test := fun (z : NmIn × ℕ) k' => same ordA z.1 k' z.2) hl hs
  polytime

theorem reps_polyTime : ComputableInPolyTime (reps ordA) encNmIn (encList encUnary) := by
  unfold reps
  have hp := repOf_polyTime hord
  have hr : ComputableInPolyTime (fun q : NmIn × ℕ => repOf ordA q.1 q.2 == q.2)
      (encPair encNmIn encUnary) encBool := by polytime
  have hl : ComputableInPolyTime (fun x : NmIn => List.range (nbk x)) encNmIn (encList encUnary) := by
    polytime
  exact filterWithInput hl hr

theorem nfac_polyTime : ComputableInPolyTime (nfac ordA) encNmIn encUnary := by
  unfold nfac
  have := reps_polyTime hord
  polytime

theorem repJ_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => repJ ordA z.1 z.2)
    (encPair encNmIn encUnary) encUnary := by
  unfold repJ
  exact listGetDWithInput ((reps_polyTime hord).comp (fst _ _)) (snd _ _) 0

theorem jOf_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => jOf ordA z.1 z.2)
    (encPair encNmIn encUnary) encUnary := by
  unfold jOf
  have hr := reps_polyTime hord
  have hn := nfac_polyTime hord
  have hp := repOf_polyTime hord
  have hg : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => (reps ordA q.1.1).getD q.2 0)
      (encPair (encPair encNmIn encUnary) encUnary) encUnary :=
    listGetDWithInput (hr.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0
  have ht : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ =>
      (reps ordA q.1.1).getD q.2 0 == repOf ordA q.1.1 q.1.2)
      (encPair (encPair encNmIn encUnary) encUnary) encBool := by
    have hp' : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => repOf ordA q.1.1 q.1.2)
        (encPair (encPair encNmIn encUnary) encUnary) encUnary := hp.comp (fst _ _)
    polytime
  have hl : ComputableInPolyTime (fun z : NmIn × ℕ => List.range (nfac ordA z.1))
      (encPair encNmIn encUnary) (encList encUnary) := by
    have hn' : ComputableInPolyTime (fun z : NmIn × ℕ => nfac ordA z.1)
        (encPair encNmIn encUnary) encUnary := hn.comp (fst _ _)
    polytime
  have hf := filterWithInput
    (test := fun (z : NmIn × ℕ) j => (reps ordA z.1).getD j 0 == repOf ordA z.1 z.2) hl ht
  polytime

theorem ncOf_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => ncOf ordA z.1 z.2)
    (encPair encNmIn encUnary)
    (encPair (encList encUnary) (encPair encUnary (encPair encFMat (encList encFMat)))) := by
  unfold ncOf
  have := repJ_polyTime hord
  polytime


theorem facOf_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => facOf ordA z.1 z.2)
    (encPair encNmIn encUnary) ClassicalFactor.enc := by
  unfold facOf
  have hn := ncOf_polyTime hord
  suffices h : ∀ F : ℕ × CoordOut → (Bool × Bool) × FMat,
      ComputableInPolyTime F (encPair encUnary LC.encCoordOut)
        (encPair (encPair encBool encBool) QTMTInst.encFMat) →
      ComputableInPolyTime (fun z : NmIn × ℕ => cfMk ((z.1.1, (ncOf ordA z.1 z.2).1),
        (ncOf ordA z.1 z.2).2.1, (F (z.1.1, some (ncOf ordA z.1 z.2))).1,
        (F (z.1.1, some (ncOf ordA z.1 z.2))).2, (ncOf ordA z.1 z.2).2.2.2))
        (encPair encNmIn encUnary) ClassicalFactor.enc from h _ W5MG.formAlg_polyTime
  intro F hF
  have hc : ComputableInPolyTime (fun z : NmIn × ℕ => (z.1.1, (some (ncOf ordA z.1 z.2) : CoordOut)))
      (encPair encNmIn encUnary) (encPair encUnary LC.encCoordOut) := by polytime
  have hf : ComputableInPolyTime (fun z : NmIn × ℕ => F (z.1.1, some (ncOf ordA z.1 z.2)))
      (encPair encNmIn encUnary) (encPair (encPair encBool encBool) QTMTInst.encFMat) := by
    have h2 := hF.comp hc
    rwa [Function.comp_def] at h2
  have ht : ComputableInPolyTime (fun z : NmIn × ℕ =>
      ((z.1.1, (ncOf ordA z.1 z.2).1), (ncOf ordA z.1 z.2).2.1,
        (F (z.1.1, some (ncOf ordA z.1 z.2))).1,
        (F (z.1.1, some (ncOf ordA z.1 z.2))).2, (ncOf ordA z.1 z.2).2.2.2))
      (encPair encNmIn encUnary) (encPair (encPair encUnary (encList encUnary)) (encPair encUnary
        (encPair (encPair encBool encBool) (encPair QTMTInst.encFMat (encList QTMTInst.encFMat))))) := by
    polytime
  have h3 := cfMk_polyTime.comp ht
  rwa [Function.comp_def] at h3

theorem cpOf_polyTime : ComputableInPolyTime (cpOf ordA) encNmIn CentralProductPres.enc := by
  have e : cpOf ordA = fun x => CentralProductPres.equivTuple.symm
      ((List.range (nfac ordA x)).map (facOf ordA x), []) := rfl
  rw [e]
  have hn := nfac_polyTime hord
  have hl : ComputableInPolyTime (fun x : NmIn => (List.range (nfac ordA x)).map (facOf ordA x))
      encNmIn (encList ClassicalFactor.enc) :=
    mapWithInput (by polytime) (facOf_polyTime hord)
  have ht : ComputableInPolyTime (fun x : NmIn =>
      ((List.range (nfac ordA x)).map (facOf ordA x), ([] : List (List FMat))))
      encNmIn (encPair (encList ClassicalFactor.enc) (encList (encList QTMTInst.encFMat))) :=
    hl.prod (const _)
  exact cpMk_polyTime.comp ht

end Ord

theorem homPairs_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ × ℕ => homPairs z.1 z.2.1 z.2.2)
    (encPair encNmIn (encPair encUnary encUnary)) (encList (encPair encFMat encFMat)) := by
  unfold homPairs
  let E := encPair (encPair encNmIn (encPair encUnary encUnary)) encUnary
  have h1 : ComputableInPolyTime (fun q : (NmIn × ℕ × ℕ) × ℕ => (gmk q.1.1 q.1.2.1).getD q.2 [])
      E encFMat := listGetDWithInput (by polytime) (snd _ _) []
  have h2 : ComputableInPolyTime (fun q : (NmIn × ℕ × ℕ) × ℕ => (gmk q.1.1 q.1.2.2).getD q.2 [])
      E encFMat := listGetDWithInput (by polytime) (snd _ _) []
  have hl : ComputableInPolyTime (fun z : NmIn × ℕ × ℕ => List.range (ngen z.1))
      (encPair encNmIn (encPair encUnary encUnary)) (encList encUnary) := by polytime
  exact mapWithInput hl (h1.prod h2)

theorem homB_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ × ℕ => homB z.1 z.2.1 z.2.2)
    (encPair encNmIn (encPair encUnary encUnary)) (encList encFVec) := by
  unfold homB
  have := homPairs_polyTime
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem homB_polyTime' {x : γ → NmIn} {k k' : γ → ℕ} (hx : ComputableInPolyTime x enc encNmIn)
    (hk : ComputableInPolyTime k enc encUnary) (hk' : ComputableInPolyTime k' enc encUnary) :
    ComputableInPolyTime (fun a => homB (x a) (k a) (k' a)) enc (encList encFVec) :=
  homB_polyTime.comp (g := fun a => (x a, k a, k' a)) (hx.prod (hk.prod hk'))

end Compositional

section Ord

variable {ordA : PermGrp → ℕ} (hord : ComputableInPolyTime ordA PermGrp.enc encNat)
include hord

theorem isNat_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => isNat ordA z.1 z.2)
    (encPair encNmIn encUnary) encBool := by
  unfold isNat
  have := repOf_polyTime hord
  polytime

theorem labB_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => labB ordA z.1 z.2)
    (encPair encNmIn encUnary) (encPair encUnary encBool) := by
  unfold labB
  have := isNat_polyTime hord
  have := jOf_polyTime hord
  polytime

theorem lbk_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => lbk ordA z.1 z.2)
    (encPair encNmIn encUnary) encUnary := by
  unfold lbk eqLab
  have hb := labB_polyTime hord
  have hb1 : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => labB ordA q.1.1 q.2)
      (encPair (encPair encNmIn encUnary) encUnary) (encPair encUnary encBool) :=
    hb.comp (g := fun q : (NmIn × ℕ) × ℕ => (q.1.1, q.2)) (by polytime)
  have hb2 : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => labB ordA q.1.1 q.1.2)
      (encPair (encPair encNmIn encUnary) encUnary) (encPair encUnary encBool) := hb.comp (fst _ _)
  have ht : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ =>
      ((labB ordA q.1.1 q.2).1 == (labB ordA q.1.1 q.1.2).1 &&
        (labB ordA q.1.1 q.2).2 == (labB ordA q.1.1 q.1.2).2))
      (encPair (encPair encNmIn encUnary) encUnary) encBool := by polytime
  have hl : ComputableInPolyTime (fun z : NmIn × ℕ => List.range (nbk z.1))
      (encPair encNmIn encUnary) (encList encUnary) := by polytime
  have hf := filterWithInput (test := fun (z : NmIn × ℕ) k' =>
    ((labB ordA z.1 k').1 == (labB ordA z.1 z.2).1 && (labB ordA z.1 k').2 == (labB ordA z.1 z.2).2))
    hl ht
  polytime

theorem labBlks_polyTime : ComputableInPolyTime (labBlks ordA) encNmIn (encList encUnary) := by
  unfold labBlks
  have hp := lbk_polyTime hord
  have hr : ComputableInPolyTime (fun q : NmIn × ℕ => lbk ordA q.1 q.2 == q.2)
      (encPair encNmIn encUnary) encBool := by polytime
  have hl : ComputableInPolyTime (fun x : NmIn => List.range (nbk x)) encNmIn (encList encUnary) := by
    polytime
  exact filterWithInput hl hr

theorem labIdx_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => labIdx ordA z.1 z.2)
    (encPair encNmIn encUnary) encUnary := by
  unfold labIdx
  have hr := labBlks_polyTime hord
  have hp := lbk_polyTime hord
  have hg : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => (labBlks ordA q.1.1).getD q.2 0)
      (encPair (encPair encNmIn encUnary) encUnary) encUnary :=
    listGetDWithInput (hr.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0
  have ht : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ =>
      (labBlks ordA q.1.1).getD q.2 0 == lbk ordA q.1.1 q.1.2)
      (encPair (encPair encNmIn encUnary) encUnary) encBool := by
    have hp' : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => lbk ordA q.1.1 q.1.2)
        (encPair (encPair encNmIn encUnary) encUnary) encUnary := hp.comp (fst _ _)
    polytime
  have hl : ComputableInPolyTime (fun z : NmIn × ℕ => List.range (labBlks ordA z.1).length)
      (encPair encNmIn encUnary) (encList encUnary) := by
    have hr' : ComputableInPolyTime (fun z : NmIn × ℕ => labBlks ordA z.1)
        (encPair encNmIn encUnary) (encList encUnary) := hr.comp (fst _ _)
    polytime
  have hf := filterWithInput
    (test := fun (z : NmIn × ℕ) a => (labBlks ordA z.1).getD a 0 == lbk ordA z.1 z.2) hl ht
  polytime


end Ord

theorem transposeK_polyTime : ComputableInPolyTime (fun z : ℕ × FMat => transposeK z.1 z.2)
    (encPair encUnary encFMat) encFMat := by
  unfold transposeK; polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem transposeK_polyTime' {a : γ → ℕ} {A : γ → FMat} (ha : ComputableInPolyTime a enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => transposeK (a x) (A x)) enc encFMat :=
  transposeK_polyTime.comp (g := fun x => (a x, A x)) (ha.prod hA)

end Compositional

section Ord

variable {ordA : PermGrp → ℕ} (hord : ComputableInPolyTime ordA PermGrp.enc encNat)
include hord

theorem fdimOf_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => fdimOf ordA z.1 z.2)
    (encPair encNmIn encUnary) encUnary := by
  unfold fdimOf
  have := ncOf_polyTime hord
  polytime

theorem tgtMat_polyTime : ComputableInPolyTime
    (fun z : (NmIn × ℕ) × Bool × ℕ => tgtMat ordA z.1.1 z.1.2 z.2.1 z.2.2)
    (encPair (encPair encNmIn encUnary) (encPair encBool encUnary)) encFMat := by
  unfold tgtMat fldOf adim natG
  let E := encPair (encPair encNmIn encUnary) (encPair encBool encUnary)
  have hn : ComputableInPolyTime (fun z : (NmIn × ℕ) × Bool × ℕ => ncOf ordA z.1.1 z.1.2) E
      (encPair (encList encUnary) (encPair encUnary (encPair encFMat (encList encFMat)))) :=
    (ncOf_polyTime hord).comp (fst _ _)
  have hg : ComputableInPolyTime (fun z : (NmIn × ℕ) × Bool × ℕ =>
      (ncOf ordA z.1.1 z.1.2).2.2.2.getD z.2.2 []) E encFMat :=
    listGetDWithInput (by polytime) (by polytime) []
  exact FqLA.expandMat_polyTime (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)

theorem coordSys_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => coordSys ordA z.1 z.2)
    (encPair encNmIn encUnary) (encList (encPair encFMat encFMat)) := by
  unfold coordSys srcMat
  let E := encPair (encPair encNmIn encUnary) encUnary
  have hb := labB_polyTime hord
  have hb' : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => labB ordA q.1.1 q.1.2) E
      (encPair encUnary encBool) := hb.comp (fst _ _)
  have ht : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ =>
      tgtMat ordA q.1.1 (labB ordA q.1.1 q.1.2).1 (labB ordA q.1.1 q.1.2).2 q.2) E encFMat :=
    (tgtMat_polyTime hord).comp (g := fun q : (NmIn × ℕ) × ℕ =>
      ((q.1.1, (labB ordA q.1.1 q.1.2).1), (labB ordA q.1.1 q.1.2).2, q.2)) (by polytime)
  have hgk : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => (gmk q.1.1 q.1.2).getD q.2 []) E encFMat :=
    listGetDWithInput (by polytime) (snd _ _) []
  have hl : ComputableInPolyTime (fun z : NmIn × ℕ => List.range (ngen z.1))
      (encPair encNmIn encUnary) (encList encUnary) := by polytime
  refine mapWithInput hl ?_
  polytime

theorem dualE_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => dualE ordA z.1 z.2)
    (encPair encNmIn encUnary) encFMat := by
  unfold dualE
  have := coordSys_polyTime hord
  have hb := labB_polyTime hord
  have hf := fdimOf_polyTime hord
  have hj : ComputableInPolyTime (fun z : NmIn × ℕ => fdimOf ordA z.1 (labB ordA z.1 z.2).1)
      (encPair encNmIn encUnary) encUnary :=
    hf.comp (g := fun z : NmIn × ℕ => (z.1, (labB ordA z.1 z.2).1)) (by polytime)
  polytime

omit hord in
theorem natE_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => natE z.1 z.2)
    (encPair encNmIn encUnary) encFMat := by
  unfold natE commBk
  have hpairs : ComputableInPolyTime (fun z : NmIn × ℕ => (gmk z.1 z.2).map fun X => (X, X))
      (encPair encNmIn encUnary) (encList (encPair encFMat encFMat)) :=
    mapWithInput (by polytime) (by polytime)
  have hCb : ComputableInPolyTime (fun z : NmIn × ℕ =>
      interBasis z.1.1 (ndk z.1 z.2) (ndk z.1 z.2) ((gmk z.1 z.2).map fun X => (X, X)))
      (encPair encNmIn encUnary) (encList encFVec) := by polytime
  have hθ : ComputableInPolyTime (fun z : NmIn × ℕ => primElt z.1.1 (ndk z.1 z.2) z.1.2.2.1
      (interBasis z.1.1 (ndk z.1 z.2) (ndk z.1 z.2) ((gmk z.1 z.2).map fun X => (X, X))))
      (encPair encNmIn encUnary) encFMat :=
    primElt_polyTime.comp (g := fun z : NmIn × ℕ => (z.1.1, ndk z.1 z.2, z.1.2.2.1,
      interBasis z.1.1 (ndk z.1 z.2) (ndk z.1 z.2) ((gmk z.1 z.2).map fun X => (X, X))))
      (by polytime)
  have hkb : ComputableInPolyTime (fun z : NmIn × ℕ => kBasis z.1.1 (ndk z.1 z.2)
      (interBasis z.1.1 (ndk z.1 z.2) (ndk z.1 z.2) ((gmk z.1 z.2).map fun X => (X, X))).length
      (primElt z.1.1 (ndk z.1 z.2) z.1.2.2.1
        (interBasis z.1.1 (ndk z.1 z.2) (ndk z.1 z.2) ((gmk z.1 z.2).map fun X => (X, X)))))
      (encPair encNmIn encUnary) (encPair encUnary (encList encFVec)) :=
    kBasis_polyTime.comp (g := fun z : NmIn × ℕ => (z.1.1, ndk z.1 z.2,
      (interBasis z.1.1 (ndk z.1 z.2) (ndk z.1 z.2) ((gmk z.1 z.2).map fun X => (X, X))).length,
      primElt z.1.1 (ndk z.1 z.2) z.1.2.2.1
        (interBasis z.1.1 (ndk z.1 z.2) (ndk z.1 z.2) ((gmk z.1 z.2).map fun X => (X, X)))))
      (by polytime)
  have hu := unitCoords_polyTime.comp (g := fun z : NmIn × ℕ => (z.1.1, ndk z.1 z.2,
      (kBasis z.1.1 (ndk z.1 z.2)
      (interBasis z.1.1 (ndk z.1 z.2) (ndk z.1 z.2) ((gmk z.1 z.2).map fun X => (X, X))).length
      (primElt z.1.1 (ndk z.1 z.2) z.1.2.2.1
        (interBasis z.1.1 (ndk z.1 z.2) (ndk z.1 z.2) ((gmk z.1 z.2).map fun X => (X, X))))).2))
      (by polytime)
  rw [Function.comp_def] at hu
  polytime

theorem lcoordOf_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => lcoordOf ordA z.1 z.2)
    (encPair encNmIn encUnary) encFMat := by
  unfold lcoordOf
  have := dualE_polyTime hord
  have := natE_polyTime
  have := labB_polyTime hord
  polytime

theorem yOf_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => yOf ordA z.1 z.2)
    (encPair encNmIn encUnary) encFMat := by
  unfold yOf
  have := lbk_polyTime hord
  polytime

theorem pieceVecs_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => pieceVecs ordA z.1 z.2)
    (encPair encNmIn encUnary) (encList encFVec) := by
  unfold pieceVecs
  have hl := lbk_polyTime hord
  have hy := yOf_polyTime hord
  have hr : ComputableInPolyTime (fun z : NmIn × ℕ => List.range (ndk z.1 (lbk ordA z.1 z.2)))
      (encPair encNmIn encUnary) (encList encUnary) := by polytime
  have hy' : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => yOf ordA q.1.1 q.1.2)
      (encPair (encPair encNmIn encUnary) encUnary) encFMat := hy.comp (fst _ _)
  refine mapWithInput hr ?_
  polytime

end Ord

theorem modBlks_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => modBlks z.1 z.2)
    (encPair encNmIn encUnary) (encList encUnary) := by
  unfold modBlks
  have ht : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => (blk q.1.1 q.2).1 == q.1.2)
      (encPair (encPair encNmIn encUnary) encUnary) encBool := by polytime
  have hl : ComputableInPolyTime (fun z : NmIn × ℕ => List.range (nbk z.1))
      (encPair encNmIn encUnary) (encList encUnary) := by polytime
  exact filterWithInput (test := fun (z : NmIn × ℕ) k => (blk z.1 k).1 == z.2) hl ht

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem modBlks_polyTime' {x : γ → NmIn} {i : γ → ℕ} (hx : ComputableInPolyTime x enc encNmIn)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => modBlks (x a) (i a)) enc (encList encUnary) :=
  modBlks_polyTime.comp (g := fun a => (x a, i a)) (hx.prod hi)

end Compositional

section Ord

variable {ordA : PermGrp → ℕ} (hord : ComputableInPolyTime ordA PermGrp.enc encNat)
include hord

theorem EinvOf_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => EinvOf ordA z.1 z.2)
    (encPair encNmIn encUnary) encFMat := by
  unfold EinvOf
  have hp := pieceVecs_polyTime hord
  have hp' : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => pieceVecs ordA q.1.1 q.2)
      (encPair (encPair encNmIn encUnary) encUnary) (encList encFVec) :=
    hp.comp (g := fun q : (NmIn × ℕ) × ℕ => (q.1.1, q.2)) (by polytime)
  have hf := flatMapWithInput (f := fun (z : NmIn × ℕ) k => pieceVecs ordA z.1 k)
    (modBlks_polyTime) hp'
  polytime

theorem EOf_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => EOf ordA z.1 z.2)
    (encPair encNmIn encUnary) encFMat := by
  unfold EOf
  have := EinvOf_polyTime hord
  polytime

theorem gensIdx_polyTime : ComputableInPolyTime (gensIdx ordA) encNmIn
    (encList (encPair encUnary encUnary)) := by
  unfold gensIdx
  have hn := nfac_polyTime hord
  have hl : ComputableInPolyTime (fun x : NmIn => List.range (nfac ordA x)) encNmIn
      (encList encUnary) := by polytime
  have hb : ComputableInPolyTime (fun q : NmIn × ℕ => (List.range (ngen q.1)).map fun g => (q.2, g))
      (encPair encNmIn encUnary) (encList (encPair encUnary encUnary)) :=
    mapWithInput (by polytime) (by polytime)
  exact flatMapWithInput hl hb

theorem rgMat_polyTime : ComputableInPolyTime
    (fun z : (NmIn × ℕ × ℕ) × ℕ => rgMat ordA z.1.1 z.1.2 z.2)
    (encPair (encPair encNmIn (encPair encUnary encUnary)) encUnary) encFMat := by
  unfold rgMat
  have hb := labB_polyTime hord
  have hg : ComputableInPolyTime (fun z : (NmIn × ℕ × ℕ) × ℕ => (gmk z.1.1 z.2).getD z.1.2.2 [])
      (encPair (encPair encNmIn (encPair encUnary encUnary)) encUnary) encFMat :=
    listGetDWithInput (by polytime) (by polytime) []
  polytime

theorem RgOf_polyTime : ComputableInPolyTime (RgOf ordA) encNmIn (encList (encList encFMat)) := by
  unfold RgOf
  have hr := rgMat_polyTime hord
  have hl := labBlks_polyTime hord
  have hb : ComputableInPolyTime (fun q : NmIn × (ℕ × ℕ) => (labBlks ordA q.1).map (rgMat ordA q.1 q.2))
      (encPair encNmIn (encPair encUnary encUnary)) (encList encFMat) :=
    mapWithInput (hl.comp (fst _ _)) hr
  exact mapWithInput (gensIdx_polyTime hord) hb

theorem pszs_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ => pszs ordA z.1 z.2)
    (encPair encNmIn encUnary) (encList encUnary) := by
  unfold pszs
  have hl := lbk_polyTime hord
  have hb : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => ndk q.1.1 (lbk ordA q.1.1 q.2))
      (encPair (encPair encNmIn encUnary) encUnary) encUnary := by
    have hl' : ComputableInPolyTime (fun q : (NmIn × ℕ) × ℕ => lbk ordA q.1.1 q.2)
        (encPair (encPair encNmIn encUnary) encUnary) encUnary :=
      hl.comp (g := fun q : (NmIn × ℕ) × ℕ => (q.1.1, q.2)) (by polytime)
    polytime
  exact mapWithInput modBlks_polyTime hb

theorem pmats_polyTime : ComputableInPolyTime
    (fun z : (NmIn × ℕ) × ℕ × ℕ => pmats ordA z.1.1 z.1.2 z.2)
    (encPair (encPair encNmIn encUnary) (encPair encUnary encUnary)) (encList encFMat) := by
  unfold pmats
  let E := encPair (encPair encNmIn encUnary) (encPair encUnary encUnary)
  have hl' : ComputableInPolyTime (fun q : ((NmIn × ℕ) × ℕ × ℕ) × ℕ => lbk ordA q.1.1.1 q.2)
      (encPair E encUnary) encUnary :=
    (lbk_polyTime hord).comp (g := fun q : ((NmIn × ℕ) × ℕ × ℕ) × ℕ => (q.1.1.1, q.2)) (by polytime)
  have hrk : ComputableInPolyTime (fun q : ((NmIn × ℕ) × ℕ × ℕ) × ℕ =>
      rgMat ordA q.1.1.1 q.1.2 (lbk ordA q.1.1.1 q.2)) (encPair E encUnary) encFMat :=
    (rgMat_polyTime hord).comp (g := fun q : ((NmIn × ℕ) × ℕ × ℕ) × ℕ =>
      ((q.1.1.1, q.1.2), lbk ordA q.1.1.1 q.2)) (by polytime)
  have hm : ComputableInPolyTime (fun z : (NmIn × ℕ) × ℕ × ℕ => modBlks z.1.1 z.1.2) E
      (encList encUnary) := modBlks_polyTime.comp (fst _ _)
  exact mapWithInput (f := fun (z : (NmIn × ℕ) × ℕ × ℕ) k => rgMat ordA z.1.1 z.2 (lbk ordA z.1.1 k))
    hm hrk

theorem pinvs_polyTime : ComputableInPolyTime
    (fun z : (NmIn × ℕ) × ℕ × ℕ => pinvs ordA z.1.1 z.1.2 z.2)
    (encPair (encPair encNmIn encUnary) (encPair encUnary encUnary)) (encList encFMat) := by
  unfold pinvs
  let E := encPair (encPair encNmIn encUnary) (encPair encUnary encUnary)
  have hl' : ComputableInPolyTime (fun q : ((NmIn × ℕ) × ℕ × ℕ) × ℕ => lbk ordA q.1.1.1 q.2)
      (encPair E encUnary) encUnary :=
    (lbk_polyTime hord).comp (g := fun q : ((NmIn × ℕ) × ℕ × ℕ) × ℕ => (q.1.1.1, q.2)) (by polytime)
  have hrk : ComputableInPolyTime (fun q : ((NmIn × ℕ) × ℕ × ℕ) × ℕ =>
      rgMat ordA q.1.1.1 q.1.2 (lbk ordA q.1.1.1 q.2)) (encPair E encUnary) encFMat :=
    (rgMat_polyTime hord).comp (g := fun q : ((NmIn × ℕ) × ℕ × ℕ) × ℕ =>
      ((q.1.1.1, q.1.2), lbk ordA q.1.1.1 q.2)) (by polytime)
  have hik : ComputableInPolyTime (fun q : ((NmIn × ℕ) × ℕ × ℕ) × ℕ =>
      matInvP q.1.1.1.1 (ndk q.1.1.1 (lbk ordA q.1.1.1 q.2)) (rgMat ordA q.1.1.1 q.1.2 (lbk ordA q.1.1.1 q.2)))
      (encPair E encUnary) encFMat := by polytime
  have hm : ComputableInPolyTime (fun z : (NmIn × ℕ) × ℕ × ℕ => modBlks z.1.1 z.1.2) E
      (encList encUnary) := modBlks_polyTime.comp (fst _ _)
  exact mapWithInput (f := fun (z : (NmIn × ℕ) × ℕ × ℕ) k =>
    matInvP z.1.1.1 (ndk z.1.1 (lbk ordA z.1.1 k)) (rgMat ordA z.1.1 z.2 (lbk ordA z.1.1 k))) hm hik

theorem bdBlk_polyTime : ComputableInPolyTime
    (fun z : (NmIn × ℕ) × ℕ × ℕ => bdBlk ordA z.1.1 z.1.2 z.2)
    (encPair (encPair encNmIn encUnary) (encPair encUnary encUnary)) encFMat := by
  unfold bdBlk
  let E := encPair (encPair encNmIn encUnary) (encPair encUnary encUnary)
  have hps : ComputableInPolyTime (fun z : (NmIn × ℕ) × ℕ × ℕ => pszs ordA z.1.1 z.1.2) E
      (encList encUnary) := (pszs_polyTime hord).comp (fst _ _)
  have hm : ComputableInPolyTime (fun z : (NmIn × ℕ) × ℕ × ℕ => modBlks z.1.1 z.1.2) E
      (encList encUnary) := modBlks_polyTime.comp (fst _ _)
  have h1 := pmats_polyTime hord
  have h2 := pinvs_polyTime hord
  polytime

theorem modMat_polyTime : ComputableInPolyTime
    (fun z : (NmIn × ℕ) × ℕ × ℕ => modMat ordA z.1.1 z.1.2 z.2)
    (encPair (encPair encNmIn encUnary) (encPair encUnary encUnary)) encFMat := by
  unfold modMat
  let E := encPair (encPair encNmIn encUnary) (encPair encUnary encUnary)
  have h1 := bdBlk_polyTime hord
  have h2 : ComputableInPolyTime (fun z : (NmIn × ℕ) × ℕ × ℕ => EinvOf ordA z.1.1 z.1.2) E encFMat :=
    (EinvOf_polyTime hord).comp (fst _ _)
  have h3 : ComputableInPolyTime (fun z : (NmIn × ℕ) × ℕ × ℕ => EOf ordA z.1.1 z.1.2) E encFMat :=
    (EOf_polyTime hord).comp (fst _ _)
  have hk : ComputableInPolyTime (fun z : (NmIn × ℕ) × ℕ × ℕ => z.1.1.2.2.2.1.getD z.1.2 0) E
      encUnary := listGetDWithInput (by polytime) (by polytime) 0
  polytime

theorem xsMat_polyTime : ComputableInPolyTime (fun z : NmIn × ℕ × ℕ => xsMat ordA z.1 z.2)
    (encPair encNmIn (encPair encUnary encUnary)) encFMat := by
  unfold xsMat
  let E := encPair encNmIn (encPair encUnary encUnary)
  have hm := modMat_polyTime hord
  have hm' : ComputableInPolyTime (fun q : (NmIn × ℕ × ℕ) × ℕ => modMat ordA q.1.1 q.2 q.1.2)
      (encPair E encUnary) encFMat :=
    hm.comp (g := fun q : (NmIn × ℕ × ℕ) × ℕ => ((q.1.1, q.2), q.1.2)) (by polytime)
  have hl : ComputableInPolyTime (fun z : NmIn × ℕ × ℕ => List.range z.1.2.1.length) E
      (encList encUnary) := by polytime
  have h1 := mapWithInput (f := fun (z : NmIn × ℕ × ℕ) i => modMat ordA z.1 i z.2) hl hm'
  have hi : ComputableInPolyTime (fun q : (NmIn × ℕ × ℕ) × ℕ =>
      matInvP q.1.1.1 (dmod q.1.1 q.2) (modMat ordA q.1.1 q.2 q.1.2)) (encPair E encUnary) encFMat := by
    polytime
  have h2 := mapWithInput (f := fun (z : NmIn × ℕ × ℕ) i =>
    matInvP z.1.1 (dmod z.1 i) (modMat ordA z.1 i z.2)) hl hi
  polytime

theorem recOf_polyTime : ComputableInPolyTime (recOf ordA) encNmIn RecOut.enc := by
  have e : recOf ordA = fun x => RecOut.equivTuple.symm (cpOf ordA x,
      (labBlks ordA x).map (labB ordA x), (labBlks ordA x).map (ndk x),
      (labBlks ordA x).map (lcoordOf ordA x),
      (List.range x.2.1.length).map (fun i => (modBlks x i).map (labIdx ordA x)),
      (List.range x.2.1.length).map (EOf ordA x), (List.range x.2.1.length).map (EinvOf ordA x),
      RgOf ordA x, (gensIdx ordA x).map (xsMat ordA x)) := rfl
  rw [e]
  have hl := labBlks_polyTime hord
  have h1 : ComputableInPolyTime (fun x : NmIn => (labBlks ordA x).map (labB ordA x)) encNmIn
      (encList (encPair encUnary encBool)) := mapWithInput hl (labB_polyTime hord)
  have h2 : ComputableInPolyTime (fun x : NmIn => (labBlks ordA x).map (ndk x)) encNmIn
      (encList encUnary) := mapWithInput hl ndk_polyTime
  have h3 : ComputableInPolyTime (fun x : NmIn => (labBlks ordA x).map (lcoordOf ordA x)) encNmIn
      (encList encFMat) := mapWithInput hl (lcoordOf_polyTime hord)
  have hr : ComputableInPolyTime (fun x : NmIn => List.range x.2.1.length) encNmIn
      (encList encUnary) := by polytime
  have h4 : ComputableInPolyTime (fun x : NmIn =>
      (List.range x.2.1.length).map (fun i => (modBlks x i).map (labIdx ordA x))) encNmIn
      (encList (encList encUnary)) :=
    mapWithInput hr (mapWithInput modBlks_polyTime ((labIdx_polyTime hord).comp
      (g := fun q : (NmIn × ℕ) × ℕ => (q.1.1, q.2)) (by polytime)))
  have h5 : ComputableInPolyTime (fun x : NmIn => (List.range x.2.1.length).map (EOf ordA x)) encNmIn
      (encList encFMat) := mapWithInput hr (EOf_polyTime hord)
  have h6 : ComputableInPolyTime (fun x : NmIn => (List.range x.2.1.length).map (EinvOf ordA x))
      encNmIn (encList encFMat) := mapWithInput hr (EinvOf_polyTime hord)
  have h7 : ComputableInPolyTime (fun x : NmIn => (gensIdx ordA x).map (xsMat ordA x)) encNmIn
      (encList encFMat) := mapWithInput (gensIdx_polyTime hord) (xsMat_polyTime hord)
  have h := (cpOf_polyTime hord).prod (h1.prod (h2.prod (h3.prod (h4.prod (h5.prod (h6.prod
    ((RgOf_polyTime hord).prod h7)))))))
  have h' := recMk_polyTime.comp h
  rwa [Function.comp_def] at h'

end Ord

/-- **The recognition algorithm runs in polynomial time.** -/
theorem rcg_polyTime {ordA : PermGrp → ℕ} (hord : ComputableInPolyTime ordA PermGrp.enc encNat)
    {memb : PermGrp × List ℕ → Option SLP}
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (rcg ordA memb) encCallSt RecOut.enc := by
  have hd : ComputableInPolyTime (fun φ : CallSt => nmData memb (φ, φ.1.gens)) encCallSt encNmIn := by
    have h := (nmData_polyTime hmembPT).comp (g := fun φ : CallSt => (φ, φ.1.gens))
      (ComputableInPolyTime.id'.prod (GroupIso.Deg2.R4b.qgens_polyTime.comp (fst _ _)))
    rwa [Function.comp_def] at h
  have h := (recOf_polyTime hord).comp hd
  rwa [Function.comp_def] at h

end GroupIso.W6R4
