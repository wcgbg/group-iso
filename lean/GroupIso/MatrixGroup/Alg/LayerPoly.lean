import GroupIso.MatrixGroup.Alg.LayerQuot

/-!
# `app:matrix-layer`: polynomial time

The algorithms `compAlg` and `quotAlg` run in polynomial time when the cited operations do
(`compAlg_polyTime`, `quotAlg_polyTime`). Every step is a composition of list operations, the
action on the `p^d ≤ budget` vectors (`vecPermL`), straight-line program evaluation
(`matOpsF.evalL`) and calls of the cited algorithms; the lists mapped over (the composition
series, the generators, the points `0, …, p^d - 1`) have polynomial length.
-/

namespace GroupIso.MatrixGroup.W3Layer

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MatrixGroup.LCLinks
  GroupIso.GroupIsoSec.ModAlg
open GroupIso.GroupIsoSec.AddKer (commN)

/-- The encoding of contexts `(p, d, b)`. -/
noncomputable abbrev encCtx : Ctx ↪ List Bool := encPair encUnary (encPair encUnary encUnary)

/-- The encoding of lists of matrices. -/
noncomputable abbrev encMs : List FMat ↪ List Bool := encList QTMTInst.encFMat

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool} {c : γ → Ctx}
  (hc : ComputableInPolyTime c enc encCtx)
include hc

theorem ctxP_polyTime' : ComputableInPolyTime (fun x => (c x).1) enc encUnary := (fst _ _).comp hc

theorem ctxD_polyTime' : ComputableInPolyTime (fun x => (c x).2.1) enc encUnary :=
  (fst _ _).comp ((snd _ _).comp hc)

theorem ctxB_polyTime' : ComputableInPolyTime (fun x => (c x).2.2) enc encUnary :=
  (snd _ _).comp ((snd _ _).comp hc)

theorem deg_polyTime' : ComputableInPolyTime (fun x => deg (c x)) enc encUnary :=
  (by polytime : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ => (allVecs t.1 t.2.1 t.2.2).length)
    encCtx encUnary).comp (g := c) hc

theorem toP_polyTime' {gs : γ → List FMat} (hgs : ComputableInPolyTime gs enc encMs) :
    ComputableInPolyTime (fun x => toP (c x) (gs x)) enc encPermLs := by
  unfold toP
  exact mapWithInput (f := fun x M => vecPermL (c x).1 (c x).2.1 (c x).2.2 M) hgs
    (vecPermL_polyTime.comp (g := fun q : γ × FMat => ((c q.1).1, (c q.1).2.1, (c q.1).2.2, q.2))
      (((ctxP_polyTime' hc).comp (fst _ _)).prod (((ctxD_polyTime' hc).comp (fst _ _)).prod
        (((ctxB_polyTime' hc).comp (fst _ _)).prod (snd _ _)))))

theorem ev_polyTime' {gs : γ → List FMat} {P : γ → SLP}
    (hgs : ComputableInPolyTime gs enc encMs) (hP : ComputableInPolyTime P enc SLP.enc) :
    ComputableInPolyTime (fun x => ev (c x) (gs x) (P x)) enc encMs := by
  have hev : ComputableInPolyTime (fun x => matOpsF.evalL ((c x).1, (c x).2.1) (gs x) (P x)) enc
      encMs :=
    matOpsF_evalL_polyTime.comp (g := fun x => ((((c x).1, (c x).2.1), gs x), P x))
      ((((ctxP_polyTime' hc).prod (ctxD_polyTime' hc)).prod hgs).prod hP)
  unfold ev
  exact mapWithInput (f := fun x M => normF (c x).1 (c x).2.1 M) hev
    (normF_polyTime.comp (g := fun q : γ × FMat => (((c q.1).1, (c q.1).2.1), q.2))
      ((((ctxP_polyTime' hc).comp (fst _ _)).prod ((ctxD_polyTime' hc).comp (fst _ _))).prod
        (snd _ _)))

theorem qg_polyTime' {gs : γ → List FMat} (hgs : ComputableInPolyTime gs enc encMs) :
    ComputableInPolyTime (fun x => qg (c x) (gs x)) enc QuotGrp.enc := by
  have h : ComputableInPolyTime QuotGrp.equivTuple.symm
      (encPair encUnary (encPair encPermLs encPermLs)) QuotGrp.enc :=
    of_eq fun _ => by rw [QuotGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact h.comp (g := fun x => (deg (c x), toP (c x) (gs x), ([] : List (List ℕ))))
    ((deg_polyTime' hc).prod ((toP_polyTime' hc hgs).prod (const [])))

theorem pg_polyTime' {gs : γ → List FMat} (hgs : ComputableInPolyTime gs enc encMs) :
    ComputableInPolyTime (fun x => pg (c x) (gs x)) enc PermGrp.enc := by
  have h : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
      PermGrp.enc :=
    of_eq fun _ => by rw [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact h.comp (g := fun x => (deg (c x), toP (c x) (gs x)))
    ((deg_polyTime' hc).prod (toP_polyTime' hc hgs))

theorem serM_polyTime' {cs : QuotGrp → List ElemsOut}
    (hcs : ComputableInPolyTime cs QuotGrp.enc (encList encElemsOut)) {gs : γ → List FMat}
    (hgs : ComputableInPolyTime gs enc encMs) :
    ComputableInPolyTime (fun x => serM cs (c x) (gs x)) enc (encList encMs) := by
  unfold serM
  exact mapWithInput (f := fun x (o : ElemsOut) => ev (c x) (gs x) o.2)
    (hcs.comp (g := fun x => qg (c x) (gs x)) (qg_polyTime' hc hgs))
    (ev_polyTime' (hc.comp (fst _ _)) (hgs.comp (fst _ _)) ((snd _ _).comp (snd _ _)))

theorem cenM_polyTime' {cen : QuotGrp × List (List ℕ) → ElemsOut}
    (hcen : ComputableInPolyTime cen (encPair QuotGrp.enc encPermLs) encElemsOut)
    {xs ys : γ → List FMat} (hxs : ComputableInPolyTime xs enc encMs)
    (hys : ComputableInPolyTime ys enc encMs) :
    ComputableInPolyTime (fun x => cenM cen (c x) (xs x, ys x)) enc encMs := by
  unfold cenM
  exact ev_polyTime' hc hxs ((snd _ _).comp (hcen.comp
    (g := fun x => (qg (c x) (xs x), toP (c x) (ys x)))
    ((qg_polyTime' hc hxs).prod (toP_polyTime' hc hys))))

theorem commRels_polyTime' {gs : γ → List FMat} (hgs : ComputableInPolyTime gs enc encMs) :
    ComputableInPolyTime (fun x => commRels (c x) (gs x)) enc encPermLs := by
  have h : ComputableInPolyTime
      (fun q : ℕ × List (List ℕ) => q.2.flatMap fun a => q.2.map fun b => commN q.1 a b)
      (encPair encUnary encPermLs) encPermLs := by
    fun_prop
  exact h.comp (g := fun x => (deg (c x), toP (c x) (gs x)))
    ((deg_polyTime' hc).prod (toP_polyTime' hc hgs))

theorem derM_polyTime' {nc : PermGrp × List (List ℕ) → ElemsOut}
    (hnc : ComputableInPolyTime nc (encPair PermGrp.enc encPermLs) encElemsOut)
    {gs : γ → List FMat} (hgs : ComputableInPolyTime gs enc encMs) :
    ComputableInPolyTime (fun x => derM nc (c x) (gs x)) enc encMs := by
  unfold derM
  exact ev_polyTime' hc hgs ((snd _ _).comp (hnc.comp
    (g := fun x => (pg (c x) (gs x), commRels (c x) (gs x)))
    ((pg_polyTime' hc hgs).prod (commRels_polyTime' hc hgs))))

theorem nontriv_polyTime' {gs : γ → List FMat} (hgs : ComputableInPolyTime gs enc encMs) :
    ComputableInPolyTime (fun x => nontriv (c x) (gs x)) enc encBool := by
  have hbeq : ComputableInPolyTime (fun q : List ℕ × List ℕ => !(q.1 == q.2))
      (encPair (encList encUnary) (encList encUnary)) encBool := by
    polytime
  have hrange : ComputableInPolyTime (fun n : ℕ => List.range n) encUnary (encList encUnary) := by
    polytime
  have hv : ComputableInPolyTime (fun q : γ × FMat => vecPermL (c q.1).1 (c q.1).2.1 (c q.1).2.2 q.2)
      (encPair enc QTMTInst.encFMat) (encList encUnary) :=
    vecPermL_polyTime.comp (g := fun q : γ × FMat => ((c q.1).1, (c q.1).2.1, (c q.1).2.2, q.2))
      (((ctxP_polyTime' hc).comp (fst _ _)).prod (((ctxD_polyTime' hc).comp (fst _ _)).prod
        (((ctxB_polyTime' hc).comp (fst _ _)).prod (snd _ _))))
  unfold nontriv
  exact anyWithInput (test := fun x M => !(vecPermL (c x).1 (c x).2.1 (c x).2.2 M ==
      List.range (deg (c x)))) hgs
    (hbeq.comp (g := fun q : γ × FMat => (vecPermL (c q.1).1 (c q.1).2.1 (c q.1).2.2 q.2,
      List.range (deg (c q.1)))) (hv.prod (hrange.comp ((deg_polyTime' hc).comp (fst _ _)))))

end Compositional

/-! ### The components algorithm -/

/-- The encoding of the step inputs `((c, ser), i)`. -/
noncomputable abbrev encStep : (Ctx × List (List FMat)) × ℕ ↪ List Bool :=
  encPair (encPair encCtx (encList encMs)) encUnary

theorem stepD_polyTime {cen : QuotGrp × List (List ℕ) → ElemsOut}
    (hcen : ComputableInPolyTime cen (encPair QuotGrp.enc encPermLs) encElemsOut)
    {nc : PermGrp × List (List ℕ) → ElemsOut}
    (hnc : ComputableInPolyTime nc (encPair PermGrp.enc encPermLs) encElemsOut) :
    ComputableInPolyTime (fun q : (Ctx × List (List FMat)) × ℕ => stepD cen nc q.1 q.2) encStep
      encMs := by
  have hc : ComputableInPolyTime (fun q : (Ctx × List (List FMat)) × ℕ => q.1.1) encStep encCtx :=
    (fst _ _).comp (fst _ _)
  have hser : ComputableInPolyTime (fun q : (Ctx × List (List FMat)) × ℕ => q.1.2) encStep
      (encList encMs) := (snd _ _).comp (fst _ _)
  have hsucc : ComputableInPolyTime (fun q : (Ctx × List (List FMat)) × ℕ => q.2 + 1) encStep
      encUnary :=
    (by polytime : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary).comp (snd _ _)
  unfold stepD
  exact derM_polyTime' hc hnc (cenM_polyTime' hc hcen (listGetDWithInput hser (snd _ _) [])
    (listGetDWithInput hser hsucc []))

theorem ctxOf_polyTime : ComputableInPolyTime (fun I : MatGrpInst => ((I.p, I.d, I.budget) : Ctx))
    MatGrpInst.enc encCtx := by
  have ht : ComputableInPolyTime MatGrpInst.equivTuple MatGrpInst.enc MatGrpInst.encTuple :=
    of_eq fun _ => rfl
  exact ((fst _ _).comp ht).prod (((fst _ _).comp ((snd _ _).comp ht)).prod
    ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ht))))

theorem gens_polyTime : ComputableInPolyTime (fun I : MatGrpInst => I.gens) MatGrpInst.enc
    encMs := by
  have ht : ComputableInPolyTime MatGrpInst.equivTuple MatGrpInst.enc MatGrpInst.encTuple :=
    of_eq fun _ => rfl
  exact (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ht))

/-- **`compAlg` runs in polynomial time.** -/
theorem compAlg_polyTime {cs : QuotGrp → List ElemsOut}
    (hcs : ComputableInPolyTime cs QuotGrp.enc (encList encElemsOut))
    {cen : QuotGrp × List (List ℕ) → ElemsOut}
    (hcen : ComputableInPolyTime cen (encPair QuotGrp.enc encPermLs) encElemsOut)
    {nc : PermGrp × List (List ℕ) → ElemsOut}
    (hnc : ComputableInPolyTime nc (encPair PermGrp.enc encPermLs) encElemsOut) :
    ComputableInPolyTime (compAlg cs cen nc) MatGrpInst.enc (encList encMs) := by
  have hser := serM_polyTime' ctxOf_polyTime hcs gens_polyTime
  have hlist : ComputableInPolyTime
      (fun I : MatGrpInst => List.range ((serM cs (I.p, I.d, I.budget) I.gens).length - 1))
      MatGrpInst.enc (encList encUnary) :=
    (by polytime : ComputableInPolyTime (fun n : ℕ => List.range (n - 1)) encUnary
      (encList encUnary)).comp ((length_list _).comp hser)
  have hmap : ComputableInPolyTime (fun I : MatGrpInst =>
      (List.range ((serM cs (I.p, I.d, I.budget) I.gens).length - 1)).map
        (stepD cen nc ((I.p, I.d, I.budget), serM cs (I.p, I.d, I.budget) I.gens)))
      MatGrpInst.enc (encList encMs) :=
    mapWith (f := fun q : (Ctx × List (List FMat)) × ℕ => stepD cen nc q.1 q.2)
      (par := fun I : MatGrpInst => (((I.p, I.d, I.budget) : Ctx),
        serM cs (I.p, I.d, I.budget) I.gens))
      (stepD_polyTime hcen hnc) (ctxOf_polyTime.prod hser) hlist
  have hc2 : ComputableInPolyTime (fun q : MatGrpInst × List FMat =>
      ((q.1.p, q.1.d, q.1.budget) : Ctx)) (encPair MatGrpInst.enc encMs) encCtx :=
    ctxOf_polyTime.comp (g := Prod.fst) (fst _ _)
  have htest : ComputableInPolyTime (fun q : MatGrpInst × List FMat =>
      nontriv (q.1.p, q.1.d, q.1.budget) q.2) (encPair MatGrpInst.enc encMs) encBool := by
    have := nontriv_polyTime'
      (c := fun q : MatGrpInst × List FMat => ((q.1.p, q.1.d, q.1.budget) : Ctx))
      (gs := fun q : MatGrpInst × List FMat => q.2) hc2 (snd _ _)
    exact this
  have hfin := filterWithInput (encIn := MatGrpInst.enc) (encA := encMs)
    (list := fun I : MatGrpInst =>
      (List.range ((serM cs (I.p, I.d, I.budget) I.gens).length - 1)).map
        (stepD cen nc ((I.p, I.d, I.budget), serM cs (I.p, I.d, I.budget) I.gens)))
    (test := fun I M => nontriv (I.p, I.d, I.budget) M) hmap htest
  exact hfin

/-! ### The quotient algorithm -/

theorem actRep_polyTime : ComputableInPolyTime (fun q : ℕ × List ℕ × List ℕ => actRep q.1 q.2.1 q.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
  have hreps : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ => q.1.2.1)
      (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encUnary)
      (encList encUnary) := (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hσ : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ => q.1.2.2)
      (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encUnary)
      (encList encUnary) := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hL := listGetDWithInput hreps (snd _ _) 0
  have hf := listGetDWithInput hreps (listGetDWithInput hσ (snd _ _) 0) 0
  have hbody : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ =>
      if q.1.2.1.getD q.2 0 = q.2 then q.1.2.1.getD (q.1.2.2.getD q.2 0) 0 else q.2)
      (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encUnary)
      encUnary := by
    have := ite' (decide_eq' hL (snd _ _)) hf (snd _ _)
    simpa only [decide_eq_true_eq] using this
  have hrange : ComputableInPolyTime (fun q : ℕ × List ℕ × List ℕ => List.range q.1)
      (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
    polytime
  unfold actRep
  exact mapWithInput (f := fun q u => if q.2.1.getD u 0 = u then q.2.1.getD (q.2.2.getD u 0) 0
    else u) hrange hbody

theorem repTable_polyTime {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
    (htr : ComputableInPolyTime tr (encPair PermGrp.enc (encPair encUnary encUnary))
      (encPair (encOption (encPair encPermL encPermLs)) SLP.enc)) :
    ComputableInPolyTime (repTable tr) PermGrp.enc (encList encUnary) := by
  have hm : ComputableInPolyTime (fun Z : PermGrp => Z.m) PermGrp.enc encUnary :=
    (fst _ _).comp (of_eq fun _ => rfl : ComputableInPolyTime PermGrp.equivTuple PermGrp.enc
      (encPair encUnary encPermLs))
  have hrange : ComputableInPolyTime (fun n : ℕ => List.range n) encUnary (encList encUnary) := by
    polytime
  have hsome : ComputableInPolyTime (fun o : TransOut => o.isSome)
      (encOption (encPair encPermL encPermLs)) encBool := by
    polytime
  have htest : ComputableInPolyTime (fun r : (PermGrp × ℕ) × ℕ => (tr (r.1.1, r.1.2, r.2)).1.isSome)
      (encPair (encPair PermGrp.enc encUnary) encUnary) encBool :=
    hsome.comp (g := fun r : (PermGrp × ℕ) × ℕ => (tr (r.1.1, r.1.2, r.2)).1)
      ((fst _ _).comp (htr.comp (g := fun r : (PermGrp × ℕ) × ℕ => (r.1.1, r.1.2, r.2))
        (((fst _ _).comp (fst _ _)).prod (((snd _ _).comp (fst _ _)).prod (snd _ _)))))
  have hfilt := filterWithInput (encIn := encPair PermGrp.enc encUnary) (encA := encUnary)
    (list := fun q : PermGrp × ℕ => List.range q.1.m)
    (test := fun q v => (tr (q.1, q.2, v)).1.isSome) (hrange.comp (hm.comp (fst _ _))) htest
  have hbody : ComputableInPolyTime (fun q : PermGrp × ℕ => orbRep tr q.1 q.2)
      (encPair PermGrp.enc encUnary) encUnary := by
    unfold orbRep
    exact listHeadDWithInput hfilt (snd _ _)
  unfold repTable
  exact mapWithInput (encIn := PermGrp.enc) (encA := encUnary) (encB := encUnary)
    (list := fun Z : PermGrp => List.range Z.m) (f := fun Z u => orbRep tr Z u)
    (hrange.comp hm) hbody

/-- The permutation group `Z(Q)` in `quotAlg`. -/
def zGrp (cen : QuotGrp × List (List ℕ) → ElemsOut) (I : MatGrpInst) : PermGrp :=
  ⟨deg (I.p, I.d, I.budget),
    (cen (qg (I.p, I.d, I.budget) I.gens, toP (I.p, I.d, I.budget) I.gens)).1⟩

theorem quotAlg_eq (cen : QuotGrp × List (List ℕ) → ElemsOut)
    (tr : PermGrp × ℕ × ℕ → TransOut × SLP) :
    quotAlg cen tr = fun I => (cenM cen (I.p, I.d, I.budget) (I.gens, I.gens),
      deg (I.p, I.d, I.budget), (toP (I.p, I.d, I.budget) I.gens).map
        (actRep (deg (I.p, I.d, I.budget)) (repTable tr (zGrp cen I)))) := rfl

theorem zGrp_polyTime {cen : QuotGrp × List (List ℕ) → ElemsOut}
    (hcen : ComputableInPolyTime cen (encPair QuotGrp.enc encPermLs) encElemsOut) :
    ComputableInPolyTime (zGrp cen) MatGrpInst.enc PermGrp.enc := by
  have hc := ctxOf_polyTime
  have hg := gens_polyTime
  have hoz : ComputableInPolyTime (fun I : MatGrpInst =>
      (cen (qg (I.p, I.d, I.budget) I.gens, toP (I.p, I.d, I.budget) I.gens)).1)
      MatGrpInst.enc encPermLs :=
    (fst _ _).comp (hcen.comp (g := fun I : MatGrpInst =>
      (qg (I.p, I.d, I.budget) I.gens, toP (I.p, I.d, I.budget) I.gens))
      ((qg_polyTime' hc hg).prod (toP_polyTime' hc hg)))
  have h : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
      PermGrp.enc :=
    of_eq fun _ => by rw [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact h.comp (g := fun I : MatGrpInst => (deg (I.p, I.d, I.budget),
    (cen (qg (I.p, I.d, I.budget) I.gens, toP (I.p, I.d, I.budget) I.gens)).1))
    ((deg_polyTime' hc).prod hoz)

/-- **`quotAlg` runs in polynomial time.** -/
theorem quotAlg_polyTime {cen : QuotGrp × List (List ℕ) → ElemsOut}
    (hcen : ComputableInPolyTime cen (encPair QuotGrp.enc encPermLs) encElemsOut)
    {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
    (htr : ComputableInPolyTime tr (encPair PermGrp.enc (encPair encUnary encUnary))
      (encPair (encOption (encPair encPermL encPermLs)) SLP.enc)) :
    ComputableInPolyTime (quotAlg cen tr) MatGrpInst.enc
      (encPair encMs (encPair encUnary (encList (encList encUnary)))) := by
  have hc := ctxOf_polyTime
  have hg := gens_polyTime
  have h1 : ComputableInPolyTime (fun I : MatGrpInst => cenM cen (I.p, I.d, I.budget)
      (I.gens, I.gens)) MatGrpInst.enc encMs := by
    have := cenM_polyTime' (c := fun I : MatGrpInst => ((I.p, I.d, I.budget) : Ctx))
      (xs := fun I : MatGrpInst => I.gens) (ys := fun I : MatGrpInst => I.gens) hc hcen hg hg
    exact this
  have hdeg : ComputableInPolyTime (fun I : MatGrpInst => deg (I.p, I.d, I.budget))
      MatGrpInst.enc encUnary := by
    have := deg_polyTime' (c := fun I : MatGrpInst => ((I.p, I.d, I.budget) : Ctx)) hc
    exact this
  have hreps : ComputableInPolyTime (fun I : MatGrpInst => repTable tr (zGrp cen I))
      MatGrpInst.enc (encList encUnary) :=
    (repTable_polyTime htr).comp (g := zGrp cen) (zGrp_polyTime hcen)
  have htoP : ComputableInPolyTime (fun I : MatGrpInst => toP (I.p, I.d, I.budget) I.gens)
      MatGrpInst.enc encPermLs := by
    have := toP_polyTime' (c := fun I : MatGrpInst => ((I.p, I.d, I.budget) : Ctx))
      (gs := fun I : MatGrpInst => I.gens) hc hg
    exact this
  have hbody : ComputableInPolyTime (fun q : MatGrpInst × List ℕ =>
      actRep (deg (q.1.p, q.1.d, q.1.budget)) (repTable tr (zGrp cen q.1)) q.2)
      (encPair MatGrpInst.enc (encList encUnary)) (encList encUnary) :=
    actRep_polyTime.comp (g := fun q : MatGrpInst × List ℕ =>
      (deg (q.1.p, q.1.d, q.1.budget), repTable tr (zGrp cen q.1), q.2))
      ((hdeg.comp (g := Prod.fst) (fst _ _)).prod
        ((hreps.comp (g := Prod.fst) (fst _ _)).prod (snd _ _)))
  have h3 := mapWithInput (encIn := MatGrpInst.enc) (encA := encList encUnary)
    (encB := encList encUnary) (list := fun I : MatGrpInst => toP (I.p, I.d, I.budget) I.gens)
    (f := fun I σ => actRep (deg (I.p, I.d, I.budget)) (repTable tr (zGrp cen I)) σ) htoP hbody
  rw [quotAlg_eq]
  exact h1.prod (hdeg.prod h3)

end GroupIso.MatrixGroup.W3Layer
