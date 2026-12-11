import GroupIso.MatrixGroup.LC.LocalBlkAlg
import GroupIso.MatrixGroup.Alg.PolyTime

/-!
# `thm:large-component`, item 1: the block group and lifts, polynomial time

Certificates for the algorithms of `MatrixGroup/LC/LocalBlkAlg.lean`, when the permutation-group
operations they call run in polynomial time (`app:matrix-operations`: these take time polynomial in the
permutation degree and the input length). The degrees are `p^d + t` and `p^{d_s}`, at most
`budget + t` and `budget` (`allVecs` lists at most `budget` vectors); every other step is linear
algebra over `F_p` on the input or on the output of a polynomial-time step.

* `blockAlg_polyTime`: the block action;
* `liftAlg_polyTime`: the lifts.
-/

namespace GroupIso.MatrixGroup.W3Local

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.ModAlg
open LCLinks (vecPermL matOpsF normF)
open LC (BlockOut encBlockOut)

/-! ### Projections of an instance -/

theorem matTuple_polyTime : ComputableInPolyTime (fun J : LargeCompInst =>
    MatGrpInst.equivTuple J.base) LargeCompInst.enc MatGrpInst.encTuple :=
  (of_eq fun _ => rfl : ComputableInPolyTime MatGrpInst.equivTuple MatGrpInst.enc
    MatGrpInst.encTuple).comp LC.base_polyTime

theorem p_polyTime : ComputableInPolyTime (fun J : LargeCompInst => J.base.p) LargeCompInst.enc
    encUnary :=
  (fst _ _).comp matTuple_polyTime

theorem d_polyTime : ComputableInPolyTime (fun J : LargeCompInst => J.base.d) LargeCompInst.enc
    encUnary :=
  (fst _ _).comp ((snd _ _).comp matTuple_polyTime)

theorem gens_polyTime : ComputableInPolyTime (fun J : LargeCompInst => J.base.gens)
    LargeCompInst.enc (encList QTMTInst.encFMat) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp matTuple_polyTime))

theorem budget_polyTime : ComputableInPolyTime (fun J : LargeCompInst => J.base.budget)
    LargeCompInst.enc encUnary :=
  (snd _ _).comp ((snd _ _).comp ((snd _ _).comp matTuple_polyTime))

/-! ### The spanning lists of the blocks -/

theorem blockIdx_polyTime : ComputableInPolyTime (fun o : FlagOut => FlagOut.blockIdx o)
    encFlagOut (encList (encPair encUnary encUnary)) := by
  have hlist : ComputableInPolyTime (fun o : FlagOut => List.range o.1.length) encFlagOut
      (encList encUnary) :=
    range.comp ((length_list _).comp (fst _ _))
  have hf : ComputableInPolyTime (fun q : FlagOut × ℕ =>
      (List.range (q.1.2.getD q.2 []).length).map fun a => (q.2, a))
      (encPair encFlagOut encUnary) (encList (encPair encUnary encUnary)) :=
    mapWithInput (f := fun (q : FlagOut × ℕ) (a : ℕ) => (q.2, a))
      (range.comp ((length_list _).comp (listGetDWithInput ((snd _ _).comp (fst _ _))
        (snd _ _) [])))
      (((snd _ _).comp (fst _ _)).prod (snd _ _))
  exact flatMapWithInput (f := fun (o : FlagOut) (i : ℕ) =>
    (List.range (o.2.getD i []).length).map fun a => (i, a)) hlist hf

theorem lSpanL_polyTime : ComputableInPolyTime (fun x : FlagOut × ℕ => lSpanL x.1 x.2)
    (encPair encFlagOut encUnary) (encList QTMTInst.encFVec) := by
  have hb : ComputableInPolyTime (fun x : FlagOut × ℕ =>
      ((FlagOut.blockIdx x.1).getD x.2 (0, 0)).1) (encPair encFlagOut encUnary) encUnary :=
    (fst _ _).comp (listGetDWithInput (blockIdx_polyTime.comp (fst _ _)) (snd _ _) (0, 0))
  have hg : ComputableInPolyTime (fun x : FlagOut × ℕ =>
      x.1.1.getD (((FlagOut.blockIdx x.1).getD x.2 (0, 0)).1 - 1) [])
      (encPair encFlagOut encUnary) (encList QTMTInst.encFVec) :=
    listGetDWithInput ((fst _ _).comp (fst _ _)) (unary_sub' hb (const 1)) []
  unfold lSpanL
  exact ite' (encC := encBool) (unary_beq hb (const 0)) (const []) hg

theorem uSpanL_polyTime : ComputableInPolyTime (fun x : FlagOut × ℕ => uSpanL x.1 x.2)
    (encPair encFlagOut encUnary) (encList QTMTInst.encFVec) := by
  have hq : ComputableInPolyTime (fun x : FlagOut × ℕ => (FlagOut.blockIdx x.1).getD x.2 (0, 0))
      (encPair encFlagOut encUnary) (encPair encUnary encUnary) :=
    listGetDWithInput (blockIdx_polyTime.comp (fst _ _)) (snd _ _) (0, 0)
  have hrow : ComputableInPolyTime (fun x : FlagOut × ℕ =>
      x.1.2.getD ((FlagOut.blockIdx x.1).getD x.2 (0, 0)).1 [])
      (encPair encFlagOut encUnary) (encList (encList QTMTInst.encFVec)) :=
    listGetDWithInput ((snd _ _).comp (fst _ _)) ((fst _ _).comp hq) []
  have hblk : ComputableInPolyTime (fun x : FlagOut × ℕ =>
      (x.1.2.getD ((FlagOut.blockIdx x.1).getD x.2 (0, 0)).1 []).getD
        ((FlagOut.blockIdx x.1).getD x.2 (0, 0)).2 [])
      (encPair encFlagOut encUnary) (encList QTMTInst.encFVec) :=
    listGetDWithInput hrow ((snd _ _).comp hq) []
  unfold uSpanL
  exact (listAppend QTMTInst.encFVec).comp (g := fun x : FlagOut × ℕ =>
    (lSpanL x.1 x.2, (x.1.2.getD ((FlagOut.blockIdx x.1).getD x.2 (0, 0)).1 []).getD
      ((FlagOut.blockIdx x.1).getD x.2 (0, 0)).2 [])) (lSpanL_polyTime.prod hblk)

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
    (ho : ComputableInPolyTime o enc encFlagOut)
    (hM : ComputableInPolyTime M enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => blkPerm (p x) (d x) (o x) (M x)) enc (encList encUnary) := by
  have ht : ComputableInPolyTime (fun x => FlagOut.t (o x)) enc encUnary := LC.t_polyTime.comp ho
  have htest : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
      spanEqL (p q.1.1) (d q.1.1) (uSpanL (o q.1.1) q.2)
        ((uSpanL (o q.1.1) q.1.2).map (mulVecF (p q.1.1) (d q.1.1) (M q.1.1))))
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
    have hU1 : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => uSpanL (o q.1.1) q.2)
        (encPair (encPair enc encUnary) encUnary) (encList QTMTInst.encFVec) :=
      uSpanL_polyTime.comp (g := fun q : (γ × ℕ) × ℕ => (o q.1.1, q.2)) (ho'.prod (snd _ _))
    have hU2 : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => uSpanL (o q.1.1) q.1.2)
        (encPair (encPair enc encUnary) encUnary) (encList QTMTInst.encFVec) :=
      uSpanL_polyTime.comp (g := fun q : (γ × ℕ) × ℕ => (o q.1.1, q.1.2))
        (ho'.prod ((snd _ _).comp (fst _ _)))
    have hmap : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
        (uSpanL (o q.1.1) q.1.2).map (mulVecF (p q.1.1) (d q.1.1) (M q.1.1)))
        (encPair (encPair enc encUnary) encUnary) (encList QTMTInst.encFVec) :=
      mapWithInput (f := fun (q : (γ × ℕ) × ℕ) v => mulVecF (p q.1.1) (d q.1.1) (M q.1.1) v) hU2
        (mulVecF_polyTime' (hp'.comp (fst _ _)) (hd'.comp (fst _ _)) (hM'.comp (fst _ _))
          (snd _ _))
    exact spanEqL_polyTime.comp (g := fun q : (γ × ℕ) × ℕ => ((p q.1.1, d q.1.1),
      uSpanL (o q.1.1) q.2, (uSpanL (o q.1.1) q.1.2).map (mulVecF (p q.1.1) (d q.1.1) (M q.1.1))))
      ((hp'.prod hd').prod (hU1.prod hmap))
  have hfind : ComputableInPolyTime (fun q : γ × ℕ =>
      ((List.range (FlagOut.t (o q.1))).find? fun s' =>
        spanEqL (p q.1) (d q.1) (uSpanL (o q.1) s')
          ((uSpanL (o q.1) q.2).map (mulVecF (p q.1) (d q.1) (M q.1)))).getD 0)
      (encPair enc encUnary) encUnary :=
    optionGetDWithInput (findWith (test := fun q : (γ × ℕ) × ℕ =>
        spanEqL (p q.1.1) (d q.1.1) (uSpanL (o q.1.1) q.2)
          ((uSpanL (o q.1.1) q.1.2).map (mulVecF (p q.1.1) (d q.1.1) (M q.1.1))))
      htest id' (range.comp (ht.comp (fst _ _)))) (const 0)
  unfold blkPerm blkImgL
  exact mapWithInput (f := fun x s => ((List.range (FlagOut.t (o x))).find? fun s' =>
      spanEqL (p x) (d x) (uSpanL (o x) s')
        ((uSpanL (o x) s).map (mulVecF (p x) (d x) (M x)))).getD 0)
    (range.comp ht) hfind

/-! ### Generic pieces -/

theorem pairL_polyTime' {N : γ → ℕ} {l1 l2 : γ → List ℕ}
    (hN : ComputableInPolyTime N enc encUnary) (h1 : ComputableInPolyTime l1 enc (encList encUnary))
    (h2 : ComputableInPolyTime l2 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => pairL (N x) (l1 x) (l2 x)) enc (encList encUnary) :=
  (by unfold pairL; polytime : ComputableInPolyTime (fun q : ℕ × List ℕ × List ℕ =>
    pairL q.1 q.2.1 q.2.2) (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
    (encList encUnary)).comp (g := fun x => (N x, l1 x, l2 x)) (hN.prod (h1.prod h2))

theorem allVecs_polyTime' {p a b : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => allVecs (p x) (a x) (b x)) enc (encList QTMTInst.encFVec) :=
  (by polytime : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ => allVecs t.1 t.2.1 t.2.2)
    (encPair encUnary (encPair encUnary encUnary)) (encList QTMTInst.encFVec)).comp
    (g := fun x => (p x, a x, b x)) (hp.prod (ha.prod hb))

theorem vecPermL_polyTime' {p d b : γ → ℕ} {M : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hM : ComputableInPolyTime M enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => vecPermL (p x) (d x) (b x) (M x)) enc (encList encUnary) :=
  LCLinks.vecPermL_polyTime.comp (g := fun x => (p x, d x, b x, M x))
    (hp.prod (hd.prod (hb.prod hM)))

theorem normF_polyTime' {p d : γ → ℕ} {M : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hM : ComputableInPolyTime M enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => normF (p x) (d x) (M x)) enc QTMTInst.encFMat :=
  LCLinks.normF_polyTime.comp (g := fun x => ((p x, d x), M x)) ((hp.prod hd).prod hM)

theorem permGrp_polyTime' {m : γ → ℕ} {gens : γ → List (List ℕ)}
    (hm : ComputableInPolyTime m enc encUnary) (hg : ComputableInPolyTime gens enc encPermLs) :
    ComputableInPolyTime (fun x => (⟨m x, gens x⟩ : PermGrp)) enc PermGrp.enc := by
  have h : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
      PermGrp.enc :=
    of_eq fun _ => by rw [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact h.comp (g := fun x => (m x, gens x)) (hm.prod hg)

theorem addU_polyTime' {a b : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => a x + b x) enc encUnary :=
  (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + q.2) (encPair encUnary encUnary)
    encUnary).comp (g := fun x => (a x, b x)) (ha.prod hb)

/-! ### The block basis and the block matrices -/

theorem basL_polyTime' {p d s : γ → ℕ} {o : γ → FlagOut}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (ho : ComputableInPolyTime o enc encFlagOut) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x => basL (p x) (d x) (o x) (s x)) enc
      (encList QTMTInst.encFVec) := by
  unfold basL
  exact Alg.selB_polyTime' (L := fun x => lSpanL (o x) (s x)) (Ω := fun x => uSpanL (o x) (s x))
    hp hd (lSpanL_polyTime.comp (g := fun x => (o x, s x)) (ho.prod hs))
    (uSpanL_polyTime.comp (g := fun x => (o x, s x)) (ho.prod hs))

theorem blkMatL_polyTime' {p d : γ → ℕ} {bas Lsp : γ → List FVec} {M : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hbas : ComputableInPolyTime bas enc (encList QTMTInst.encFVec))
    (hL : ComputableInPolyTime Lsp enc (encList QTMTInst.encFVec))
    (hM : ComputableInPolyTime M enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => blkMatL (p x) (d x) (bas x) (Lsp x) (M x)) enc
      QTMTInst.encFMat := by
  -- the coordinates of `M bas_k`, as a function of `((x, l), k)`
  have hv : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
      velt (Alg.coefs (p q.1.1) (d q.1.1) (Lsp q.1.1) (bas q.1.1)
        (mulVecF (p q.1.1) (d q.1.1) (M q.1.1) ((bas q.1.1).getD q.2 []))) q.1.2)
      (encPair (encPair enc encUnary) encUnary) encUnary := by
    have h11 : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => q.1.1)
        (encPair (encPair enc encUnary) encUnary) enc := (fst _ _).comp (fst _ _)
    have hp' := hp.comp h11
    have hd' := hd.comp h11
    have hbas' := hbas.comp h11
    have hL' := hL.comp h11
    have hM' := hM.comp h11
    have hbk : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => (bas q.1.1).getD q.2 [])
        (encPair (encPair enc encUnary) encUnary) QTMTInst.encFVec :=
      listGetDWithInput hbas' (snd _ _) []
    exact velt_polyTime' (Alg.coefs_polyTime' hp' hd' hL' hbas'
      (mulVecF_polyTime' hp' hd' hM' hbk)) ((snd _ _).comp (fst _ _))
  have hsing : ComputableInPolyTime (fun a : ℕ => [a]) encUnary QTMTInst.encElt := by
    polytime
  have hent := hsing.comp hv
  have hrow : ComputableInPolyTime (fun q : γ × ℕ => (List.range (bas q.1).length).map fun k =>
      [velt (Alg.coefs (p q.1) (d q.1) (Lsp q.1) (bas q.1)
        (mulVecF (p q.1) (d q.1) (M q.1) ((bas q.1).getD k []))) q.2])
      (encPair enc encUnary) QTMTInst.encFVec :=
    mapWithInput (f := fun (q : γ × ℕ) (k : ℕ) => [velt (Alg.coefs (p q.1) (d q.1) (Lsp q.1)
        (bas q.1) (mulVecF (p q.1) (d q.1) (M q.1) ((bas q.1).getD k []))) q.2])
      (range.comp ((length_list _).comp (hbas.comp (fst _ _)))) hent
  unfold blkMatL
  exact mapWithInput (f := fun (x : γ) (l : ℕ) => (List.range (bas x).length).map fun k =>
      [velt (Alg.coefs (p x) (d x) (Lsp x) (bas x)
        (mulVecF (p x) (d x) (M x) ((bas x).getD k []))) l])
    (range.comp ((length_list _).comp hbas)) hrow

end Compositional

/-! ### The block action -/

section Block

variable {ps : PermGrp × List ℕ → ElemsOut} {ord : PermGrp → ℕ}

theorem stabGrp_polyTime : ComputableInPolyTime stabGrp LargeCompInst.enc PermGrp.enc := by
  have hn1 := (length_list _).comp (allVecs_polyTime' p_polyTime d_polyTime budget_polyTime)
  have ht := LC.t_polyTime.comp LC.flag_polyTime
  have hgens := mapWithInput (f := fun (J : LargeCompInst) M =>
      pairL (allVecs J.base.p J.base.d J.base.budget).length
        (vecPermL J.base.p J.base.d J.base.budget M) (blkPerm J.base.p J.base.d J.flag M))
    gens_polyTime
    (pairL_polyTime' (hn1.comp (fst _ _))
      (vecPermL_polyTime' (p_polyTime.comp (fst _ _)) (d_polyTime.comp (fst _ _))
        (budget_polyTime.comp (fst _ _)) (snd _ _))
      (blkPerm_polyTime' (p_polyTime.comp (fst _ _)) (d_polyTime.comp (fst _ _))
        (LC.flag_polyTime.comp (fst _ _)) (snd _ _)))
  exact permGrp_polyTime' (addU_polyTime' hn1 ht) hgens

theorem stabLifts_polyTime
    (hps : ComputableInPolyTime ps (encPair PermGrp.enc (encList encUnary)) encElemsOut) :
    ComputableInPolyTime (fun x : LargeCompInst × ℕ => stabLifts ps x.1 x.2)
      (encPair LargeCompInst.enc encUnary) (encList QTMTInst.encFMat) := by
  have hp := p_polyTime.comp (fst LargeCompInst.enc encUnary)
  have hd := d_polyTime.comp (fst LargeCompInst.enc encUnary)
  have hbd := budget_polyTime.comp (fst LargeCompInst.enc encUnary)
  have hn1 := (length_list _).comp (allVecs_polyTime' hp hd hbd)
  have hpt : ComputableInPolyTime (fun x : LargeCompInst × ℕ =>
      [(allVecs x.1.base.p x.1.base.d x.1.base.budget).length + x.2])
      (encPair LargeCompInst.enc encUnary) (encList encUnary) :=
    (by polytime : ComputableInPolyTime (fun a : ℕ => [a]) encUnary (encList encUnary)).comp
      (addU_polyTime' hn1 (snd _ _))
  have hP := (snd _ _).comp (hps.comp ((stabGrp_polyTime.comp (fst _ _)).prod hpt))
  have hraw := LCLinks.matOpsF_evalL_polyTime.comp (g := fun x : LargeCompInst × ℕ =>
    (((x.1.base.p, x.1.base.d), x.1.base.gens),
      (ps (stabGrp x.1, [(allVecs x.1.base.p x.1.base.d x.1.base.budget).length + x.2])).2))
    (((hp.prod hd).prod (gens_polyTime.comp (fst _ _))).prod hP)
  unfold stabLifts
  exact mapWithInput (f := fun (x : LargeCompInst × ℕ) M => normF x.1.base.p x.1.base.d M) hraw
    (normF_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _)) (snd _ _))

theorem blkMats_polyTime
    (hps : ComputableInPolyTime ps (encPair PermGrp.enc (encList encUnary)) encElemsOut) :
    ComputableInPolyTime (fun x : LargeCompInst × ℕ => blkMats ps x.1 x.2)
      (encPair LargeCompInst.enc encUnary) (encList QTMTInst.encFMat) := by
  have hp := p_polyTime.comp (fst LargeCompInst.enc encUnary)
  have hd := d_polyTime.comp (fst LargeCompInst.enc encUnary)
  have ho := LC.flag_polyTime.comp (fst LargeCompInst.enc encUnary)
  have hbas := basL_polyTime' hp hd ho (snd _ _)
  have hL := lSpanL_polyTime.comp (g := fun x : LargeCompInst × ℕ => (x.1.flag, x.2))
    (ho.prod (snd _ _))
  unfold blkMats
  exact mapWithInput (f := fun (x : LargeCompInst × ℕ) M => blkMatL x.1.base.p x.1.base.d
      (basL x.1.base.p x.1.base.d x.1.flag x.2) (lSpanL x.1.flag x.2) M) (stabLifts_polyTime hps)
    (blkMatL_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _)) (hbas.comp (fst _ _))
      (hL.comp (fst _ _)) (snd _ _))

theorem blkGrp_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p n b : γ → ℕ}
    {mats : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hmats : ComputableInPolyTime mats enc (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun x => blkGrp (p x) (n x) (b x) (mats x)) enc PermGrp.enc := by
  unfold blkGrp
  exact permGrp_polyTime' ((length_list _).comp (allVecs_polyTime' hp hn hb))
    (mapWithInput (f := fun x M => vecPermL (p x) (n x) (b x) M) hmats
      (vecPermL_polyTime' (hp.comp (fst _ _)) (hn.comp (fst _ _)) (hb.comp (fst _ _)) (snd _ _)))

/-- **`blockAlg` runs in polynomial time.** -/
theorem blockAlg_polyTime
    (hps : ComputableInPolyTime ps (encPair PermGrp.enc (encList encUnary)) encElemsOut)
    (hord : ComputableInPolyTime ord PermGrp.enc encNat) :
    ComputableInPolyTime (blockAlg ps ord) (encPair LargeCompInst.enc encUnary) encBlockOut := by
  have hp := p_polyTime.comp (fst LargeCompInst.enc encUnary)
  have hd := d_polyTime.comp (fst LargeCompInst.enc encUnary)
  have hbd := budget_polyTime.comp (fst LargeCompInst.enc encUnary)
  have ho := LC.flag_polyTime.comp (fst LargeCompInst.enc encUnary)
  have hbas := basL_polyTime' hp hd ho (snd _ _)
  have hmats := blkMats_polyTime hps
  have hgrp := blkGrp_polyTime' hp ((length_list _).comp hbas) hbd hmats
  have hord' := hord.comp (g := fun x : LargeCompInst × ℕ => blkGrp x.1.base.p
    (basL x.1.base.p x.1.base.d x.1.flag x.2).length x.1.base.budget (blkMats ps x.1 x.2)) hgrp
  unfold blockAlg
  exact hbas.prod ((stabLifts_polyTime hps).prod (hmats.prod hord'))

end Block

/-! ### The lifts -/

section Lift

variable {mem : PermGrp × List ℕ → Option SLP}

/-- The encoding of the inputs of one lift. -/
noncomputable abbrev encQY : ((LargeCompInst × ℕ) × BlockOut) × FMat ↪ List Bool :=
  encPair (encPair (encPair LargeCompInst.enc encUnary) encBlockOut) QTMTInst.encFMat

theorem liftOne_polyTime
    (hmem : ComputableInPolyTime mem (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (fun z : ((LargeCompInst × ℕ) × BlockOut) × FMat => liftOne mem z.1 z.2)
      encQY QTMTInst.encFMat := by
  have hJ : ComputableInPolyTime (fun z : ((LargeCompInst × ℕ) × BlockOut) × FMat => z.1.1.1)
      encQY LargeCompInst.enc := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hb : ComputableInPolyTime (fun z : ((LargeCompInst × ℕ) × BlockOut) × FMat => z.1.2)
      encQY encBlockOut := (snd _ _).comp (fst _ _)
  have hp := p_polyTime.comp hJ
  have hd := d_polyTime.comp hJ
  have hbd := budget_polyTime.comp hJ
  have hn : ComputableInPolyTime (fun z : ((LargeCompInst × ℕ) × BlockOut) × FMat =>
      z.1.2.1.length) encQY encUnary := (length_list _).comp ((fst _ _).comp hb)
  have hlifts : ComputableInPolyTime (fun z : ((LargeCompInst × ℕ) × BlockOut) × FMat =>
      z.1.2.2.1) encQY (encList QTMTInst.encFMat) := (fst _ _).comp ((snd _ _).comp hb)
  have hmats : ComputableInPolyTime (fun z : ((LargeCompInst × ℕ) × BlockOut) × FMat =>
      z.1.2.2.2.1) encQY (encList QTMTInst.encFMat) :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hb))
  have hgrp := blkGrp_polyTime' hp hn hbd hmats
  have hσ := vecPermL_polyTime' hp hn hbd (snd _ _)
  have hm := hmem.comp (g := fun z : ((LargeCompInst × ℕ) × BlockOut) × FMat =>
    (blkGrp z.1.1.1.base.p z.1.2.1.length z.1.1.1.base.budget z.1.2.2.2.1,
      vecPermL z.1.1.1.base.p z.1.2.1.length z.1.1.1.base.budget z.2)) (hgrp.prod hσ)
  have hP := optionGetDWithInput hm (const (⟨[], []⟩ : SLP))
  have hev := LCLinks.matOpsF_evalL_polyTime.comp
    (g := fun z : ((LargeCompInst × ℕ) × BlockOut) × FMat =>
      (((z.1.1.1.base.p, z.1.1.1.base.d), z.1.2.2.1),
        (mem (blkGrp z.1.1.1.base.p z.1.2.1.length z.1.1.1.base.budget z.1.2.2.2.1,
          vecPermL z.1.1.1.base.p z.1.2.1.length z.1.1.1.base.budget z.2)).getD ⟨[], []⟩))
    (((hp.prod hd).prod hlifts).prod hP)
  have hget := listGetDWithInput hev (const 0) []
  unfold liftOne
  exact normF_polyTime' hp hd hget

/-- **`liftAlg` runs in polynomial time.** -/
theorem liftAlg_polyTime
    (hmem : ComputableInPolyTime mem (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (liftAlg mem)
      (encPair (encPair (encPair LargeCompInst.enc encUnary) encBlockOut)
        (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat) := by
  unfold liftAlg
  exact mapWithInput (f := fun (x : ((LargeCompInst × ℕ) × BlockOut) × List FMat) y =>
    liftOne mem x.1 y) (snd _ _) ((liftOne_polyTime hmem).comp
      (g := fun z : (((LargeCompInst × ℕ) × BlockOut) × List FMat) × FMat => (z.1.1, z.2))
      (((fst _ _).comp (fst _ _)).prod (snd _ _)))

end Lift

end GroupIso.MatrixGroup.W3Local
