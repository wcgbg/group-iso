import GroupIso.MTC.Alg.Deg1Defs

/-!
# The degree-1 quotient tensor module transporter: polynomial time of the reduction

`deg1Red_polyTime`: the reduction `deg1Red` of `Deg1Defs.lean` is polynomial-time. The loops
(`sumL`, `powE`, `frobE`, `flagStep`) have states of bounded growth.
-/

namespace GroupIso.MTC.Alg

open Turing.MultiTapeTM GroupIso.FqLA ComputableInPolyTime

/-! ### Folds -/

theorem sumStep_polyTime : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => sumStep q.1.1 q.1.2 q.2)
    (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold sumStep; polytime

theorem sumL_polyTime : ComputableInPolyTime sumL (encList encUnary) encUnary := by
  have hgrowth : PolyBounded (fun l : List ℕ => (encList encUnary l).length)
      (fun l => (encList encUnary l).length) := PolyBounded.self
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (encP := encUnary) (par := fun _ => 0) (step := sumStep) (const 0) id' (const 0)
    sumStep_polyTime hgrowth fun l acc a ha => by
      simp only [encUnary_apply, List.length_replicate, sumStep]
      have := le_length_encList_unary ha
      omega

theorem length_encFElt_mulE (F : FieldPres) (a b : FElt) :
    (encFElt (mulE F a b)).length ≤ (F.poly.length - 1) * (2 * F.p + 1) := by
  obtain ⟨e', he'⟩ : ∃ e', mulE F a b = rd F e' := by
    rw [mulE]
    induction a.reverse using List.reverseRecOn with
    | nil => exact ⟨_, rfl⟩
    | append_singleton l c _ => rw [List.foldl_append]; exact ⟨_, rfl⟩
  rw [he']
  exact length_encFElt_rd F e'

theorem fieldBound_polyBounded {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) :
    PolyBounded (fun x => (encIn x).length) (fun x => ((poly x).length - 1) * (2 * p x + 1)) :=
  (unary_mul' (unary_sub' ((length_list _).comp' hpoly) (const 1))
    (unary_add' (unary_mul' (const 2) hp) (const 1))).polyBounded

theorem powE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt × ℕ => powE ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encFElt encUnary)) encFElt := by
  have hstep : ComputableInPolyTime (fun q : (((ℕ × List ℕ) × FElt) × FElt) × ℕ =>
      powStepP q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encField encFElt) encFElt) encUnary) encFElt := by
    unfold powStepP; polytime
  have hpar : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × ℕ => ((x.1.1, x.1.2), x.2.1))
      (encPair encField (encPair encFElt encUnary)) (encPair encField encFElt) := by polytime
  have hinit : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × ℕ => rd ⟨x.1.1, x.1.2⟩ [1])
      (encPair encField (encPair encFElt encUnary)) encFElt := by polytime
  have hlist : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × ℕ => List.range x.2.2)
      (encPair encField (encPair encFElt encUnary)) (encList encUnary) := by polytime
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (encB := encFElt)
    (encP := encPair encField encFElt) hpar hlist hinit hstep
    (fieldBound_polyBounded (fst _ _).fst' (fst _ _).snd')
    fun x acc k _ => (length_encFElt_mulE ⟨x.1.1, x.1.2⟩ acc x.2.1).trans (Nat.le_add_left _ _)

theorem length_encFElt_powE (F : FieldPres) (e : FElt) (k : ℕ) :
    (encFElt (powE F e k)).length ≤ (F.poly.length - 1) * (2 * F.p + 1) := by
  rw [powE]
  induction (List.range k) using List.reverseRecOn with
  | nil => exact length_encFElt_rd F _
  | append_singleton l c _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact length_encFElt_mulE _ _ _

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem powE_polyTime' {p : α → ℕ} {poly : α → List ℕ} {e : α → FElt} {k : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (he : ComputableInPolyTime e encIn encFElt) (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => powE ⟨p x, poly x⟩ (e x) (k x)) encIn encFElt :=
  powE_polyTime.comp (g := fun x => ((p x, poly x), e x, k x)) ((hp.prod hpoly).prod (he.prod hk))

end Compositional

theorem frobE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt × ℕ => frobE ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encFElt encUnary)) encFElt := by
  have hstep : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × FElt) × ℕ =>
      frobStepP q.1.1 q.1.2 q.2)
      (encPair (encPair encField encFElt) encUnary) encFElt := by
    unfold frobStepP
    exact powE_polyTime' (fst _ _).fst'.fst' (fst _ _).fst'.snd' (fst _ _).snd'
      (fst _ _).fst'.fst'
  have hinit : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × ℕ => rd ⟨x.1.1, x.1.2⟩ x.2.1)
      (encPair encField (encPair encFElt encUnary)) encFElt := by polytime
  have hlist : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × ℕ => List.range x.2.2)
      (encPair encField (encPair encFElt encUnary)) (encList encUnary) := by polytime
  have hpar : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × ℕ => (x.1.1, x.1.2))
      (encPair encField (encPair encFElt encUnary)) encField := by polytime
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (encB := encFElt)
    (encP := encField) hpar hlist hinit hstep
    (fieldBound_polyBounded (fst _ _).fst' (fst _ _).snd')
    fun x acc k _ => (length_encFElt_powE ⟨x.1.1, x.1.2⟩ acc x.1.1).trans (Nat.le_add_left _ _)

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem frobE_polyTime' {p : α → ℕ} {poly : α → List ℕ} {e : α → FElt} {r : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (he : ComputableInPolyTime e encIn encFElt) (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => frobE ⟨p x, poly x⟩ (e x) (r x)) encIn encFElt :=
  frobE_polyTime.comp (g := fun x => ((p x, poly x), e x, r x)) ((hp.prod hpoly).prod (he.prod hr))

@[fun_prop]
theorem sumL_polyTime' {l : α → List ℕ} (hl : ComputableInPolyTime l encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => sumL (l x)) encIn encUnary :=
  sumL_polyTime.comp hl

@[fun_prop]
theorem kernel_polyTime'' {p : α → ℕ} {poly : α → List ℕ} {n m : α → ℕ} {A : α → FMat}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn encFMat) :
    ComputableInPolyTime (fun x => kernel ⟨p x, poly x⟩ (n x) (m x) (A x)) encIn
      (encList encFVec) :=
  kernel_polyTime' hp hpoly hn hm hA

end Compositional

theorem transposeL_polyTime : ComputableInPolyTime (fun x : ℕ × FMat => transposeL x.1 x.2)
    (encPair encUnary encFMat) encFMat := by
  unfold transposeL; polytime

theorem factorL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × (Bool × ℕ) × FMat =>
      factorL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1.1 x.2.2.1.2 x.2.2.2)
    (encPair encField (encPair encUnary (encPair (encPair encBool encUnary) encFMat))) encFMat := by
  have ht := transposeL_polyTime
  unfold factorL
  polytime

/-- Summands as tuples. -/
abbrev encComp : List (ℕ × Bool × ℕ) ↪ List Bool :=
  encList (encPair encUnary (encPair encBool encUnary))

theorem cdimL_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (ℕ × Bool × ℕ) => cdimL x.1 x.2)
    (encPair (encList encUnary) encComp) encUnary := by
  have hlen : ComputableInPolyTime (fun x : List ℕ × List (ℕ × Bool × ℕ) => x.2.length)
      (encPair (encList encUnary) encComp) encUnary := (length_list _).comp' (snd _ _)
  have hhead : ComputableInPolyTime (fun x : List ℕ × List (ℕ × Bool × ℕ) =>
      (x.2.headD (0, false, 0)).1) (encPair (encList encUnary) encComp) encUnary :=
    (listHeadDWithInput (snd _ _) (const (0, false, 0))).fst'
  have h := ComputableInPolyTime.ite (unary_lt' hlen (const 1)) (const 1)
    (ComputableInPolyTime.ite (unary_lt' hlen (const 2))
      (listGetDWithInput (fst _ _) hhead 0) (const 0))
  convert h using 1
  funext x
  simp only [cdimL, decide_eq_true_eq]

/-- Shapes as tuples. -/
abbrev encShapeT : ShapeT ↪ List Bool := encList encComp

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem cdimL_polyTime' {dims : α → List ℕ} {c : α → List (ℕ × Bool × ℕ)}
    (hdims : ComputableInPolyTime dims encIn (encList encUnary))
    (hc : ComputableInPolyTime c encIn encComp) :
    ComputableInPolyTime (fun x => cdimL (dims x) (c x)) encIn encUnary :=
  cdimL_polyTime.comp (g := fun x => (dims x, c x)) (hdims.prod hc)

theorem offL_polyTime' {dims : α → List ℕ} {shape : α → ShapeT} {k : α → ℕ}
    (hdims : ComputableInPolyTime dims encIn (encList encUnary))
    (hshape : ComputableInPolyTime shape encIn encShapeT)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => offL (dims x) (shape x) (k x)) encIn encUnary := by
  unfold offL
  exact sumL_polyTime' (mapWithInput (f := fun x c => cdimL (dims x) c)
    (listTakeWithInput hshape hk) (cdimL_polyTime' (hdims.comp' (fst _ _)) (snd _ _)))

theorem dimL_polyTime' {dims : α → List ℕ} {shape : α → ShapeT}
    (hdims : ComputableInPolyTime dims encIn (encList encUnary))
    (hshape : ComputableInPolyTime shape encIn encShapeT) :
    ComputableInPolyTime (fun x => dimL (dims x) (shape x)) encIn encUnary :=
  offL_polyTime' hdims hshape ((length_list _).comp' hshape)

variable {p : α → ℕ} {poly : α → List ℕ} (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

theorem compApplyL_polyTime' {dims : α → List ℕ} {rep : α → List FMat}
    {c : α → List (ℕ × Bool × ℕ)} {v : α → FVec}
    (hdims : ComputableInPolyTime dims encIn (encList encUnary))
    (hrep : ComputableInPolyTime rep encIn (encList encFMat))
    (hc : ComputableInPolyTime c encIn encComp) (hv : ComputableInPolyTime v encIn encFVec) :
    ComputableInPolyTime (fun x => compApplyL ⟨p x, poly x⟩ (dims x) (rep x) (c x) (v x)) encIn
      encFVec := by
  have hlen : ComputableInPolyTime (fun x => (c x).length) encIn encUnary :=
    (length_list _).comp' hc
  have hhd : ComputableInPolyTime (fun x => (c x).headD (0, false, 0)) encIn
      (encPair encUnary (encPair encBool encUnary)) := listHeadDWithInput hc (const _)
  have hn : ComputableInPolyTime (fun x => (dims x).getD ((c x).headD (0, false, 0)).1 0) encIn
      encUnary := listGetDWithInput hdims hhd.fst' 0
  have hfac := factorL_polyTime.comp (g := fun x => ((p x, poly x),
    (dims x).getD ((c x).headD (0, false, 0)).1 0,
    (((c x).headD (0, false, 0)).2.1, ((c x).headD (0, false, 0)).2.2),
    (rep x).getD ((c x).headD (0, false, 0)).1 []))
    ((hp.prod hpoly).prod (hn.prod ((hhd.snd'.fst'.prod hhd.snd'.snd').prod
      (listGetDWithInput hrep hhd.fst' []))))
  have h := ComputableInPolyTime.ite (unary_lt' hlen (const 1))
    (cons' (rd_polyTime' hp hpoly (listGetDWithInput hv (const 0) [])) (const []))
    (ComputableInPolyTime.ite (unary_lt' hlen (const 2))
      (mulVecR_polyTime' hp hpoly hn hn hfac hv) (const []))
  convert h using 1
  funext x
  simp only [compApplyL, decide_eq_true_eq]
  rfl

theorem applyL_polyTime' {dims : α → List ℕ} {shape : α → ShapeT} {rep : α → List FMat}
    {z : α → FVec}
    (hdims : ComputableInPolyTime dims encIn (encList encUnary))
    (hshape : ComputableInPolyTime shape encIn encShapeT)
    (hrep : ComputableInPolyTime rep encIn (encList encFMat))
    (hz : ComputableInPolyTime z encIn encFVec) :
    ComputableInPolyTime (fun x => applyL ⟨p x, poly x⟩ (dims x) (shape x) (rep x) (z x)) encIn
      encFVec := by
  have h1 := fst encIn encUnary
  have hk := snd encIn encUnary
  have hck : ComputableInPolyTime (fun q : α × ℕ => (shape q.1).getD q.2 [])
      (encPair encIn encUnary) encComp := listGetDWithInput (hshape.comp' h1) hk []
  unfold applyL
  exact flatMapWithInput (range.comp' ((length_list _).comp' hshape))
    (compApplyL_polyTime' (hp.comp' h1) (hpoly.comp' h1) (hdims.comp' h1) (hrep.comp' h1) hck
      (listTakeWithInput (listDropWithInput (hz.comp' h1)
        (offL_polyTime' (hdims.comp' h1) (hshape.comp' h1) hk))
        (cdimL_polyTime' (hdims.comp' h1) hck)))

theorem lamQ_polyTime' {D : α → ℕ} {cp bP : α → List FVec} {y : α → FVec}
    (hD : ComputableInPolyTime D encIn encUnary)
    (hcp : ComputableInPolyTime cp encIn (encList encFVec))
    (hbP : ComputableInPolyTime bP encIn (encList encFVec))
    (hy : ComputableInPolyTime y encIn encFVec) :
    ComputableInPolyTime (fun x => lamQ ⟨p x, poly x⟩ (D x) (cp x) (bP x) (y x)) encIn encFVec := by
  have hcat := listAppend' hcp hbP
  unfold lamQ
  exact lamL_polyTime' hp hpoly hD ((length_list _).comp' hcat) ((length_list _).comp' hcp)
    (colsToMat_polyTime' hD hcat) hy

theorem lbarL_polyTime' {dims : α → List ℕ} {shape : α → ShapeT} {cp bP : α → List FVec}
    {rep : α → List FMat}
    (hdims : ComputableInPolyTime dims encIn (encList encUnary))
    (hshape : ComputableInPolyTime shape encIn encShapeT)
    (hcp : ComputableInPolyTime cp encIn (encList encFVec))
    (hbP : ComputableInPolyTime bP encIn (encList encFVec))
    (hrep : ComputableInPolyTime rep encIn (encList encFMat)) :
    ComputableInPolyTime (fun x => lbarL ⟨p x, poly x⟩ (dims x) (shape x) (cp x) (bP x) (rep x))
      encIn encFMat := by
  have h1 := fst encIn encUnary
  have hl := snd encIn encUnary
  have hcol := lamQ_polyTime' (hp.comp' h1) (hpoly.comp' h1)
    (dimL_polyTime' (hdims.comp' h1) (hshape.comp' h1)) (hcp.comp' h1) (hbP.comp' h1)
    (applyL_polyTime' (hp.comp' h1) (hpoly.comp' h1) (hdims.comp' h1) (hshape.comp' h1)
      (hrep.comp' h1) (listGetDWithInput (hcp.comp' h1) hl []))
  unfold lbarL
  exact colsToMat_polyTime' ((length_list _).comp' hcp)
    (mapWithInput (range.comp' ((length_list _).comp' hcp)) hcol)

theorem meetL_polyTime' {D a : α → ℕ} {B : α → List FVec}
    (hD : ComputableInPolyTime D encIn encUnary) (ha : ComputableInPolyTime a encIn encUnary)
    (hB : ComputableInPolyTime B encIn (encList encFVec)) :
    ComputableInPolyTime (fun x => meetL ⟨p x, poly x⟩ (D x) (a x) (B x)) encIn
      (encList encFVec) := by
  have hcut : ComputableInPolyTime (fun x => cutL (D x) (a x) (B x)) encIn encFMat := by
    have h1 := fst encIn encUnary
    have hi := snd encIn encUnary
    have g1 := fst (encPair encIn encUnary) encUnary
    have hl := snd (encPair encIn encUnary) encUnary
    unfold cutL
    exact mapWithInput (range.comp' (unary_sub' hD ha))
      (mapWithInput (f := fun (q : α × ℕ) (l : ℕ) => entry (B q.1) l (a q.1 + q.2))
        (range.comp' ((length_list _).comp' (hB.comp' h1)))
        (entry_polyTime' ((hB.comp' h1).comp' g1) hl (unary_add' ((ha.comp' h1).comp' g1)
          (hi.comp' g1))))
  have hlen := (length_list _).comp' hB
  have h1 := fst encIn encFVec
  unfold meetL
  exact mapWithInput (kernel_polyTime'' hp hpoly (unary_sub' hD ha) hlen hcut)
    (mulVecR_polyTime' (hp.comp' h1) (hpoly.comp' h1) (hD.comp' h1) (hlen.comp' h1)
      (colsToMat_polyTime' (hD.comp' h1) (hB.comp' h1)) (snd _ _))

theorem rawFlagL_polyTime' {dims : α → List ℕ} {shape : α → ShapeT} {N cp bP : α → List FVec}
    {k : α → ℕ}
    (hdims : ComputableInPolyTime dims encIn (encList encUnary))
    (hshape : ComputableInPolyTime shape encIn encShapeT)
    (hN : ComputableInPolyTime N encIn (encList encFVec))
    (hcp : ComputableInPolyTime cp encIn (encList encFVec))
    (hbP : ComputableInPolyTime bP encIn (encList encFVec))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => rawFlagL ⟨p x, poly x⟩ (dims x) (shape x) (N x) (cp x) (bP x)
      (k x)) encIn (encList encFVec) := by
  have hD := dimL_polyTime' hdims hshape
  have h1 := fst encIn encFVec
  unfold rawFlagL
  exact mapWithInput (meetL_polyTime' hp hpoly hD (offL_polyTime' hdims hshape hk)
      (spanBasis_polyTime'' hp hpoly hD hN))
    (lamQ_polyTime' (hp.comp' h1) (hpoly.comp' h1) (hD.comp' h1) (hcp.comp' h1) (hbP.comp' h1)
      (snd _ _))

end Compositional

/-! ### The flag -/

theorem flagStepP_polyTime : ComputableInPolyTime
    (fun q : (((ℕ × List ℕ) × ℕ) × (List FVec × List (List FVec))) × List FVec =>
      flagStepP q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encField encUnary) (encPair (encList encFVec)
      (encList (encList encFVec)))) (encList encFVec))
    (encPair (encList encFVec) (encList (encList encFVec))) := by
  have h1 := fst (encPair (encPair encField encUnary) (encPair (encList encFVec)
      (encList (encList encFVec)))) (encList encFVec)
  have hv := snd (encPair (encPair encField encUnary) (encPair (encList encFVec)
      (encList (encList encFVec)))) (encList encFVec)
  have g1 := fst (encPair (encPair (encPair encField encUnary) (encPair (encList encFVec)
      (encList (encList encFVec)))) (encList encFVec)) encFVec
  have hall : ComputableInPolyTime (fun q : (((ℕ × List ℕ) × ℕ) × (List FVec ×
      List (List FVec))) × List FVec => q.2.all (memSpan ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.1.2 q.1.2.1))
      (encPair (encPair (encPair encField encUnary) (encPair (encList encFVec)
        (encList (encList encFVec)))) (encList encFVec)) encBool :=
    allWithInput hv (memSpan_polyTime' (h1.fst'.fst'.fst'.comp' g1) (h1.fst'.fst'.snd'.comp' g1)
      (h1.fst'.snd'.comp' g1) (h1.snd'.fst'.comp' g1) (snd _ _))
  have h := ComputableInPolyTime.ite hall h1.snd' (hv.prod (listAppend' h1.snd'.snd'
    (cons' hv (const []))))
  convert h using 1
  funext q
  rfl

theorem length_flagStepP_le (par : (ℕ × List ℕ) × ℕ) (st : List FVec × List (List FVec))
    (vs : List FVec) :
    (encPair (encList encFVec) (encList (encList encFVec)) (flagStepP par st vs)).length ≤
      (encPair (encList encFVec) (encList (encList encFVec)) st).length +
        (4 * (encList encFVec vs).length + 1) := by
  unfold flagStepP flagStep
  split
  · omega
  · simp only [length_encPair, length_encList, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil] at *
    omega

theorem flagL_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × List ℕ × ShapeT) × List FVec × List FVec × List FVec =>
      flagL ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encPair encField (encPair (encList encUnary) encShapeT))
      (encPair (encList encFVec) (encPair (encList encFVec) (encList encFVec))))
    (encList (encList encFVec)) := by
  have h1 := fst (encPair (encPair encField (encPair (encList encUnary) encShapeT))
      (encPair (encList encFVec) (encPair (encList encFVec) (encList encFVec)))) encUnary
  have hk := snd (encPair (encPair encField (encPair (encList encUnary) encShapeT))
      (encPair (encList encFVec) (encPair (encList encFVec) (encList encFVec)))) encUnary
  have hlist : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × List ℕ × ShapeT) × List FVec ×
      List FVec × List FVec => (List.range x.1.2.2.length).map fun k =>
        rawFlagL ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2 (k + 1))
      (encPair (encPair encField (encPair (encList encUnary) encShapeT))
        (encPair (encList encFVec) (encPair (encList encFVec) (encList encFVec))))
      (encList (encList encFVec)) :=
    mapWithInput (range.comp' ((length_list _).comp' (fst _ _).snd'.snd'))
      (rawFlagL_polyTime' h1.fst'.fst'.fst' h1.fst'.fst'.snd' h1.fst'.snd'.fst' h1.fst'.snd'.snd'
        h1.snd'.fst' h1.snd'.snd'.fst' h1.snd'.snd'.snd' (unary_add' hk (const 1)))
  have hpar : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × List ℕ × ShapeT) × List FVec ×
      List FVec × List FVec => ((x.1.1.1, x.1.1.2), x.2.2.1.length))
      (encPair (encPair encField (encPair (encList encUnary) encShapeT))
        (encPair (encList encFVec) (encPair (encList encFVec) (encList encFVec))))
      (encPair encField encUnary) :=
    (fst _ _).fst'.prod ((length_list _).comp' (snd _ _).snd'.fst')
  have hfold := foldlWith_of_bounded_growth (encA := encList encFVec)
    (encL := encList (encList encFVec)) (encB := encPair (encList encFVec)
      (encList (encList encFVec))) (encP := encPair encField encUnary) (step := flagStepP)
    hpar hlist (const ([], [])) flagStepP_polyTime
    (growth := fun x => 4 * (encList (encList encFVec) ((List.range x.1.2.2.length).map fun k =>
        rawFlagL ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2 (k + 1))).length + 1)
    (((PolyBounded.const 4).mul hlist.polyBounded_length).add (PolyBounded.const 1))
    fun x st vs hvs => (length_flagStepP_le _ st vs).trans (by
      have := length_le_encList_of_mem (encList encFVec) hvs
      omega)
  exact (snd _ _).comp hfold

/-! ### The reduction -/

/-- The tuple encoding of `QTMTInst`. -/
abbrev encQTup : QTMTInst.Tuple ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary))
    (encPair encUnary (encPair (encList (encList encUnary)) (encPair (encList encUnary)
      (encPair (encList (encList encFMat))
        (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
          (encPair (encList encFVec) (encPair (encList encFVec) (encPair (encList encFVec)
            (encPair encFVec (encPair encFVec encUnary))))))))))

/-- The reduction on tuples. -/
def deg1RedT (t : QTMTInst.Tuple) : ATInst.Tuple :=
  let F : FieldPres := ⟨t.1.1, t.1.2⟩
  let D := dimL t.2.2.2.1 t.2.2.2.2.2.1
  let cp := cplL F D t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.1
  let bP := spanBasis F D t.2.2.2.2.2.2.1
  (t.1, t.2.1, t.2.2.1, cp.length, t.2.2.2.2.1.map (lbarL F t.2.2.2.1 t.2.2.2.2.2.1 cp bP),
    (List.range t.2.2.1.length).map fun j => lamQ F D cp bP (t.2.2.2.2.2.2.2.2.1.getD j []),
    flagL F t.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.2.1 cp bP,
    lamQ F D cp bP t.2.2.2.2.2.2.2.2.2.1, lamQ F D cp bP t.2.2.2.2.2.2.2.2.2.2.1,
    sumL t.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2)

theorem deg1Red_eq (x : QTMTInst) :
    deg1Red x = ATInst.equivTuple.symm (deg1RedT (QTMTInst.equivTuple x)) := rfl

theorem deg1RedT_polyTime : ComputableInPolyTime deg1RedT encQTup encATTup := by
  have h1 := fst (encPair encUnary (encList encUnary)) (encPair encUnary (encPair
    (encList (encList encUnary)) (encPair (encList encUnary) (encPair (encList (encList encFMat))
      (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
        (encPair (encList encFVec) (encPair (encList encFVec) (encPair (encList encFVec)
          (encPair encFVec (encPair encFVec encUnary))))))))))
  have r := snd (encPair encUnary (encList encUnary)) (encPair encUnary (encPair
    (encList (encList encUnary)) (encPair (encList encUnary) (encPair (encList (encList encFMat))
      (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
        (encPair (encList encFVec) (encPair (encList encFVec) (encPair (encList encFVec)
          (encPair encFVec (encPair encFVec encUnary))))))))))
  have hp := h1.fst'
  have hpoly := h1.snd'
  have hdims := r.snd'.snd'.fst'
  have hreps := r.snd'.snd'.snd'.fst'
  have hshape := r.snd'.snd'.snd'.snd'.fst'
  have hP := r.snd'.snd'.snd'.snd'.snd'.fst'
  have hN := r.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hc := r.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hx := r.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hy := r.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hb := r.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'
  have hD := dimL_polyTime' hdims hshape
  have hcp := cplL_polyTime' hp hpoly hD hN hP
  have hbP := spanBasis_polyTime'' hp hpoly hD hP
  have g1 := fst encQTup (encList encFMat)
  have hL := mapWithInput (f := fun (t : QTMTInst.Tuple) (rep : List FMat) =>
      lbarL ⟨t.1.1, t.1.2⟩ t.2.2.2.1 t.2.2.2.2.2.1
        (cplL ⟨t.1.1, t.1.2⟩ (dimL t.2.2.2.1 t.2.2.2.2.2.1) t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.1)
        (spanBasis ⟨t.1.1, t.1.2⟩ (dimL t.2.2.2.1 t.2.2.2.2.2.1) t.2.2.2.2.2.2.1) rep) hreps
    (lbarL_polyTime' (hp.comp' g1) (hpoly.comp' g1) (hdims.comp' g1)
      (hshape.comp' g1) (hcp.comp' g1) (hbP.comp' g1) (snd _ _))
  have g2 := fst encQTup encFVec
  have g3 := fst encQTup encUnary
  have hcbar := mapWithInput (f := fun (t : QTMTInst.Tuple) (j : ℕ) =>
      lamQ ⟨t.1.1, t.1.2⟩ (dimL t.2.2.2.1 t.2.2.2.2.2.1)
        (cplL ⟨t.1.1, t.1.2⟩ (dimL t.2.2.2.1 t.2.2.2.2.2.1) t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.1)
        (spanBasis ⟨t.1.1, t.1.2⟩ (dimL t.2.2.2.1 t.2.2.2.2.2.1) t.2.2.2.2.2.2.1)
        (t.2.2.2.2.2.2.2.2.1.getD j [])) (range.comp' ((length_list _).comp' r.snd'.fst'))
    (lamQ_polyTime' (hp.comp' g3) (hpoly.comp' g3) (hD.comp' g3)
      (hcp.comp' g3) (hbP.comp' g3) (listGetDWithInput (hc.comp' g3) (snd _ _) []))
  have hflag := flagL_polyTime.comp (g := fun t : QTMTInst.Tuple =>
    ((t.1, t.2.2.2.1, t.2.2.2.2.2.1), t.2.2.2.2.2.2.2.1,
      cplL ⟨t.1.1, t.1.2⟩ (dimL t.2.2.2.1 t.2.2.2.2.2.1) t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.1,
      spanBasis ⟨t.1.1, t.1.2⟩ (dimL t.2.2.2.1 t.2.2.2.2.2.1) t.2.2.2.2.2.2.1))
    ((h1.prod (hdims.prod hshape)).prod (hN.prod (hcp.prod hbP)))
  exact h1.prod (r.fst'.prod (r.snd'.fst'.prod (((length_list _).comp' hcp).prod (hL.prod
    (hcbar.prod (hflag.prod ((lamQ_polyTime' hp hpoly hD hcp hbP hx).prod
      ((lamQ_polyTime' hp hpoly hD hcp hbP hy).prod ((sumL_polyTime' hdims).prod hb)))))))))

theorem deg1Red_polyTime : ComputableInPolyTime deg1Red QTMTInst.enc ATInst.enc := by
  have hin : ComputableInPolyTime QTMTInst.equivTuple QTMTInst.enc encQTup :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hout : ComputableInPolyTime ATInst.equivTuple.symm encATTup ATInst.enc :=
    ComputableInPolyTime.of_eq fun t => by
      show encATTup (ATInst.equivTuple (ATInst.equivTuple.symm t)) = encATTup t
      rw [Equiv.apply_symm_apply]
  have h := hout.comp (deg1RedT_polyTime.comp hin)
  rw [show deg1Red = ATInst.equivTuple.symm ∘ deg1RedT ∘ QTMTInst.equivTuple from
    funext deg1Red_eq]
  exact h

end GroupIso.MTC.Alg
