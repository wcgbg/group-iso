import GroupIso.Deg2.W4Cl.Correct

/-!
# The derived-group filter and the reunion in polynomial time

The polynomial-time certificate of `W4Cl.projOf` (`Correct.lean`), for a polynomial-time
membership algorithm (`Cited.sims71_membership`). The search processes at most `budget · |S|`
pairs; each step appends at most one tuple in normal form, whose size is bounded by
`tupBound p dims` (`length_tmulL_le`), and calls the membership test once for each listed
representative.
-/

namespace GroupIso.W4Cl

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.Deg2.Cl GroupIso.Deg2.R4b
  GroupIso.Deg2.W3Cl GroupIso.GroupIsoSec.CohomAlg2

/-- The encoding of listed tuples. -/
abbrev encTup : List FMat ↪ List Bool := encList QTMTInst.encFMat

/-- The encoding of lists of listed tuples. -/
abbrev encTups : List (List FMat) ↪ List Bool := encList encTup

/-- The first matching position of an input-dependent predicate, in unary (as
`ComputableInPolyTime.findIdxWithInput` of cslib-frontier). -/
theorem findIdxWithInput' {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {xs : α → List β} {pred : α → β → Bool}
    (hx : ComputableInPolyTime xs enc (encList encB))
    (hp : ComputableInPolyTime (fun p : α × β => pred p.1 p.2) (encPair enc encB) encBool) :
    ComputableInPolyTime (fun a => (xs a).findIdx (pred a)) enc encUnary := by
  have h := (idxOf encBool).comp ((mapWithInput hx hp).prod (const true))
  simpa [List.idxOf, List.findIdx_map, Function.comp_def] using h

theorem tmulL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List FMat × List FMat => tmulL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair encTup encTup))) encTup := by
  unfold tmulL
  polytime

section Bound

/-- A bound for the size of a listed tuple in normal form. -/
def tupBound (p : ℕ) (dims : List ℕ) : ℕ :=
  dims.length * (2 * (dimSum dims * (2 * (dimSum dims * (2 * (2 * p + 1) + 1)) + 1)) + 1)

theorem length_matMulP_le (p d M : ℕ) (hd : d ≤ M) (A B : FMat) :
    (QTMTInst.encFMat (matMulP p d A B)).length ≤
      M * (2 * (M * (2 * (2 * p + 1) + 1)) + 1) := by
  unfold matMulP
  refine (length_encList_le _ _ (b := M * (2 * (2 * p + 1) + 1)) fun r hr => ?_).trans
    (by simp only [List.length_map, List.length_range]; exact Nat.mul_le_mul_right _ hd)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine (length_encList_le _ _ (b := 2 * p + 1) fun e he => ?_).trans
    (by simp only [List.length_map, List.length_range]; exact Nat.mul_le_mul_right _ hd)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  simp only [encList_cons, encList_nil, List.length_append, length_frame,
    encUnary_apply, List.length_replicate, List.length_nil]
  have : dotP p d (A.getD i []) (colL d j B) ≤ p := by
    unfold dotP
    induction (List.range d) using List.reverseRecOn with
    | nil => exact Nat.zero_le _
    | append_singleton l a _ => rw [List.foldl_append]; exact md_le p _
  omega

/-- **Products of tuples are small.** -/
theorem length_tmulL_le (p : ℕ) (dims : List ℕ) (u v : List FMat) :
    (encTup (tmulL p dims u v)).length ≤ tupBound p dims := by
  unfold tmulL tupBound
  refine (length_encList_le _ _
    (b := dimSum dims * (2 * (dimSum dims * (2 * (2 * p + 1) + 1)) + 1)) fun A hA => ?_).trans
    (by simp)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hA
  refine length_matMulP_le p _ _ ?_ _ _
  rw [List.mem_range] at hi
  rw [List.getD_eq_getElem _ _ hi, dimSum_eq]
  exact List.le_sum_of_mem (List.getElem_mem _)

end Bound

end GroupIso.W4Cl

namespace GroupIso.W4Cl

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.Deg2.Cl GroupIso.Deg2.R4b
  GroupIso.Deg2.W3Cl GroupIso.GroupIsoSec.CohomAlg2

/-- The parameters of the search: the instance and the generators. -/
noncomputable abbrev encPar : QTMTInst × List (List FMat) ↪ List Bool := encPair QTMTInst.enc encTups

/-- The context of one step of the search. -/
noncomputable abbrev encCtx : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) ↪ List Bool :=
  encPair (encPair encPar encTups) (encPair encUnary encUnary)

theorem img_eq (p : ℕ) (dims : List ℕ) (S L : List (List FMat)) (ir : ℕ × ℕ) :
    img (tmulL p dims) S L ir = tmulL p dims (L.getD ir.1 []) (S.getD ir.2 []) := rfl

theorem img_polyTime : ComputableInPolyTime
    (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) =>
      tmulL x.1.1.1.field.p x.1.1.1.dims (x.1.2.getD x.2.1 []) (x.1.1.2.getD x.2.2 []))
    encCtx encTup := by
  have hI : ComputableInPolyTime
      (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) => x.1.1.1)
      encCtx QTMTInst.enc := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hS : ComputableInPolyTime
      (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) => x.1.1.2)
      encCtx encTups := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hL : ComputableInPolyTime
      (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) => x.1.2)
      encCtx encTups := (snd _ _).comp (fst _ _)
  have hi : ComputableInPolyTime
      (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) => x.2.1)
      encCtx encUnary := (fst _ _).comp (snd _ _)
  have hr : ComputableInPolyTime
      (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) => x.2.2)
      encCtx encUnary := (snd _ _).comp (snd _ _)
  exact tmulL_polyTime.comp (g := fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) ×
      (ℕ × ℕ) => (x.1.1.1.field.p, x.1.1.1.dims, x.1.2.getD x.2.1 [], x.1.1.2.getD x.2.2 []))
    ((qp_polyTime.comp hI).prod ((qdims_polyTime.comp hI).prod
      ((listGetDWithInput hL hi []).prod (listGetDWithInput hS hr []))))

theorem ctxI_polyTime : ComputableInPolyTime
    (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) => x.1.1.1)
    encCtx QTMTInst.enc := (fst _ _).comp ((fst _ _).comp (fst _ _))

section Algs

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
include hmembPT

theorem inDB_polyTime : ComputableInPolyTime (fun z : QTMTInst × List FMat => inDB memb z.1 z.2)
    (encPair QTMTInst.enc encTup) encBool := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × List FMat => z.1)
      (encPair QTMTInst.enc encTup) QTMTInst.enc := fst _ _
  have hπ : ComputableInPolyTime (fun z : QTMTInst × List FMat =>
      vecPermK z.1.field.p (dimSum z.1.dims) z.1.budget (bdT z.1 z.2))
      (encPair QTMTInst.enc encTup) (encList encUnary) :=
    vecPermK_polyTime.comp (g := fun z : QTMTInst × List FMat =>
      (z.1.field.p, dimSum z.1.dims, z.1.budget, bdT z.1 z.2))
      ((qp_polyTime.comp hI).prod ((dimSum_polyTime.comp (qdims_polyTime.comp hI)).prod
        ((qbud_polyTime.comp hI).prod bdT_polyTime)))
  have hG : ComputableInPolyTime (fun z : QTMTInst × List FMat => grpV z.1)
      (encPair QTMTInst.enc encTup) PermGrp.enc :=
    grpV_polyTime.comp (g := fun z : QTMTInst × List FMat => z.1) hI
  have h1 : ComputableInPolyTime (fun z : QTMTInst × List FMat =>
      memb (grpV z.1, vecPermK z.1.field.p (dimSum z.1.dims) z.1.budget (bdT z.1 z.2)))
      (encPair QTMTInst.enc encTup) (encOption SLP.enc) :=
    hmembPT.comp (g := fun z : QTMTInst × List FMat =>
      (grpV z.1, vecPermK z.1.field.p (dimSum z.1.dims) z.1.budget (bdT z.1 z.2))) (hG.prod hπ)
  exact optionIsSome h1

/-- One step of the search, for the tuples of an instance. -/
noncomputable def bStepJ (memb : PermGrp × List ℕ → Option SLP) (par : QTMTInst × List (List FMat))
    (L : List (List FMat)) (ir : ℕ × ℕ) : List (List FMat) :=
  bStep (tmulL par.1.field.p par.1.dims) (invsOfL par.1.field.p par.1.dims) (inDB memb par.1)
    par.2 L ir

/-- The test whether a representative is in the right coset of the image. -/
theorem sameImg_polyTime : ComputableInPolyTime
    (fun y : (((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ)) × List FMat =>
      inDB memb y.1.1.1.1 (tmulL y.1.1.1.1.field.p y.1.1.1.1.dims
        (tmulL y.1.1.1.1.field.p y.1.1.1.1.dims (y.1.1.2.getD y.1.2.1 [])
          (y.1.1.1.2.getD y.1.2.2 []))
        (invsOfL y.1.1.1.1.field.p y.1.1.1.1.dims y.2)))
    (encPair encCtx encTup) encBool := by
  have hx : ComputableInPolyTime
      (fun y : (((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ)) × List FMat =>
        y.1) (encPair encCtx encTup) encCtx := fst _ _
  have hJ := ctxI_polyTime.comp hx
  have hp := qp_polyTime.comp hJ
  have hd := qdims_polyTime.comp hJ
  have hinv := invsOfL_polyTime.comp (g := fun y : (((QTMTInst × List (List FMat)) ×
      List (List FMat)) × (ℕ × ℕ)) × List FMat => (y.1.1.1.1.field.p, y.1.1.1.1.dims, y.2))
    (hp.prod (hd.prod (snd _ _)))
  have himg := img_polyTime
  have hm := tmulL_polyTime.comp (g := fun y : (((QTMTInst × List (List FMat)) ×
      List (List FMat)) × (ℕ × ℕ)) × List FMat => (y.1.1.1.1.field.p, y.1.1.1.1.dims,
        tmulL y.1.1.1.1.field.p y.1.1.1.1.dims (y.1.1.2.getD y.1.2.1 [])
          (y.1.1.1.2.getD y.1.2.2 []), invsOfL y.1.1.1.1.field.p y.1.1.1.1.dims y.2))
    (hp.prod (hd.prod ((himg.comp hx).prod hinv)))
  exact (inDB_polyTime hmembPT).comp (g := fun y : (((QTMTInst × List (List FMat)) ×
      List (List FMat)) × (ℕ × ℕ)) × List FMat => (y.1.1.1.1, tmulL y.1.1.1.1.field.p
        y.1.1.1.1.dims (tmulL y.1.1.1.1.field.p y.1.1.1.1.dims (y.1.1.2.getD y.1.2.1 [])
          (y.1.1.1.2.getD y.1.2.2 [])) (invsOfL y.1.1.1.1.field.p y.1.1.1.1.dims y.2)))
    (hJ.prod hm)

theorem bStepJ_polyTime : ComputableInPolyTime
    (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) =>
      bStepJ memb x.1.1 x.1.2 x.2) encCtx encTups := by
  have hI : ComputableInPolyTime
      (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) => x.1.1.1)
      encCtx QTMTInst.enc := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hL : ComputableInPolyTime
      (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) => x.1.2)
      encCtx encTups := (snd _ _).comp (fst _ _)
  have himg := img_polyTime
  have hlt : ComputableInPolyTime
      (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) =>
        decide (x.2.1 < x.1.2.length)) encCtx encBool := by
    clear hmembPT himg hI
    polytime
  have htest := sameImg_polyTime hmembPT
  have hany := anyWithInput (list := fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) ×
      (ℕ × ℕ) => x.1.2) (test := fun x t => inDB memb x.1.1.1 (tmulL x.1.1.1.field.p x.1.1.1.dims
          (tmulL x.1.1.1.field.p x.1.1.1.dims (x.1.2.getD x.2.1 []) (x.1.1.2.getD x.2.2 []))
          (invsOfL x.1.1.1.field.p x.1.1.1.dims t))) hL htest
  have happ : ComputableInPolyTime
      (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) =>
        x.1.2 ++ [tmulL x.1.1.1.field.p x.1.1.1.dims (x.1.2.getD x.2.1 []) (x.1.1.2.getD x.2.2 [])])
      encCtx encTups := by
    clear hmembPT hany htest hlt hI
    polytime
  have h := ite' hlt (ite' hany hL happ) hL
  convert h using 2 with x
  simp only [bStepJ, bStep, img_eq, decide_eq_true_eq]
  rfl

omit hmembPT in
theorem size_bStepJ (par : QTMTInst × List (List FMat)) (L : List (List FMat)) (ir : ℕ × ℕ) :
    (encTups (bStepJ memb par L ir)).length ≤
      (encTups L).length + (2 * tupBound par.1.field.p par.1.dims + 1) := by
  unfold bStepJ bStep
  split_ifs
  · omega
  · rw [length_encList, List.map_append, List.sum_append, ← length_encList]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have : (encTup (img (tmulL par.1.field.p par.1.dims) par.2 L ir)).length ≤
        tupBound par.1.field.p par.1.dims :=
      length_tmulL_le par.1.field.p par.1.dims (L.getD ir.1 default) (par.2.getD ir.2 default)
    simp only [encTups] at *
    omega
  · omega

omit hmembPT in
theorem pairsN_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => pairsN x.1 x.2)
    (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) := by
  unfold pairsN
  polytime

/-- The encoding of a coset `a ⟨S⟩` with its instance. -/
noncomputable abbrev encFIn : QTMTInst × (List FMat × List (List FMat)) ↪ List Bool :=
  encPair QTMTInst.enc (encPair encTup encTups)

theorem orbit_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × (List FMat × List (List FMat)) =>
      orbit (tmulL z.1.field.p z.1.dims) (invsOfL z.1.field.p z.1.dims) (inDB memb z.1) z.1.budget
        z.2.1 z.2.2) encFIn encTups := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × (List FMat × List (List FMat)) => z.1)
      encFIn QTMTInst.enc := fst _ _
  have hS : ComputableInPolyTime (fun z : QTMTInst × (List FMat × List (List FMat)) => z.2.2)
      encFIn encTups := (snd _ _).comp (snd _ _)
  have ha : ComputableInPolyTime (fun z : QTMTInst × (List FMat × List (List FMat)) => z.2.1)
      encFIn encTup := (fst _ _).comp (snd _ _)
  have hpar : ComputableInPolyTime (fun z : QTMTInst × (List FMat × List (List FMat)) =>
      (z.1, z.2.2)) encFIn encPar := hI.prod hS
  have hlist : ComputableInPolyTime (fun z : QTMTInst × (List FMat × List (List FMat)) =>
      pairsN z.1.budget z.2.2.length) encFIn (encList (encPair encUnary encUnary)) :=
    pairsN_polyTime.comp (g := fun z : QTMTInst × (List FMat × List (List FMat)) =>
      (z.1.budget, z.2.2.length)) ((qbud_polyTime.comp hI).prod
        ((by polytime : ComputableInPolyTime (fun l : List (List FMat) => l.length) encTups
          encUnary).comp hS))
  have hinit : ComputableInPolyTime (fun z : QTMTInst × (List FMat × List (List FMat)) =>
      [z.2.1]) encFIn encTups := by
    clear hmembPT hpar hlist hS hI
    polytime
  have hgrowth : PolyBounded (fun z : QTMTInst × (List FMat × List (List FMat)) =>
      (encFIn z).length) (fun z => 2 * tupBound z.1.field.p z.1.dims + 1) := by
    have h1 : ComputableInPolyTime (fun z : QTMTInst × (List FMat × List (List FMat)) =>
        2 * tupBound z.1.field.p z.1.dims + 1) encFIn encUnary := by
      have hp := qp_polyTime.comp hI
      have hd := qdims_polyTime.comp hI
      have : ComputableInPolyTime (fun x : ℕ × List ℕ => 2 * tupBound x.1 x.2 + 1)
          (encPair encUnary (encList encUnary)) encUnary := by
        have := dimSum_polyTime
        unfold tupBound
        polytime
      exact this.comp (g := fun z : QTMTInst × (List FMat × List (List FMat)) =>
        (z.1.field.p, z.1.dims)) (hp.prod hd)
    exact h1.polyBounded
  have h := foldlWith_of_bounded_growth (encA := encPair encUnary encUnary)
    (encL := encList (encPair encUnary encUnary)) (encB := encTups) (encP := encPar)
    (par := fun z : QTMTInst × (List FMat × List (List FMat)) => (z.1, z.2.2))
    (list := fun z => pairsN z.1.budget z.2.2.length)
    (init := fun z => [z.2.1]) (step := bStepJ memb)
    hpar hlist hinit (bStepJ_polyTime hmembPT) hgrowth fun z L ir _ => size_bStepJ (z.1, z.2.2) L ir
  exact h

/-- The encoding of the search parameters with the orbit. -/
noncomputable abbrev encPL : (QTMTInst × List (List FMat)) × List (List FMat) ↪ List Bool :=
  encPair encPar encTups

theorem witIdx_polyTime : ComputableInPolyTime
    (fun y : (QTMTInst × List (List FMat)) × List (List FMat) => y.2.findIdx (inDB memb y.1.1))
    encPL encUnary := by
  have hL : ComputableInPolyTime (fun y : (QTMTInst × List (List FMat)) × List (List FMat) => y.2)
      encPL encTups := snd _ _
  have hpred : ComputableInPolyTime
      (fun q : ((QTMTInst × List (List FMat)) × List (List FMat)) × List FMat =>
        inDB memb q.1.1.1 q.2) (encPair encPL encTup) encBool :=
    (inDB_polyTime hmembPT).comp (g := fun q : ((QTMTInst × List (List FMat)) ×
      List (List FMat)) × List FMat => (q.1.1.1, q.2))
      (((fst _ _).comp ((fst _ _).comp (fst _ _))).prod (snd _ _))
  exact findIdxWithInput' (pred := fun y t => inDB memb y.1.1 t) hL hpred

theorem wit_polyTime : ComputableInPolyTime
    (fun y : (QTMTInst × List (List FMat)) × List (List FMat) =>
      y.2.getD (y.2.findIdx (inDB memb y.1.1)) []) encPL encTup :=
  listGetDWithInput (snd _ _) (witIdx_polyTime hmembPT) []

theorem repIdx_polyTime : ComputableInPolyTime
    (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) =>
      x.1.2.findIdx fun t => inDB memb x.1.1.1 (tmulL x.1.1.1.field.p x.1.1.1.dims
        (tmulL x.1.1.1.field.p x.1.1.1.dims (x.1.2.getD x.2.1 []) (x.1.1.2.getD x.2.2 []))
        (invsOfL x.1.1.1.field.p x.1.1.1.dims t))) encCtx encUnary := by
  have hL : ComputableInPolyTime
      (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) => x.1.2)
      encCtx encTups := (snd _ _).comp (fst _ _)
  have ht := sameImg_polyTime hmembPT
  exact findIdxWithInput' (pred := fun x t => inDB memb x.1.1.1 (tmulL x.1.1.1.field.p
      x.1.1.1.dims (tmulL x.1.1.1.field.p x.1.1.1.dims (x.1.2.getD x.2.1 [])
        (x.1.1.2.getD x.2.2 [])) (invsOfL x.1.1.1.field.p x.1.1.1.dims t))) hL ht

theorem schreierG_polyTime : ComputableInPolyTime
    (fun x : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) =>
      schreierG (tmulL x.1.1.1.field.p x.1.1.1.dims) (invsOfL x.1.1.1.field.p x.1.1.1.dims)
        (inDB memb x.1.1.1) x.1.1.2 x.1.2 (x.1.2.getD (x.1.2.findIdx (inDB memb x.1.1.1)) []) x.2)
    encCtx encTup := by
  have hI := ctxI_polyTime
  have hp := qp_polyTime.comp hI
  have hd := qdims_polyTime.comp hI
  have hw := (wit_polyTime hmembPT).comp (g := fun x : ((QTMTInst × List (List FMat)) ×
    List (List FMat)) × (ℕ × ℕ) => x.1) (fst encPL (encPair encUnary encUnary))
  have himg := img_polyTime
  have hk := repIdx_polyTime hmembPT
  have hrep := listGetDWithInput (list := fun x : ((QTMTInst × List (List FMat)) ×
    List (List FMat)) × (ℕ × ℕ) => x.1.2) ((snd _ _).comp (fst _ _)) hk []
  have hinv : ∀ {f : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) → List FMat},
      ComputableInPolyTime f encCtx encTup → ComputableInPolyTime
        (fun x => invsOfL x.1.1.1.field.p x.1.1.1.dims (f x)) encCtx encTup := fun hf =>
    invsOfL_polyTime.comp (hp.prod (hd.prod hf))
  have hmul : ∀ {f g : ((QTMTInst × List (List FMat)) × List (List FMat)) × (ℕ × ℕ) → List FMat},
      ComputableInPolyTime f encCtx encTup → ComputableInPolyTime g encCtx encTup →
      ComputableInPolyTime (fun x => tmulL x.1.1.1.field.p x.1.1.1.dims (f x) (g x)) encCtx
        encTup := fun hf hg =>
    tmulL_polyTime.comp (hp.prod (hd.prod (hf.prod hg)))
  exact hmul (hmul (hmul (hinv hw) himg) (hinv hrep)) hw

/-- The answer from the orbit, for the tuples of an instance. -/
noncomputable def filtOfJ (memb : PermGrp × List ℕ → Option SLP)
    (y : (QTMTInst × List (List FMat)) × List (List FMat)) : MatOut :=
  filtOf (tmulL y.1.1.field.p y.1.1.dims) (invsOfL y.1.1.field.p y.1.1.dims) (inDB memb y.1.1)
    y.1.2 y.2

theorem filtOfJ_polyTime : ComputableInPolyTime (filtOfJ memb) encPL encMatOut := by
  have hj := witIdx_polyTime hmembPT
  have hL : ComputableInPolyTime (fun y : (QTMTInst × List (List FMat)) × List (List FMat) => y.2)
      encPL encTups := snd _ _
  have hlt : ComputableInPolyTime (fun y : (QTMTInst × List (List FMat)) × List (List FMat) =>
      decide (y.2.findIdx (inDB memb y.1.1) < y.2.length)) encPL encBool := by
    have hlen : ComputableInPolyTime (fun y : (QTMTInst × List (List FMat)) ×
        List (List FMat) => y.2.length) encPL encUnary :=
      (by polytime : ComputableInPolyTime (fun l : List (List FMat) => l.length) encTups
        encUnary).comp hL
    exact (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 < q.2))
      (encPair encUnary encUnary) encBool).comp (hj.prod hlen)
  have hlist : ComputableInPolyTime (fun y : (QTMTInst × List (List FMat)) × List (List FMat) =>
      pairsN y.2.length y.1.2.length) encPL (encList (encPair encUnary encUnary)) :=
    pairsN_polyTime.comp (g := fun y : (QTMTInst × List (List FMat)) × List (List FMat) =>
      (y.2.length, y.1.2.length))
      (((by polytime : ComputableInPolyTime (fun l : List (List FMat) => l.length) encTups
        encUnary).comp hL).prod ((by polytime : ComputableInPolyTime
          (fun l : List (List FMat) => l.length) encTups encUnary).comp ((snd _ _).comp
            (fst _ _))))
  have hgens := mapWithInput (f := fun (y : (QTMTInst × List (List FMat)) × List (List FMat)) ir =>
      schreierG (tmulL y.1.1.field.p y.1.1.dims) (invsOfL y.1.1.field.p y.1.1.dims)
        (inDB memb y.1.1) y.1.2 y.2 (y.2.getD (y.2.findIdx (inDB memb y.1.1)) []) ir)
    hlist (schreierG_polyTime hmembPT)
  have hsome := (optionSome (encPair encTup encTups)).comp ((wit_polyTime hmembPT).prod hgens)
  have h := ite' hlt hsome (const (none : MatOut))
  convert h using 2 with y
  simp only [filtOfJ, filtOf, decide_eq_true_eq]
  rfl

theorem filtJ_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × (List FMat × List (List FMat)) => filtJ memb z.1 z.2) encFIn encMatOut := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × (List FMat × List (List FMat)) => z.1)
      encFIn QTMTInst.enc := fst _ _
  have hS : ComputableInPolyTime (fun z : QTMTInst × (List FMat × List (List FMat)) => z.2.2)
      encFIn encTups := (snd _ _).comp (snd _ _)
  have h := (filtOfJ_polyTime hmembPT).comp (g := fun z : QTMTInst × (List FMat ×
      List (List FMat)) => ((z.1, z.2.2), orbit (tmulL z.1.field.p z.1.dims)
        (invsOfL z.1.field.p z.1.dims) (inDB memb z.1) z.1.budget z.2.1 z.2.2))
    ((hI.prod hS).prod (orbit_polyTime hmembPT))
  exact h

omit hmembPT in
theorem joinStep_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × MatOut) × MatOut => joinStep x.1.1.1 x.1.1.2 x.1.2 x.2)
    (encPair (encPair (encPair encUnary (encList encUnary)) encMatOut) encMatOut) encMatOut := by
  unfold joinStep
  have := tmulL_polyTime
  have := invsOfL_polyTime
  polytime

omit hmembPT in
theorem size_joinStep (p : ℕ) (dims : List ℕ) (acc o : MatOut) :
    (encMatOut (joinStep p dims acc o)).length ≤
      (encMatOut acc).length + ((encMatOut o).length + (2 * tupBound p dims + 1)) := by
  unfold joinStep
  cases acc with
  | none => simp
  | some wg =>
    cases o with
    | none => simp
    | some ch =>
      obtain ⟨w, gs⟩ := wg
      obtain ⟨c, hs⟩ := ch
      have ht := length_tmulL_le p dims (invsOfL p dims w) c
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, encOption_some,
        List.length_cons, length_encPair]
      rw [length_encList (l := gs ++ _), List.map_append, List.sum_append, ← length_encList,
        List.map_cons, List.sum_cons, ← length_encList]
      simp only [encTup] at ht
      omega

/-- The encoding of the input of the filter and the reunion. -/
noncomputable abbrev encJA : QTMTInst × AmbOut ↪ List Bool := encPair QTMTInst.enc encAmbOut

/-- **The derived-group filter and the reunion run in polynomial time.** -/
theorem projOf_polyTime : ComputableInPolyTime (fun z : QTMTInst × AmbOut => projOf memb z.1 z.2)
    encJA encMatOut := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × AmbOut => z.1) encJA QTMTInst.enc := fst _ _
  have hpar : ComputableInPolyTime (fun z : QTMTInst × AmbOut => (z.1.field.p, z.1.dims)) encJA
      (encPair encUnary (encList encUnary)) := (qp_polyTime.comp hI).prod (qdims_polyTime.comp hI)
  have hf : ComputableInPolyTime
      (fun q : (QTMTInst × AmbOut) × (List FMat × List (List FMat)) => filtJ memb q.1.1 q.2)
      (encPair encJA (encPair encTup encTups)) encMatOut :=
    (filtJ_polyTime hmembPT).comp (g := fun q : (QTMTInst × AmbOut) ×
      (List FMat × List (List FMat)) => (q.1.1, q.2)) (((fst _ _).comp (fst _ _)).prod (snd _ _))
  have hlist : ComputableInPolyTime (fun z : QTMTInst × AmbOut => z.2.map (filtJ memb z.1)) encJA
      (encList encMatOut) :=
    mapWithInput (f := fun (z : QTMTInst × AmbOut) aS => filtJ memb z.1 aS) (snd _ _) hf
  have hgrowth : PolyBounded (fun z : QTMTInst × AmbOut => (encJA z).length)
      (fun z => (encList encMatOut (z.2.map (filtJ memb z.1))).length +
        (2 * tupBound z.1.field.p z.1.dims + 1)) := by
    have h1 : ComputableInPolyTime (fun z : QTMTInst × AmbOut =>
        2 * tupBound z.1.field.p z.1.dims + 1) encJA encUnary := by
      have : ComputableInPolyTime (fun x : ℕ × List ℕ => 2 * tupBound x.1 x.2 + 1)
          (encPair encUnary (encList encUnary)) encUnary := by
        have := dimSum_polyTime
        unfold tupBound
        polytime
      exact this.comp hpar
    exact hlist.polyBounded_length.add h1.polyBounded
  have h := foldlWith_of_bounded_growth (encA := encMatOut) (encL := encList encMatOut)
    (encB := encMatOut) (encP := encPair encUnary (encList encUnary))
    (par := fun z : QTMTInst × AmbOut => (z.1.field.p, z.1.dims))
    (list := fun z => z.2.map (filtJ memb z.1)) (init := fun _ => (none : MatOut))
    (step := fun par acc o => joinStep par.1 par.2 acc o)
    hpar hlist (const _) joinStep_polyTime hgrowth fun z acc o ho => by
      dsimp only
      have h1 := size_joinStep z.1.field.p z.1.dims acc o
      have h2 : (encMatOut o).length ≤ (encList encMatOut (z.2.map (filtJ memb z.1))).length := by
        rw [length_encList]
        exact (Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (by norm_num))).trans
          (List.le_sum_of_mem (List.mem_map_of_mem ho))
      omega
  exact h

end Algs

end GroupIso.W4Cl
