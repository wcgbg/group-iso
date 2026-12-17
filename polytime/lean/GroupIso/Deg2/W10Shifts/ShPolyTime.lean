import GroupIso.Deg2.W10Shifts.ShAlg
import GroupIso.Deg2.W10Shifts.UPolyTime

/-!
# The scalar-shift tuples in characteristic two: polynomial time

Certificates for the list algorithm of `W10Shifts/ShAlg.lean`. As for `W6Cl.shiftAlg`, the two
folds (`factorSearch2` over the summands, `combineL2` over the factors) keep at most `d_i²`, resp.
`budget²`, states of polynomial size; the candidates of a summand number at most the budget
(`allVecs`), and the remaining steps are linear algebra over `F_p`.
-/

namespace GroupIso.W10Shifts

open Turing.MultiTapeTM ComputableInPolyTime Deg2.Alg2.FpA GroupIso.Classical GroupIso.W5Cl
  GroupIso.W9Forms GroupIso.W6Cl GroupIso.GroupIsoSec.ModAlg

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem trk_polyTime' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => trk (S x)) enc encBool := by
  have := sp_a' hS
  have := sp_b' hS
  have := sp_kind' hS
  unfold trk; polytime

@[fun_prop]
theorem cOff_polyTime' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => cOff (S x)) enc encUnary := by
  have := sp_kind' hS
  have := mS_polyTime' hS
  unfold cOff; polytime

/-- The parameters `(p, summands, relations, j)`. -/
abbrev encPSRJ : ℕ × List SumPres × List FVec × ℕ ↪ List Bool :=
  encPair encUnary (encPair (encList SumPres.enc) (encPair (encList encFVec) encUnary))

theorem tOff_polyTime : ComputableInPolyTime (fun x : List SumPres × ℕ => tOff x.1 x.2)
    (encPair (encList SumPres.enc) encUnary) encUnary := by
  have hS : ComputableInPolyTime (fun x : List SumPres × ℕ => x.1.getD x.2 defS)
      (encPair (encList SumPres.enc) encUnary) SumPres.enc := by polytime
  have := cOff_polyTime' hS
  have := offM_polyTime' (fst _ _ : ComputableInPolyTime (fun x : List SumPres × ℕ => x.1)
    (encPair (encList SumPres.enc) encUnary) (encList SumPres.enc)) (snd _ _)
  unfold tOff; polytime

@[fun_prop]
theorem tOff_polyTime' {S : γ → List SumPres} {j : γ → ℕ}
    (hS : ComputableInPolyTime S enc (encList SumPres.enc)) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => tOff (S x) (j x)) enc encUnary :=
  tOff_polyTime.comp (g := fun x => (S x, j x)) (hS.prod hj)

theorem basisS_polyTime : ComputableInPolyTime
    (fun x : ℕ × List SumPres × List FVec × ℕ => basisS x.1 x.2.1 x.2.2.1 x.2.2.2) encPSRJ
    (encList encFVec) := by
  have hS : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec × ℕ =>
      x.2.1.getD x.2.2.2 defS) encPSRJ SumPres.enc := by polytime
  have hsm : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec × ℕ => x.2.1) encPSRJ
      (encList SumPres.enc) := by polytime
  have hj : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec × ℕ => x.2.2.2) encPSRJ
      encUnary := by polytime
  have hp : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec × ℕ => x.1) encPSRJ
      encUnary := by polytime
  have hr : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec × ℕ => x.2.2.1) encPSRJ
      (encList encFVec) := by polytime
  have ht := tOff_polyTime' hsm hj
  have hm := mS_polyTime' hS
  have htrk := trk_polyTime' hS
  have hproj : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec × ℕ =>
      projS x.2.1 x.2.2.1 x.2.2.2) encPSRJ (encList encFVec) := by
    unfold projS
    exact mapWithInput hr (sliceL_polyTime' (snd _ _) (ht.comp (fst _ _)) (hm.comp (fst _ _)))
  have hsb := GroupIsoSec.ModAlg.spanBasis_polyTime' hp hm hproj
  unfold basisS
  exact ComputableInPolyTime.ite htrk hsb (by polytime)

@[fun_prop]
theorem basisS_polyTime' {p j : γ → ℕ} {S : γ → List SumPres} {rel : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hS : ComputableInPolyTime S enc (encList SumPres.enc))
    (hr : ComputableInPolyTime rel enc (encList encFVec)) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => basisS (p x) (S x) (rel x) (j x)) enc (encList encFVec) :=
  basisS_polyTime.comp (g := fun x => (p x, S x, rel x, j x)) (hp.prod (hS.prod (hr.prod hj)))

@[fun_prop]
theorem actS_polyTime' {p j : γ → ℕ} {S : γ → List SumPres} {rel : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hS : ComputableInPolyTime S enc (encList SumPres.enc))
    (hr : ComputableInPolyTime rel enc (encList encFVec)) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => actS (p x) (S x) (rel x) (j x)) enc encBool := by
  have := basisS_polyTime' hp hS hr hj
  unfold actS; polytime

@[fun_prop]
theorem isJob2_polyTime' {p i j : γ → ℕ} {S : γ → List SumPres} {rel : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hS : ComputableInPolyTime S enc (encList SumPres.enc))
    (hr : ComputableInPolyTime rel enc (encList encFVec)) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => isJob2 (p x) (S x) (rel x) (i x) (j x)) enc encBool := by
  have hSj : ComputableInPolyTime (fun x => (S x).getD (j x) defS) enc SumPres.enc := by polytime
  have := sp_src₁' hSj
  have := actS_polyTime' hp hS hr hj
  unfold isJob2; polytime

theorem uMatC_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × SumPres) × FMat × FMat => uMatC x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary SumPres.enc)) (encPair encFMat encFMat))
    encFMat := by
  have hS : ComputableInPolyTime (fun x : (ℕ × ℕ × SumPres) × FMat × FMat => x.1.2.2)
      (encPair (encPair encUnary (encPair encUnary SumPres.enc)) (encPair encFMat encFMat))
      SumPres.enc := by polytime
  have := sp_deg' hS
  have := sp_coord₁' hS
  have := sp_poly' hS
  have := W9Forms.sp_fp' hS
  unfold uMatC
  polytime

@[fun_prop]
theorem uMatC_polyTime' {p D : γ → ℕ} {S : γ → SumPres} {X C : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hS : ComputableInPolyTime S enc SumPres.enc) (hX : ComputableInPolyTime X enc encFMat)
    (hC : ComputableInPolyTime C enc encFMat) :
    ComputableInPolyTime (fun x => uMatC (p x) (D x) (S x) (X x) (C x)) enc encFMat :=
  uMatC_polyTime.comp (g := fun x => ((p x, D x, S x), X x, C x))
    ((hp.prod (hD.prod hS)).prod (hX.prod hC))

@[fun_prop]
theorem c0L_polyTime' {p j : γ → ℕ} {S : γ → List SumPres} {rel : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hS : ComputableInPolyTime S enc (encList SumPres.enc))
    (hr : ComputableInPolyTime rel enc (encList encFVec)) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => c0L (p x) (S x) (rel x) (j x)) enc encFMat := by
  have hSj : ComputableInPolyTime (fun x => (S x).getD (j x) defS) enc SumPres.enc := by polytime
  have := sp_a' hSj
  have := sp_b' hSj
  have := sp_deg' hSj
  have := basisS_polyTime' hp hS hr hj
  unfold c0L; polytime

@[fun_prop]
theorem candV_polyTime' {p j : γ → ℕ} {S : γ → List SumPres} {rel : γ → List FVec} {co : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hS : ComputableInPolyTime S enc (encList SumPres.enc))
    (hr : ComputableInPolyTime rel enc (encList encFVec)) (hj : ComputableInPolyTime j enc encUnary)
    (hco : ComputableInPolyTime co enc encFVec) :
    ComputableInPolyTime (fun x => candV (p x) (S x) (rel x) (j x) (co x)) enc encFVec := by
  have hSj : ComputableInPolyTime (fun x => (S x).getD (j x) defS) enc SumPres.enc := by polytime
  have := mS_polyTime' hSj
  have := basisS_polyTime' hp hS hr hj
  unfold candV; polytime

theorem cands2_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ) × List SumPres × List FVec × ℕ =>
      cands2 x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair (encList SumPres.enc) (encPair (encList encFVec) encUnary)))
    (encList (encPair encFVec encFMat)) := by
  let E := encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair (encList SumPres.enc) (encPair (encList encFVec) encUnary))
  have hS : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × List SumPres × List FVec × ℕ =>
      x.2.1.getD x.2.2.2 defS) E SumPres.enc := by polytime
  have hsm : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × List SumPres × List FVec × ℕ => x.2.1)
      E (encList SumPres.enc) := by polytime
  have hr : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × List SumPres × List FVec × ℕ => x.2.2.1)
      E (encList encFVec) := by polytime
  have hj : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × List SumPres × List FVec × ℕ => x.2.2.2)
      E encUnary := by polytime
  have hp : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × List SumPres × List FVec × ℕ => x.1.1)
      E encUnary := by polytime
  have hD : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × List SumPres × List FVec × ℕ => x.1.2.1)
      E encUnary := by polytime
  have hmd : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × List SumPres × List FVec × ℕ =>
      x.1.2.2.1) E encUnary := by polytime
  have hb : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × List SumPres × List FVec × ℕ =>
      x.1.2.2.2) E encUnary := by polytime
  have hB := basisS_polyTime' hp hsm hr hj
  have hall : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × List SumPres × List FVec × ℕ =>
      allVecs x.1.1 (basisS x.1.1 x.2.1 x.2.2.1 x.2.2.2).length x.1.2.2.2) E (encList encFVec) :=
    GroupIsoSec.ModAlg.allVecs_polyTime' hp (by polytime) hb
  have hc0 := c0L_polyTime' hp hsm hr hj
  have ht := tOff_polyTime' hsm hj
  have hm := mS_polyTime' hS
  have ha := sp_a' hS
  have hbb := sp_b' hS
  have hf := sp_deg' hS
  have hsrc := sp_src₁' hS
  unfold cands2
  refine mapWithInput hall ?_
  have hcv : ComputableInPolyTime
      (fun x : ((ℕ × ℕ × ℕ × ℕ) × List SumPres × List FVec × ℕ) × FVec =>
        candV x.1.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) (encPair E encFVec) encFVec :=
    candV_polyTime' (hp.comp (fst _ _)) (hsm.comp (fst _ _)) (hr.comp (fst _ _))
      (hj.comp (fst _ _)) (snd _ _)
  have hpad := padRow_polyTime' (hmd.comp (fst _ _)) (ht.comp (fst _ _)) (hm.comp (fst _ _)) hcv
  have hx : ComputableInPolyTime
      (fun x : ((ℕ × ℕ × ℕ × ℕ) × List SumPres × List FVec × ℕ) × FVec =>
        xMat (candV x.1.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) 0 (x.1.2.1.getD x.1.2.2.2 defS).a
          (x.1.2.1.getD x.1.2.2.2 defS).b (degL (x.1.2.1.getD x.1.2.2.2 defS)))
      (encPair E encFVec) encFMat :=
    xMat_polyTime' hcv (by polytime) (ha.comp (fst _ _)) (hbb.comp (fst _ _)) (hf.comp (fst _ _))
  have hu := uMatC_polyTime' (hp.comp (fst _ _)) (hD.comp (fst _ _)) (hS.comp (fst _ _)) hx
    (hc0.comp (fst _ _))
  have htr := trIf_polyTime' (hp.comp (fst _ _)) (hD.comp (fst _ _))
    ((by polytime : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × List SumPres × List FVec × ℕ =>
      ((x.2.1.getD x.2.2.2 defS).src₁.getD (0, false)).2) E encBool).comp (fst _ _)) hu
  exact hpad.prod htr

@[fun_prop]
theorem cands2_polyTime' {p D md b j : γ → ℕ} {S : γ → List SumPres} {rel : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hmd : ComputableInPolyTime md enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hS : ComputableInPolyTime S enc (encList SumPres.enc))
    (hr : ComputableInPolyTime rel enc (encList encFVec)) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => cands2 (p x) (D x) (md x) (b x) (S x) (rel x) (j x)) enc
      (encList (encPair encFVec encFMat)) :=
  cands2_polyTime.comp (g := fun x => ((p x, D x, md x, b x), S x, rel x, j x))
    ((hp.prod (hD.prod (hmd.prod hb))).prod (hS.prod (hr.prod hj)))

@[fun_prop]
theorem eqM_polyTime' {p D j : γ → ℕ} {S : γ → List SumPres} {rel : γ → List FVec} {x : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hS : ComputableInPolyTime S enc (encList SumPres.enc))
    (hr : ComputableInPolyTime rel enc (encList encFVec)) (hx : ComputableInPolyTime x enc encFVec)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => eqM (p a) (D a) (S a) (rel a) (x a) (j a)) enc encFMat := by
  have hSj : ComputableInPolyTime (fun a => (S a).getD (j a) defS) enc SumPres.enc := by polytime
  have := sp_a' hSj
  have := sp_b' hSj
  have := sp_deg' hSj
  have := sp_src₁' hSj
  have := tOff_polyTime' hS hj
  have := c0L_polyTime' hp hS hr hj
  unfold eqM; polytime

end Compositional

end GroupIso.W10Shifts

namespace GroupIso.W10Shifts

open Turing.MultiTapeTM ComputableInPolyTime Deg2.Alg2.FpA GroupIso.Classical GroupIso.W5Cl
  GroupIso.W9Forms GroupIso.W6Cl GroupIso.GroupIsoSec.ModAlg

/-! ### The factor search -/

theorem searchStep2_good (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec)
    (i : ℕ) (st : List (FVec × List FVec)) (j : ℕ)
    (hst : GoodSt J.field.p (mdimS summ) (dN J.dims i) st) :
    GoodSt J.field.p (mdimS summ) (dN J.dims i) (searchStep2 J summ rel x y i st j) := by
  unfold searchStep2
  split_ifs
  · exact stepS_good _ _ _ _ _ _ _ fun s hs => (hst.2 s hs).2.1
  · exact hst

theorem factorSearch2_good (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec)
    (i : ℕ) (l : List ℕ) :
    GoodSt J.field.p (mdimS summ) (dN J.dims i) (l.foldl (searchStep2 J summ rel x y i)
      [(zeroV (mdimS summ), (dcommVecs J.field.p (dN J.dims i) (J.reps.map fun gk => gk.getD i [])).map
        (normVecP J.field.p (dN J.dims i * dN J.dims i)))]) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, fun s hs => ?_⟩
    rcases List.mem_singleton.1 hs with rfl
    refine ⟨goodV_zeroV _ _, ?_, fun w hw => ?_⟩
    · rw [List.length_map]; exact length_kernel_le' _ _ _ _
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
      exact goodV_normVecP _ _ _
  | append_singleton l j ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact searchStep2_good _ _ _ _ _ _ _ _ ih

theorem searchStep2_polyTime : ComputableInPolyTime
    (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ) ×
        List (FVec × List FVec)) × ℕ =>
      searchStep2 q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2.1 q.1.1.2.2.2.2.2 q.1.2 q.2)
    (encPair (encPair encFS encSt) encUnary) encSt := by
  have hJ : ComputableInPolyTime (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ) ×
      List (FVec × List FVec)) × ℕ => q.1.1.1) (encPair (encPair encFS encSt) encUnary)
      QTMTInst.enc := by polytime
  have hp := Deg2.Cl.q_p' hJ
  have hd := Deg2.Cl.q_dims' hJ
  have hb := Deg2.Cl.q_budget' hJ
  have hsm : ComputableInPolyTime (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ) ×
      List (FVec × List FVec)) × ℕ => q.1.1.2.1) (encPair (encPair encFS encSt) encUnary)
      (encList SumPres.enc) := by polytime
  have hr : ComputableInPolyTime (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ) ×
      List (FVec × List FVec)) × ℕ => q.1.1.2.2.1) (encPair (encPair encFS encSt) encUnary)
      (encList encFVec) := by polytime
  have hi : ComputableInPolyTime (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ) ×
      List (FVec × List FVec)) × ℕ => q.1.1.2.2.2.2.2) (encPair (encPair encFS encSt) encUnary)
      encUnary := by polytime
  have hj : ComputableInPolyTime (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ) ×
      List (FVec × List FVec)) × ℕ => q.2) (encPair (encPair encFS encSt) encUnary)
      encUnary := by polytime
  have hD := dN_polyTime' hd hi
  have hn := mdimS_polyTime' hsm
  have hjob := isJob2_polyTime' hp hsm hr hi hj
  have hU := eqM_polyTime' hp hD hsm hr
    (by polytime : ComputableInPolyTime (fun q : ((QTMTInst × List SumPres × List FVec × FVec ×
      FVec × ℕ) × List (FVec × List FVec)) × ℕ => q.1.1.2.2.2.1)
      (encPair (encPair encFS encSt) encUnary) encFVec) hj
  have hW := eqM_polyTime' hp hD hsm hr
    (by polytime : ComputableInPolyTime (fun q : ((QTMTInst × List SumPres × List FVec × FVec ×
      FVec × ℕ) × List (FVec × List FVec)) × ℕ => q.1.1.2.2.2.2.1)
      (encPair (encPair encFS encSt) encUnary) encFVec) hj
  have hc := cands2_polyTime' hp hD hn hb hsm hr hj
  unfold searchStep2
  refine ComputableInPolyTime.ite hjob ?_ (by polytime)
  exact stepS_polyTime' hp hD hn (unary_mul' hD hD) hU hW hc (by polytime)

theorem factorSearch2_polyTime : ComputableInPolyTime
    (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
      factorSearch2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encFS (encList encFVec) := by
  have hJ : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
      x.1) encFS QTMTInst.enc := by polytime
  have hp := Deg2.Cl.q_p' hJ
  have hd := Deg2.Cl.q_dims' hJ
  have hr := Deg2.Cl.q_reps' hJ
  have hsm : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
      x.2.1) encFS (encList SumPres.enc) := by polytime
  have hi : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
      x.2.2.2.2.2) encFS encUnary := by polytime
  have hn := mdimS_polyTime' hsm
  have hD := dN_polyTime' hd hi
  have hgens : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
      x.1.reps.map fun gk => gk.getD x.2.2.2.2.2 []) encFS (encList encFMat) :=
    mapWithInput hr (by polytime)
  have hinit : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
      [(zeroV (mdimS x.2.1), (dcommVecs x.1.field.p (dN x.1.dims x.2.2.2.2.2)
        (x.1.reps.map fun gk => gk.getD x.2.2.2.2.2 [])).map
          (normVecP x.1.field.p (dN x.1.dims x.2.2.2.2.2 * dN x.1.dims x.2.2.2.2.2)))])
      encFS encSt := by
    have h1 := dcommVecs_polyTime' hp hD hgens
    have h2 : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
        (dcommVecs x.1.field.p (dN x.1.dims x.2.2.2.2.2)
          (x.1.reps.map fun gk => gk.getD x.2.2.2.2.2 [])).map
            (normVecP x.1.field.p (dN x.1.dims x.2.2.2.2.2 * dN x.1.dims x.2.2.2.2.2)))
        encFS (encList encFVec) :=
      mapWithInput h1 (normVecP_polyTime' (hp.comp (fst _ _))
        (unary_mul' (hD.comp (fst _ _)) (hD.comp (fst _ _))) (snd _ _))
    polytime
  have hstep : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ) ×
          List (FVec × List FVec)) × ℕ =>
        (fun (par : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ)
            (st : List (FVec × List FVec)) (j : ℕ) =>
          searchStep2 par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2.1 par.2.2.2.2.2 st j)
          q.1.1 q.1.2 q.2) (encPair (encPair encFS encSt) encUnary) encSt := searchStep2_polyTime
  have hlist : ComputableInPolyTime
      (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ => List.range x.2.1.length)
      encFS (encList encUnary) := by polytime
  have hB : PolyBounded (fun x => (encFS x).length)
      (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
        stBound x.1.field.p (mdimS x.2.1) (dN x.1.dims x.2.2.2.2.2)) := by
    unfold stBound
    growth_poly
  have hfold := ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ => x)
    (step := fun (par : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ)
      (st : List (FVec × List FVec)) (j : ℕ) =>
        searchStep2 par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2.1 par.2.2.2.2.2 st j) id' hlist
    hinit hstep hB fun x k _ => length_encSt_good (factorSearch2_good _ _ _ _ _ _ _)
  have hmap : ComputableInPolyTime (fun st : List (FVec × List FVec) => st.map Prod.fst) encSt
      (encList encFVec) := by polytime
  unfold factorSearch2
  exact hmap.comp hfold

/-! ### The forced shifts -/

theorem forced2_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List SumPres) × FVec × FVec × ℕ => forced2 x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encPair encUnary (encList SumPres.enc)) (encPair encFVec (encPair encFVec encUnary)))
    encFVec := by
  let E := encPair (encPair encUnary (encList SumPres.enc)) (encPair encFVec (encPair encFVec encUnary))
  have hS : ComputableInPolyTime (fun x : (ℕ × List SumPres) × FVec × FVec × ℕ =>
      x.1.2.getD x.2.2.2 defS) E SumPres.enc := by polytime
  have hsm : ComputableInPolyTime (fun x : (ℕ × List SumPres) × FVec × FVec × ℕ => x.1.2) E
      (encList SumPres.enc) := by polytime
  have hj : ComputableInPolyTime (fun x : (ℕ × List SumPres) × FVec × FVec × ℕ => x.2.2.2) E
      encUnary := by polytime
  have := mS_polyTime' hS
  have := tOff_polyTime' hsm hj
  have := mdimS_polyTime' hsm
  unfold forced2; polytime

theorem trivStep2_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
      trivStep2 q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.1.2 q.2)
    (encPair (encPair encTV encFVec) encUnary) encFVec := by
  have hS : ComputableInPolyTime (fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
      q.1.1.2.1.getD q.2 defS) (encPair (encPair encTV encFVec) encUnary) SumPres.enc := by polytime
  have := sp_src₁' hS
  have hf : ComputableInPolyTime (fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
      forced2 q.1.1.1 q.1.1.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.2)
      (encPair (encPair encTV encFVec) encUnary) encFVec :=
    forced2_polyTime.comp (g := fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
      ((q.1.1.1, q.1.1.2.1), q.1.1.2.2.2.1, q.1.1.2.2.2.2, q.2)) (by polytime)
  have hact : ComputableInPolyTime (fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
      actS q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.2) (encPair (encPair encTV encFVec) encUnary) encBool :=
    actS_polyTime' (by polytime) (by polytime) (by polytime) (by polytime)
  have hsm : ComputableInPolyTime (fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
      q.1.1.2.1) (encPair (encPair encTV encFVec) encUnary) (encList SumPres.enc) := by polytime
  have := mdimS_polyTime' hsm
  have hsome : ComputableInPolyTime (fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
      (q.1.1.2.1.getD q.2 defS).src₁.isSome) (encPair (encPair encTV encFVec) encUnary) encBool := by
    polytime
  unfold trivStep2
  refine ComputableInPolyTime.ite hact (ComputableInPolyTime.ite hsome (by polytime) ?_) (by polytime)
  polytime

theorem trivVec2_polyTime : ComputableInPolyTime
    (fun x : ℕ × List SumPres × List FVec × FVec × FVec =>
      trivVec2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encTV encFVec := by
  have hsm : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec × FVec × FVec => x.2.1)
      encTV (encList SumPres.enc) := by polytime
  have hn := mdimS_polyTime' hsm
  have hp : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec × FVec × FVec => x.1)
      encTV encUnary := by polytime
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
        (fun (par : ℕ × List SumPres × List FVec × FVec × FVec) (acc : FVec) (j : ℕ) =>
          trivStep2 par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 acc j) q.1.1 q.1.2 q.2)
      (encPair (encPair encTV encFVec) encUnary) encFVec := trivStep2_polyTime
  have hB : PolyBounded (fun x => (encTV x).length)
      (fun x : ℕ × List SumPres × List FVec × FVec × FVec =>
        mdimS x.2.1 * (2 * (2 * x.1 + 1) + 1)) := by growth_poly
  unfold trivVec2
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (par := fun x : ℕ × List SumPres × List FVec × FVec × FVec => x)
    (step := fun (par : ℕ × List SumPres × List FVec × FVec × FVec) (acc : FVec) (j : ℕ) =>
      trivStep2 par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 acc j)
    id' (by polytime) (zeroV_polyTime' hn) hstep hB fun x acc j _ => by
      unfold trivStep2
      split_ifs
      · exact Nat.le_add_right _ _
      · exact (length_encFVec_good (goodV_vecAddP _ _ _ _)).trans (Nat.le_add_left _ _)
      · exact Nat.le_add_right _ _

theorem goodV_trivVec2 (p : ℕ) (summ : List SumPres) (rel : List FVec) (x y : FVec) :
    GoodV p (mdimS summ) (trivVec2 p summ rel x y) := by
  unfold trivVec2
  suffices h : ∀ (l : List ℕ) (acc : FVec), GoodV p (mdimS summ) acc →
      GoodV p (mdimS summ) (l.foldl (trivStep2 p summ rel x y) acc) from
    h _ _ (goodV_zeroV _ _)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons j l ih =>
    intro acc h
    refine ih _ ?_
    unfold trivStep2
    split_ifs
    · exact h
    · exact goodV_vecAddP _ _ _ _
    · exact h

/-! ### The combinations -/

theorem combStep2_polyTime : ComputableInPolyTime
    (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ =>
      combStep2 q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.1.2 q.2)
    (encPair (encPair encCL (encList encFVec)) encUnary) (encList encFVec) := by
  have hJ : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ => q.1.1.1)
      (encPair (encPair encCL (encList encFVec)) encUnary) QTMTInst.enc := by polytime
  have hp := Deg2.Cl.q_p' hJ
  have hb := Deg2.Cl.q_budget' hJ
  have hsm : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ => q.1.1.2.1)
      (encPair (encPair encCL (encList encFVec)) encUnary) (encList SumPres.enc) := by polytime
  have hn := mdimS_polyTime' hsm
  have hfs : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ =>
        factorSearch2 q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.2)
      (encPair (encPair encCL (encList encFVec)) encUnary) (encList encFVec) :=
    factorSearch2_polyTime.comp (g := fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) ×
      List FVec) × ℕ => (q.1.1.1, q.1.1.2.1, q.1.1.2.2.1, q.1.1.2.2.2.1, q.1.1.2.2.2.2, q.2))
      (by polytime)
  have hacc : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ => q.1.2)
      (encPair (encPair encCL (encList encFVec)) encUnary) (encList encFVec) := by polytime
  have hflat : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ =>
        q.1.2.flatMap fun u => (factorSearch2 q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1
          q.1.1.2.2.2.2 q.2).map (vecAddP q.1.1.1.field.p (mdimS q.1.1.2.1) u))
      (encPair (encPair encCL (encList encFVec)) encUnary) (encList encFVec) := by
    refine flatMapWithInput hacc ?_
    refine mapWithInput (hfs.comp (fst _ _)) ?_
    exact vecAddP_polyTime' ((hp.comp (fst _ _)).comp (fst _ _)) ((hn.comp (fst _ _)).comp (fst _ _))
      ((snd _ _).comp (fst _ _)) (snd _ _)
  unfold combStep2
  polytime

theorem combineL2_good (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec)
    (l : List ℕ) : GoodCL J.field.p (mdimS summ) J.budget
      (l.foldl (combStep2 J summ rel x y) [trivVec2 J.field.p summ rel x y]) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, fun u hu => ?_⟩
    rcases List.mem_singleton.1 hu with rfl
    exact goodV_trivVec2 _ _ _ _ _
  | append_singleton l i ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨(List.length_take_le _ _).trans (le_max_left _ _), fun u hu => ?_⟩
    obtain ⟨u', -, hu⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hu)
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hu
    exact goodV_vecAddP _ _ _ _

theorem combineL2_polyTime : ComputableInPolyTime
    (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec =>
      combineL2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encCL (encList encFVec) := by
  have hJ : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec => x.1)
      encCL QTMTInst.enc := by polytime
  have hp := Deg2.Cl.q_p' hJ
  have hd := Deg2.Cl.q_dims' hJ
  have hb := Deg2.Cl.q_budget' hJ
  have hsm : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec => x.2.1)
      encCL (encList SumPres.enc) := by polytime
  have hn := mdimS_polyTime' hsm
  have hinit : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec =>
      [trivVec2 x.1.field.p x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2]) encCL (encList encFVec) := by
    have := trivVec2_polyTime.comp (g := fun x : QTMTInst × List SumPres × List FVec × FVec × FVec =>
      (x.1.field.p, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)) (by polytime)
    polytime
  have hstep : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ =>
        (fun (par : QTMTInst × List SumPres × List FVec × FVec × FVec) (acc : List FVec) (i : ℕ) =>
          combStep2 par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 acc i) q.1.1 q.1.2 q.2)
      (encPair (encPair encCL (encList encFVec)) encUnary) (encList encFVec) := combStep2_polyTime
  have hlist : ComputableInPolyTime
      (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec => List.range x.1.dims.length)
      encCL (encList encUnary) := by polytime
  have hB : PolyBounded (fun x => (encCL x).length)
      (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec =>
        max (x.1.budget * x.1.budget) 1 *
          (2 * (mdimS x.2.1 * (2 * (2 * x.1.field.p + 1) + 1)) + 1)) := by growth_poly
  unfold combineL2
  exact ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : QTMTInst × List SumPres × List FVec × FVec × FVec => x)
    (step := fun (par : QTMTInst × List SumPres × List FVec × FVec × FVec) (acc : List FVec)
      (i : ℕ) => combStep2 par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 acc i)
    id' hlist hinit hstep hB fun x k _ => by
      have h := combineL2_good x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        ((List.range x.1.dims.length).take k)
      exact (length_encList_le _ _ (b := mdimS x.2.1 * (2 * (2 * x.1.field.p + 1) + 1))
        fun u hu => length_encFVec_good (h.2 u hu)).trans (Nat.mul_le_mul_right _ h.1)

/-! ### The representatives and the algorithm -/

theorem denGens_polyTime : ComputableInPolyTime (fun x : ℕ × List SumPres => denGens x.1 x.2)
    (encPair encUnary (encList SumPres.enc)) (encList encFVec) := by
  have hsm : ComputableInPolyTime (fun x : ℕ × List SumPres => x.2)
      (encPair encUnary (encList SumPres.enc)) (encList SumPres.enc) := snd _ _
  have hph := phiRows_polyTime.comp hsm
  have hps := psiRows_polyTime
  have hn := mdimS_polyTime' hsm
  have hp : ComputableInPolyTime (fun x : ℕ × List SumPres => x.1)
      (encPair encUnary (encList SumPres.enc)) encUnary := fst _ _
  unfold denGens
  have hA : ComputableInPolyTime (fun x : ℕ × List SumPres => phiRows x.2 ++ psiRows x.1 x.2)
      (encPair encUnary (encList SumPres.enc)) encFMat := by polytime
  exact W6Cl.kernel_polyTime' hp (by polytime) hn hA

theorem phiAS_polyTime : ComputableInPolyTime (fun x : List SumPres × ℕ => phiAS x.1 x.2)
    (encPair (encList SumPres.enc) encUnary) encFMat := by
  have hS : ComputableInPolyTime (fun x : List SumPres × ℕ => x.1.getD x.2 defS)
      (encPair (encList SumPres.enc) encUnary) SumPres.enc := by polytime
  have hsm : ComputableInPolyTime (fun x : List SumPres × ℕ => x.1)
      (encPair (encList SumPres.enc) encUnary) (encList SumPres.enc) := fst _ _
  have hj : ComputableInPolyTime (fun x : List SumPres × ℕ => x.2)
      (encPair (encList SumPres.enc) encUnary) encUnary := snd _ _
  have hdim := mdimS_polyTime' hsm
  have hoff := offM_polyTime' hsm hj
  have hm := mS_polyTime' hS
  have hcode : ComputableInPolyTime (fun x : List SumPres × ℕ => codeA (x.1.getD x.2 defS))
      (encPair (encList SumPres.enc) encUnary) encUnary := by
    have := sp_a' hS
    have := sp_b' hS
    have := sp_kind' hS
    unfold codeA; polytime
  have h1 := condF_polyTime' hS hcode
  have h2 := condF_polyTime' hS (by polytime : ComputableInPolyTime (fun _ : List SumPres × ℕ => 0)
    (encPair (encList SumPres.enc) encUnary) encUnary)
  have hf1 : ComputableInPolyTime (fun q : (List SumPres × ℕ) × FVec =>
      padRow (mdimS q.1.1) (offM q.1.1 q.1.2) (mS (q.1.1.getD q.1.2 defS)) q.2)
      (encPair (encPair (encList SumPres.enc) encUnary) encFVec) encFVec :=
    padRow_polyTime' (hdim.comp (fst _ _)) (hoff.comp (fst _ _)) (hm.comp (fst _ _)) (snd _ _)
  have hf2 : ComputableInPolyTime (fun q : (List SumPres × ℕ) × FVec =>
      padRow (mdimS q.1.1) (offM q.1.1 q.1.2 + mS (q.1.1.getD q.1.2 defS))
        (mS (q.1.1.getD q.1.2 defS)) q.2)
      (encPair (encPair (encList SumPres.enc) encUnary) encFVec) encFVec :=
    padRow_polyTime' (hdim.comp (fst _ _)) ((unary_add' hoff hm).comp (fst _ _))
      (hm.comp (fst _ _)) (snd _ _)
  have hA := mapWithInput (f := fun (x : List SumPres × ℕ) (row : FVec) =>
    padRow (mdimS x.1) (offM x.1 x.2) (mS (x.1.getD x.2 defS)) row) h1 hf1
  have hB := mapWithInput (f := fun (x : List SumPres × ℕ) (row : FVec) =>
    padRow (mdimS x.1) (offM x.1 x.2 + mS (x.1.getD x.2 defS)) (mS (x.1.getD x.2 defS)) row)
    h2 hf2
  unfold phiAS
  exact (listAppend encFVec).comp (g := fun x : List SumPres × ℕ =>
    ((condF (x.1.getD x.2 defS) (codeA (x.1.getD x.2 defS))).map
        (fun row => padRow (mdimS x.1) (offM x.1 x.2) (mS (x.1.getD x.2 defS)) row),
      (condF (x.1.getD x.2 defS) 0).map
        (fun row => padRow (mdimS x.1) (offM x.1 x.2 + mS (x.1.getD x.2 defS))
          (mS (x.1.getD x.2 defS)) row))) (hA.prod hB)

theorem phiA_polyTime : ComputableInPolyTime phiA (encList SumPres.enc) encFMat := by
  unfold phiA
  exact flatMapWithInput (by polytime) (phiAS_polyTime.comp (g := fun x : List SumPres × ℕ =>
    (x.1, x.2)) (by polytime))

theorem repOf_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List SumPres × List FVec) × FVec => repOf x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair encPSR encFVec) (encList encFVec) := by
  have hsm : ComputableInPolyTime (fun x : (ℕ × List SumPres × List FVec) × FVec => x.1.2.1)
      (encPair encPSR encFVec) (encList SumPres.enc) := by polytime
  have hph := phiA_polyTime.comp hsm
  have hdim := mdimS_polyTime' hsm
  have hp : ComputableInPolyTime (fun x : (ℕ × List SumPres × List FVec) × FVec => x.1.1)
      (encPair encPSR encFVec) encUnary := by polytime
  have hr : ComputableInPolyTime (fun x : (ℕ × List SumPres × List FVec) × FVec => x.1.2.2)
      (encPair encPSR encFVec) (encList encFVec) := by polytime
  have hsys : ComputableInPolyTime (fun x : (ℕ × List SumPres × List FVec) × FVec =>
      sysA x.1.1 x.1.2.1 x.1.2.2) (encPair encPSR encFVec) encFMat := by
    unfold sysA; polytime
  have hrhs : ComputableInPolyTime (fun x : (ℕ × List SumPres × List FVec) × FVec =>
      rhsA x.1.1 x.1.2.1 x.2) (encPair encPSR encFVec) encFVec := by
    unfold rhsA; polytime
  have hsol := GroupIsoSec.CohomAlg2.solve_polyTime' hp (by polytime) (by polytime) hsys hrhs
  unfold repOf
  polytime

theorem shiftAlg2_polyTime : ComputableInPolyTime shiftAlg2 W5Cl.encStepIn
    (encList QTMTInst.encFVec) := by
  have hJ : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.1)
      encStepIn QTMTInst.enc := by polytime
  have ho : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.2.1)
      encStepIn ReprRedOut.enc := by polytime
  have hsm := m_summands.comp (o_model.comp ho)
  have hrel : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec =>
      q.2.1.model.rel) encStepIn (encList encFVec) :=
    ((by polytime : ComputableInPolyTime (fun t : List SumPres × List FVec => t.2)
      (encPair (encList SumPres.enc) (encList QTMTInst.encFVec)) (encList encFVec)).comp
        (of_eq (f := fun M : ModelPres => (M.summands, M.rel)) fun _ => rfl)).comp (o_model.comp ho)
  have hp := Deg2.Cl.q_p' hJ
  have hden := denGens_polyTime.comp (g := fun q : QTMTInst × ReprRedOut × FVec × FVec =>
    (q.1.field.p, q.2.1.model.summands)) (hp.prod hsm)
  have hrA : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec =>
      relA q.1.field.p q.2.1.model.summands q.2.1.model.rel) encStepIn (encList encFVec) := by
    unfold relA; polytime
  have hc := combineL2_polyTime.comp (g := fun q : QTMTInst × ReprRedOut × FVec × FVec =>
    (q.1, q.2.1.model.summands, relA q.1.field.p q.2.1.model.summands q.2.1.model.rel, q.2.2.1,
      q.2.2.2)) (by polytime)
  unfold shiftAlg2
  refine flatMapWithInput hc ?_
  exact repOf_polyTime.comp (g := fun q : (QTMTInst × ReprRedOut × FVec × FVec) × FVec =>
    ((q.1.1.field.p, q.1.2.1.model.summands,
      relA q.1.1.field.p q.1.2.1.model.summands q.1.2.1.model.rel), q.2))
    (((hp.comp (fst _ _)).prod ((hsm.comp (fst _ _)).prod (hrA.comp (fst _ _)))).prod (snd _ _))

end GroupIso.W10Shifts
