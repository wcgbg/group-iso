import GroupIso.ThreeTensor.TTI2.Deep.G2.AltDefs
import GroupIso.ThreeTensor.TTI2.Deep.G2.PadPres
import GroupIso.ThreeTensor.TTI2.Deep.G5.PolyFind
import GroupIso.Algo.FpLinAlg.PolyTime
import GroupIso.Deg2.Alg2.FpArithPolyTime
import GroupIso.MatrixGroup.AltDom.ActPolyParts

/-!
# Step G2 for an alternating component: polynomial time

Not a section of the paper: the presentation of `TTI2/Deep/G2/AltDefs.lean` is computed in
polynomial time from the call and the output of `app:matrix-alternating-realization`. Every list
is a `map` over a range of polynomial length (the dimensions `a`, `m` are listed in unary in the
output, and `dim Z' = (a m / dim V_k) dim Z`), the sums are folds, and the section and the kernel
are computed by `FpLA.solve` and `FpLA.kernel`.
-/

namespace GroupIso.W11DeepG2

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt encQT tuple_polyTime)
open GroupIso.Deg2 (EvalQTMTInst CataloguePres)
open GroupIso.Deg2.Alg2 (qtmtOfTuple_polyTime)
open GroupIso.Deg2.Alg2.FpA (unitV unitV_polyTime')
open GroupIso.MatrixGroup (AltRealOut encAltRealOut)
open QTMTInst (encFVec encFMat encElt)
open GroupIso.GroupIsoSec.ModAlg (velt velt_polyTime')

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

theorem rEntry_eq (p m : ℕ) (l : List ℕ) (M : FMat) (i i' : ℕ) :
    rEntry p m l M i i' = if (l.getD (i' / m) 0 == i / m) then
      [velt (M.getD (i % m) []) (i' % m) % p] else [0] := by
  unfold rEntry
  simp

theorem rEntry_polyTime' {p m i i' : γ → ℕ} {l : γ → List ℕ} {M : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hl : ComputableInPolyTime l enc (encList encUnary)) (hM : ComputableInPolyTime M enc encFMat)
    (hi : ComputableInPolyTime i enc encUnary) (hi' : ComputableInPolyTime i' enc encUnary) :
    ComputableInPolyTime (fun c => rEntry (p c) (m c) (l c) (M c) (i c) (i' c)) enc encElt := by
  simp only [rEntry_eq]
  have hv : ComputableInPolyTime (fun c => velt ((M c).getD (i c % m c) []) (i' c % m c)) enc
      encUnary := velt_polyTime' (by polytime) (by polytime)
  polytime

theorem rMat_polyTime' {p a m : γ → ℕ} {l : γ → List ℕ} {M : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hl : ComputableInPolyTime l enc (encList encUnary)) (hM : ComputableInPolyTime M enc encFMat) :
    ComputableInPolyTime (fun c => rMat (p c) (a c) (m c) (l c) (M c)) enc encFMat := by
  unfold rMat
  have hr : ComputableInPolyTime (fun c => List.range (a c * m c)) enc (encList encUnary) := by
    polytime
  have hrow : ComputableInPolyTime (fun q : γ × ℕ => (List.range (a q.1 * m q.1)).map
      fun i' => rEntry (p q.1) (m q.1) (l q.1) (M q.1) q.2 i') (encPair enc encUnary) encFVec := by
    have hr' : ComputableInPolyTime (fun q : γ × ℕ => List.range (a q.1 * m q.1))
        (encPair enc encUnary) (encList encUnary) := hr.comp (fst _ _)
    exact mapWithInput (f := fun (q : γ × ℕ) i' => rEntry (p q.1) (m q.1) (l q.1) (M q.1) q.2 i')
      hr' (rEntry_polyTime' (hp.comp ((fst _ _).comp (fst _ _)))
        (hm.comp ((fst _ _).comp (fst _ _))) (hl.comp ((fst _ _).comp (fst _ _)))
        (hM.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)) (snd _ _))
  exact mapWithInput (f := fun c i => (List.range (a c * m c)).map
      fun i' => rEntry (p c) (m c) (l c) (M c) i i') hr hrow

/-- Projections of the output of `app:matrix-alternating-realization`. -/
theorem oA_polyTime' {o : γ → AltRealOut} (ho : ComputableInPolyTime o enc encAltRealOut) :
    ComputableInPolyTime (fun c => (o c).1) enc encUnary := (fst _ _).comp ho

theorem oM_polyTime' {o : γ → AltRealOut} (ho : ComputableInPolyTime o enc encAltRealOut) :
    ComputableInPolyTime (fun c => (o c).2.1) enc encUnary := (fst _ _).comp ((snd _ _).comp ho)

theorem oE_polyTime' {o : γ → AltRealOut} (ho : ComputableInPolyTime o enc encAltRealOut) :
    ComputableInPolyTime (fun c => (o c).2.2.2.1) enc encFMat :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ho)))

theorem oP_polyTime' {o : γ → AltRealOut} (ho : ComputableInPolyTime o enc encAltRealOut) :
    ComputableInPolyTime (fun c => (o c).2.2.2.2.1) enc (encList (encList encUnary)) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ho))))

theorem oU_polyTime' {o : γ → AltRealOut} (ho : ComputableInPolyTime o enc encAltRealOut) :
    ComputableInPolyTime (fun c => (o c).2.2.2.2.2) enc (encList encFMat) :=
  (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ho))))

theorem rMatJ_polyTime' {p j : γ → ℕ} {o : γ → AltRealOut}
    (hp : ComputableInPolyTime p enc encUnary) (ho : ComputableInPolyTime o enc encAltRealOut)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun c => rMatJ (p c) (o c) (j c)) enc encFMat := by
  unfold rMatJ
  have ha := oA_polyTime' ho
  have hm := oM_polyTime' ho
  have hP := oP_polyTime' ho
  have hU := oU_polyTime' ho
  have hmu : ComputableInPolyTime (fun c => muL (o c) (j c)) enc encFMat := by
    have hur := GroupIso.W10DeepG2.unitRows_polyTime.comp hm
    unfold muL
    polytime
  exact rMat_polyTime' hp ha hm
    (GroupIso.W5AltDom.fixPerm_polyTime' ha (by polytime)) hmu

theorem summL_polyTime' {a m : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun c => summL (a c) (m c)) enc (encList (encList encFVec)) := by
  unfold summL
  have hr : ComputableInPolyTime (fun c => List.range (a c)) enc (encList encUnary) := by
    polytime
  have hin : ComputableInPolyTime (fun q : γ × ℕ => (List.range (m q.1)).map
      fun κ => unitV (a q.1 * m q.1) (κ + m q.1 * q.2)) (encPair enc encUnary) (encList encFVec) := by
    have hr' : ComputableInPolyTime (fun q : γ × ℕ => List.range (m q.1)) (encPair enc encUnary)
        (encList encUnary) := by
      have := hm.comp (fst enc encUnary); polytime
    refine mapWithInput (f := fun (q : γ × ℕ) κ => unitV (a q.1 * m q.1) (κ + m q.1 * q.2)) hr' ?_
    refine unitV_polyTime' ?_ ?_
    · have h1 := ha.comp ((fst _ _).comp (fst (encPair enc encUnary) encUnary))
      have h2 := hm.comp ((fst _ _).comp (fst (encPair enc encUnary) encUnary))
      polytime
    · have h2 := hm.comp ((fst _ _).comp (fst (encPair enc encUnary) encUnary))
      have h3 : ComputableInPolyTime (fun x : (γ × ℕ) × ℕ => x.1.2) (encPair (encPair enc encUnary)
          encUnary) encUnary := (snd _ _).comp (fst _ _)
      polytime
  exact mapWithInput (f := fun c ν => (List.range (m c)).map
    fun κ => unitV (a c * m c) (κ + m c * ν)) hr hin

theorem catOfTuple_polyTime' {t : γ → ℕ × List (List (List FVec)) × List (List (List ℕ)) ×
      List (List ℕ × List (FElt × ℕ))}
    (ht : ComputableInPolyTime t enc (encPair encUnary (encPair (encList (encList (encList encFVec)))
      (encPair (encList (encList (encList encUnary)))
        (encList (encPair (encList encUnary) (encList (encPair encElt encUnary)))))))) :
    ComputableInPolyTime (fun c => CataloguePres.equivTuple.symm (t c)) enc CataloguePres.enc :=
  GroupIso.W10DeepG2.catOfTuple_polyTime.comp ht

theorem catA_polyTime' {o : γ → AltRealOut} {g : γ → ℕ}
    (ho : ComputableInPolyTime o enc encAltRealOut) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun c => catA (o c) (g c)) enc CataloguePres.enc := by
  have e : (fun c => catA (o c) (g c)) = fun c => CataloguePres.equivTuple.symm
      (1, [summL (o c).1 (o c).2.1], (List.range (g c)).map
        (fun j => [GroupIso.W4AltDom.fixPerm (o c).1 ((o c).2.2.2.2.1.getD j [])]), []) := rfl
  rw [e]
  have ha := oA_polyTime' ho
  have hm := oM_polyTime' ho
  have hP := oP_polyTime' ho
  have hs := summL_polyTime' ha hm
  have hr : ComputableInPolyTime (fun c => List.range (g c)) enc (encList encUnary) := by polytime
  have hf : ComputableInPolyTime (fun q : γ × ℕ =>
      [GroupIso.W4AltDom.fixPerm (o q.1).1 ((o q.1).2.2.2.2.1.getD q.2 [])])
      (encPair enc encUnary) (encList (encList encUnary)) := by
    have ha' := ha.comp (fst enc encUnary)
    have hP' := hP.comp (fst enc encUnary)
    have hg : ComputableInPolyTime (fun q : γ × ℕ => (o q.1).2.2.2.2.1.getD q.2 [])
        (encPair enc encUnary) (encList encUnary) :=
      (listGetD (encA := encList encUnary) (encL := encList (encList encUnary)) ([] : List ℕ)).comp (hP'.prod (snd _ _))
    have h1 := GroupIso.W5AltDom.fixPerm_polyTime' ha' hg
    polytime
  have hl := mapWithInput (f := fun c j =>
    [GroupIso.W4AltDom.fixPerm (o c).1 ((o c).2.2.2.2.1.getD j [])]) hr hf
  refine catOfTuple_polyTime' ?_
  polytime

theorem sumRows_polyTime' {a m : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun c => sumRows (a c) (m c)) enc encFMat := by
  unfold sumRows
  have hr : ComputableInPolyTime (fun c => List.range (m c)) enc (encList encUnary) := by polytime
  have hrow : ComputableInPolyTime (fun q : γ × ℕ => (List.range (a q.1 * m q.1)).map
      fun i => [if i % m q.1 = q.2 then 1 else 0]) (encPair enc encUnary) encFVec := by
    have ha' := ha.comp (fst enc encUnary)
    have hm' := hm.comp (fst enc encUnary)
    have hr' : ComputableInPolyTime (fun q : γ × ℕ => List.range (a q.1 * m q.1))
        (encPair enc encUnary) (encList encUnary) := by polytime
    refine mapWithInput (f := fun (q : γ × ℕ) i => [if i % m q.1 = q.2 then 1 else 0]) hr' ?_
    have hm'' := hm.comp ((fst _ _).comp (fst (encPair enc encUnary) encUnary))
    have hk : ComputableInPolyTime (fun x : (γ × ℕ) × ℕ => x.1.2)
        (encPair (encPair enc encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
    have e : (fun x : (γ × ℕ) × ℕ => [if x.2 % m x.1.1 = x.1.2 then 1 else 0]) =
        fun x => [if (x.2 % m x.1.1 == x.1.2) then 1 else 0] := by
      funext x; by_cases h : x.2 % m x.1.1 = x.1.2 <;> simp [h]
    rw [e]
    polytime
  exact mapWithInput (f := fun c κ => (List.range (a c * m c)).map
    fun i => [if i % m c = κ then 1 else 0]) hr hrow

theorem zerosV_polyTime' {n : γ → ℕ} (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun c => zerosV (n c)) enc encFVec := by
  unfold zerosV
  polytime

theorem augA_polyTime' {dk : γ → ℕ} {o : γ → AltRealOut}
    (hdk : ComputableInPolyTime dk enc encUnary) (ho : ComputableInPolyTime o enc encAltRealOut) :
    ComputableInPolyTime (fun c => augA (dk c) (o c)) enc encFMat := by
  unfold augA
  have h1 := oE_polyTime' ho
  have h2 := sumRows_polyTime' (oA_polyTime' ho) (oM_polyTime' ho)
  have hr : ComputableInPolyTime (fun c => List.range (dk c)) enc (encList encUnary) := by polytime
  have hg : ComputableInPolyTime (fun q : γ × ℕ => (o q.1).2.2.2.1.getD q.2 [])
      (encPair enc encUnary) encFVec :=
    (listGetD (encA := encFVec) (encL := encList encFVec) ([] : FVec)).comp
      ((h1.comp (fst enc encUnary)).prod (snd _ _))
  have hm := mapWithInput (f := fun c i => (o c).2.2.2.1.getD i []) hr hg
  polytime

theorem secCol_polyTime' {p dk i : γ → ℕ} {o : γ → AltRealOut}
    (hp : ComputableInPolyTime p enc encUnary) (hdk : ComputableInPolyTime dk enc encUnary)
    (ho : ComputableInPolyTime o enc encAltRealOut) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun c => secCol (p c) (dk c) (o c) (i c)) enc encFVec := by
  unfold secCol
  have ha := oA_polyTime' ho
  have hm := oM_polyTime' ho
  have hA := augA_polyTime' hdk ho
  have hz1 := zerosV_polyTime' hm
  have hz2 := zerosV_polyTime' (n := fun c => (o c).1 * (o c).2.1) (by polytime)
  have hu := unitV_polyTime' hdk hi
  have hs := GroupIso.FpLA.solve_polyTime.comp (g := fun c => ((p c, dk c + (o c).2.1,
    (o c).1 * (o c).2.1, augA (dk c) (o c)), unitV (dk c) (i c) ++ zerosV (o c).2.1)) (by polytime)
  exact optionGetDWithInput hs hz2

theorem secCols_polyTime' {p dk : γ → ℕ} {o : γ → AltRealOut}
    (hp : ComputableInPolyTime p enc encUnary) (hdk : ComputableInPolyTime dk enc encUnary)
    (ho : ComputableInPolyTime o enc encAltRealOut) :
    ComputableInPolyTime (fun c => secCols (p c) (dk c) (o c)) enc (encList encFVec) := by
  unfold secCols
  have hr : ComputableInPolyTime (fun c => List.range (dk c)) enc (encList encUnary) := by polytime
  exact mapWithInput (f := fun c i => secCol (p c) (dk c) (o c) i) hr
    (secCol_polyTime' (hp.comp (fst _ _)) (hdk.comp (fst _ _)) (ho.comp (fst _ _)) (snd _ _))

theorem kerCols_polyTime' {p dk : γ → ℕ} {o : γ → AltRealOut}
    (hp : ComputableInPolyTime p enc encUnary) (hdk : ComputableInPolyTime dk enc encUnary)
    (ho : ComputableInPolyTime o enc encAltRealOut) :
    ComputableInPolyTime (fun c => kerCols (p c) (dk c) (o c)) enc (encList encFVec) := by
  unfold kerCols
  have ha := oA_polyTime' ho
  have hm := oM_polyTime' ho
  have hA := augA_polyTime' hdk ho
  exact GroupIso.FpLA.kernel_polyTime.comp (g := fun c => (p c, dk c + (o c).2.1,
    (o c).1 * (o c).2.1, augA (dk c) (o c))) (by polytime)

theorem sumModP_polyTime' {p nk : γ → ℕ} {x : γ → ℕ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hnk : ComputableInPolyTime nk enc encUnary)
    (hx : ComputableInPolyTime (fun q : γ × ℕ => x q.1 q.2) (encPair enc encUnary) encUnary) :
    ComputableInPolyTime (fun c => sumModP (p c) (nk c) (x c)) enc encUnary := by
  unfold sumModP
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun c => c) (list := fun c => List.range (nk c)) (init := fun _ => 0)
    (step := fun c acc j => (acc + x c j) % max (p c) 1)
    id' (by polytime) (const 0) ?_ (B := fun c => p c + 1) ?_ ?_
  · have hx' : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => x q.1.1 q.2)
        (encPair (encPair enc encUnary) encUnary) encUnary :=
      hx.comp (g := fun q : (γ × ℕ) × ℕ => (q.1.1, q.2)) (((fst _ _).comp (fst _ _)).prod (snd _ _))
    have hp' : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => p q.1.1)
        (encPair (encPair enc encUnary) encUnary) encUnary := hp.comp ((fst _ _).comp (fst _ _))
    have ha : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => q.1.2)
        (encPair (encPair enc encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
    polytime
  · refine PolyBounded.mono (hp.polyBounded_length.add (PolyBounded.const 1)) fun c => ?_
    simp [encUnary_apply]
  · intro c i _
    simp only [encUnary_apply, List.length_replicate]
    have := GroupIso.GroupIsoSec.ModAlg.foldl_mod_le (max (p c) 1) (by omega)
      (fun acc j => acc + x c j) ((List.range (nk c)).take i) 0 (by omega)
    have h2 : max (p c) 1 ≤ p c + 1 := by omega
    exact this.trans h2

theorem dimR_polyTime' {k nk : γ → ℕ} {n : γ → ℕ × ℕ × ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hnk : ComputableInPolyTime nk enc encUnary)
    (hn : ComputableInPolyTime n enc (encPair encUnary (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun c => dimR (k c) (nk c) (n c)) enc
      (encPair encUnary (encPair encUnary encUnary)) := by
  have e : (fun c => dimR (k c) (nk c) (n c)) = fun c =>
      (if (k c == 0) then nk c else (n c).1, if (k c == 1) then nk c else (n c).2.1,
        if (k c == 2) then nk c else (n c).2.2) := by
    funext c; simp [dimR]
  rw [e]
  polytime

theorem coefN_polyTime' {k a0 a1 a2 c0 c1 c2 : γ → ℕ} {X : γ → List FVec}
    (hk : ComputableInPolyTime k enc encUnary) (hX : ComputableInPolyTime X enc (encList encFVec))
    (ha0 : ComputableInPolyTime a0 enc encUnary) (ha1 : ComputableInPolyTime a1 enc encUnary)
    (ha2 : ComputableInPolyTime a2 enc encUnary) (hc0 : ComputableInPolyTime c0 enc encUnary)
    (hc1 : ComputableInPolyTime c1 enc encUnary) (hc2 : ComputableInPolyTime c2 enc encUnary) :
    ComputableInPolyTime (fun c => coefN (k c) (X c) (a0 c) (a1 c) (a2 c) (c0 c) (c1 c) (c2 c))
      enc encUnary := by
  have hg : ∀ {i : γ → ℕ}, ComputableInPolyTime i enc encUnary →
      ComputableInPolyTime (fun c => (X c).getD (i c) []) enc encFVec := fun hi =>
    (listGetD (encA := encFVec) (encL := encList encFVec) ([] : FVec)).comp (hX.prod hi)
  have h0 := velt_polyTime' (hg hc0) ha0
  have h1 := velt_polyTime' (hg hc1) ha1
  have h2 := velt_polyTime' (hg hc2) ha2
  have e : (fun c => coefN (k c) (X c) (a0 c) (a1 c) (a2 c) (c0 c) (c1 c) (c2 c)) = fun c =>
      (if (k c == 0) then velt ((X c).getD (c0 c) []) (a0 c) else if (a0 c == c0 c) then 1 else 0) *
        ((if (k c == 1) then velt ((X c).getD (c1 c) []) (a1 c)
          else if (a1 c == c1 c) then 1 else 0) *
        (if (k c == 2) then velt ((X c).getD (c2 c) []) (a2 c)
          else if (a2 c == c2 c) then 1 else 0)) := by
    funext c; simp [coefN]
  rw [e]
  polytime

theorem liftEntry_polyTime' {p k nk t : γ → ℕ} {n : γ → ℕ × ℕ × ℕ} {X : γ → List FVec}
    {v : γ → FVec} (hp : ComputableInPolyTime p enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hnk : ComputableInPolyTime nk enc encUnary)
    (hn : ComputableInPolyTime n enc (encPair encUnary (encPair encUnary encUnary)))
    (hX : ComputableInPolyTime X enc (encList encFVec)) (hv : ComputableInPolyTime v enc encFVec)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun c => liftEntry (p c) (k c) (nk c) (n c) (X c) (v c) (t c)) enc
      encElt := by
  unfold liftEntry
  have hd := dimR_polyTime' hk hnk hn
  have ha0 : ComputableInPolyTime (fun c => t c / ((dimR (k c) (nk c) (n c)).2.1 *
      (dimR (k c) (nk c) (n c)).2.2)) enc encUnary := by polytime
  have ha1 : ComputableInPolyTime (fun c => t c / (dimR (k c) (nk c) (n c)).2.2 %
      (dimR (k c) (nk c) (n c)).2.1) enc encUnary := by polytime
  have ha2 : ComputableInPolyTime (fun c => t c % (dimR (k c) (nk c) (n c)).2.2) enc encUnary := by
    polytime
  have hD : ComputableInPolyTime (fun c => (n c).1 * ((n c).2.1 * ((n c).2.2 * 1)) + 0) enc
      encUnary := by polytime
  have hterm : ComputableInPolyTime (fun q : γ × ℕ =>
      coefN (k q.1) (X q.1) (t q.1 / ((dimR (k q.1) (nk q.1) (n q.1)).2.1 *
        (dimR (k q.1) (nk q.1) (n q.1)).2.2)) (t q.1 / (dimR (k q.1) (nk q.1) (n q.1)).2.2 %
          (dimR (k q.1) (nk q.1) (n q.1)).2.1) (t q.1 % (dimR (k q.1) (nk q.1) (n q.1)).2.2)
        (q.2 / ((n q.1).2.1 * (n q.1).2.2)) (q.2 / (n q.1).2.2 % (n q.1).2.1) (q.2 % (n q.1).2.2) *
      velt (v q.1) q.2) (encPair enc encUnary) encUnary := by
    have hn' := hn.comp (fst enc encUnary)
    have hq : ComputableInPolyTime (fun q : γ × ℕ => q.2) (encPair enc encUnary) encUnary :=
      snd _ _
    have hc := coefN_polyTime' (hk.comp (fst enc encUnary)) (hX.comp (fst enc encUnary))
      (ha0.comp (fst enc encUnary)) (ha1.comp (fst enc encUnary)) (ha2.comp (fst enc encUnary))
      (c0 := fun q : γ × ℕ => q.2 / ((n q.1).2.1 * (n q.1).2.2))
      (c1 := fun q : γ × ℕ => q.2 / (n q.1).2.2 % (n q.1).2.1)
      (c2 := fun q : γ × ℕ => q.2 % (n q.1).2.2) (by polytime) (by polytime) (by polytime)
    exact unary_mul' hc (velt_polyTime' (hv.comp (fst enc encUnary)) hq)
  have hs := sumModP_polyTime' (x := fun c t' =>
      coefN (k c) (X c) (t c / ((dimR (k c) (nk c) (n c)).2.1 *
        (dimR (k c) (nk c) (n c)).2.2)) (t c / (dimR (k c) (nk c) (n c)).2.2 %
          (dimR (k c) (nk c) (n c)).2.1) (t c % (dimR (k c) (nk c) (n c)).2.2)
        (t' / ((n c).2.1 * (n c).2.2)) (t' / (n c).2.2 % (n c).2.1) (t' % (n c).2.2) *
      velt (v c) t') hp hD hterm
  polytime

theorem liftAt_polyTime' {p k nk : γ → ℕ} {n : γ → ℕ × ℕ × ℕ} {X : γ → List FVec}
    {v : γ → FVec} (hp : ComputableInPolyTime p enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hnk : ComputableInPolyTime nk enc encUnary)
    (hn : ComputableInPolyTime n enc (encPair encUnary (encPair encUnary encUnary)))
    (hX : ComputableInPolyTime X enc (encList encFVec)) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun c => liftAt (p c) (k c) (nk c) (n c) (X c) (v c)) enc encFVec := by
  unfold liftAt
  have hd := dimR_polyTime' hk hnk hn
  have hr : ComputableInPolyTime (fun c => List.range ((dimR (k c) (nk c) (n c)).1 *
      ((dimR (k c) (nk c) (n c)).2.1 * ((dimR (k c) (nk c) (n c)).2.2 * 1)) + 0)) enc
      (encList encUnary) := by polytime
  exact mapWithInput (f := fun c t => liftEntry (p c) (k c) (nk c) (n c) (X c) (v c) t) hr
    (liftEntry_polyTime' (hp.comp (fst _ _)) (hk.comp (fst _ _)) (hnk.comp (fst _ _))
      (hn.comp (fst _ _)) (hX.comp (fst _ _)) (hv.comp (fst _ _)) (snd _ _))

theorem unitL_polyTime' {n : γ → ℕ} (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun c => unitL (n c)) enc (encList encFVec) := by
  unfold unitL
  have hr : ComputableInPolyTime (fun c => List.range (n c)) enc (encList encUnary) := by polytime
  exact mapWithInput (f := fun c i => unitV (n c) i) hr
    (unitV_polyTime' (hn.comp (fst _ _)) (snd _ _))

end Compositional


/-! ### The presentation in tuple form -/

/-- The dimensions of the arguments, from the tuple. -/
def dims3T (t : QTMTInst.Tuple) : ℕ × ℕ × ℕ :=
  (t.2.2.2.1.getD 0 0, t.2.2.2.1.getD 1 0, t.2.2.2.1.getD 2 0)

/-- The lift, from the tuple. -/
def liftZT (t : QTMTInst.Tuple) (k : ℕ) (o : AltRealOut) (v : FVec) : FVec :=
  liftAt t.1.1 k (o.1 * o.2.1) (dims3T t) (secCols t.1.1 (t.2.2.2.1.getD k 0) o) v

/-- The images of the unit vectors under `K` at the position `k`. -/
def kerVecs (p k am : ℕ) (n3 : ℕ × ℕ × ℕ) (K : List FVec) : List FVec :=
  (unitL ((dimR k K.length n3).1 * ((dimR k K.length n3).2.1 * ((dimR k K.length n3).2.2 * 1))
    + 0)).map (liftAt p k am (dimR k K.length n3) K)

theorem kerVecs_polyTime (k : ℕ) : ComputableInPolyTime
    (fun x : ℕ × ℕ × (ℕ × ℕ × ℕ) × List FVec => kerVecs x.1 k x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encPair encUnary (encPair encUnary encUnary))
      (encList encFVec)))) (encList encFVec) := by
  unfold kerVecs
  have hK : ComputableInPolyTime (fun x : ℕ × ℕ × (ℕ × ℕ × ℕ) × List FVec => x.2.2.2) (encPair encUnary (encPair encUnary (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFVec)))) (encList encFVec) := by polytime
  have hn := dimR_polyTime' (k := fun _ => k) (nk := fun x : ℕ × ℕ × (ℕ × ℕ × ℕ) × List FVec =>
    x.2.2.2.length) (n := fun x => x.2.2.1) (const k) (by polytime) (by polytime)
  have hN : ComputableInPolyTime (fun x : ℕ × ℕ × (ℕ × ℕ × ℕ) × List FVec =>
    (dimR k x.2.2.2.length x.2.2.1).1 * ((dimR k x.2.2.2.length x.2.2.1).2.1 *
      ((dimR k x.2.2.2.length x.2.2.1).2.2 * 1)) + 0) (encPair encUnary (encPair encUnary (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFVec)))) encUnary := by
    have h1 := (fst _ _).comp hn
    have h2 := (fst _ _).comp ((snd _ _).comp hn)
    have h3 := (snd _ _).comp ((snd _ _).comp hn)
    exact unary_add' (unary_mul' h1 (unary_mul' h2 (unary_mul' h3 (const 1)))) (const 0)
  have hu := unitL_polyTime' hN
  have hp : ComputableInPolyTime (fun x : ℕ × ℕ × (ℕ × ℕ × ℕ) × List FVec => x.1) (encPair encUnary (encPair encUnary (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFVec)))) encUnary := fst _ _
  have ham : ComputableInPolyTime (fun x : ℕ × ℕ × (ℕ × ℕ × ℕ) × List FVec => x.2.1) (encPair encUnary (encPair encUnary (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFVec)))) encUnary := (fst _ _).comp (snd _ _)
  have hl : ComputableInPolyTime (fun q : (ℕ × ℕ × (ℕ × ℕ × ℕ) × List FVec) × FVec =>
      liftAt q.1.1 k q.1.2.1 (dimR k q.1.2.2.2.length q.1.2.2.1) q.1.2.2.2 q.2) (encPair (encPair encUnary (encPair encUnary (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFVec)))) encFVec) encFVec :=
    liftAt_polyTime' (hp.comp (fst (encPair encUnary (encPair encUnary (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFVec)))) encFVec)) (const k) (ham.comp (fst _ _)) (hn.comp (fst _ _))
      (hK.comp (fst _ _)) (snd _ _)
  exact mapWithInput hu hl

/-- The kernel vectors, from the tuple. -/
def kerZT (t : QTMTInst.Tuple) (k : ℕ) (o : AltRealOut) : List FVec :=
  kerVecs t.1.1 k (o.1 * o.2.1) (dims3T t) (kerCols t.1.1 (t.2.2.2.1.getD k 0) o)

/-- The presentation in tuple form. -/
def altT (t : QTMTInst.Tuple) (k : ℕ) (o : AltRealOut) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1 ++ [o.1 * o.2.1],
    (List.range t.2.2.2.2.1.length).map (fun j => t.2.2.2.2.1.getD j [] ++ [rMatJ t.1.1 o j]),
    GroupIso.W10DeepG2.presShapeT t.2.2.2.1.length k, kerZT t k o,
    t.2.2.2.2.2.2.2.1.map (liftZT t k o) ++ kerZT t k o,
    t.2.2.2.2.2.2.2.2.1.map (liftZT t k o), liftZT t k o t.2.2.2.2.2.2.2.2.2.1,
    liftZT t k o t.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2 * t.2.2.2.2.2.2.2.2.2.2.2 * t.2.2.2.2.2.2.2.2.2.2.2)

theorem altBase_eq_altT (I : QTMTInst) (k : ℕ) (o : AltRealOut) :
    altBase I k o = QTMTInst.equivTuple.symm (altT (QTMTInst.equivTuple I) k o) := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  simp [altT, altBase, QTMTInst.equivTuple, GroupIso.W10DeepG2.presShape,
    GroupIso.W10DeepG2.presShapeT, liftZT, liftZ, kerZT, kerZ, kerVecs, dims3T, dims3, QTMTInst.d]

theorem altT_polyTime (k : ℕ) : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
    altT x.1 k x.2) (encPair encQT encAltRealOut) encQT := by
  have ho : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut => x.2) (encPair encQT encAltRealOut) encAltRealOut :=
    snd _ _
  have hp : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut => x.1.1.1) (encPair encQT encAltRealOut) encUnary := by
    polytime
  have hd3 : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut => dims3T x.1) (encPair encQT encAltRealOut)
      (encPair encUnary (encPair encUnary encUnary)) := by
    unfold dims3T; polytime
  have hdk : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut => x.1.2.2.2.1.getD k 0)
      (encPair encQT encAltRealOut) encUnary := by polytime
  have ham : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut => x.2.1 * x.2.2.1) (encPair encQT encAltRealOut)
      encUnary := by polytime
  have hsec : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
      secCols x.1.1.1 (x.1.2.2.2.1.getD k 0) x.2) (encPair encQT encAltRealOut) (encList encFVec) :=
    secCols_polyTime' hp hdk ho
  have hker : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
      kerCols x.1.1.1 (x.1.2.2.2.1.getD k 0) x.2) (encPair encQT encAltRealOut) (encList encFVec) :=
    kerCols_polyTime' hp hdk ho
  have hlift : ComputableInPolyTime (fun q : (QTMTInst.Tuple × AltRealOut) × FVec =>
      liftZT q.1.1 k q.1.2 q.2) (encPair (encPair encQT encAltRealOut) encFVec) encFVec := by
    have h : ComputableInPolyTime (fun q : (QTMTInst.Tuple × AltRealOut) × FVec =>
        liftAt q.1.1.1.1 k (q.1.2.1 * q.1.2.2.1) (dims3T q.1.1)
          (secCols q.1.1.1.1 (q.1.1.2.2.2.1.getD k 0) q.1.2) q.2) (encPair (encPair encQT encAltRealOut) encFVec) encFVec :=
      liftAt_polyTime' (hp.comp (fst _ _)) (const k) (ham.comp (fst _ _)) (hd3.comp (fst _ _))
        (hsec.comp (fst _ _)) (snd _ _)
    exact h
  have hkz : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut => kerZT x.1 k x.2) (encPair encQT encAltRealOut)
      (encList encFVec) := by
    have h : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
        (x.1.1.1, x.2.1 * x.2.2.1, dims3T x.1, kerCols x.1.1.1 (x.1.2.2.2.1.getD k 0) x.2)) (encPair encQT encAltRealOut)
        (encPair encUnary (encPair encUnary (encPair (encPair encUnary (encPair encUnary encUnary))
          (encList encFVec)))) := hp.prod (ham.prod (hd3.prod hker))
    unfold kerZT
    exact (kerVecs_polyTime k).comp (g := fun x : QTMTInst.Tuple × AltRealOut =>
        (x.1.1.1, x.2.1 * x.2.2.1, dims3T x.1, kerCols x.1.1.1 (x.1.2.2.2.1.getD k 0) x.2)) h
  have hR : ComputableInPolyTime (fun q : (QTMTInst.Tuple × AltRealOut) × ℕ =>
      rMatJ q.1.1.1.1 q.1.2 q.2) (encPair (encPair encQT encAltRealOut) encUnary) encFMat :=
    rMatJ_polyTime' (hp.comp (fst _ _)) (ho.comp (fst _ _)) (snd _ _)
  have hrl : ComputableInPolyTime (fun q : (QTMTInst.Tuple × AltRealOut) × ℕ =>
      q.1.1.2.2.2.2.1) (encPair (encPair encQT encAltRealOut) encUnary) (encList (encList encFMat)) := by polytime
  have hg : ComputableInPolyTime (fun q : (QTMTInst.Tuple × AltRealOut) × ℕ =>
      q.1.1.2.2.2.2.1.getD q.2 []) (encPair (encPair encQT encAltRealOut) encUnary) (encList encFMat) :=
    (listGetD (encA := encList encFMat) (encL := encList (encList encFMat)) ([] : List FMat)).comp
      (hrl.prod (snd _ _))
  have hreps : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
      (List.range x.1.2.2.2.2.1.length).map (fun j => x.1.2.2.2.2.1.getD j [] ++
        [rMatJ x.1.1.1 x.2 j])) (encPair encQT encAltRealOut) (encList (encList encFMat)) := by
    have hr : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
        List.range x.1.2.2.2.2.1.length) (encPair encQT encAltRealOut) (encList encUnary) := by polytime
    have hf : ComputableInPolyTime (fun q : (QTMTInst.Tuple × AltRealOut) × ℕ =>
        q.1.1.2.2.2.2.1.getD q.2 [] ++ [rMatJ q.1.1.1.1 q.1.2 q.2]) (encPair (encPair encQT encAltRealOut) encUnary)
        (encList encFMat) := by polytime
    exact mapWithInput hr hf
  have hshape : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
      GroupIso.W10DeepG2.presShapeT x.1.2.2.2.1.length k) (encPair encQT encAltRealOut)
      (encList (encList (encPair encUnary (encPair encBool encUnary)))) :=
    GroupIso.W10DeepG2.presShapeT_polyTime.comp (g := fun x : QTMTInst.Tuple × AltRealOut =>
      (x.1.2.2.2.1.length, k)) (by polytime)
  have hN0 : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut => x.1.2.2.2.2.2.2.2.1) (encPair encQT encAltRealOut)
      (encList encFVec) := by polytime
  have hc0 : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut => x.1.2.2.2.2.2.2.2.2.1)
      (encPair encQT encAltRealOut) (encList encFVec) := by polytime
  have hN : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
      x.1.2.2.2.2.2.2.2.1.map (liftZT x.1 k x.2)) (encPair encQT encAltRealOut) (encList encFVec) :=
    mapWithInput hN0 hlift
  have hc : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
      x.1.2.2.2.2.2.2.2.2.1.map (liftZT x.1 k x.2)) (encPair encQT encAltRealOut) (encList encFVec) :=
    mapWithInput hc0 hlift
  have hx0 : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
      x.1.2.2.2.2.2.2.2.2.2.1) (encPair encQT encAltRealOut) encFVec := by polytime
  have hy0 : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
      x.1.2.2.2.2.2.2.2.2.2.2.1) (encPair encQT encAltRealOut) encFVec := by polytime
  have hx : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
      liftZT x.1 k x.2 x.1.2.2.2.2.2.2.2.2.2.1) (encPair encQT encAltRealOut) encFVec :=
    hlift.comp (g := fun x : QTMTInst.Tuple × AltRealOut => (x, x.1.2.2.2.2.2.2.2.2.2.1))
      (id'.prod hx0)
  have hy : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
      liftZT x.1 k x.2 x.1.2.2.2.2.2.2.2.2.2.2.1) (encPair encQT encAltRealOut) encFVec :=
    hlift.comp (g := fun x : QTMTInst.Tuple × AltRealOut => (x, x.1.2.2.2.2.2.2.2.2.2.2.1))
      (id'.prod hy0)
  have h1 : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut => x.1.1) (encPair encQT encAltRealOut)
      (encPair encUnary (encList encUnary)) := by polytime
  have h2 : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut => x.1.2.1) (encPair encQT encAltRealOut) encUnary := by
    polytime
  have h3 : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut => x.1.2.2.1) (encPair encQT encAltRealOut)
      (encList (encList encUnary)) := by polytime
  have h4 : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
      x.1.2.2.2.1 ++ [x.2.1 * x.2.2.1]) (encPair encQT encAltRealOut) (encList encUnary) := by polytime
  have hb : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
      x.1.2.2.2.2.2.2.2.2.2.2.2 * x.1.2.2.2.2.2.2.2.2.2.2.2 * x.1.2.2.2.2.2.2.2.2.2.2.2) (encPair encQT encAltRealOut)
      encUnary := by polytime
  have hNk : ComputableInPolyTime (fun x : QTMTInst.Tuple × AltRealOut =>
      x.1.2.2.2.2.2.2.2.1.map (liftZT x.1 k x.2) ++ kerZT x.1 k x.2) (encPair encQT encAltRealOut) (encList encFVec) := by
    polytime
  exact h1.prod (h2.prod (h3.prod (h4.prod (hreps.prod (hshape.prod (hkz.prod (hNk.prod
    (hc.prod (hx.prod (hy.prod hb))))))))))

/-- **The presentation is computed in polynomial time** from the call and the output of
`app:matrix-alternating-realization`, for a fixed argument `k`. -/
theorem altInst_polyTime (k : ℕ) : ComputableInPolyTime (fun x : QTMTInst × AltRealOut =>
    altInst x.1 k x.2) (encPair QTMTInst.enc encAltRealOut) EvalQTMTInst.enc := by
  have e : (fun x : QTMTInst × AltRealOut => altInst x.1 k x.2) = fun x =>
      EvalQTMTInst.equivTuple.symm (QTMTInst.equivTuple.symm (altT (QTMTInst.equivTuple x.1) k x.2),
        x.1.dims.length, catA x.2 x.1.gens.length) := by
    funext x
    rw [← altBase_eq_altT]
    rfl
  rw [e]
  have h1 : ComputableInPolyTime (fun x : QTMTInst × AltRealOut =>
      QTMTInst.equivTuple.symm (altT (QTMTInst.equivTuple x.1) k x.2))
      (encPair QTMTInst.enc encAltRealOut) QTMTInst.enc :=
    qtmtOfTuple_polyTime.comp ((altT_polyTime k).comp (g := fun x : QTMTInst × AltRealOut =>
      (QTMTInst.equivTuple x.1, x.2)) ((tuple_polyTime.comp (fst _ _)).prod (snd _ _)))
  have h2 : ComputableInPolyTime (fun x : QTMTInst × AltRealOut => x.1.dims.length)
      (encPair QTMTInst.enc encAltRealOut) encUnary := by
    have := GroupIso.W9Deep.qdims_polyTime.comp (fst QTMTInst.enc encAltRealOut)
    polytime
  have h3 : ComputableInPolyTime (fun x : QTMTInst × AltRealOut => catA x.2 x.1.gens.length)
      (encPair QTMTInst.enc encAltRealOut) CataloguePres.enc := by
    have := GroupIso.W9Deep.qgens_polyTime.comp (fst QTMTInst.enc encAltRealOut)
    exact catA_polyTime' (snd _ _) (by polytime)
  exact GroupIso.W10DeepG2.evalOfTuple_polyTime.comp (h1.prod (h2.prod h3))

end GroupIso.W11DeepG2
