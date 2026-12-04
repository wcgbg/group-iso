import GroupIso.MTC.Leaves.W8ClOdd.FixedAlg
import GroupIso.MTC.Leaves.W8ClOdd.FormPolyTime
import GroupIso.MTC.Leaves.W7.SQPairPolyTime
import GroupIso.MTC.Alg.ArithPolyTime

/-!
# The odd semisimple step on a fixed factor: polynomial time

`fixedOddAlg_polyTime`: `fixedOddAlg` (`FixedAlg.lean`, `linear:represented-algebra-outputs`) runs in polynomial
time. The certificates of the list routines are copied from `GroupIso.W8MTC`
(`MTC/Leaves/W8/SQFixedPolyTime.lean`, key MTC, wave 8, not merged when this file was written).
-/

namespace GroupIso.W8ClOdd

open GroupIso.MTC.Leaves GroupIso.W7MTC GroupIso.FqLA GroupIso.MTC.Alg Turing.MultiTapeTM

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem scalM_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ => scalM z.1 z.2)
    (encPair encUnary encUnary) encFMat := by
  unfold scalM
  polytime

@[fun_prop]
theorem scalM_polyTime' {a l : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun c => scalM (a c) (l c)) enc encFMat :=
  scalM_polyTime.comp (g := fun c => (a c, l c)) (ha.prod hl)

theorem unitM_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ => unitM z.1 z.2 0 0)
    (encPair encUnary encUnary) encFMat := by
  unfold unitM
  polytime

@[fun_prop]
theorem unitM_polyTime' {a u : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun c => unitM (a c) (u c) 0 0) enc encFMat :=
  unitM_polyTime.comp (g := fun c => (a c, u c)) (ha.prod hu)

theorem candDL_polyTime : ComputableInPolyTime
    (fun z : ℕ × List FMat × ℕ => candDL z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair (encList encFMat) encUnary)) encFMat := by
  unfold candDL
  polytime

@[fun_prop]
theorem candDL_polyTime' {n a : γ → ℕ} {Ts : γ → List FMat}
    (hn : ComputableInPolyTime n enc encUnary) (hT : ComputableInPolyTime Ts enc (encList encFMat))
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun c => candDL (n c) (Ts c) (a c)) enc encFMat :=
  candDL_polyTime.comp (g := fun c => (n c, Ts c, a c)) (hn.prod (hT.prod ha))

theorem zeroL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FMat => zeroL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair (encPair encUnary (encList encUnary)) (encPair encUnary encFMat)) encBool := by
  unfold zeroL
  polytime

@[fun_prop]
theorem zeroL_polyTime' {p n : γ → ℕ} {poly : γ → List ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun c => zeroL ⟨p c, poly c⟩ (n c) (A c)) enc encBool :=
  zeroL_polyTime.comp (g := fun c => ((p c, poly c), n c, A c)) ((hp.prod hpoly).prod (hn.prod hA))

theorem d0L_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × List FMat => d0L ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encList encFMat)))
    encFMat := by
  unfold d0L
  polytime

@[fun_prop]
theorem d0L_polyTime' {p n : γ → ℕ} {poly : γ → List ℕ} {Ts : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary)
    (hT : ComputableInPolyTime Ts enc (encList encFMat)) :
    ComputableInPolyTime (fun c => d0L ⟨p c, poly c⟩ (n c) (Ts c)) enc encFMat :=
  d0L_polyTime.comp (g := fun c => ((p c, poly c), n c, Ts c)) ((hp.prod hpoly).prod (hn.prod hT))

theorem padI_polyTime : ComputableInPolyTime (fun z : (List ℕ × ℕ) × FMat => padI z.1.1 z.1.2 z.2)
    (encPair (encPair (encList encUnary) encUnary) encFMat) (encList encFMat) := by
  unfold padI
  polytime

@[fun_prop]
theorem padI_polyTime' {sizes : γ → List ℕ} {j : γ → ℕ} {M : γ → FMat}
    (hs : ComputableInPolyTime sizes enc (encList encUnary))
    (hj : ComputableInPolyTime j enc encUnary) (hM : ComputableInPolyTime M enc encFMat) :
    ComputableInPolyTime (fun c => padI (sizes c) (j c) (M c)) enc (encList encFMat) :=
  padI_polyTime.comp (g := fun c => ((sizes c, j c), M c)) ((hs.prod hj).prod hM)

end PolyTime

section Inst

variable {γ : Type} {enc : γ ↪ List Bool} {X : γ → StarQInst}
  (hX : ComputableInPolyTime X enc StarQInst.enc) {j : γ → ℕ}
  (hj : ComputableInPolyTime j enc encUnary)
include hX hj

theorem tauJL_polyTime {M : γ → FMat} (hM : ComputableInPolyTime M enc encFMat) :
    ComputableInPolyTime (fun c => tauJL (X c) (j c) (M c)) enc encFMat := by
  unfold tauJL tauL
  have hT := tauT_polyTime' (p_polyTime hX) (sizes_polyTime hX) (fields_polyTime hX)
    (gens_polyTime hX) (stars_polyTime hX) (padL_polyTime' (sizes_polyTime hX) hj hM)
  exact ComputableInPolyTime.listGetDWithInput hT hj []

theorem sigL_polyTime : ComputableInPolyTime (fun c => sigL (X c) (j c)) enc encFVec := by
  unfold sigL fldL FieldPres.deg
  have hp := p_polyTime hX
  have hf := fields_polyTime hX
  have hs := sizes_polyTime hX
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  have hz : ComputableInPolyTime (fun w : γ × ℕ => w.1) (encPair enc encUnary) enc :=
    ComputableInPolyTime.fst _ _
  have hl : ComputableInPolyTime (fun w : γ × ℕ => w.2) (encPair enc encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hτ := tauJL_polyTime (hX.comp hz) (hj.comp hz)
    (scalM_polyTime' ((by fun_prop : ComputableInPolyTime (fun c => (X c).sizes.getD (j c) 0) enc
      encUnary).comp hz) hl)
  exact rd_polyTime' (hp.comp hz) ((by fun_prop : ComputableInPolyTime
    (fun c => (X c).fields.getD (j c) []) enc (encList encUnary)).comp hz)
    (entry_polyTime' hτ (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0))

theorem tsL_polyTime : ComputableInPolyTime (fun c => tsL (X c) (j c)) enc (encList encFMat) := by
  unfold tsL
  have hs := sizes_polyTime hX
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  have hz : ComputableInPolyTime (fun w : γ × ℕ => w.1) (encPair enc encUnary) enc :=
    ComputableInPolyTime.fst _ _
  have hl : ComputableInPolyTime (fun w : γ × ℕ => w.2) (encPair enc encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  exact tauJL_polyTime (hX.comp hz) (hj.comp hz)
    (unitM_polyTime' ((by fun_prop : ComputableInPolyTime (fun c => (X c).sizes.getD (j c) 0) enc
      encUnary).comp hz) hl)

theorem dL_polyTime : ComputableInPolyTime (fun c => dL (X c) (j c)) enc encFMat := by
  unfold dL fldL
  have hp := p_polyTime hX
  have hf := fields_polyTime hX
  have hs := sizes_polyTime hX
  exact d0L_polyTime' hp (by fun_prop) (by fun_prop) (tsL_polyTime hX hj)

theorem formJ_polyTime : ComputableInPolyTime (fun c => formJ (X c) (j c)) enc
    (encPair (encOption encFMat) (encList encFMat)) := by
  have hp := p_polyTime hX
  have hf := fields_polyTime hX
  have hsz := sizes_polyTime hX
  have hh := h_polyTime hX
  have hg := gens_polyTime hX
  have hD := dL_polyTime hX hj
  have hpoly : ComputableInPolyTime (fun c => (X c).fields.getD (j c) []) enc
      (encList encUnary) := by fun_prop
  have hn : ComputableInPolyTime (fun c => (X c).sizes.getD (j c) 0) enc encUnary := by fun_prop
  have hhj : ComputableInPolyTime (fun c => (X c).h.getD (j c) []) enc encFMat := by fun_prop
  have hN : ComputableInPolyTime (fun c => (X c).gens.length) enc encUnary := by polytime
  exact formL_polyTime.comp (g := fun c => (((X c).p, (X c).fields.getD (j c) []),
      (X c).sizes.getD (j c) 0, (X c).gens.length, sigL (X c) (j c), dL (X c) (j c),
      matMul ⟨(X c).p, (X c).fields.getD (j c) []⟩ ((X c).sizes.getD (j c) 0) (dL (X c) (j c))
        ((X c).h.getD (j c) [])))
    ((hp.prod hpoly).prod (hn.prod (hN.prod ((sigL_polyTime hX hj).prod (hD.prod
      (matMul_polyTime' hp hpoly hn hD hhj))))))

end Inst

/-- **The odd semisimple step on a fixed factor runs in polynomial time.** -/
theorem fixedOddAlg_polyTime :
    ComputableInPolyTime fixedOddAlg (encPair StarQInst.enc encUnary) StarQInst.encOut := by
  have hX : ComputableInPolyTime (fun z : StarQInst × ℕ => z.1) (encPair StarQInst.enc encUnary)
      StarQInst.enc := ComputableInPolyTime.fst _ _
  have hj : ComputableInPolyTime (fun z : StarQInst × ℕ => z.2) (encPair StarQInst.enc encUnary)
      encUnary := ComputableInPolyTime.snd _ _
  have hout := formJ_polyTime hX hj
  have h1 := (ComputableInPolyTime.fst _ _).comp hout
  have h2 := (ComputableInPolyTime.snd _ _).comp hout
  have hs := sizes_polyTime hX
  have hz : ComputableInPolyTime (fun w : (StarQInst × ℕ) × FMat => w.1)
      (encPair (encPair StarQInst.enc encUnary) encFMat) (encPair StarQInst.enc encUnary) :=
    ComputableInPolyTime.fst _ _
  have hA : ComputableInPolyTime (fun w : (StarQInst × ℕ) × FMat => w.2)
      (encPair (encPair StarQInst.enc encUnary) encFMat) encFMat := ComputableInPolyTime.snd _ _
  have hpad := padI_polyTime' (hs.comp hz) (hj.comp hz) hA
  refine ComputableInPolyTime.prod ?_ (ComputableInPolyTime.mapWithInput h2 hpad)
  have hnone : ComputableInPolyTime (fun _ : StarQInst × ℕ => (none : Option (List FMat)))
      (encPair StarQInst.enc encUnary) (encOption (encList encFMat)) := by fun_prop
  have hel := ComputableInPolyTime.optionElimWithInput
    (body := fun (z : StarQInst × ℕ) (P : FMat) => some (padI z.1.sizes z.2 P)) h1
    hnone ((ComputableInPolyTime.optionSome _).comp hpad)
  convert hel using 1
  funext z
  change Option.map _ (formJ z.1 z.2).1 = Option.elim (formJ z.1 z.2).1 none _
  cases (formJ z.1 z.2).1 <;> rfl

end GroupIso.W8ClOdd
