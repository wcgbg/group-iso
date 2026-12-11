import GroupIso.MTC.Leaves.W8.NFPolyTime

/-!
# Normal forms of `σt`-symmetric matrices: polynomial time of the run

For `GroupIso.W8MTC.form_normal` (`lem:semisimple-quotient`): the index searches, the steps and the run
of `nfAlg` (`r` rounds of `loopFuel`, states `(k, P)` with `k ≤ r + 1` and `P` a product in
normal form) are polynomial-time (`nfAlg_polyTime`).
-/

namespace GroupIso.W8MTC

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.FqLA

section Search

variable {γ : Type} {enc : γ ↪ List Bool}

theorem firstT_polyTime' {t d : γ → ℕ} {p : γ → ℕ → Bool}
    (ht : ComputableInPolyTime t enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime (fun w : γ × ℕ => p w.1 w.2) (encPair enc encUnary) encBool) :
    ComputableInPolyTime (fun c => W7MTC.firstT (t c) (d c) (p c)) enc encUnary := by
  unfold W7MTC.firstT
  have hr : ComputableInPolyTime (fun c => List.range (t c)) enc (encList encUnary) := by
    fun_prop
  have hs : ComputableInPolyTime (fun w : γ × ℕ => [w.2]) (encPair enc encUnary)
      (encList encUnary) := by
    polytime
  have hb : ComputableInPolyTime (fun w : γ × ℕ => if p w.1 w.2 = true then [w.2] else [])
      (encPair enc encUnary) (encList encUnary) :=
    ComputableInPolyTime.ite hp hs (ComputableInPolyTime.const [])
  exact listHeadDWithInput (flatMapWithInput hr hb) hd

variable {X : γ → HermInst} (hX : ComputableInPolyTime X enc HermInst.enc)
include hX

theorem pickD_polyTime {k : γ → ℕ} {G : γ → FMat} (hk : ComputableInPolyTime k enc encUnary)
    (hG : ComputableInPolyTime G enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun c => pickD (X c) (k c) (G c)) enc encUnary := by
  unfold pickD HermInst.F
  have hz : ComputableInPolyTime (fun w : γ × ℕ => w.1) (encPair enc encUnary) enc :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun w : γ × ℕ => w.2) (encPair enc encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  refine firstT_polyTime' (hr_polyTime hX) hk ?_
  exact ComputableInPolyTime.bool_and.comp (g := fun w : γ × ℕ =>
      (decide (k w.1 ≤ w.2), nzL ⟨(X w.1).p, (X w.1).poly⟩ (entry (G w.1) w.2 w.2)))
    ((unary_le' (hk.comp hz) hi).prod (nzL_polyTime' ((hp_polyTime hX).comp hz)
      ((hpoly_polyTime hX).comp hz) (entry_polyTime' (hG.comp hz) hi hi)))

theorem hasDiag_polyTime {k : γ → ℕ} {G : γ → FMat} (hk : ComputableInPolyTime k enc encUnary)
    (hG : ComputableInPolyTime G enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun c => hasDiag (X c) (k c) (G c)) enc encBool := by
  unfold hasDiag HermInst.F
  have hz : ComputableInPolyTime (fun w : γ × ℕ => w.1) (encPair enc encUnary) enc :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun w : γ × ℕ => w.2) (encPair enc encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hr := hr_polyTime hX
  have hl : ComputableInPolyTime (fun c => List.range (X c).r) enc (encList encUnary) := by
    fun_prop
  exact anyWithInput hl (ComputableInPolyTime.bool_and.comp (g := fun w : γ × ℕ =>
      (decide (k w.1 ≤ w.2), nzL ⟨(X w.1).p, (X w.1).poly⟩ (entry (G w.1) w.2 w.2)))
    ((unary_le' (hk.comp hz) hi).prod (nzL_polyTime' ((hp_polyTime hX).comp hz)
      ((hpoly_polyTime hX).comp hz) (entry_polyTime' (hG.comp hz) hi hi))))

theorem pickJ_polyTime {k : γ → ℕ} {G : γ → FMat} (hk : ComputableInPolyTime k enc encUnary)
    (hG : ComputableInPolyTime G enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun c => pickJ (X c) (k c) (G c)) enc encUnary := by
  unfold pickJ HermInst.F
  have hz : ComputableInPolyTime (fun w : γ × ℕ => w.1) (encPair enc encUnary) enc :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun w : γ × ℕ => w.2) (encPair enc encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  exact firstT_polyTime' (hr_polyTime hX) hk (nzL_polyTime' ((hp_polyTime hX).comp hz)
    ((hpoly_polyTime hX).comp hz) (entry_polyTime' (hG.comp hz) (hk.comp hz) hi))

theorem pickT_polyTime {k j : γ → ℕ} {P : γ → FMat} (hk : ComputableInPolyTime k enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hP : ComputableInPolyTime P enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun c => pickT (X c) (k c) (j c) (P c)) enc encUnary := by
  unfold pickT
  have hz : ComputableInPolyTime (fun w : γ × ℕ => w.1) (encPair enc encUnary) enc :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun w : γ × ℕ => w.2) (encPair enc encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hX' := hX.comp hz
  have hdeg : ComputableInPolyTime (fun c => (X c).F.deg) enc encUnary := by
    unfold HermInst.F FieldPres.deg
    have := hpoly_polyTime hX
    fun_prop
  have hgram := gramL_polyTime hX' (tvL_polyTime hX' (hj.comp hz) (hk.comp hz)
    (thetaL_polyTime' hi) (hP.comp hz))
  refine firstT_polyTime' hdeg (const 0) ?_
  unfold HermInst.F
  exact nzL_polyTime' ((hp_polyTime hX).comp hz) ((hpoly_polyTime hX).comp hz)
    (entry_polyTime' hgram (hk.comp hz) (hk.comp hz))

end Search

/-! ### The steps -/

section Steps

variable {γ : Type} {enc : γ ↪ List Bool} {X : γ → HermInst}
  (hX : ComputableInPolyTime X enc HermInst.enc) {k : γ → ℕ}
  (hk : ComputableInPolyTime k enc encUnary) {P : γ → FMat}
  (hP : ComputableInPolyTime P enc QTMTInst.encFMat)
include hX hk hP

theorem caseD_polyTime : ComputableInPolyTime (fun c => caseD (X c) (k c) (P c)) enc
    QTMTInst.encFMat := by
  unfold caseD dP2 dP1
  have hP1 := swMove_polyTime hX hk (pickD_polyTime hX hk (gramL_polyTime hX hP)) hP
  have he : ComputableInPolyTime (fun c => isqE (X c).F (entry (gramL (X c)
      (swMove (X c) (k c) (pickD (X c) (k c) (gramL (X c) (P c))) (P c))) (k c) (k c))) enc
      encFElt := by
    unfold HermInst.F
    exact isqE_polyTime' (hp_polyTime hX) (hpoly_polyTime hX)
      (entry_polyTime' (gramL_polyTime hX hP1) hk hk)
  exact elimL_polyTime hX hk hk hk (scMove_polyTime hX hk he hP1)

theorem caseH_polyTime : ComputableInPolyTime (fun c => caseH (X c) (k c) (P c)) enc
    QTMTInst.encFMat := by
  unfold caseH
  have hj := pickJ_polyTime hX hk (gramL_polyTime hX hP)
  exact tvL_polyTime hX hj hk (thetaL_polyTime' (pickT_polyTime hX hk hj hP)) hP

theorem pairL_polyTime : ComputableInPolyTime (fun c => pairL (X c) (k c) (P c)) enc
    QTMTInst.encFMat := by
  unfold pairL pP2 pP1
  have hk1 : ComputableInPolyTime (fun c => k c + 1) enc encUnary := unary_succ.comp hk
  have hP1 := swMove_polyTime hX hk1 (pickJ_polyTime hX hk (gramL_polyTime hX hP)) hP
  have he : ComputableInPolyTime (fun c => invE (X c).F (entry (gramL (X c)
      (swMove (X c) (k c + 1) (pickJ (X c) (k c) (gramL (X c) (P c))) (P c))) (k c) (k c + 1)))
      enc encFElt := by
    unfold HermInst.F
    exact invE_polyTime' (hp_polyTime hX) (hpoly_polyTime hX)
      (entry_polyTime' (gramL_polyTime hX hP1) hk hk1)
  have hP2 := scMove_polyTime hX hk1 he hP1
  exact elimL_polyTime hX hk hk1 hk1 (elimL_polyTime hX hk1 hk hk1 hP2)

theorem absorbL_polyTime : ComputableInPolyTime (fun c => absorbL (X c) (k c) (P c)) enc
    QTMTInst.encFMat := by
  unfold absorbL
  have hk1 : ComputableInPolyTime (fun c => k c + 1) enc encUnary := unary_succ.comp hk
  have hkm : ComputableInPolyTime (fun c => k c - 1) enc encUnary := by fun_prop
  have h1 : ComputableInPolyTime (fun _ : γ => ([1] : FElt)) enc encFElt := const _
  exact tvL_polyTime hX hk1 hk h1 (tvL_polyTime hX hk hkm h1 (tvL_polyTime hX hkm hk1 h1 hP))

end Steps

/-! ### The run -/

theorem stepL_polyTime : ComputableInPolyTime (fun z : HermInst × (ℕ × FMat) => stepL z.1 z.2)
    (encPair HermInst.enc (encPair encUnary QTMTInst.encFMat))
    (encPair encUnary QTMTInst.encFMat) := by
  have hX : ComputableInPolyTime (fun z : HermInst × (ℕ × FMat) => z.1)
      (encPair HermInst.enc (encPair encUnary QTMTInst.encFMat)) HermInst.enc :=
    ComputableInPolyTime.fst _ _
  have hk : ComputableInPolyTime (fun z : HermInst × (ℕ × FMat) => z.2.1)
      (encPair HermInst.enc (encPair encUnary QTMTInst.encFMat)) encUnary :=
    (ComputableInPolyTime.snd _ _).fst'
  have hP : ComputableInPolyTime (fun z : HermInst × (ℕ × FMat) => z.2.2)
      (encPair HermInst.enc (encPair encUnary QTMTInst.encFMat)) QTMTInst.encFMat :=
    (ComputableInPolyTime.snd _ _).snd'
  have hk1 : ComputableInPolyTime (fun z : HermInst × (ℕ × FMat) => z.2.1 + 1)
      (encPair HermInst.enc (encPair encUnary QTMTInst.encFMat)) encUnary := unary_succ.comp hk
  have hk2 : ComputableInPolyTime (fun z : HermInst × (ℕ × FMat) => z.2.1 + 2)
      (encPair HermInst.enc (encPair encUnary QTMTInst.encFMat)) encUnary := unary_succ.comp hk1
  have hsig : ComputableInPolyTime (fun z : HermInst × (ℕ × FMat) => sigIdL z.1.F z.1.sig)
      (encPair HermInst.enc (encPair encUnary QTMTInst.encFMat)) encBool := by
    unfold HermInst.F
    exact sigIdL_polyTime.comp (g := fun z : HermInst × (ℕ × FMat) => ((z.1.p, z.1.poly), z.1.sig))
      (((hp_polyTime hX).prod (hpoly_polyTime hX)).prod (hsig_polyTime hX))
  unfold stepL
  exact ComputableInPolyTime.ite (altL_polyTime hX (hB_polyTime hX))
    (hk2.prod (pairL_polyTime hX hk hP))
    (ComputableInPolyTime.ite (hasDiag_polyTime hX hk (gramL_polyTime hX hP))
      (hk1.prod (caseD_polyTime hX hk hP))
      (ComputableInPolyTime.ite hsig (hk2.prod (absorbL_polyTime hX hk (pairL_polyTime hX hk hP)))
        (hk1.prod (caseD_polyTime hX hk (caseH_polyTime hX hk hP)))))

/-- The size of a normalized `r × r` matrix over the field of `x`. -/
def matSz (x : HermInst) : ℕ :=
  x.r * (2 * (x.r * (2 * ((x.poly.length - 1) * (2 * x.p + 1)) + 1)) + 1)

/-- The size bound of the states. -/
def stSz (x : HermInst) : ℕ := 2 * (x.r + 1) + 1 + matSz x

theorem stSz_polyBounded : PolyBounded (fun x : HermInst => (HermInst.enc x).length) stSz := by
  have hT := HermInst.equivTuple_polyTime
  have hg : ComputableInPolyTime (fun t : HermInst.Tuple =>
      2 * (t.2.2.1 + 1) + 1 + t.2.2.1 * (2 * (t.2.2.1 * (2 * ((t.2.1.length - 1) *
        (2 * t.1 + 1)) + 1)) + 1)) HermInst.encTuple encUnary := by
    polytime
  exact (hg.comp hT).polyBounded

theorem stepL_snd (x : HermInst) (st : ℕ × FMat) :
    ∃ A B, (stepL x st).2 = matMul x.F x.r A B := by
  unfold stepL
  split_ifs <;> exact ⟨_, _, rfl⟩

theorem stepL_fst_le (x : HermInst) (st : ℕ × FMat) : (stepL x st).1 ≤ st.1 + 2 := by
  unfold stepL
  split_ifs <;> simp

/-- **`nfAlg` runs in polynomial time.** -/
theorem nfAlg_polyTime : ComputableInPolyTime nfAlg HermInst.enc QTMTInst.encFMat := by
  have hX : ComputableInPolyTime (fun x : HermInst => x) HermInst.enc HermInst.enc :=
    ComputableInPolyTime.id'
  have hinit : ComputableInPolyTime (fun x : HermInst => ((0 : ℕ), idMat x.F x.r)) HermInst.enc
      (encPair encUnary QTMTInst.encFMat) := by
    unfold HermInst.F
    exact (const 0).prod (idMat_polyTime' (hp_polyTime hX) (hpoly_polyTime hX) (hr_polyTime hX))
  have hdone : ComputableInPolyTime (fun z : HermInst × (ℕ × FMat) => doneL z.1 z.2)
      (encPair HermInst.enc (encPair encUnary QTMTInst.encFMat)) encBool := by
    unfold doneL
    exact unary_le' (hr_polyTime (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _).fst'
  have hloop := GroupIso.loopFuelWith_spec (encPar := HermInst.enc)
    (encState := encPair encUnary QTMTInst.encFMat) (par := fun x : HermInst => x)
    (budget := fun x => x.r) (init := fun x => ((0 : ℕ), idMat x.F x.r))
    (done := doneL) (step := stepL)
    ComputableInPolyTime.id' (hr_polyTime hX) hinit hdone stepL_polyTime
    (fun _ => False)
    (fun x _ st => st.1 ≤ x.r + 1 ∧ (QTMTInst.encFMat st.2).length ≤ matSz x)
    (fun _ _ => 0)
    (fun x => ⟨by simp, length_encFMat_idMat x.F x.r⟩)
    (fun x _ st _ hs hd => by
      have hk : st.1 < x.r := by simpa [doneL] using hd
      refine ⟨by have := stepL_fst_le x st; omega, ?_⟩
      obtain ⟨A, B, hAB⟩ := stepL_snd x st
      rw [hAB]
      exact length_encFMat_matMul x.F x.r A B)
    (fun _ h => h.elim) (fun _ _ _ h => h.elim) stSz_polyBounded
    (fun x _ st _ hs => by
      obtain ⟨h1, h2⟩ := hs
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      unfold stSz
      omega)
  have e : nfAlg = fun x => (loopFuel (doneL x) (stepL x) x.r ((0 : ℕ), idMat x.F x.r)).2 := rfl
  rw [e]
  exact (ComputableInPolyTime.snd _ _).comp hloop.1

end GroupIso.W8MTC
