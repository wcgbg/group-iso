import GroupIso.MatrixGroup.AltReal.PolyTime

/-!
# `app:matrix-alternating-realization`: polynomial time of the candidates

`app:matrix-alternating-dominant`. The certificates of the candidate computations of
`GroupIso.MatrixGroup.AltReal.Defs` and of the algorithm `realize`, from those of
`GroupIso.MatrixGroup.AltReal.PolyTime`.
-/

namespace GroupIso.W4AltDom

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup
open QTMTInst (encFVec encFMat)

/-! ### The candidates -/

/-- The input of a candidate: the instance and the pair `(v, w)`. -/
noncomputable abbrev encC : AltRealInst × FVec × FVec ↪ List Bool :=
  encPair HomogInst.enc (encPair encFVec encFVec)

theorem homogTuple_polyTime : ComputableInPolyTime HomogInst.equivTuple HomogInst.enc
    (encPair MatGrpInst.enc (encList encFMat)) :=
  of_eq fun _ => rfl

theorem matGrpTuple_polyTime : ComputableInPolyTime MatGrpInst.equivTuple MatGrpInst.enc
    MatGrpInst.encTuple :=
  of_eq fun _ => rfl

theorem iBase_polyTime : ComputableInPolyTime (fun I : AltRealInst => I.base.equivTuple)
    HomogInst.enc MatGrpInst.encTuple :=
  matGrpTuple_polyTime.comp ((fst _ _).comp homogTuple_polyTime)

theorem iP_polyTime : ComputableInPolyTime (fun I : AltRealInst => I.base.p) HomogInst.enc
    encUnary := (fst _ _).comp iBase_polyTime

theorem iD_polyTime : ComputableInPolyTime (fun I : AltRealInst => I.base.d) HomogInst.enc
    encUnary := (fst _ _).comp ((snd _ _).comp iBase_polyTime)

theorem iGens_polyTime : ComputableInPolyTime (fun I : AltRealInst => I.base.gens) HomogInst.enc
    (encList encFMat) := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp iBase_polyTime))

theorem iBud_polyTime : ComputableInPolyTime (fun I : AltRealInst => I.base.budget) HomogInst.enc
    encUnary := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp iBase_polyTime))

theorem iS_polyTime : ComputableInPolyTime (fun I : AltRealInst => I.S) HomogInst.enc
    (encList encFMat) := (snd _ _).comp homogTuple_polyTime

section Generic

variable {γ : Type} {enc : γ ↪ List Bool}

theorem mapActSt_polyTime' {p n : γ → ℕ} {O : γ → List FVec} {st : γ → List (List FVec)}
    {gS : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hO : ComputableInPolyTime O enc (encList encFVec))
    (hst : ComputableInPolyTime st enc (encList (encList encFVec)))
    (hg : ComputableInPolyTime gS enc (encList encFMat)) :
    ComputableInPolyTime (fun c => (gS c).map (actSt (p c) (n c) (O c) (st c))) enc
      (encList (encList encUnary)) :=
  mapWithInput (f := fun c g => actSt (p c) (n c) (O c) (st c) g) hg
    (actSt_polyTime' (hp.comp (fst enc encFMat)) (hn.comp (fst enc encFMat))
      (hO.comp (fst enc encFMat)) (hst.comp (fst enc encFMat)) (snd enc encFMat))

theorem mapPiMu_polyTime' {p n a m : γ → ℕ} {E : γ → FMat} {σs : γ → List (List ℕ)}
    {O : γ → List FVec} {st : γ → List (List FVec)} {gS gP : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat)
    (hσ : ComputableInPolyTime σs enc (encList (encList encUnary)))
    (hO : ComputableInPolyTime O enc (encList encFVec))
    (hst : ComputableInPolyTime st enc (encList (encList encFVec)))
    (hgS : ComputableInPolyTime gS enc (encList encFMat))
    (hgP : ComputableInPolyTime gP enc (encList encFMat)) :
    ComputableInPolyTime (fun c => (gP c).map fun h => piMu (p c) (n c) (a c) (m c) (E c) h
      (σs c) (tauOf (p c) (n c) (O c) (st c) (gS c) h)) enc
      (encList (encPair encBool (encPair (encList encUnary) encFMat))) := by
  have f1 := hp.comp (fst enc encFMat)
  have f2 := hn.comp (fst enc encFMat)
  have f3 := ha.comp (fst enc encFMat)
  have f4 := hm.comp (fst enc encFMat)
  have f5 := hE.comp (fst enc encFMat)
  have f6 := hσ.comp (fst enc encFMat)
  have f7 := hO.comp (fst enc encFMat)
  have f8 := hst.comp (fst enc encFMat)
  have f9 := hgS.comp (fst enc encFMat)
  exact mapWithInput (f := fun c h => piMu (p c) (n c) (a c) (m c) (E c) h (σs c)
      (tauOf (p c) (n c) (O c) (st c) (gS c) h)) hgP
    (piMu_polyTime' f1 f2 f3 f4 f5 (snd _ _) f6 (tauOf_polyTime' f1 f2 f7 f8 f9 (snd _ _)))

theorem okS_polyTime' {p n a m : γ → ℕ} {E : γ → FMat} {σs : γ → List (List ℕ)}
    {gS : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat)
    (hσ : ComputableInPolyTime σs enc (encList (encList encUnary)))
    (hgS : ComputableInPolyTime gS enc (encList encFMat)) :
    ComputableInPolyTime (fun c => (List.range (gS c).length).all fun q =>
      isPerm (a c) ((σs c).getD q []) &&
        chkEq (p c) (n c) (a c) (m c) (E c) ((gS c).getD q []) ((σs c).getD q []) (idMatL (m c)))
      enc encBool := by
  polytime

/-- `n!` in binary, from `n` in unary (as `Turing.MultiTapeTM.ComputableInPolyTime.binary_factorial`
of cslib-frontier, whose module is not built here). -/
theorem factorial_polyTime : ComputableInPolyTime Nat.factorial encUnary encNat := by
  have hfold (n : ℕ) : (List.range n).foldl (fun acc i => acc * (i + 1)) 1 = n.factorial := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        Nat.factorial_succ, Nat.mul_comm]
  have h := foldlWith_of_bounded_growth (encP := encUnary) (encA := encUnary)
    (encL := encList encUnary) (encB := encNat) (par := id) (list := List.range)
    (init := fun _ => 1) (step := fun (_ : ℕ) acc i => acc * (i + 1))
    id' range (const 1)
    (binary_mul' ((snd _ _).comp (fst _ _))
      (ComputableInDegree.natSucc.computableInPolyTime.comp (unary_to_binary.comp (snd _ _))))
    (growth := id)
    (PolyBounded.of_forall_le 1 1 fun n => by simp)
    (fun n acc i hi => by
      rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len, id]
      have := Nat.size_mul_le acc (i + 1)
      have := Nat.size_le_self (i + 1)
      have := List.mem_range.1 hi
      omega)
  simpa only [hfold] using h

theorem okAll_polyTime' {ordA : GroupIso.PermGrp → ℕ} {p n a m : γ → ℕ}
    {σs : γ → List (List ℕ)} {K : γ → FMat} {b1 : γ → Bool}
    {pm : γ → List (Bool × List ℕ × FMat)}
    (hord : ComputableInPolyTime ordA GroupIso.PermGrp.enc encNat)
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hσ : ComputableInPolyTime σs enc (encList (encList encUnary)))
    (hK : ComputableInPolyTime K enc encFMat) (hb1 : ComputableInPolyTime b1 enc encBool)
    (hpm : ComputableInPolyTime pm enc
      (encList (encPair encBool (encPair (encList encUnary) encFMat)))) :
    ComputableInPolyTime (fun c => decide (8 ≤ a c) && decide (3 * (a c * m c) ≤ 4 * n c) &&
      ordA (GroupIso.PermGrp.mk (a c) (σs c)) * 2 == (a c).factorial &&
      FpLA.rank (p c) (n c) ((a c - 1) * m c) (K c) == n c &&
      (FpLA.kernel (p c) (n c) ((a c - 1) * m c) (K c)).all (constPat (p c) (a c) (m c)) &&
      constZero (p c) (n c) (a c) (m c) (K c) && b1 c && (pm c).all (·.1)) enc encBool := by
  have hpg : ComputableInPolyTime (fun c => GroupIso.PermGrp.mk (a c) (σs c)) enc
      GroupIso.PermGrp.enc := by
    have he : ComputableInPolyTime GroupIso.PermGrp.equivTuple.symm
        (encPair encUnary encPermLs) GroupIso.PermGrp.enc :=
      of_eq fun t => by simp only [GroupIso.PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
    exact he.comp (g := fun c => (a c, σs c)) (ha.prod hσ)
  have h1 := hord.comp hpg
  have h2 := factorial_polyTime.comp ha
  simp only [Function.comp_def] at h1 h2
  have h10 := rank_polyTime'' hp hn (by polytime : ComputableInPolyTime (fun c => (a c - 1) * m c)
    enc encUnary) hK
  have h11 := kernel_polyTime'' hp hn (by polytime : ComputableInPolyTime (fun c => (a c - 1) * m c)
    enc encUnary) hK
  clear hpg hord
  have c1 : ComputableInPolyTime (fun c => decide (8 ≤ a c) && decide (3 * (a c * m c) ≤ 4 * n c))
      enc encBool := by polytime
  have c3 : ComputableInPolyTime (fun c => ordA (GroupIso.PermGrp.mk (a c) (σs c)) * 2 ==
      (a c).factorial) enc encBool :=
    (by polytime : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 * 2 == x.2) (encPair encNat encNat)
      encBool).comp (g := fun c => (ordA (GroupIso.PermGrp.mk (a c) (σs c)), (a c).factorial))
      (h1.prod h2)
  have c4 : ComputableInPolyTime (fun c => FpLA.rank (p c) (n c) ((a c - 1) * m c) (K c) == n c)
      enc encBool := by polytime
  have c5 : ComputableInPolyTime (fun c =>
      (FpLA.kernel (p c) (n c) ((a c - 1) * m c) (K c)).all (constPat (p c) (a c) (m c)))
      enc encBool := by polytime
  have c7 : ComputableInPolyTime (fun c => (pm c).all (·.1)) enc encBool := by polytime
  clear h1 h2 h10 h11
  have c6 : ComputableInPolyTime (fun c => constZero (p c) (n c) (a c) (m c) (K c)) enc encBool :=
    constZero_polyTime' hp hn ha hm hK
  exact (by polytime : ComputableInPolyTime (fun x : Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
      x.1 && x.2.1 && x.2.2.1 && x.2.2.2.1 && x.2.2.2.2.1 && x.2.2.2.2.2.1 && x.2.2.2.2.2.2)
      (encPair encBool (encPair encBool (encPair encBool (encPair encBool
        (encPair encBool (encPair encBool encBool)))))) encBool).comp
    (g := fun c => (decide (8 ≤ a c) && decide (3 * (a c * m c) ≤ 4 * n c),
      ordA (GroupIso.PermGrp.mk (a c) (σs c)) * 2 == (a c).factorial,
      FpLA.rank (p c) (n c) ((a c - 1) * m c) (K c) == n c,
      (FpLA.kernel (p c) (n c) ((a c - 1) * m c) (K c)).all (constPat (p c) (a c) (m c)),
      constZero (p c) (n c) (a c) (m c) (K c), b1 c, (pm c).all (·.1)))
    (c1.prod (c3.prod (c4.prod (c5.prod (c6.prod (hb1.prod c7))))))

theorem pairsOf_polyTime' {l : γ → List FVec} (hl : ComputableInPolyTime l enc (encList encFVec)) :
    ComputableInPolyTime (fun c => (l c).flatMap fun v => (l c).map fun w => (v, w)) enc
      (encList (encPair encFVec encFVec)) := by
  polytime

theorem outOf_polyTime' {a m : γ → ℕ} {σs : γ → List (List ℕ)} {E : γ → FMat}
    {pm : γ → List (Bool × List ℕ × FMat)}
    (ha : ComputableInPolyTime a enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hσ : ComputableInPolyTime σs enc (encList (encList encUnary)))
    (hE : ComputableInPolyTime E enc encFMat)
    (hpm : ComputableInPolyTime pm enc
      (encList (encPair encBool (encPair (encList encUnary) encFMat)))) :
    ComputableInPolyTime (fun c => (a c, m c, σs c, E c, (pm c).map (·.2.1), (pm c).map (·.2.2)))
      enc encAltRealOut := by
  polytime

theorem headD_polyTime' {l : γ → List AltRealOut}
    (hl : ComputableInPolyTime l enc (encList encAltRealOut)) :
    ComputableInPolyTime (fun c => (l c).headD (0, 0, [], [], [], [])) enc encAltRealOut := by
  polytime

theorem firstOut_polyTime' {cs : γ → List (FVec × FVec)} {ok : γ → FVec → FVec → Bool}
    {out : γ → FVec → FVec → AltRealOut}
    (hc : ComputableInPolyTime cs enc (encList (encPair encFVec encFVec)))
    (hok : ComputableInPolyTime (fun q : γ × FVec × FVec => ok q.1 q.2.1 q.2.2)
      (encPair enc (encPair encFVec encFVec)) encBool)
    (hout : ComputableInPolyTime (fun q : γ × FVec × FVec => out q.1 q.2.1 q.2.2)
      (encPair enc (encPair encFVec encFVec)) encAltRealOut) :
    ComputableInPolyTime (fun c => (((cs c).filter fun vw => ok c vw.1 vw.2).map
      fun vw => out c vw.1 vw.2).headD (0, 0, [], [], [], [])) enc encAltRealOut := by
  have hf : ComputableInPolyTime (fun c => (cs c).filter fun vw => ok c vw.1 vw.2) enc
      (encList (encPair encFVec encFVec)) :=
    filterWithInput (test := fun c vw => ok c vw.1 vw.2) hc hok
  have hm := mapWithInput (f := fun c vw => out c vw.1 vw.2) hf hout
  exact headD_polyTime' hm

end Generic

section Cand

theorem cP : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec => q.1.base.p) encC encUnary :=
  iP_polyTime.comp (fst _ _)
theorem cD : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec => q.1.base.d) encC encUnary :=
  iD_polyTime.comp (fst _ _)
theorem cB : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec => q.1.base.budget) encC
    encUnary := iBud_polyTime.comp (fst _ _)
theorem cGens : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec => q.1.base.gens) encC
    (encList encFMat) := iGens_polyTime.comp (fst _ _)
theorem cS : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec => q.1.S) encC
    (encList encFMat) := iS_polyTime.comp (fst _ _)
theorem cV : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec => q.2.1) encC encFVec :=
  (fst _ _).comp (snd _ _)
theorem cW : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec => q.2.2) encC encFVec :=
  (snd _ _).comp (snd _ _)

theorem cO_polyTime : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec => cO q.1 q.2.1)
    encC (encList encFVec) := by
  unfold cO
  exact Alg.orbit_polyTime' cP cD cB cS cV

theorem cG_polyTime : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec =>
    cG q.1 q.2.1 q.2.2) encC (encList encFVec) := by
  unfold cG
  exact orbG_polyTime' cP cD cB cS cV cW

theorem cSt_polyTime : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec =>
    cSt q.1 q.2.1 q.2.2) encC (encList (encList encFVec)) := by
  unfold cSt
  exact starsOf_polyTime' cP cD cO_polyTime cG_polyTime

theorem cA_polyTime : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec =>
    cA q.1 q.2.1 q.2.2) encC encUnary := by
  unfold cA
  have := cSt_polyTime
  polytime

theorem cSig_polyTime : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec =>
    cSig q.1 q.2.1 q.2.2) encC (encList (encList encUnary)) := by
  unfold cSig
  exact mapActSt_polyTime' cP cD cO_polyTime cSt_polyTime cS

theorem cN_polyTime : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec =>
    cN q.1 q.2.1 q.2.2) encC (encList encFVec) := by
  unfold cN
  exact phiBasis_polyTime' cP cD cA_polyTime cS cSig_polyTime

theorem cM_polyTime : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec =>
    cM q.1 q.2.1 q.2.2) encC encUnary := by
  unfold cM
  have := cN_polyTime
  polytime

theorem cE_polyTime : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec =>
    cE q.1 q.2.1 q.2.2) encC encFMat := by
  unfold cE
  exact epsMat_polyTime' cD cA_polyTime cN_polyTime

theorem cK_polyTime : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec =>
    cK q.1 q.2.1 q.2.2) encC encFMat := by
  unfold cK
  exact kMat_polyTime' cP cD cA_polyTime cM_polyTime cE_polyTime

theorem cPM_polyTime : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec =>
    cPM q.1 q.2.1 q.2.2) encC (encList (encPair encBool (encPair (encList encUnary) encFMat))) := by
  unfold cPM
  exact mapPiMu_polyTime' cP cD cA_polyTime cM_polyTime cE_polyTime cSig_polyTime cO_polyTime
    cSt_polyTime cS cGens

theorem okS_polyTime : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec =>
    okS q.1 q.2.1 q.2.2) encC encBool := by
  unfold okS
  exact okS_polyTime' cP cD cA_polyTime cM_polyTime cE_polyTime cSig_polyTime cS

theorem okAll_polyTime {ordA : GroupIso.PermGrp → ℕ}
    (hord : ComputableInPolyTime ordA GroupIso.PermGrp.enc encNat) :
    ComputableInPolyTime (fun q : AltRealInst × FVec × FVec => okAll q.1 q.2.1 q.2.2 ordA)
      encC encBool := by
  unfold okAll
  exact okAll_polyTime' hord cP cD cA_polyTime cM_polyTime cSig_polyTime cK_polyTime okS_polyTime
    cPM_polyTime

end Cand

theorem cands_polyTime : ComputableInPolyTime cands HomogInst.enc
    (encList (encPair encFVec encFVec)) := by
  unfold cands
  exact pairsOf_polyTime' (allVecs_polyTime' iP_polyTime iD_polyTime iBud_polyTime)

theorem outOf_polyTime : ComputableInPolyTime (fun q : AltRealInst × FVec × FVec =>
    outOf q.1 q.2.1 q.2.2) encC encAltRealOut := by
  unfold outOf
  exact outOf_polyTime' cA_polyTime cM_polyTime cSig_polyTime cE_polyTime cPM_polyTime

/-- **`realize` runs in polynomial time**, for an order algorithm computable in polynomial
time. -/
theorem realize_polyTime {ordA : GroupIso.PermGrp → ℕ}
    (hord : ComputableInPolyTime ordA GroupIso.PermGrp.enc encNat) :
    ComputableInPolyTime (realize ordA) HomogInst.enc encAltRealOut := by
  unfold realize
  exact firstOut_polyTime' (ok := fun I v w => okAll I v w ordA) (out := outOf) cands_polyTime
    (okAll_polyTime hord) outOf_polyTime

end GroupIso.W4AltDom
