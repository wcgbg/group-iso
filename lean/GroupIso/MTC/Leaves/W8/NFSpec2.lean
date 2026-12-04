import GroupIso.MTC.Leaves.W8.NFSpec

/-!
# Normal forms of `σt`-symmetric matrices: correctness of the run

For `GroupIso.W8MTC.form_normal` (`lem:semisimple-quotient`): `caseD_spec` (a basis vector of nonzero
norm, `lem:semisimple-quotient`), `caseH_spec` (`e_k + θ^l e_j` in the Hermitian case, `lem:semisimple-quotient`), `absorbL_spec` (`lem:semisimple-quotient`), `stepL_spec` (one step preserves `SInv`) and
`nfAlg_spec` (the run ends with `P^{σt} B P = nfMat σ B`).
-/

namespace GroupIso.W8MTC

open GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.FqLA Matrix

section Spec

variable {x : HermInst} (hx : x.Valid) {σ : x.F.K →+* x.F.K} (hσ : x.SigOK σ)

include hx hσ

/-- **A basis vector of nonzero norm**, in coordinates: `caseD` (`lem:semisimple-quotient`). -/
theorem caseD_spec {k : ℕ} {P : FMat} (hk : k < x.r) (hP : IsUnit (x.dM P))
    (hI : Inv 1 (gram σ P) k) (hex : ∃ i : Fin x.r, k ≤ (i : ℕ) ∧ gram σ P i i ≠ 0) :
    IsUnit (x.dM (caseD x k P)) ∧ Inv 1 (gram σ (caseD x k P)) (k + 1) := by
  have := Fact.mk hx.2.1.prime
  have := Fact.mk hx.2.1.irreducible
  have hF := hx.2.1
  have h2 := HermInst.two_eq_zero hx
  obtain ⟨i, hki, hi⟩ := hex
  obtain ⟨hlt, hp⟩ := firstT_spec (t := x.r) (d := k)
    (p := fun i => decide (k ≤ i) && nzL x.F (entry (gramL x P) i i)) ⟨i, i.isLt, by
      rw [Bool.and_eq_true, decide_eq_true_eq, nzL_iff hF, dec_entry _ i.isLt i.isLt,
        decMat_gramL hx hσ]
      exact ⟨hki, hi⟩⟩
  change pickD x k (gramL x P) < x.r at hlt
  change (decide (k ≤ pickD x k (gramL x P)) &&
    nzL x.F (entry (gramL x P) (pickD x k (gramL x P)) (pickD x k (gramL x P)))) = true at hp
  rw [Bool.and_eq_true, decide_eq_true_eq, nzL_iff hF, dec_entry _ hlt hlt,
    decMat_gramL hx hσ] at hp
  obtain ⟨hki0, hne⟩ := hp
  set i0 := pickD x k (gramL x P)
  set P1 := dP1 x k P
  obtain ⟨g1, d1⟩ := gram_swMove hx (σ := σ) P hk hlt
  change gram σ P1 = _ at g1
  change x.dM P1 = _ at d1
  set a := gram σ P ⟨i0, hlt⟩ ⟨i0, hlt⟩
  have ha1 : gram σ P1 ⟨k, hk⟩ ⟨k, hk⟩ = a := by
    rw [g1, cg_swM_apply, Equiv.swap_apply_left]
  set P2 := dP2 x k P1
  obtain ⟨g2, d2⟩ := gram_scMove hx (σ := σ) P1 hk (isqE x.F (entry (gramL x P1) k k))
  change gram σ P2 = _ at g2
  change x.dM P2 = _ at d2
  have hs : x.F.dec (isqE x.F (entry (gramL x P1) k k)) = a ^ (2 ^ (x.F.deg - 1) - 1) := by
    rw [dec_isqE hF, dec_entry _ hk hk, decMat_gramL hx hσ, ha1]
  set s := x.F.dec (isqE x.F (entry (gramL x P1) k k))
  have hσa : σ a = a := by
    have := congrFun (congrFun (gram_symm hx hσ P) ⟨i0, hlt⟩) ⟨i0, hlt⟩
    rw [conjT_apply] at this
    exact this
  have hss : σ s * s * a = 1 := by
    rw [hs, map_pow, hσa]
    exact isq_sq_mul hF hx.1 hne
  have hsne : s ≠ 0 := fun h => by rw [h, mul_zero, zero_mul] at hss; exact zero_ne_one hss
  obtain ⟨g3, d3⟩ := gram_elimL hx hσ P2 hk hk k
  have hP3 : caseD x k P = elimL x k k k P2 := rfl
  rw [hP3]
  refine ⟨?_, caseD_inv h2 hσ.1 (gram_symm hx hσ P) hk hI hki0 g1 hss g2 (fun j => rfl) g3⟩
  rw [d3, d2, d1]
  refine (isUnit_mat_iff _).2 ?_
  simp only [Matrix.det_mul]
  exact ((((isUnit_mat_iff _).1 hP).mul (isUnit_det_swM _ _)).mul
    (isUnit_det_dgM _ (Ne.isUnit hsne))).mul (isUnit_det_elM _ (by simp))

/-- **The Hermitian case with all remaining norms zero**, in coordinates: `caseH` (`lem:semisimple-quotient`). -/
theorem caseH_spec {k : ℕ} {P : FMat} (hk : k < x.r) (hP : IsUnit (x.dM P))
    (hI : Inv 1 (gram σ P) k) (hd : ∀ i : Fin x.r, k ≤ (i : ℕ) → gram σ P i i = 0)
    (hσ1 : σ ≠ RingHom.id x.F.K) :
    IsUnit (x.dM (caseH x k P)) ∧ Inv 1 (gram σ (caseH x k P)) k ∧
      gram σ (caseH x k P) ⟨k, hk⟩ ⟨k, hk⟩ ≠ 0 := by
  have := Fact.mk hx.2.1.prime
  have := Fact.mk hx.2.1.irreducible
  have hF := hx.2.1
  have h2 := HermInst.two_eq_zero hx
  obtain ⟨hj, hkj, hne⟩ := pickJ_spec hx hσ hk hP hI (blk_one k) (hd ⟨k, hk⟩ le_rfl)
  set j := pickJ x k (gramL x P)
  have hjk : (⟨j, hj⟩ : Fin x.r) ≠ ⟨k, hk⟩ := fun h => by
    have := congrArg Fin.val h; simp only at this; omega
  have hnorm : ∀ l, gram σ (tvL x j k (thetaL l) P) ⟨k, hk⟩ ⟨k, hk⟩ =
      gram σ P ⟨k, hk⟩ ⟨j, hj⟩ * AdjoinRoot.root x.F.toPoly ^ l +
        σ (gram σ P ⟨k, hk⟩ ⟨j, hj⟩ * AdjoinRoot.root x.F.toPoly ^ l) := by
    intro l
    rw [(gram_tvL hx (σ := σ) P hj hk (thetaL l)).1, dec_thetaL]
    exact caseH_norm (gram_symm hx hσ P) (hd ⟨k, hk⟩ le_rfl) (hd ⟨j, hj⟩ hkj.le) _
  obtain ⟨l, hl, hlne⟩ := exists_trace_ne hF h2 hσ1 hne
  obtain ⟨hlt, hp⟩ := firstT_spec (t := x.F.deg) (d := 0)
    (p := fun l => nzL x.F (entry (gramL x (tvL x j k (thetaL l) P)) k k)) ⟨l, hl, by
      rw [nzL_iff hF, dec_entry _ hk hk, decMat_gramL hx hσ, hnorm]; exact hlne⟩
  change nzL x.F (entry (gramL x (tvL x j k (thetaL (pickT x k j P)) P)) k k) = true at hp
  rw [nzL_iff hF, dec_entry _ hk hk, decMat_gramL hx hσ] at hp
  have hH : caseH x k P = tvL x j k (thetaL (pickT x k j P)) P := rfl
  rw [hH]
  obtain ⟨g0, d0⟩ := gram_tvL hx (σ := σ) P hj hk (thetaL (pickT x k j P))
  refine ⟨?_, ?_, hp⟩
  · rw [d0]
    refine (isUnit_mat_iff _).2 ?_
    rw [Matrix.det_mul]
    exact ((isUnit_mat_iff _).1 hP).mul (isUnit_det_elM _ (Pi.single_eq_of_ne hjk _))
  · rw [g0]
    exact inv_cg_elM hI (blk_one k) hkj.le (fun i hi => Pi.single_eq_of_ne (fun h => by
      rw [h] at hi; exact lt_irrefl k hi) _)

/-- **Absorbing a hyperbolic plane**, in coordinates: `absorbL` (`lem:semisimple-quotient`). -/
theorem absorbL_spec (hσ1 : σ = RingHom.id x.F.K) {k : ℕ} {P : FMat} (hk0 : 1 ≤ k)
    (hk : k + 1 < x.r) (hP : IsUnit (x.dM P)) (hI : Inv 1 (gram σ P) k)
    (hS : conjT σ (gram σ P) = gram σ P)
    (b1 : gram σ P ⟨k, by omega⟩ ⟨k, by omega⟩ = 0) (b2 : gram σ P ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 1)
    (b3 : gram σ P ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ = 0)
    (b4 : ∀ l : Fin x.r, k + 1 < (l : ℕ) →
      gram σ P ⟨k, by omega⟩ l = 0 ∧ gram σ P ⟨k + 1, hk⟩ l = 0) :
    IsUnit (x.dM (absorbL x k P)) ∧ Inv 1 (gram σ (absorbL x k P)) (k + 2) := by
  have := Fact.mk hx.2.1.prime
  have := Fact.mk hx.2.1.irreducible
  have hF := hx.2.1
  have h2 := HermInst.two_eq_zero hx
  set P5 := tvL x (k - 1) (k + 1) [1] P
  set P6 := tvL x k (k - 1) [1] P5
  obtain ⟨g5, d5⟩ := gram_tvL hx (σ := σ) P (show k - 1 < x.r by omega) hk [1]
  obtain ⟨g6, d6⟩ := gram_tvL hx (σ := σ) P5 (show k < x.r by omega)
    (show k - 1 < x.r by omega) [1]
  obtain ⟨g7, d7⟩ := gram_tvL hx (σ := σ) P6 hk (show k < x.r by omega) [1]
  have hA : absorbL x k P = tvL x (k + 1) k [1] P6 := rfl
  rw [hA]
  rw [dec_one] at g5 g6 g7 d5 d6 d7
  subst hσ1
  refine ⟨?_, absorb_inv h2 hk0 hk hI hS b1 b2 b3 b4 g5 g6 g7⟩
  rw [d7, d6, d5]
  refine (isUnit_mat_iff _).2 ?_
  simp only [Matrix.det_mul]
  refine (((((isUnit_mat_iff _).1 hP).mul (isUnit_det_elM _ ?_)).mul
    (isUnit_det_elM _ ?_)).mul (isUnit_det_elM _ ?_))
  all_goals
    refine Pi.single_eq_of_ne (fun h => ?_) _
    have := congrArg Fin.val h
    simp only at this
    omega

/-- **One step of the reduction preserves the invariant.** -/
theorem stepL_spec {k : ℕ} {P : FMat} (hS : SInv x σ (k, P)) (hk : k < x.r) :
    SInv x σ (stepL x (k, P)) := by
  have := Fact.mk hx.2.1.prime
  have := Fact.mk hx.2.1.irreducible
  have hF := hx.2.1
  have h2 := HermInst.two_eq_zero hx
  obtain ⟨hP, hI, -, hev⟩ := hS
  obtain ⟨-, -, hBs, -⟩ := HermInst.forms hx hσ
  have hGs := gram_symm hx hσ P
  unfold stepL
  by_cases halt : altL x x.B = true
  · rw [ite_eq_left halt]
    have hA := (altL_iff hx hσ x.B).1 halt
    have hN : nfMat σ (x.dM x.B) = hypMat x.r := by
      unfold nfMat; rw [ite_eq_left hA]
    rw [hN] at hI
    have hk2 := hev hA
    have hAg : IsAltF σ (gram σ P) := isAltF_of_congr h2 hBs rfl hA
    obtain ⟨hk1, hu, r1, r2, r3, r4, r5, r6⟩ := pairL_spec hx hσ hA.1 hk hP hI (blk_hyp hk2)
      (fun i _ => hAg.2 i)
    have hσ1 := hA.1
    subst hσ1
    refine ⟨hu, by rw [hN]; exact hyp_step hk1 hk2 r1 r2 r3 r4 r5 r6, by simp only; omega,
      fun _ => ?_⟩
    obtain ⟨m, hm⟩ := hk2
    exact ⟨m + 1, by simp only; omega⟩
  · rw [ite_eq_right halt]
    have hA : ¬ IsAltF σ (x.dM x.B) := fun h => halt ((altL_iff hx hσ x.B).2 h)
    have hN : nfMat σ (x.dM x.B) = 1 := by
      unfold nfMat; rw [ite_eq_right hA]
    rw [hN] at hI
    by_cases hdiag : hasDiag x k (gramL x P) = true
    · rw [ite_eq_left hdiag]
      have hex : ∃ i : Fin x.r, k ≤ (i : ℕ) ∧ gram σ P i i ≠ 0 := by
        obtain ⟨i, hi, hp⟩ := List.any_eq_true.1 hdiag
        rw [Bool.and_eq_true, decide_eq_true_eq, nzL_iff hF] at hp
        refine ⟨⟨i, List.mem_range.1 hi⟩, hp.1, ?_⟩
        rw [← decMat_gramL hx hσ]
        exact hp.2
      obtain ⟨hu, hI'⟩ := caseD_spec hx hσ hk hP hI hex
      exact ⟨hu, by rw [hN]; exact hI', by simp only; omega, fun h => absurd h hA⟩
    · rw [ite_eq_right hdiag]
      have hd : ∀ i : Fin x.r, k ≤ (i : ℕ) → gram σ P i i = 0 := by
        intro i hi
        by_contra hne
        refine hdiag (List.any_eq_true.2 ⟨i, List.mem_range.2 i.isLt, ?_⟩)
        rw [Bool.and_eq_true, decide_eq_true_eq, nzL_iff hF, dec_entry _ i.isLt i.isLt,
          decMat_gramL hx hσ]
        exact ⟨hi, hne⟩
      by_cases hid : sigIdL x.F x.sig = true
      · rw [ite_eq_left hid]
        have hσ1 := (sigIdL_iff hF x.sig σ hσ.2).1 hid
        have hk0 : 1 ≤ k := by
          by_contra h0
          have h0 : k = 0 := by omega
          subst h0
          refine hA ((isAltF_iff_of_congr h2 hBs hGs ((gram_isUnit hx hσ hP)) rfl).2
            ⟨hσ1, fun i => hd i (Nat.zero_le _)⟩)
        obtain ⟨hk1, hu, r1, r2, r3, r4, r5, r6⟩ := pairL_spec hx hσ hσ1 hk hP hI (blk_one k) hd
        obtain ⟨hu', hI'⟩ := absorbL_spec hx hσ hσ1 hk0 hk1 hu r1 r2 r3 r4 r5 r6
        exact ⟨hu', by rw [hN]; exact hI', by simp only; omega, fun h => absurd h hA⟩
      · rw [ite_eq_right hid]
        have hσ1 : σ ≠ RingHom.id x.F.K := fun h => hid ((sigIdL_iff hF x.sig σ hσ.2).2 h)
        obtain ⟨hu, hI0, hne⟩ := caseH_spec hx hσ hk hP hI hd hσ1
        obtain ⟨hu', hI'⟩ := caseD_spec hx hσ hk hu hI0 ⟨⟨k, hk⟩, le_rfl, hne⟩
        exact ⟨hu', by rw [hN]; exact hI', by simp only; omega, fun h => absurd h hA⟩

omit hx hσ in
theorem stepL_fst (st : ℕ × FMat) : st.1 < (stepL x st).1 := by
  unfold stepL
  split_ifs <;> simp

/-- **Correctness of `nfAlg`**: `P` is invertible and `P^{σt} B P = nfMat σ B`. -/
theorem nfAlg_spec : IsUnit (x.dM (nfAlg x)) ∧
    conjT σ (x.dM (nfAlg x)) * x.dM x.B * x.dM (nfAlg x) = nfMat σ (x.dM x.B) := by
  have hF := hx.2.1
  have h0 : SInv x σ (0, idMat x.F x.r) := by
    refine ⟨?_, inv_zero _ _, Nat.zero_le _, fun _ => ⟨0, rfl⟩⟩
    change IsUnit (decMat x.F.dec x.r x.r (idMat x.F x.r))
    rw [decMat_idMat hF]
    exact isUnit_one
  obtain ⟨hS, hdone⟩ := loopFuel_done_of_measure (done := doneL x) (step := stepL x)
    (SInv x σ) (fun st => x.r - st.1)
    (fun st hst hd => by
      obtain ⟨k, P⟩ := st
      have hk : k < x.r := by simpa [doneL] using hd
      exact stepL_spec hx hσ hst hk)
    (fun st hst hd => by
      have hk : st.1 < x.r := by simpa [doneL] using hd
      have := stepL_fst (x := x) st
      omega)
    x.r (0, idMat x.F x.r) h0 (by simp)
  change SInv x σ (runL x) at hS
  change doneL x (runL x) = true at hdone
  obtain ⟨hP, hI, hle, -⟩ := hS
  have hge : x.r ≤ (runL x).1 := by simpa [doneL] using hdone
  refine ⟨hP, ?_⟩
  ext i j
  exact hI i j (Or.inl (by omega))

end Spec

end GroupIso.W8MTC
