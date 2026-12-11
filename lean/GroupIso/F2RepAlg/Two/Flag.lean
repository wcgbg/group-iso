import GroupIso.F2RepAlg.Two.Inst
import GroupIso.F2RepAlg.Two.FlagMathG
import GroupIso.MTC.Alg.W7.FlagThm

/-!
# The radical powers and the obstruction flag of one layer, for an arbitrary `*`-stable subalgebra

`thm:matrix-tuple-now`, `lem:obstruction-space-structure`, for the represented algebras of
`linear:represented-algebra-outputs`. The algorithm `W7MTC.flagAlg` (radical from the quotient map of
`struct:algebra`, its powers, `ImS`, `KerS`, and the greedy flag) never reads the tuple `B`; this
file restates its correctness (`MTC/Alg/W7/FlagEps.lean`, `FlagRad.lean`, `FlagSpanP.lean`,
`FlagKer.lean`, `FlagProof.lean`) for an instance whose basis spans an arbitrary `*`-stable
subalgebra `F` (`GInst.Valid`).

* `epsL_specG`, `span_radLG`: lifts of matrix units, and the radical, relative to `F`.
* `flagAlg_specG`: `W7MTC.flagAlg` computes `J^i`, `J^{i+1}` and the flag of `FlagSpecG`.
-/

namespace GroupIso.F2RepAlg

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W5MTC GroupIso.FqLA
  Matrix GroupIso.W7MTC GroupIso.W7MTC.LCtx

section SSQ

variable {x : SSQInst}

variable (hF : x.field.Valid) {F : Subalgebra x.field.K (E x.n x.field.K)} (hv : GValid x F)
  {Q : AlgInst.QuotOut} {π : E x.n x.field.K →+ Q.Target x.field.p}
  (hQlen : Q.2.2.length = x.basis.length * x.field.deg)
  (himg : ∀ i < x.basis.length, ∀ k < x.field.deg,
    π (AdjoinRoot.root x.field.toPoly ^ k • decPair x.field.dec x.n (x.basis.getD i ([], []))) =
      Q.image x.field.p (i * x.field.deg + k))
  (hπsurj : ∀ w : Q.Target x.field.p, ∃ y ∈ F, π y = w)

include hF hv hQlen himg hπsurj in
/-- The listed images span `∏_j Mat(a_j, K_j)` additively. -/
theorem hspan_ofG : ∀ z : Q.Target x.field.p, ∃ c : Fin Q.2.2.length → ℕ,
    ∑ l, c l • Q.image x.field.p l = z := by
  intro z
  have := Fact.mk hF.prime
  obtain ⟨w, hwF, rfl⟩ := hπsurj z
  obtain ⟨c, hc⟩ := exists_sum_cEG hF hv hwF
  have hL := length_restrictBasis x.field x.n x.basis
  let c' : ℕ → ℕ := fun s => if h : s < (restrictBasis x.field x.n x.basis).length then
    (c ⟨s, h⟩).val else 0
  refine ⟨fun l => c' l, ?_⟩
  rw [← pi_sum_cE himg hQlen c', sum_fin_eq_sum_range (hQlen.trans hL.symm)
    (fun s => c' s • cE x s), ← hc]
  refine congrArg π (Finset.sum_congr rfl fun s _ => ?_)
  simp only [c', s.isLt, dite_true]
  rw [← Nat.cast_smul_eq_nsmul (ZMod x.field.p), ZMod.natCast_zmod_val]

include hF hv hQlen himg hπsurj in
/-- **The lifts `ε_j` of the matrix units.** -/
theorem epsL_specG (hQa : ∀ j, 1 ≤ Q.a j) (hfield : ∀ j, (Q.field x.field.p j).Valid)
    (j : Fin Q.t) :
    decPair x.field.dec x.n ((epsL x.field x.n x.basis Q).getD j ([], [])) ∈ F ∧
      π (decPair x.field.dec x.n ((epsL x.field x.n x.basis Q).getD j ([], []))) =
        Pi.single j (Matrix.single ⟨0, hQa j⟩ ⟨0, hQa j⟩ 1) := by
  have hj : (j : ℕ) < Q.1.length := j.2
  rw [epsL, getD_range_map _ _ _ hj]
  have h := liftT_specG hF hv hfield hQlen himg (hspan_ofG hF hv hQlen himg hπsurj) (e11T Q j)
  rw [decT_e11T hQa j] at h
  exact h



/-- **`radL` spans `J`**, for a valid instance and a correct quotient (over an `SSQInst`). -/
theorem span_radLG (hF : x.field.Valid) {F : Subalgebra x.field.K (E x.n x.field.K)} (hv : GValid x F)
    {Q : AlgInst.QuotOut} (hQ : QuotOKG x F Q) :
    Submodule.span x.field.K {v | ∃ b ∈ radL x.field x.n x.basis Q, decPair x.field.dec x.n b = v}
      = radS F := by
  classical
  obtain ⟨-, -, hQfield, hQlen, -, π, himg, -, -, -, hπker⟩ := hQ
  have := Fact.mk hF.prime
  set E0 := radEqs x.field Q with hE
  set L := Q.2.2.length with hLdef
  have hL : L = x.basis.length * x.field.deg := hQlen
  -- the equations
  have hkey : ∀ d : Fin L → ℕ,
      decMat (decFp x.field.p) E0.length L (E0.map Prod.fst) *ᵥ (fun b => (d b : ZMod x.field.p)) =
        0 ↔ ∑ b, d b • Q.image x.field.p b = 0 := by
    intro d
    have h1 := eqs_iff L E0 (fun b => (d b : ZMod x.field.p))
    rw [decVec_radEqs_rhs] at h1
    rw [h1, ← decT_nil Q x.field.p]
    exact QO.liftEqs_iff hQfield [] d
  have hker := FpLA.kernel_span (p := x.field.p) E0.length L (E0.map Prod.fst)
  have hwf := FpLA.kernel_wellFormed (p := x.field.p) E0.length L (E0.map Prod.fst)
  -- the combination map
  let Λc : (Fin L → ZMod x.field.p) →ₗ[ZMod x.field.p] E x.n x.field.K :=
    { toFun := fun d => ∑ s, d s • cE x s
      map_add' := fun d d' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c d => by simp [smul_smul, Finset.smul_sum] }
  have hΛc_nat : ∀ d : Fin L → ℕ, Λc (fun b => (d b : ZMod x.field.p)) =
      ∑ s : Fin L, d s • cE x s := fun d => by
    simp only [Λc, LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_smul_eq_nsmul]
  have hcoe : ∀ v ∈ FpLA.kernel x.field.p E0.length L (E0.map Prod.fst),
      decVec (decFp x.field.p) L v =
        fun b : Fin L => (((coeffs v).getD b 0 : ℕ) : ZMod x.field.p) := by
    intro v _
    funext b
    rw [decVec, coeffs, getD_map_eq v _ [] 0 rfl]
    rfl
  have hlift : ∀ v ∈ FpLA.kernel x.field.p E0.length L (E0.map Prod.fst),
      decPair x.field.dec x.n (liftL x.field x.n x.basis (coeffs v)) =
        Λc (decVec (decFp x.field.p) L v) := by
    intro v hv'
    have hlen : (coeffs v).length = L := by simp [coeffs, (hwf v hv').1]
    rw [show decPair x.field.dec x.n (liftL x.field x.n x.basis (coeffs v)) = _ from
      decPair_liftLG (x := x) hF hv (coeffs v), hcoe v hv', hΛc_nat]
    exact sum_fin_eq_sum_range hlen (fun s => (coeffs v).getD s 0 • cE x s)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hb
    have hlen : (coeffs v).length = L := by simp [coeffs, (hwf v hv').1]
    have hmem : decPair x.field.dec x.n (liftL x.field x.n x.basis (coeffs v)) = _ :=
      decPair_liftLG (x := x) hF hv (coeffs v)
    have hF' : decPair x.field.dec x.n (liftL x.field x.n x.basis (coeffs v)) ∈
        F := by
      rw [hmem]
      exact Subalgebra.sum_mem _ fun s _ => nsmul_mem (cE_memG hv _) _
    show _ ∈ radS F
    refine (hπker _ hF').1 ?_
    rw [hmem, pi_sum_cE himg (hlen.trans hL) (fun s => (coeffs v).getD s 0),
      sum_fin_eq_sum_range hlen (fun s => (coeffs v).getD s 0 • Q.image x.field.p s)]
    refine (hkey (fun b => (coeffs v).getD b 0)).1 ?_
    have := (SetLike.ext_iff.1 hker (decVec (decFp x.field.p) L v)).1
      (Submodule.subset_span ⟨v, hv', rfl⟩)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hcoe v hv'] at this
    exact this
  · intro y hy
    have hyF : y ∈ F := radS_le hy
    have hπy : π y = 0 := (hπker y hyF).2 hy
    obtain ⟨c, hc⟩ := exists_sum_cEG (x := x) hF hv hyF
    have hlen : (restrictBasis x.field x.n x.basis).length = L := by
      rw [length_restrictBasis, hL]
    let dN : ℕ → ℕ := fun s =>
      if h : s < (restrictBasis x.field x.n x.basis).length then (c ⟨s, h⟩).val else 0
    let d : Fin L → ℕ := fun b => dN b
    have hyd : y = ∑ s : Fin L, dN s • cE x s := by
      rw [← hc, ← sum_fin_eq_sum_range hlen (fun s => dN s • cE x s)]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [dN, s.isLt, dite_true]
      rw [← Nat.cast_smul_eq_nsmul (ZMod x.field.p), ZMod.natCast_zmod_val]
    have hd0 : ∑ b, d b • Q.image x.field.p b = 0 := by
      rw [← hπy, hyd, pi_sum_cE himg hL dN]
    have hdker : (fun b => (d b : ZMod x.field.p)) ∈
        spanVecs (decFp x.field.p) L (FpLA.kernel x.field.p E0.length L (E0.map Prod.fst)) := by
      rw [hker, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact (hkey d).2 hd0
    have hy' : y ∈ (spanVecs (decFp x.field.p) L
        (FpLA.kernel x.field.p E0.length L (E0.map Prod.fst))).map Λc := by
      refine Submodule.mem_map.2 ⟨_, hdker, ?_⟩
      rw [hΛc_nat, ← hyd]
    rw [spanVecs, Submodule.map_span] at hy'
    have hsub : Submodule.span (ZMod x.field.p) (Λc '' {w | ∃ v ∈ FpLA.kernel x.field.p E0.length L
        (E0.map Prod.fst), decVec (decFp x.field.p) L v = w}) ≤
        (Submodule.span x.field.K {v | ∃ b ∈ radL x.field x.n x.basis Q,
          decPair x.field.dec x.n b = v}).restrictScalars (ZMod x.field.p) := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨v, hv', rfl⟩, rfl⟩
      rw [← hlift v hv']
      have hmem : liftL x.field x.n x.basis (coeffs v) ∈ radL x.field x.n x.basis Q :=
        List.mem_map_of_mem (f := fun c => liftL x.field x.n x.basis (coeffs c)) hv'
      exact Submodule.subset_span ⟨_, hmem, rfl⟩
    exact hsub hy'

end SSQ

variable {x : GInst}

/-- **`radL` spans `J`**, for a valid instance and a correct quotient. -/
theorem spanP_radLG {x : GInst} (hx : x.Valid) {Q : AlgInst.QuotOut} (hQ : QuotOKG x.toSSQ x.F Q) :
    spanP x (radL x.field x.n x.basis Q) = x.JJ := by
  rw [spanP_eq]
  exact span_radLG (x := x.toSSQ) hx.1 hx.2.2.1 hQ


/-- **`powL` spans `J^k`** when its argument spans `J`. -/
theorem spanP_powLG (hF : x.field.Valid) {Jg : List FPair} (hJ : spanP x Jg = x.JJ) (k : ℕ) :
    spanP x (powL x.field x.n Jg k) = x.JJ ^ k := by
  induction k with
  | zero =>
    rw [powL, Function.iterate_zero, id_eq, spanP_cons, spanP_nil, sup_bot_eq, pow_zero,
      Submodule.one_eq_span, nrmP, decPair, decMat_normMat hF, decMat_normMat hF, ← decPair,
      decPair_oneP hF]
  | succ k ih =>
    rw [powL, Function.iterate_succ_apply', ← powL, powStep, spanP_redP hF, spanP_prodsP hF, ih,
      hJ, pow_succ]

/-- **`imSL` spans `ImSG`.** -/
theorem spanP_imSLG (hF : x.field.Valid) {i : ℕ} {Ji Ji1 : List FPair}
    (hJi : spanP x Ji = x.JJ ^ i) (hJi1 : spanP x Ji1 = x.JJ ^ (i + 1)) :
    spanP x (imSL x.field x.n Ji Ji1) = ImSG x i := by
  rw [imSL, spanP_append, hJi1, ImSG, ← hJi, spanP_eq, spanP_eq, Submodule.map_span]
  congr 2
  ext z
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
    rw [decPair_addP hF, decPair_starPairL]
    rfl
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
    rw [decPair_addP hF, decPair_starPairL]
    rfl


/-- **`kerSL` spans `KerSG`.** -/
theorem spanP_kerSLG (hx : x.Valid) {i : ℕ} {Ji Ji1 : List FPair}
    (hJi : spanP x Ji = x.JJ ^ i) (hJi1 : spanP x Ji1 = x.JJ ^ (i + 1)) :
    spanP x (kerSL x.field x.n Ji Ji1) = KerSG x i := by
  have hF := hx.1
  have := charP_two_ofG hx
  have h2 : ∀ a : E x.n x.field.K, a + a = 0 := fun a => (layG hx 1 le_rfl).add_self a
  set σ := estar x.n x.field.K
  set L : List FVec := Ji.map fun b => pairToVec x.n (addP x.field x.n b (starPairL x.n b))
  set L' : List FVec := Ji1.map (pairToVec x.n)
  have hL : L.length = Ji.length := by simp [L]
  have hL' : L'.length = Ji1.length := by simp [L']
  have hlb : ∀ k : Fin L.length, lbOf x.field (NN x.n) L k =
      ofE (decPair x.field.dec x.n (Ji[(k : ℕ)]'(hL ▸ k.2)) +
        σ (decPair x.field.dec x.n (Ji[(k : ℕ)]'(hL ▸ k.2)))) := by
    intro k
    simp only [lbOf, L, Fin.getElem_fin, List.getElem_map, decVec_pairToVec, decPair_addP hF,
      decPair_starPairL]
    rfl
  have hlb' : ∀ k : Fin L'.length, lbOf x.field (NN x.n) L' k =
      ofE (decPair x.field.dec x.n (Ji1[(k : ℕ)]'(hL' ▸ k.2))) := by
    intro k
    simp only [lbOf, L', Fin.getElem_fin, List.getElem_map, decVec_pairToVec]
  -- the projection `(c, d) ↦ Σ_k c_k y_k`
  have hlen : (L ++ L').length = Ji.length + Ji1.length := by simp [hL, hL']
  let idx1 : Fin Ji.length → Fin (L ++ L').length := fun k => ⟨k, by rw [hlen]; omega⟩
  let idx2 : Fin Ji1.length → Fin (L ++ L').length := fun l => ⟨Ji.length + l, by rw [hlen]; omega⟩
  let y : Fin Ji.length → E x.n x.field.K := fun k => decPair x.field.dec x.n Ji[(k : ℕ)]
  let w : Fin Ji1.length → E x.n x.field.K := fun l => decPair x.field.dec x.n Ji1[(l : ℕ)]
  let P : (Fin (L ++ L').length → x.field.K) →ₗ[x.field.K] E x.n x.field.K :=
    { toFun := fun v => ∑ k, v (idx1 k) • y k
      map_add' := fun v v' => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  let W : (Fin (L ++ L').length → x.field.K) → E x.n x.field.K := fun v =>
    ∑ l, v (idx2 l) • w l
  have hW : ∀ v, W v ∈ x.JJ ^ (i + 1) := fun v => by
    rw [← hJi1]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (mem_spanP_of_mem
      (List.getElem_mem _))
  have hP : ∀ v, P v ∈ x.JJ ^ i := fun v => by
    rw [← hJi]
    show ∑ k, v (idx1 k) • y k ∈ _
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (mem_spanP_of_mem
      (List.getElem_mem _))
  have hPσ : ∀ v, P v + σ (P v) = ∑ k, v (idx1 k) • (y k + σ (y k)) := by
    intro v
    show ∑ k, v (idx1 k) • y k + σ.toLin (∑ k, v (idx1 k) • y k) = _
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smul, smul_add]
  -- the matrix of the equations
  have hM : ∀ v, decMat x.field.dec (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L')) *ᵥ v
      = ofE (P v + σ (P v) + W v) := by
    intro v
    rw [colsToMat_append_mulVec, comb]
    simp only [hlb, hlb']
    rw [hPσ, ofE_add, ofE_sum, ofE_sum]
    congr 1
    · refine (Fintype.sum_equiv (finCongr hL) _ _ fun k => ?_)
      simp only [finCongr_apply, ofE_smul]
      rfl
    · refine (Fintype.sum_equiv (finCongr hL') _ _ fun k => ?_)
      simp only [finCongr_apply, ofE_smul]
      congr 2
      exact Fin.ext (by simp [idx2, hL])
  have hcorr : corrMat x.field x.n (Ji, Ji1, [], []) = colsToMat (NN x.n) (L ++ L') := rfl
  have hcols : corrCols x.field x.n (Ji, Ji1, [], []) = L ++ L' := rfl
  have hker := kernel_span hF (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L'))
  have hwf := kernel_wellFormed hF (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L'))
  -- the generators
  have hgen : ∀ c ∈ kernel x.field (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L')),
      decPair x.field.dec x.n (vecToPair x.n (mulVecR x.field (NN x.n) Ji.length
        (colsToMat (NN x.n) (Ji.map (pairToVec x.n))) (c.take Ji.length))) =
        P (decVec x.field.dec _ c) := by
    intro c _
    rw [decPair_vecToPair, decVec_mulVecR hF, decMat_colsToMat_mulVec' _ (by simp)]
    apply ofE_injective
    rw [ofE_toE]
    show _ = ofE (∑ k : Fin Ji.length, _)
    rw [ofE_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ofE_smul, List.getD_eq_getElem _ _ (by simp), List.getElem_map, decVec_pairToVec]
    congr 1
    simp only [decVec]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt k.2, ← List.getD_eq_getElem?_getD]
  have hgenK : ∀ c ∈ kernel x.field (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L')),
      P (decVec x.field.dec _ c) ∈ KerSG x i := by
    intro c hc
    have hv : decVec x.field.dec _ c ∈ LinearMap.ker
        (decMat x.field.dec (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L'))).mulVecLin :=
      hker ▸ Submodule.subset_span ⟨c, hc, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hM] at hv
    have hv' : P (decVec x.field.dec _ c) + σ (P (decVec x.field.dec _ c)) =
        W (decVec x.field.dec _ c) := by
      have h0 := ofE_injective (hv.trans (map_zero (ιE x)).symm)
      have := congrArg (· + W (decVec x.field.dec _ c)) h0
      simp only [zero_add, add_assoc, h2, add_zero] at this
      exact this
    refine ⟨hP _, ?_⟩
    simp only [SetLike.mem_coe]
    rw [Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply]
    exact hv' ▸ hW _
  apply le_antisymm
  · rw [spanP_le_iff]
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    have hc' : c ∈ kernel x.field (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L')) := hc
    rw [hgen c hc']
    exact hgenK c hc'
  · intro z hz
    obtain ⟨hzI, hzI'⟩ := hz
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply]
      at hzI'
    rw [← hJi, spanP] at hzI
    rw [← hJi1, spanP] at hzI'
    obtain ⟨c0, hc0⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hzI
    obtain ⟨d0, hd0⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hzI'
    let v : Fin (L ++ L').length → x.field.K := fun m =>
      if h : (m : ℕ) < Ji.length then c0 ⟨m, h⟩ else
        d0 ⟨m - Ji.length, by have := m.2; have h' := hlen; omega⟩
    have hPv : P v = z := by
      rw [← hc0]
      show ∑ k, v (idx1 k) • y k = _
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [v, idx1, k.isLt, dite_true]
      rfl
    have hWv : W v = z + σ z := by
      rw [← hd0]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [v, idx2, show ¬ (Ji.length + (l : ℕ) < Ji.length) by omega, dite_false,
        Nat.add_sub_cancel_left]
      rfl
    have hv : v ∈ spanVecs x.field.dec _ (kernel x.field (NN x.n) (L ++ L').length
        (colsToMat (NN x.n) (L ++ L'))) := by
      rw [hker, LinearMap.mem_ker, Matrix.mulVecLin_apply, hM, hPv, hWv, h2]
      exact map_zero (ιE x)
    have hz' : z ∈ (spanVecs x.field.dec _ (kernel x.field (NN x.n) (L ++ L').length
        (colsToMat (NN x.n) (L ++ L')))).map P := ⟨v, hv, hPv⟩
    rw [spanVecs, Submodule.map_span] at hz'
    refine (Submodule.span_le.2 ?_) hz'
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    rw [← hgen c hc]
    exact mem_spanP_of_mem (List.mem_map_of_mem hc)


/-- **Correctness of `flagAlg`**, for a correct quotient algorithm `qA`. -/
theorem flagAlg_specG {qA : AlgInst → AlgInst.QuotOut}
    (hqA : ∀ I : AlgInst, I.Valid → I.QuotSpec (qA I)) (x : GInst) (i : ℕ) (hx : x.Valid)
    (hi : 1 ≤ i) : FlagSpecG x i (flagAlg qA (x, i)) := by
  classical
  have hF := hx.1
  have hv := hx.2.2.1
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  have := charP_two_ofG hx
  have : Module.Finite (ZMod x.field.p) x.field.K := Module.Finite.of_basis (powBasis hF)
  have : Finite x.field.K := Module.finite_of_finite (ZMod x.field.p)
  let _ : Fintype x.field.K := Fintype.ofFinite _
  set Q := qA (toAlgInst x.toSSQ) with hQdef
  have hQ : QuotOKG x.toSSQ x.F Q := quotOK_of_quotSpecG hF hv (hqA _ (toAlgInst_validG hF hv))
  set Jg := radL x.field x.n x.basis Q with hJgdef
  have hJg : spanP x Jg = x.JJ := spanP_radLG hx hQ
  set Ji := powL x.field x.n Jg i with hJidef
  set Ji1 := powL x.field x.n Jg (i + 1) with hJi1def
  have hJi : spanP x Ji = x.JJ ^ i := spanP_powLG hF hJg i
  have hJi1 : spanP x Ji1 = x.JJ ^ (i + 1) := spanP_powLG hF hJg (i + 1)
  set U0 := imSL x.field x.n Ji Ji1 with hU0def
  have hU0 : spanP x U0 = ImSG x i := spanP_imSLG hF hJi hJi1
  set kerG := kerSL x.field x.n Ji Ji1 with hkerGdef
  have hkerG : spanP x kerG = KerSG x i := spanP_kerSLG hx hJi hJi1
  set eps := epsL x.field x.n x.basis Q with hepsdef
  set cands := candL x.field x.n eps kerG with hcandsdef
  set pre := preL x.field x.n x.basis U0 cands with hpredef
  set N := cands.length with hNdef
  set Λ := layG hx i hi with hΛdef
  set s : ℕ → Bool := fun k => !memSpan x.field (NN x.n) ((pre k).map (pairToVec x.n))
    (pairToVec x.n (cands.getD k ([], []))) with hsdef
  have hout : flagAlg qA (x, i) =
      (Ji, Ji1, U0, ((List.range N).filter s).map fun k => pre (k + 1)) := rfl
  rw [hout]
  -- the quotient map
  obtain ⟨-, hQa, hQfield, hQlen, -, π, himg, hπ1, hπmul, hπsurj, hπker⟩ := hQ
  let _ : ∀ j : Fin Q.t, Field (Q.field x.toSSQ.field.p j).K := fun j => by
    haveI := Fact.mk (hQfield j).prime
    haveI := Fact.mk (hQfield j).irreducible
    exact inferInstance
  have heps := fun j => epsL_specG (x := x.toSSQ) hF hv hQlen himg hπsurj hQa hQfield j
  let ε : Fin Q.t → E x.n x.field.K := fun j => decPair x.field.dec x.n (eps.getD j ([], []))
  have hεF : ∀ j, ε j ∈ x.FF := fun j => (heps j).1
  have hπε : ∀ j, π (ε j) = e11P (K := fun j => (Q.field x.toSSQ.field.p j).K) hQa j :=
    fun j => (heps j).2
  have hker' : ∀ y ∈ x.FF.toSubring, π y = 0 ↔ y ∈ (x.JJ : Set (E x.n x.field.K)) :=
    fun y hy => hπker y hy
  have hmul' : ∀ y ∈ x.FF.toSubring, ∀ z ∈ x.FF.toSubring, π (y * z) = π y * π z :=
    fun y hy z hz => hπmul y hy z hz
  have hsurj' : ∀ w, ∃ y ∈ x.FF.toSubring, π y = w := hπsurj
  have hprim : ∀ j, ∀ y ∈ x.FF, y * ε j ∉ radS x.F →
      ∃ z ∈ x.FF, z * y * ε j - ε j ∈ radS x.F := fun j =>
    prim_of_pi hQa x.FF.toSubring _ π hmul' hsurj' hker' (hεF j) (hπε j)
  -- the candidates
  have hgetD : ∀ {l : List FPair} {k : ℕ}, k < l.length → l.getD k ([], []) ∈ l := by
    intro l k h
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  have hepsj : ∀ j : Fin Q.t, eps.getD j ([], []) ∈ eps := fun j =>
    hgetD (by rw [show eps = epsL x.field x.n x.basis Q from rfl, epsL, List.length_map,
      List.length_range]; exact j.2)
  have hcand : ∀ c ∈ cands, ∃ j : Fin Q.t, ∃ w ∈ kerG,
      c = conjP x.field x.n (eps.getD j ([], [])) w := by
    intro c hc
    obtain ⟨e, he, hce⟩ := List.mem_flatMap.1 hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hce
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    refine ⟨⟨j, List.mem_range.1 hj⟩, w, hw, ?_⟩
    rw [show eps = epsL x.field x.n x.basis Q from rfl, epsL,
      getD_range_map _ _ _ (List.mem_range.1 hj)]
  have hcandK : ∀ c ∈ cands, ∃ j : Fin Q.t, ∃ w ∈ KerSG x i,
      decPair x.field.dec x.n c = ε j * w * estar x.n x.field.K (ε j) := by
    intro c hc
    obtain ⟨j, w, hw, rfl⟩ := hcand c hc
    exact ⟨j, _, hkerG ▸ mem_spanP_of_mem hw, decPair_conjP hF _ _⟩
  have hcandMem : ∀ k < N, cands.getD k ([], []) ∈ cands := fun k hk => hgetD hk
  -- the subspaces
  have hBS : Submodule.span x.field.K (BS x) = Subalgebra.toSubmodule Λ.F :=
    span_basis_eqG (x := x.toSSQ) hv
  have hBSF : ∀ b ∈ BS x, b ∈ Λ.F := fun b hb => by
    show b ∈ Subalgebra.toSubmodule Λ.F
    rw [← hBS]
    exact Submodule.subset_span hb
  let vk : ℕ → E x.n x.field.K := fun k => decPair x.field.dec x.n (cands.getD k ([], []))
  let Sk : ℕ → Submodule x.field.K (E x.n x.field.K) := fun k => Submodule.span x.field.K
    (insert (vk k) ((fun b => b * vk k * estar x.n x.field.K b) '' BS x))
  have hPsucc : ∀ k < N, spanP x (pre (k + 1)) = spanP x (pre k) ⊔ Sk k := fun k hk => by
    rw [hpredef, spanP_preL_succ _ _ _ hk, spanP_tL hF]
  have hP0 : spanP x (pre 0) = Λ.Im := by
    rw [hpredef, spanP_preL_zero, hU0]
    rfl
  have hvkK : ∀ k < N, vk k ∈ Λ.Ker := fun k hk => by
    obtain ⟨j, w, hw, he⟩ := hcandK _ (hcandMem k hk)
    show decPair x.field.dec x.n _ ∈ Λ.Ker
    rw [he]
    exact Λ.conjL_mem_Ker (hεF j) hw
  have hSkK : ∀ k < N, Sk k ≤ Λ.Ker := fun k hk => by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨b, hb, rfl⟩)
    · exact hvkK k hk
    · exact Λ.conjL_mem_Ker (hBSF b hb) (hvkK k hk)
  have hinv : ∀ k ≤ N, Λ.Im ≤ spanP x (pre k) ∧ spanP x (pre k) ≤ Λ.Ker ∧
      Inv Λ (spanP x (pre k)) := by
    intro k hk
    induction k with
    | zero => rw [hP0]; exact ⟨le_rfl, Λ.Im_le_Ker, inv_Im Λ⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [hPsucc k (by omega)]
      refine ⟨le_sup_of_le_left h1, sup_le h2 (hSkK k (by omega)), ?_⟩
      have heq : spanP x (pre k) ⊔ Sk k = spanP x (pre k) ⊔ (Sk k ⊔ Λ.Im) := by
        rw [sup_comm (Sk k), ← sup_assoc, sup_eq_left.2 h1]
      rw [heq]
      exact inv_sup Λ h3 (inv_span_sup_Im Λ hBS (hvkK k (by omega)))
  have hmono : ∀ k ≤ N, spanP x (pre k) ≤ spanP x (pre N) := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih => exact le_trans (by rw [hPsucc k hk]; exact le_sup_left) ih
  have hvkP : ∀ k < N, vk k ∈ spanP x (pre (k + 1)) := fun k hk => by
    rw [hPsucc k hk]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _))
  -- the end of the chain
  have htop : spanP x (pre N) = KerSG x i := by
    refine le_antisymm (hinv N le_rfl).2.1 ?_
    obtain ⟨u, v, hu, hv', hcov⟩ := cover_of_pi hQa x.FF.toSubring _ π hmul' hsurj' hker'
      x.FF.one_mem hπ1 ε hεF hπε
    refine ker_le_of_coverG hx.2.2.1.star hi rfl rfl rfl (Λ := Λ) (spanP x (pre N)) (hinv N le_rfl).1
      (hinv N le_rfl).2.2 ε hεF Sigma.fst u v hu hv' hcov fun j w hw => ?_
    have hle : KerSG x i ≤ (spanP x (pre N)).comap (Λ.conjL (ε j)) := by
      rw [← hkerG, spanP_le_iff]
      intro g hg
      have hc : conjP x.field x.n (eps.getD j ([], [])) g ∈ cands :=
        List.mem_flatMap.2 ⟨_, hepsj j, List.mem_map.2 ⟨g, hg, rfl⟩⟩
      obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hc
      have := hmono (k + 1) hk (hvkP k hk)
      simp only [vk, List.getD_eq_getElem _ _ hk, hkc, decPair_conjP hF] at this
      exact this
    exact hle hw
  -- the flag
  have h0 : spanP x U0 = spanP x (pre 0) := by rw [hpredef, spanP_preL_zero]
  have hskip : ∀ k < N, s k = false → spanP x (pre (k + 1)) = spanP x (pre k) := by
    intro k hk hs
    have hmem : vk k ∈ spanP x (pre k) := by
      have : memSpan x.field (NN x.n) ((pre k).map (pairToVec x.n))
          (pairToVec x.n (cands.getD k ([], []))) = true := by
        simpa [hsdef] using hs
      exact (memSpan_iff_mem hF _ _).1 this
    rw [hPsucc k hk, sup_eq_left]
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨b, hb, rfl⟩)
    · exact hmem
    · exact (hinv k hk.le).2.2 b (hBSF b hb) _ hmem
  have hstrict : ∀ k < N, s k = true → spanP x (pre k) < spanP x (pre (k + 1)) := by
    intro k hk hs
    have hnot : vk k ∉ spanP x (pre k) := by
      intro hmem
      have := (memSpan_iff_mem hF (pre k) (cands.getD k ([], []))).2 hmem
      have hs' : (!memSpan x.field (NN x.n) ((pre k).map (pairToVec x.n))
          (pairToVec x.n (cands.getD k ([], [])))) = true := hs
      rw [this] at hs'
      exact absurd hs' (by decide)
    refine lt_of_le_of_ne (by rw [hPsucc k hk]; exact le_sup_left) fun h => hnot ?_
    rw [h]
    exact hvkP k hk
  have hdim : ∀ k < N, Module.finrank x.field.K ↥(spanP x (pre (k + 1))) ≤
      Module.finrank x.field.K ↥(spanP x (pre k)) + 2 * x.n := by
    intro k hk
    obtain ⟨j, w, hw, he⟩ := hcandK _ (hcandMem k hk)
    have hvk : vk k = ε j * w * Λ.σ (ε j) := he
    rw [hPsucc k hk]
    refine finrank_sup_span_leG hx.2.2.1.star hi rfl rfl rfl rfl (spanP x (pre k)) (hinv k hk.le).1
      (hinv k hk.le).2.1 (hinv k hk.le).2.2 (hεF j) (hprim j) hw _ ?_
    rintro _ (rfl | ⟨b, hb, rfl⟩)
    · refine ⟨1, Λ.F.one_mem, ?_⟩
      rw [hvk, KInvolution.map_one, one_mul, mul_one]
    · refine ⟨b, hBSF b hb, ?_⟩
      rw [hvk]
      rfl
  obtain ⟨hc, ht, hq, hd⟩ := flagU_of_steps (x := x) U0 pre s (2 * x.n)
    (fun U => ∀ a ∈ x.FF, ∀ z ∈ U, a * z * estar x.n x.field.K a ∈ U) h0 N hskip hstrict hdim
    (fun k hk => (hinv k hk).2.2)
  exact ⟨hJi, hJi1, hU0, hc, ht.trans htop, hq, hd⟩


end GroupIso.F2RepAlg
