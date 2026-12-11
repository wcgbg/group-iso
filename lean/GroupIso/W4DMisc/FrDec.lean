import GroupIso.W4DMisc.FrAct

/-!
# `transport:frames`: the listed vectors

The list-level coordinates `frVec` (`GroupIso/W4DMisc/FrAlg.lean`) decode to `frPsi`
(`decVec_frVec`), when the capped dimensions of the summands of `C₀` are exact.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.W3Eval GroupIso.MTC.Alg
  GroupIso.Deg2.Alg2.FpA Matrix

theorem decVec_append {K : Type*} [Zero K] (dec : FElt → K) {m n : ℕ} (l₁ l₂ : FVec)
    (h : l₁.length = m) : decVec dec (m + n) (l₁ ++ l₂) =
      Fin.append (decVec dec m l₁) (decVec dec n l₂) := by
  funext t
  refine Fin.addCases (fun t => ?_) (fun t => ?_) t
  · rw [Fin.append_left]
    simp only [decVec, Fin.val_castAdd]
    rw [List.getD_append _ _ _ _ (by omega)]
  · rw [Fin.append_right]
    simp only [decVec, Fin.val_natAdd]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    congr 2; omega

theorem flatMap_range_succ {α : Type*} (n : ℕ) (f : ℕ → List α) :
    (List.range (n + 1)).flatMap f = f 0 ++ (List.range n).flatMap (fun k => f (k + 1)) := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

section Dec

variable (r c : ℕ) (I : FramesInst) [Fact I.p.Prime] (hs : I.s ≤ I.dims.length) (hvs : I.vIdx < I.s)

/-- `psiZ` for the instance, on a suffix of `C₀`. -/
noncomputable abbrev psiI (Z : TensorShape) :
    Matrix (Fin (I.d I.vIdx * shapeDim I.d Z)) (Fin I.e) (ZMod I.p) →
      Fin (shapeDim (frBase r c I).d (Z.map (ext (shiftIdx I.s) ⟨I.s, true, 0⟩ ⟨I.vIdx, false, 0⟩)))
        → ZMod I.p :=
  psiZ (shiftIdx I.s) (frD_shift r c I hs) ⟨I.s, true, 0⟩ ⟨I.vIdx, false, 0⟩ (frD_s r c I hs)
    (frD_v r c I hs hvs) Z

omit [Fact I.p.Prime] in
theorem one_le_frCap : 1 ≤ frCap r I := by
  unfold frCap
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by positivity))

variable (hcap : ∀ cc ∈ I.C₀, compDim I.d cc ≤ frCap r I)
include hcap

omit [Fact I.p.Prime] in
theorem frCD_eq_compDim {cc : Component} (hcc : cc ∈ I.C₀) : frCD r I cc = compDim I.d cc := by
  unfold frCD
  rw [cprod_eq (one_le_frCap r I)]
  exact min_eq_left (hcap cc hcc)

omit [Fact I.p.Prime] in
theorem frCDk_eq_compDim {k : ℕ} (hk : k < I.C₀.length) :
    frCD r I (I.C₀.getD k []) = compDim I.d (I.C₀.getD k []) :=
  frCD_eq_compDim r I hcap (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)

omit [Fact I.p.Prime] in
theorem frOff_eq_sum (k : ℕ) : frOff r I k = ((I.C₀.take k).map (compDim I.d)).sum := by
  unfold frOff
  rw [sumL_eq]
  congr 1
  refine List.map_congr_left fun cc hcc => frCD_eq_compDim r I hcap (List.mem_of_mem_take hcc)

omit [Fact I.p.Prime] in
theorem frD0_eq_D₀ : frD0 r I = I.D₀ := by
  unfold frD0
  rw [sumL_eq, List.map_congr_left fun cc hcc => frCD_eq_compDim r I hcap hcc]
  rfl

omit [Fact I.p.Prime] in
theorem frOff_pre {pre Z : TensorShape} (hC : I.C₀ = pre ++ Z) :
    frOff r I pre.length = (pre.map (compDim I.d)).sum := by
  rw [frOff_eq_sum r I hcap, hC, List.take_left]

omit [Fact I.p.Prime] in
theorem frOff_pre_succ {pre Z : TensorShape} {cc : Component} (hC : I.C₀ = pre ++ cc :: Z) :
    frOff r I (pre.length + 1) = (pre.map (compDim I.d)).sum + compDim I.d cc := by
  rw [frOff_eq_sum r I hcap, hC, show pre ++ cc :: Z = (pre ++ [cc]) ++ Z by simp,
    show pre.length + 1 = (pre ++ [cc]).length by simp, List.take_left]
  simp

/-- The matrix read from `F` on a suffix of `C₀` starting at the summand `k₀`. -/
def blkMat (F : FMat) (k₀ : ℕ) (Z : TensorShape) :
    Matrix (Fin (I.d I.vIdx * shapeDim I.d Z)) (Fin I.e) (ZMod I.p) :=
  fun rr j => decFp I.p (ent F ((finProdFinEquiv.symm rr).1 * I.D₀ + frOff r I k₀ +
    (finProdFinEquiv.symm rr).2) j)

theorem decVec_blocks (F : FMat) : ∀ (Z pre : TensorShape), I.C₀ = pre ++ Z →
    decVec (decFp I.p) (shapeDim (frBase r c I).d (Z.map (ext (shiftIdx I.s) ⟨I.s, true, 0⟩
      ⟨I.vIdx, false, 0⟩))) ((List.range Z.length).flatMap fun k => frBlock r I F (pre.length + k))
      = psiI r c I hs hvs Z (blkMat r I F pre.length Z)
  | [], _, _ => funext fun t => Fin.elim0 t
  | cc :: Z, pre, hC => by
    have hk : pre.length < I.C₀.length := by rw [hC]; simp
    have hget : I.C₀.getD pre.length [] = cc := by
      rw [List.getD_eq_getElem _ _ hk]; simp [hC]
    have hcd : frCD r I (I.C₀.getD pre.length []) = compDim I.d cc := by
      rw [frCDk_eq_compDim r I hcap hk, hget]
    rw [List.length_cons, flatMap_range_succ]
    have hlen : (frBlock r I F (pre.length + 0)).length =
        compDim (frBase r c I).d (ext (shiftIdx I.s) ⟨I.s, true, 0⟩ ⟨I.vIdx, false, 0⟩ cc) := by
      rw [compDim_ext (shiftIdx I.s) (frD_shift r c I hs) _ _ (frD_s r c I hs) (frD_v r c I hs hvs)]
      simp only [frBlock, List.length_map, List.length_range]
      rw [Nat.add_zero, hcd]
      rfl
    show decVec (decFp I.p) (compDim (frBase r c I).d (ext (shiftIdx I.s) ⟨I.s, true, 0⟩
      ⟨I.vIdx, false, 0⟩ cc) + shapeDim (frBase r c I).d (Z.map (ext (shiftIdx I.s) ⟨I.s, true, 0⟩
      ⟨I.vIdx, false, 0⟩))) _ = _
    rw [decVec_append _ _ _ hlen]
    refine Eq.trans ?_ (psiZ_cons _ _ _ _ _ _ cc Z _).symm
    have hC' : I.C₀ = (pre ++ [cc]) ++ Z := by simp [hC]
    have ih := decVec_blocks F Z (pre ++ [cc]) hC'
    have hfun : (fun k => frBlock r I F (pre.length + (k + 1))) =
        fun k => frBlock r I F ((pre ++ [cc]).length + k) := by
      funext k; congr 1; simp; omega
    rw [hfun, ih]
    congr 1
    · funext t
      have ht : (t : ℕ) < I.e * (frA I * frCD r I (I.C₀.getD (pre.length + 0) [])) := by
        rw [Nat.add_zero, hcd]
        exact lt_of_lt_of_eq t.2 (compDim_ext (shiftIdx I.s) (frD_shift r c I hs) _ _
          (frD_s r c I hs) (frD_v r c I hs hvs) cc)
      simp only [decVec, frBlock]
      rw [FqLA.getD_map_range _ _ _ ht]
      simp only [psiC, vecC, vecR, Function.comp_apply, transpose_apply, rowsL, blkMat]
      erw [Equiv.symm_apply_apply]
      simp only [Nat.add_zero, hcd, frD0_eq_D₀ r I hcap, finProdFinEquiv_symm_apply,
        Fin.coe_divNat, Fin.coe_modNat, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      rw [Nat.mod_mul_left_mod]
      rfl
    · congr 1
      funext rr j
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective rr
      simp only [blkMat, rowsR, Equiv.symm_apply_apply]
      rw [show (pre ++ [cc]).length = pre.length + 1 by simp, frOff_pre_succ r I hcap hC,
        frOff_pre r I hcap hC]
      congr 2
      erw [Equiv.symm_apply_apply]
      simp only [Fin.val_natAdd]
      omega

omit [Fact I.p.Prime] hcap in
theorem frOff_zero : frOff r I 0 = 0 := by simp [frOff, sumL_eq]

/-- **The listed coordinates decode to `frPsi`.** -/
theorem decVec_frVec (F : FMat) :
    decVec (decFp I.p) (frBase r c I).D (frVec r I F) =
      frPsi r c I hs hvs (decMat (decFp I.p) (I.d I.vIdx * I.D₀) I.e F) := by
  have h := decVec_blocks r c I hs hvs hcap F I.C₀ [] (by simp)
  simp only [List.length_nil, Nat.zero_add] at h
  refine h.trans ?_
  show psiI r c I hs hvs I.C₀ _ = psiI r c I hs hvs I.C₀ _
  congr 1
  funext rr j
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective rr
  simp only [blkMat, Equiv.symm_apply_apply, frOff_zero, decMat, ent, finProdFinEquiv_apply_val]
  congr 3
  ring

end Dec

end GroupIso.W4DMisc
