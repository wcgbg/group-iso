import GroupIso.Classical.W4OddR.SepFactor
import GroupIso.Classical.P6bC2Adj.ChainInj

/-!
# The injective modules of the joint chain algebra, in odd characteristic

The core of `chain_injectives_injective` (`family:chain-injectives`, `family:matrix-enveloping-algebras-injective-quotients`). The
proofs of `P6bC2Adj.atIdx_injective` and `P6bC2Adj.jN_injective` (written for special linear and
unitary factors) go through for factors of every type once

* the field trace `Tr_{K_i/F_p}` is known to be nonzero on every defining field
  (`exists_trDef_ne_zero'`, from `P6bOddImg.trDef_exists_ne`), and
* the right ideals `e A` are replaced by `z e A`, with `z` the separating element of
  `W4OddR.exists_joint_sep`: an element of `z e A` that vanishes on `⊕_i M_i` vanishes
  (`adjust_sep`), which replaces `P6bC2Adj.envFp_eq_zero_of_adjM` (true only when `Mat(n_i, K_i)`
  is the `K_i`-span of `M_i`).

All proved.
-/

namespace GroupIso.Classical.W4OddR

open GroupIso.Classical GroupIso.Classical.P6bC2Adj Matrix

variable {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)

/-- `Tr_{K_i/F_p}` is not identically zero on the defining field (`p` odd, every type). -/
theorem exists_trDef_ne_zero' (hp : p ≠ 2) (F : ClFactor p) (hV : F.form.Valid) :
    ∃ c ∈ defField F.form, trDef F c ≠ 0 := by
  obtain ⟨c, hc, h⟩ := P6bOddImg.trDef_exists_ne hp F hV
  exact ⟨c, (P6bOddImg.mem_defFieldSub _ c).1 hc, h⟩

/-- Nondegeneracy of `Tr_{K_i/F_p}` on `K_i` (`p` odd, every type). -/
theorem trDef_nondeg' (hp : p ≠ 2) (F : ClFactor p) (hV : F.form.Valid) {x : F.K}
    (hx : x ∈ defField F.form) (h : ∀ c ∈ defField F.form, trDef F (c * x) = 0) : x = 0 := by
  by_contra hx0
  obtain ⟨c, hc, hc0⟩ := exists_trDef_ne_zero' hp F hV
  have hm : c * x⁻¹ ∈ defField F.form := by
    rw [← mem_defSub] at hc hx ⊢
    exact mul_mem hc (inv_mem hx)
  have := h _ hm
  rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one] at this
  exact hc0 this

omit [Fact p.Prime] in
/-- Replacing `e` by `z e` for the separating element `z`: the same values on `⊕_i M_i`, and an
element of `z e A` that vanishes on `⊕_i M_i` is zero. -/
theorem adjust_sep (hF : ClProd.Stable Fs) (z : Module.End ℤ (JW Fs))
    (hzE : z ∈ envFp (jointConjRep Fs)) (hzN : ∀ X ∈ jN Fs, z X = X)
    (hz0 : ∀ b ∈ envFp (jointConjRep Fs), (∀ X ∈ jN Fs, b X = 0) → z * b = 0)
    {e : Module.End ℤ (JW Fs)} (he : e ∈ envFp (jointConjRep Fs)) {T : JW Fs → JW Fs}
    (heX : ∀ X ∈ jN Fs, e X = T X) :
    ∃ e' ∈ envFp (jointConjRep Fs), (∀ X ∈ jN Fs, e' X = T X) ∧
      ∀ A ∈ envFp (jointConjRep Fs), (∀ X ∈ jN Fs, (e' * A) X = 0) → e' * A = 0 := by
  have hz : ∀ b ∈ envFp (jointConjRep Fs), ∀ X ∈ jN Fs, z (b X) = b X := fun b hb X hX =>
    hzN _ (envFp_mem_of_isInv (isInv_jN Fs hF) hb hX)
  refine ⟨z * e, mul_mem_envFp hzE he, fun X hX => ?_, fun A hA h0 => ?_⟩
  · rw [mul_apply_eq_comp, hz e he X hX, heX X hX]
  · rw [mul_assoc]
    refine hz0 _ (mul_mem_envFp he hA) fun X hX => ?_
    have h := h0 X hX
    rwa [mul_apply_eq_comp, mul_apply_eq_comp,
      hz e he _ (envFp_mem_of_isInv (isInv_jN Fs hF) hA hX), ← mul_apply_eq_comp] at h

section Index

variable (hp : p ≠ 2) (hF : ClProd.Stable Fs) (hJ : JointChainAlgebra Fs)
  (z : Module.End ℤ (JW Fs)) (hzE : z ∈ envFp (jointConjRep Fs)) (hzN : ∀ X ∈ jN Fs, z X = X)
  (hz0 : ∀ b ∈ envFp (jointConjRep Fs), (∀ X ∈ jN Fs, b X = 0) → z * b = 0)
include hp hF hJ hzE hzN hz0

/-- **`M_i/K_i I` is injective** over the joint enveloping algebra of `⊕_i Mat(n_i, K_i)`
(`family:chain-injectives`), for factors of every type in odd characteristic: as
`P6bC2Adj.atIdx_injective`, the dual of the right ideal `e_i A` (with `e_i` replaced by `z e_i`
for the separating element `z`), through the pairing `(a, q) ↦ Tr_{K_i/F_p}(ν((a q)_i))`. -/
theorem atIdx_injective_sep (i : Fin t) (hsc : scalM (Fs i).form < adjM0 (Fs i).form) :
    IsAInjective (jointConjRep Fs) (jointConjRep Fs) (atIdx Fs i (adjM (Fs i).form))
      (atIdx Fs i (scalM (Fs i).form)) := by
  classical
  have hV := (hF i).1
  have hn := hn_pos Fs hF i
  obtain ⟨y, hy0, hys⟩ := IsConcreteLE.exists_of_lt hsc
  obtain ⟨ν, hν1, hνy⟩ := exists_functional_of_notMem _ hV hys
  obtain ⟨e, he, heX⟩ := exists_envFp_single Fs hJ i (isChainBlock_smulRight _ hV hn ν hν1 hy0)
  obtain ⟨e, he, heX, hkill⟩ := adjust_sep Fs hF z hzE hzN hz0 he heX
  let E : AddSubgroup (Module.End ℤ (JW Fs)) :=
    (envFp (jointConjRep Fs)).map (AddMonoidHom.mulLeft e)
  let lam : JW Fs →+ ZMod p := (trDef (Fs i)).comp
    ((defSub (Fs i).form).subtype.toAddMonoidHom.comp
      (ν.toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)))
  have hlam : ∀ X, lam X = trDef (Fs i) ((ν (X i) : defSub (Fs i).form) : (Fs i).K) :=
    fun _ => rfl
  have hνc : ∀ c ∈ defField (Fs i).form, ((ν (c • y) : defSub (Fs i).form) : (Fs i).K) = c := by
    intro c hc
    rw [functional_smul _ ν hc, hνy]
    simp
  -- the value of the pairing on `e X`
  have hle : ∀ X ∈ jN Fs, lam (e X) = trDef (Fs i) ((ν (X i) : defSub (Fs i).form) : (Fs i).K) := by
    intro X hX
    rw [heX X hX, hlam, Pi.single_eq_same, smulRightBlock_apply,
      hνc _ ((mem_defSub _ _).1 (ν (X i)).2)]
  have hPinv : IsInv (jointConjRep Fs) (atIdx Fs i (scalM (Fs i).form)) :=
    isInv_atIdx Fs i fun g _ hX => conjRep_mem_scalM _ g hX
  have hPN : atIdx Fs i (scalM (Fs i).form) ≤ jN Fs := atIdx_le_jN Fs i inf_le_left
  refine isAInjective_of_pairing (jointConjRep Fs) (jW_p Fs) _ _
    (isInv_atIdx Fs i fun g _ hX => conjRep_mem_adjM _ hV g hX) E ?_ ?_ lam ?_ ?_ ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact mul_mem_envFp he ha
  · rintro _ ⟨a, ha, rfl⟩ g
    exact ⟨a * jointConjRep Fs g, mul_mem_envFp ha (AddSubgroup.subset_closure ⟨g, rfl⟩),
      by simp [mul_assoc]⟩
  · intro x hx
    rw [hlam, functional_scalM _ hV hn ν hν1 ((mem_atIdx Fs).1 hx).1]
    simp
  · rintro _ ⟨a, ha, rfl⟩ x hx
    have hax := envFp_mem_of_isInv hPinv ha hx
    simp only [AddMonoidHom.coe_mulLeft, mul_apply_eq_comp]
    rw [hle _ (hPN hax), functional_scalM _ hV hn ν hν1 ((mem_atIdx Fs).1 hax).1]
    simp
  · intro q hq h0
    refine (mem_atIdx Fs).2 ⟨?_, ((mem_atIdx Fs).1 hq).2⟩
    by_contra hqs
    obtain ⟨φ, hφ1, hφq⟩ := exists_functional_of_notMem _ hV hqs
    obtain ⟨c, hc, hc0⟩ := exists_trDef_ne_zero' hp (Fs i) hV
    have hm : c • y ∈ adjM0 (Fs i).form := smul_mem_adjM0 _ hc hy0
    obtain ⟨A, hA, hAX⟩ := exists_envFp_single Fs hJ i (isChainBlock_smulRight _ hV hn φ hφ1 hm)
    have h := h0 (e * A) ⟨A, hA, rfl⟩
    rw [mul_apply_eq_comp, hAX q (atIdx_le_jN Fs i le_rfl hq), smulRightBlock_apply, hφq,
      OneMemClass.coe_one, one_smul, hle _ (single_mem_jN Fs i hm.1), Pi.single_eq_same,
      hνc c hc] at h
    exact hc0 h
  · rintro _ ⟨A, hA, rfl⟩ h0
    simp only [AddMonoidHom.coe_mulLeft] at h0 ⊢
    refine hkill A hA fun X hX => ?_
    obtain ⟨c', a', ha', hA'⟩ := envFp_decomp Fs hJ hA
    -- `γ(Y) = ν(c' Y + a'_i Y)` vanishes on `M_i`
    have hγ : ∀ Y ∈ adjM (Fs i).form, ν (c' • Y + a' i Y) = 0 := by
      intro Y hY
      have hγk : ∀ d ∈ defField (Fs i).form,
          trDef (Fs i) (d * (ν (c' • Y + a' i Y) : (Fs i).K)) = 0 := by
        intro d hd
        have hdY : d • Y ∈ adjM (Fs i).form := smul_mem_adjM _ hd hY
        have hq : (Pi.single i (d • Y) : JW Fs) ∈ atIdx Fs i (adjM (Fs i).form) :=
          single_mem_atIdx Fs hdY
        have h := h0 _ hq
        have hAq := envFp_mem_of_isInv (isInv_jN Fs hF) hA (single_mem_jN Fs i hdY)
        rw [mul_apply_eq_comp, hle _ hAq, hA' _ (single_mem_jN Fs i hdY)] at h
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same] at h
        rwa [(ha' i).1 d hd Y hY, smul_comm, ← smul_add, functional_smul _ ν hd] at h
      have := trDef_nondeg' hp (Fs i) hV ((mem_defSub _ _).1 (ν (c' • Y + a' i Y)).2) hγk
      exact Subtype.ext this
    have hAX := envFp_mem_of_isInv (isInv_jN Fs hF) hA hX
    rw [mul_apply_eq_comp, heX _ hAX, hA' X hX]
    simp only [Pi.add_apply, Pi.smul_apply, smulRightBlock_apply]
    rw [hγ _ (hX i trivial)]
    simp

/-- **`(⊕_i M_i)/P_*` is injective** over the joint enveloping algebra of `⊕_i Mat(n_i, K_i)`
(`family:chain-injectives`), for factors of every type in odd characteristic: as
`P6bC2Adj.jN_injective`, the dual of the right ideal `e_0 A` (with `e_0` replaced by `z e_0`),
through the pairing `(a, q) ↦ Σ_i Tr_{K_i/F_p}(β_i((a q)_i))`. Its annihilator in `⊕_i M_i` is
`P_*`. -/
theorem jN_injective_sep (hsc : ∀ i, scalM (Fs i).form < adjM0 (Fs i).form) :
    IsAInjective (jointConjRep Fs) (jointConjRep Fs) (jN Fs) (traceDen Fs) := by
  classical
  have hV : ∀ i, (Fs i).form.Valid := fun i => (hF i).1
  have hn : ∀ i, 0 < (Fs i).n := hn_pos Fs hF
  choose β hβ using fun i => exists_functional_one (Fs i).form (hn i)
  choose π hπ hπ' using fun i => exists_proj_adjM0 (Fs i).form
  let cb : ∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K →+
      Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K := fun i => cornerBlock _ (β i) (π i)
  have hcb : ∀ i, IsChainBlock (Fs i).form (cb i) := fun i =>
    isChainBlock_corner _ (hV i) (hn i) (hsc i).le (β i) (hβ i) (π i) (hπ i) (hπ' i)
  obtain ⟨e, he, heX⟩ := exists_envFp_of_blocks Fs hJ 1 cb hcb
  obtain ⟨e, he, heX, hkill⟩ := adjust_sep Fs hF z hzE hzN hz0 he heX
  -- `β_i(c I) = c`
  have hβc : ∀ i, ∀ c ∈ defField (Fs i).form,
      ((β i (c • 1) : defSub (Fs i).form) : (Fs i).K) = c := by
    intro i c hc
    rw [functional_smul _ (β i) hc, hβ i]
    simp
  -- `β_i ∘ (1 + cb_i) = β_i`
  have hβe : ∀ i (Z : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K),
      β i (Z + cb i Z) = β i Z := by
    intro i Z
    have h := hβc i _ ((mem_defSub _ _).1 (β i (π i Z)).2)
    simp only [cb, cornerBlock_apply, map_add, map_sub]
    rw [Subtype.ext h]
    abel
  -- `(1 + cb_i) Z = β_i(Z) I` on `M_{i,0}`
  have hM0 : ∀ i, ∀ Z ∈ adjM0 (Fs i).form, Z + cb i Z = ((β i Z : defSub (Fs i).form) :
      (Fs i).K) • 1 := by
    intro i Z hZ
    simp only [cb, cornerBlock_apply, hπ' i Z hZ]
    abel
  let lam : JW Fs →+ ZMod p := ∑ i, (trDef (Fs i)).comp
    ((defSub (Fs i).form).subtype.toAddMonoidHom.comp
      ((β i).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)))
  have hlam : ∀ X, lam X = ∑ i, trDef (Fs i) ((β i (X i) : defSub (Fs i).form) : (Fs i).K) := by
    intro X
    simp only [lam, AddMonoidHom.finsetSum_apply]
    rfl
  have heZ : ∀ Z ∈ jN Fs, ∀ i, e Z i = Z i + cb i (Z i) := by
    intro Z hZ i
    rw [heX Z hZ]
    simp
  have hle : ∀ Z ∈ jN Fs, lam (e Z) = lam Z := by
    intro Z hZ
    rw [hlam, hlam]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [heZ Z hZ i, hβe]
  -- `lam` of a single scalar
  have hlam_single : ∀ i, ∀ c ∈ defField (Fs i).form,
      lam (Pi.single i (c • 1)) = trDef (Fs i) c := by
    intro i c hc
    rw [hlam, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]; simp)
      (by simp), Pi.single_eq_same, hβc i c hc]
  have hlam_single' : ∀ i (Y : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K),
      lam (Pi.single i Y) = trDef (Fs i) ((β i Y : defSub (Fs i).form) : (Fs i).K) := by
    intro i Y
    rw [hlam, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]; simp)
      (by simp), Pi.single_eq_same]
  have hlamP : ∀ x ∈ traceDen Fs, lam x = 0 := by
    intro x hx
    obtain ⟨c, hc, hs, rfl⟩ := exists_of_mem_traceDen Fs hx
    rw [hlam, ← hs]
    exact Finset.sum_congr rfl fun i _ => by rw [hβc i (c i) (hc i)]
  have hPN : ∀ x ∈ traceDen Fs, x ∈ jN Fs := by
    intro x hx
    obtain ⟨c, hc, -, rfl⟩ := exists_of_mem_traceDen Fs hx
    exact traceDen_le_jN' Fs hF fun j => ⟨c j, hc j, rfl⟩
  have hPinv : IsInv (jointConjRep Fs) (traceDen Fs) := fun g x hx => by
    rw [traceDen_le_fixedSub Fs hx g]; exact hx
  let E : AddSubgroup (Module.End ℤ (JW Fs)) :=
    (envFp (jointConjRep Fs)).map (AddMonoidHom.mulLeft e)
  refine isAInjective_of_pairing (jointConjRep Fs) (jW_p Fs) _ _ (isInv_jN Fs hF) E ?_ ?_ lam
    hlamP ?_ ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact mul_mem_envFp he ha
  · rintro _ ⟨a, ha, rfl⟩ g
    exact ⟨a * jointConjRep Fs g, mul_mem_envFp ha (AddSubgroup.subset_closure ⟨g, rfl⟩),
      by simp [mul_assoc]⟩
  · rintro _ ⟨a, ha, rfl⟩ x hx
    have hax := envFp_mem_of_isInv hPinv ha hx
    simp only [AddMonoidHom.coe_mulLeft, mul_apply_eq_comp]
    rw [hle _ (hPN _ hax)]
    exact hlamP _ hax
  · intro q hq h0
    -- every coordinate of `q` is a scalar
    have hqs : ∀ i, q i ∈ scalM (Fs i).form := by
      intro i
      by_contra hqs
      obtain ⟨φ, hφ1, hφq⟩ := exists_functional_of_notMem _ (hV i) hqs
      obtain ⟨c, hc, hc0⟩ := exists_trDef_ne_zero' hp (Fs i) (hV i)
      have hm : c • (1 : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) ∈ adjM0 (Fs i).form :=
        (hsc i).le ((mem_scalM_iff _ (hV i) (hn i)).2 ⟨c, hc, rfl⟩)
      obtain ⟨A, hA, hAX⟩ := exists_envFp_single Fs hJ i
        (isChainBlock_smulRight _ (hV i) (hn i) φ hφ1 hm)
      have h := h0 (e * A) ⟨A, hA, rfl⟩
      rw [mul_apply_eq_comp, hAX q hq, smulRightBlock_apply, hφq, OneMemClass.coe_one, one_smul,
        hle _ (single_mem_jN Fs i hm.1), hlam_single i c hc] at h
      exact hc0 h
    choose c hc hqc using fun i => (mem_scalM_iff _ (hV i) (hn i)).1 (hqs i)
    have hq' : q = fun j => c j • (1 : Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) :=
      funext hqc
    have h := h0 (e * 1) ⟨1, one_mem_envFp _, rfl⟩
    rw [mul_one, hle q hq, hlam] at h
    rw [hq']
    refine smul_one_mem_traceDen Fs c hc ?_
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq']
    simp only
    rw [hβc i (c i) (hc i)]
  · rintro _ ⟨A, hA, rfl⟩ h0
    simp only [AddMonoidHom.coe_mulLeft] at h0 ⊢
    refine hkill A hA fun X hX => ?_
    obtain ⟨c', a', ha', hA'⟩ := envFp_decomp Fs hJ hA
    -- `γ_j(Y) = β_j(c' Y + a'_j Y)` vanishes on `M_j`
    have hγ : ∀ j, ∀ Y ∈ adjM (Fs j).form, β j (c' • Y + a' j Y) = 0 := by
      intro j Y hY
      have hγk : ∀ d ∈ defField (Fs j).form,
          trDef (Fs j) (d * (β j (c' • Y + a' j Y) : (Fs j).K)) = 0 := by
        intro d hd
        have hdY : d • Y ∈ adjM (Fs j).form := smul_mem_adjM _ hd hY
        have h := h0 _ (single_mem_jN Fs j hdY)
        have hAq := envFp_mem_of_isInv (isInv_jN Fs hF) hA (single_mem_jN Fs j hdY)
        rw [mul_apply_eq_comp, hle _ hAq, hA' _ (single_mem_jN Fs j hdY)] at h
        have e2 : (c' • (Pi.single j (d • Y) : JW Fs) + fun i => a' i ((Pi.single j (d • Y) :
            JW Fs) i)) = Pi.single j (d • (c' • Y + a' j Y)) := by
          funext i
          by_cases hi : i = j
          · subst hi
            simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
            rw [(ha' i).1 d hd Y hY, smul_comm, ← smul_add]
          · simp [Pi.single_eq_of_ne hi]
        rwa [e2, hlam_single', functional_smul _ (β j) hd] at h
      exact Subtype.ext (trDef_nondeg' hp (Fs j) (hV j)
        ((mem_defSub _ _).1 (β j (c' • Y + a' j Y)).2) hγk)
    -- the common scalar `c'` vanishes
    have hc' : ∀ j, ∀ Y : Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K, c' • Y = 0 := by
      intro j Y
      have h1 := hγ j 1 (one_mem_adjM _ (hV j))
      rw [(ha' j).2.1 1 ((mem_scalM_iff _ (hV j) (hn j)).2 ⟨1, by
        rw [← mem_defSub]; exact one_mem _, (one_smul _ _).symm⟩), add_zero, map_zsmul,
        hβ j] at h1
      have h2 : (c' : (Fs j).K) = 0 := by
        have := congrArg (fun z : defSub (Fs j).form => (z : (Fs j).K)) h1
        simpa using this
      rw [← Int.cast_smul_eq_zsmul (Fs j).K, h2, zero_smul]
    have hAX := envFp_mem_of_isInv (isInv_jN Fs hF) hA hX
    rw [mul_apply_eq_comp]
    funext j
    rw [heZ _ hAX j, hA' X hX]
    simp only [Pi.add_apply, Pi.smul_apply, hc' j, zero_add, Pi.zero_apply]
    have hγ' := hγ j (X j) (hX j trivial)
    rw [hc' j, zero_add] at hγ'
    rw [hM0 j _ ((ha' j).2.2 _ (hX j trivial)), hγ']
    simp

end Index

end GroupIso.Classical.W4OddR
