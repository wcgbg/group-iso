import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GCall
import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GCov
import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GVal
import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.Cands

/-!
# The mixed general-linear pattern: the candidate actions on the marks of `V_i`

The injective case of `tensor:g7-field-value-exits` (proof of `tensor:g7-field-value-exits`) in the
mixed general-linear pattern of `tensor:affine-reduction`, with the marks
`(x, φ)` of `tensor:mixed-general-linear-pattern`, for an orientation `i` with `B_i ≠ 0` at which some mark of the
source has no scalar (`W18Paired.inOmP = false`) and the exit of the marks with a scalar does not
apply (`W18Paired.kerB = false`). This is `TTI2/Deep/W20PNoFail/Cands.lean` for these marks.

* `gl_cands`: from the compatible field-value maps of `W21PGL.fsG_spec`, the candidate actions
  `W18Bal.candsI` contain the action on the marks of `V_i` of every solution. The marks with a
  scalar are the kernel of the field-value map modulo `𝕂` (`W21PGL.lam_of_good2`,
  `W21PGL.good2_of_lam`, with the admissible marks of `W21PGL.gl_marks_of`), so the span of the
  marks with a scalar is zero: the maps `λ_x`, `λ_y` are injective modulo `𝕂`; every solution
  satisfies `λ_y ∘ h = ε(β') λ_x^{p^e}` modulo `𝕂` (`W21PGL.psys_cov`), and `W18Bal.candsG_spec`
  concludes.

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix Module Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt pOf tr)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL tCall zeroC lcC1)
open GroupIso.W12Cubic (Dh)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Jz (commSub)
open GroupIso.W16Pair (pairB)
open GroupIso.W16T3b (lamM)
open GroupIso.W17Bal (needT slcN act)
open GroupIso.W18Paired (inOmP kerB jSl nZ zSet2 zD Good2 Om2)
open QTMTInst (encFMat encFVec)

/-- **The candidate actions in the mixed general-linear pattern** (`tensor:g7-field-value-exits` with
`tensor:mixed-general-linear-pattern` and `tensor:affine-reduction`): for every `C ≥ lcC1` and every orientation `i < 3` there is a
polynomial-time list `cands` of candidate actions such that, at the comparison `g = tCall C f` of a
call on which Step G7 runs, after the direct tests, if `B_i ≠ 0`, exactly one of the two other
pairs is paired, neither the source nor the target has a failing triple of the marks `(x, φ)` of
the shape of the orientation (`W21PGL.tupPG`), some mark of `V_i` has no scalar for the source
(`inOmP = false`) and `kerB = false` at `i`, then the action `ξ ↦ ρ_i(h)^{-T} ξ` on the marks of
`V_i` of every solution `h` is listed. -/
theorem gl_cands : ∀ C ≥ lcC1, ∀ i < 3, ∃ cands : CallSt → List (List FVec),
    ComputableInPolyTime cands encCallSt (encList (encList encFVec)) ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      pairB C (tCall C f).1 i = true →
      pairB C (tCall C f).1 (othJ i) ≠ pairB C (tCall C f).1 (othL i) →
      tupPG C (tCall C f).1 i (oG C (tCall C f).1 i) (tCall C f).1.x = false →
      tupPG C (tCall C f).1 i (oG C (tCall C f).1 i) (tCall C f).1.y = false →
      inOmP C (tCall C f).1 i (tCall C f).1.x = false → kerB C (tCall C f).1 i = false →
      ∀ (_ : Fact (pOf (tCall C f)).Prime)
        (ρ : (i : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d i))
          (Fin ((tCall C f).1.d i)) (ZMod (pOf (tCall C f)))),
        (tCall C f).1.RepOK (decFp (pOf (tCall C f))) ρ →
        ∀ σ ∈ tr (tCall C f) (tCall C f).1.m, ∀ h : (tCall C f).1.H, h.1 = σ →
          ∃ c ∈ cands (tCall C f), ∀ t : Fin ((tCall C f).1.d i),
            (ρ i h)⁻¹ᵀ *ᵥ Pi.single t 1 =
              decVec (decFp (pOf (tCall C f))) ((tCall C f).1.d i) (c.getD t []) := by
  intro C hC1 i hi
  set fs := fsG C i with hfsdef
  have hfp := fsG_polyTime hC1 i
  refine ⟨GroupIso.W18Bal.candsI fs i, ?_, fun R f hf hpi hGL htx hty hin hk _ ρ hρ σ0 hσ0
    h0 hh0 => ?_⟩
  · -- polynomial time
    have hq : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
    have hpp := GroupIso.W9Deep.qp_polyTime.comp hq
    have hL : ComputableInPolyTime (fun g : CallSt => (fs g).1) encCallSt encUnary :=
      (fst _ _).comp hfp
    have hes : ComputableInPolyTime (fun g : CallSt => (fs g).2.1) encCallSt (encList encFMat) :=
      (fst _ _).comp ((snd _ _).comp hfp)
    have hlx : ComputableInPolyTime (fun g : CallSt => (fs g).2.2.1) encCallSt
        (encList encFMat) := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hfp))
    have hly : ComputableInPolyTime (fun g : CallSt => (fs g).2.2.2) encCallSt
        (encList encFMat) := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hfp))
    have hd := (GroupIso.W9Deep.qdk_polyTime i).comp hq
    exact GroupIso.W18Bal.candsG_polyTime.comp (g := fun g : CallSt => (g.1.field.p, (fs g).1,
      g.1.d i, (fs g).2.1, (fs g).2.2.1, (fs g).2.2.2)) (hpp.prod (hL.prod (hd.prod (hes.prod
        (hlx.prod hly)))))
  -- the setting at the orientation `i`
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have hirr : ∀ k < 3, IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  have hS := GroupIso.W17Bal.setting_g hg hC1 hρ hirr (GroupIso.W17Bal.irrOn_g hC1 hf hρ) hpi
  have hJl := GroupIso.W18Paired.jSl_inv hg hC1 hρ hi hirr (othL i) (GroupIso.W16Jz.othL_lt' i)
  have hJj := GroupIso.W18Paired.jSl_inv hg hC1 hρ hi hirr (othJ i) (GroupIso.W16Jz.othJ_lt' i)
  obtain ⟨hmk, hUv⟩ := gl_marks_of hg hC1 hρ hirr (GroupIso.W17Bal.irrOn_g hC1 hf hρ) hi hpi hGL
  -- the numerical facts
  obtain ⟨a', hda, ha68, -⟩ := GroupIso.W19NatSmall.dj_big hC1 hf hρ (GroupIso.W16Jz.othJ_lt' i)
  have hfK := GroupIso.W17Bal.fK_eq hg hC1 hρ hirr (i := i)
  set fk := finrank (ZMod (tCall C f).1.field.p) (commSub (Dh C (tCall C f) ρ) (ρ (othJ i)))
    with hfk
  have hdpos : 0 < (tCall C f).1.d (othJ i) := GroupIso.W19NatSmall.pos_a hS
  have hfpos : 0 < fk := by
    rcases Nat.eq_zero_or_pos fk with h0 | h0
    · exfalso
      have : (tCall C f).1.d (othJ i) = 0 := by rw [hda, h0, zero_mul]
      omega
    · exact h0
  have hneed : needT C (tCall C f).1 i = fk * (a' - a' / 32) := by
    rw [GroupIso.W17Bal.needT, hfK, hda, Nat.mul_div_cancel_left _ hfpos]
  have hnum : ∀ v, AdmG (oG C (tCall C f).1 i) (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
      (jSl C (tCall C f) i (othJ i)) (nZ C (tCall C f) i) v →
      (tCall C f).1.d (othJ i) < 2 * needT C (tCall C f).1 i ∧
      (tCall C f).1.d (othJ i) + 3 * finrank (ZMod (tCall C f).1.field.p)
        (UvG (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i)) v) ≤ 3 * needT C (tCall C f).1 i ∧
      3 * (((tCall C f).1.d (othJ i) - needT C (tCall C f).1 i) +
        5 * finrank (ZMod (tCall C f).1.field.p)
        (UvG (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i)) v)) < (tCall C f).1.d (othJ i) := by
    intro v hv
    have := GroupIso.W20PNoFail.numF hfpos ha68 (hUv v hv)
    rw [← hda, ← hneed] at this
    exact this
  have hc2 : (tCall C f).1.d (othJ i) < 2 * needT C (tCall C f).1 i := (hnum 0 (admG_zero hS)).1
  -- the field-value maps
  obtain ⟨K, hK, ε, hes1, hes2, sysx, sysy⟩ := fsG_spec hC1 hi hf hpi hGL htx hty hρ
  -- the solution: `ρ_h x + c(h) = y` with `c(h) ∈ J(Z)`
  obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
  obtain ⟨h', hh', hT⟩ := (GroupIso.W15Alt.mem_tr_iff hg hρ hch σ0).1 hσ0
  have hhh : h0 = h' := Subtype.ext (hh0.trans hh'.symm)
  have hJ := GroupIso.W18Paired.inJ2_of_jSpan hg hC1 hρ hirr hi (hf.input.2 ρ hρ ch hch h')
  set Tx := slcN (tCall C f).1.d i
    (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D (tCall C f).1.x) with hTx
  set Ty := slcN (tCall C f).1.d i
    (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D (tCall C f).1.y) with hTy
  have hTy' : Ty = act (ρ i) (ρ (othJ i)) (ρ (othL i)) h' Tx + slcN (tCall C f).1.d i (ch h') := by
    rw [hTy, ← hT, GroupIso.W17Bal.slcN_add, GroupIso.W17Bal.slcN_L hg.shape hi ρ h']
  have sysy' := sysy
  rw [hTy'] at sysy'
  obtain ⟨β', e, he, hcov⟩ := psys_cov hS hJl hJj hc2 h' hJ hK sysx sysy'
  -- the span of the marks with a scalar of the source is zero
  simp only [kerB, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
    decide_eq_false_iff_not] at hk
  have hk' : GroupIso.W18Paired.zD C (tCall C f).1 i (tCall C f).1.x =
      GroupIso.W18Paired.zD C (tCall C f).1 i (tCall C f).1.y ∧
      (¬ 0 < GroupIso.W18Paired.zD C (tCall C f).1 i (tCall C f).1.x ∨
        ¬ GroupIso.W18Paired.zD C (tCall C f).1 i (tCall C f).1.x < (tCall C f).1.d i) := by
    rcases hk with h | ⟨h1, h2⟩
    · rw [hpi] at h; exact absurd h (by decide)
    · exact ⟨by simpa using h1, h2⟩
  have hzD := GroupIso.W18Paired.zD_eq hg hC1 hρ hi hirr hS
  -- the kernel of `λ_x` modulo `ε(𝕂)`
  let Sx : Submodule (ZMod (tCall C f).1.field.p)
      (Fin ((tCall C f).1.d i) → ZMod (tCall C f).1.field.p) :=
    { carrier := {ξ | ∃ c : commSub (Dh C (tCall C f) ρ) (ρ (othJ i)),
        lamM (tCall C f).1.field.p (fs (tCall C f)).1 ((tCall C f).1.d i) (fs (tCall C f)).2.2.1 ξ =
          ((ε c : K) : Matrix (Fin (fs (tCall C f)).1) (Fin (fs (tCall C f)).1)
            (ZMod (tCall C f).1.field.p))}
      add_mem' := fun {u v} ⟨c, hc⟩ ⟨c', hc'⟩ => ⟨c + c', by
        rw [GroupIso.W16T3b.lamM_add, hc, hc', RingHom.map_add, Subalgebra.coe_add]⟩
      zero_mem' := ⟨0, by simp [lamM]⟩
      smul_mem' := fun r v ⟨c, hc⟩ => ⟨r • c, by
        rw [GroupIso.W16T3b.lamM_smul, hc, GroupIso.W18Bal.ringHom_smul, Subalgebra.coe_smul]⟩ }
  have hzx : GroupIso.W18Paired.zD C (tCall C f).1 i (tCall C f).1.x = 0 := by
    by_contra hne
    have hge : (tCall C f).1.d i ≤ GroupIso.W18Paired.zD C (tCall C f).1 i (tCall C f).1.x := by
      rcases hk'.2 with h | h
      · exact absurd (Nat.pos_of_ne_zero hne) h
      · omega
    rw [hzD] at hge
    have htop : Submodule.span (ZMod (tCall C f).1.field.p)
        (zSet2 (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
          (jSl C (tCall C f) i (othJ i)) (nZ C (tCall C f) i) Tx) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      rw [finrank_fin_fun]
      exact hge
    have hle : Submodule.span (ZMod (tCall C f).1.field.p)
        (zSet2 (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
          (jSl C (tCall C f) i (othJ i)) (nZ C (tCall C f) i) Tx) ≤ Sx := by
      refine Submodule.span_le.2 ?_
      rintro ξ ⟨c, hc, hgood⟩
      by_cases h0 : ξ = 0
      · rw [h0]; exact Sx.zero_mem
      · obtain ⟨η, hadm⟩ := hmk ξ h0
        exact ⟨⟨c, hc⟩, lam_of_good2 hS hK sysx hadm hc hgood (hnum _ hadm).2.1⟩
    rw [htop] at hle
    have hOm : Tx ∈ Om2 (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
        (jSl C (tCall C f) i (othJ i)) (nZ C (tCall C f) i) := by
      intro ξ
      by_cases h0 : ξ = 0
      · refine ⟨0, (commSub _ _).zero_mem, ?_⟩
        rw [h0]
        unfold Good2
        rw [Matrix.zero_mul, sub_zero, GroupIso.W18Paired.defect_zero_mark]
        omega
      · obtain ⟨c, hc⟩ := hle (Submodule.mem_top (x := ξ))
        obtain ⟨η, hadm⟩ := hmk ξ h0
        exact ⟨c, c.2, good2_of_lam hS sysx hadm c.2 hc (hnum _ hadm).2.2⟩
    have := (GroupIso.W18Paired.inOmP_iff hg hi hC1 hρ hirr hS (tCall C f).1.x).2 hOm
    rw [hin] at this
    exact absurd this (by decide)
  -- injectivity of `λ_y` modulo `ε(𝕂)`
  have hinj : ∀ (u : Fin ((tCall C f).1.d i) → ZMod (tCall C f).1.field.p)
      (c : commSub (Dh C (tCall C f) ρ) (ρ (othJ i))),
      lamM (tCall C f).1.field.p (fs (tCall C f)).1 ((tCall C f).1.d i) (fs (tCall C f)).2.2.2 u =
        ((ε c : K) : Matrix (Fin (fs (tCall C f)).1) (Fin (fs (tCall C f)).1)
          (ZMod (tCall C f).1.field.p)) → u = 0 := by
    intro u c he'
    by_contra hu
    obtain ⟨η, hadm⟩ := hmk u hu
    have hgood := good2_of_lam hS sysy hadm c.2 he' (hnum _ hadm).2.2
    have hmem : u ∈ Submodule.span (ZMod (tCall C f).1.field.p)
        (zSet2 (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
          (jSl C (tCall C f) i (othJ i)) (nZ C (tCall C f) i) Ty) :=
      Submodule.subset_span ⟨c, c.2, hgood⟩
    have hy0 := hzD (tCall C f).1.y
    rw [← hk'.1, hzx] at hy0
    have hbot := Submodule.finrank_eq_zero.1 hy0.symm
    rw [hbot, Submodule.mem_bot] at hmem
    exact hu hmem
  -- the candidates
  have hinvT : ∀ w : Fin ((tCall C f).1.d i) → ZMod (tCall C f).1.field.p,
      (ρ i h')ᵀ *ᵥ ((ρ i h'⁻¹)ᵀ *ᵥ w) = w := fun w => by
    have := GroupIso.W17Bal.mark_surj (ρ i) h'⁻¹ w
    simpa only [inv_inv] using this
  obtain ⟨c, hcm, hcv⟩ := GroupIso.W18Bal.candsG_spec hes1 hes2 hinj
    (fun t => (ρ i h'⁻¹)ᵀ *ᵥ Pi.single t 1) β' he (fun t => by
      have hw0 : (ρ i h'⁻¹)ᵀ *ᵥ Pi.single t (1 : ZMod (tCall C f).1.field.p) ≠ 0 := by
        intro h0
        have := hinvT (Pi.single t 1)
        rw [h0, Matrix.mulVec_zero] at this
        have := congrFun this t
        simp at this
      obtain ⟨η, hadm⟩ := hmk _ hw0
      obtain ⟨s, hs⟩ := hcov (_, η) hadm
      refine ⟨s, ?_⟩
      rw [hs, hinvT, GroupIso.W16T3b.lamM_single])
  refine ⟨c, hcm, fun t => ?_⟩
  rw [hcv t, hhh, Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one] :
    ρ i h'⁻¹ * ρ i h' = 1)]

end GroupIso.W21PGL
