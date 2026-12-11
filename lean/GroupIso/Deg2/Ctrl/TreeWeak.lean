import GroupIso.Deg2.Ctrl.TreeFull
import GroupIso.Deg2.Ctrl.ValidW

/-!
# `transport:tree-general` under the weaker separation hypothesis

`evaluation:weaker-exclusion`: "the recursion count uses only the dimension
and summand-stabilizer bounds; hence Proposition `transport:tree-general` also holds under this
weaker condition whenever its local algorithm has the stated guarantees."

The recursion is that of `F1Deg2.transport_tree_general_full` and `W4Eval.tree_general_eval`,
run with the root parameters `evalPar … true` (`RootPar.weak = true`): every call then carries
the weaker condition on the simple sections of its joint auxiliary image (`Alg.Pre.hered` with
`HeredGood true`), which is all that the steps propagate (`transport:hereditary`) and all that
the local step uses (`lem:joint-separation`, through `R4.quasisimple_sep_good`). The local step
is assumed on the calls of this run (`Alg.LocalOKW true`, `W3Eval.LocalOK2W true`).

* `hered_rootW`, `pre_rootW`, `spec_of_post_rootW`: the root call of an instance satisfying the
  weaker hypothesis (`EvalQTMTInst.ValidAnyW`) satisfies the invariants of a run of the weaker
  kind, and its answers are answers for the instance. The other root conditions are those of
  `W4Eval.pre_rootE`, which use only the catalogue conditions other than alternating-dominance
  (`EvalQTMTInst.ValidAnyW.toAny`).
* `transport_tree_general_weak` (**`transport:tree-general`** under the weaker hypothesis, `evaluation:weaker-exclusion`).
* `tree_general_eval_weak`: the same with at most two active factors per summand
  (`EvalQTMTInst.ValidW`, `LocalOK2W true`), as used for `transport:degree-two-evaluation`.
-/

namespace GroupIso.Deg2.F2SLP

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.Deg2.R1
  GroupIso.Deg2.W3Convert GroupIso.Deg2.W3Eval GroupIso.Deg2.W4Eval GroupIso.GroupIsoSec.ModAlg
  Turing.MultiTapeTM

variable {r kap cstab Cstar κ β C : ℕ} {I : EvalQTMTInst}

/-- **The joint auxiliary image at the root satisfies the weaker hypothesis** (`evaluation:weaker-exclusion`
with `transport:alternating-dominance-inherited-control`): it is a quotient of the joint image of the catalogue. -/
theorem hered_rootW (hI : I.ValidAnyW r κ β C) (hkap : 1 ≤ kap) (hr : 1 ≤ r) (hC : C ≤ Cstar) :
    ∀ ρ, (rootE r kap I).1.RepOK (decFp I.base.field.p) ρ →
      SecGood (HeredGood true I.base.field.p (I.base.field.p ^ (Cstar * I.base.dims.sum)))
        (auxImage (rootE r kap I) (evalPar r kap cstab Cstar I true) ρ).range := by
  intro ρ' hρ'
  obtain ⟨ρ0, hρ0, hconj⟩ := rep_rootE hI.toAny hkap hr hρ'
  have hcat := hI.catalogue ρ0 hρ0
  have hlay : I.s + I.cat.nR + I.cat.nL = I.base.dims.length := hcat.1
  have hW := hcat.2.2.2.2.2.2
  have hpr := hI.base.1
  refine SecGood.heredGood_mono (SecGood.of_ker_le _ _ ?_ hW).heredGood_true ?_
  · intro h hh0
    have hh := MonoidHom.mem_ker.1 hh0
    refine MonoidHom.mem_ker.2 ?_
    have hh' : ∀ j : Fin (I.cat.nR + I.cat.nL), ρ0 (I.s + j) h = 1 := by
      intro j
      have h2 := congrArg Units.val hh
      simp only [Units.val_one] at h2
      exact congrFun h2 j
    funext i
    show (if kindOf (rootE r kap I) (i : ℕ) = 1 then (ρ' i).toHomUnits else 1) h = 1
    split_ifs with hk
    · have hi : (i : ℕ) < I.base.dims.length := i.2
      rw [kindOf_rootE hi] at hk
      unfold kindE at hk
      split_ifs at hk with hsu
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hsu.1
      have hj' : j < I.cat.nR + I.cat.nL := by omega
      ext1
      erw [MonoidHom.coe_toHomUnits, Units.val_one, hconj]
      have := hh' ⟨j, hj'⟩
      simp only at this
      rw [← hj] at this
      erw [this, mul_one, biE_mul_bE hI.toAny]
      rfl
    · rfl
  · refine Nat.pow_le_pow_right hpr.pos (Nat.mul_le_mul hC ?_)
    rw [← List.sum_take_add_sum_drop I.base.dims I.s]; omega

/-- The size bounds at the root, for the root parameters of the weaker kind. -/
theorem sizeOK_rootW (cstab Cstar : ℕ) :
    SizeOK (rootE r kap I) (evalPar r kap cstab Cstar I true) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := sizeOK_rootE (r := r) (kap := kap) (I := I) cstab Cstar
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **The root call satisfies the invariants of a run of the weaker kind** (`transport:tree-general`, `evaluation:weaker-exclusion`). -/
theorem pre_rootW (hI : I.ValidAnyW r κ β C) (hkap : 1 ≤ kap) (hr : 1 ≤ r) (hcs : β + 2 ≤ cstab)
    (hC : C ≤ Cstar) : Pre (rootE r kap I) (evalPar r kap cstab Cstar I true) := by
  have hA := hI.toAny
  have hf0 := pre_root (cstab := 0) (Cstar := 0) hA.base hkap hr
  have had := invOK_adE (kap := kap) hA (rootPar r kap 0 0 I.base) rfl
  have hval := bcI_valid hf0 had
  refine ⟨hA.base.1, hA.base.2.1, rfl, rfl, hval, bookOK_rootE hA _ rfl,
    auxOK_rootE hA hkap hr _ rfl hcs rfl, dimBudget_rootE hkap,
    hered_rootW hI hkap hr hC, sizeOK_rootW cstab Cstar, ?_, rfl⟩
  show bnumC r (instE r kap I, bookE r kap I) = _
  rw [bnumC_eq]
  rfl

/-- **Answers for the root call are answers for the instance**, in a run of the weaker kind. -/
theorem spec_of_post_rootW (hI : I.ValidAnyW r κ β C) (hkap : 1 ≤ kap) (hr : 1 ≤ r)
    (hcs : β + 2 ≤ cstab) (hC : C ≤ Cstar) {out : TransOut}
    (h : Post (rootE r kap I) (evalPar r kap cstab Cstar I true) out) : I.base.SpecFp out := by
  have hA := hI.toAny
  intro ρ hρ ch hch
  have hf0 := pre_root (cstab := 0) (Cstar := 0) hA.base hkap hr
  have had := invOK_adE (kap := kap) hA (rootPar r kap 0 0 I.base) rfl
  have hpre := pre_rootW hI hkap hr hcs hC
  have htr := tr_eq_trans hpre (bcI_rep hf0 had hρ) (bcI_cocycle hf0 had hch)
  have htr' := bcI_trans (ρ := ρ) (ch := ch) hf0 had
  have h1 := h.1
  rw [htr] at h1
  have e : I.base.Trans (decFp I.base.field.p) ρ ch =
      (bcCall (rootCall r kap I.base) (adE I)).1.Trans (decFp I.base.field.p) (conjRepI had ρ)
        (fun h => (tInvM (rootPar r kap 0 0 I.base) (rootCall r kap I.base) (adE I)).mulVec
          (ch h)) := htr'.symm
  rw [e]
  exact h1

/-- The root parameters of the weaker kind satisfy the bounds of `frame_size`. -/
theorem bounds_evalPar_weak (hI : I.ValidAnyW r κ β C) (hkap : 1 ≤ kap) :
    (evalPar r kap cstab Cstar I true).Bounds := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    F1Deg2.bounds_evalPar_any (cstab := cstab) (Cstar := Cstar) hI.toAny hkap
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The root call has at most two active factors per summand (`W4Eval.activeLe2_rootE`). -/
theorem activeLe2_rootW (hI : I.ValidW r κ β C) : ActiveLe2 (rootE r kap I) :=
  activeLe2_rootE hI.toValid

end GroupIso.Deg2.F2SLP

namespace GroupIso.Deg2

open GroupIso.Deg2.Alg GroupIso.Deg2.W3Eval GroupIso.Deg2.W4Eval GroupIso.Deg2.F2SLP
  Turing.MultiTapeTM

/-- **`transport:tree-general` under the weaker separation hypothesis** (`evaluation:weaker-
exclusion`, `evaluation:weaker-exclusion`, for `transport:tree-general`). Fix `r ≥ 2` positions
and the catalogue constants `κ, β`. For every threshold constant `C` large enough, Algorithm
`rewrite:common-algorithm` with position set `[r]`, run on an instance of
`quadratic:evaluation-problem` with any `b_σ ≥ 0`, `a_σ + b_σ ≤ r`, whose controlled catalogue
satisfies the dimension and summand-stabilizer bounds but, in place of alternating-dominance, only
the weaker separation hypothesis (no simple section of the joint catalogue image is a selected
classical simple group of order above `p^{C d}`, `EvalQTMTInst.ValidAnyW`), has the following
property. Let the local step, on every prepared call of this run (whose joint auxiliary image
carries the weaker hypothesis, `RootPar.weak = true`), either compute the complete affine
transporter, or compute a positive-dimensional quotient transporter with its full stabilizer and
return exactly one remaining affine fibre, in polynomial time (`Alg.LocalOKW true`). Then the full
recursion computes the complete original transporter in polynomial time
(`p^{O(d)} poly(ℓ, log p)` through the unary budget `p^d`). -/
theorem transport_tree_general_weak (r κ β : ℕ) (hr : 2 ≤ r) :
    ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ Cstar cst kap cstab : ℕ, C ≤ Cstar ∧ ∀ b0 : ℕ, 3 * r ≤ b0 + 1 →
      ∀ loc : CallSt → Option (List ℕ × CallSt) × TransOut,
        LocalOKW true r b0 cst Cstar kap cstab loc →
          ∃ alg : EvalQTMTInst → TransOut,
            ComputableInPolyTime alg EvalQTMTInst.enc QTMTInst.encOut ∧
              ∀ I : EvalQTMTInst, I.ValidAnyW r κ β C → I.base.SpecFp (alg I) := by
  obtain ⟨flag, q1, f1, hfl_pt, hq1_pt, hf1_pt, hfl⟩ := step_flag_act r hr
  obtain ⟨C₁, hprepC⟩ := step_prepare_act r hr
  refine ⟨C₁, fun C hC => ?_⟩
  obtain ⟨a, cst, c₁, prep, hprep_pt, hprep⟩ := hprepC C hC
  refine ⟨C, cst, a + 1, max c₁ (β + 2), le_rfl, fun b0 hb0 loc hloc => ?_⟩
  obtain ⟨hloc_pt, hloc⟩ := hloc
  obtain ⟨split, q3, f3, hsp_pt, hq3_pt, hf3_pt, hsp⟩ := step_split_act r hr
  obtain ⟨sgA, hsgPT, hsgS⟩ := Cited.sims71_succinctGens
  obtain ⟨K, hK⟩ := frame_size r (a + 1)
  let root : EvalQTMTInst → CallSt := rootE r (a + 1)
  have hroot_pt : ComputableInPolyTime root EvalQTMTInst.enc encCallSt := rootE_pt r (a + 1)
  let sg : ℕ × List (List ℕ) → List ℕ := fun p => sgA ⟨p.1, p.2⟩
  have hmkSg : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp))
      (encPair encUnary encPermLs) PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hsg_pt : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary) :=
    hsgPT.comp hmkSg
  let A : Algs := ⟨flag, q1, f1, prep, split, q3, f3, loc, sg, b0⟩
  have hApt : AlgsPT A :=
    ⟨hfl_pt, hq1_pt, hf1_pt, hprep_pt, hsp_pt, hq3_pt, hf3_pt, hloc_pt, hsg_pt⟩
  let cap : EvalQTMTInst → ℕ := capE K
  let fuel : EvalQTMTInst → ℕ := fuelE r a root
  refine ⟨fun I => solve A (cap I) (fuel I) (root I), ?_, fun I hI => ?_⟩
  · -- polynomial time
    obtain ⟨hst, hres⟩ := steps_polyTime hApt
    have hcap : ComputableInPolyTime cap EvalQTMTInst.enc encUnary := capE_polyTime K
    have hfuel : ComputableInPolyTime fuel EvalQTMTInst.enc encUnary := fuelE_polyTime r a hroot_pt
    have hinit := rootFrameE_polyTime hroot_pt
    exact run_polyTime (fun _ => startF A) (fun _ => resumeF A) okFr okAns none
      (par := cap) (fuel := fuel) (init := fun I => (root I, none))
      hcap hfuel hinit hst hres okFr_polyTime okAns_polyTime
      (cap := cap) ((PolyBounded.self.add (.const 1)).pow K)
      (fun I fr h => by
        simp only [okFr, decide_eq_true_eq] at h
        unfold frameLen at h; exact h)
      (fun I out h => by
        simp only [okAns, decide_eq_true_eq] at h
        unfold ansLen at h; exact h)
  · -- correctness, with the trivial invariant, in the run of the weaker kind
    have hr1 : 1 ≤ r := by omega
    have hkap : 1 ≤ a + 1 := by omega
    set R := evalPar r (a + 1) (max c₁ (β + 2)) C I true
    have hR : R.r = r := rfl
    have hRk : R.kap = a + 1 := rfl
    have hRc : R.cstab = max c₁ (β + 2) := rfl
    have hRs : R.Cstar = C := rfl
    have hB : R.Bounds := bounds_evalPar_weak hI hkap
    have hpre : Pre (root I) R := pre_rootW hI hkap hr1 (le_max_right _ _) le_rfl
    obtain ⟨hKc, hKa, hKk⟩ := hK R hR hRk hB
    have hok : AlgsOKI R A cst (fun _ => True) a :=
      { flag := fun f hf _ hm => (hfl R hR hB f hf hm).1
        flag_inv := fun f hf _ hm =>
          ⟨fun _ _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩, fun _ => trivial⟩
        prep := fun f hf _ hirr hm =>
          ⟨(hprep R hR hRs le_rfl (le_max_left _ _) hB f hf hirr hm).1, trivial⟩
        split := fun f hf _ hb hm => (hsp R hR hB f hf (hR ▸ hb) hm).1
        split_inv := fun f hf _ hb hm _ _ => ⟨trivial, fun _ _ _ => trivial⟩
        loc := fun f hf _ hp hb hm =>
          ⟨hloc R hR hRk hRc hRs rfl hB f hf hp hb hm, fun _ _ _ => trivial⟩
        sg := fun m gs h => hsgS ⟨m, gs⟩ h
        b0 := hR ▸ hb0
        r_pos := hR ▸ hr1
        m_le := hB.m_le }
    have hcapI : cap I = (R.L + 1) ^ K := rfl
    have hsz : SizeHyp R (cap I) :=
      { call := fun f hf => by
          have := hKc f hf; unfold frameLen; rw [hcapI]; exact this
        ans := fun out h => by
          have := hKa out h; unfold ansLen; rw [hcapI]; exact this
        cont := fun f tag j ph acc hf ht hj hph hacc => by
          have := hKk f tag j ph acc hf ht hj hph hacc
          unfold frameLen; rw [hcapI]; exact this }
    have hw := wt_le_of_pre hpre hB a
    have hfuel : wt R (eOf a (root I)) (mOf (root I)) + 1 ≤ fuel I := by
      show _ ≤ fuelF r a ((EvalQTMTInst.enc I).length, (cNOf (root I)).length)
      exact Nat.add_le_add_right hw 1
    exact spec_of_post_rootW hI hkap hr1 (le_max_right _ _) le_rfl
      (solve_correct_inv hok hsz le_rfl hpre trivial hfuel)

/-- **`transport:tree-general` for the evaluation problem under the weaker separation
hypothesis** (`transport:degree-two-evaluation` with `evaluation:weaker-exclusion`): as `W3Eval.tree_general_eval`, for
instances with at most two active factors per summand whose catalogue satisfies only the weaker
hypothesis (`EvalQTMTInst.ValidW`), and a local step meeting `LocalOK2W true` (the calls of the
run of the weaker kind with at most two active factors per summand). The recursion carries the
invariant `ActiveLe2` (`transport:degree-two-evaluation`) as in `W4Eval.tree_general_eval`. -/
theorem tree_general_eval_weak (r κ β : ℕ) (hr : 2 ≤ r) :
    ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ Cstar cst kap cstab : ℕ, C ≤ Cstar ∧ ∀ b0 : ℕ, 3 * r ≤ b0 + 1 →
      ∀ loc : CallSt → Option (List ℕ × CallSt) × TransOut,
        LocalOK2W true r b0 cst Cstar kap cstab loc →
          ∃ alg : EvalQTMTInst → TransOut,
            ComputableInPolyTime alg EvalQTMTInst.enc QTMTInst.encOut ∧
              ∀ I : EvalQTMTInst, I.ValidW r κ β C → I.base.SpecFp (alg I) := by
  obtain ⟨flag, q1, f1, hfl_pt, hq1_pt, hf1_pt, hfl⟩ := step_flag_act r hr
  obtain ⟨C₁, hprepC⟩ := step_prepare_act r hr
  refine ⟨C₁, fun C hC => ?_⟩
  obtain ⟨a, cst, c₁, prep, hprep_pt, hprep⟩ := hprepC C hC
  refine ⟨C, cst, a + 1, max c₁ (β + 2), le_rfl, fun b0 hb0 loc hloc => ?_⟩
  obtain ⟨hloc_pt, hloc⟩ := hloc
  obtain ⟨split, q3, f3, hsp_pt, hq3_pt, hf3_pt, hsp⟩ := step_split_act r hr
  obtain ⟨sgA, hsgPT, hsgS⟩ := Cited.sims71_succinctGens
  obtain ⟨K, hK⟩ := frame_size r (a + 1)
  let root : EvalQTMTInst → CallSt := rootE r (a + 1)
  have hroot_pt : ComputableInPolyTime root EvalQTMTInst.enc encCallSt := rootE_pt r (a + 1)
  let sg : ℕ × List (List ℕ) → List ℕ := fun p => sgA ⟨p.1, p.2⟩
  have hmkSg : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp))
      (encPair encUnary encPermLs) PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hsg_pt : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary) :=
    hsgPT.comp hmkSg
  let A : Algs := ⟨flag, q1, f1, prep, split, q3, f3, loc, sg, b0⟩
  have hApt : AlgsPT A :=
    ⟨hfl_pt, hq1_pt, hf1_pt, hprep_pt, hsp_pt, hq3_pt, hf3_pt, hloc_pt, hsg_pt⟩
  let cap : EvalQTMTInst → ℕ := capE K
  let fuel : EvalQTMTInst → ℕ := fuelE r a root
  refine ⟨fun I => solve A (cap I) (fuel I) (root I), ?_, fun I hI => ?_⟩
  · -- polynomial time
    obtain ⟨hst, hres⟩ := steps_polyTime hApt
    have hcap : ComputableInPolyTime cap EvalQTMTInst.enc encUnary := capE_polyTime K
    have hfuel : ComputableInPolyTime fuel EvalQTMTInst.enc encUnary := fuelE_polyTime r a hroot_pt
    have hinit := rootFrameE_polyTime hroot_pt
    exact run_polyTime (fun _ => startF A) (fun _ => resumeF A) okFr okAns none
      (par := cap) (fuel := fuel) (init := fun I => (root I, none))
      hcap hfuel hinit hst hres okFr_polyTime okAns_polyTime
      (cap := cap) ((PolyBounded.self.add (.const 1)).pow K)
      (fun I fr h => by
        simp only [okFr, decide_eq_true_eq] at h
        unfold frameLen at h; exact h)
      (fun I out h => by
        simp only [okAns, decide_eq_true_eq] at h
        unfold ansLen at h; exact h)
  · -- correctness, with the invariant `ActiveLe2`, in the run of the weaker kind
    have hr1 : 1 ≤ r := by omega
    have hkap : 1 ≤ a + 1 := by omega
    have hIA := hI.toAnyW
    set R := evalPar r (a + 1) (max c₁ (β + 2)) C I true
    have hR : R.r = r := rfl
    have hRk : R.kap = a + 1 := rfl
    have hRc : R.cstab = max c₁ (β + 2) := rfl
    have hRs : R.Cstar = C := rfl
    have hB : R.Bounds := bounds_evalPar_weak hIA hkap
    have hpre : Pre (root I) R := pre_rootW hIA hkap hr1 (le_max_right _ _) le_rfl
    have hact : ActiveLe2 (root I) := activeLe2_rootW hI
    obtain ⟨hKc, hKa, hKk⟩ := hK R hR hRk hB
    have hok : AlgsOKI R A cst ActiveLe2 a :=
      { flag := fun f hf _ hm => (hfl R hR hB f hf hm).1
        flag_inv := fun f hf hi hm => (hfl R hR hB f hf hm).2 hi
        prep := fun f hf hi hirr hm => by
          have h := hprep R hR hRs le_rfl (le_max_left _ _) hB f hf hirr hm
          exact ⟨h.1, h.2 hi⟩
        split := fun f hf _ hb hm => (hsp R hR hB f hf (hR ▸ hb) hm).1
        split_inv := fun f hf hi hb hm => (hsp R hR hB f hf (hR ▸ hb) hm).2 hi
        loc := fun f hf hi hp hb hm => hloc R hR hRk hRc hRs rfl hB f hf hp hb hm hi
        sg := fun m gs h => hsgS ⟨m, gs⟩ h
        b0 := hR ▸ hb0
        r_pos := hR ▸ hr1
        m_le := hB.m_le }
    have hcapI : cap I = (R.L + 1) ^ K := rfl
    have hsz : SizeHyp R (cap I) :=
      { call := fun f hf => by
          have := hKc f hf; unfold frameLen; rw [hcapI]; exact this
        ans := fun out h => by
          have := hKa out h; unfold ansLen; rw [hcapI]; exact this
        cont := fun f tag j ph acc hf ht hj hph hacc => by
          have := hKk f tag j ph acc hf ht hj hph hacc
          unfold frameLen; rw [hcapI]; exact this }
    have hw := wt_le_of_pre hpre hB a
    have hfuel : wt R (eOf a (root I)) (mOf (root I)) + 1 ≤ fuel I := by
      show _ ≤ fuelF r a ((EvalQTMTInst.enc I).length, (cNOf (root I)).length)
      exact Nat.add_le_add_right hw 1
    exact spec_of_post_rootW hIA hkap hr1 (le_max_right _ _) le_rfl
      (solve_correct_inv hok hsz le_rfl hpre hact hfuel)

end GroupIso.Deg2
