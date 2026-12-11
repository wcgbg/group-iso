import GroupIso.Deg2.Alg.Root
import GroupIso.Deg2.Alg.Size
import GroupIso.MTC.Alg.Deg1PolyTime
import GroupIso.Deg2.Alg2.Steps
import GroupIso.Deg2.R4.TerminalLarge
import GroupIso.Deg2.R2.Steps

/-!
# The recursive transporter: assembly

`thm:deg2` (proof of `thm:deg2`) and the conditional interface of `transport:tree`
(`transport:conditional-interface-later-sections`, the template `transport:tree-general` of `transport:tree-general` for a fixed number of
positions).

* `recursion_template`: for every `r ≥ 2`, `rewrite:common-algorithm` with `r` positions, run on
  the input as root call, solves every valid instance of degree at most `r` in polynomial time,
  given any polynomial-time local step that is correct on prepared calls with `b ≤ b_0`
  (`LocalOK`). Its steps are the named sub-steps `step_flag`, `step_prepare` and `step_split`
  (`Deg2/Alg2/Steps.lean`, `Deg2/R2/Steps.lean`); the recursion, the combination of coset
  answers, the sizes (`frame_size`) and the running time are proved.
* `thm_deg2_alg`: `thm:deg2`, from `recursion_template` with `r = 2`, a threshold constant `C_*`
  large enough for both `recursion_template` and `W3R4.quadratic_terminal_large` (`matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`: `C_*` is chosen sufficiently large), and the local step
  `W3R4.quadratic_terminal_large` (`transport:quadratic-terminal` for such `C_*`).
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

/-! ### Polynomial time of the root call and of the fuel -/

/-- The root call computed from the tuple form of the input. -/
def rootCallT (r kap : ℕ) (t : QTMTInst.Tuple) : CallSt :=
  (QTMTInst.equivTuple.symm (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
      t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2 ^ (r * kap)),
    (List.replicate t.2.2.2.1.length 0, List.replicate t.2.2.2.1.length [],
      List.replicate t.2.2.2.1.length 0, t.2.2.2.2.2.1.map fun c => List.range c.length,
      if t.2.2.2.2.2.1.isEmpty then 0 else r, MTC.Alg.sumL t.2.2.2.1))

theorem rootCallT_eq (r kap : ℕ) (I : QTMTInst) :
    rootCallT r kap (QTMTInst.equivTuple I) = rootCall r kap I := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  simp [rootCallT, rootCall, rootBook, withBudget, QTMTInst.equivTuple, Function.comp_def,
    MTC.Alg.sumL_eq]

theorem qtmtOfTuple_polyTime' :
    ComputableInPolyTime QTMTInst.equivTuple.symm encQT QTMTInst.enc :=
  ComputableInPolyTime.of_eq fun t => by
    simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem rootCall_polyTime (r kap : ℕ) :
    ComputableInPolyTime (rootCall r kap) QTMTInst.enc encCallSt := by
  have h1 := qtmtOfTuple_polyTime'
  have h2 : ComputableInPolyTime (rootCallT r kap) encQT encCallSt := by
    have := MTC.Alg.sumL_polyTime
    unfold rootCallT
    polytime
  have e : rootCall r kap = rootCallT r kap ∘ QTMTInst.equivTuple :=
    funext fun I => (rootCallT_eq r kap I).symm
  rw [e]
  exact h2.comp tuple_polyTime

theorem rootFrame_polyTime (r kap : ℕ) :
    ComputableInPolyTime (fun I => ((rootCall r kap I, none) : Frame)) QTMTInst.enc encFrame := by
  have := rootCall_polyTime r kap
  polytime

theorem cap_polyTime (K : ℕ) :
    ComputableInPolyTime (fun I => ((QTMTInst.enc I).length + 1) ^ K) QTMTInst.enc encUnary := by
  have := encLen_polyTime QTMTInst.enc
  polytime

theorem fuelOf_polyTime (r lam : ℕ) :
    ComputableInPolyTime (fuelOf (r := r) lam) QTMTInst.enc encUnary := by
  have h1 := tuple_polyTime
  have h2 : ComputableInPolyTime (fun t : QTMTInst.Tuple =>
      4 * (t.1.1 + 1) ^ (12 * r * r) * (t.2.2.2.2.2.2.2.2.2.2.2 + 1) ^ (12 * r * lam) *
        (2 * t.2.2.2.2.2.2.2.1.length + 1) + 1) encQT encUnary := by
    polytime
  exact h2.comp h1

/-! ### The template -/

/-- **`transport:tree` / `transport:tree-general` with `r` positions** (`transport:conditional-interface-later-sections`, `sec:deg2`, `transport:tree-general`; proof of `thm:deg2`). Algorithm `rewrite:common-algorithm`, run on
the input as root call with the steps `step_flag`, `step_prepare` (for a threshold
`T_cl = p^{C_* d}` with `C_*` large enough) and `step_split`, computes the complete transporter of
every valid instance of degree at most `r` in polynomial time, given any local step for prepared
calls with `b ≤ b_0` that completes the answer or leaves one smaller fibre (`LocalOK`). The
constants `c` (index of the classical subgroup), `κ` and `c₁` (dimension budget and stabilizer
images of auxiliary summands) are those of `step_prepare`. -/
theorem recursion_template (r : ℕ) (hr : 2 ≤ r) :
    ∃ C₁ : ℕ, ∀ Cstar ≥ C₁, ∃ cst kap cstab : ℕ, ∀ b0 : ℕ, 3 * r ≤ b0 + 1 →
      ∀ loc : CallSt → Option (List ℕ × CallSt) × TransOut,
        LocalOK r b0 cst Cstar kap cstab loc →
          ∃ alg : QTMTInst → TransOut, ComputableInPolyTime alg QTMTInst.enc QTMTInst.encOut ∧
            ∀ I : QTMTInst, I.ValidFp r → I.SpecFp (alg I) := by
  obtain ⟨flag, q1, f1, hfl_pt, hq1_pt, hf1_pt, hfl⟩ := step_flag r hr
  obtain ⟨C₁, hprepC⟩ := step_prepare r hr
  refine ⟨C₁, fun Cstar hC => ?_⟩
  obtain ⟨a, cst, c₁, prep, hprep_pt, hprep⟩ := hprepC Cstar hC
  refine ⟨cst, a + 1, c₁, fun b0 hb0 loc hloc => ?_⟩
  obtain ⟨hloc_pt, hloc⟩ := hloc
  obtain ⟨split, q3, f3, hsp_pt, hq3_pt, hf3_pt, hsp⟩ := step_split r hr
  obtain ⟨sgA, hsgPT, hsgS⟩ := Cited.sims71_succinctGens
  obtain ⟨K, hK⟩ := frame_size r (a + 1)
  let sg : ℕ × List (List ℕ) → List ℕ := fun p => sgA ⟨p.1, p.2⟩
  have hmkSg : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp))
      (encPair encUnary encPermLs) PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hsg_pt : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary) :=
    hsgPT.comp hmkSg
  let A : Algs := ⟨flag, q1, f1, prep, split, q3, f3, loc, sg, b0⟩
  have hApt : AlgsPT A :=
    ⟨hfl_pt, hq1_pt, hf1_pt, hprep_pt, hsp_pt, hq3_pt, hf3_pt, hloc_pt, hsg_pt⟩
  let cap : QTMTInst → ℕ := fun I => ((QTMTInst.enc I).length + 1) ^ K
  refine ⟨fun I => solve A (cap I) (fuelOf (r := r) a I) (rootCall r (a + 1) I), ?_,
    fun I hI => ?_⟩
  · -- polynomial time
    obtain ⟨hst, hres⟩ := steps_polyTime hApt
    have hcap : ComputableInPolyTime cap QTMTInst.enc encUnary := cap_polyTime K
    have hinit := rootFrame_polyTime r (a + 1)
    exact run_polyTime (fun _ => startF A) (fun _ => resumeF A) okFr okAns none
      (par := cap) (fuel := fuelOf (r := r) a) (init := fun I => (rootCall r (a + 1) I, none))
      hcap (fuelOf_polyTime r a) hinit hst hres okFr_polyTime okAns_polyTime
      (cap := cap) ((PolyBounded.self.add (.const 1)).pow K)
      (fun I fr h => by
        simp only [okFr, decide_eq_true_eq] at h
        unfold frameLen at h; exact h)
      (fun I out h => by
        simp only [okAns, decide_eq_true_eq] at h
        unfold ansLen at h; exact h)
  · -- correctness
    have hr1 : 1 ≤ r := by omega
    have hkap : 1 ≤ a + 1 := by omega
    set R := rootPar r (a + 1) c₁ Cstar I
    have hR : R.r = r := rfl
    have hRk : R.kap = a + 1 := rfl
    have hRc : R.cstab = c₁ := rfl
    have hRs : R.Cstar = Cstar := rfl
    have hB : R.Bounds := bounds_root hI hkap
    obtain ⟨hKc, hKa, hKk⟩ := hK R hR hRk hB
    have hok : AlgsOK R A cst a :=
      { flag := hfl R hR hB
        prep := fun f hf hi hm => hprep R hR hRs le_rfl le_rfl hB f hf hi hm
        split := fun f hf hb hm => hsp R hR hB f hf (hR ▸ hb) hm
        loc := fun f hf hp hb hm => hloc R hR hRk hRc hRs rfl hB f hf hp hb hm
        sg := fun m gs h => hsgS ⟨m, gs⟩ h
        b0 := hR ▸ hb0
        r_pos := hR ▸ hr1
        m_le := (le_encLen I).2.1 }
    have hsz : SizeHyp R (cap I) :=
      { call := fun f hf => by unfold frameLen; exact hKc f hf
        ans := fun out h => by unfold ansLen; exact hKa out h
        cont := fun f tag j ph acc hf ht hj hph hacc => by
          unfold frameLen; exact hKk f tag j ph acc hf ht hj hph hacc }
    have hpost := solve_correct (lam := a) hok hsz le_rfl (pre_root hI hkap hr1)
      (wt_root_le hI hkap hr1 a)
    exact spec_of_post_root hI hkap hr1 hpost

/-- **`thm:deg2`** (proof of `thm:deg2`): `recursion_template` with two positions,
the threshold constant `C_* = max(C₁, C₂)` (sufficiently large, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`), and the local step `transport:quadratic-terminal` for that `C_*`
(`W3R4.quadratic_terminal_large`), which completes the answer at every prepared call with
`b ≤ b_0 = 6`. -/
theorem thm_deg2_alg : ∃ alg : QTMTInst → TransOut,
    ComputableInPolyTime alg QTMTInst.enc QTMTInst.encOut ∧
      ∀ I : QTMTInst, I.ValidFp 2 → I.SpecFp (alg I) := by
  obtain ⟨C₁, h⟩ := recursion_template 2 le_rfl
  obtain ⟨C₂, hC₂⟩ := W3R4.quadratic_terminal_large
  obtain ⟨cst, kap, cstab, h⟩ := h (max C₁ C₂) (le_max_left _ _)
  obtain ⟨locT, hpt, hspec⟩ := hC₂ (max C₁ C₂) (le_max_right _ _) 6 cst kap cstab
  refine h 6 (by norm_num) (fun f => (none, locT f)) ⟨?_, fun R hR hk hc hs _ hB f hf hp hb hm =>
    ⟨fun _ => hspec R hR hk hc hs hB f hf hp hb hm, fun w φ h => by simp at h⟩⟩
  polytime

end GroupIso.Deg2.Alg
