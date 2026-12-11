import GroupIso.Deg2.Ctrl.EvalSteps
import GroupIso.Deg2.Ctrl.EvalEngine
import GroupIso.Deg2.Alg.Main

/-!
# `transport:tree-general` on the evaluation problem

`transport:tree-general` (restated and proved `transport:alternating-dominance-inherited-control`) and `transport:degree-two-evaluation`
(its use in the proof of `transport:degree-two-evaluation`). The statement `tree_general_eval`
moved here from `Deg2/Ctrl/Defs.lean` (which keeps the definitions `ActiveLe2` and
`LocalOK2`, used by the local step), so that it can import the recursion; it states `C ≤ C_*`
(wave 5), so that its consumer can take `C_*` large.

The proof follows the paper: Algorithm `rewrite:common-algorithm` with position set `[r]`
(`Alg.solve`), run on the root call of `eval_root` with the steps of `step_flag_act`,
`step_prepare_act`, `step_split_act` and the given local step, is correct by
`W4Eval.solve_correct_inv` with the invariant `ActiveLe2` (the local step is only known on calls
with at most two active factors per summand), and polynomial-time by `Alg.run_polyTime` with the
watchdog of `Alg.frame_size`. The constants: `C_* = C` (the alternating-dominance threshold of the
catalogue), `κ = a + 1` and `c_stab = max c₁ (β + 2)` (those of step R2, and the summand-stabilizer
bound of the catalogue), and the fuel bounds the weight `4 p^{12 r (b + a v)} (2m - 1)` of the
root call (`bnum_le_of_pre`, `vOf_le_of_pre`).
-/

namespace GroupIso.Deg2.W4Eval

open GroupIso.Deg2.Alg GroupIso.Deg2.W3Eval Turing.MultiTapeTM

/-! ### Bounds on the parameters of a call -/

section Bounds

variable {R : RootPar} {f : CallSt}

/-- The stored `b` of a call is at most `r (Σ dim + 1)`: in each position, the selected summands
of the auxiliary factors are nonzero coordinate blocks of distinct factor modules. -/
theorem bnum_le_of_pre (hf : Pre f R) : bnum f ≤ R.r * (f.1.dims.sum + 1) := by
  classical
  rw [hf.bnum_eq, bDef]
  have hinner : ∀ j, (∑ i ∈ (Finset.range (nmod f)).filter
      (fun i => kindOf f i = 1 ∧ usedAt f i j), (blocksOf f i).length) ≤ f.1.dims.sum := by
    intro j
    calc (∑ i ∈ (Finset.range (nmod f)).filter
          (fun i => kindOf f i = 1 ∧ usedAt f i j), (blocksOf f i).length)
        ≤ ∑ i ∈ (Finset.range (nmod f)).filter
          (fun i => kindOf f i = 1 ∧ usedAt f i j), f.1.d i := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨hi, hk, -⟩ := Finset.mem_filter.1 hi
          obtain ⟨hsum, hpos, -⟩ := hf.aux i (Finset.mem_range.1 hi) hk
          rw [← hsum]
          have : ∀ l : List ℕ, (∀ s ∈ l, 0 < s) → l.length ≤ l.sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons a l ih =>
              simp only [List.length_cons, List.sum_cons]
              have := hl a (List.mem_cons_self ..)
              have := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
              omega
          exact this _ hpos
      _ ≤ ∑ i ∈ Finset.range (nmod f), f.1.d i :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = f.1.dims.sum := sum_range_getD f.1.dims
  calc (∑ j ∈ Finset.range R.r, ((∑ i ∈ (Finset.range (nmod f)).filter
          (fun i => kindOf f i = 1 ∧ usedAt f i j), (blocksOf f i).length) +
            if botAt f j then 1 else 0))
      ≤ ∑ _j ∈ Finset.range R.r, (f.1.dims.sum + 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := hinner j
        split_ifs <;> omega
    _ = R.r * (f.1.dims.sum + 1) := by simp

/-- The active dimension of a call is at most the root dimension `d` (the dimension budget). -/
theorem vOf_le_of_pre (hf : Pre f R) (hk : 1 ≤ R.kap) : vOf f ≤ R.d := by
  have h := hf.dimBudget
  have : R.kap * vOf f ≤ R.kap * R.d := by omega
  exact Nat.le_of_mul_le_mul_left this (by omega)

/-- `p^{Σ dim} ≤ fb` for a call (its budget condition). -/
theorem pow_dims_le_of_pre (hf : Pre f R) : R.p ^ f.1.dims.sum ≤ R.fb := by
  have h := hf.valid.budget
  have hdeg : (FieldPres.prime R.p).deg = 1 := rfl
  rw [hf.field, hdeg, one_mul, hf.budget] at h
  exact h

theorem mOf_le_of_pre (hf : Pre f R) : mOf f ≤ f.1.N.length := by
  have := fact_prime hf
  unfold mOf
  exact (Nat.sub_le _ _).trans (finrank_spanVecs_le (p := pOf f) (n := f.1.D) f.1.N)

/-- **The weight of a call** is at most `4 (L + 1)^{12 r (r + r² κ + λ)} (2 |N| + 1)`. -/
theorem wt_le_of_pre (hf : Pre f R) (hB : R.Bounds) (lam : ℕ) :
    wt R (eOf lam f) (mOf f) ≤ 4 * (R.L + 1) ^ (12 * R.r * R.r) *
      (R.L + 1) ^ (12 * R.r * R.r * (R.r * R.kap)) * (R.L + 1) ^ (12 * R.r * lam) *
        (2 * f.1.N.length + 1) := by
  have hp1 : 1 ≤ R.p := by have := hB.two_le_p; omega
  have hb := bnum_le_of_pre hf
  have hv := vOf_le_of_pre hf hB.one_le_kap
  have hD := pow_dims_le_of_pre hf
  have hm := mOf_le_of_pre hf
  set D := f.1.dims.sum
  have hk0 : k0 R = 12 * R.r := rfl
  have hpL : R.p ≤ R.L + 1 := by have := hB.p_le; omega
  have hfb : R.p ^ D ≤ (R.L + 1) ^ (R.r * R.kap) := hD.trans hB.fb_le
  have hd : R.p ^ R.d ≤ R.L + 1 := by have := hB.pd_le; omega
  have hexp : 12 * R.r * eOf lam f ≤
      12 * R.r * R.r + D * (12 * R.r * R.r) + R.d * (12 * R.r * lam) := by
    unfold eOf
    have h1 : 12 * R.r * bnum f ≤ 12 * R.r * (R.r * (D + 1)) := Nat.mul_le_mul_left _ hb
    have h2 : 12 * R.r * (lam * vOf f) ≤ 12 * R.r * (lam * R.d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)
    have e1 : 12 * R.r * (R.r * (D + 1)) = 12 * R.r * R.r + D * (12 * R.r * R.r) := by ring
    have e2 : 12 * R.r * (lam * R.d) = R.d * (12 * R.r * lam) := by ring
    rw [Nat.mul_add]
    omega
  have hpe' : R.p ^ (12 * R.r * eOf lam f) ≤ (R.L + 1) ^ (12 * R.r * R.r) *
      (R.L + 1) ^ (12 * R.r * R.r * (R.r * R.kap)) * (R.L + 1) ^ (12 * R.r * lam) := by
    calc R.p ^ (12 * R.r * eOf lam f)
        ≤ R.p ^ (12 * R.r * R.r + D * (12 * R.r * R.r) + R.d * (12 * R.r * lam)) :=
          Nat.pow_le_pow_right hp1 hexp
      _ = R.p ^ (12 * R.r * R.r) * (R.p ^ D) ^ (12 * R.r * R.r) *
          (R.p ^ R.d) ^ (12 * R.r * lam) := by
          rw [pow_add, pow_add, pow_mul R.p D, pow_mul R.p R.d]
      _ ≤ (R.L + 1) ^ (12 * R.r * R.r) * ((R.L + 1) ^ (R.r * R.kap)) ^ (12 * R.r * R.r) *
          (R.L + 1) ^ (12 * R.r * lam) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hpL _)
            (Nat.pow_le_pow_left hfb _)) (Nat.pow_le_pow_left hd _)
      _ = _ := by rw [← pow_mul, mul_comm (R.r * R.kap)]
  unfold wt
  rw [hk0]
  have hm' : 2 * mOf f - 1 ≤ 2 * f.1.N.length + 1 := by omega
  calc 4 * R.p ^ (12 * R.r * eOf lam f) * (2 * mOf f - 1)
      ≤ 4 * ((R.L + 1) ^ (12 * R.r * R.r) * (R.L + 1) ^ (12 * R.r * R.r * (R.r * R.kap)) *
          (R.L + 1) ^ (12 * R.r * lam)) * (2 * f.1.N.length + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpe') hm'
    _ = _ := by ring

end Bounds

/-! ### The watchdog bound and the fuel -/

/-- The watchdog bound `(ℓ + 1)^K` of the run on an evaluation instance. -/
noncomputable def capE (K : ℕ) (I : EvalQTMTInst) : ℕ := ((EvalQTMTInst.enc I).length + 1) ^ K

/-- The fuel as a function of the input length `ℓ` and the length of the list `N` of the root. -/
def fuelF (r a : ℕ) (x : ℕ × ℕ) : ℕ :=
  4 * (x.1 + 1) ^ (12 * r * r) * (x.1 + 1) ^ (12 * r * r * (r * (a + 1))) *
    (x.1 + 1) ^ (12 * r * a) * (2 * x.2 + 1) + 1

/-- The fuel of the run on an evaluation instance with root call `root`: the bound
`wt_le_of_pre` on the weight of the root call. -/
noncomputable def fuelE (r a : ℕ) (root : EvalQTMTInst → CallSt) (I : EvalQTMTInst) : ℕ :=
  fuelF r a ((EvalQTMTInst.enc I).length, (cNOf (root I)).length)

theorem capE_polyTime (K : ℕ) : ComputableInPolyTime (capE K) EvalQTMTInst.enc encUnary := by
  have := encLen_polyTime EvalQTMTInst.enc
  unfold capE
  polytime

theorem fuelF_polyTime (r a : ℕ) :
    ComputableInPolyTime (fuelF r a) (encPair encUnary encUnary) encUnary := by
  unfold fuelF
  polytime

theorem fuelE_polyTime (r a : ℕ) {root : EvalQTMTInst → CallSt}
    (h : ComputableInPolyTime root EvalQTMTInst.enc encCallSt) :
    ComputableInPolyTime (fuelE r a root) EvalQTMTInst.enc encUnary := by
  have h1 := encLen_polyTime EvalQTMTInst.enc
  have h2 : ComputableInPolyTime (fun I => (cNOf (root I)).length) EvalQTMTInst.enc encUnary := by
    have h3 : ComputableInPolyTime (fun l : List FVec => l.length) (encList QTMTInst.encFVec)
        encUnary := by polytime
    exact h3.comp (cNOf_polyTime.comp h)
  exact (fuelF_polyTime r a).comp
    (g := fun I => ((EvalQTMTInst.enc I).length, (cNOf (root I)).length)) (h1.prod h2)

theorem rootFrameE_polyTime {root : EvalQTMTInst → CallSt}
    (h : ComputableInPolyTime root EvalQTMTInst.enc encCallSt) :
    ComputableInPolyTime (fun I => ((root I, none) : Frame)) EvalQTMTInst.enc encFrame := by
  polytime

/-! ### The root parameters -/

/-- The root parameters of a valid evaluation instance satisfy the bounds of `frame_size`. -/
theorem bounds_evalPar {r κ β C kap cstab Cstar : ℕ} {I : EvalQTMTInst} (hI : I.Valid r κ β C)
    (hkap : 1 ≤ kap) : (evalPar r kap cstab Cstar I).Bounds := by
  obtain ⟨hp, hfield, hv⟩ := hI.base
  obtain ⟨hlp, hlm, hlb, -⟩ := le_encLen I.base
  have hle := encLen_base_le I
  have hdeg : I.base.field.deg = 1 := by rw [hfield]; rfl
  have hbud : I.base.field.p ^ (I.base.field.deg * I.base.dims.sum) ≤ I.base.budget := hv.budget
  rw [hdeg, one_mul] at hbud
  refine ⟨hp.two_le, hlp.trans hle, hlm.trans hle, (hbud.trans hlb).trans hle,
    Nat.pow_le_pow_left (by show I.base.budget ≤ (EvalQTMTInst.enc I).length + 1; omega) _, ?_,
    hkap⟩
  show I.base.field.p ^ (r * kap * I.base.dims.sum) ≤ I.base.budget ^ (r * kap)
  rw [mul_comm (r * kap), pow_mul]
  exact Nat.pow_le_pow_left hbud _

/-- **`transport:tree-general` for the evaluation problem**, the proof of
`W3Eval.tree_general_eval` (`transport:tree-general`, `transport:degree-two-evaluation`): `Alg.solve` with the steps of
`step_flag_act`, `step_prepare_act`, `step_split_act` and the given local step, run on the root
call of `eval_root`, with `C_* = C`, `κ = a + 1` and `c_stab = max c₁ (β + 2)`. Correctness is
`solve_correct_inv` with the invariant `ActiveLe2` ("every call reaching the local solver has at
most two active factors in each summand", `transport:degree-two-evaluation`); polynomial time is `Alg.run_polyTime`
with the watchdog of `Alg.frame_size` and the fuel `wt_le_of_pre`. -/
theorem tree_general_eval (r κ β : ℕ) (hr : 2 ≤ r) :
    ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ Cstar cst kap cstab : ℕ, C ≤ Cstar ∧ ∀ b0 : ℕ, 3 * r ≤ b0 + 1 →
      ∀ loc : CallSt → Option (List ℕ × CallSt) × TransOut,
        LocalOK2 r b0 cst Cstar kap cstab loc →
          ∃ alg : EvalQTMTInst → TransOut,
            ComputableInPolyTime alg EvalQTMTInst.enc QTMTInst.encOut ∧
              ∀ I : EvalQTMTInst, I.Valid r κ β C → I.base.SpecFp (alg I) := by
  obtain ⟨flag, q1, f1, hfl_pt, hq1_pt, hf1_pt, hfl⟩ := step_flag_act r hr
  obtain ⟨C₁, hprepC⟩ := step_prepare_act r hr
  refine ⟨C₁, fun C hC => ?_⟩
  obtain ⟨a, cst, c₁, prep, hprep_pt, hprep⟩ := hprepC C hC
  refine ⟨C, cst, a + 1, max c₁ (β + 2), le_rfl, fun b0 hb0 loc hloc => ?_⟩
  obtain ⟨hloc_pt, hloc⟩ := hloc
  obtain ⟨split, q3, f3, hsp_pt, hq3_pt, hf3_pt, hsp⟩ := step_split_act r hr
  obtain ⟨root, hroot_pt, hroot⟩ := eval_root r κ β hr (a + 1) (by omega)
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
  · -- correctness
    have hr1 : 1 ≤ r := by omega
    have hkap : 1 ≤ a + 1 := by omega
    set R := evalPar r (a + 1) (max c₁ (β + 2)) C I
    have hR : R.r = r := rfl
    have hRk : R.kap = a + 1 := rfl
    have hRc : R.cstab = max c₁ (β + 2) := rfl
    have hRs : R.Cstar = C := rfl
    have hB : R.Bounds := bounds_evalPar hI hkap
    obtain ⟨hpre, hact, hspec⟩ := hroot C (max c₁ (β + 2)) C (le_max_right _ _) le_rfl I hI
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
    exact hspec _ (solve_correct_inv hok hsz le_rfl hpre hact hfuel)

end GroupIso.Deg2.W4Eval

namespace GroupIso.Deg2.W3Eval

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-- **`transport:tree-general` for the evaluation problem** (`transport:tree-general`, proof of `transport:tree-general`; its use in the proof of `transport:degree-two-evaluation`). For `r ≥ 2`
positions and the catalogue constants `κ, β`, and every threshold constant `C` large enough,
Algorithm `rewrite:common-algorithm` with position set `[r]` is run on an instance of
`quadratic:evaluation-problem` as root call, with the original modules active and the catalogue
modules and semilinear lines auxiliary, with their specified decompositions (each catalogue
module and needed dual adjoined at most once per position, `transport:tree-general`); the root threshold
`T_cl = p^{C_* d}` and the constants of the dimension and summand-stabilizer budgets are fixed at
the root, with `C_* ≥ C` (so `C_*` can be taken as large as needed, as in the paper, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`). Given any local step meeting `LocalOK2` for these constants, the
recursion computes the complete transporter in polynomial time.

Moved here from `Deg2/Ctrl/Defs.lean`; in wave 5 the conjunct `C ≤ Cstar` was added (it holds
with `C_* = C`), so that `transport_degree_two_evaluation` can use the local step for a large
threshold constant, `W4R4.local_eval_large`. Proved (`W4Eval.tree_general_eval`) from the
root call `W4Eval.eval_root`, the steps `W4Eval.step_flag_act`, `W4Eval.step_prepare_act`,
`W4Eval.step_split_act` (`Deg2/Ctrl/EvalSteps.lean`: steps R1–R3 never increase the number of
active factors of a summand, `transport:degree-two-evaluation`) and the recursion with the invariant
`ActiveLe2`, `W4Eval.solve_correct_inv` (`Deg2/Ctrl/EvalEngine.lean`), with `C_* = C`. The
proof realises the run above up to equivalent choices (`W4Eval.rootE`): each catalogue module
and line is adjoined once in total (duals through the dual flag of the factor, as `BookOK.uniq`
allows), and a catalogue module or line that occurs in no summand keeps kind `0` (active),
which affects no summand. -/
theorem tree_general_eval (r κ β : ℕ) (hr : 2 ≤ r) :
    ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ Cstar cst kap cstab : ℕ, C ≤ Cstar ∧ ∀ b0 : ℕ, 3 * r ≤ b0 + 1 →
      ∀ loc : CallSt → Option (List ℕ × CallSt) × TransOut,
        LocalOK2 r b0 cst Cstar kap cstab loc →
          ∃ alg : EvalQTMTInst → TransOut,
            ComputableInPolyTime alg EvalQTMTInst.enc QTMTInst.encOut ∧
              ∀ I : EvalQTMTInst, I.Valid r κ β C → I.base.SpecFp (alg I) :=
  W4Eval.tree_general_eval r κ β hr

end GroupIso.Deg2.W3Eval
