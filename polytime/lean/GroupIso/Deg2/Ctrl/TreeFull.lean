import GroupIso.Deg2.Ctrl.Tree
import GroupIso.Deg2.Ctrl.ValidAny

/-!
# `transport:tree` and `transport:tree-general` in the paper's generality

`transport:conditional-interface-later-sections` (`transport:tree`) and `transport:tree-general` (restated and proved
`transport:alternating-dominance-inherited-control`).

`W3Eval.tree_general_eval` runs the recursion on instances of `quadratic:evaluation-problem` with
at most two active factors per summand, and assumes the local step only on such calls
(`LocalOK2`). `Alg.recursion_template` allows any degree `≤ r`, but no auxiliary input modules.
Here the two are combined, as in the paper:

* `transport_tree_general_full` (**`transport:tree-general`**, `transport:tree-general`): the recursion
  with position set `[r]`, run on the data of `quadratic:evaluation-problem` "allowing any
  `b_σ ≥ 0` with `a_σ + b_σ ≤ r`" (`EvalQTMTInst.ValidAny`), with any local step meeting
  `Alg.LocalOK` (complete answer, or witness and one smaller fibre, on every prepared call),
  computes the complete transporter in polynomial time.
* `transport_tree_full` (**`transport:tree`**, `transport:conditional-interface-later-sections`): the same statement, read as
  the recursion-tree proposition with auxiliary alternating-dominant input modules (the catalogue
  of `quadratic:evaluation-problem`, with its permuted-summand data, dimension and
  summand-stabilizer bounds) and at most `r` positions in each summand.

The proof is that of `W4Eval.tree_general_eval` with the trivial invariant in place of
`ActiveLe2` (`W4Eval.solve_correct_inv` with `Inv = True`), and the root lemmas of
`Deg2/Ctrl/EvalRoot.lean`, which need only `ValidAny`.

The quadratic input (no auxiliary modules, `r = 2`) is `Alg.recursion_template`, and the remarks
on depth and space in the proof of `transport:tree` are not part of the
statement.
-/

namespace GroupIso.Deg2.F1Deg2

open GroupIso.Deg2.Alg GroupIso.Deg2.W3Eval GroupIso.Deg2.W4Eval Turing.MultiTapeTM

/-- The root parameters of an instance valid with any `b_σ` satisfy the bounds of `frame_size`
(as `W4Eval.bounds_evalPar`, which uses only the base instance). -/
theorem bounds_evalPar_any {r κ β C kap cstab Cstar : ℕ} {I : EvalQTMTInst}
    (hI : I.ValidAny r κ β C) (hkap : 1 ≤ kap) : (evalPar r kap cstab Cstar I).Bounds := by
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

/-- **`transport:tree-general`** in the paper's generality (`transport:tree-general`, proof of `transport:alternating-dominance-inherited-control`). Fix `r ≥ 2` positions and the catalogue constants `κ, β`. For every threshold
constant `C` large enough, Algorithm `rewrite:common-algorithm` with position set `[r]`, run with
its exact recursive data on an instance of `quadratic:evaluation-problem` in which any number
`b_σ ≥ 0` of original factors is allowed in a summand, subject to `a_σ + b_σ ≤ r`
(`EvalQTMTInst.ValidAny`: degree at most `r`, with the controlled catalogue as auxiliary
modules), has the following property. The root threshold is `T_cl = p^{C_* d}` with `C_* ≥ C`,
and the constants of the dimension and summand-stabilizer budgets are fixed at the root. Let the
local step either compute the complete affine transporter, or compute a positive-dimensional
quotient transporter with its full stabilizer, combine every quotient coset answer and return
exactly one remaining affine fibre (`Alg.LocalOK`: polynomial time and `LocSpec` on every
prepared call with `b ≤ b₀`). Then the full recursion computes the complete original transporter
in polynomial time; the time bound `p^{O(d)} poly(ℓ, log p)` is polynomial in the encoded length
through the unary budget `p^d`. -/
theorem transport_tree_general_full (r κ β : ℕ) (hr : 2 ≤ r) :
    ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ Cstar cst kap cstab : ℕ, C ≤ Cstar ∧ ∀ b0 : ℕ, 3 * r ≤ b0 + 1 →
      ∀ loc : CallSt → Option (List ℕ × CallSt) × TransOut,
        LocalOK r b0 cst Cstar kap cstab loc →
          ∃ alg : EvalQTMTInst → TransOut,
            ComputableInPolyTime alg EvalQTMTInst.enc QTMTInst.encOut ∧
              ∀ I : EvalQTMTInst, I.ValidAny r κ β C → I.base.SpecFp (alg I) := by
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
  · -- correctness, with the trivial invariant
    have hr1 : 1 ≤ r := by omega
    have hkap : 1 ≤ a + 1 := by omega
    set R := evalPar r (a + 1) (max c₁ (β + 2)) C I
    have hR : R.r = r := rfl
    have hRk : R.kap = a + 1 := rfl
    have hRc : R.cstab = max c₁ (β + 2) := rfl
    have hRs : R.Cstar = C := rfl
    have hB : R.Bounds := bounds_evalPar_any hI hkap
    have hpre : Pre (root I) R := pre_rootE hI hkap hr1 (le_max_right _ _) le_rfl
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
    exact spec_of_post_rootE hI hkap hr1 (le_max_right _ _) le_rfl
      (solve_correct_inv hok hsz le_rfl hpre trivial hfuel)

/-- **`transport:tree`** with auxiliary input modules (`transport:conditional-interface-later-sections`, proof of `sec:deg2`). Fix
`r ≥ 2`. Consider Algorithm `rewrite:common-algorithm` with at most `r` tensor positions in each
summand and its exact working data, on an input whose auxiliary alternating-dominant modules are
the catalogue modules and semilinear lines of `quadratic:evaluation-problem` (with their
permuted-summand data, the dimension bound `κ d`, the summand-stabilizer bound `p^{β d}` and the
alternating-dominance threshold `p^{C d}`), and any number of active original factors per summand
(`EvalQTMTInst.ValidAny`). If the local step either solves its affine equation completely, or
solves a positive-dimensional quotient equation with its full stabilizer, combines all quotient
coset cases and returns exactly one remaining fibre, in polynomial time (`Alg.LocalOK`), then the
algorithm computes the complete original transporter (including failed cases and stabilizers) in
polynomial time, i.e. in `p^{O_r(d)} poly(ℓ, log p)` through the unary budget `p^d`. The quadratic
input without auxiliary modules is `Alg.recursion_template`. Same statement as
`transport_tree_general_full`. -/
theorem transport_tree_full (r κ β : ℕ) (hr : 2 ≤ r) :
    ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ Cstar cst kap cstab : ℕ, C ≤ Cstar ∧ ∀ b0 : ℕ, 3 * r ≤ b0 + 1 →
      ∀ loc : CallSt → Option (List ℕ × CallSt) × TransOut,
        LocalOK r b0 cst Cstar kap cstab loc →
          ∃ alg : EvalQTMTInst → TransOut,
            ComputableInPolyTime alg EvalQTMTInst.enc QTMTInst.encOut ∧
              ∀ I : EvalQTMTInst, I.ValidAny r κ β C → I.base.SpecFp (alg I) :=
  transport_tree_general_full r κ β hr

end GroupIso.Deg2.F1Deg2
