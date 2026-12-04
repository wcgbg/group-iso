import GroupIso.Deg2.Alg3.Stab
import GroupIso.Deg2.Alg3.Child

/-!
# Step R3 of the recursive transporter, from the proved sub-steps

`rewrite:common-algorithm` (step R3 of `rewrite:common-algorithm`). The sub-steps `sel_stab` (R3(b),
`rewrite:step-evaluate`) and `sel_children` (R3(c)–(d), `rewrite:common-algorithm`) of `Deg2/Alg2/Split.lean`
are proved in `Deg2/Alg3/Stab.lean` and `Deg2/Alg3/Child.lean`. This file states them under their
names in `GroupIso.Deg2.Alg2`, and assembles step R3 (`step_split'`) with `split_ok`.
-/

namespace GroupIso.Deg2.Alg2

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-- **The set stabilizer and the transversal** (algorithmic sub-step: step R3(b) of
`rewrite:common-algorithm`, `rewrite:step-evaluate`, with the set stabilizer and transversal of a set
of at most `b` points by the permutation-group operations of `struct:permutation-operations`,
e.g. `GroupIso.GroupIsoSec.group_small_subset` on the action of `H` on `I_i`, which has at most
`b ≤ O(d)` points, and `GroupIso.Cited.sims71_succinctGens`). On a call with `b ≥ 3r`: compute
the labels `I_j` and the permutations of `I_i` induced by the generators of `H` (from the block
images of the selected parts, `AuxOK`), choose `i` with maximal `b_i` and `A ⊆ I_i` with
`|A| = ⌊b_i/2⌋`, and compute generators of `H_A` and a left transversal `r_1, …, r_k` of `H_A` in
`H` (`k = |H : H_A| ≤ 2^{b_i}`, `transport:balanced`). -/
theorem sel_stab (r : ℕ) (hr : 2 ≤ r) : ∃ stab : CallSt → StabData,
    ComputableInPolyTime stab encCallSt encStab ∧
    ∀ R : RootPar, R.r = r → R.Bounds → ∀ f, Pre f R → 3 * r ≤ bnum f → StabOut R f (stab f) :=
  Alg3.sel_stab r hr

/-- **The children of a selection in selected coordinates** (algorithmic sub-step: steps
R3(c)–(d) of `rewrite:common-algorithm`, with `transport:reset`, `transport:fiber`, and the restriction of the data to `H_A` by
straight-line programs, `deg2:quotient-affine-data`). For a position `i`, labels `A ⊆ I_i` and generators
`gA` of a subgroup of `H_A`: the quotient call for the coset `r_j H_A` restricts the data to
`⟨gA⟩`, puts `y_j = α_{r_j⁻¹}(y)`, and passes to `Q_A = pr_A(N)/pr_A(P)` with source `q_A(x)` and
target `q_A(y_j)`, presented on the coordinate blocks with labels in `A` (the selection in
position `i` restricted to `A`, the other selections unchanged, unused factors deleted). After
its answer `a_j K_j`, the fibre call has group `K_j`, the translations `β_k = α_k(x) - x`, source
`0`, target `α_{a_j⁻¹}(y_j) - x`, on `ker q_A ≅ (N ∩ ker pr_A)/(P ∩ ker pr_A)`, presented on the
coordinate blocks with labels in `I_i \ A`. -/
theorem sel_children (r : ℕ) (hr : 2 ≤ r) :
    ∃ (qs : CallSt × SelData × List ℕ → CallSt)
      (fs : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ)) → CallSt),
      ComputableInPolyTime qs (encPair encCallSt (encPair encSel encPermL)) encCallSt ∧
      ComputableInPolyTime fs (encPair encCallSt (encPair encSel (encPair encPermL
        (encPair encPermL encPermLs)))) encCallSt ∧
      ∀ R : RootPar, R.r = r → R.Bounds → ∀ f i A gA, Pre f R → i < R.r →
        (∀ l ∈ A, l ∈ lblSet f i) → A.Nodup → PermsOK R.m gA →
        (∀ l ∈ gA, ∀ σ, PermRep R.m l σ → σ ∈ grp f R.m) → gA.length ≤ R.L * R.L →
        StabIn f R i A gA → ChildOK R f i A gA qs fs :=
  Alg3.sel_children r hr

/-- **Step R3 of `rewrite:common-algorithm`**, reduced to `sel_stab` and `sel_children`: the
statement of `GroupIso.Deg2.Alg.step_split`. -/
theorem step_split' (r : ℕ) (hr : 2 ≤ r) : ∃ (split : CallSt → Plan) (q : QAlg) (fa : FAlg),
    ComputableInPolyTime split encCallSt encPlan ∧
    ComputableInPolyTime q encQIn encCallSt ∧ ComputableInPolyTime fa encFIn encCallSt ∧
    ∀ R : RootPar, R.r = r → R.Bounds → ∀ f, Pre f R → 3 * r ≤ bnum f → 1 ≤ mOf f →
      SplitOK R f (split f) q fa ∧ SplitW R f (split f) q fa (3 * r - 1) (3 * r) ∧
        (split f).1.length ≤ 2 ^ bnum f := by
  obtain ⟨stab, hst_pt, hst⟩ := sel_stab r hr
  obtain ⟨qs, fs, hqs_pt, hfs_pt, hch⟩ := sel_children r hr
  refine ⟨splitOf stab, q3Of stab qs, f3Of stab fs, splitOf_polyTime hst_pt,
    q3Of_polyTime hst_pt hqs_pt, f3Of_polyTime hst_pt hfs_pt, fun R hR hB f hf hb _ => ?_⟩
  have ho := hst R hR hB f hf hb
  subst hR
  exact split_ok hf hb ho (hch R rfl hB f _ _ _ hf ho.i_lt ho.A_sub ho.A_nodup ho.gA_perm
    ho.gA_mem ho.gA_len ho.stab)

end GroupIso.Deg2.Alg2
