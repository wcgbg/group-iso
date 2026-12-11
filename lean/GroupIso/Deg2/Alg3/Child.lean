import GroupIso.Deg2.Alg3.Child4
import GroupIso.Deg2.Alg3.ChildPT
import GroupIso.Cited.Algorithmic.Sims71

/-!
# The children of step R3: `sel_children`

`rewrite:common-algorithm` (steps R3(c)–(d) of `rewrite:common-algorithm`), with `transport:reset`
(`transport:r3-selected-summands-exact-fibers`) and `transport:fiber`. For a selection `(i, A, gA)` of
`sel_stab` and a coset representative `r_j`:

* the quotient child `qsAlg` restricts the data to `⟨gA⟩` (with target `α_{r_j⁻¹}(y)`) and
  projects onto the coordinate blocks with label in `A` (`Q_A = pr_A(N)/pr_A(P)`);
* after its answer `a_j K_j`, the fibre child `fsAlg` is the fibre call on
  `ker q_A = ((N ∩ ker pr_A) + P)/P` with group `K_j`, restricted to
  `(N ∩ ker pr_A)/(P ∩ ker pr_A)` and presented on the blocks with label in `I_i \ A`.

`childOK` collects `quot_ok` and `fib_ok`; `sel_children` is the algorithmic statement, with the
membership algorithm of `GroupIso.Cited.sims71_membership`.
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 Turing.MultiTapeTM

/-- **The children satisfy `ChildOK`.** -/
theorem childOK {R : RootPar} {f : CallSt} {i : ℕ} {A : List (ℕ × ℕ)} {gA : List (List ℕ)}
    {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb) (hB : R.Bounds)
    (hS : SelHyp R f i A gA) : ChildOK R f i A gA (qsAlg memb R.r) (fsAlg memb R.r) :=
  ⟨fun _ _ hrl hr' => quot_ok hmemb hB hS hrl hr',
    fun _ _ _ _ h1 h2 h3 h4 => (mOf_qs hmemb hS h1 h2).trans (mOf_qs hmemb hS h3 h4).symm,
    fun _ _ hrl hr' _ _ hpost => fib_ok hmemb hB hS hrl hr' hpost⟩

/-- **The children of a selection in selected coordinates** (step R3(c)–(d) of
`rewrite:common-algorithm`, with `transport:reset`, `transport:r3-selected-summands-exact-fibers`,
`transport:fiber`, and the restriction of the data to `⟨gA⟩` by straight-line
programs, `deg2:quotient-affine-data`): the statement of `GroupIso.Deg2.Alg2.sel_children`, proved. The
quotient child is the label projection of the restriction to `⟨gA⟩` onto the blocks with label in
`A`; the fibre child is the fibre call on `(N ∩ ker pr_A) + P`, restricted to `ker pr_A` and
projected onto the blocks with label in `I_i \ A`. -/
theorem sel_children (r : ℕ) (_hr : 2 ≤ r) :
    ∃ (qs : CallSt × SelData × List ℕ → CallSt)
      (fs : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ)) → CallSt),
      ComputableInPolyTime qs (encPair encCallSt (encPair encSel encPermL)) encCallSt ∧
      ComputableInPolyTime fs (encPair encCallSt (encPair encSel (encPair encPermL
        (encPair encPermL encPermLs)))) encCallSt ∧
      ∀ R : RootPar, R.r = r → R.Bounds → ∀ f i A gA, Pre f R → i < R.r →
        (∀ l ∈ A, l ∈ lblSet f i) → A.Nodup → PermsOK R.m gA →
        (∀ l ∈ gA, ∀ σ, PermRep R.m l σ → σ ∈ grp f R.m) → gA.length ≤ R.L * R.L →
        StabIn f R i A gA → ChildOK R f i A gA qs fs := by
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  have hm : MembOK' memb := fun G σ hG hσ => hmemb G σ hG hσ
  refine ⟨qsAlg memb r, fsAlg memb r, qsAlg_polyTime hmembPT r, fsAlg_polyTime hmembPT r,
    fun R hR hB f i A gA hf hi hA hAnd hgA hgAm hgAL hst => ?_⟩
  subst hR
  exact childOK hm hB ⟨hf, hi, hA, hAnd, hgA, hgAm, hgAL, hst⟩

end GroupIso.Deg2.Alg3
