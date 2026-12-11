import GroupIso.ThreeTensor.TTI2.Deep.Seg
import GroupIso.ThreeTensor.TTI2.Deep.Arith

/-!
# The steps of Algorithm `tensor:algorithm` and the cost of the recursion

`tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis` (Steps G1–G7 and T0–T4) and `tensor:cost-recursion` (the cost of the recursion,
`tensor:recursive-call-bounds` and the proof of `tensor:algorithm-running-time`).

`tensor_deep` (moved unchanged from `TTI2/Steps.lean`, so that its proof can use
`TTI2/Basic.lean`) is proved here from the sub-step `W3Deep.deep_steps` (`TTI2/Deep/Steps.lean`):
the steps with their correctness, the shapes of the plans of Steps G5–G7 and T0–T4, and part (ii)
of `tensor:recursive-call-bounds` for every segment of calls with fixed reference dimensions.
Parts (i) and (iii) of that lemma are proved from the shapes of the steps (`W3Deep.segWork`,
`TTI2/Deep/Count.lean`, with the image of the group on the original spaces,
`TTI2/Deep/Img.lean`). The rest of the glue is the proof of `tensor:algorithm-running-time`
(`tensor:cost-recursion`):

* the number of local operations of a tree is at most the largest product of candidate-list sizes
  along a path times the largest pruning (`W3Deep.treeBd_of_prune`, `TTI2/Deep/BM.lean`);
* the path products telescope over the segments passed, and the prunings multiply over at most
  `O(log log L)` nested resets (`W3Deep.path_seg`, `W3Deep.prune_seg`, `TTI2/Deep/Seg.lean`);
* the resulting bound is polynomial in the input length (`TTI2/Deep/Arith.lean`).

The calls of a run satisfy the invariant, and their children keep the bookkeeping and the prime
except at a reset or at a trivial fibre (`TTI2/Deep/Run.lean`).
-/

namespace GroupIso.ThreeTensor.W3Deep

open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ plR IsRoot rootBook)
open GroupIso.ThreeTensor.TTI2

variable {R : TRoot} {κ β C Cb : ℕ} {A : Algs}

/-- **The tree below an initial call** (`tensor:algorithm-running-time`): finite, with potential at most
`(L + 1)^{Cb + E + 3}`, for every exponent `E` with `(1000 (log₂ L + 1)^6)^{n + 1} ≤ (L + 1)^E`,
`n = 89 (3 log₂ log₂ L + 3)` (the prunings over at most `n` nested resets, `prune_pow_le`). -/
theorem treeBd_root (h1 : G1Spec A.g1 A.fib1) (h4 : G4Spec A.g4 A.fib4)
    (h2s : G2SolveSpec κ β C A.g2s) (hd : DeepOK R κ β C A Cb) {f : CallSt}
    {E : ℕ} (hE : ∀ L, 1 ≤ L → (1000 * (Nat.log 2 L + 1) ^ 6) ^
      (89 * (3 * Nat.log 2 (Nat.log 2 L) + 3) + 1) ≤ (L + 1) ^ E) (hr : IsRoot R f) :
    TreeBd R A.loc A.fib f ((R.L + 1) ^ (Cb + E + 3)) := by
  have hf := tinv_root hr
  have hreach : Reach R A.loc A.fib f := .root hr
  have hi : ¬ Initialized f := by simp [Initialized, hr.book, rootBook]
  have hs := segStart_init h1 h4 h2s hd hf hreach hi
  -- the parameters of the root
  set L := R.L
  set ℓ := Nat.log 2 L
  set s₀ := f.1.d 0 + f.1.d 1 + f.1.d 2 with hs₀
  have hp : (pOf f).Prime := hf.ok.1.1
  have hpL : pOf f ≤ L := hf.p_le
  have hL2 : 2 ≤ L := hp.two_le.trans hpL
  have hbud : pOf f ^ s₀ ≤ L := by
    obtain ⟨-, hfield, hv⟩ := hf.ok.1
    have hdeg : f.1.field.deg = 1 := by rw [hfield]; rfl
    have hb := hv.budget
    rw [hdeg, one_mul] at hb
    have hsum : s₀ ≤ f.1.dims.sum := sum3_le_sum _
    have hbL : f.1.budget ≤ L := by
      rcases hf.mods with ⟨-, h⟩ | ⟨h6, -⟩
      · exact h
      · rw [hr.dims] at h6; cases h6
    exact (Nat.pow_le_pow_right hp.pos hsum).trans (hb.trans hbL)
  have hsℓ : s₀ ≤ ℓ :=
    Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le s₀).trans hbud)
  have hrd : ∀ i < 3, refDim (initChild f) i = f.1.d i := fun i hi =>
    refDim_bookWith _ _ _ hi
  have hsum : refSum (initChild f) = s₀ := by
    simp [refSum, hrd 0 (by norm_num), hrd 1 (by norm_num), hrd 2 (by norm_num), hs₀]
  have hprod : refProd (initChild f) ≤ ℓ ^ 3 := by
    simp only [refProd, hrd 0 (by norm_num), hrd 1 (by norm_num), hrd 2 (by norm_num)]
    have e0 : f.1.d 0 ≤ ℓ := by omega
    have e1 : f.1.d 1 ≤ ℓ := by omega
    have e2 : f.1.d 2 ≤ ℓ := by omega
    calc f.1.d 0 * f.1.d 1 * f.1.d 2 ≤ ℓ * ℓ * ℓ := Nat.mul_le_mul (Nat.mul_le_mul e0 e1) e2
      _ = ℓ ^ 3 := by ring
  -- prunings and paths below the first segment
  have hM := prune_seg h1 h4 h2s hd (89 * (3 * Nat.log 2 ℓ + 3)) (initChild f) hs
    (resetDepth_bound hprod)
  have hB := path_seg h1 h4 h2s hd _ (initChild f) hs rfl
  have hT := treeBd_of_prune hM hB
  set M := (1000 * (ℓ + 1) ^ 6) ^ (89 * (3 * Nat.log 2 ℓ + 3) + 1) with hMdef
  set B := pOf (initChild f) ^ (Cb * refSum (initChild f)) with hBdef
  have hMle : M ≤ (L + 1) ^ E := hE L (by omega)
  have hBle : B ≤ (L + 1) ^ Cb := by
    rw [hBdef, hsum, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (hbud.trans (Nat.le_succ L)) Cb
  have hM1 : 1 ≤ M := pruneBd_pos hM
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ hp.pos
  clear_value M B
  -- the first step of the initial call
  have hib : initB f = false := by
    by_contra h; exact hi (initB_iff.1 (by simpa using h))
  have hpl : (A.loc f).1 = some ([idL f.1.m], [initChild f]) := by
    simp [Algs.loc, hib, initLoc, oneLoc, initChild]
  refine .node _ (6 * B * M) 0 hpl (fun j hj => ?_) (fun j hj a gs _ => ?_) ?_
  · have : j = 0 := by simpa using hj
    subst this
    exact hT
  · have hfib : A.fib (f, j, (a, gs)) = trivFib (f, j, (a, gs)) := by simp [Algs.fib, hib]
    rw [hfib]
    exact .leaf (loc_trivFib _)
  · have hX : 1 ≤ (L + 1) ^ (Cb + E) := Nat.one_le_pow _ _ (by omega)
    have hBM : B * M ≤ (L + 1) ^ (Cb + E) := by
      rw [pow_add]; exact Nat.mul_le_mul hBle hMle
    have h27 : 27 ≤ (L + 1) ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ (L + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hBM1 : 1 ≤ B * M := Nat.mul_le_mul hB1 hM1
    calc [idL f.1.m].length * (6 * B * M + 0 + 4) + 2 = 6 * (B * M) + 6 := by simp; ring
      _ ≤ 12 * (L + 1) ^ (Cb + E) := by omega
      _ ≤ (L + 1) ^ 3 * (L + 1) ^ (Cb + E) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (L + 1) ^ (Cb + E + 3) := by rw [← pow_add]; ring_nf

end GroupIso.ThreeTensor.W3Deep

namespace GroupIso.ThreeTensor.TTI2

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr origDim pOf)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan FibIn encTLoc encFibIn plQ plR
  SplitOK IsRoot)

/-- **Steps G1, G2 (presentation), G4–G7 and T0–T4 of `tensor:algorithm`, and the cost of the
recursion** (reduced to `W3Deep.deep_steps`: `tensor:G1` (G1), `tensor:group-reductions` (G2),
`tensor:algorithm` (G4, G5), `tensor:group-reductions` and `tensor:tensor-reductions` (G6, G7), `tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis` (T0–T4);
`tensor:flag-comparison`, `tensor:flag-layer-inputs`, `tensor:degree-two-exit`
(`tensor:degree-two-exit`), `tensor:balanced-subspace`, `tensor:affine-normalization`,
`tensor:affine-reduction`, `tensor:group-reduction` (proof of `tensor:group-reduction-proof`),
`tensor:tensor-reduction` (proof of `tensor:tensor-details`); the cost bounds `tensor:g7-image-budget`
(`tensor:g7-image-budget`), `tensor:group-local-bounds`, `tensor:recursive-call-bounds` (proof of `app:tensor`) and the proof of `tensor:algorithm-running-time` (`tensor:cost-recursion`)).

There are catalogue constants `κ`, `β` (the dimension budget and the summand-stabilizer bound of
the controlled catalogues built in Step G2) and `C₁` such that for every threshold constant
`C ≥ C₁` (the threshold `T_cl = p^{C d}` of `tensor:the-group-reductions`, with `d` the stored original
dimension) and every implementation of the solving part of Step G2 meeting its specification,
there are polynomial-time algorithms `g1`, `fib1` (Step G1) and `g4`, `fib4` (Step G4) meeting
their specifications (`G1Spec`, `G4Spec`), `g2p` (the presentation of Step G2), `g5` (Steps
G5–G7 and T0–T4) with fibre builder `fib5`, and an exponent `K`, such that for all root
parameters `R`:

* on every call of a run (`Reach`: arising from an initial call through the local step
  `Algs.loc` and the fibre builder `Algs.fib`), every presentation returned by `g2p` after Step G1
  is a degree-2 presentation with evaluation arguments for `κ`, `β`, `C` (`G2Pres`);
* on every call of a run reaching Step G5 (initialized, `N ≠ 0`, irreducible arguments, no
  presentation found by `g2p`, the reset test fails, no permuted decomposition), `g5` returns a
  correct answer or a correct plan (`LocCorrect`, with children satisfying `TInv`);
* below every initial call, the tree of the local step is finite with potential at most
  `(L + 1)^K` (`TreeBd`).

The claims about G2 and G5 are about the calls of a run, as in the paper: the lemmas behind Steps
G6 and G7 are stated for comparisons reached from `(tensor:initial-call)` (`tensor:group-details`, `tensor:affine-normalization`), whose translations come from the flags of the original spaces
(`struct:flag-translations`, used at `tensor:restriction-c-r`). The steps read the action on the
original spaces from the call: the current arguments while no argument has been replaced, and the
modules `3, 4, 5` afterwards, which the children carry (`CarriesOrig`).

Why it is true. *Step G1*: on a call whose argument `A_k` is reducible, `thm:group-1`(1) (proved,
§5) gives an invariant composition flag of the action on `V_k = A_k^*`, hence an invariant
subspace, in time `p^{O(d)} poly`, polynomial since `p^{dim} ≤ budget`. The restriction of
trilinear maps along it gives the filtration `0 < 𝒵_1 < Z` of `tensor:flag-comparison`; with
`Q_1 = N ∩ 𝒵_1`, the quotient call is the comparison on `N/Q_1`, presented on the arguments with
`A_k` replaced by the sub- or quotient space of `tensor:flag-layer-inputs`, with group `H`; after
its answer `u ⟨gs⟩`, the fibre call is the comparison on `Q_1` on the complementary layer, with
group `⟨gs⟩`, source `0`, target `ρ_{u⁻¹}(w) + δ_{u⁻¹}` and translations `δ` (`tensor:G2`), whose transporter is `{k ∈ ⟨gs⟩ : u k ∈ Trans}` by `transport:fiber`. If all
arguments are irreducible, the step passes. *Step G4*: on irreducible arguments,
`thm:group-1`(2) gives decompositions into blocks permuted transitively by `H`; for `s ≥ 2` blocks
of `A_k`, `L = D_1 ⊕ ⋯ ⊕ D_{⌊s/2⌋}` has an orbit of at most `2^s` members, orbit enumeration gives
representatives `u` and Schreier generators of `K = Stab_H(L)` (`tensor:balanced-subspace`), and in
each coset the restricted comparison `(tensor:restricted-call)` is split along `L` as in G1, with
layers of dimension at most `2 dim A_k / 3`; if no argument has such a decomposition, the step
passes. In both steps the children list the original spaces with the matrices of their
generators (computed for the generators of a fibre from straight-line programs of
`sims71_membership`), generating sets are shortened by `sims71_succinctGens`, and the budget is
squared when the original spaces are first listed, so the children satisfy `TInv`.
*Steps G2 and G5–T4*: `tensor:degree-two-exit` constructs the presentation of G2 from the
catalogue of `thm:alternating-dominant-actions` when at most two arguments carry large classical
components (with `κ`, `β` its dimension and stabilizer constants, `tensor:degree-two-exit`, and the
threshold of the catalogue that of the recursion, which is why `C` is shared; the presentation
lists the original spaces among its original modules, `tensor:degree-two-exit`); otherwise (by the
same lemma, since the arguments are irreducible and primitive) each argument is copies of a large
natural module of `thm:large-component`, G5 splits multiplicities `m > 1` by the orbit of `B ⊗ W`
(`tensor:balanced-subspace`), and with multiplicity one G6 and G7 (`tensor:affine-normalization`,
`tensor:affine-reduction`) complete the comparison by `transport:degree-two-evaluation`, restrict
it to cosets of proper subgroups, or make it ordinary; the ordinary comparison is handled by
T0–T4 (`tensor:tensor-reduction`). Every child is a restricted comparison
`(tensor:restricted-call)`, a layer of a flag split, or an updated comparison, with the same
bookkeeping, carries the original spaces, and is valid with the uniform size bounds of
`tensor:group-local-bounds`(iv), so it satisfies `TInv`; the answers are recovered by
`transport:fiber` and `(tensor:union-return)`.
*Cost*: for a call with reference dimensions `a_i`, the proof of
`tensor:algorithm-running-time` bounds the number of local operations of its tree by
`B M ≤ p^{C Σ_i a_i} (1 + P)^{R+1}`, where the path products `B` are bounded by
`tensor:recursive-call-bounds`(ii) (with `tensor:g7-image-budget`), the operations of a pruning
by `(1 + P)^{R+1}` with `P = poly(d, log p)` (parts (i) and (iii); the splits of G1 along one
invariant subspace at a time have layer weights `∏_i dim A_i` adding up, `tensor:group-local-bounds`),
and `R = O(log(d+2))` resets. The additive potential of `TreeBd` is at most a constant times the
number of local operations. Since `2 Σ_i a_i ≤ d` and `p^d ≤ L⁴` (`BookOK`; at an initial call
the first step records `d = 2 Σ_i dim A_i` with `p^{d/2} ≤ budget ≤ L`), this is at most
`(L + 1)^K`. The bound holds for every complete answer of the children, as the paper's bounds do.

Proof (the proof of `tensor:algorithm-running-time`). The correctness of the
steps, the progress made by the children of Steps G5–G7 and T0–T4, and part (ii) of
`tensor:recursive-call-bounds` for every segment of calls with fixed reference dimensions are the
sub-step `W3Deep.deep_steps`. Parts (i) and (iii) follow from the shapes of the steps: a pruning
of a segment has at most `1000 (log₂ L + 1)^6` calls (`W3Deep.segWork`: the weights of the layers
of a split add up, at most one layer fails the reset test, and the continuing calls halve the
image of the group on the original spaces). Below an initial call, the comparison `g₀` called by
its first step starts a segment with reference dimensions `a_i = dim A_i`,
`s₀ = Σ_i a_i ≤ log₂ L` (`p^{s₀} ≤ budget ≤ L`). The products of the candidate-list sizes along
a path from `g₀` telescope over the segments passed to at most `B = p^{Cb s₀} ≤ L^{Cb}`
(`W3Deep.path_seg`). A reset multiplies `∏_i a_i ≤ (log₂ L)³` by at most `127/128`, so a path
passes at most `n = 89 (3 log₂ log₂ L + 3)` resets, and a pruning has at most
`P^{n+1} ≤ (L + 1)^{O(1)}` calls, `P = 1000 (log₂ L + 1)^6` (`W3Deep.prune_seg`,
`W3Deep.prune_pow_le`). The tree below `g₀` then has potential at most `6 B P^{n+1}`
(`W3Deep.treeBd_of_prune`), and the initial call adds `6`. -/
theorem tensor_deep : ∃ κ β C₁ : ℕ, ∀ C ≥ C₁,
    ∀ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s →
    ∃ (g1 : CallSt → Option TLoc) (fib1 : FibIn → CallSt) (g4 : CallSt → Option TLoc)
      (fib4 : FibIn → CallSt) (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst)
      (g5 : CallSt → TLoc) (fib5 : FibIn → CallSt) (K : ℕ),
      G1Spec g1 fib1 ∧ G4Spec g4 fib4 ∧
      ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc) ∧
      ComputableInPolyTime g5 encCallSt encTLoc ∧
      ComputableInPolyTime fib5 encFibIn encCallSt ∧
      ∀ R : TRoot,
        (∀ f J, TInv R f → Reach R (Algs.loc ⟨g1, fib1, g2p, g2s, g4, fib4, g5, fib5⟩)
            (Algs.fib ⟨g1, fib1, g2p, g2s, g4, fib4, g5, fib5⟩) f →
          Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) →
          g2p f = some J → G2Pres κ β C f J) ∧
        (∀ f, TInv R f → Reach R (Algs.loc ⟨g1, fib1, g2p, g2s, g4, fib4, g5, fib5⟩)
            (Algs.fib ⟨g1, fib1, g2p, g2s, g4, fib4, g5, fib5⟩) f →
          Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) →
          g2p f = none → ¬ SmallerNow f → (∀ k < 3, PrimArg f k) →
          LocCorrect R (TInv R) fib5 f (g5 f)) ∧
        (∀ f, IsRoot R f →
          TreeBd R (Algs.loc ⟨g1, fib1, g2p, g2s, g4, fib4, g5, fib5⟩)
            (Algs.fib ⟨g1, fib1, g2p, g2s, g4, fib4, g5, fib5⟩) f ((R.L + 1) ^ K)) := by
  obtain ⟨κ, β, C₁, hdeep⟩ := W3Deep.deep_steps
  refine ⟨κ, β, C₁, fun C hC g2s h2s => ?_⟩
  obtain ⟨g1, fib1, g4, fib4, g2p, g5, fib5, Cb, h1, h4, hg2p, hg5, hfib5, hd⟩ :=
    hdeep C hC g2s h2s
  obtain ⟨E, hE⟩ : ∃ E, ∀ L, 1 ≤ L → (1000 * (Nat.log 2 L + 1) ^ 6) ^
      (89 * (3 * Nat.log 2 (Nat.log 2 L) + 3) + 1) ≤ (L + 1) ^ E :=
    ⟨_, fun L hL => W3Deep.prune_pow_le 1000 6 L hL⟩
  refine ⟨g1, fib1, g4, fib4, g2p, g5, fib5, Cb + E + 3, h1, h4, hg2p,
    hg5, hfib5, fun R => ⟨fun f J hf hr hi hz hirr hJ => (hd R).g2p f J hf hr hi hz hirr hJ,
    fun f hf hr hi hz hirr hg2 hs hp => (hd R).g5 f hf hr ⟨hi, hz, hirr, hg2, hs, hp⟩,
    fun f hroot => W3Deep.treeBd_root h1 h4 h2s (hd R) hE hroot⟩⟩


end GroupIso.ThreeTensor.TTI2
