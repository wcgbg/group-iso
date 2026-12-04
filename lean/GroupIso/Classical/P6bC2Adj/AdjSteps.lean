import GroupIso.Classical.P6bC2Adj.Factor
import GroupIso.Classical.W4AdjR.Surj

/-!
# Steps of `family:binary-adjoint` (`family:adjoint-modules`)

The remaining elementary steps of the first two assertions of `family:binary-adjoint` (adjoint
modules of special linear and special unitary factors in characteristic 2), as precisely stated
sub-lemmas of `binary_adjoint_chainProps` and `binary_adjoint_jointChainAlgebra`
(`Classical/CharTwo/Adjoint.lean`). They are the characteristic-two counterparts of
`odd_image_chain_nonsplit`, `odd_image_chain_semisimple` and `odd_image_singleChain_surj`
(`Classical/OddCharBase.lean`).

All proved (wave 4, helpers in `Classical/W4AdjR/`, namespace `GroupIso.W4AdjR`):

* `binary_adjoint_chain_strict`: the strict chain `K_i I < M₀ < M` for `n` even;
* `binary_adjoint_chain_nonsplit`: the simple middle factor, the nonsplit extensions and the
  cardinality for `n` even (`family:binary-adjoint`);
* `binary_adjoint_chain_semisimple`: semisimplicity for `n` odd (`family:binary-adjoint`);
* `binary_adjoint_singleChain_surj`: every block of `R` is attained by the augmentation ideal
  (`family:binary-adjoint`).

The coefficient field (`family:binary-adjoint`) comes from a torus element of the group instead of the
paper's trace computation: for a root matrix `N = P E₀₁ P⁻¹` and a torus `t = P diag(d) P⁻¹` with
`d_m² ≠ d₀ d₁`, the sum `Σ_{k < q-1} ρ(t^k) (ρ(1 + s N) - 1) ρ(t^k)` of two-sided products in
the augmentation ideal (not conjugates: `t^k` on both sides) is `X ↦ s² N X N`
(`W4AdjR.avg_conj`, `W4AdjR.sandwich_mem_aug`), so every `K_i`-multiple of the sandwich is in the
augmentation ideal when `|K_i| > 2` (`W4AdjR.rootData2`; for `SU` in a hyperbolic frame,
`W4AdjR.hyp_frame`); when `K_i = F_2` absolute irreducibility already has coefficients in `F_2`.
The four-term identity of odd characteristic (`P6bOddImg.root_four`) vanishes in
characteristic 2.

The splitting `M = K_i I ⊕ M₀` for `n` odd is `chain_split` and the inclusion half of the
single-chain algebra is `augIdeal_isChainBlock` (both proved, in `OddCharBase.lean`); the passage
to distinct factors is `jointChainAlgebra_of_single` (proved).
-/

namespace GroupIso.Classical.P6bC2Adj

open GroupIso.Classical Matrix

/-- **Step of `family:binary-adjoint`: the strict chain, `n` even** (`family:binary-adjoint`): for a
special linear or special unitary factor in characteristic 2 with `n ≥ 2` even,
`K_i I < M₀ < M`. Proved: `tr I = n = 0`; some element of `M` has nonzero trace, because
`Mat(n, K)` is the `K`-span of `M` (`exists_adjM_decomp`); if every trace-zero element of `M`
were scalar, `M` would lie in `K_i X + K_i I` and `Mat(n, K)` in `K X + K I`, which does not contain
both `E₀₁` and `E₁₀`. -/
theorem binary_adjoint_chain_strict {K : Type} [Field K] [CharP K 2] {n : ℕ}
    (F : ClForm K n) (hV : F.Valid) (hn : 2 ≤ n) (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (heven : Even n) : scalM F < adjM0 F ∧ adjM0 F < adjM F := by
  have hn0 : 0 < n := by omega
  let i0 : Fin n := ⟨0, hn0⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  -- every matrix is a `K`-combination of two elements of `M`
  have hspan : ∀ Y : Matrix (Fin n) (Fin n) K, ∃ (α β : K) (S T : Matrix (Fin n) (Fin n) K),
      S ∈ adjM F ∧ T ∈ adjM F ∧ Y = α • S + β • T := by
    intro Y
    rcases hF with rfl | ⟨σ, H, rfl⟩
    · exact ⟨1, 0, Y, 0, AddSubgroup.mem_top _, zero_mem _, by simp⟩
    · exact exists_adjM_decomp σ H hV Y
  -- an element of `M` with nonzero trace
  obtain ⟨X, hX, hX0⟩ : ∃ X ∈ adjM F, Matrix.trace X ≠ 0 := by
    obtain ⟨α, β, S, T, hS, hT, hST⟩ := hspan (Matrix.single i0 i0 1)
    by_contra h
    push Not at h
    have := congrArg Matrix.trace hST
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h S hS, h T hT,
      Matrix.trace_single_eq_same] at this
    simp at this
  have hn2 : (n : K) = 0 := by
    obtain ⟨k, rfl⟩ := heven
    rw [← two_mul, Nat.cast_mul, Nat.cast_two, CharTwo.two_eq_zero, zero_mul]
  have hsc0 : scalM F ≤ adjM0 F := by
    intro Y hY
    obtain ⟨c, hc, rfl⟩ := (mem_scalM_iff F hV hn0).1 hY
    refine ⟨hY.1, ?_⟩
    change Matrix.trace (c • (1 : Matrix (Fin n) (Fin n) K)) = 0
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, hn2, mul_zero]
  refine ⟨lt_of_le_of_ne hsc0 fun heq => ?_, lt_of_le_of_ne inf_le_left fun heq => ?_⟩
  · -- otherwise `M ⊆ K_i X + K_i I`
    have hall : ∀ Y ∈ adjM F, ∃ a b : K, Y = a • X + b • 1 := by
      intro Y hY
      set t := Matrix.trace Y / Matrix.trace X
      have ht : t ∈ defField F := by
        rw [← mem_defSub]
        exact div_mem ((mem_defSub F _).2 (trace_mem_defField F hV hY))
          ((mem_defSub F _).2 (trace_mem_defField F hV hX))
      have hZ : Y - t • X ∈ adjM0 F := by
        refine ⟨(adjM F).sub_mem hY (smul_mem_adjM F ht hX), ?_⟩
        change Matrix.trace (Y - t • X) = 0
        rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, div_mul_cancel₀ _ hX0, sub_self]
      rw [← heq] at hZ
      obtain ⟨c, -, hc⟩ := (mem_scalM_iff F hV hn0).1 hZ
      exact ⟨t, c, by rw [← hc]; abel⟩
    -- hence `Mat(n, K) ⊆ K X + K I`
    have hmat : ∀ Y : Matrix (Fin n) (Fin n) K, ∃ a b : K, Y = a • X + b • 1 := by
      intro Y
      obtain ⟨α, β, S, T, hS, hT, rfl⟩ := hspan Y
      obtain ⟨a, b, rfl⟩ := hall S hS
      obtain ⟨a', b', rfl⟩ := hall T hT
      exact ⟨α * a + β * a', α * b + β * b', by simp only [smul_add, smul_smul, add_smul]; abel⟩
    obtain ⟨a, b, h1⟩ := hmat (Matrix.single i0 i1 1)
    obtain ⟨c, d, h2⟩ := hmat (Matrix.single i1 i0 1)
    have e1 := congrFun (congrFun h1 i0) i1
    have e2 := congrFun (congrFun h2 i0) i1
    have e3 := congrFun (congrFun h2 i1) i0
    simp only [Matrix.single_apply_same, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne h01, Matrix.one_apply_ne h01.symm, mul_zero, add_zero] at e1 e2 e3
    simp only [Matrix.single_apply, h01.symm, false_and, ite_false] at e2
    have hc : c ≠ 0 := by rintro rfl; rw [zero_mul] at e3; exact one_ne_zero e3
    have hx : X i0 i1 = 0 := (mul_eq_zero.1 e2.symm).resolve_left hc
    rw [hx, mul_zero] at e1
    exact one_ne_zero e1
  · exact hX0 ((heq ▸ hX : X ∈ adjM0 F).2)

/-- **Step of `family:binary-adjoint`: the nonsplit chain, `n` even** (`family:binary-adjoint`; proof of `family:binary-adjoint`), for a stable special linear or special unitary factor in characteristic 2 (the strict
chain `K_i I < M₀ < M` is `binary_adjoint_chain_strict`, proved): `H = M₀/K_i I` simple over
`F_2`, both adjacent extensions nonsplit, and
`|M₀| = |K_i I|^{n² - 1}` (`adjDimH = n² - 2`). The inputs are the absolute irreducibility `hGT` of
the adjoint constituent `M₀/(M₀ ∩ K I)` of `End_K(V)` ([GuralnickTiep2005, §3.2] with
[SteinbergLectures, Thm 43]) and perfectness `hperf` of the derived group
([SteinbergCoveringsII, Thm 1.1]).

Proved (`W4AdjR.adjM0_simple2`, `W4AdjR.chain_bottom_nonsplit2`, `W4AdjR.chain_top_nonsplit2`,
`W4AdjR.chain_card2`): `H` is simple over `F_2` by `P6bOddImg.simple_crit`, from the transitivity
given by `hGT` (for `SU` descended to the Hermitian matrices with coefficients `θ c + σ(θ c)`,
`θ + σ θ = 1`) and the `K_i`-multiples of the sandwich `X ↦ N X N` in the augmentation ideal
(torus averages, see the module docstring; this replaces the trace computation of `family:binary-adjoint`); the bottom extension is nonsplit by the trace pairing argument of
`family:odd-image` (a complement is a `K_i`-subspace, the trace form represents a functional
killing it with value `1` at `I`, and the resulting map `D → K_i` is a homomorphism, trivial by
`hperf`); the top extension is nonsplit because fixed matrices are scalar
(`P6bOddImg.derived_centralizer`) of trace `0`; the cardinality counts `Mat(n, K)` (`SL`) and
`|Mat(n, K)| = |M|²` (`SU`). -/
theorem binary_adjoint_chain_nonsplit {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hGT : Cited.IsAbsIrredSubquot (Cited.clPairRep 2 F 0 false 0 true) Cited.traceZeroSub
      (Cited.traceZeroSub ⊓ Cited.scalarLine))
    (hperf : ⁅(⊤ : Subgroup F.derived), (⊤ : Subgroup F.derived)⁆ = ⊤) (heven : Even n) :
    IsSimpleAdd (conjRep F) (adjM0 F) (scalM F) ∧
      ¬SplitsAdd (conjRep F) (adjM0 F) (scalM F) ∧
      ¬(∃ X : AddSubgroup (Matrix (Fin n) (Fin n) K), IsInv (conjRep F) X ∧ X ≤ adjM F ∧
        X ⊓ adjM0 F = ⊥ ∧ X ⊔ adjM0 F = adjM F) ∧
      Nat.card (adjM0 F) = Nat.card (scalM F) ^ (adjDimH F + 1) := by
  have hdiv : 2 ∣ n := even_iff_two_dvd.1 heven
  have hst := binary_adjoint_chain_strict F hV (by have := hS.1; omega) hF heven
  obtain ⟨-, -, hsimp⟩ := W4AdjR.adjM0_simple2 F hV hS hF hGT
  rw [inf_eq_right.2 (P6bOddImg.scalM_le_adjM0 (p := 2) F hdiv)] at hsimp
  exact ⟨⟨hst.1, P6bOddImg.isInv_adjM0 F hV, P6bOddImg.isInv_scalM F, hsimp⟩,
    W4AdjR.chain_bottom_nonsplit2 F hV hS hF hGT hperf hdiv,
    W4AdjR.chain_top_nonsplit2 F hV hS hF hdiv, W4AdjR.chain_card2 F hV hS hF⟩

/-- **Step of `family:binary-adjoint`: semisimplicity, `n` odd** (`family:binary-adjoint`), for
a stable special linear or special unitary factor in characteristic 2: `M` is semisimple over
`F_2`.

Proved (`W4AdjR.chain_semisimple2`): `M = K_i I ⊕ M₀` (`chain_split`), `K_i I` is a trivial
module, and `M₀ ≅ H` is simple and nontrivial over `F_2` (`W4AdjR.adjM0_simple2`); an invariant
subgroup either meets `M₀` trivially, and then is fixed and lies in `K_i I`, or contains `M₀`, and
in both cases has an invariant complement built from an `F_2`-complement inside `K_i I`.
Perfectness `hperf` is not needed. -/
theorem binary_adjoint_chain_semisimple {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hGT : Cited.IsAbsIrredSubquot (Cited.clPairRep 2 F 0 false 0 true) Cited.traceZeroSub
      (Cited.traceZeroSub ⊓ Cited.scalarLine))
    (hperf : ⁅(⊤ : Subgroup F.derived), (⊤ : Subgroup F.derived)⁆ = ⊤) (hodd : ¬Even n) :
    IsSemisimpleAdd (conjRep F) (adjM F) := by
  -- perfectness is not needed for the split chain
  have _hperf := hperf
  exact W4AdjR.chain_semisimple2 F hV hS hF hGT fun h => hodd (even_iff_two_dvd.2 h)

/-- **Step of `family:binary-adjoint`: the single-chain algebra, equality** (`family:binary-adjoint`,
with the argument of `family:odd-image`), for a stable special linear or
special unitary factor in characteristic 2 with `n` even: every block of `R`
(`IsChainBlock`) is attained on `M` by the augmentation ideal `Span_{F_2}{ρ(g) - 1}`. The
hypotheses are the nonsplit chain `hch` (`binary_adjoint_chainProps`), perfectness `hperf`
([SteinbergCoveringsII, Thm 1.1]), the absolute irreducibility `hGT` of the Frobenius twists of
the adjoint constituent ([GuralnickTiep2005, §3.2], [SteinbergLectures, Thm 43]) and the
composition-disjointness `hST` of unlinked adjoint twists ([SteinbergLectures, Thms 41, 43]).

Proved (`W4AdjR.rankOne_root2`, `P6bOddImg.rankOneAug'_all`, `W4AdjR.surj_of_rankOne2`), with
explicit rank-one operators in place of the idempotent and the corners, as in
`odd_image_singleChain_surj`: some `y₀ ∈ M₀ \ K_i I` has every `X ↦ tr(y₀ X) c y₀` (`c ∈ K_i`) in
the augmentation ideal (from `hGT` at `r = 0` and, when `|K_i| > 2`, the sandwich `X ↦ N X N`
of a torus average; when `K_i = F_2`, from `ρ(1 + N) - 1`); left and right multiplication by
the group spread it to all `X ↦ tr(w X) y`, `w, y ∈ M₀`, since `M₀` is uniserial (the simple,
nonsplit bottom of `hch`); dual families for the trace form write every chain block as a sum of
these. `hperf`, the twists `r ≠ 0` of `hGT` and `hST` are not needed. -/
theorem binary_adjoint_singleChain_surj (F : ClFactor 2) (hV : F.form.Valid) (hS : F.form.Stable)
    (hlin : F.form = .linear ∨ ∃ σ H, F.form = .unitary σ H) (heven : Even F.n)
    (hch : ChainProps F.form (Even F.n))
    (hperf : ⁅(⊤ : Subgroup F.form.derived), (⊤ : Subgroup F.form.derived)⁆ = ⊤)
    (hGT : ∀ r d, Cited.IsAbsIrredSubquot (Cited.clPairRep 2 F.form r d r (!d))
      Cited.traceZeroSub (Cited.traceZeroSub ⊓ Cited.scalarLine))
    (hST : ∀ r r', ¬Cited.eqTwistLinked 2 F.form r false true r' false true →
      ∀ N P N' P', IsSimpleSubquot (Cited.clPairRep 2 F.form r false r true) N P →
        Cited.IsNontrivSubquot (Cited.clPairRep 2 F.form r false r true) N P →
        IsSimpleSubquot (Cited.clPairRep 2 F.form r' false r' true) N' P' →
        ¬SubquotIso (Cited.clPairRep 2 F.form r false r true) N P
          (Cited.clPairRep 2 F.form r' false r' true) N' P')
    (a : Matrix (Fin F.n) (Fin F.n) F.K →+ Matrix (Fin F.n) (Fin F.n) F.K)
    (ha : IsChainBlock F.form a) :
    ∃ A ∈ conjAugIdeal F.form, ∀ X ∈ adjM F.form, A X = a X := by
  -- neither perfectness nor the composition-disjointness is needed: the coefficient field comes
  -- from a torus element (`W4AdjR.rootData2`)
  have _hperf := hperf
  have _hST := hST
  have hn : 0 < F.n := by have := hS.1; omega
  obtain ⟨-, -, hsimp, hns, -, -⟩ := hch.1 heven
  obtain ⟨y₀, hy₀, hy₀S, h₀⟩ := W4AdjR.rankOne_root2 F.form hV hS hlin (hGT 0 false)
  refine W4AdjR.surj_of_rankOne2 F.form hV hn hlin (fun w hw y hy => ?_) a ha
  have := P6bOddImg.rankOneAug'_all F.form hV hn hsimp hns hy₀ hy₀S h₀ hw hy 1
    (P6bOddImg.one_mem_defField F.form)
  rwa [one_smul] at this

end GroupIso.Classical.P6bC2Adj
