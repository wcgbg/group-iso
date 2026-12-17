import GroupIso.Classical.W4AdjR.Simple

/-!
# The chain of an adjoint module in characteristic two (helper for `family:binary-adjoint`)

`family:adjoint-modules`, for a stable special linear or special unitary factor in characteristic `2`;
the counterparts of the odd-characteristic steps of `OddCharBase.lean` (`chain_semisimple'`,
`chain_top_nonsplit`, `chain_bottom_nonsplit'`, `chain_card'`):

* `chain_semisimple2`: for `n` odd, `M = K_i I ⊕ M₀` is semisimple;
* `chain_top_nonsplit2`: for `n` even, `M₀ < M` has no invariant complement (a complement would
  be fixed, hence scalar, of trace `0`);
* `chain_bottom_nonsplit2`: for `n` even, `K_i I < M₀` is nonsplit, by the trace pairing argument
  of `family:binary-adjoint` (a complement `Y` is a `K_i`-subspace; the trace form represents a
  functional killing `Y` with value `1` at `I`; the resulting map `D → K_i` is a homomorphism,
  trivial since `D` is perfect); the representing element for `SU` is symmetrized with
  `θ + σ θ = 1` (`exists_dual_herm2`);
* `chain_card2`: `|M₀| = |K_i I|^{n² - 1}` (`|Mat(n, K)| = |M|²` for `SU`, `card_fixed_sq2`).

All proved.
-/

namespace GroupIso.W4AdjR

open Matrix GroupIso.Classical GroupIso.Classical.P6bOddImg

variable {K : Type} [Field K] {n : ℕ}

/-! ## An element of nonzero trace and a pair with nonzero trace form -/

/-- `M` contains an element of nonzero trace (`Mat(n, K)` is the `K`-span of `M`,
`exists_adjM_decomp`). -/
theorem exists_trace_ne_zero2 (F : ClForm K n) (hV : F.Valid) (hn : 0 < n)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H) : ∃ e ∈ adjM F, trace e ≠ 0 := by
  have hspan : ∀ Y : Matrix (Fin n) (Fin n) K, ∃ (α β : K) (S T : Matrix (Fin n) (Fin n) K),
      S ∈ adjM F ∧ T ∈ adjM F ∧ Y = α • S + β • T := by
    intro Y
    rcases hF with rfl | ⟨σ, H, rfl⟩
    · exact ⟨1, 0, Y, 0, AddSubgroup.mem_top _, zero_mem _, by simp⟩
    · exact P6bC2Adj.exists_adjM_decomp σ H hV Y
  obtain ⟨α, β, S, T, hS, hT, hST⟩ := hspan (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1)
  by_contra h
  push Not at h
  have := congrArg Matrix.trace hST
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h S hS, h T hT,
    Matrix.trace_single_eq_same] at this
  simp at this

/-- The trace of `v` against its move by the root element `1 + N`. -/
theorem trace_root_move {Nm v : Matrix (Fin n) (Fin n) K} (hN : Nm * Nm = 0) :
    trace (v * ((1 + (1 : K) • Nm) * v * (1 + (-1 : K) • Nm) - v)) = -trace (v * (Nm * v * Nm)) := by
  rw [W4AdjR.root_conj_expand _ _ hN]
  simp only [one_smul, one_mul, Matrix.mul_sub, trace_sub]
  rw [← Matrix.mul_assoc v Nm v, trace_mul_cycle v Nm v, ← Matrix.mul_assoc v v Nm, sub_self,
    zero_sub]

/-- Two elements of `M₀` with `tr(v w) ≠ 0`: `v` of `rootData2` and its move `w` by `1 + N`. -/
theorem exists_trace_pair2 [Fintype K] [CharP K 2] (F : ClForm K n) (hV : F.Valid)
    (hS : F.Stable) (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H) :
    ∃ v ∈ adjM0 F, ∃ w ∈ adjM0 F, trace (v * w) ≠ 0 := by
  obtain ⟨Nm, hN, hroot, ⟨v, hv, hvt⟩, -⟩ := rootData2 F hV hS hF
  have hx₀ := hroot 1 (one_mem_defField F)
  refine ⟨v, hv, conjRep F ⟨_, hx₀⟩ v - v, sub_mem (isInv_adjM0 F hV _ v hv) hv, ?_⟩
  rw [conjRep_root, trace_root_move hN]
  exact neg_ne_zero.2 hvt

/-! ## Semisimplicity for `n` odd -/

/-- **`n` odd: `M` is semisimple** (`family:binary-adjoint`), as `P6bOddImg.chain_semisimple'`
with the simple factor `adjM0_simple2`. -/
theorem chain_semisimple2 [Fintype K] [CharP K 2] (F : ClForm K n) (hV : F.Valid)
    (hS : F.Stable) (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hGT : Cited.IsAbsIrredSubquot (Cited.clPairRep 2 F 0 false 0 true) Cited.traceZeroSub
      (Cited.traceZeroSub ⊓ Cited.scalarLine)) (hdiv : ¬2 ∣ n) :
    IsSemisimpleAdd (conjRep F) (adjM F) := by
  obtain ⟨hTS, hTS'⟩ := chain_split (p := 2) F hV hdiv
  obtain ⟨-, ⟨g₀, x₀, hx₀, hx₀P⟩, hsimp⟩ := adjM0_simple2 F hV hS hF hGT
  have hbot : adjM0 F ⊓ scalM F = ⊥ := by rw [inf_comm]; exact hTS
  rw [hbot] at hsimp hx₀P
  have hW : ∀ x : Matrix (Fin n) (Fin n) K, 2 • x = 0 := exponent_p_mat
  have hS0 : IsInv (conjRep F) (adjM0 F) := isInv_adjM0 F hV
  have hfix : ∀ s ∈ adjM0 F, (∀ g, conjRep F g s = s) → s = 0 := by
    have hX : IsInv (conjRep F) (adjM0 F ⊓ fixedSub (conjRep F)) := fun g x hx =>
      ⟨hS0 g x hx.1, fun h => by rw [hx.2 g, hx.2 h]⟩
    rcases hsimp _ bot_le inf_le_left hX with h | h
    · intro s hs hsf
      have : s ∈ adjM0 F ⊓ fixedSub (conjRep F) := ⟨hs, hsf⟩
      rwa [h] at this
    · exfalso
      apply hx₀P
      have : x₀ ∈ adjM0 F ⊓ fixedSub (conjRep F) := by rw [h]; exact hx₀
      rw [this.2 g₀, sub_self]
      exact zero_mem _
  intro X hXM hX
  rcases hsimp (X ⊓ adjM0 F) bot_le inf_le_right (P6bOddImg.isInv_inf _ hX hS0) with h | h
  · have hXT : X ≤ scalM F := by
      intro x hx
      have hx' := hXM hx
      rw [← hTS'] at hx'
      obtain ⟨t, ht, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 hx'
      have hs0 : s = 0 := hfix s hs fun g => by
        have h1 : conjRep F g (t + s) - (t + s) ∈ X ⊓ adjM0 F := by
          refine AddSubgroup.mem_inf.2 ⟨sub_mem (hX g _ hx) hx, ?_⟩
          rw [map_add, scalM_le_fixedSub F ht g, add_sub_add_left_eq_sub]
          exact sub_mem (hS0 g s hs) hs
        rw [h, AddSubgroup.mem_bot, map_add, scalM_le_fixedSub F ht g,
          add_sub_add_left_eq_sub, sub_eq_zero] at h1
        exact h1
      rw [hs0, add_zero]
      exact ht
    obtain ⟨Y₀, hY₀T, hY₀X, hY₀X'⟩ := P6bOddImg.exists_compl_le hW hXT
    refine ⟨Y₀ ⊔ adjM0 F, P6bOddImg.isInv_sup _ (fun g y hy => by
      rw [scalM_le_fixedSub F (hY₀T hy) g]; exact hy) hS0,
      sup_le (hY₀T.trans (scalM_le_adjM F)) (adjM0_le_adjM F), ?_, ?_⟩
    · have e : (Y₀ ⊔ adjM0 F) ⊓ scalM F = Y₀ := by
        rw [sup_inf_assoc_of_le _ hY₀T, inf_comm, hTS, sup_bot_eq]
      rw [eq_bot_iff, ← hY₀X]
      intro y hy
      exact ⟨e ▸ ⟨hy.1, hXT hy.2⟩, hy.2⟩
    · rw [sup_right_comm, hY₀X', hTS']
  · have hSX : adjM0 F ≤ X := h ▸ inf_le_left
    obtain ⟨Y, hYT, hYX, hYX'⟩ :=
      P6bOddImg.exists_compl_le hW (inf_le_right : X ⊓ scalM F ≤ scalM F)
    refine ⟨Y, fun g y hy => by rw [scalM_le_fixedSub F (hYT hy) g]; exact hy,
      hYT.trans (scalM_le_adjM F), ?_, ?_⟩
    · rw [eq_bot_iff, ← hYX]
      intro y hy
      exact ⟨hy.1, hy.2, hYT hy.1⟩
    · have eX : X = adjM0 F ⊔ scalM F ⊓ X := by
        rw [← sup_inf_assoc_of_le _ hSX, sup_comm, hTS', inf_eq_right.2 hXM]
      rw [eX, inf_comm (scalM F) X, sup_comm (adjM0 F), ← sup_assoc, hYX', hTS']

/-! ## The top extension -/

/-- **`n` even: the top extension `M₀ < M` is nonsplit** (`family:binary-adjoint`): a complement of
`M₀` in `M` would be fixed pointwise and contain a matrix of nonzero trace; fixed matrices are
scalar (`P6bOddImg.derived_centralizer`), of trace `0`. -/
theorem chain_top_nonsplit2 (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H) [CharP K 2] (hdiv : 2 ∣ n) :
    ¬(∃ X : AddSubgroup (Matrix (Fin n) (Fin n) K), IsInv (conjRep F) X ∧
        X ≤ adjM F ∧ X ⊓ adjM0 F = ⊥ ∧ X ⊔ adjM0 F = adjM F) := by
  rintro ⟨X, hX, hXM, hX0, hXM'⟩
  obtain ⟨e, he, het⟩ := exists_trace_ne_zero2 F hV (by have := hS.1; omega) hF
  rw [← hXM'] at he
  obtain ⟨x, hx, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 he
  have hxt : trace x ≠ 0 := by
    rwa [trace_add, ((mem_adjM0 F).1 hs).2, add_zero] at het
  have hfix : ∀ g, conjRep F g x = x := fun g => by
    have h1 : conjRep F g x - x ∈ X ⊓ adjM0 F := by
      refine AddSubgroup.mem_inf.2 ⟨sub_mem (hX g x hx) hx, (mem_adjM0 F).2 ⟨?_, ?_⟩⟩
      · exact sub_mem (conjRep_mem_adjM F hV g (hXM hx)) (hXM hx)
      · rw [trace_sub, trace_conjRep, sub_self]
    rw [hX0, AddSubgroup.mem_bot, sub_eq_zero] at h1
    exact h1
  obtain ⟨c, hc⟩ := P6bOddImg.derived_centralizer F hV hS (commute_of_conjRep_eq F hfix)
  apply hxt
  rw [hc, show c • (1 : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) c by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]]
  exact trace_scalar_of_dvd hdiv c

end GroupIso.W4AdjR
