import GroupIso.MTC.Alg.Deg1Defs
import GroupIso.MTC.Deg1Flag

/-!
# Deleting repeated terms of a chain, and the bases of `N ∩ Z_a`

Helpers for the proof of `thm:deg1` (`lem:deg1-invariant-flag`):

* `flag_fold_spec`: the fold of `flagStep` over spanning lists of a chain
  `R_0 = 0 ≤ R_1 ≤ ⋯ ≤ R_t` keeps a strictly increasing subchain ending at `R_t`, whose
  consecutive terms are `R_k < R_{k+1}` for some `k` ("with the repeated terms deleted",
  `lem:deg1-invariant-flag`).
* `spanVecs_meetL`: `meetL D a B` spans `span B ∩ Z_a` (`lem:deg1-invariant-flag`).
* `spanVecs_map_of_lin`: the span of the images of listed vectors under a map that decodes to a
  linear map.
-/

namespace GroupIso.W4MTC

open GroupIso.MTC.Alg GroupIso.FqLA Matrix

variable {F : FieldPres}

/-! ### The chain kept by `flagStep` -/

/-- The chain `Q_0 = 0`, `Q_{j+1} = span (L[j])`, as in `ATInst.Qj`. -/
noncomputable def chainOf (F : FieldPres) (e : ℕ) (L : List (List FVec)) : ℕ → Submodule F.K (Fin e → F.K)
  | 0 => ⊥
  | j + 1 => spanVecs F.dec e (L.getD j [])

/-- The invariant of the fold after `k` terms: the last kept term spans `R_k`, and the kept
terms form a strictly increasing chain ending at `R_k`, each step being some `R_{k'} < R_{k'+1}`. -/
def FoldInv (F : FieldPres) (e : ℕ) (R : ℕ → Submodule F.K (Fin e → F.K)) (k : ℕ)
    (st : List FVec × List (List FVec)) : Prop :=
  spanVecs F.dec e st.1 = R k ∧ chainOf F e st.2 st.2.length = R k ∧
    (∀ j < st.2.length, chainOf F e st.2 j < chainOf F e st.2 (j + 1)) ∧
    ∀ j < st.2.length, ∃ k' < k, chainOf F e st.2 j = R k' ∧ chainOf F e st.2 (j + 1) = R (k' + 1)

theorem chainOf_append_le (e : ℕ) (L : List (List FVec)) (vs : List FVec) {j : ℕ}
    (hj : j ≤ L.length) : chainOf F e (L ++ [vs]) j = chainOf F e L j := by
  cases j with
  | zero => rfl
  | succ j => simp only [chainOf]; rw [List.getD_append _ _ _ _ (by omega)]

theorem chainOf_append_last (e : ℕ) (L : List (List FVec)) (vs : List FVec) :
    chainOf F e (L ++ [vs]) (L.length + 1) = spanVecs F.dec e vs := by
  simp only [chainOf]
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

theorem all_memSpan_iff (hF : F.Valid) (e : ℕ) (vs ws : List FVec) :
    vs.all (memSpan F e ws) = true ↔ spanVecs F.dec e vs ≤ spanVecs F.dec e ws := by
  rw [List.all_eq_true]
  simp only [memSpan_iff hF]
  constructor
  · intro h
    refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  · intro h v hv
    exact h (Submodule.subset_span ⟨v, hv, rfl⟩)

theorem foldInv_step (hF : F.Valid) (e : ℕ) (R : ℕ → Submodule F.K (Fin e → F.K)) (k : ℕ)
    (st : List FVec × List (List FVec)) (vs : List FVec) (hst : FoldInv F e R k st)
    (hvs : spanVecs F.dec e vs = R (k + 1)) (hmono : R k ≤ R (k + 1)) :
    FoldInv F e R (k + 1) (flagStepP ((F.p, F.poly), e) st vs) := by
  obtain ⟨h1, h2, h3, h4⟩ := hst
  simp only [flagStepP, flagStep]
  split_ifs with hall
  · have hle := (all_memSpan_iff hF e vs st.1).1 hall
    rw [hvs, h1] at hle
    have heq : R k = R (k + 1) := le_antisymm hmono hle
    refine ⟨h1.trans heq, h2.trans heq, h3, fun j hj => ?_⟩
    obtain ⟨k', hk', hk'2⟩ := h4 j hj
    exact ⟨k', by omega, hk'2⟩
  · have hnle : ¬ R (k + 1) ≤ R k := by
      rw [← hvs, ← h1]
      exact fun h => hall ((all_memSpan_iff hF e vs st.1).2 h)
    refine ⟨hvs, ?_, fun j hj => ?_, fun j hj => ?_⟩
    · simp only [List.length_append, List.length_singleton]
      rw [chainOf_append_last, hvs]
    · simp only [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [chainOf_append_le _ _ _ hj.le, chainOf_append_le _ _ _ hj]
        exact h3 j hj
      · rw [chainOf_append_le _ _ _ le_rfl, chainOf_append_last, h2, hvs]
        exact lt_of_le_of_ne hmono fun h => hnle h.symm.le
    · simp only [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [chainOf_append_le _ _ _ hj.le, chainOf_append_le _ _ _ hj]
        obtain ⟨k', hk', hk'2⟩ := h4 j hj
        exact ⟨k', by omega, hk'2⟩
      · rw [chainOf_append_le _ _ _ le_rfl, chainOf_append_last, h2, hvs]
        exact ⟨k, by omega, rfl, rfl⟩

theorem foldInv_foldl (hF : F.Valid) (e : ℕ) (R : ℕ → Submodule F.K (Fin e → F.K)) :
    ∀ (L : List (List FVec)) (k : ℕ) (st : List FVec × List (List FVec)),
      (∀ i (hi : i < L.length), spanVecs F.dec e L[i] = R (k + i + 1)) →
      (∀ i < L.length, R (k + i) ≤ R (k + i + 1)) → FoldInv F e R k st →
      FoldInv F e R (k + L.length) (L.foldl (flagStepP ((F.p, F.poly), e)) st)
  | [], k, st, _, _, hst => by simpa using hst
  | vs :: L, k, st, hL, hmono, hst => by
    rw [List.foldl_cons, List.length_cons, show k + (L.length + 1) = (k + 1) + L.length by omega]
    have h0 : spanVecs F.dec e vs = R (k + 1) := hL 0 (by simp)
    have hm0 : R k ≤ R (k + 1) := hmono 0 (by simp)
    refine foldInv_foldl hF e R L (k + 1) _ (fun i hi => ?_) (fun i hi => ?_)
      (foldInv_step hF e R k st vs hst h0 hm0)
    · have := hL (i + 1) (by simp; omega)
      rw [show k + 1 + i + 1 = k + (i + 1) + 1 by omega]
      simpa using this
    · have := hmono (i + 1) (by simp; omega)
      rw [show k + 1 + i + 1 = k + (i + 1) + 1 by omega, show k + 1 + i = k + (i + 1) by omega]
      exact this

/-- **The kept chain.** For spanning lists `L[i]` of `R_{i+1}`, with `R_0 = 0` and `R`
increasing, the terms kept by `flagStep` form a strictly increasing chain from `0` to `R_t`, each
step being some `R_k < R_{k+1}` with `k < t`. -/
theorem flag_fold_spec (hF : F.Valid) (e : ℕ) (R : ℕ → Submodule F.K (Fin e → F.K))
    (L : List (List FVec)) (hL : ∀ i (hi : i < L.length), spanVecs F.dec e L[i] = R (i + 1))
    (h0 : R 0 = ⊥) (hmono : ∀ i < L.length, R i ≤ R (i + 1)) :
    let out := (L.foldl (flagStepP ((F.p, F.poly), e)) ([], [])).2
    chainOf F e out out.length = R L.length ∧
      (∀ j < out.length, chainOf F e out j < chainOf F e out (j + 1)) ∧
      ∀ j < out.length, ∃ k < L.length, chainOf F e out j = R k ∧
        chainOf F e out (j + 1) = R (k + 1) := by
  have hinit : FoldInv F e R 0 ([], []) := by
    refine ⟨?_, ?_, fun j hj => by simp at hj, fun j hj => by simp at hj⟩
    · rw [h0]
      simp [spanVecs]
    · exact h0.symm
  have h := foldInv_foldl hF e R L 0 ([], []) (fun i hi => by simpa using hL i hi)
    (fun i hi => by simpa using hmono i hi) hinit
  rw [Nat.zero_add] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Every term kept by `flagStep` is one of the folded terms. -/
theorem mem_foldl_flagStep (par : (ℕ × List ℕ) × ℕ) (Pr : List FVec → Prop) :
    ∀ (L : List (List FVec)) (st : List FVec × List (List FVec)), (∀ vs ∈ st.2, Pr vs) →
      (∀ vs ∈ L, Pr vs) → ∀ vs ∈ (L.foldl (flagStepP par) st).2, Pr vs
  | [], st, hst, _ => by simpa using hst
  | ws :: L, st, hst, hL => by
    rw [List.foldl_cons]
    refine mem_foldl_flagStep par Pr L _ ?_ fun vs hvs => hL vs (List.mem_cons_of_mem _ hvs)
    simp only [flagStepP, flagStep]
    split_ifs
    · exact hst
    · intro vs hvs
      rcases List.mem_append.1 hvs with h | h
      · exact hst vs h
      · rw [List.mem_singleton.1 h]; exact hL ws List.mem_cons_self

/-! ### Spans of images -/

theorem spanVecs_map_of_lin {K : Type*} [Semiring K] (dec : FElt → K) {m n : ℕ}
    (T : (Fin m → K) →ₗ[K] (Fin n → K)) (f : FVec → FVec) (L : List FVec)
    (h : ∀ z ∈ L, decVec dec n (f z) = T (decVec dec m z)) :
    spanVecs dec n (L.map f) = (spanVecs dec m L).map T := by
  unfold spanVecs
  rw [Submodule.map_span]
  congr 1
  ext w
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, (h z hz).symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨f z, ⟨z, hz, rfl⟩, h z hz⟩

/-! ### The bases of `N ∩ Z_a` -/

theorem decMat_cutL_mulVec (D a : ℕ) (B : List FVec) (z : Fin B.length → F.K) (i : Fin (D - a)) :
    (decMat F.dec (D - a) B.length (cutL D a B) *ᵥ z) i =
      (decMat F.dec D B.length (colsToMat D B) *ᵥ z) ⟨a + i, by omega⟩ := by
  simp only [mulVec, dotProduct, decMat, cutL, colsToMat]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [getD_getD_map_range _ _ _ _ i.2 l.2, getD_getD_map_range _ _ _ _ (by omega) l.2]

/-- `meetL D a B` spans `span B ∩ Z_a`, where `Z_a` is the span of the first `a` coordinate
vectors. -/
theorem spanVecs_meetL [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] (hF : F.Valid) (D a : ℕ) (B : List FVec) :
    spanVecs F.dec D (meetL F D a B) =
      spanVecs F.dec D B ⊓ GroupIso.MTC.Zsub F.K D a := by
  let T := (decMat F.dec D B.length (colsToMat D B)).mulVecLin
  rw [meetL, spanVecs_map_of_lin F.dec T _ _ fun z _ => decVec_mulVecR hF _ _ _ _, kernel_span hF]
  have hT : ∀ z, T z = ∑ l : Fin B.length, z l • decVec F.dec D B[l] := fun z =>
    decMat_colsToMat_mulVec D B z
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hT, ← span_lbOf]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · have h := congrFun hz ⟨k - a, by omega⟩
      rw [mulVecLin_apply, decMat_cutL_mulVec] at h
      have e : (⟨a + (k - a : ℕ), by omega⟩ : Fin D) = k := Fin.ext (by simp; omega)
      rw [e] at h
      exact h
  · rintro ⟨hv, hZ⟩
    rw [← span_lbOf, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨z, rfl⟩ := hv
    refine ⟨z, ?_, by rw [hT]; rfl⟩
    funext i
    rw [mulVecLin_apply, decMat_cutL_mulVec, Pi.zero_apply]
    have := hZ ⟨a + i, by omega⟩ (by simp)
    rw [← this, decMat_colsToMat_mulVec]
    rfl

end GroupIso.W4MTC
