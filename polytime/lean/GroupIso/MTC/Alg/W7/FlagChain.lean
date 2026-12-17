import GroupIso.MTC.Alg.W7.FlagSpanP

/-!
# The radical powers and the obstruction flag of one layer: compressing a chain

`lem:obstruction-space-structure` ("Taking partial sums gives the flag"). The algorithm computes subspaces
`P_0 ≤ P_1 ≤ ⋯ ≤ P_N` (the spans of `preL k`) and keeps `P_{k+1}` when it is larger than `P_k`
(`flL`). If every step grows the dimension by at most `d` and keeps a property `Qp`, the kept
subspaces form a strict chain from `P_0` to `P_N` with the same properties
(`flagU_of_steps`).
-/

namespace GroupIso.W7MTC

open GroupIso.MTC GroupIso.W6MTC

variable {x : NormInst}

theorem flagU_append_of_le (U0 : List FPair) (fl ext : List (List FPair)) {j : ℕ}
    (hj : j ≤ fl.length) : flagU x U0 (fl ++ ext) j = flagU x U0 fl j := by
  rcases j with _ | j
  · rfl
  · simp only [flagU]
    rw [List.getD_append _ _ _ _ (by omega)]

theorem flagU_append_last (U0 : List FPair) (fl : List (List FPair)) (L : List FPair) :
    flagU x U0 (fl ++ [L]) (fl.length + 1) = spanP x L := by
  simp only [flagU]
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]

/-- **The kept members of a chain of subspaces** (`lem:obstruction-space-structure`). -/
theorem flagU_of_steps (U0 : List FPair) (pre : ℕ → List FPair) (s : ℕ → Bool) (d : ℕ)
    (Qp : Submodule x.field.K (E x.n x.field.K) → Prop) (h0 : spanP x U0 = spanP x (pre 0))
    (N : ℕ)
    (hskip : ∀ k < N, s k = false → spanP x (pre (k + 1)) = spanP x (pre k))
    (hstrict : ∀ k < N, s k = true → spanP x (pre k) < spanP x (pre (k + 1)))
    (hdim : ∀ k < N, Module.finrank x.field.K ↥(spanP x (pre (k + 1))) ≤
      Module.finrank x.field.K ↥(spanP x (pre k)) + d)
    (hQ : ∀ k ≤ N, Qp (spanP x (pre k))) :
    let fl := ((List.range N).filter s).map fun k => pre (k + 1)
    (∀ j < fl.length, flagU x U0 fl j < flagU x U0 fl (j + 1)) ∧
      flagU x U0 fl fl.length = spanP x (pre N) ∧ (∀ j ≤ fl.length, Qp (flagU x U0 fl j)) ∧
      ∀ j < fl.length, Module.finrank x.field.K ↥(flagU x U0 fl (j + 1)) ≤
        Module.finrank x.field.K ↥(flagU x U0 fl j) + d := by
  induction N with
  | zero =>
    intro fl
    refine ⟨fun j hj => by simp [fl] at hj, h0, fun j hj => ?_, fun j hj => by simp [fl] at hj⟩
    have : j = 0 := by simpa [fl] using hj
    subst this
    show Qp (spanP x U0)
    rw [h0]
    exact hQ 0 le_rfl
  | succ N ih =>
    intro fl
    obtain ⟨ihc, iht, ihq, ihd⟩ := ih (fun k hk => hskip k (by omega))
      (fun k hk => hstrict k (by omega)) (fun k hk => hdim k (by omega))
      (fun k hk => hQ k (by omega))
    set fl0 := ((List.range N).filter s).map fun k => pre (k + 1) with hfl0
    have hfl : fl = fl0 ++ (if s N then [pre (N + 1)] else []) := by
      simp only [fl, fl0, List.range_succ, List.filter_append, List.map_append]
      cases h : s N <;> simp [h]
    cases hsN : s N with
    | false =>
      have hfl' : fl = fl0 := by rw [hfl, hsN]; simp
      rw [hfl']
      refine ⟨ihc, ?_, ihq, ihd⟩
      rw [iht, hskip N (by omega) hsN]
    | true =>
      have hfl' : fl = fl0 ++ [pre (N + 1)] := by rw [hfl, hsN]; simp
      rw [hfl']
      have hlen : (fl0 ++ [pre (N + 1)]).length = fl0.length + 1 := by simp
      have hlast := flagU_append_last (x := x) U0 fl0 (pre (N + 1))
      have hprev := flagU_append_of_le (x := x) U0 fl0 [pre (N + 1)] (le_refl fl0.length)
      refine ⟨fun j hj => ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [hlen] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [flagU_append_of_le _ _ _ (by omega), flagU_append_of_le _ _ _ (by omega)]
          exact ihc j hj
        · rw [hprev, hlast, iht]
          exact hstrict N (by omega) hsN
      · rw [hlen, hlast]
      · rw [hlen] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj | rfl
        · rw [flagU_append_of_le _ _ _ (by omega)]
          exact ihq j (by omega)
        · rw [hlast]
          exact hQ (N + 1) le_rfl
      · rw [hlen] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [flagU_append_of_le _ _ _ (by omega), flagU_append_of_le _ _ _ (by omega)]
          exact ihd j hj
        · rw [hprev, hlast, iht]
          exact hdim N (by omega)

end GroupIso.W7MTC
