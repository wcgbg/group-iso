import GroupIso.MTC.Alg.W5.QuadDefs

/-!
# The flag of partial sums of `𝒟^{⊕r}`

`cor:form-tuples-char2`: "the partial sums of the `r` copies of `𝒟` form an explicit flag in `Q`
preserved by the linear parts of `β`, with every successive quotient of dimension `n`".

* `Zs D k`: the vectors of `K^D` vanishing from coordinate `k` on, i.e. the span of the first `k`
  unit vectors (`Zs_eq_span`), of dimension `k` (`finrank_Zs`).
* `spanVecs_eL`: the span of the listed unit vectors `eL F D s`, `s < k`, is `Zs D k`.
* `lam_mulVec_mem_Zs`: `U^{(2)} ⊕ ⋯ ⊕ U^{(2)}` preserves `Zs (r n) (j n)`, the sum of the first `j`
  copies.
* `Qj_mkAT`: the flag of the instance `mkAT` is `Q_j = Zs (r n) (j n)`.
-/

namespace GroupIso.W5MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.FqLA Matrix

section Zs

variable {K : Type*} [CommRing K] {D : ℕ}

/-- The vectors vanishing from coordinate `k` on. -/
def Zs (K : Type*) [CommRing K] (D k : ℕ) : Submodule K (Fin D → K) where
  carrier := {v | ∀ i : Fin D, k ≤ (i : ℕ) → v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c v hv i hi := by simp [hv i hi]

theorem mem_Zs {k : ℕ} {v : Fin D → K} : v ∈ Zs K D k ↔ ∀ i : Fin D, k ≤ (i : ℕ) → v i = 0 :=
  Iff.rfl

theorem Zs_zero : Zs K D 0 = ⊥ := by
  ext v
  simp only [mem_Zs, zero_le, true_implies, Submodule.mem_bot]
  exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

theorem Zs_top {k : ℕ} (hk : D ≤ k) : Zs K D k = ⊤ :=
  eq_top_iff.2 fun _ _ i hi => absurd (lt_of_lt_of_le i.2 hk) (not_lt.2 hi)

theorem Zs_mono {k k' : ℕ} (h : k ≤ k') : Zs K D k ≤ Zs K D k' :=
  fun _ hv i hi => hv i (h.trans hi)

theorem single_mem_Zs {k s : ℕ} (hs : s < D) (hsk : s < k) :
    Pi.single (⟨s, hs⟩ : Fin D) (1 : K) ∈ Zs K D k := by
  intro i hi
  refine Pi.single_eq_of_ne ?_ _
  intro h
  rw [h] at hi
  exact absurd hsk (not_lt.2 hi)

theorem single_not_mem_Zs [Nontrivial K] {s : ℕ} (hs : s < D) :
    Pi.single (⟨s, hs⟩ : Fin D) (1 : K) ∉ Zs K D s :=
  fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa using h ⟨s, hs⟩ le_rfl)

theorem Zs_eq_span {k : ℕ} (hk : k ≤ D) :
    Zs K D k =
      Submodule.span K (Set.range fun i : Fin k => Pi.single (Fin.castLE hk i) (1 : K)) := by
  apply le_antisymm
  · intro v hv
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : (i : ℕ) < k
    · have : Pi.single i (v i) = v i • Pi.single (Fin.castLE hk ⟨i, hi⟩) (1 : K) := by
        rw [show Fin.castLE hk ⟨i, hi⟩ = i from Fin.ext rfl, ← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [hv i (Nat.le_of_not_lt hi), Pi.single_zero]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact single_mem_Zs _ i.2

theorem finrank_Zs {K : Type*} [Field K] {k : ℕ} (hk : k ≤ D) :
    Module.finrank K (Zs K D k) = k := by
  apply le_antisymm
  · rw [Zs_eq_span hk]
    exact (finrank_range_le_card _).trans (by simp)
  · have hli : LinearIndependent K (fun i : Fin k =>
        (⟨Pi.single (Fin.castLE hk i) (1 : K), single_mem_Zs _ i.2⟩ : Zs K D k)) := by
      apply LinearIndependent.of_comp (Zs K D k).subtype
      have h := (Pi.basisFun K (Fin D)).linearIndependent.comp _ (Fin.castLE_injective hk)
      convert h using 1
      funext i
      simp
    simpa using hli.fintype_card_le_finrank

end Zs

/-! ### The listed unit vectors -/

variable {F : FieldPres}

theorem spanVecs_eL (hF : F.Valid) {D k : ℕ} (hk : k ≤ D) :
    spanVecs F.dec D ((List.range k).map (eL F D)) = Zs F.K D k := by
  rw [Zs_eq_span hk, spanVecs]
  congr 1
  ext w
  simp only [List.mem_map, List.mem_range, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨v, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨⟨s, hs⟩, by rw [decVec_eL hF (lt_of_lt_of_le hs hk)]; rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, i.2, rfl⟩, by rw [decVec_eL hF (lt_of_lt_of_le i.2 hk)]; rfl⟩

/-! ### The linear parts preserve the flag -/

theorem lam_mulVec_mem_Zs {K : Type*} [CommRing K] {n r j : ℕ} (U : Matrix (Fin n) (Fin n) K)
    {v : Fin (r * n) → K} (hv : v ∈ Zs K (r * n) (j * n)) :
    lam r U *ᵥ v ∈ Zs K (r * n) (j * n) := by
  intro i hi
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact absurd i.2 (by simp)
  rw [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [lam_apply]
  split_ifs with h
  · have h1 : j ≤ (i : ℕ) / n := (Nat.le_div_iff_mul_le hn).2 hi
    have h2 : (s : ℕ) / n = (i : ℕ) / n := by
      have := congrArg Fin.val h; simpa [Fin.coe_divNat] using this.symm
    have h3 : j * n ≤ (s : ℕ) := by
      calc j * n ≤ (s : ℕ) / n * n := Nat.mul_le_mul_right _ (h2 ▸ h1)
        _ ≤ s := Nat.div_mul_le_self _ _
    rw [hv s h3, mul_zero]
  · rw [zero_mul]

/-! ### The flag of the instance -/

theorem flag_mkAT (x : FormInst) (a : FMat) (hs : List FMat) :
    (mkAT x a hs).flag = if 0 < x.n then flagL x.field (x.g.length * x.n) x.n x.g.length else [] :=
  rfl

theorem Qj_mkAT {x : FormInst} (hF : x.field.Valid) (hn : 0 < x.n) (a : FMat) (hs : List FMat)
    {j : ℕ} (hj : j ≤ x.g.length) :
    (mkAT x a hs).Qj (mkAT x a hs).field.dec j =
      Zs (mkAT x a hs).field.K (mkAT x a hs).D (j * x.n) := by
  cases j with
  | zero => rw [ATInst.Qj, Nat.zero_mul, Zs_zero]
  | succ j =>
    rw [ATInst.Qj]
    show spanVecs x.field.dec (x.g.length * x.n)
      ((if 0 < x.n then flagL x.field (x.g.length * x.n) x.n x.g.length else []).getD j []) = _
    rw [ite_eq_left hn, flagL, getD_map_range _ _ _ (by omega)]
    exact spanVecs_eL hF (Nat.mul_le_mul_right _ hj)

end GroupIso.W5MTC
