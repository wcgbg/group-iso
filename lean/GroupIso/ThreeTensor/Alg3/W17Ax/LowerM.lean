import GroupIso.ThreeTensor.Alg3.W16Ax.Lower

/-!
# Lowering by root elements on the mixed product `V ⊗ V ⊗ V^*`

For `SL_n(K)` acting on the mixed product `V ⊗ V ⊗ V^*` in coordinates
(`GroupIso.W12Ax.actM`, `h ⊗ h ⊗ h^{-t}`), over any field: the root element `x = 1 + E_{ca}`
replaces the letter `a` by `c` in the two natural positions and the letter `c` by `a` (with a sign)
in the dual position, so `x - 1` (`nopM c a`) produces vectors that vanish at the index triples
with `c` in neither natural position and `a` not in the dual position (`nopM_van`, `nopM_keep`).
Four such lowerings into new letters carry a nonzero value at a triple of distinct letters to a
vector supported on `(c₁, c₂, f)` and `(c₂, c₁, f)` (`lowerM`), and even permutation matrices then
give every basic tensor `e_i ⊗ e_j ⊗ e_k^* + s e_j ⊗ e_i ⊗ e_k^*` with distinct letters
(`bm_all`). No weights are used, so this holds over `F_2` and `F_3`, where the diagonal torus does
not separate the weights of the mixed product. Used for the simple layers of the mixed type-`A`
product of `cubic:mixed-powers` (the types `2ω₁ + ω_{n-1}` and `ω₂ + ω_{n-1}` of `(**)`, `cubic:highest-weight-setup`) in characteristic `2` and over `F_3`.
-/

namespace GroupIso.W17Ax

open Matrix GroupIso.W11Ax GroupIso.W12Ax

variable {K : Type} [Field K] {n : ℕ}

/-! ## Root elements -/

/-- `x - 1` for the root element `x = 1 + E_{ca}` on the mixed product. -/
noncomputable def nopM (c a : Fin n) (g : Idx n → K) : Idx n → K :=
  actM (transvection c a (1 : K)) g - g

theorem nopM_mem {M : Submodule K (Idx n → K)} (hM : SLInvM M) {c a : Fin n} (hca : c ≠ a)
    {g : Idx n → K} (hg : g ∈ M) : nopM c a g ∈ M :=
  M.sub_mem (hM _ (det_tv hca 1) g hg) hg

theorem nopM_apply {c a : Fin n} (hca : c ≠ a) (y : Idx n → K) (i j k : Fin n) :
    nopM c a y (i, j, k) =
      ((if k = a then -y (i, j, c) else 0) +
        if j = c then (y (i, a, k) + if k = a then -y (i, a, c) else 0) else 0) +
      if i = c then ((y (a, j, k) + if k = a then -y (a, j, c) else 0) +
        if j = c then (y (a, a, k) + if k = a then -y (a, a, c) else 0) else 0) else 0 := by
  simp only [nopM, Pi.sub_apply, actM_tv_apply hca, one_mul, neg_mul]
  ring

/-- `g` vanishes at the index triples with the letter `u` in neither natural position and the
letter `w` not in the dual position. -/
def VanM (u w : Fin n) (g : Idx n → K) : Prop :=
  ∀ i j k, i ≠ u → j ≠ u → k ≠ w → g (i, j, k) = 0

theorem nopM_van {c a : Fin n} (hca : c ≠ a) (g : Idx n → K) : VanM c a (nopM c a g) := by
  intro i j k hi hj hk
  rw [nopM_apply hca]
  simp [hi, hj, hk]

theorem nopM_keep {c a u w : Fin n} (hca : c ≠ a) (hau : a ≠ u) (hcw : c ≠ w) {g : Idx n → K}
    (hg : VanM u w g) : VanM u w (nopM c a g) := by
  intro i j k hi hj hk
  rw [nopM_apply hca]
  simp [hg i j c hi hj hcw, hg i a k hi hau hk, hg i a c hi hau hcw,
    hg a j k hau hj hk, hg a j c hau hj hcw, hg a a k hau hau hk, hg a a c hau hau hcw]

theorem nopM_eval1 {c a j k : Fin n} (hca : c ≠ a) (hj : j ≠ c) (hk : k ≠ a) (g : Idx n → K) :
    nopM c a g (c, j, k) = g (a, j, k) := by
  rw [nopM_apply hca]
  simp [hj, hk]

theorem nopM_eval2 {c a i k : Fin n} (hca : c ≠ a) (hi : i ≠ c) (hk : k ≠ a) (g : Idx n → K) :
    nopM c a g (i, c, k) = g (i, a, k) := by
  rw [nopM_apply hca]
  simp [hi, hk]

theorem nopM_eval3 {c a i j : Fin n} (hca : c ≠ a) (hi : i ≠ c) (hj : j ≠ c) (g : Idx n → K) :
    nopM c a g (i, j, a) = -g (i, j, c) := by
  rw [nopM_apply hca]
  simp [hi, hj]

theorem nopM_eval23 {c a i : Fin n} (hca : c ≠ a) (hi : i ≠ c) (g : Idx n → K) :
    nopM c a g (i, c, a) = -g (i, c, c) + (g (i, a, a) - g (i, a, c)) := by
  rw [nopM_apply hca]
  simp [hi]
  ring

theorem nopM_evalcaa {c a : Fin n} (hca : c ≠ a) (g : Idx n → K) :
    nopM c a g (c, a, a) = -g (c, a, c) + (g (a, a, a) - g (a, a, c)) := by
  rw [nopM_apply hca]
  simp [Ne.symm hca]
  ring

/-- **Isolating the dual letter**: if `g` vanishes whenever the letter `a` is in a natural
position, then `x - 1` for `x = 1 + E_{ca}` only moves the dual letter `c` to `a`. -/
theorem nopM_iso {c a : Fin n} (hca : c ≠ a) {g : Idx n → K}
    (hg : ∀ i j k, (i = a ∨ j = a) → g (i, j, k) = 0) (i j k : Fin n) :
    nopM c a g (i, j, k) = if k = a then -g (i, j, c) else 0 := by
  rw [nopM_apply hca]
  simp [hg i a k (Or.inr rfl), hg i a c (Or.inr rfl), hg a j k (Or.inl rfl),
    hg a j c (Or.inl rfl), hg a a k (Or.inl rfl), hg a a c (Or.inl rfl)]

/-! ## Four lowerings -/

/-- **Four lowerings** into new letters: `a₃ ↦ d` in the dual position, `a₂ ↦ c₂` and
`a₁ ↦ c₁` in the natural positions, and `d ↦ f` in the dual position. -/
theorem lowerM {M : Submodule K (Idx n → K)} (hM : SLInvM M) {a₁ a₂ a₃ c₁ c₂ d f : Fin n}
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (hnew : ∀ m ∈ [c₁, c₂, d, f], m ≠ a₁ ∧ m ≠ a₂ ∧ m ≠ a₃)
    (hc₁₂ : c₁ ≠ c₂) (hc₁d : c₁ ≠ d) (hc₂d : c₂ ≠ d) (hc₁f : c₁ ≠ f) (hc₂f : c₂ ≠ f)
    (hdf : d ≠ f) {y : Idx n → K} (hy : y ∈ M) :
    ∃ h ∈ M, h (c₁, c₂, f) = y (a₁, a₂, a₃) ∧
      ∀ i j k, ¬((i = c₁ ∧ j = c₂ ∨ i = c₂ ∧ j = c₁) ∧ k = f) → h (i, j, k) = 0 := by
  obtain ⟨hc₁a₁, hc₁a₂, hc₁a₃⟩ := hnew c₁ (by simp)
  obtain ⟨hc₂a₁, hc₂a₂, hc₂a₃⟩ := hnew c₂ (by simp)
  obtain ⟨hda₁, hda₂, hda₃⟩ := hnew d (by simp)
  obtain ⟨hfa₁, hfa₂, hfa₃⟩ := hnew f (by simp)
  set z₁ := nopM a₃ d y with hz₁
  set z₂ := nopM c₂ a₂ z₁ with hz₂
  set z₃ := nopM c₁ a₁ z₂ with hz₃
  have v1 : VanM a₃ d z₃ := nopM_keep hc₁a₁ ha₁₃ hc₁d
    (nopM_keep hc₂a₂ ha₂₃ hc₂d (nopM_van (Ne.symm hda₃) y))
  have v2 : VanM c₂ a₂ z₃ := nopM_keep hc₁a₁ (Ne.symm hc₂a₁) hc₁a₂ (nopM_van hc₂a₂ z₁)
  have v3 : VanM c₁ a₁ z₃ := nopM_van hc₁a₁ z₂
  have hfz : ∀ i j k, (i = f ∨ j = f) → z₃ (i, j, k) = 0 := by
    have key : ∀ j k, z₃ (f, j, k) = 0 ∧ z₃ (j, f, k) = 0 := by
      intro j k
      by_cases e1 : j = c₁
      · subst e1
        have h2 : k = a₂ ∨ z₃ (f, j, k) = 0 ∧ z₃ (j, f, k) = 0 := by
          by_cases hk : k = a₂
          · exact Or.inl hk
          · exact Or.inr ⟨v2 _ _ _ (Ne.symm hc₂f) hc₁₂ hk, v2 _ _ _ hc₁₂ (Ne.symm hc₂f) hk⟩
        rcases h2 with rfl | h2
        · exact ⟨v1 _ _ _ hfa₃ hc₁a₃ hda₂.symm,
            v1 _ _ _ hc₁a₃ hfa₃ hda₂.symm⟩
        · exact h2
      · by_cases hk : k = a₁
        · subst hk
          by_cases e2 : j = c₂
          · subst e2
            exact ⟨v1 _ _ _ hfa₃ hc₂a₃ hda₁.symm,
              v1 _ _ _ hc₂a₃ hfa₃ hda₁.symm⟩
          · exact ⟨v2 _ _ _ (Ne.symm hc₂f) e2 ha₁₂, v2 _ _ _ e2 (Ne.symm hc₂f) ha₁₂⟩
        · exact ⟨v3 _ _ _ (Ne.symm hc₁f) e1 hk, v3 _ _ _ e1 (Ne.symm hc₁f) hk⟩
    rintro i j k (rfl | rfl)
    · exact (key j k).1
    · exact (key i k).2
  refine ⟨nopM d f z₃, nopM_mem hM hdf (nopM_mem hM hc₁a₁ (nopM_mem hM hc₂a₂
    (nopM_mem hM (Ne.symm hda₃) hy))), ?_, ?_⟩
  · rw [nopM_iso hdf hfz]
    simp only [↓reduceIte]
    rw [hz₃, nopM_eval1 hc₁a₁ (Ne.symm hc₁₂) hda₁, hz₂,
      nopM_eval2 hc₂a₂ (Ne.symm hc₂a₁) hda₂, hz₁, nopM_eval3 (Ne.symm hda₃) ha₁₃ ha₂₃, neg_neg]
  · intro i j k hijk
    rw [nopM_iso hdf hfz]
    by_cases hk : k = f
    · simp only [hk, ↓reduceIte]
      by_cases hi1 : i = c₁ ∨ j = c₁
      · by_cases hi2 : i = c₂ ∨ j = c₂
        · exfalso
          apply hijk
          refine ⟨?_, hk⟩
          rcases hi1 with rfl | rfl <;> rcases hi2 with h | h
          · exact absurd h hc₁₂
          · exact Or.inl ⟨rfl, h⟩
          · exact Or.inr ⟨h, rfl⟩
          · exact absurd h hc₁₂
        · push Not at hi2
          rw [v2 i j d hi2.1 hi2.2 hda₂, neg_zero]
      · push Not at hi1
        rw [v3 i j d hi1.1 hi1.2 hda₁, neg_zero]
    · simp only [hk, ↓reduceIte]

/-! ## Basic tensors with distinct letters -/

/-- The basic tensor `e_i ⊗ e_j ⊗ e_k^* + s e_j ⊗ e_i ⊗ e_k^*` at `κ = (i, j, k)`. -/
def bm (s : K) (κ : Idx n) : Idx n → K := bv κ + s • bv (κ.2.1, κ.1, κ.2.2)

theorem bm_apply (s : K) (κ ι : Idx n) :
    bm s κ ι = (if ι = κ then 1 else 0) + s * (if ι = (κ.2.1, κ.1, κ.2.2) then 1 else 0) := rfl

theorem actM_perm_bm (σ : Equiv.Perm (Fin n)) (s : K) (κ : Idx n) :
    actM (σ.permMatrix K) (bm s κ) = bm s (pmap σ⁻¹ κ) := by
  simp only [bm, map_add, map_smul, actM_perm_bv]
  rfl

/-- A vector supported on `(c₁, c₂, f)` and `(c₂, c₁, f)`, with the symmetry `s`, is a multiple of
the basic tensor. -/
theorem eq_smul_bm {s : K} {c₁ c₂ f : Fin n} (hc : c₁ ≠ c₂) {h : Idx n → K}
    (hsupp : ∀ i j k, ¬((i = c₁ ∧ j = c₂ ∨ i = c₂ ∧ j = c₁) ∧ k = f) → h (i, j, k) = 0)
    (hs : h (c₂, c₁, f) = s * h (c₁, c₂, f)) : h = h (c₁, c₂, f) • bm s (c₁, c₂, f) := by
  funext ⟨i, j, k⟩
  simp only [Pi.smul_apply, bm_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases H : (i = c₁ ∧ j = c₂ ∨ i = c₂ ∧ j = c₁) ∧ k = f
  · obtain ⟨h1 | h1, rfl⟩ := H
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hc]
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hc, Ne.symm hc, hs]
      ring
  · rw [hsupp i j k H]
    have e1 : ¬(i = c₁ ∧ j = c₂ ∧ k = f) := fun h' => H ⟨Or.inl ⟨h'.1, h'.2.1⟩, h'.2.2⟩
    have e2 : ¬(i = c₂ ∧ j = c₁ ∧ k = f) := fun h' => H ⟨Or.inr ⟨h'.1, h'.2.1⟩, h'.2.2⟩
    simp [e1, e2]

/-- Four new letters. -/
theorem exists_four_new (hn : 8 ≤ n) (a₁ a₂ a₃ : Fin n) :
    ∃ c₁ c₂ d f : Fin n, (∀ m ∈ [c₁, c₂, d, f], m ≠ a₁ ∧ m ≠ a₂ ∧ m ≠ a₃) ∧
      c₁ ≠ c₂ ∧ c₁ ≠ d ∧ c₂ ≠ d ∧ c₁ ≠ f ∧ c₂ ≠ f ∧ d ≠ f := by
  obtain ⟨c₁, h₁⟩ := exists_not_mem [a₁, a₂, a₃] (by simp; omega)
  obtain ⟨c₂, h₂⟩ := exists_not_mem [a₁, a₂, a₃, c₁] (by simp; omega)
  obtain ⟨d, h₃⟩ := exists_not_mem [a₁, a₂, a₃, c₁, c₂] (by simp; omega)
  obtain ⟨f, h₄⟩ := exists_not_mem [a₁, a₂, a₃, c₁, c₂, d] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h₁ h₂ h₃ h₄
  refine ⟨c₁, c₂, d, f, ?_, Ne.symm h₂.2.2.2, Ne.symm h₃.2.2.2.1, Ne.symm h₃.2.2.2.2,
    Ne.symm h₄.2.2.2.1, Ne.symm h₄.2.2.2.2.1, Ne.symm h₄.2.2.2.2.2⟩
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨h₁.1, h₁.2.1, h₁.2.2⟩
  · exact ⟨h₂.1, h₂.2.1, h₂.2.2.1⟩
  · exact ⟨h₃.1, h₃.2.1, h₃.2.2.1⟩
  · exact ⟨h₄.1, h₄.2.1, h₄.2.2.1⟩

/-- **A nonzero value at three distinct letters gives every basic tensor with distinct letters**:
if the `SL_n(K)`-invariant subspace `M` has the symmetry `s` in the natural positions and
contains a vector with a nonzero value at a triple of distinct letters, it contains
`bm s (i, j, k)` for all distinct `i, j, k`. -/
theorem bm_all (hn : 8 ≤ n) {M : Submodule K (Idx n → K)} (hM : SLInvM M) {s : K}
    (hs : ∀ y ∈ M, ∀ i j k, y (j, i, k) = s * y (i, j, k)) {y : Idx n → K} (hy : y ∈ M)
    {a₁ a₂ a₃ : Fin n} (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (hne : y (a₁, a₂, a₃) ≠ 0) :
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → bm s (i, j, k) ∈ M := by
  obtain ⟨c₁, c₂, d, f, hnew, hc₁₂, hc₁d, hc₂d, hc₁f, hc₂f, hdf⟩ := exists_four_new hn a₁ a₂ a₃
  obtain ⟨h, hhM, hval, hsupp⟩ := lowerM hM h₁₂ h₁₃ h₂₃ hnew hc₁₂ hc₁d hc₂d hc₁f hc₂f hdf hy
  have e := eq_smul_bm hc₁₂ hsupp (hs h hhM c₁ c₂ f)
  have hb : bm s (c₁, c₂, f) ∈ M := by
    have hc : h (c₁, c₂, f) ≠ 0 := by rw [hval]; exact hne
    generalize h (c₁, c₂, f) = l at e hc
    have := M.smul_mem l⁻¹ hhM
    rwa [e, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  intro i j k hij hik hjk
  obtain ⟨σ, hσ, ha, hb', hc⟩ := GroupIso.W12Ax.exists_perm3 hn hij hik hjk hc₁₂ hc₁f hc₂f
  have := hM _ (actM_det_perm hσ) _ hb
  rwa [actM_perm_bm, pmap_inv ha hb' hc] at this

end GroupIso.W17Ax
