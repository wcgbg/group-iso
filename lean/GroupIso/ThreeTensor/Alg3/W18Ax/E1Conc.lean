import GroupIso.ThreeTensor.Alg3.W18Ax.E1Half
import GroupIso.ThreeTensor.Alg3.W18Ax.GamPSimple

/-!
# The layer `E1` in characteristic two: concentration and the insertion case

For `Sp_{2m}(K)` (`m ≥ 3`, `2 = 0`) and an invariant subspace `Y ≤ Zp`:

* `conc_E`: a value at three letters of distinct classes gives a basic vector `uT e_x e_y e_z`
  (three long root elements and a signed permutation);
* `ins_caseE`: if no vector of `Y` has such a value, `Y` lies in the image of `insE` (short root
  elements show that the values of `y` are those of `insE μ`, `μ(b) = y(e_k, e_{k'}, b)`).
-/

namespace GroupIso.W18Ax

open GroupIso.W14Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- **A vector of `Zp` supported on the arrangements of three distinct letters** (`2 = 0`). -/
theorem zp_eq_of_support (h2 : (2 : K) = 0) {c₁ c₂ c₃ : Lt m} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃)
    (h₂₃ : c₂ ≠ c₃) {g : I3 (Lt m) → K} (hg : g ∈ (Zp : Submodule K _)) (v₁ : VOffL c₁ g)
    (v₂ : VOffL c₂ g) (v₃ : VOffL c₃ g) :
    g = g (c₁, c₂, c₃) • uT (ev c₂ : Lt m → K) (ev c₁) (ev c₃) +
      g (c₂, c₁, c₃) • uT (ev c₁ : Lt m → K) (ev c₂) (ev c₃) := by
  have hp := mem_Tp.1 hg.1
  have hc := mem_ker_cyc.1 hg.2
  have e3 : g (c₃, c₁, c₂) = g (c₁, c₂, c₃) + g (c₂, c₁, c₃) := by
    have := hc c₁ c₂ c₃
    rw [hp c₂ c₁ c₃] at this
    linear_combination this - (g (c₁, c₂, c₃) + g (c₂, c₁, c₃)) * h2
  funext ι
  by_cases e₁ : HasL c₁ ι
  · by_cases e₂ : HasL c₂ ι
    · by_cases e₃ : HasL c₃ ι
      · rcases hasL3 h₁₂ h₁₃ h₂₃ e₁ e₂ e₃ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [uT, t3_ev_apply, h₁₂, h₁₃, h₂₃, Ne.symm h₁₂, Ne.symm h₁₃, Ne.symm h₂₃,
            hp, e3]
      · obtain ⟨i, j, k⟩ := ι
        simp only [HasL, not_or] at e₃
        rw [v₃ _ (by simp only [HasL, not_or]; exact e₃)]
        simp [uT, t3_ev_apply, e₃.1, e₃.2.1, e₃.2.2]
    · obtain ⟨i, j, k⟩ := ι
      simp only [HasL, not_or] at e₂
      rw [v₂ _ (by simp only [HasL, not_or]; exact e₂)]
      simp [uT, t3_ev_apply, e₂.1, e₂.2.1, e₂.2.2]
  · obtain ⟨i, j, k⟩ := ι
    simp only [HasL, not_or] at e₁
    rw [v₁ _ (by simp only [HasL, not_or]; exact e₁)]
    simp [uT, t3_ev_apply, e₁.1, e₁.2.1, e₁.2.2]

theorem uT_third (h2 : (2 : K) = 0) {L : Type*} [Fintype L] [DecidableEq L] (u v w : L → K) :
    uT w u v = uT v u w + uT u v w := by
  have := uT_cyc h2 u v w
  rw [uT_swap23 v u w] at this
  funext ι
  have e := congrFun this ι
  simp only [Pi.add_apply, Pi.zero_apply] at e ⊢
  linear_combination e - (uT u v w ι + uT v u w ι) * h2

/-- **Signed permutations move the basic vectors `uT`.** -/
theorem weyl_uT {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) {a₁ a₂ a₃ b₁ b₂ b₃ : Lt m}
    (hD : DistC a₁ a₂ a₃) (hD' : DistC b₁ b₂ b₃) (h : uT (ev a₁ : Lt m → K) (ev a₂) (ev a₃) ∈ Y) :
    uT (ev b₁ : Lt m → K) (ev b₂) (ev b₃) ∈ Y := by
  obtain ⟨W, hW, s₁, s₂, s₃, hs₁, hs₂, hs₃, e₁, e₂, e₃⟩ :=
    exists_weyl3 (K := K) hD.1 hD.2.1 hD.2.2 hD'.1 hD'.2.1 hD'.2.2
  have := hY W hW _ h
  rw [kr_uT, e₁, e₂, e₃, uT_smul1, uT_smul2, uT_smul3, smul_smul, smul_smul] at this
  exact mem_of_smul_memL (mul_ne_zero (mul_ne_zero hs₁ hs₂) hs₃) this

/-- **A value at three letters of distinct classes gives a basic vector `uT`** (`2 = 0`). -/
theorem conc_E (h2 : (2 : K) = 0) {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y)
    (hYZ : Y ≤ Zp) {y : I3 (Lt m) → K} (hy : y ∈ Y) {a b c : Lt m} (hD : DistC a b c)
    (hv : y (a, b, c) ≠ 0) : uT (ev (pt c) : Lt m → K) (ev (pt a)) (ev (pt b)) ∈ Y := by
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := hD
  set c₁ := pt a
  set c₂ := pt b
  set c₃ := pt c
  obtain ⟨g, hgY, v₁, v₂, v₃, hval⟩ := lowerL3 hY (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    h₁₂ h₁₃ h₂₃ hy
  rw [pt_pt, pt_pt, pt_pt] at hval
  have n₁₂ : c₁ ≠ c₂ := ne_of_cls h₁₂
  have n₁₃ : c₁ ≠ c₃ := ne_of_cls h₁₃
  have n₂₃ : c₂ ≠ c₃ := ne_of_cls h₂₃
  have hg := zp_eq_of_support h2 n₁₂ n₁₃ n₂₃ (hYZ hgY) v₁ v₂ v₃
  set α := g (c₁, c₂, c₃)
  set β := g (c₂, c₁, c₃)
  have hα : α ≠ 0 := by rw [show α = y (a, b, c) from hval]; exact hv
  have key : uT (ev c₃ : Lt m → K) (ev c₁) (ev c₂) =
      uT (ev c₂ : Lt m → K) (ev c₁) (ev c₃) + uT (ev c₁) (ev c₂) (ev c₃) := uT_third h2 _ _ _
  by_cases hab : α + β = 0
  · have hβ : β = α := by linear_combination hab - α * h2
    rw [hβ, ← smul_add, ← key] at hg
    rw [hg] at hgY
    exact mem_of_smul_memL hα hgY
  · obtain ⟨W, hW, s₁, s₂, s₃, hs₁, hs₂, hs₃, e₁, e₂, e₃⟩ :=
      exists_weyl3 (K := K) (a₁ := c₁) (a₂ := c₂) (a₃ := c₃) (b₁ := c₂) (b₂ := c₁) (b₃ := c₃)
        h₁₂ h₁₃ h₂₃ (Ne.symm h₁₂) h₂₃ h₁₃
    have hS : s₁ * s₂ * s₃ ≠ 0 := mul_ne_zero (mul_ne_zero hs₁ hs₂) hs₃
    have hWg := hY W hW g hgY
    have hWg' : kr W W W *ᵥ g = (s₁ * s₂ * s₃) • (α • uT (ev c₁ : Lt m → K) (ev c₂) (ev c₃) +
        β • uT (ev c₂ : Lt m → K) (ev c₁) (ev c₃)) := by
      conv_lhs => rw [hg]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, kr_uT, kr_uT, e₁, e₂, e₃]
      simp only [uT_smul1, uT_smul2, uT_smul3, smul_smul, smul_add]
      congr 1 <;> congr 1 <;> ring
    have hsum : g + (s₁ * s₂ * s₃)⁻¹ • (kr W W W *ᵥ g) =
        (α + β) • uT (ev c₃ : Lt m → K) (ev c₁) (ev c₂) := by
      rw [hWg', smul_smul, inv_mul_cancel₀ hS, one_smul, key]
      conv_lhs => rw [hg]
      module
    have hmem := Y.add_mem hgY (Y.smul_mem (s₁ * s₂ * s₃)⁻¹ hWg)
    rw [hsum] at hmem
    exact mem_of_smul_memL hab hmem

/-! ## The insertion case -/

/-- A vector of `Zp` (`2 = 0`) vanishing at the triples of distinct classes and at `(a, a, b)`,
`(a, a', b)`, `(a, a, a')` is zero. -/
theorem zp_zero_of (h2 : (2 : K) = 0) {h : I3 (Lt m) → K} (hZ : h ∈ (Zp : Submodule K _))
    (hD : ∀ a b c, DistC a b c → h (a, b, c) = 0) (hB : ∀ a d, a.1 ≠ d.1 → h (a, a, d) = 0)
    (hC : ∀ a d, a.1 ≠ d.1 → h (a, pt a, d) = 0) (hE : ∀ a, h (a, a, pt a) = 0) : h = 0 := by
  have hp := mem_Tp.1 hZ.1
  have hc := mem_ker_cyc.1 hZ.2
  funext ⟨x, y, z⟩
  rw [Pi.zero_apply]
  by_cases hxy : x.1 = y.1
  · rcases eq_or_eq_pt hxy with e | e
    · rw [← e]
      by_cases hz : z.1 = x.1
      · rcases eq_or_eq_pt hz with e2 | e2
        · rw [e2]
          have := hc x x x
          linear_combination this - h (x, x, x) * h2
        · rw [e2]; exact hE x
      · exact hB x z (Ne.symm hz)
    · rw [e]
      by_cases hz : z.1 = y.1
      · rcases eq_or_eq_pt hz with e2 | e2
        · rw [e2]
          have := hc y y (pt y)
          rw [hp y y (pt y), hE y] at this
          linear_combination this
        · rw [e2, hp (pt y) (pt y) y]
          have := hE (pt y)
          rwa [pt_pt] at this
      · have := hC (pt y) z (fun e' => hz (e'.symm.trans rfl))
        rwa [pt_pt] at this
  · by_cases hxz : x.1 = z.1
    · rcases eq_or_eq_pt hxz with e | e
      · have hzy : z.1 ≠ y.1 := e ▸ hxy
        rw [e, hp z z y]; exact hB z y hzy
      · have hzy : (pt z).1 ≠ y.1 := e ▸ hxy
        rw [e, hp (pt z) z y]
        have := hC (pt z) y hzy
        rwa [pt_pt] at this
    · by_cases hyz : y.1 = z.1
      · rcases eq_or_eq_pt hyz with e | e
        · rw [e]
          have := hc x z z
          rw [hp z x z] at this
          linear_combination this - h (z, x, z) * h2
        · rw [e]
          have := hc z (pt z) x
          have h3 := hC (pt z) x (fun h' => hxz (h'.symm.trans rfl))
          rw [pt_pt] at h3
          rw [hC z x (fun h' => hxz h'.symm), hp x (pt z) z, hp (pt z) z x, h3] at this
          linear_combination this
      · exact hD x y z ⟨hxy, hxz, hyz⟩

end GroupIso.W18Ax
