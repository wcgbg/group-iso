import GroupIso.ThreeTensor.Alg3.W18Ax.Pos
import GroupIso.ThreeTensor.Alg3.W14Ax.Weyl

/-!
# Lowering by long root elements on the symplectic cube

For the standard symplectic group `Sp_{2m}(K)` (letters `Lt m`, partner `pt`, `GroupIso.W14Ax`)
acting on the cube `V^{⊗3}` in coordinates, over any field (`F_2` and `F_3` included):

* the long root element `y_a = 1 + E_{aa'}` replaces the letter `a'` by `a`; so `y_a - 1`
  (`nopL a`) produces vectors that vanish at the index triples without the letter `a`
  (`nopL_lacks`), keeps vanishing off a letter `e ≠ a'` (`nopL_keep`), and reads off the value at
  the triple with `a` replaced by `a'` (`nopL_eval1` and companions);
* three such lowerings at letters of distinct classes carry a nonzero value at a triple of
  distinct classes to a vector supported on the arrangements of three letters (`lowerL3`);
* such a vector is a multiple of the basic alternating, resp. symmetric, tensor if it is
  alternating, resp. symmetric (`alt_eq_of_supportL`, `sym_eq_of_supportL`);
* the short root elements `x = 1 + E_{ca} - sg c sg a E_{a'c'}` in coordinates (`kr_xS_apply`
  via `sum_one_add_rv`), and signed permutation matrices move basic tensors (`weyl_altT`).

No weights and no Lie algebra are used, so this holds in characteristic `2` and `3`, where the
truncated exponentials of `GroupIso.W14Ax` do not give the root vectors. Used for the simple layers
of the symplectic cube in characteristic `2` and `3` (`cubic:detection`, the types `ω₃` and
`ω₁ + ω₂` of `(*)`).
-/

namespace GroupIso.W18Ax

open GroupIso.W14Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ## Root elements in coordinates -/

theorem kr_nested {L : Type*} [Fintype L] [DecidableEq L] (M : Matrix L L K) (f : I3 L → K)
    (i j k : L) :
    (kr M M M *ᵥ f) (i, j, k) = ∑ u, M i u * ∑ v, M j v * ∑ t, M k t * f (u, v, t) := by
  rw [kr_apply3L]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun t _ => ?_
  ring

theorem sum_one_add_rv (c a x : Lt m) (F : Lt m → K) :
    ∑ u, (1 + rv c a : Matrix (Lt m) (Lt m) K) x u * F u =
      F x + ((if x = c then F a else 0) - sg c * sg a * (if x = pt a then F (pt c) else 0)) := by
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, sum_rv, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem sum_one_add_lv (a x : Lt m) (F : Lt m → K) :
    ∑ u, (1 + lv a : Matrix (Lt m) (Lt m) K) x u * F u = F x + (if x = a then F (pt a) else 0) := by
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, sum_lv, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The long root element `y_a = 1 + E_{aa'}`. -/
def yL (a : Lt m) : Matrix (Lt m) (Lt m) K := 1 + lv a

/-- The short root element `x_{ca} = 1 + E_{ca} - sg c sg a E_{a'c'}`. -/
def xS (c a : Lt m) : Matrix (Lt m) (Lt m) K := 1 + rv c a

theorem isSp_yL (a : Lt m) : IsSp (yL a : Matrix (Lt m) (Lt m) K) := by
  have := isSp_one_add (isLie_lv (K := K) a) (lv_sq a) 1
  rwa [one_smul] at this

theorem isSp_xS {c a : Lt m} (h : c.1 ≠ a.1) : IsSp (xS c a : Matrix (Lt m) (Lt m) K) := by
  have := isSp_one_add (isLie_rv (K := K) h) (rv_sq h) 1
  rwa [one_smul] at this

theorem kr_yL_apply (a : Lt m) (f : I3 (Lt m) → K) (i j k : Lt m) :
    (kr (yL a) (yL a) (yL a) *ᵥ f) (i, j, k) =
      (f (i, j, k) + (if k = a then f (i, j, pt a) else 0)) +
        (if j = a then f (i, pt a, k) + (if k = a then f (i, pt a, pt a) else 0) else 0) +
      (if i = a then (f (pt a, j, k) + (if k = a then f (pt a, j, pt a) else 0)) +
        (if j = a then f (pt a, pt a, k) + (if k = a then f (pt a, pt a, pt a) else 0) else 0)
        else 0) := by
  rw [kr_nested]
  simp only [yL, sum_one_add_lv]

theorem kr_xS_apply (c a : Lt m) (f : I3 (Lt m) → K) (i j k : Lt m) :
    (kr (xS c a) (xS c a) (xS c a) *ᵥ f) (i, j, k) =
      ∑ u, (1 + rv c a : Matrix (Lt m) (Lt m) K) i u *
        ∑ v, (1 + rv c a : Matrix (Lt m) (Lt m) K) j v *
          ∑ t, (1 + rv c a : Matrix (Lt m) (Lt m) K) k t * f (u, v, t) := by
  rw [kr_nested]
  rfl

/-! ## Lowering -/

/-- The letter `c` occurs in the index triple. -/
def HasL (c : Lt m) (ι : I3 (Lt m)) : Prop := ι.1 = c ∨ ι.2.1 = c ∨ ι.2.2 = c

/-- `g` vanishes at the index triples without the letter `c`. -/
def VOffL (c : Lt m) (g : I3 (Lt m) → K) : Prop := ∀ ι, ¬HasL c ι → g ι = 0

/-- `y_a - 1` on the cube. -/
noncomputable def nopL (a : Lt m) (f : I3 (Lt m) → K) : I3 (Lt m) → K :=
  kr (yL a) (yL a) (yL a) *ᵥ f - f

theorem nopL_mem {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) (a : Lt m)
    {f : I3 (Lt m) → K} (hf : f ∈ Y) : nopL a f ∈ Y :=
  Y.sub_mem (hY _ (isSp_yL a) f hf) hf

theorem nopL_lacks (a : Lt m) (f : I3 (Lt m) → K) : VOffL a (nopL a f) := by
  rintro ⟨i, j, k⟩ h
  simp only [HasL, not_or] at h
  simp [nopL, kr_yL_apply, h.1, h.2.1, h.2.2]

theorem nopL_keep {a e : Lt m} (hae : pt a ≠ e) {f : I3 (Lt m) → K} (hf : VOffL e f) :
    VOffL e (nopL a f) := by
  rintro ⟨i, j, k⟩ h
  simp only [HasL, not_or] at h
  obtain ⟨hi, hj, hk⟩ := h
  have z : ∀ x y z : Lt m, x ≠ e → y ≠ e → z ≠ e → f (x, y, z) = 0 := fun x y z hx hy hz =>
    hf _ (by simp only [HasL, not_or]; exact ⟨hx, hy, hz⟩)
  simp only [nopL, Pi.sub_apply, kr_yL_apply]
  rw [z i j k hi hj hk, z i j _ hi hj hae, z i _ k hi hae hk, z i _ _ hi hae hae,
    z _ j k hae hj hk, z _ j _ hae hj hae, z _ _ k hae hae hk, z _ _ _ hae hae hae]
  simp

theorem nopL_eval1 {a j k : Lt m} (hj : j ≠ a) (hk : k ≠ a) (f : I3 (Lt m) → K) :
    nopL a f (a, j, k) = f (pt a, j, k) := by
  simp [nopL, kr_yL_apply, hj, hk]

theorem nopL_eval2 {a i k : Lt m} (hi : i ≠ a) (hk : k ≠ a) (f : I3 (Lt m) → K) :
    nopL a f (i, a, k) = f (i, pt a, k) := by
  simp [nopL, kr_yL_apply, hi, hk]

theorem nopL_eval3 {a i j : Lt m} (hi : i ≠ a) (hj : j ≠ a) (f : I3 (Lt m) → K) :
    nopL a f (i, j, a) = f (i, j, pt a) := by
  simp [nopL, kr_yL_apply, hi, hj]

/-- Letters of distinct classes are distinct and not partners. -/
theorem ne_of_cls {a b : Lt m} (h : a.1 ≠ b.1) : a ≠ b := ne_of_fst_ne h

theorem pt_ne_of_cls {a b : Lt m} (h : a.1 ≠ b.1) : pt a ≠ b := by
  intro e; apply h; rw [← e]; rfl

/-- **Three lowerings** at letters of distinct classes. -/
theorem lowerL3 {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) {c₁ c₂ c₃ : Lt m}
    (h₁₂ : c₁.1 ≠ c₂.1) (h₁₃ : c₁.1 ≠ c₃.1) (h₂₃ : c₂.1 ≠ c₃.1) {f : I3 (Lt m) → K}
    (hf : f ∈ Y) :
    ∃ g ∈ Y, VOffL c₁ g ∧ VOffL c₂ g ∧ VOffL c₃ g ∧ g (c₁, c₂, c₃) = f (pt c₁, pt c₂, pt c₃) := by
  refine ⟨nopL c₁ (nopL c₂ (nopL c₃ f)),
    nopL_mem hY _ (nopL_mem hY _ (nopL_mem hY _ hf)), nopL_lacks _ _,
    nopL_keep (pt_ne_of_cls h₁₂) (nopL_lacks _ _),
    nopL_keep (pt_ne_of_cls h₁₃) (nopL_keep (pt_ne_of_cls h₂₃) (nopL_lacks _ _)), ?_⟩
  rw [nopL_eval1 (ne_of_cls h₁₂).symm (ne_of_cls h₁₃).symm,
    nopL_eval2 (pt_ne_of_cls h₁₂) (ne_of_cls h₂₃).symm,
    nopL_eval3 (pt_ne_of_cls h₁₃) (pt_ne_of_cls h₂₃)]

/-! ## Basic symmetric and alternating tensors -/

section Basic

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The symmetrized pure tensor (sum over the six arrangements). -/
def symT (u v w : L → K) : I3 L → K :=
  t3 u v w + t3 u w v + t3 v u w + t3 v w u + t3 w u v + t3 w v u

/-- The alternating pure tensor (signed sum over the six arrangements). -/
def altT (u v w : L → K) : I3 L → K :=
  t3 u v w - t3 u w v - t3 v u w + t3 v w u + t3 w u v - t3 w v u

omit [DecidableEq L] in
theorem kr_symT (A : Matrix L L K) (u v w : L → K) :
    kr A A A *ᵥ symT u v w = symT (A *ᵥ u) (A *ᵥ v) (A *ᵥ w) := by
  simp only [symT, Matrix.mulVec_add, kr_t3]

omit [DecidableEq L] in
theorem kr_altT (A : Matrix L L K) (u v w : L → K) :
    kr A A A *ᵥ altT u v w = altT (A *ᵥ u) (A *ᵥ v) (A *ᵥ w) := by
  simp only [altT, Matrix.mulVec_add, Matrix.mulVec_sub, kr_t3]

omit [Fintype L] [DecidableEq L] in
theorem symT_add1 (u u' v w : L → K) : symT (u + u') v w = symT u v w + symT u' v w := by
  simp only [symT, t3_add_left, t3_add_mid, t3_add_right]; abel
omit [Fintype L] [DecidableEq L] in
theorem symT_add2 (u v v' w : L → K) : symT u (v + v') w = symT u v w + symT u v' w := by
  simp only [symT, t3_add_left, t3_add_mid, t3_add_right]; abel
omit [Fintype L] [DecidableEq L] in
theorem symT_add3 (u v w w' : L → K) : symT u v (w + w') = symT u v w + symT u v w' := by
  simp only [symT, t3_add_left, t3_add_mid, t3_add_right]; abel
omit [Fintype L] [DecidableEq L] in
theorem symT_smul1 (s : K) (u v w : L → K) : symT (s • u) v w = s • symT u v w := by
  simp only [symT, t3_smul_left, t3_smul_mid, t3_smul_right, smul_add]
omit [Fintype L] [DecidableEq L] in
theorem symT_smul2 (s : K) (u v w : L → K) : symT u (s • v) w = s • symT u v w := by
  simp only [symT, t3_smul_left, t3_smul_mid, t3_smul_right, smul_add]
omit [Fintype L] [DecidableEq L] in
theorem symT_smul3 (s : K) (u v w : L → K) : symT u v (s • w) = s • symT u v w := by
  simp only [symT, t3_smul_left, t3_smul_mid, t3_smul_right, smul_add]
omit [Fintype L] [DecidableEq L] in
theorem symT_swap12 (u v w : L → K) : symT v u w = symT u v w := by simp only [symT]; abel
omit [Fintype L] [DecidableEq L] in
theorem symT_swap23 (u v w : L → K) : symT u w v = symT u v w := by simp only [symT]; abel
omit [Fintype L] [DecidableEq L] in
theorem symT_swap13 (u v w : L → K) : symT w v u = symT u v w := by simp only [symT]; abel

omit [Fintype L] [DecidableEq L] in
theorem altT_add1 (u u' v w : L → K) : altT (u + u') v w = altT u v w + altT u' v w := by
  simp only [altT, t3_add_left, t3_add_mid, t3_add_right]; abel
omit [Fintype L] [DecidableEq L] in
theorem altT_add2 (u v v' w : L → K) : altT u (v + v') w = altT u v w + altT u v' w := by
  simp only [altT, t3_add_left, t3_add_mid, t3_add_right]; abel
omit [Fintype L] [DecidableEq L] in
theorem altT_add3 (u v w w' : L → K) : altT u v (w + w') = altT u v w + altT u v w' := by
  simp only [altT, t3_add_left, t3_add_mid, t3_add_right]; abel
omit [Fintype L] [DecidableEq L] in
theorem altT_smul1 (s : K) (u v w : L → K) : altT (s • u) v w = s • altT u v w := by
  simp only [altT, t3_smul_left, t3_smul_mid, t3_smul_right, smul_add, smul_sub]
omit [Fintype L] [DecidableEq L] in
theorem altT_smul2 (s : K) (u v w : L → K) : altT u (s • v) w = s • altT u v w := by
  simp only [altT, t3_smul_left, t3_smul_mid, t3_smul_right, smul_add, smul_sub]
omit [Fintype L] [DecidableEq L] in
theorem altT_smul3 (s : K) (u v w : L → K) : altT u v (s • w) = s • altT u v w := by
  simp only [altT, t3_smul_left, t3_smul_mid, t3_smul_right, smul_add, smul_sub]
omit [Fintype L] [DecidableEq L] in
theorem altT_swap12 (u v w : L → K) : altT v u w = -altT u v w := by simp only [altT]; abel
omit [Fintype L] [DecidableEq L] in
theorem altT_swap23 (u v w : L → K) : altT u w v = -altT u v w := by simp only [altT]; abel
omit [Fintype L] [DecidableEq L] in
theorem altT_swap13 (u v w : L → K) : altT w v u = -altT u v w := by simp only [altT]; abel
omit [Fintype L] [DecidableEq L] in
theorem altT_rep12 (u w : L → K) : altT u u w = 0 := by simp only [altT]; abel
omit [Fintype L] [DecidableEq L] in
theorem altT_rep23 (u v : L → K) : altT u v v = 0 := by simp only [altT]; abel
omit [Fintype L] [DecidableEq L] in
theorem altT_rep13 (u v : L → K) : altT u v u = 0 := by simp only [altT]; abel

omit [Fintype L] in
theorem t3_ev_apply (x y z i j k : L) :
    t3 (ev x : L → K) (ev y) (ev z) (i, j, k) =
      if i = x ∧ j = y ∧ k = z then 1 else 0 := by
  simp only [t3_apply, ev, Pi.single_apply]
  by_cases h1 : i = x <;> by_cases h2 : j = y <;> by_cases h3 : k = z <;> simp [h1, h2, h3]

omit [Fintype L] [DecidableEq L] in
theorem altT_mem (u v w : L → K) : altT u v w ∈ Alt := by
  refine mem_Alt.2 ⟨fun i j k => ?_, fun i j k => ?_, fun i j => ?_⟩ <;>
    simp only [altT, Pi.add_apply, Pi.sub_apply, t3_apply] <;> ring

omit [Fintype L] [DecidableEq L] in
theorem symT_mem (u v w : L → K) : symT u v w ∈ Gam := by
  refine mem_Gam.2 ⟨fun i j k => ?_, fun i j k => ?_⟩ <;>
    simp only [symT, Pi.add_apply, t3_apply] <;> ring

end Basic

/-! ## Vectors supported on the arrangements of three letters -/

/-- An index triple containing three distinct letters is one of their six arrangements. -/
theorem hasL3 {c₁ c₂ c₃ : Lt m} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃)
    {ι : I3 (Lt m)} (h₁ : HasL c₁ ι) (h₂ : HasL c₂ ι) (h₃ : HasL c₃ ι) :
    ι = (c₁, c₂, c₃) ∨ ι = (c₁, c₃, c₂) ∨ ι = (c₂, c₁, c₃) ∨ ι = (c₂, c₃, c₁) ∨
      ι = (c₃, c₁, c₂) ∨ ι = (c₃, c₂, c₁) := by
  obtain ⟨i, j, k⟩ := ι
  simp only [HasL] at h₁ h₂ h₃
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    rcases h₃ with rfl | rfl | rfl <;> simp_all

/-- **An alternating tensor supported on the arrangements of three distinct letters** is a
multiple of the basic alternating tensor. -/
theorem alt_eq_of_supportL {c₁ c₂ c₃ : Lt m} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃)
    {g : I3 (Lt m) → K} (hg : g ∈ Alt) (v₁ : VOffL c₁ g) (v₂ : VOffL c₂ g) (v₃ : VOffL c₃ g) :
    g = g (c₁, c₂, c₃) • altT (ev c₁) (ev c₂) (ev c₃) := by
  funext ι
  by_cases e₁ : HasL c₁ ι
  · by_cases e₂ : HasL c₂ ι
    · by_cases e₃ : HasL c₃ ι
      · obtain ⟨s1, s2, s3, s4, s5⟩ := alt_vals hg c₁ c₂ c₃
        rcases hasL3 h₁₂ h₁₃ h₂₃ e₁ e₂ e₃ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [altT, t3_ev_apply, h₁₂, h₁₃, h₂₃, Ne.symm h₁₂, Ne.symm h₁₃, Ne.symm h₂₃,
            s1, s2, s3, s4, s5]
      · obtain ⟨i, j, k⟩ := ι
        simp only [HasL, not_or] at e₃
        rw [v₃ _ (by simp only [HasL, not_or]; exact e₃)]
        simp [altT, t3_ev_apply, e₃.1, e₃.2.1, e₃.2.2]
    · obtain ⟨i, j, k⟩ := ι
      simp only [HasL, not_or] at e₂
      rw [v₂ _ (by simp only [HasL, not_or]; exact e₂)]
      simp [altT, t3_ev_apply, e₂.1, e₂.2.1, e₂.2.2]
  · obtain ⟨i, j, k⟩ := ι
    simp only [HasL, not_or] at e₁
    rw [v₁ _ (by simp only [HasL, not_or]; exact e₁)]
    simp [altT, t3_ev_apply, e₁.1, e₁.2.1, e₁.2.2]

/-- **A symmetric tensor supported on the arrangements of three distinct letters** is a multiple
of the basic symmetric tensor. -/
theorem sym_eq_of_supportL {c₁ c₂ c₃ : Lt m} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃)
    {g : I3 (Lt m) → K} (hg : g ∈ Gam) (v₁ : VOffL c₁ g) (v₂ : VOffL c₂ g) (v₃ : VOffL c₃ g) :
    g = g (c₁, c₂, c₃) • symT (ev c₁) (ev c₂) (ev c₃) := by
  funext ι
  by_cases e₁ : HasL c₁ ι
  · by_cases e₂ : HasL c₂ ι
    · by_cases e₃ : HasL c₃ ι
      · obtain ⟨s1, s2, s3, s4, s5⟩ := gam_vals hg c₁ c₂ c₃
        rcases hasL3 h₁₂ h₁₃ h₂₃ e₁ e₂ e₃ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [symT, t3_ev_apply, h₁₂, h₁₃, h₂₃, Ne.symm h₁₂, Ne.symm h₁₃, Ne.symm h₂₃,
            s1, s2, s3, s4, s5]
      · obtain ⟨i, j, k⟩ := ι
        simp only [HasL, not_or] at e₃
        rw [v₃ _ (by simp only [HasL, not_or]; exact e₃)]
        simp [symT, t3_ev_apply, e₃.1, e₃.2.1, e₃.2.2]
    · obtain ⟨i, j, k⟩ := ι
      simp only [HasL, not_or] at e₂
      rw [v₂ _ (by simp only [HasL, not_or]; exact e₂)]
      simp [symT, t3_ev_apply, e₂.1, e₂.2.1, e₂.2.2]
  · obtain ⟨i, j, k⟩ := ι
    simp only [HasL, not_or] at e₁
    rw [v₁ _ (by simp only [HasL, not_or]; exact e₁)]
    simp [symT, t3_ev_apply, e₁.1, e₁.2.1, e₁.2.2]

/-! ## Moving basic tensors -/

theorem mem_of_smul_memL {Y : Submodule K (I3 (Lt m) → K)} {s : K} (hs : s ≠ 0)
    {y : I3 (Lt m) → K} (h : s • y ∈ Y) : y ∈ Y := by
  have := Y.smul_mem s⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at this

/-- **Signed permutation matrices move basic alternating tensors** between triples of letters of
distinct classes. -/
theorem weyl_altT {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) {a₁ a₂ a₃ b₁ b₂ b₃ : Lt m}
    (h₁₂ : a₁.1 ≠ a₂.1) (h₁₃ : a₁.1 ≠ a₃.1) (h₂₃ : a₂.1 ≠ a₃.1) (h₁₂' : b₁.1 ≠ b₂.1)
    (h₁₃' : b₁.1 ≠ b₃.1) (h₂₃' : b₂.1 ≠ b₃.1) (h : altT (ev a₁) (ev a₂) (ev a₃) ∈ Y) :
    altT (ev b₁ : Lt m → K) (ev b₂) (ev b₃) ∈ Y := by
  obtain ⟨W, hW, s₁, s₂, s₃, hs₁, hs₂, hs₃, e₁, e₂, e₃⟩ :=
    exists_weyl3 (K := K) h₁₂ h₁₃ h₂₃ h₁₂' h₁₃' h₂₃'
  have := hY W hW _ h
  rw [kr_altT, e₁, e₂, e₃, altT_smul1, altT_smul2, altT_smul3, smul_smul, smul_smul] at this
  exact mem_of_smul_memL (mul_ne_zero (mul_ne_zero hs₁ hs₂) hs₃) this

/-- **Signed permutation matrices move basic symmetric tensors.** -/
theorem weyl_symT {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) {a₁ a₂ a₃ b₁ b₂ b₃ : Lt m}
    (h₁₂ : a₁.1 ≠ a₂.1) (h₁₃ : a₁.1 ≠ a₃.1) (h₂₃ : a₂.1 ≠ a₃.1) (h₁₂' : b₁.1 ≠ b₂.1)
    (h₁₃' : b₁.1 ≠ b₃.1) (h₂₃' : b₂.1 ≠ b₃.1) (h : symT (ev a₁) (ev a₂) (ev a₃) ∈ Y) :
    symT (ev b₁ : Lt m → K) (ev b₂) (ev b₃) ∈ Y := by
  obtain ⟨W, hW, s₁, s₂, s₃, hs₁, hs₂, hs₃, e₁, e₂, e₃⟩ :=
    exists_weyl3 (K := K) h₁₂ h₁₃ h₂₃ h₁₂' h₁₃' h₂₃'
  have := hY W hW _ h
  rw [kr_symT, e₁, e₂, e₃, symT_smul1, symT_smul2, symT_smul3, smul_smul, smul_smul] at this
  exact mem_of_smul_memL (mul_ne_zero (mul_ne_zero hs₁ hs₂) hs₃) this

/-! ## Root elements on basis vectors -/

theorem xS_ev_a {c a : Lt m} (h : c.1 ≠ a.1) :
    (xS c a : Matrix (Lt m) (Lt m) K) *ᵥ ev a = ev a + ev c := by
  rw [xS, Matrix.add_mulVec, Matrix.one_mulVec, rv_ev_b h]

theorem xS_ev_pta {c a : Lt m} (h : c.1 ≠ a.1) :
    (xS c a : Matrix (Lt m) (Lt m) K) *ᵥ ev (pt c) = ev (pt c) - (sg c * sg a : K) • ev (pt a) := by
  rw [xS, Matrix.add_mulVec, Matrix.one_mulVec, rv_ev_pta h, sub_eq_add_neg]

theorem xS_ev_other {c a u : Lt m} (h1 : u ≠ a) (h2 : u ≠ pt c) :
    (xS c a : Matrix (Lt m) (Lt m) K) *ᵥ ev u = ev u := by
  rw [xS, Matrix.add_mulVec, Matrix.one_mulVec, rv_ev_other h1 h2, add_zero]

theorem yL_ev_pt (a : Lt m) :
    (yL a : Matrix (Lt m) (Lt m) K) *ᵥ ev (pt a) = ev (pt a) + ev a := by
  rw [yL, Matrix.add_mulVec, Matrix.one_mulVec, lv_ev]
  simp

theorem yL_ev_other {a u : Lt m} (h : u ≠ pt a) :
    (yL a : Matrix (Lt m) (Lt m) K) *ᵥ ev u = ev u := by
  rw [yL, Matrix.add_mulVec, Matrix.one_mulVec, lv_ev]
  simp [h]

end GroupIso.W18Ax
