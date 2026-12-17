import GroupIso.Deg2.R2.ConvLayerSpec
import GroupIso.MatrixGroup.Alternating

/-!
# The conversion: tensor coordinates of the auxiliary permutation modules

Elementary linear algebra for case (iii) of Appendix `rewrite:conversion` (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`):
the auxiliary space `A = F_p^a ⊗ F_p^m` (`Tens`), its augmentation part `P_aug ⊗ M` (`InAug`),
the projection `augL` to it along the last letter, and the coordinates of a direct sum
`R = ⊕_{α < k} A_α` of such spaces (`locE`, `restrE`).

Everything here is proved.
-/

namespace GroupIso.W4Convert

open GroupIso.MatrixGroup Matrix GroupIso.Deg2.R2bStruct

variable {p : ℕ}

/-! ### One auxiliary space -/

section Tensor

variable {a m : ℕ}

/-- Flattening `F_p^a ⊗ F_p^m → F_p^{am}` as a linear map. -/
def flattenL (p a m : ℕ) : Tens p a m →ₗ[ZMod p] (Fin (a * m) → ZMod p) where
  toFun := flattenT
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flattenL_apply (Y : Tens p a m) : flattenL p a m Y = flattenT Y := rfl

/-- The unit tensor `e_l ⊗ e_k`. -/
def tsingle (l : Fin a) (k : Fin m) : Tens p a m := Pi.single l (Pi.single k 1)

theorem tsingle_apply (l l' : Fin a) (k k' : Fin m) :
    (tsingle l k : Tens p a m) l' k' = if l' = l ∧ k' = k then 1 else 0 := by
  unfold tsingle
  by_cases h1 : l' = l
  · subst h1
    by_cases h2 : k' = k
    · subst h2; simp
    · simp [h2]
  · simp [h1]

/-- Every tensor is a combination of unit tensors. -/
theorem tens_eq_sum (Y : Tens p a m) : Y = ∑ l, ∑ k, Y l k • tsingle l k := by
  funext l' k'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tsingle_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single l', Finset.sum_eq_single k']
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp
  · intro l _ hl
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [Ne.symm hl]
  · simp

/-- **The projection to the augmentation part along the last letter**: the coordinates of the
first `a - 1` letters are kept, the last letter gets minus their sum. -/
def augL (p a m : ℕ) : Tens p a m →ₗ[ZMod p] Tens p a m where
  toFun Z := fun l k => if (l : ℕ) + 1 < a then Z l k
    else -∑ l' : Fin a, if (l' : ℕ) + 1 < a then Z l' k else 0
  map_add' Z W := by
    funext l k
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · rw [← neg_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l' _ => ?_
      split_ifs <;> simp
  map_smul' c Z := by
    funext l k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rfl
    · rw [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l' _ => ?_
      split_ifs <;> simp

theorem augL_apply (Z : Tens p a m) (l : Fin a) (k : Fin m) :
    augL p a m Z l k = if (l : ℕ) + 1 < a then Z l k
      else -∑ l' : Fin a, if (l' : ℕ) + 1 < a then Z l' k else 0 := rfl

/-- The last letter. -/
def lastL (ha : 0 < a) : Fin a := ⟨a - 1, by omega⟩

theorem sum_split_last (ha : 0 < a) (g : Fin a → ZMod p) :
    ∑ l, g l = (∑ l : Fin a, if (l : ℕ) + 1 < a then g l else 0) + g (lastL ha) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (lastL ha))]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (lastL ha))]
  rw [ite_eq_right (by simp [lastL]; omega), add_zero]
  refine Finset.sum_congr rfl fun l hl => ?_
  have : (l : ℕ) ≠ a - 1 := fun h => (Finset.mem_erase.1 hl).1 (Fin.ext h)
  rw [ite_eq_left (by omega)]

theorem inAug_augL (ha : 0 < a) (Z : Tens p a m) : InAug (augL p a m Z) := by
  intro k
  rw [sum_split_last ha]
  simp only [augL_apply]
  rw [ite_eq_right (by simp [lastL]; omega)]
  have : ∀ l : Fin a, (if (l : ℕ) + 1 < a then
      (if (l : ℕ) + 1 < a then Z l k else -∑ l' : Fin a, if (l' : ℕ) + 1 < a then Z l' k else 0)
      else 0) = if (l : ℕ) + 1 < a then Z l k else 0 := fun l => by split_ifs <;> rfl
  simp only [this]
  ring

theorem augL_of_inAug (ha : 0 < a) {Z : Tens p a m} (hZ : InAug Z) : augL p a m Z = Z := by
  funext l k
  rw [augL_apply]
  split_ifs with h
  · rfl
  · have hl : l = lastL ha := Fin.ext (by simp [lastL]; omega)
    have := hZ k
    rw [sum_split_last ha] at this
    rw [hl]
    linear_combination -this

theorem augL_augL (ha : 0 < a) (Z : Tens p a m) : augL p a m (augL p a m Z) = augL p a m Z :=
  augL_of_inAug ha (inAug_augL ha Z)

/-- The difference to the projection is supported on the last letter. -/
theorem sub_augL_first (Z : Tens p a m) (l : Fin a) (hl : (l : ℕ) + 1 < a) (k : Fin m) :
    (Z - augL p a m Z) l k = 0 := by
  simp [augL_apply, hl]

theorem augL_tsingle (l : Fin a) (k : Fin m) (ha : 0 < a) :
    augL p a m (tsingle l k) =
      if (l : ℕ) + 1 < a then tsingle l k - tsingle (lastL ha) k else 0 := by
  funext l' k'
  rw [augL_apply]
  split_ifs with h1 h2 h2
  · rw [Pi.sub_apply, Pi.sub_apply]
    simp only [tsingle_apply]
    have : l' ≠ lastL ha := fun h => by rw [h] at h1; simp [lastL] at h1; omega
    simp [this]
  · rw [tsingle_apply, Pi.zero_apply, Pi.zero_apply]
    have : l' ≠ l := fun h => h2 (h ▸ h1)
    simp [this]
  · have hl' : l' = lastL ha := Fin.ext (by simp [lastL]; omega)
    rw [Pi.sub_apply, Pi.sub_apply, hl']
    simp only [tsingle_apply, true_and]
    rw [Finset.sum_eq_single l]
    · have : lastL ha ≠ l := fun h => by rw [← h] at h2; simp [lastL] at h2; omega
      simp [h2, this]
    · intro b _ hb; simp [hb]
    · simp
  · have hl' : l' = lastL ha := Fin.ext (by simp [lastL]; omega)
    rw [Pi.zero_apply, Pi.zero_apply]
    simp only [tsingle_apply]
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h3 h4
    · exact absurd (h4.1 ▸ h3) h2
    · rfl
    · rfl

/-- `permTens` preserves the augmentation part. -/
theorem inAug_permTens {π : Equiv.Perm (Fin a)} {μ : Matrix (Fin m) (Fin m) (ZMod p)}
    {Y : Tens p a m} (hY : InAug Y) : InAug (permTens π μ Y) := by
  intro k
  unfold permTens
  have : (∑ j, (μ *ᵥ Y (π.symm j)) k) = (μ *ᵥ ∑ j, Y (π.symm j)) k := by
    rw [Matrix.mulVec_sum, Finset.sum_apply]
  rw [this]
  have h0 : ∑ j, Y (π.symm j) = 0 := by
    rw [Equiv.sum_comp π.symm Y]
    funext k'
    rw [Finset.sum_apply]
    exact hY k'
  rw [h0, Matrix.mulVec_zero, Pi.zero_apply]

end Tensor

/-! ### Direct sums of auxiliary spaces -/

section Layout

variable (a m : ℕ → ℕ)

/-- The offset `Σ_{β < α} a_β m_β` of the summand `α`. -/
def oo (α : ℕ) : ℕ := ∑ β ∈ Finset.range α, a β * m β

theorem oo_succ (α : ℕ) : oo a m (α + 1) = oo a m α + a α * m α := Finset.sum_range_succ _ _

theorem oo_mono {α β : ℕ} (h : α ≤ β) : oo a m α ≤ oo a m β :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

theorem oo_add_le {α k : ℕ} (h : α < k) : oo a m α + a α * m α ≤ oo a m k := by
  rw [← oo_succ]; exact oo_mono a m h

variable (n : ℕ)

/-- The coordinate embedding of the summand `α` into `F_p^n`. -/
noncomputable def locE (α : ℕ) : Tens p (a α) (m α) →ₗ[ZMod p] (Fin n → ZMod p) :=
  (embed n (oo a m α) (a α * m α)).comp (flattenL p (a α) (m α))

/-- The coordinates of the summand `α` of a vector of `F_p^n`. -/
def restrE (α : ℕ) : (Fin n → ZMod p) →ₗ[ZMod p] Tens p (a α) (m α) where
  toFun x := fun l k => if h : oo a m α + (finProdFinEquiv (l, k) : ℕ) < n then x ⟨_, h⟩ else 0
  map_add' x y := by funext l k; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by funext l k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

variable {a m n}

theorem locE_apply (α : ℕ) (Y : Tens p (a α) (m α)) (c : Fin n) :
    locE a m n α Y c = if h : oo a m α ≤ c ∧ (c : ℕ) < oo a m α + a α * m α then
      flattenT Y ⟨c - oo a m α, by omega⟩ else 0 := rfl

theorem flattenT_apply' {a' m' : ℕ} (Y : Tens p a' m') (l : Fin a') (k : Fin m') :
    flattenT Y (finProdFinEquiv (l, k)) = Y l k := by
  simp [flattenT]

theorem restrE_locE_self {k : ℕ} (hn : oo a m k = n) {α : ℕ} (hα : α < k)
    (Y : Tens p (a α) (m α)) : restrE a m n α (locE a m n α Y) = Y := by
  have hle := oo_add_le a m hα
  funext l k'
  have hlt : (finProdFinEquiv (l, k') : ℕ) < a α * m α := (finProdFinEquiv (l, k')).2
  have hlt2 := hlt
  rw [finProdFinEquiv_apply_val] at hlt2
  simp only [restrE, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_left (by omega), locE_apply, dite_eq_left ⟨by simp, by simp; omega⟩]
  simp only [add_tsub_cancel_left]
  exact flattenT_apply' Y l k'

theorem restrE_locE_ne {k : ℕ} (hn : oo a m k = n) {α β : ℕ} (hα : α < k) (hβ : β < k)
    (hne : α ≠ β) (Y : Tens p (a α) (m α)) : restrE a m n β (locE a m n α Y) = 0 := by
  have hleα := oo_add_le a m hα
  have hleβ := oo_add_le a m hβ
  funext l k'
  have hlt : (finProdFinEquiv (l, k') : ℕ) < a β * m β := (finProdFinEquiv (l, k')).2
  have hlt2 := hlt
  rw [finProdFinEquiv_apply_val] at hlt2
  simp only [restrE, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  rw [dite_eq_left (by omega), locE_apply, dite_eq_right]
  simp only [not_and_or, not_le, not_lt]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · right
    have := oo_add_le a m h
    have := oo_mono a m (show α + 1 ≤ β by omega)
    rw [oo_succ] at this
    omega
  · left
    have := oo_mono a m (show β + 1 ≤ α by omega)
    rw [oo_succ] at this
    omega

/-- **Every vector is the sum of its summands.** -/
theorem eq_sum_locE {k : ℕ} (hn : oo a m k = n) (x : Fin n → ZMod p) :
    x = ∑ α : Fin k, locE a m n α (restrE a m n α x) := by
  funext c
  rw [Finset.sum_apply]
  -- the summand containing `c`
  have hc : (c : ℕ) < oo a m k := hn ▸ c.2
  obtain ⟨α, hαk, h1, h2⟩ : ∃ α < k, oo a m α ≤ c ∧ (c : ℕ) < oo a m α + a α * m α := by
    clear hn
    induction k with
    | zero => simp [oo] at hc
    | succ k ih =>
      by_cases h : (c : ℕ) < oo a m k
      · obtain ⟨α, hα, h1, h2⟩ := ih h
        exact ⟨α, by omega, h1, h2⟩
      · rw [oo_succ] at hc
        exact ⟨k, by omega, by omega, hc⟩
  rw [Finset.sum_eq_single ⟨α, hαk⟩]
  · rw [locE_apply, dite_eq_left ⟨h1, h2⟩]
    simp only [restrE, LinearMap.coe_mk, AddHom.coe_mk, flattenT]
    have e : oo a m α + ((finProdFinEquiv ((finProdFinEquiv.symm
        ⟨(c : ℕ) - oo a m α, by omega⟩ : Fin (a α) × Fin (m α)).1,
          (finProdFinEquiv.symm ⟨(c : ℕ) - oo a m α, by omega⟩ : Fin (a α) × Fin (m α)).2) :
          Fin (a α * m α)) : ℕ) = c := by
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
      simp; omega
    rw [dite_eq_left (by rw [e]; exact c.2)]
    congr 1
    exact Fin.ext e.symm
  · intro β _ hβ
    rw [locE_apply, dite_eq_right]
    intro ⟨h3, h4⟩
    apply hβ
    ext
    simp only
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := oo_mono a m (show (β : ℕ) + 1 ≤ α by omega)
      rw [oo_succ] at this
      omega
    · have := oo_mono a m (show α + 1 ≤ (β : ℕ) by omega)
      rw [oo_succ] at this
      omega
  · simp

end Layout

end GroupIso.W4Convert
