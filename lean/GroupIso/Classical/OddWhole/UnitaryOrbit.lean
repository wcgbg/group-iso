import GroupIso.Classical.OddWhole.UnitaryRadSub

/-!
# `family:odd-whole-hom`, special unitary factors: the radical fixes only `E`

Helpers for `unitary_parabolic_index` (`family:odd-whole-hom`), namespace `GroupIso.Classical.P6Unit`:
the action of `GL(ι, K)` on subspaces (`subAct`), the subspace `E` (`Esub`), block extraction
(`blk3_eta`, `blk3_inj`, `blk3_mulVec`), and `eq_Esub_of_stable`: an `m`-dimensional subspace
stable under the elements `u(0, B)` and `u(X, 0)` of the radical is `E`. So the radical fixes
exactly one point of the orbit of `E`; this fixed-point count is the formalization's proof of
"the parabolic index is prime to `p`" (`family:odd-whole-hom`), which the paper states without proof.
-/

namespace GroupIso.Classical.P6Unit

open Matrix

section Action

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `GL(ι, K)` acting on subspaces of `K^ι` by images. -/
@[instance_reducible]
def subAct : MulAction (GL ι K) (Submodule K (ι → K)) where
  smul g W := W.map (Matrix.toLin' (g : Matrix ι ι K))
  one_smul W := by
    show W.map (Matrix.toLin' ((1 : GL ι K) : Matrix ι ι K)) = W
    rw [Units.val_one, Matrix.toLin'_one, Submodule.map_id]
  mul_smul g h W := by
    show W.map (Matrix.toLin' ((g * h : GL ι K) : Matrix ι ι K)) =
      (W.map (Matrix.toLin' (h : Matrix ι ι K))).map (Matrix.toLin' (g : Matrix ι ι K))
    rw [Units.val_mul, Matrix.toLin'_mul, Submodule.map_comp]

end Action

section Blocks

variable {K : Type} [Field K] {m k : ℕ}

theorem blk3_eta (M : Matrix (Idx m k) (Idx m k) K) :
    M = blk3 (fun x y => M (.inl (.inl x)) (.inl (.inl y))) (fun x y => M (.inl (.inl x)) (.inl (.inr y)))
      (fun x y => M (.inl (.inl x)) (.inr y)) (fun x y => M (.inl (.inr x)) (.inl (.inl y)))
      (fun x y => M (.inl (.inr x)) (.inl (.inr y))) (fun x y => M (.inl (.inr x)) (.inr y))
      (fun x y => M (.inr x) (.inl (.inl y))) (fun x y => M (.inr x) (.inl (.inr y)))
      (fun x y => M (.inr x) (.inr y)) := by
  ext x y
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> rfl

theorem blk3_inj {a a' c c' g g' i i' : Matrix (Fin m) (Fin m) K} {b b' h h' : Matrix (Fin m) (Fin k) K}
    {d d' f f' : Matrix (Fin k) (Fin m) K} {e e' : Matrix (Fin k) (Fin k) K}
    (H : blk3 a b c d e f g h i = blk3 a' b' c' d' e' f' g' h' i') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' ∧ h = h' ∧ i = i' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext x y
  · simpa using congrFun (congrFun H (.inl (.inl x))) (.inl (.inl y))
  · simpa using congrFun (congrFun H (.inl (.inl x))) (.inl (.inr y))
  · simpa using congrFun (congrFun H (.inl (.inl x))) (.inr y)
  · simpa using congrFun (congrFun H (.inl (.inr x))) (.inl (.inl y))
  · simpa using congrFun (congrFun H (.inl (.inr x))) (.inl (.inr y))
  · simpa using congrFun (congrFun H (.inl (.inr x))) (.inr y)
  · simpa using congrFun (congrFun H (.inr x)) (.inl (.inl y))
  · simpa using congrFun (congrFun H (.inr x)) (.inl (.inr y))
  · simpa using congrFun (congrFun H (.inr x)) (.inr y)

theorem blk3_zero : (0 : Matrix (Idx m k) (Idx m k) K) = blk3 0 0 0 0 0 0 0 0 0 := by
  ext x y
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> rfl

theorem blk3_mulVec {a c g i : Matrix (Fin m) (Fin m) K} {b h : Matrix (Fin m) (Fin k) K}
    {d f : Matrix (Fin k) (Fin m) K} {e : Matrix (Fin k) (Fin k) K} (v : Idx m k → K) :
    blk3 a b c d e f g h i *ᵥ v =
      Sum.elim (Sum.elim
        (a *ᵥ (fun j => v (.inl (.inl j))) + b *ᵥ (fun j => v (.inl (.inr j))) + c *ᵥ (fun j => v (.inr j)))
        (d *ᵥ (fun j => v (.inl (.inl j))) + e *ᵥ (fun j => v (.inl (.inr j))) + f *ᵥ (fun j => v (.inr j))))
        (g *ᵥ (fun j => v (.inl (.inl j))) + h *ᵥ (fun j => v (.inl (.inr j))) + i *ᵥ (fun j => v (.inr j))) := by
  ext y
  rcases y with (y | y) | y <;> simp [mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]

/-- The vector of `E` with coordinates `x`. -/
def eVec (x : Fin m → K) : Idx m k → K := Sum.elim (Sum.elim x 0) 0

/-- `x ↦ eVec x`, linear. -/
def eLin : (Fin m → K) →ₗ[K] (Idx m k → K) where
  toFun := eVec
  map_add' x y := by ext z; rcases z with (z | z) | z <;> simp [eVec]
  map_smul' c x := by ext z; rcases z with (z | z) | z <;> simp [eVec]

variable (m k K) in
/-- The totally isotropic subspace `E`. -/
def Esub : Submodule K (Idx m k → K) := LinearMap.range (eLin (m := m) (k := k) (K := K))

theorem eLin_injective : Function.Injective (eLin (m := m) (k := k) (K := K)) := by
  intro x y hxy
  funext j
  exact congrFun hxy (.inl (.inl j))

theorem finrank_Esub : Module.finrank K (Esub K m k) = m := by
  rw [Esub, LinearMap.finrank_range_of_inj eLin_injective, Module.finrank_fin_fun]

theorem mem_Esub {v : Idx m k → K} :
    v ∈ Esub K m k ↔ (∀ a, v (.inl (.inr a)) = 0) ∧ ∀ j, v (.inr j) = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun a => rfl, fun j => rfl⟩
  · rintro ⟨hZ, hF⟩
    refine ⟨fun j => v (.inl (.inl j)), ?_⟩
    ext z
    rcases z with (z | z) | z
    · rfl
    · exact (hZ z).symm
    · exact (hF z).symm

theorem eVec_mem (x : Fin m → K) : eVec x ∈ Esub K m k := ⟨x, rfl⟩

theorem single_mulVec' {α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β] (i : α) (j : β)
    (c : K) (v : β → K) : (Matrix.single i j c : Matrix α β K) *ᵥ v = Pi.single i (c * v j) := by
  ext x
  by_cases hx : x = i
  · subst hx; simp [mulVec, dotProduct, Matrix.single_apply]
  · simp [mulVec, dotProduct, hx, Ne.symm hx]

theorem cT_single (σ : K ≃+* K) {α β : Type} [DecidableEq α] [DecidableEq β] (i : α) (j : β)
    (c : K) : cT σ (Matrix.single i j c) = Matrix.single j i (σ c) := by
  ext x y
  simp only [cT_apply, Matrix.single_apply]
  by_cases h : i = y ∧ j = x
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h' : ¬ (j = x ∧ i = y) := fun h' => h ⟨h'.2, h'.1⟩
    simp only [h, h', ite_false, map_zero]

theorem eVec_single (i : Fin m) (c : K) :
    eVec (k := k) (Pi.single i c) = c • eVec (k := k) (Pi.single i (1 : K)) := by
  ext z
  rcases z with (z | z) | z <;> simp [eVec, Pi.single_apply]

/-- **The radical fixes only `E`.** An `m`-dimensional subspace stable under the center
`u(0, B)` (`Bᴴ = -B`) and the elements `u(X, 0)` is `E`. -/
theorem eq_Esub_of_stable (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
    (h2 : (2 : K) ≠ 0) (HZ : Matrix (Fin k) (Fin k) K) (W : Submodule K (Idx m k → K))
    (hW : Module.finrank K W = m)
    (hC : ∀ B : Matrix (Fin m) (Fin m) K, cT σ B = -B → ∀ w ∈ W, centerMat B *ᵥ w ∈ W)
    (hX : ∀ X : Matrix (Fin m) (Fin k) K, ∀ w ∈ W, radMat σ HZ X 0 *ᵥ w ∈ W) :
    W = Esub K m k := by
  classical
  have hfin : Module.finrank K (Esub K m k) = Module.finrank K W := by rw [finrank_Esub, hW]
  -- it suffices that `E ≤ W`
  have hle : (∀ i, eVec (k := k) (Pi.single i (1 : K)) ∈ W) → W = Esub K m k := by
    intro hi
    refine (Submodule.eq_of_le_of_finrank_eq ?_ hfin).symm
    rintro _ ⟨x, rfl⟩
    have : eLin (m := m) (k := k) x = ∑ i, x i • eVec (k := k) (Pi.single i (1 : K)) := by
      ext z
      rcases z with (z | z) | z <;> simp [eLin, eVec, Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact W.sum_mem fun i _ => W.smul_mem _ (hi i)
  -- vectors of `E` obtained from the center and from `u(X, 0)`
  have hCv : ∀ B : Matrix (Fin m) (Fin m) K, cT σ B = -B → ∀ w ∈ W,
      eVec (k := k) (B *ᵥ fun j => w (.inr j)) ∈ W := by
    intro B hB w hw
    have e : eVec (k := k) (B *ᵥ fun j => w (.inr j)) = centerMat B *ᵥ w - w := by
      rw [centerMat, blk3_mulVec]
      ext z
      rcases z with (z | z) | z <;> simp [eVec]
    rw [e]
    exact W.sub_mem (hC B hB w hw) hw
  have hXv : ∀ X : Matrix (Fin m) (Fin k) K, ∀ w ∈ W, (∀ j, w (.inr j) = 0) →
      eVec (k := k) (X *ᵥ fun a => w (.inl (.inr a))) ∈ W := by
    intro X w hw hF
    have hF' : (fun j => w (.inr j)) = 0 := funext hF
    have e : eVec (k := k) (X *ᵥ fun a => w (.inl (.inr a))) = radMat σ HZ X 0 *ᵥ w - w := by
      rw [radMat, blk3_mulVec, hF']
      ext z
      rcases z with (z | z) | z <;> simp [eVec, hF]
    rw [e]
    exact W.sub_mem (hX X w hw) hw
  have hscale : ∀ (i : Fin m) (c : K), c ≠ 0 → eVec (k := k) (Pi.single i c) ∈ W →
      eVec (k := k) (Pi.single i (1 : K)) ∈ W := by
    intro i c hc h
    rw [eVec_single] at h
    have := W.smul_mem c⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  obtain ⟨x₀, hx₀⟩ : ∃ x, σ x ≠ x := by
    by_contra h
    push Not at h
    exact hσ1 (RingEquiv.ext h)
  set δ := x₀ - σ x₀ with hδ
  have hδσ : σ δ = -δ := by rw [hδ, map_sub, hσ]; ring
  have hδ0 : δ ≠ 0 := sub_ne_zero.2 (Ne.symm hx₀)
  by_cases hF : ∃ w ∈ W, ∃ j, w (.inr j) ≠ 0
  · obtain ⟨w, hw, j, hj⟩ := hF
    apply hle
    intro i
    by_cases hij : i = j
    · subst hij
      have hB : cT σ (Matrix.single i i δ) = -Matrix.single i i δ := by
        rw [cT_single, hδσ, Matrix.single_neg]
      have := hCv _ hB w hw
      rw [single_mulVec'] at this
      exact hscale i _ (mul_ne_zero hδ0 hj) this
    · have hB₁ : cT σ (Matrix.single i j (1 : K) - Matrix.single j i 1) =
          -(Matrix.single i j (1 : K) - Matrix.single j i 1) := by
        rw [cT_sub, cT_single, cT_single, map_one, neg_sub]
      have hB₂ : cT σ (Matrix.single i j δ + Matrix.single j i δ) =
          -(Matrix.single i j δ + Matrix.single j i δ) := by
        rw [cT_add, cT_single, cT_single, hδσ, ← Matrix.single_neg, ← Matrix.single_neg]
        abel
      have h₁ := hCv _ hB₁ w hw
      have h₂ := hCv _ hB₂ w hw
      rw [Matrix.sub_mulVec, single_mulVec', single_mulVec'] at h₁
      rw [Matrix.add_mulVec, single_mulVec', single_mulVec'] at h₂
      have hsum := W.add_mem (W.smul_mem δ h₁) h₂
      have e : δ • eVec (k := k) (Pi.single i (1 * w (.inr j)) - Pi.single j (1 * w (.inr i))) +
          eVec (k := k) (Pi.single i (δ * w (.inr j)) + Pi.single j (δ * w (.inr i))) =
          eVec (k := k) (Pi.single i (2 * δ * w (.inr j))) := by
        ext z
        rcases z with (z | z) | z
        · by_cases hzi : z = i
          · subst hzi; simp [eVec, hij]; ring
          · by_cases hzj : z = j
            · subst hzj; simp [eVec, hzi]
            · simp [eVec, hzi, hzj]
        · simp [eVec]
        · simp [eVec]
      rw [e] at hsum
      exact hscale i _ (mul_ne_zero (mul_ne_zero h2 hδ0) hj) hsum
  · push Not at hF
    by_cases hZ : ∃ w ∈ W, ∃ a, w (.inl (.inr a)) ≠ 0
    · obtain ⟨w, hw, a, ha⟩ := hZ
      apply hle
      intro i
      have := hXv (Matrix.single i a (1 : K)) w hw (hF w hw)
      rw [single_mulVec', one_mul] at this
      exact hscale i _ ha this
    · push Not at hZ
      refine Submodule.eq_of_le_of_finrank_eq (fun w hw => ?_) hfin.symm
      rw [mem_Esub]
      exact ⟨hZ w hw, hF w hw⟩

end Blocks

end GroupIso.Classical.P6Unit
