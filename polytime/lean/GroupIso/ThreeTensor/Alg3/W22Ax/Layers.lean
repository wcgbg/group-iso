import GroupIso.ThreeTensor.Alg3.W22Ax.AltS
import GroupIso.ThreeTensor.Alg3.W16Ax.Pos2
import GroupIso.ThreeTensor.Alg3.W17Ax.SimpleA

/-!
# The layers of the cubes as subspaces

* `lam3_eq_alt`, `lam2_eq_alt`: in characteristic `3`, resp. `2`, the image of the alternating
  insertion `Λ³V → V^{⊗3}` of `W16Ax` (`Lam3`, `Lam2`) is the space of alternating tensors
  `GroupIso.W18Ax.Alt` (`cubic:ternary-pure-powers`, `cubic:binary-pure-powers`);
* `SUInvM`: invariance under `SU(σ, Hs ι)` on the mixed product `V ⊗ V ⊗ V^*`;
* the layers `KA`, `AA`, `Kp`, `Ap` of the mixed product (`W12Ax`, `W17Ax`) are invariant under
  every invertible matrix (`con_actM_u`, `insS_actM_u`; the versions of `W12Ax` assume
  determinant one).

Helpers for the special unitary cubes over `F_4` and `F_9`. All proved.
-/

namespace GroupIso.W22Ax

open GroupIso.W11Ax GroupIso.W12Ax GroupIso.W14Ax Matrix

variable {K : Type} [Field K] {n : ℕ}

/-- A subspace of the mixed product invariant under `SU(σ, Hs ι)`. -/
def SUInvM (σ : K ≃+* K) (ι : Fin n → Fin n) (Y : Submodule K (Idx n → K)) : Prop :=
  ∀ h, UG σ ι h → ∀ y ∈ Y, actM h y ∈ Y

/-! ## The alternating tensors -/

theorem lam3_eq_alt (h3 : (3 : K) = 0) :
    (W16Ax.Lam3 : Submodule K (Idx n → K)) = (W18Ax.Alt : Submodule K (I3 (Fin n) → K)) := by
  have h2 : (2 : K) ≠ 0 := W16Ax.two_ne_zero_of h3
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    have hg' := W16Ax.mem_Tm3.1 hg
    refine W18Ax.mem_Alt.2 ⟨fun i j k => ?_, fun i j k => ?_, fun i j => ?_⟩
    · rw [W16Ax.cyc_apply, W16Ax.cyc_apply, hg' i j k, hg' j k i, hg' k i j]; ring
    · simp only [W16Ax.cyc_apply]; ring
    · simp only [W16Ax.cyc_apply]
      have e1 : g (i, j, j) = 0 := by
        have := hg' i j j
        have h' : (2 : K) * g (i, j, j) = 0 := by linear_combination this
        exact (mul_eq_zero.1 h').resolve_left h2
      rw [e1, hg' j i j]; ring
  · intro f hf
    obtain ⟨h1, h2', -⟩ := W18Ax.mem_Alt.1 hf
    exact W16Ax.alt3_le_lam3 h3 (W16Ax.mem_Alt3.2 ⟨h1, fun i j k => (h2' i j k)⟩)

theorem lam2_eq_alt (h2 : (2 : K) = 0) :
    (W16Ax.Lam2 : Submodule K (Idx n → K)) = (W18Ax.Alt : Submodule K (I3 (Fin n) → K)) := by
  have neg : ∀ x : K, -x = x := fun x => by linear_combination -x * h2
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    refine W18Ax.mem_Alt.2 ⟨fun i j k => ?_, fun i j k => ?_, fun i j => ?_⟩
    · simp only [LinearMap.comp_apply, W16Ax.ps2, LinearMap.add_apply, LinearMap.id_apply,
        Pi.add_apply, W16Ax.sw_apply, neg]
      ring
    · simp only [LinearMap.comp_apply, W16Ax.ps2, LinearMap.add_apply, LinearMap.id_apply,
        Pi.add_apply, W16Ax.sw_apply, W16Ax.cyc_apply]
      ring
    · simp only [LinearMap.comp_apply, W16Ax.ps2, LinearMap.add_apply, LinearMap.id_apply,
        Pi.add_apply, W16Ax.sw_apply]
      linear_combination (W16Ax.cyc g (i, j, j)) * h2
  · intro f hf
    obtain ⟨h1, h2', h3⟩ := W18Ax.mem_Alt.1 hf
    refine W16Ax.gamZero_le_lam2 (W16Ax.mem_Gam3.2 ⟨fun i j k => ?_, fun i j k => h2' i j k⟩)
      fun i j => ?_
    · rw [h1, neg]
    · rw [h2' i j i, h2' j i i, h3]

/-! ## Invariance of the mixed layers under invertible matrices -/

theorem sum_hD_u {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (a b : Fin n) :
    ∑ m, h m a * h⁻¹ b m = if a = b then 1 else 0 := by
  have := congrFun (congrFun (Matrix.nonsing_inv_mul h hh) b) a
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  calc ∑ m, h m a * h⁻¹ b m = ∑ j, h⁻¹ b j * h j a := Finset.sum_congr rfl fun m _ => mul_comm _ _
    _ = _ := this
    _ = _ := by
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]

theorem sum_hD_u' {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (a b : Fin n) :
    ∑ m, h a m * h⁻¹ m b = if a = b then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mul_nonsing_inv h hh) a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  exact this

theorem con_actM_u {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (f : Idx n → K) :
    con (actM h f) = h *ᵥ con f := by
  have : con ∘ₗ actM h = (Matrix.mulVecLin h) ∘ₗ (con : (Idx n → K) →ₗ[K] _) := by
    refine lin_ext fun κ => ?_
    funext l
    obtain ⟨a, b, c⟩ := κ
    simp only [LinearMap.comp_apply, con_apply, actM_single, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct]
    simp_rw [← Finset.mul_sum]
    rw [sum_hD_u hh]
    simp_rw [← con_apply, con_bv]
    simp only [mul_ite, mul_one, mul_zero]
    by_cases hbc : b = c <;> simp [hbc]
  exact congrFun (congrArg DFunLike.coe this) f

theorem insS_actM_u {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (s : K) (v : Fin n → K) :
    actM h (insS s v) = insS s (h *ᵥ v) := by
  funext ⟨i, j, k⟩
  simp only [actM_apply', insS_apply, Matrix.mulVec, dotProduct]
  have e3 : ∀ k₁ k₂, ∑ k₃, h⁻¹ k₃ k * (v k₁ * (if k₂ = k₃ then 1 else 0) +
      s * ((if k₁ = k₃ then 1 else 0) * v k₂)) =
      v k₁ * h⁻¹ k₂ k + s * (h⁻¹ k₁ k * v k₂) := by
    intro k₁ k₂
    simp [mul_add, Finset.sum_add_distrib, mul_ite, ite_mul, Finset.sum_ite_eq]
    ring
  simp_rw [e3]
  have e2 : ∀ k₁, ∑ k₂, h j k₂ * (v k₁ * h⁻¹ k₂ k + s * (h⁻¹ k₁ k * v k₂)) =
      v k₁ * (if j = k then 1 else 0) + s * (h⁻¹ k₁ k * ∑ k₂, h j k₂ * v k₂) := by
    intro k₁
    rw [← sum_hD_u' hh j k, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  simp_rw [e2]
  rw [← sum_hD_u' hh i k]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k₁ _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    ring

/-- A subspace of the mixed product invariant under every invertible matrix. -/
def UInvM (M : Submodule K (Idx n → K)) : Prop :=
  ∀ h : Matrix (Fin n) (Fin n) K, IsUnit h.det → ∀ f ∈ M, actM h f ∈ M

theorem UInvM.inf {M M' : Submodule K (Idx n → K)} (h₁ : UInvM M) (h₂ : UInvM M') :
    UInvM (M ⊓ M') := fun h hh f hf => ⟨h₁ h hh f hf.1, h₂ h hh f hf.2⟩

theorem uInvM_ker : UInvM (LinearMap.ker (con : (Idx n → K) →ₗ[K] _)) := fun h hh f hf => by
  rw [LinearMap.mem_ker] at hf ⊢
  rw [con_actM_u hh, hf, Matrix.mulVec_zero]

theorem uInvM_range (s : K) : UInvM (LinearMap.range (insS (n := n) s)) := fun h hh f hf => by
  obtain ⟨v, rfl⟩ := hf
  exact ⟨h *ᵥ v, (insS_actM_u hh s v).symm⟩

theorem uInvM_Tp : UInvM (Tp : Submodule K (Idx n → K)) := fun h _ f hf => by
  rw [mem_Tp] at hf ⊢
  rw [swp_actM, hf]

theorem uInvM_AltM : UInvM (W17Ax.Alt : Submodule K (Idx n → K)) := fun h _ f hf => by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨actM h g, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, swp_actM]

theorem uInvM_Kp : UInvM (Kp : Submodule K (Idx n → K)) := uInvM_Tp.inf uInvM_ker
theorem uInvM_Ap : UInvM (Ap : Submodule K (Idx n → K)) := uInvM_Kp.inf (uInvM_range 1)
theorem uInvM_KA : UInvM (W17Ax.KA : Submodule K (Idx n → K)) := uInvM_AltM.inf uInvM_ker
theorem uInvM_AA : UInvM (W17Ax.AA : Submodule K (Idx n → K)) := uInvM_KA.inf (uInvM_range (-1))

end GroupIso.W22Ax
