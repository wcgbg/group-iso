import GroupIso.ThreeTensor.Alg3.W12Ax.MAct

/-!
# Position swap, contraction and insertions on `V ⊗ V ⊗ V^*`

The equivariant maps of the mixed product `V ⊗ V ⊗ V^*` of `SL_n(K)` in coordinates
(`MAct.lean`) used to split it into actual submodules (`cubic:mixed-powers`: "split the two
natural positions by `(1 ± (12))/2`"):

* the swap `swp` of the two natural positions, its symmetric and alternating subspaces `Tp`, `Tm`
  and the projection `pm = (1 - (12))/2` onto `Tm` along `Tp`;
* the contraction `con` of the second natural position with the dual position, `V ⊗ V ⊗ V^* → V`,
  and the kernels `Kp = Tp ∩ ker con`, `Km = Tm ∩ ker con`;
* the insertions `insP v = Σ_k (v ⊗ e_k + e_k ⊗ v) ⊗ e_k^*` and
  `insM v = Σ_k (v ⊗ e_k - e_k ⊗ v) ⊗ e_k^*` of `V`, and `Ap = Kp ∩ im insP`,
  `Am = Km ∩ im insM` (zero unless `n ≡ ∓1 (mod p)`).

All of them commute with `actM h` for `det h = 1`.
-/

namespace GroupIso.W12Ax

open Matrix GroupIso.W11Ax

variable {K : Type*} [Field K] {n : ℕ}

theorem bv_eq_single (κ : Idx n) : (bv κ : Idx n → K) = Pi.single κ 1 := by
  funext ι
  simp [bv, Pi.single_apply]

theorem single_eq_smul_bv (κ : Idx n) (x : K) : (Pi.single κ x : Idx n → K) = x • bv κ := by
  funext ι
  simp [bv, Pi.single_apply]

/-- Two linear maps out of the coordinate space agree if they agree on basis tensors. -/
theorem lin_ext {W : Type*} [AddCommGroup W] [Module K W] {F G : (Idx n → K) →ₗ[K] W}
    (h : ∀ κ, F (bv κ) = G (bv κ)) : F = G :=
  LinearMap.pi_ext fun κ x => by rw [single_eq_smul_bv, map_smul, map_smul, h]

theorem sum_hD {h : Matrix (Fin n) (Fin n) K} (hh : h.det = 1) (a b : Fin n) :
    ∑ m, h m a * h⁻¹ b m = if a = b then 1 else 0 := by
  have := congrFun (congrFun (Matrix.nonsing_inv_mul h (by rw [hh]; exact isUnit_one)) b) a
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  calc ∑ m, h m a * h⁻¹ b m = ∑ j, h⁻¹ b j * h j a := Finset.sum_congr rfl fun m _ => mul_comm _ _
    _ = _ := this
    _ = _ := by
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]

theorem sum_hD' {h : Matrix (Fin n) (Fin n) K} (hh : h.det = 1) (a b : Fin n) :
    ∑ m, h a m * h⁻¹ m b = if a = b then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mul_nonsing_inv h (by rw [hh]; exact isUnit_one)) a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  exact this

theorem actM_single (h : Matrix (Fin n) (Fin n) K) (κ ι : Idx n) :
    actM h (bv κ) ι = h ι.1 κ.1 * (h ι.2.1 κ.2.1 * h⁻¹ κ.2.2 ι.2.2) :=
  act3_single _ _ _ κ ι

theorem actM_apply' (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) (ι : Idx n) :
    actM h f ι = ∑ k₁, h ι.1 k₁ * ∑ k₂, h ι.2.1 k₂ * ∑ k₃, h⁻¹ k₃ ι.2.2 * f (k₁, k₂, k₃) :=
  act3_apply _ _ _ f ι

/-! ## The swap of the natural positions -/

/-- The swap `(12)` of the two natural positions. -/
def swp : (Idx n → K) →ₗ[K] (Idx n → K) where
  toFun f ι := f (ι.2.1, ι.1, ι.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem swp_apply (f : Idx n → K) (ι : Idx n) : swp f ι = f (ι.2.1, ι.1, ι.2.2) := rfl

theorem swp_swp (f : Idx n → K) : swp (swp f) = f := rfl

theorem swp_actM (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) :
    swp (actM h f) = actM h (swp f) := by
  have : swp ∘ₗ actM h = actM h ∘ₗ (swp : (Idx n → K) →ₗ[K] _) := by
    refine lin_ext fun κ => ?_
    funext ι
    simp only [LinearMap.comp_apply, swp_apply, actM_single]
    have : swp (bv κ) = (bv (κ.2.1, κ.1, κ.2.2) : Idx n → K) := by
      funext ι'
      simp only [swp_apply, bv]
      obtain ⟨a, b, c⟩ := κ
      obtain ⟨x, y, z⟩ := ι'
      simp only [Prod.mk.injEq]
      congr 1
      apply propext
      tauto
    rw [this, actM_single]
    ring
  exact LinearMap.congr_fun this f

/-- The symmetric subspace `S²V ⊗ V^*`. -/
def Tp : Submodule K (Idx n → K) := LinearMap.ker (swp - LinearMap.id)

/-- The alternating subspace `Λ²V ⊗ V^*`. -/
def Tm : Submodule K (Idx n → K) := LinearMap.ker (swp + LinearMap.id)

theorem mem_Tp {f : Idx n → K} : f ∈ Tp ↔ swp f = f := by
  simp [Tp, sub_eq_zero]

theorem mem_Tm {f : Idx n → K} : f ∈ Tm ↔ swp f = -f := by
  simp [Tm, add_eq_zero_iff_eq_neg]

theorem mem_Tp' {f : Idx n → K} : f ∈ Tp ↔ ∀ i j k, f (j, i, k) = f (i, j, k) := by
  rw [mem_Tp]
  constructor
  · intro h i j k
    exact congrFun h (i, j, k)
  · intro h
    funext ι
    exact h _ _ _

theorem mem_Tm' {f : Idx n → K} : f ∈ Tm ↔ ∀ i j k, f (j, i, k) = -f (i, j, k) := by
  rw [mem_Tm]
  constructor
  · intro h i j k
    exact congrFun h (i, j, k)
  · intro h
    funext ι
    exact h _ _ _

/-- The projection `(1 - (12))/2` onto `Tm` along `Tp`. -/
noncomputable def pm : (Idx n → K) →ₗ[K] (Idx n → K) := (2⁻¹ : K) • (LinearMap.id - swp)

theorem pm_actM (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) :
    pm (actM h f) = actM h (pm f) := by
  simp [pm, swp_actM, map_sub]

theorem pm_mem_Tm (f : Idx n → K) : pm f ∈ Tm := by
  rw [mem_Tm]
  simp only [pm, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
    map_sub, swp_swp]
  rw [← smul_neg, neg_sub]

theorem mem_Tp_of_pm (h2 : (2 : K) ≠ 0) {f : Idx n → K} (hf : pm f = 0) : f ∈ Tp := by
  rw [mem_Tp]
  simp only [pm, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    smul_eq_zero, inv_eq_zero, h2, false_or, sub_eq_zero] at hf
  exact hf.symm

/-! ## The contraction -/

/-- The contraction `x ⊗ y ⊗ φ ↦ φ(y) x` of the second and the dual position. -/
def con : (Idx n → K) →ₗ[K] (Fin n → K) where
  toFun f l := ∑ m, f (l, m, m)
  map_add' f g := by funext l; simp [Finset.sum_add_distrib]
  map_smul' c f := by funext l; simp [Finset.mul_sum]

theorem con_apply (f : Idx n → K) (l : Fin n) : con f l = ∑ m, f (l, m, m) := rfl

theorem con_bv (κ : Idx n) (l : Fin n) :
    con (bv κ : Idx n → K) l = if l = κ.1 ∧ κ.2.1 = κ.2.2 then 1 else 0 := by
  obtain ⟨a, b, c⟩ := κ
  rw [con_apply]
  simp only [bv, Prod.mk.injEq]
  by_cases hl : l = a
  · subst hl
    by_cases hbc : b = c
    · subst hbc
      rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
      simp
    · simp only [true_and, hbc, and_false, ite_false]
      exact Finset.sum_eq_zero fun x _ => by
        rw [ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩
        exact absurd rfl hbc
  · simp [hl]

theorem con_actM {h : Matrix (Fin n) (Fin n) K} (hh : h.det = 1) (f : Idx n → K) :
    con (actM h f) = h *ᵥ con f := by
  have : con ∘ₗ actM h = (Matrix.mulVecLin h) ∘ₗ (con : (Idx n → K) →ₗ[K] _) := by
    refine lin_ext fun κ => ?_
    funext l
    obtain ⟨a, b, c⟩ := κ
    simp only [LinearMap.comp_apply, con_apply, actM_single, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct]
    simp_rw [← Finset.mul_sum]
    rw [sum_hD hh]
    simp_rw [← con_apply, con_bv]
    simp only [mul_ite, mul_one, mul_zero]
    by_cases hbc : b = c <;> simp [hbc]
  exact LinearMap.congr_fun this f

/-- `Kp = Tp ∩ ker con`, the kernel of the contraction on `S²V ⊗ V^*`. -/
def Kp : Submodule K (Idx n → K) := Tp ⊓ LinearMap.ker con

/-- `Km = Tm ∩ ker con`, the kernel of the contraction on `Λ²V ⊗ V^*`. -/
def Km : Submodule K (Idx n → K) := Tm ⊓ LinearMap.ker con

/-! ## The insertions -/

/-- The insertion `v ↦ Σ_k (v ⊗ e_k + s e_k ⊗ v) ⊗ e_k^*`, `s = ±1`. -/
def insS (s : K) : (Fin n → K) →ₗ[K] (Idx n → K) where
  toFun v ι := v ι.1 * (if ι.2.1 = ι.2.2 then 1 else 0) + s * ((if ι.1 = ι.2.2 then 1 else 0) * v ι.2.1)
  map_add' v w := by funext ι; simp only [Pi.add_apply]; ring
  map_smul' c v := by funext ι; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem insS_apply (s : K) (v : Fin n → K) (ι : Idx n) :
    insS s v ι = v ι.1 * (if ι.2.1 = ι.2.2 then 1 else 0) +
      s * ((if ι.1 = ι.2.2 then 1 else 0) * v ι.2.1) := rfl

theorem insS_actM {h : Matrix (Fin n) (Fin n) K} (hh : h.det = 1) (s : K) (v : Fin n → K) :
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
    rw [← sum_hD' hh j k, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  simp_rw [e2]
  rw [← sum_hD' hh i k]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k₁ _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    ring

/-- `insP = insS 1`. -/
abbrev insP : (Fin n → K) →ₗ[K] (Idx n → K) := insS 1

/-- `insM = insS (-1)`. -/
abbrev insM : (Fin n → K) →ₗ[K] (Idx n → K) := insS (-1)

theorem insS_injective (hn : 2 ≤ n) (s : K) : Function.Injective (insS (n := n) s) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  funext i
  obtain ⟨m, hm⟩ := exists_not_mem [i] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have := congrFun hv (i, m, m)
  simp only [insS_apply, ite_true, mul_one, Pi.zero_apply, Ne.symm hm, ite_false, zero_mul,
    mul_zero, add_zero] at this
  simpa using this

theorem insP_mem_Tp (v : Fin n → K) : insP v ∈ Tp := by
  rw [mem_Tp']
  intro i j k
  simp only [insS_apply]
  ring

theorem insM_mem_Tm (v : Fin n → K) : insM v ∈ Tm := by
  rw [mem_Tm']
  intro i j k
  simp only [insS_apply]
  ring

/-- `Ap = Kp ∩ im insP` (zero unless `n ≡ -1 (mod p)`). -/
def Ap : Submodule K (Idx n → K) := Kp ⊓ LinearMap.range insP

/-- `Am = Km ∩ im insM` (zero unless `n ≡ 1 (mod p)`). -/
def Am : Submodule K (Idx n → K) := Km ⊓ LinearMap.range insM

/-! ## Invariance -/

theorem slInv_Tp : SLInvM (Tp : Submodule K (Idx n → K)) := fun h _ f hf => by
  rw [mem_Tp] at hf ⊢
  rw [swp_actM, hf]

theorem slInv_Tm : SLInvM (Tm : Submodule K (Idx n → K)) := fun h _ f hf => by
  rw [mem_Tm] at hf ⊢
  rw [swp_actM, hf, map_neg]

theorem slInv_ker : SLInvM (LinearMap.ker (con : (Idx n → K) →ₗ[K] _)) := fun h hh f hf => by
  rw [LinearMap.mem_ker] at hf ⊢
  rw [con_actM hh, hf, Matrix.mulVec_zero]

theorem slInv_range (s : K) : SLInvM (LinearMap.range (insS (n := n) s)) := fun h hh f hf => by
  obtain ⟨v, rfl⟩ := hf
  exact ⟨h *ᵥ v, (insS_actM hh s v).symm⟩

theorem SLInvM.inf {M M' : Submodule K (Idx n → K)} (h₁ : SLInvM M) (h₂ : SLInvM M') :
    SLInvM (M ⊓ M') := fun h hh f hf => ⟨h₁ h hh f hf.1, h₂ h hh f hf.2⟩

theorem slInv_Kp : SLInvM (Kp : Submodule K (Idx n → K)) := slInv_Tp.inf slInv_ker
theorem slInv_Km : SLInvM (Km : Submodule K (Idx n → K)) := slInv_Tm.inf slInv_ker
theorem slInv_Ap : SLInvM (Ap : Submodule K (Idx n → K)) := slInv_Kp.inf (slInv_range 1)
theorem slInv_Am : SLInvM (Am : Submodule K (Idx n → K)) := slInv_Km.inf (slInv_range (-1))

end GroupIso.W12Ax
