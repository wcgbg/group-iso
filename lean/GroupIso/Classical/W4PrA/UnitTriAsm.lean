import GroupIso.Classical.W4PrA.UnitTriCoord

/-!
# One special unitary factor: assembly

The coordinate argument for one special unitary factor (`tensor:binary-insertion-support`), in the namespace
`GroupIso.W4PrA`: `same_unitary_coord`. For an orthonormal basis `p_a = P e_a`
(`P6bDerTr.unit_frame`), the slot functionals `slotU (p_a)` of each position are the coordinate
functionals of a basis (`slotBasisU`). The form `uF … u` of `u ∈ P` is a `UForm` (`unit_triple`),
so its coordinates are three pairing terms (`u_coord`); a nonzero pairing term forces the
Hermitian dual-twist condition `ψ_A = ψ_B ∘ σ` (`u_twist12`), for which the pairing tensor
`Σ_b β_A(b) ⊗ β_B(b)` is invariant (`pairTU_mem`: it evaluates to `ψ_B(h(y, z))` on the slot
functionals of `y` and `z`), and `u` is the sum of three insertions of these tensors.
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section Basis

variable {K : Type} [Field K] [CharP K 2] {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)

/-- The columns of `P`. -/
def pU (Pm : GL (Fin n) K) (a : Fin n) : Fin n → K := (Pm : Matrix (Fin n) (Fin n) K) *ᵥ ee a

/-- The coordinates in the columns of `P`. -/
def cU (Pm : GL (Fin n) K) (y : Fin n → K) : Fin n → K :=
  ((Pm⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ y

omit [CharP K 2] in
theorem pU_exp (Pm : GL (Fin n) K) (y : Fin n → K) : y = ∑ a, cU Pm y a • pU Pm a := by
  have e : ∑ a, cU Pm y a • pU Pm a = (Pm : Matrix (Fin n) (Fin n) K) *ᵥ cU Pm y := by
    simp only [pU, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
    rw [sum_single_eq]
  rw [e, cU, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_mulVec]

omit [CharP K 2] in
theorem pU_orth {Pm : GL (Fin n) K} (hPm : ((Pm : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * Pm = 1)
    (a b : Fin n) : hf σ H (pU Pm a) (pU Pm b) = if a = b then 1 else 0 := by
  have hσp : (fun j => σ (pU Pm a j)) = (Pm : Matrix (Fin n) (Fin n) K).map σ *ᵥ ee a := by
    funext j
    simp only [pU, ee, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply]
  rw [hf, hσp, dot_mulVec_eq, show pU Pm b = (Pm : Matrix (Fin n) (Fin n) K) *ᵥ ee b from rfl,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPm, Matrix.one_mulVec, ee_dot]

/-- The unitary slot functional is the `uψ`-semilinear combination of those of the basis. -/
theorem slotU_expand (Pm : GL (Fin n) K) (r : ℕ) (d : Bool) (y : Fin n → K) :
    slotU σ H r d y = ∑ a, uψ σ r d (cU Pm y a) • slotU σ H r d (pU Pm a) := by
  conv_lhs => rw [pU_exp Pm y]
  have := map_sum (AddMonoidHom.mk' (slotU σ H r d) (slotU_add σ H r d))
    (fun a => cU Pm y a • pU Pm a) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at this
  rw [this]
  exact Finset.sum_congr rfl fun a _ => slotU_smul σ H r d _ _

/-- The linear map of the unitary slot coordinates. -/
def slotLamU (Pm : GL (Fin n) K) (r : ℕ) (d : Bool) : (Fin n → K) →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun a => slotU σ H r d (pU Pm a)

theorem slotLamU_bijective (hHu : IsUnit H.det) (Pm : GL (Fin n) K) (r : ℕ) (d : Bool) :
    Function.Bijective (slotLamU σ H Pm r d) := by
  have hinj : Function.Injective (slotLamU σ H Pm r d) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : ∀ a, slotU σ H r d (pU Pm a) v = 0 := fun a => by
      have := congrFun hv a
      simpa [slotLamU] using this
    have hall : ∀ y, slotU σ H r d y v = 0 := by
      intro y
      rw [slotU_expand σ H Pm r d y, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun a _ => by rw [LinearMap.smul_apply, h0, smul_zero]
    funext b
    obtain ⟨y, hy⟩ := slotU_coord σ H hHu r d b
    have := hall y
    rw [hy] at this
    simpa [Module.Basis.coord_apply] using this
  refine ⟨hinj, ?_⟩
  rwa [← LinearMap.injective_iff_surjective]

/-- The basis whose coordinate functionals are the unitary slot functionals of the columns of
`P`. -/
noncomputable def slotBasisU (hHu : IsUnit H.det) (Pm : GL (Fin n) K) (r : ℕ) (d : Bool) :
    Module.Basis (Fin n) K (Fin n → K) :=
  (Pi.basisFun K (Fin n)).map
    (LinearEquiv.ofBijective _ (slotLamU_bijective σ H hHu Pm r d)).symm

theorem slotBasisU_coord (hHu : IsUnit H.det) (Pm : GL (Fin n) K) (r : ℕ) (d : Bool)
    (a : Fin n) : (slotBasisU σ H hHu Pm r d).coord a = slotU σ H r d (pU Pm a) := by
  refine LinearMap.ext fun v => ?_
  simp [slotBasisU, Module.Basis.coord_apply, Module.Basis.map_repr, slotLamU]

theorem slotU_slotBasisU (hHu : IsUnit H.det) (Pm : GL (Fin n) K) (r : ℕ) (d : Bool)
    (y : Fin n → K) (b : Fin n) :
    slotU σ H r d y (slotBasisU σ H hHu Pm r d b) = uψ σ r d (cU Pm y b) := by
  rw [slotU_expand σ H Pm r d y, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, ← slotBasisU_coord σ H hHu Pm r d, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [CharP K 2] in
/-- The Hermitian form in the coordinates of an orthonormal basis. -/
theorem hf_cU {Pm : GL (Fin n) K} (hPm : ((Pm : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * Pm = 1)
    (y z : Fin n → K) : hf σ H y z = ∑ b, σ (cU Pm y b) * cU Pm z b := by
  conv_lhs => rw [pU_exp Pm y, pU_exp Pm z]
  rw [hf_sum_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [pU_orth σ H hPm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

end Basis

section Asm

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- **Invariance of the Hermitian pairing tensors** for the Hermitian dual-twist condition. -/
theorem pairTU_mem (i : Fin t) (σ : K ≃+* K) (H : Matrix (Fin (ns i)) (Fin (ns i)) K)
    (hH : Fm i = .unitary σ H) (hHu : IsUnit H.det) {Pm : GL (Fin (ns i)) K}
    (hPm : ((Pm : Matrix (Fin (ns i)) (Fin (ns i)) K).map σ)ᵀ * H * Pm = 1) (rA : ℕ) (dA : Bool)
    (rB : ℕ) (dB : Bool) (hψ : ∀ s : K, uψ σ rA dA s = uψ σ rB dB (σ s)) (x : KProd K ns Fm) :
    ((sRep (Fm := Fm) 2 (i, rA, dA)).tprod (sRep (Fm := Fm) 2 (i, rB, dB))) x
        (pairT (slotBasisU σ H hHu Pm rA dA) (slotBasisU σ H hHu Pm rB dB) kd) =
      pairT (slotBasisU σ H hHu Pm rA dA) (slotBasisU σ H hHu Pm rB dB) kd := by
  set βA := slotBasisU σ H hHu Pm rA dA
  set βB := slotBasisU σ H hHu Pm rB dB
  have hx : (x i : GL (Fin (ns i)) K) ∈ uG σ H := by
    have hsub : ∀ g : GL (Fin (ns i)) K, g ∈ (Fm i).derived → g ∈ uG σ H := fun g hg => by
      rw [hH] at hg; exact (Subgroup.mem_inf.1 hg).1
    exact hsub _ (x i).2
  have key : ∀ y z : Fin (ns i) → K,
      ev2 (slotU σ H rA dA y) (slotU σ H rB dB z) (pairT βA βB kd) =
        uψ σ rB dB (hf σ H y z) := by
    intro y z
    rw [ev2_pairT, hf_cU σ H hPm y z, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [βA, βB, slotU_slotBasisU, kd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, map_mul, hψ]
  rw [← sub_eq_zero]
  apply sep_coord2 βA βB
  intro b c
  rw [map_sub, sub_eq_zero, Representation.tprod_apply, ev2_map]
  simp only [sRep, basicRep_apply_eq, βA, βB, slotBasisU_coord]
  rw [slotU_comp σ H rA dA hx, slotU_comp σ H rB dB hx, key, key,
    hf_uG ((uG σ H).inv_mem hx)]

/-- **The coordinate argument for one special unitary factor** (`tensor:binary-insertion-support`): if every
admissible triple kills `P`, then `P ≤ J(T)`. -/
theorem same_unitary_coord (hF : KProd.InRange Fm 36 12) (i : Fin t) (r₁ : ℕ) (d₁ : Bool)
    (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (σ : K ≃+* K)
    (H : Matrix (Fin (ns i)) (Fin (ns i)) K) (hH : Fm i = .unitary σ H)
    (hWitt : ∀ (U : Submodule K (Fin (ns i) → K)) (φ : U →ₗ[K] (Fin (ns i) → K)),
      Function.Injective φ → (∀ y z : U, hf σ H (φ y) (φ z) = hf σ H y z) →
        ∃ g ∈ uG σ H, ∀ y : U, (g : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ (y : Fin (ns i) → K) =
          φ y)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) := by
  intro u hu
  have hV : (ClForm.unitary σ H : ClForm K (ns i)).Valid := by
    have h := (hF i).1
    rw [hH] at h
    exact h
  obtain ⟨hσ1, hσ, hHs, hHu⟩ := hV
  have hn : 6 ≤ ns i := by have := (hF i).2.1; omega
  obtain ⟨Pm, hPm⟩ := P6bDerTr.unit_frame σ H ⟨hσ1, hσ, hHs, hHu⟩
  set p := pU Pm
  have hpp := pU_orth σ H hPm
  set F := uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u
  have hUF : UForm σ H F :=
    { add₁ := uF_add₁ σ H r₁ d₁ r₂ d₂ r₃ d₃ u
      add₂ := uF_add₂ σ H r₁ d₁ r₂ d₂ r₃ d₃ u
      add₃ := uF_add₃ σ H r₁ d₁ r₂ d₂ r₃ d₃ u
      van := fun x y z w₁ w₂ w₃ hT =>
        unit_triple hF i σ H hH hWitt r₁ d₁ r₂ d₂ r₃ d₃ P hW hT hu }
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, hℓ⟩ := u_coord hn hUF hpp
  set ψ₁ := uψ σ r₁ d₁
  set ψ₂ := uψ σ r₂ d₂
  set ψ₃ := uψ σ r₃ d₃
  -- three further indices
  have spare : ∀ c : Fin (ns i), ∃ j k m : Fin (ns i), j ≠ k ∧ j ≠ m ∧ j ≠ c ∧ k ≠ m ∧ k ≠ c ∧
      m ≠ c := by
    intro c
    obtain ⟨j, k, m, hjc, -, -, hkc, -, -, hkj, hmc, -, -, hmj, hmk⟩ := exists_spare hn c c c
    exact ⟨j, k, m, Ne.symm hkj, Ne.symm hmj, hjc, Ne.symm hmk, hkc, hmc⟩
  -- the twist conditions
  have tw₃ : ∀ c, ℓ₃ c ≠ 0 → ∀ s : K, ψ₁ s = ψ₂ (σ s) := by
    intro c hc s
    obtain ⟨j, k, m, hjk, hjm, hjc, hkm, hkc, hmc⟩ := spare c
    refine u_twist12 hUF hpp hσ ψ₁ ψ₂ (uF_smul₁ σ H r₁ d₁ r₂ d₂ r₃ d₃ u)
      (uF_smul₂ σ H r₁ d₁ r₂ d₂ r₃ d₃ u) hjk hjm hjc hkm hkc hmc ?_ s
    rw [hℓ]; simpa [kd, hjc] using hc
  have tw₂ : ∀ c, ℓ₂ c ≠ 0 → ∀ s : K, ψ₁ s = ψ₃ (σ s) := by
    intro c hc s
    obtain ⟨j, k, m, hjk, hjm, hjc, hkm, hkc, hmc⟩ := spare c
    refine u_twist12 (F := fun x y z => F x z y) hUF.swap23 hpp hσ ψ₁ ψ₃
      (fun s x y z => uF_smul₁ σ H r₁ d₁ r₂ d₂ r₃ d₃ u s x z y)
      (fun s x y z => uF_smul₃ σ H r₁ d₁ r₂ d₂ r₃ d₃ u s x z y) hjk hjm hjc hkm hkc hmc ?_ s
    show F (p j) (p c) (p j) ≠ 0
    rw [hℓ]; simpa [kd, hjc, Ne.symm hjc] using hc
  have tw₁ : ∀ c, ℓ₁ c ≠ 0 → ∀ s : K, ψ₂ s = ψ₃ (σ s) := by
    intro c hc s
    obtain ⟨j, k, m, hjk, hjm, hjc, hkm, hkc, hmc⟩ := spare c
    refine u_twist12 (F := fun x y z => F z x y) hUF.swap12.swap23 hpp hσ ψ₂ ψ₃
      (fun s x y z => uF_smul₂ σ H r₁ d₁ r₂ d₂ r₃ d₃ u s z x y)
      (fun s x y z => uF_smul₃ σ H r₁ d₁ r₂ d₂ r₃ d₃ u s z x y) hjk hjm hjc hkm hkc hmc ?_ s
    show F (p c) (p j) (p j) ≠ 0
    rw [hℓ]; simpa [kd, hjc, Ne.symm hjc] using hc
  -- assembly
  set ρ₁ := sRep (Fm := Fm) 2 (i, r₁, d₁)
  set ρ₂ := sRep (Fm := Fm) 2 (i, r₂, d₂)
  set ρ₃ := sRep (Fm := Fm) 2 (i, r₃, d₃)
  set β₁ := slotBasisU σ H hHu Pm r₁ d₁
  set β₂ := slotBasisU σ H hHu Pm r₂ d₂
  set β₃ := slotBasisU σ H hHu Pm r₃ d₃
  have hev : ∀ a b c, ev3 (β₁.coord a) (β₂.coord b) (β₃.coord c) u = F (p a) (p b) (p c) := by
    intro a b c
    simp only [β₁, β₂, β₃, slotBasisU_coord]
    rfl
  have hu_eq : u =
      (∑ a, ℓ₁ a • β₁ a) ⊗ₜ pairT β₂ β₃ kd +
        kappa₂ (pairT β₁ β₃ kd ⊗ₜ (∑ b, ℓ₂ b • β₂ b)) +
        kappa₃ (pairT β₁ β₂ kd ⊗ₜ (∑ c, ℓ₃ c • β₃ c)) := by
    rw [← sub_eq_zero]
    apply sep_coord3 β₁ β₂ β₃
    intro a b c
    rw [map_sub, sub_eq_zero, map_add, map_add, ev3_tmul_ev2, ev3_kappa₂, ev3_kappa₃, coord_sum,
      coord_sum, coord_sum, ev2_coord_pairT, ev2_coord_pairT, ev2_coord_pairT, hev, hℓ]
    ring
  rw [hu_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · by_cases h : ∃ a, ℓ₁ a ≠ 0
    · obtain ⟨a, ha⟩ := h
      have hmem : pairT β₂ β₃ kd ∈ pB₁ ρ₂ ρ₃ :=
        (Representation.mem_invariants _ _).2 fun x =>
          pairTU_mem i σ H hH hHu hPm r₂ d₂ r₃ d₃ (tw₁ a ha) x
      refine ⟨((∑ a, ℓ₁ a • β₁ a) ⊗ₜ ⟨_, hmem⟩, 0, 0), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.lTensor_tmul,
        Submodule.subtype_apply, LinearMap.map_zero, add_zero]
    · push Not at h
      have h0 : (∑ a, ℓ₁ a • β₁ a) = 0 := by simp [h]
      rw [h0, TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
  · by_cases h : ∃ b, ℓ₂ b ≠ 0
    · obtain ⟨b, hb⟩ := h
      have hmem : pairT β₁ β₃ kd ∈ pB₂ ρ₁ ρ₃ :=
        (Representation.mem_invariants _ _).2 fun x =>
          pairTU_mem i σ H hH hHu hPm r₁ d₁ r₃ d₃ (tw₂ b hb) x
      refine ⟨(0, ⟨_, hmem⟩ ⊗ₜ (∑ b, ℓ₂ b • β₂ b), 0), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.map_zero, zero_add, add_zero]
    · push Not at h
      have h0 : (∑ b, ℓ₂ b • β₂ b) = 0 := by simp [h]
      rw [h0, TensorProduct.tmul_zero, LinearMap.map_zero]
      exact Submodule.zero_mem _
  · by_cases h : ∃ c, ℓ₃ c ≠ 0
    · obtain ⟨c, hc⟩ := h
      have hmem : pairT β₁ β₂ kd ∈ pB₃ ρ₁ ρ₂ :=
        (Representation.mem_invariants _ _).2 fun x =>
          pairTU_mem i σ H hH hHu hPm r₁ d₁ r₂ d₂ (tw₃ c hc) x
      refine ⟨(0, 0, ⟨_, hmem⟩ ⊗ₜ (∑ c, ℓ₃ c • β₃ c)), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.map_zero, zero_add]
    · push Not at h
      have h0 : (∑ c, ℓ₃ c • β₃ c) = 0 := by simp [h]
      rw [h0, TensorProduct.tmul_zero, LinearMap.map_zero]
      exact Submodule.zero_mem _

end Asm

end GroupIso.W4PrA
