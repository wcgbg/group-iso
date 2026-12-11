import GroupIso.Classical.W5HomRange.SLFinal

/-!
# Coordinates in an adapted frame

Helpers for the unitary and orthogonal cases of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`.

Let `P ∈ GL_n(K)` be a frame of the natural module of the factor `k` (an orthonormal basis of a
Hermitian form, an orthogonal basis of a quadratic form). On the basic module `V_d^{[r]}` the
element `g = P M P⁻¹` acts by `tw(g) = tw(P) tw(M) tw(P)⁻¹`, so in the frame `tw(P)` it acts by
`tw(M)`.

* `conjMap`: the map `φ : S → T₁ ⊗ T₂ ⊗ T₃` written in the frames `tw(P)` of the four modules;
  `conj_coefEq`: its coordinates satisfy the coordinate equations `CoefEq` (those of the special
  linear case) at every `M` with `P M P⁻¹ ∈ D_k`.
* `frame_range`: if the conjugated map is `α ι_A + β ι_B + γ ι_C` (the three insertions of
  `Σ_b e_b ⊗ e_b`) and each nonzero coefficient comes with the pairing identity
  `tw(M) tw(M')ᵀ = 1` of the two paired positions for all `M = P⁻¹ g P`, `g ∈ D_k`, then the image
  of `φ` lies in `J(T)`: the pairing tensor of the frame is an invariant of the two positions.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical
open scoped TensorProduct

section Map3

variable {K : Type} [Field K] {n : ℕ}

/-- `A ⊗ B ⊗ C` on `K^n ⊗ (K^n ⊗ K^n)`. -/
noncomputable abbrev map3 (A B C : Matrix (Fin n) (Fin n) K) :
    (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) →ₗ[K]
      (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) :=
  TensorProduct.map (Matrix.toLin' A) (TensorProduct.map (Matrix.toLin' B) (Matrix.toLin' C))

theorem map3_mul (A B C A' B' C' : Matrix (Fin n) (Fin n) K) :
    map3 (A * A') (B * B') (C * C') = map3 A B C ∘ₗ map3 A' B' C' := by
  simp only [map3, Matrix.toLin'_mul, ← TensorProduct.map_comp]

theorem map3_one : map3 (1 : Matrix (Fin n) (Fin n) K) 1 1 = LinearMap.id := by
  simp only [map3, Matrix.toLin'_one, TensorProduct.map_id]

theorem map3_tmul (A B C : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (η : (Fin n → K) ⊗[K] (Fin n → K)) :
    map3 A B C (x ⊗ₜ η) =
      (A *ᵥ x) ⊗ₜ TensorProduct.map (Matrix.toLin' B) (Matrix.toLin' C) η := by
  simp [map3]

theorem map3_kappa₂ (A B C : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (η : (Fin n → K) ⊗[K] (Fin n → K)) :
    map3 A B C (kappa₂ (η ⊗ₜ x)) =
      kappa₂ (TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' C) η ⊗ₜ (B *ᵥ x)) := by
  induction η using TensorProduct.inductionOn with
  | tmul u w => simp [map3, kappa₂]
  | add η η' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']

theorem map3_kappa₃ (A B C : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (η : (Fin n → K) ⊗[K] (Fin n → K)) :
    map3 A B C (kappa₃ (η ⊗ₜ x)) =
      kappa₃ (TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) η ⊗ₜ (C *ᵥ x)) := by
  induction η using TensorProduct.inductionOn with
  | tmul u w => simp [map3, kappa₃]
  | add η η' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']

end Map3

section Frame

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

theorem tw_mul {n : ℕ} (r : ℕ) (d : Bool) (g h : GL (Fin n) K) :
    tw p r d (g * h) = tw p r d g * tw p r d h := by
  simp only [tw, map_mul, Units.val_mul]

theorem tw_one' {n : ℕ} (r : ℕ) (d : Bool) : tw p r d (1 : GL (Fin n) K) = 1 := by
  simp only [tw, map_one, Units.val_one]

theorem tw_mul_inv {n : ℕ} (r : ℕ) (d : Bool) (g : GL (Fin n) K) :
    tw p r d g * tw p r d g⁻¹ = 1 := by
  rw [← tw_mul, mul_inv_cancel, tw_one']

theorem tw_inv_mul {n : ℕ} (r : ℕ) (d : Bool) (g : GL (Fin n) K) :
    tw p r d g⁻¹ * tw p r d g = 1 := by
  rw [← tw_mul, inv_mul_cancel, tw_one']

/-- The cubic module acts through the matrices of the factor coordinate. -/
theorem cubeRep_eq_map3 (k : Fin t) (r₁ r₂ r₃ : ℕ) (d₁ d₂ d₃ : Bool) (g : KProd K ns Fm) :
    cubeRep (sRep (Fm := Fm) p (k, r₁, d₁)) (sRep (Fm := Fm) p (k, r₂, d₂))
      (sRep (Fm := Fm) p (k, r₃, d₃)) g =
      map3 (tw p r₁ d₁ ((g k : (Fm k).derived) : GL (Fin (ns k)) K))
        (tw p r₂ d₂ ((g k : (Fm k).derived) : GL (Fin (ns k)) K))
        (tw p r₃ d₃ ((g k : (Fm k).derived) : GL (Fin (ns k)) K)) := by
  simp only [cubeRep, Representation.tprod_apply, sRep_apply_toLin']

variable (p) in
/-- The map `φ` in the frames `tw(P)` of the four modules. -/
noncomputable def conjMap {n : ℕ} (P : GL (Fin n) K) (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (φ : (Fin n → K) →ₗ[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))) :
    (Fin n → K) →ₗ[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) :=
  map3 (tw p r₁ d₁ P⁻¹) (tw p r₂ d₂ P⁻¹) (tw p r₃ d₃ P⁻¹) ∘ₗ φ ∘ₗ Matrix.toLin' (tw p r₀ d₀ P)

/-- `φ` is recovered from `conjMap`. -/
theorem conjMap_inv {n : ℕ} (P : GL (Fin n) K) (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (φ : (Fin n → K) →ₗ[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))) :
    φ = map3 (tw p r₁ d₁ P) (tw p r₂ d₂ P) (tw p r₃ d₃ P) ∘ₗ
      conjMap p P r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ ∘ₗ Matrix.toLin' (tw p r₀ d₀ P⁻¹) := by
  simp only [conjMap, LinearMap.comp_assoc]
  rw [← Matrix.toLin'_mul, tw_mul_inv, Matrix.toLin'_one, LinearMap.comp_id,
    ← LinearMap.comp_assoc, ← map3_mul, tw_mul_inv, tw_mul_inv, tw_mul_inv, map3_one,
    LinearMap.id_comp]

/-- **The coordinate equations in a frame.** If `P M P⁻¹ ∈ D_k`, the coordinates of `conjMap`
satisfy the coordinate equations at `M`. -/
theorem conj_coefEq (k : Fin t) (P M : GL (Fin (ns k)) K)
    (hM : P * M * P⁻¹ ∈ (Fm k).derived) (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (φ : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K))))
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p (k, r₀, d₀) g =
      cubeRep (sRep (Fm := Fm) p (k, r₁, d₁)) (sRep (Fm := Fm) p (k, r₂, d₂))
        (sRep (Fm := Fm) p (k, r₃, d₃)) g ∘ₗ φ) :
    CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃
      (fun a i j l => cf i j l (conjMap p P r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ (ev a))) M := by
  set g' : GL (Fin (ns k)) K := P * M * P⁻¹
  set g : KProd K ns Fm := Pi.mulSingle k ⟨g', hM⟩
  have hgk : ((g k : (Fm k).derived) : GL (Fin (ns k)) K) = g' := by simp [g]
  have h1 := hφ g
  rw [sRep_apply_toLin', cubeRep_eq_map3, hgk] at h1
  have hPM : P * M = g' * P := by simp only [g']; group
  have hMP : P⁻¹ * g' = M * P⁻¹ := by simp only [g']; group
  have hx : ∀ x, φ (tw p r₀ d₀ g' *ᵥ x) =
      map3 (tw p r₁ d₁ g') (tw p r₂ d₂ g') (tw p r₃ d₃ g') (φ x) := fun x => by
    simpa only [LinearMap.comp_apply, Matrix.toLin'_apply] using congrArg (fun f => f x) h1
  have hm3 : ∀ (A B C A' B' C' : Matrix (Fin (ns k)) (Fin (ns k)) K) z,
      map3 A B C (map3 A' B' C' z) = map3 (A * A') (B * B') (C * C') z := by
    intro A B C A' B' C' z; rw [map3_mul]; rfl
  intro a i j l
  refine coef_eq _ _ _ _ _ (fun x => ?_) a i j l
  simp only [conjMap, LinearMap.comp_apply, Matrix.toLin'_apply]
  rw [Matrix.mulVec_mulVec, ← tw_mul, hPM, tw_mul, ← Matrix.mulVec_mulVec, hx, hm3, hm3,
    ← tw_mul, ← tw_mul, ← tw_mul, ← tw_mul, ← tw_mul, ← tw_mul, hMP]

/-- The pairing tensor of a frame is an invariant of two positions when the pairing identity holds
in the frame. -/
theorem framePair_mem (k : Fin t) (P : GL (Fin (ns k)) K) {r r' : ℕ} {d d' : Bool}
    (h : ∀ g : KProd K ns Fm,
      tw p r' d' (P⁻¹ * ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P) *
        (tw p r d (P⁻¹ * ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P))ᵀ = 1) :
    TensorProduct.map (Matrix.toLin' (tw p r d P)) (Matrix.toLin' (tw p r' d' P))
        (pairT K (ns k)) ∈
      ((sRep (Fm := Fm) p (k, r, d)).tprod (sRep (Fm := Fm) p (k, r', d'))).invariants := by
  intro g
  have hgP : ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P =
      P * (P⁻¹ * ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P) := by group
  have e : ∀ (r : ℕ) (d : Bool), Matrix.toLin' (tw p r d ((g k : (Fm k).derived) :
      GL (Fin (ns k)) K)) ∘ₗ Matrix.toLin' (tw p r d P) = Matrix.toLin' (tw p r d P) ∘ₗ
      Matrix.toLin' (tw p r d (P⁻¹ * ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P)) := by
    intro r d
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← tw_mul, ← tw_mul, hgP]
  rw [Representation.tprod_apply, sRep_apply_toLin', sRep_apply_toLin',
    ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp, e, e,
    TensorProduct.map_comp, LinearMap.comp_apply, map_pairT _ _ (h g)]

/-- **The image in a frame.** If the conjugated map is `α ι_A + β ι_B + γ ι_C` and every nonzero
coefficient comes with the pairing identity of its two positions, the image of `φ` lies in
`J(T)`. -/
theorem frame_range (k : Fin t) (P : GL (Fin (ns k)) K) (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (φ : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K))))
    (α β γ : K)
    (hψ : conjMap p P r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ =
      α • insA K (ns k) + β • insB K (ns k) + γ • insC K (ns k))
    (hA : α ≠ 0 → ∀ g : KProd K ns Fm,
      tw p r₃ d₃ (P⁻¹ * ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P) *
        (tw p r₂ d₂ (P⁻¹ * ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P))ᵀ = 1)
    (hB : β ≠ 0 → ∀ g : KProd K ns Fm,
      tw p r₃ d₃ (P⁻¹ * ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P) *
        (tw p r₁ d₁ (P⁻¹ * ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P))ᵀ = 1)
    (hC : γ ≠ 0 → ∀ g : KProd K ns Fm,
      tw p r₂ d₂ (P⁻¹ * ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P) *
        (tw p r₁ d₁ (P⁻¹ * ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P))ᵀ = 1) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p (k, r₁, d₁))
      (sRep (Fm := Fm) p (k, r₂, d₂)) (sRep (Fm := Fm) p (k, r₃, d₃)) := by
  rintro _ ⟨v, rfl⟩
  rw [conjMap_inv P r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ, hψ]
  simp only [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_smul, insA_apply, insB_apply, insC_apply, map3_tmul,
    map3_kappa₂, map3_kappa₃]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · by_cases h : α = 0
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ⟨((tw p r₁ d₁ P *ᵥ (tw p r₀ d₀ P⁻¹ *ᵥ v)) ⊗ₜ
      ⟨_, framePair_mem k P (r := r₂) (r' := r₃) (hA h)⟩, 0, 0), ?_⟩
    simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, add_zero,
      LinearMap.lTensor_tmul, Submodule.subtype_apply]
  · by_cases h : β = 0
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ⟨(0, ⟨_, framePair_mem k P (r := r₁) (r' := r₃) (hB h)⟩ ⊗ₜ
      (tw p r₂ d₂ P *ᵥ (tw p r₀ d₀ P⁻¹ *ᵥ v)), 0), ?_⟩
    simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, add_zero, zero_add,
      LinearMap.comp_apply, LinearMap.rTensor_tmul, Submodule.subtype_apply]
  · by_cases h : γ = 0
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ⟨(0, 0, ⟨_, framePair_mem k P (r := r₁) (r' := r₂) (hC h)⟩ ⊗ₜ
      (tw p r₃ d₃ P *ᵥ (tw p r₀ d₀ P⁻¹ *ᵥ v))), ?_⟩
    simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, zero_add,
      LinearMap.comp_apply, LinearMap.rTensor_tmul, Submodule.subtype_apply]

end Frame

end GroupIso.W5HomRange
