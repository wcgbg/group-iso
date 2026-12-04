import GroupIso.Classical.P6bPrSteps.Constituent

/-!
# Maps from a basic module into a cubic module: reduction to one factor

Helpers for `GroupIso.Classical.odd_basic_hom_range` (`tensor:insertion-support`), namespace
`GroupIso.Classical.P6bPrSteps`.

Let `φ : S_u → T = T₁ ⊗ T₂ ⊗ T₃` be `D`-equivariant, `D = KProd K ns Fm`. A factor `i' ≠ u.1` acts
trivially on `S_u`, so `φ(S_u) ≤ T^{D_{i'}}` (`fixed_of_factor_ne`). Hence, unless all four
modules belong to the factor `u.1`:

* if exactly one position `l` belongs to a factor `i' ≠ u.1`, then `T^{D_{i'}} = 0` because `T_l`
  has no fixed vector (`hom_eq_zero_of_alone₁`, `₂`, `₃`);
* if exactly two positions `k, l` belong to a factor `i' ≠ u.1`, then
  `T^{D_{i'}} = κ_j(B_j ⊗ T_j) ≤ J(T)` for the remaining position `j`, since
  `(T_k ⊗ T_l)^{D_{i'}} = (T_k ⊗ T_l)^D = B_j` (`hom_range_le_of_pair₁`, `₂`, `₃`);
* if no position belongs to the factor `u.1`, then `D_{u.1}` acts trivially on `T` and `φ = 0`,
  because `S_u` is irreducible and not trivial (`hom_eq_zero_of_none`).

`hom_range_le_of_not_same` combines these: the image of `φ` lies in `J(T)` unless all four modules
belong to one factor. No citation is needed. All proved.
-/

namespace GroupIso.Classical.P6bPrSteps

open Matrix Module GroupIso GroupIso.Classical
open scoped TensorProduct

/-! ## Invariants in a tensor factor -/

section Generic

variable {K : Type} [Field K] {H : Type} [Group H] {V W : Type} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A vector of `V ⊗ W` fixed by the action on `W` alone lies in `V ⊗ W^H`. -/
theorem mem_range_lTensor_invariants (σ : Representation K H W) (y : V ⊗[K] W)
    (hy : ∀ g, (σ g).lTensor V y = y) :
    y ∈ LinearMap.range (LinearMap.lTensor V σ.invariants.subtype) := by
  classical
  let b := Module.Free.chooseBasis K V
  set c := TensorProduct.equivFinsuppOfBasisLeft b y with hc
  have key : ∀ i g (z : V ⊗[K] W),
      TensorProduct.lid K W ((b.coord i).rTensor W ((σ g).lTensor V z))
      = σ g (TensorProduct.lid K W ((b.coord i).rTensor W z)) := by
    intro i g z
    induction z using TensorProduct.inductionOn with
    | tmul m n => simp
    | add a d ha hd => simp only [map_add, ha, hd]
  have hmem : ∀ i, c i ∈ σ.invariants := by
    intro i g
    rw [hc, TensorProduct.equivFinsuppOfBasisLeft_apply, ← key, hy g]
  have hy' : y = c.sum fun i w => b i ⊗ₜ[K] w := by
    rw [hc, ← TensorProduct.equivFinsuppOfBasisLeft_symm_apply, LinearEquiv.symm_apply_apply]
  rw [hy', Finsupp.sum]
  refine Submodule.sum_mem _ fun i _ => ⟨b i ⊗ₜ[K] ⟨c i, hmem i⟩, ?_⟩
  simp

/-- A vector of `W ⊗ V` fixed by the action on `W` alone lies in `W^H ⊗ V`. -/
theorem mem_range_rTensor_invariants (σ : Representation K H W) (y : W ⊗[K] V)
    (hy : ∀ g, (σ g).rTensor V y = y) :
    y ∈ LinearMap.range (LinearMap.rTensor V σ.invariants.subtype) := by
  classical
  let b := Module.Free.chooseBasis K V
  set c := TensorProduct.equivFinsuppOfBasisRight b y with hc
  have key : ∀ i g (z : W ⊗[K] V),
      TensorProduct.rid K W ((b.coord i).lTensor W ((σ g).rTensor V z))
      = σ g (TensorProduct.rid K W ((b.coord i).lTensor W z)) := by
    intro i g z
    induction z using TensorProduct.inductionOn with
    | tmul m n => simp
    | add a d ha hd => simp only [map_add, ha, hd]
  have hmem : ∀ i, c i ∈ σ.invariants := by
    intro i g
    rw [hc, TensorProduct.equivFinsuppOfBasisRight_apply, ← key, hy g]
  have hy' : y = c.sum fun i w => w ⊗ₜ[K] b i := by
    rw [hc, ← TensorProduct.equivFinsuppOfBasisRight_symm_apply, LinearEquiv.symm_apply_apply]
  rw [hy', Finsupp.sum]
  refine Submodule.sum_mem _ fun i _ => ⟨⟨c i, hmem i⟩ ⊗ₜ[K] b i, ?_⟩
  simp

end Generic

/-! ## The three views of a cubic tensor -/

section Views

variable {K : Type} [Field K] {D : Type} [Group D] {V₁ V₂ V₃ : Type} [AddCommGroup V₁]
  [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
  (ρ₁ : Representation K D V₁) (ρ₂ : Representation K D V₂) (ρ₃ : Representation K D V₃)

/-- `κ₂ : (V₁ ⊗ V₃) ⊗ V₂ ≅ V₁ ⊗ (V₂ ⊗ V₃)` as a linear equivalence. -/
noncomputable def kappa₂Equiv : ((V₁ ⊗[K] V₃) ⊗[K] V₂) ≃ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  (TensorProduct.assoc K V₁ V₃ V₂).trans
    (TensorProduct.congr (LinearEquiv.refl K V₁) (TensorProduct.comm K V₃ V₂))

theorem kappa₂Equiv_apply (y : (V₁ ⊗[K] V₃) ⊗[K] V₂) : kappa₂Equiv y = kappa₂ y := by
  induction y using TensorProduct.inductionOn with
  | tmul η v =>
    induction η using TensorProduct.inductionOn with
    | tmul x z => simp [kappa₂Equiv, kappa₂]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem kappa₂Equiv_equivariant (g : D) (y : (V₁ ⊗[K] V₃) ⊗[K] V₂) :
    kappa₂Equiv (((ρ₁.tprod ρ₃).tprod ρ₂) g y) = cubeRep ρ₁ ρ₂ ρ₃ g (kappa₂Equiv y) := by
  induction y using TensorProduct.inductionOn with
  | tmul η v =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, kappa₂Equiv_apply, kappa₂Equiv_apply]
    exact kappa₂_equivariant ρ₁ ρ₂ ρ₃ g η v
  | add a b ha hb => simp only [map_add, ha, hb]

theorem kappa₃_equivariant' (g : D) (y : (V₁ ⊗[K] V₂) ⊗[K] V₃) :
    TensorProduct.assoc K V₁ V₂ V₃ (((ρ₁.tprod ρ₂).tprod ρ₃) g y) =
      cubeRep ρ₁ ρ₂ ρ₃ g (TensorProduct.assoc K V₁ V₂ V₃ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul η v =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul]
    exact kappa₃_equivariant ρ₁ ρ₂ ρ₃ g η v
  | add a b ha hb => simp only [map_add, ha, hb]

end Views

/-! ## Slot modules restricted to one factor -/

section Slots

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- A slot module is trivial on the other factors. -/
theorem sRep_embI_ne (s : Slot t) {i : Fin t} (h : s.1 ≠ i) (g : (Fm i).derived) :
    sRep (Fm := Fm) p s (embI i g) = 1 := by
  have h1 : P6bPrSteps.slotHom (Fm := Fm) p s (Pi.mulSingle i g) = 1 := by
    simp [P6bPrSteps.slotHom, Pi.mulSingle_eq_of_ne h]
  refine LinearMap.ext fun v => ?_
  change ((P6bPrSteps.slotHom (Fm := Fm) p s (Pi.mulSingle i g) : GL _ K) : Matrix _ _ K) *ᵥ v = v
  rw [h1, Units.val_one, Matrix.one_mulVec]

/-- A slot module depends only on its own factor. -/
theorem sRep_eq_embI (s : Slot t) (g : KProd K ns Fm) :
    sRep (Fm := Fm) p s g = sRep (Fm := Fm) p s (embI s.1 (g s.1)) := by
  have : P6bPrSteps.slotHom (Fm := Fm) p s g =
      P6bPrSteps.slotHom (Fm := Fm) p s (Pi.mulSingle s.1 (g s.1)) := by
    simp [P6bPrSteps.slotHom]
  change matRep (P6bPrSteps.slotHom (Fm := Fm) p s) g =
    matRep (P6bPrSteps.slotHom (Fm := Fm) p s) (Pi.mulSingle s.1 (g s.1))
  simp only [matRep, MonoidHom.comp_apply, this]

/-- A slot module has no fixed vector under its own factor. -/
theorem sRep_embI_invariants [Fintype K] (hF : KProd.InRange Fm 64 32) (s : Slot t) {i : Fin t}
    (hs : s.1 = i) : Representation.invariants ((sRep (Fm := Fm) p s).comp (embI i)) = ⊥ := by
  obtain ⟨k, r, d⟩ := s
  simp only at hs
  subst hs
  obtain ⟨hV, hn, hW⟩ := hF k
  obtain ⟨hI, -⟩ := clForm_twistDual_irr_cent (p := p) (Fm k) hV (by omega) (by norm_num : 4 ≤ 32)
    hW r d
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  refine hI.fixed_eq_zero (by omega) fun g => ?_
  have := hv g
  change ((P6bPrSteps.slotHom (Fm := Fm) p (k, r, d) (Pi.mulSingle k g) : GL _ K) : Matrix _ _ K)
    *ᵥ v = v at this
  rwa [slotHom_mulSingle] at this

section Fixed

variable {s₁ s₂ s₃ u : Slot t}

/-- **A factor that does not act on `S_u` fixes the image of `φ`.** -/
theorem fixed_of_factor_ne
    (φ : (Fin (ns u.1) → K) →ₗ[K]
      ((Fin (ns s₁.1) → K) ⊗[K] ((Fin (ns s₂.1) → K) ⊗[K] (Fin (ns s₃.1) → K))))
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p u g =
      cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃) g ∘ₗ φ)
    {i : Fin t} (hu : u.1 ≠ i) (g : (Fm i).derived) (x : Fin (ns u.1) → K) :
    cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃) (embI i g)
      (φ x) = φ x := by
  have := congrArg (fun f => f x) (hφ (embI i g))
  simp only [LinearMap.comp_apply, sRep_embI_ne u hu, one_apply_eq_self] at this
  exact this.symm

end Fixed

/-- A slot module of the factor `i` depends only on the coordinate `i`. -/
theorem sRep_eq_embI' (s : Slot t) {i : Fin t} (hs : s.1 = i) (g : KProd K ns Fm) :
    sRep (Fm := Fm) p s g = sRep (Fm := Fm) p s (embI i (g i)) := by
  obtain ⟨k, r, d⟩ := s
  simp only at hs
  subst hs
  exact sRep_eq_embI _ g

/-- The pairing invariants of two slots of the factor `i` are their invariants under `D_i`. -/
theorem invariants_embI_le (s s' : Slot t) {i : Fin t} (hs : s.1 = i) (hs' : s'.1 = i) :
    Representation.invariants (((sRep (Fm := Fm) p s).tprod (sRep (Fm := Fm) p s')).comp
      (embI i)) ≤ ((sRep (Fm := Fm) p s).tprod (sRep (Fm := Fm) p s')).invariants := by
  intro w hw g
  rw [Representation.tprod_apply, sRep_eq_embI' s hs, sRep_eq_embI' s' hs']
  exact hw (g i)

variable {s₁ s₂ s₃ u : Slot t}
  (φ : (Fin (ns u.1) → K) →ₗ[K]
      ((Fin (ns s₁.1) → K) ⊗[K] ((Fin (ns s₂.1) → K) ⊗[K] (Fin (ns s₃.1) → K))))

local notation "ρT" => cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃)

/-- **Only the first position belongs to a factor `i ≠ u.1`**: then `φ = 0`. -/
theorem hom_eq_zero_of_alone₁ [Fintype K] (hF : KProd.InRange Fm 64 32)
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p u g = ρT g ∘ₗ φ) {i : Fin t}
    (h₁ : s₁.1 = i) (h₂ : s₂.1 ≠ i) (h₃ : s₃.1 ≠ i) (hu : u.1 ≠ i) : φ = 0 := by
  refine LinearMap.ext fun x => ?_
  refine rTensor_fixed_eq_zero _ (sRep_embI_invariants (p := p) hF s₁ h₁) (φ x) fun g => ?_
  have h := fixed_of_factor_ne φ hφ hu g x
  rw [cubeRep, Representation.tprod_apply, Representation.tprod_apply, sRep_embI_ne s₂ h₂,
    sRep_embI_ne s₃ h₃, TensorProduct.map_one] at h
  exact h

/-- **Only the second position belongs to a factor `i ≠ u.1`**: then `φ = 0`. -/
theorem hom_eq_zero_of_alone₂ [Fintype K] (hF : KProd.InRange Fm 64 32)
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p u g = ρT g ∘ₗ φ) {i : Fin t}
    (h₁ : s₁.1 ≠ i) (h₂ : s₂.1 = i) (h₃ : s₃.1 ≠ i) (hu : u.1 ≠ i) : φ = 0 := by
  refine LinearMap.ext fun x => ?_
  have h0 : kappa₂Equiv.symm (φ x) = 0 := by
    refine lTensor_fixed_eq_zero _ (sRep_embI_invariants (p := p) hF s₂ h₂) _ fun g => ?_
    apply kappa₂Equiv.injective
    have h := kappa₂Equiv_equivariant (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
      (sRep (Fm := Fm) p s₃) (embI i g) (kappa₂Equiv.symm (φ x))
    rw [LinearEquiv.apply_symm_apply, fixed_of_factor_ne φ hφ hu g x, Representation.tprod_apply,
      Representation.tprod_apply, sRep_embI_ne s₁ h₁, sRep_embI_ne s₃ h₃,
      TensorProduct.map_one] at h
    exact h.trans (LinearEquiv.apply_symm_apply _ _).symm
  have := congrArg kappa₂Equiv h0
  rwa [LinearEquiv.apply_symm_apply, LinearEquiv.map_zero] at this

/-- **Only the third position belongs to a factor `i ≠ u.1`**: then `φ = 0`. -/
theorem hom_eq_zero_of_alone₃ [Fintype K] (hF : KProd.InRange Fm 64 32)
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p u g = ρT g ∘ₗ φ) {i : Fin t}
    (h₁ : s₁.1 ≠ i) (h₂ : s₂.1 ≠ i) (h₃ : s₃.1 = i) (hu : u.1 ≠ i) : φ = 0 := by
  refine LinearMap.ext fun x => ?_
  have h0 : (TensorProduct.assoc K _ _ _).symm (φ x) = 0 := by
    refine lTensor_fixed_eq_zero _ (sRep_embI_invariants (p := p) hF s₃ h₃) _ fun g => ?_
    apply (TensorProduct.assoc K _ _ _).injective
    have h := kappa₃_equivariant' (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
      (sRep (Fm := Fm) p s₃) (embI i g) ((TensorProduct.assoc K _ _ _).symm (φ x))
    rw [LinearEquiv.apply_symm_apply, fixed_of_factor_ne φ hφ hu g x, Representation.tprod_apply,
      Representation.tprod_apply, sRep_embI_ne s₁ h₁, sRep_embI_ne s₂ h₂,
      TensorProduct.map_one] at h
    exact h.trans (LinearEquiv.apply_symm_apply _ _).symm
  have := congrArg (TensorProduct.assoc K _ _ _) h0
  rwa [LinearEquiv.apply_symm_apply, LinearEquiv.map_zero] at this

theorem range_lTensor_mono {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {X Y : Submodule K W} (h : X ≤ Y) :
    LinearMap.range (LinearMap.lTensor V X.subtype) ≤
      LinearMap.range (LinearMap.lTensor V Y.subtype) := by
  rw [show X.subtype = Y.subtype ∘ₗ Submodule.inclusion h from rfl, LinearMap.lTensor_comp]
  exact LinearMap.range_comp_le_range _ _

theorem range_rTensor_mono {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {X Y : Submodule K W} (h : X ≤ Y) :
    LinearMap.range (LinearMap.rTensor V X.subtype) ≤
      LinearMap.range (LinearMap.rTensor V Y.subtype) := by
  rw [show X.subtype = Y.subtype ∘ₗ Submodule.inclusion h from rfl, LinearMap.rTensor_comp]
  exact LinearMap.range_comp_le_range _ _

/-- **The second and third positions belong to a factor `i ≠ u.1`, the first does not**: then
`φ(S_u) ≤ T₁ ⊗ B₁ ≤ J(T)`. -/
theorem hom_range_le_of_pair₁
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p u g = ρT g ∘ₗ φ) {i : Fin t}
    (h₁ : s₁.1 ≠ i) (h₂ : s₂.1 = i) (h₃ : s₃.1 = i) (hu : u.1 ≠ i) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
      (sRep (Fm := Fm) p s₃) := by
  rintro _ ⟨x, rfl⟩
  have hmem := mem_range_lTensor_invariants
    (((sRep (Fm := Fm) p s₂).tprod (sRep (Fm := Fm) p s₃)).comp (embI i)) (φ x) fun g => by
      have h := fixed_of_factor_ne φ hφ hu g x
      rw [cubeRep, Representation.tprod_apply, sRep_embI_ne s₁ h₁] at h
      exact h
  obtain ⟨a, ha⟩ := range_lTensor_mono
    (Y := pB₁ (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃)) (invariants_embI_le s₂ s₃ h₂ h₃) hmem
  refine ⟨(a, 0, 0), ?_⟩
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, add_zero]
  exact ha

/-- **The first and third positions belong to a factor `i ≠ u.1`, the second does not**: then
`φ(S_u) ≤ κ₂(B₂ ⊗ T₂) ≤ J(T)`. -/
theorem hom_range_le_of_pair₂
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p u g = ρT g ∘ₗ φ) {i : Fin t}
    (h₁ : s₁.1 = i) (h₂ : s₂.1 ≠ i) (h₃ : s₃.1 = i) (hu : u.1 ≠ i) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
      (sRep (Fm := Fm) p s₃) := by
  rintro _ ⟨x, rfl⟩
  have hmem := mem_range_rTensor_invariants
    (((sRep (Fm := Fm) p s₁).tprod (sRep (Fm := Fm) p s₃)).comp (embI i))
    (kappa₂Equiv.symm (φ x)) fun g => by
      apply kappa₂Equiv.injective
      have h := kappa₂Equiv_equivariant (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
        (sRep (Fm := Fm) p s₃) (embI i g) (kappa₂Equiv.symm (φ x))
      rw [LinearEquiv.apply_symm_apply, fixed_of_factor_ne φ hφ hu g x,
        Representation.tprod_apply, sRep_embI_ne s₂ h₂] at h
      exact h.trans (LinearEquiv.apply_symm_apply _ _).symm
  obtain ⟨a, ha⟩ := range_rTensor_mono
    (Y := pB₂ (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₃)) (invariants_embI_le s₁ s₃ h₁ h₃) hmem
  refine ⟨(0, a, 0), ?_⟩
  have : kappa₂ (LinearMap.rTensor _ (pB₂ (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₃)).subtype a)
      = φ x := by
    rw [← kappa₂Equiv_apply]
    erw [ha]
    exact LinearEquiv.apply_symm_apply _ _
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, zero_add, add_zero,
    LinearMap.comp_apply]
  exact this

/-- **The first and second positions belong to a factor `i ≠ u.1`, the third does not**: then
`φ(S_u) ≤ κ₃(B₃ ⊗ T₃) ≤ J(T)`. -/
theorem hom_range_le_of_pair₃
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p u g = ρT g ∘ₗ φ) {i : Fin t}
    (h₁ : s₁.1 = i) (h₂ : s₂.1 = i) (h₃ : s₃.1 ≠ i) (hu : u.1 ≠ i) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
      (sRep (Fm := Fm) p s₃) := by
  rintro _ ⟨x, rfl⟩
  have hmem := mem_range_rTensor_invariants
    (((sRep (Fm := Fm) p s₁).tprod (sRep (Fm := Fm) p s₂)).comp (embI i))
    ((TensorProduct.assoc K _ _ _).symm (φ x)) fun g => by
      apply (TensorProduct.assoc K _ _ _).injective
      have h := kappa₃_equivariant' (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
        (sRep (Fm := Fm) p s₃) (embI i g) ((TensorProduct.assoc K _ _ _).symm (φ x))
      rw [LinearEquiv.apply_symm_apply, fixed_of_factor_ne φ hφ hu g x,
        Representation.tprod_apply, sRep_embI_ne s₃ h₃] at h
      exact h.trans (LinearEquiv.apply_symm_apply _ _).symm
  obtain ⟨a, ha⟩ := range_rTensor_mono
    (Y := pB₃ (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)) (invariants_embI_le s₁ s₂ h₁ h₂) hmem
  refine ⟨(0, 0, a), ?_⟩
  have : kappa₃ (LinearMap.rTensor _ (pB₃ (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)).subtype a)
      = φ x := by
    simp only [kappa₃, LinearEquiv.coe_coe]
    erw [ha]
    exact LinearEquiv.apply_symm_apply _ _
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, zero_add,
    LinearMap.comp_apply]
  exact this

/-- **No position belongs to the factor `u.1`**: then `D_{u.1}` acts trivially on `T`, and
`φ = 0` because `S_u` is irreducible and has no fixed vector. -/
theorem hom_eq_zero_of_none [Fintype K] (hF : KProd.InRange Fm 64 32)
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p u g = ρT g ∘ₗ φ)
    (h₁ : s₁.1 ≠ u.1) (h₂ : s₂.1 ≠ u.1) (h₃ : s₃.1 ≠ u.1) : φ = 0 := by
  have hker : ∀ g, ∀ v ∈ LinearMap.ker φ, sRep (Fm := Fm) p u g v ∈ LinearMap.ker φ := by
    intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := congrArg (fun f => f v) (hφ g)
    simp only [LinearMap.comp_apply, hv, map_zero] at this
    exact this
  rcases sRep_irreducible hF u _ hker with h | h
  · exfalso
    have hinv : ∀ v : Fin (ns u.1) → K, v = 0 := by
      intro v
      have hv : v ∈ Representation.invariants ((sRep (Fm := Fm) p u).comp (embI u.1)) := by
        intro g
        apply LinearMap.ker_eq_bot.1 h
        have := congrArg (fun f => f v) (hφ (embI u.1 g))
        simp only [LinearMap.comp_apply] at this
        rw [MonoidHom.comp_apply, this, cubeRep, Representation.tprod_apply,
          Representation.tprod_apply, sRep_embI_ne s₁ h₁, sRep_embI_ne s₂ h₂,
          sRep_embI_ne s₃ h₃, TensorProduct.map_one, TensorProduct.map_one]
        rfl
      rw [sRep_embI_invariants (p := p) hF u rfl] at hv
      exact (Submodule.mem_bot K).1 hv
    have hn := (hF u.1).2.1
    have := congrFun (hinv (Pi.single ⟨0, by omega⟩ 1)) ⟨0, by omega⟩
    simp at this
  · exact LinearMap.ker_eq_top.1 h

/-- **Reduction of `odd_basic_hom_range` to one factor**: unless `S_u, T₁, T₂, T₃` all belong to
the factor `u.1`, the image of every equivariant `φ : S_u → T` lies in `J(T)`. -/
theorem hom_range_le_of_not_same [Fintype K] (hF : KProd.InRange Fm 64 32)
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p u g = ρT g ∘ₗ φ)
    (hnot : ¬(s₁.1 = u.1 ∧ s₂.1 = u.1 ∧ s₃.1 = u.1)) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
      (sRep (Fm := Fm) p s₃) := by
  have hzero : φ = 0 → LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p s₁)
      (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃) := fun h => by
    rw [h, LinearMap.range_zero]; exact bot_le
  by_cases h1 : s₁.1 = u.1
  · by_cases h2 : s₂.1 = u.1
    · have h3 : s₃.1 ≠ u.1 := fun h3 => hnot ⟨h1, h2, h3⟩
      exact hzero (hom_eq_zero_of_alone₃ φ hF hφ (by rw [h1]; exact Ne.symm h3)
        (by rw [h2]; exact Ne.symm h3) rfl (Ne.symm h3))
    · by_cases h3 : s₃.1 = s₂.1
      · exact hom_range_le_of_pair₁ φ hφ (by rw [h1]; exact Ne.symm h2) rfl h3 (Ne.symm h2)
      · exact hzero (hom_eq_zero_of_alone₂ φ hF hφ (by rw [h1]; exact Ne.symm h2) rfl h3
          (Ne.symm h2))
  · by_cases h2 : s₂.1 = s₁.1 <;> by_cases h3 : s₃.1 = s₁.1
    · exact hzero (hom_eq_zero_of_none φ hF hφ h1 (by rw [h2]; exact h1) (by rw [h3]; exact h1))
    · exact hom_range_le_of_pair₃ φ hφ rfl h2 h3 (Ne.symm h1)
    · exact hom_range_le_of_pair₂ φ hφ rfl h2 h3 (Ne.symm h1)
    · exact hzero (hom_eq_zero_of_alone₁ φ hF hφ rfl h2 h3 (Ne.symm h1))

end Slots

end GroupIso.Classical.P6bPrSteps
