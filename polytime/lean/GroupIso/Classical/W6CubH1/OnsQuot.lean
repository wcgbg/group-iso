import GroupIso.Classical.W6CubH1.OnsLift

/-!
# The quotient radical of the nonsplit orthogonal parabolic: blocks and coordinates
(wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab_nonsplit` (`tensor:omega-cubic-cohomology`), namespace
`GroupIso.W6CubH1`. For three-block factors `V_i ≅ A ⊕ Z ⊕ A^*` (`Z = K²`):

* `upZ`, `miZ`, `uZ`, `zZ`: the coordinates and inclusions of the upper and middle blocks;
* `IsRQZ`, `IsRCZ`: the shapes of a quotient radical element `u(X)` (maps `z ∈ Z` to
  `z + X^{[a]} z`) and of a central element on one factor;
* `ιZ₁`, `ιZ₂`, `ιZ₃`: the maps `F(X) = X_i(b)` of `tensor:omega-cubic-cohomology` ("the map `X_i` applies
  `X^{[a_i]} : Z^{[a_i]} → A^{[a_i]}` in position `i` and the identity in the other positions"),
  for `b ∈ Z ⊗ Z ⊗ Z` given by its coefficients; `tbZ b`: the tensor `b` itself in the product of
  the three `Z` blocks;
* `PZ₁`, `PZ₂`, `PZ₃`: the coordinates of the special products of blocks, and the decomposition
  `Qb3_211_Z` etc.;
* `fixed_weight_eqZ`: a fixed tensor of weight `d` lives in the special products of blocks;
  `fixed_rect_equiv`: the coordinates of a fixed tensor form an exactly equivariant map.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

section FactorZ

variable {K : Type} [Field K] {m : ℕ} {V : Type} [AddCommGroup V] [Module K V]
  (e : V ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)))

/-- The coordinates of the upper block. -/
noncomputable def upZ : V →ₗ[K] (Fin m → K) := LinearMap.fst K _ _ ∘ₗ e.toLinearMap

/-- The coordinates of the middle block. -/
noncomputable def miZ : V →ₗ[K] (Fin 2 → K) :=
  LinearMap.fst K _ _ ∘ₗ LinearMap.snd K _ _ ∘ₗ e.toLinearMap

/-- The inclusion of the upper block. -/
noncomputable def uZ : (Fin m → K) →ₗ[K] V := e.symm.toLinearMap ∘ₗ LinearMap.inl K _ _

/-- The inclusion of the middle block. -/
noncomputable def zZ : (Fin 2 → K) →ₗ[K] V :=
  e.symm.toLinearMap ∘ₗ LinearMap.inr K _ _ ∘ₗ LinearMap.inl K _ _

@[simp] theorem upZ_uZ (x : Fin m → K) : upZ e (uZ e x) = x := by simp [upZ, uZ]
@[simp] theorem upZ_zZ (z : Fin 2 → K) : upZ e (zZ e z) = 0 := by simp [upZ, zZ]
@[simp] theorem miZ_uZ (x : Fin m → K) : miZ e (uZ e x) = 0 := by simp [miZ, uZ]
@[simp] theorem miZ_zZ (z : Fin 2 → K) : miZ e (zZ e z) = z := by simp [miZ, zZ]

theorem bq3_uZ (x : Fin m → K) : bq3 e 2 (uZ e x) = uZ e x := by simp [bq3_two, uZ]
theorem bq3_zZ (z : Fin 2 → K) : bq3 e 1 (zZ e z) = zZ e z := by simp [bq3_one, zZ]
theorem bq3_two_Z (v : V) : bq3 e 2 v = uZ e (upZ e v) := rfl
theorem bq3_one_Z (v : V) : bq3 e 1 v = zZ e (miZ e v) := rfl

theorem upZ_bq3 (c : Fin 3) (v : V) : upZ e (bq3 e c v) = if c = 2 then upZ e v else 0 := by
  fin_cases c <;> simp [upZ, bq3_zero, bq3_one, bq3_two]

theorem miZ_bq3 (c : Fin 3) (v : V) : miZ e (bq3 e c v) = if c = 1 then miZ e v else 0 := by
  fin_cases c <;> simp [miZ, bq3_zero, bq3_one, bq3_two]

omit [AddCommGroup V] [Module K V] in
theorem lin_eq_sum {n : ℕ} {W : Type} [AddCommGroup W] [Module K W] (f : (Fin n → K) →ₗ[K] W)
    (x : Fin n → K) : f x = ∑ i, x i • f (ev i) := by
  simp only [← map_smul, ← map_sum]
  congr 1
  ext l
  simp [Finset.sum_apply, Pi.single_apply]

omit [AddCommGroup V] [Module K V] in
/-- Expansion of a pure tensor of three vectors in coordinates. -/
theorem tmul3_expand {n₁ n₂ n₃ : ℕ} {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
    (f₁ : (Fin n₁ → K) →ₗ[K] V₁) (f₂ : (Fin n₂ → K) →ₗ[K] V₂) (f₃ : (Fin n₃ → K) →ₗ[K] V₃)
    (x₁ : Fin n₁ → K) (x₂ : Fin n₂ → K) (x₃ : Fin n₃ → K) :
    f₁ x₁ ⊗ₜ[K] (f₂ x₂ ⊗ₜ[K] f₃ x₃) = ∑ i, ∑ j, ∑ l, (x₁ i * (x₂ j * x₃ l)) •
      (f₁ (ev i) ⊗ₜ[K] (f₂ (ev j) ⊗ₜ[K] f₃ (ev l))) := by
  rw [lin_eq_sum f₁ x₁, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lin_eq_sum f₂ x₂, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_eq_sum f₃ x₃, TensorProduct.tmul_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  congr 1
  ring

variable (f : V →ₗ[K] V)

/-- The shape of a quotient radical element on one factor: `z ↦ z + M z` into the upper block. -/
def IsRQZ (M : Matrix (Fin m) (Fin 2) K) : Prop :=
  ∃ (Nq : (Fin m → K) →ₗ[K] (Fin m → K)) (l : (Fin m → K) →ₗ[K] (Fin 2 → K)), ∀ v,
    e (f v) = ((e v).1 + M *ᵥ (e v).2.1 + Nq (e v).2.2, ((e v).2.1 + l (e v).2.2, (e v).2.2))

/-- The shape of a central radical element on one factor. -/
def IsRCZ : Prop :=
  ∃ Nc : (Fin m → K) →ₗ[K] (Fin m → K), ∀ v, e (f v) = ((e v).1 + Nc (e v).2.2, (e v).2)

variable {e f}

theorem rqZ_z {M : Matrix (Fin m) (Fin 2) K} (h : IsRQZ e f M) (z : Fin 2 → K) :
    f (zZ e z) = zZ e z + uZ e (M *ᵥ z) := by
  obtain ⟨Nq, l, hf⟩ := h
  apply e.injective
  rw [hf]
  simp [zZ, uZ]

theorem rqZ_u {M : Matrix (Fin m) (Fin 2) K} (h : IsRQZ e f M) (x : Fin m → K) :
    f (uZ e x) = uZ e x := by
  obtain ⟨Nq, l, hf⟩ := h
  apply e.injective
  rw [hf]
  simp [uZ]

theorem rqZ_uni {M : Matrix (Fin m) (Fin 2) K} (h : IsRQZ e f M) : IsUni3 e f := by
  obtain ⟨Nq, l, hf⟩ := h
  exact ⟨Matrix.toLin' M, Nq, l, fun v => by rw [hf]; rfl⟩

theorem rcZ_z (h : IsRCZ e f) (z : Fin 2 → K) : f (zZ e z) = zZ e z := by
  obtain ⟨Nc, hf⟩ := h
  apply e.injective
  rw [hf]
  simp [zZ]

theorem rcZ_uni (h : IsRCZ e f) : IsUni3 e f := by
  obtain ⟨Nc, hf⟩ := h
  exact ⟨0, Nc, 0, fun v => by rw [hf]; simp⟩

end FactorZ

section Special

variable {K : Type} [Field K] {m : ℕ} {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
  (e₁ : V₁ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)))
  (e₂ : V₂ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)))
  (e₃ : V₃ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)))

/-- Coefficients of a tensor of `Z ⊗ Z ⊗ Z`. -/
abbrev Cf (K : Type) := Fin 2 → Fin 2 → Fin 2 → K

/-- `X_1(b)`: `X` applied in position one. -/
noncomputable def ιZ₁ (Y : Matrix (Fin m) (Fin 2) K) (b : Cf K) : V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  ∑ p₁, ∑ p₂, ∑ p₃, b p₁ p₂ p₃ • (uZ e₁ (Y *ᵥ ev p₁) ⊗ₜ (zZ e₂ (ev p₂) ⊗ₜ zZ e₃ (ev p₃)))

/-- `X_2(b)`: `X` applied in position two. -/
noncomputable def ιZ₂ (Y : Matrix (Fin m) (Fin 2) K) (b : Cf K) : V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  ∑ p₁, ∑ p₂, ∑ p₃, b p₁ p₂ p₃ • (zZ e₁ (ev p₁) ⊗ₜ (uZ e₂ (Y *ᵥ ev p₂) ⊗ₜ zZ e₃ (ev p₃)))

/-- `X_3(b)`: `X` applied in position three. -/
noncomputable def ιZ₃ (Y : Matrix (Fin m) (Fin 2) K) (b : Cf K) : V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  ∑ p₁, ∑ p₂, ∑ p₃, b p₁ p₂ p₃ • (zZ e₁ (ev p₁) ⊗ₜ (zZ e₂ (ev p₂) ⊗ₜ uZ e₃ (Y *ᵥ ev p₃)))

/-- The tensor `b` in the product of the three middle blocks. -/
noncomputable def tbZ (b : Cf K) : V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  ∑ p₁, ∑ p₂, ∑ p₃, b p₁ p₂ p₃ • (zZ e₁ (ev p₁) ⊗ₜ (zZ e₂ (ev p₂) ⊗ₜ zZ e₃ (ev p₃)))

/-- The coordinate `(k; r, t)` of the product of blocks `A ⊗ Z ⊗ Z`. -/
noncomputable def PZ₁ (k : Fin m) (r t : Fin 2) : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj k ∘ₗ upZ e₁)
    ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj r ∘ₗ miZ e₂)
      (LinearMap.proj t ∘ₗ miZ e₃))

/-- The coordinate `(r; k; t)` of the product of blocks `Z ⊗ A ⊗ Z`. -/
noncomputable def PZ₂ (k : Fin m) (r t : Fin 2) : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj r ∘ₗ miZ e₁)
    ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj k ∘ₗ upZ e₂)
      (LinearMap.proj t ∘ₗ miZ e₃))

/-- The coordinate `(r; t; k)` of the product of blocks `Z ⊗ Z ⊗ A`. -/
noncomputable def PZ₃ (k : Fin m) (r t : Fin 2) : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj r ∘ₗ miZ e₁)
    ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj t ∘ₗ miZ e₂)
      (LinearMap.proj k ∘ₗ upZ e₃))

theorem PZ₁_tmul (k : Fin m) (r t : Fin 2) (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    PZ₁ e₁ e₂ e₃ k r t (v₁ ⊗ₜ (v₂ ⊗ₜ v₃)) = upZ e₁ v₁ k * (miZ e₂ v₂ r * miZ e₃ v₃ t) := by
  simp [PZ₁]

theorem PZ₂_tmul (k : Fin m) (r t : Fin 2) (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    PZ₂ e₁ e₂ e₃ k r t (v₁ ⊗ₜ (v₂ ⊗ₜ v₃)) = miZ e₁ v₁ r * (upZ e₂ v₂ k * miZ e₃ v₃ t) := by
  simp [PZ₂]

theorem PZ₃_tmul (k : Fin m) (r t : Fin 2) (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    PZ₃ e₁ e₂ e₃ k r t (v₁ ⊗ₜ (v₂ ⊗ₜ v₃)) = miZ e₁ v₁ r * (miZ e₂ v₂ t * upZ e₃ v₃ k) := by
  simp [PZ₃]

/-- **The component in `A ⊗ Z ⊗ Z`** in coordinates. -/
theorem Qb3_211_Z (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Qb3 e₁ e₂ e₃ (2, 1, 1) w = ∑ k, ∑ r, ∑ t, PZ₁ e₁ e₂ e₃ k r t w •
      (uZ e₁ (ev k) ⊗ₜ (zZ e₂ (ev r) ⊗ₜ zZ e₃ (ev t))) := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      simp only [Qb3, TensorProduct.map_tmul, bq3_two_Z, bq3_one_Z, PZ₁_tmul]
      exact tmul3_expand _ _ _ _ _ _
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy, add_smul, Finset.sum_add_distrib]
  | add x y hx hy => simp only [map_add, hx, hy, add_smul, Finset.sum_add_distrib]

/-- **The component in `Z ⊗ A ⊗ Z`** in coordinates. -/
theorem Qb3_121_Z (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Qb3 e₁ e₂ e₃ (1, 2, 1) w = ∑ r, ∑ k, ∑ t, PZ₂ e₁ e₂ e₃ k r t w •
      (zZ e₁ (ev r) ⊗ₜ (uZ e₂ (ev k) ⊗ₜ zZ e₃ (ev t))) := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      simp only [Qb3, TensorProduct.map_tmul, bq3_two_Z, bq3_one_Z, PZ₂_tmul]
      exact tmul3_expand _ _ _ _ _ _
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy, add_smul, Finset.sum_add_distrib]
  | add x y hx hy => simp only [map_add, hx, hy, add_smul, Finset.sum_add_distrib]

/-- **The component in `Z ⊗ Z ⊗ A`** in coordinates. -/
theorem Qb3_112_Z (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Qb3 e₁ e₂ e₃ (1, 1, 2) w = ∑ r, ∑ t, ∑ k, PZ₃ e₁ e₂ e₃ k r t w •
      (zZ e₁ (ev r) ⊗ₜ (zZ e₂ (ev t) ⊗ₜ uZ e₃ (ev k))) := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      simp only [Qb3, TensorProduct.map_tmul, bq3_two_Z, bq3_one_Z, PZ₃_tmul]
      exact tmul3_expand _ _ _ _ _ _
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy, add_smul, Finset.sum_add_distrib]
  | add x y hx hy => simp only [map_add, hx, hy, add_smul, Finset.sum_add_distrib]

end Special

section Fixed

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ} {L₀ : Subgroup (GL (Fin m) K)}
  {S : Type} [CommGroup S] {ν : S →* GL (Fin 2) K}

omit [Fintype K] in
/-- **A fixed tensor of weight `d` lives in the special blocks** (`tensor:omega-cubic-cohomology`). -/
theorem fixed_weight_eqZ {V₁ V₂ V₃ D : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
    [Module K V₂] [AddCommGroup V₃] [Module K V₃] [AddCommGroup D] [Module K D]
    {ρ₁ : Representation K (L₀ × S) V₁} {ρ₂ : Representation K (L₀ × S) V₂}
    {ρ₃ : Representation K (L₀ × S) V₃} {e₁ e₂ e₃} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (h₁ : IsBlockZ L₀ ν ρ₁ e₁ a₁ b₁) (h₂ : IsBlockZ L₀ ν ρ₂ e₂ a₂ b₂)
    (h₃ : IsBlockZ L₀ ν ρ₃ e₃ a₃ b₃) (τ : Representation K (L₀ × S) D) (d : ℕ)
    (hH0 : ∀ β, wt3 β = d → ¬ SpecialB β → H0Zero (tp τ (tp (blkOfZ h₁ β.1).σ
      (tp (blkOfZ h₂ β.2.1).σ (blkOfZ h₃ β.2.2).σ))))
    (y : D ⊗[K] (V₁ ⊗[K] (V₂ ⊗[K] V₃))) (hy : ∀ g, tp τ (tp ρ₁ (tp ρ₂ ρ₃)) g y = y)
    (hyd : LinearMap.lTensor D (piW3 e₁ e₂ e₃ d) y = y) :
    y = ∑ β, if wt3 β = d ∧ SpecialB β then LinearMap.lTensor D (Qb3 e₁ e₂ e₃ β) y else 0 := by
  conv_lhs => rw [← hyd, lTensor_piW3_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases hw : wt3 β = d
  · by_cases hs : SpecialB β
    · rw [iteT hw, iteT ⟨hw, hs⟩]
    · rw [iteT hw, iteF (fun h => hs h.2)]
      have := lTensor_blk_zero τ (blkOfZ h₁ β.1) (blkOfZ h₂ β.2.1) (blkOfZ h₃ β.2.2)
        (hH0 β hw hs) y hy
      rwa [blkOfZ_bq, blkOfZ_bq, blkOfZ_bq] at this
  · rw [iteF hw, iteF (fun h => hw h.1)]

end Fixed

section Coord

variable {K : Type} [Field K] {m k : ℕ} {L : Type} [Group L] {W : Type} [AddCommGroup W]
  [Module K W]

theorem coordMapR_lTensor {W' : Type} [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    (y : ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W) (X : Matrix (Fin m) (Fin k) K) :
    coordMapR (LinearMap.lTensor _ f y) X = f (coordMapR y X) := by
  simp only [coordMapR_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  congr 1
  induction y using TensorProduct.inductionOn with
  | tmul d w =>
    induction d using TensorProduct.inductionOn with
    | tmul u v => simp [coordR_tmul]
    | add d d' hd hd' => simp only [TensorProduct.add_tmul, map_add, hd, hd']
  | add y y' hy hy' => simp only [map_add, hy, hy']

theorem coordMapR_add (y y' : ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W)
    (X : Matrix (Fin m) (Fin k) K) : coordMapR (y + y') X = coordMapR y X + coordMapR y' X := by
  simp only [coordMapR_apply, map_add, smul_add, Finset.sum_add_distrib]

theorem coordMapR_tmul (u : Fin m → K) (v : Fin k → K) (w : W) (X : Matrix (Fin m) (Fin k) K) :
    coordMapR ((u ⊗ₜ[K] v) ⊗ₜ[K] w) X = (u ⬝ᵥ (X *ᵥ v)) • w := by
  simp only [coordMapR_apply, coordR_tmul, smul_smul, ← Finset.sum_smul]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-- The coordinates of a transformed tensor. -/
theorem coordMapR_map (ρ : Representation K L W) (α : Representation K L (Fin m → K))
    (β : Representation K L (Fin k → K)) (g : L) (y : ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W)
    (X : Matrix (Fin m) (Fin k) K) :
    coordMapR (tp (tp α β) ρ g y) X =
      ρ g (coordMapR y ((LinearMap.toMatrix' (α g))ᵀ * X * LinearMap.toMatrix' (β g))) := by
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => rw [map_add, coordMapR_add, coordMapR_add, hy, hy', map_add]
  | tmul d w =>
    induction d using TensorProduct.inductionOn with
    | add d d' hd hd' =>
      rw [TensorProduct.add_tmul, map_add, coordMapR_add, coordMapR_add, hd, hd', map_add]
    | tmul u v =>
      simp only [tp_apply, TensorProduct.map_tmul, coordMapR_tmul, map_smul]
      congr 1
      rw [← LinearMap.toMatrix'_mulVec (α g) u, ← LinearMap.toMatrix'_mulVec (β g) v,
        ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Fixed tensors give equivariant maps** (`tensor:omega-cubic-cohomology`). -/
theorem fixed_rect_equiv [CharP K 2] (ρ : Representation K L W) (μ : L →* GL (Fin m) K)
    (κ : L →* GL (Fin k) K) (a b : ℕ) (y : ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W)
    (hy : ∀ g, tp (tp (basic 2 μ (a, true)) (basic 2 κ (b, true))) ρ g y = y) (g : L)
    (X : Matrix (Fin m) (Fin k) K) :
    coordMapR y (tw a (μ g) * X * (tw b (κ g))ᵀ) = ρ g (coordMapR y X) := by
  have h := coordMapR_map ρ (basic 2 μ (a, true)) (basic 2 κ (b, true)) g y
    (tw a (μ g) * X * (tw b (κ g))ᵀ)
  rw [hy g] at h
  rw [h]
  congr 1
  have hA : LinearMap.toMatrix' (basic 2 μ (a, true) g) =
      ((((twistHom 2 m a (μ g))⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K)ᵀ := by
    change LinearMap.toMatrix' (Matrix.toLin' _) = _
    rw [LinearMap.toMatrix'_toLin']
    rfl
  have hB : LinearMap.toMatrix' (basic 2 κ (b, true) g) =
      ((((twistHom 2 k b (κ g))⁻¹ : GL (Fin k) K)) : Matrix (Fin k) (Fin k) K)ᵀ := by
    change LinearMap.toMatrix' (Matrix.toLin' _) = _
    rw [LinearMap.toMatrix'_toLin']
    rfl
  rw [hA, hB, Matrix.transpose_transpose]
  have hP : (((twistHom 2 m a (μ g))⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      tw a (μ g) = 1 := by rw [tw, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hR : (((twistHom 2 k b (κ g))⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *
      tw b (κ g) = 1 := by rw [tw, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.one_mul, Matrix.mul_assoc,
    ← Matrix.transpose_mul, hR, Matrix.transpose_one, Matrix.mul_one]

end Coord

end GroupIso.W6CubH1
