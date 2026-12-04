import GroupIso.Classical.W6CubH1.OddLead

/-!
# The quotient of the radical of the odd unitary parabolic (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`), namespace
`GroupIso.W6CubH1`. Let `f : K^m → T` be the weight-`d` part of a radical cocycle on the quotient
parameters (additive and Levi-equivariant modulo `J`, `X ↦ χ(A)^{-1} A X`):

* `quo_nomap`: if no special product of blocks has weight `d` (`d ≠ 4`), `f` takes values in `J`
  ("A first nonzero weight ... lifts uniquely to `T_d`. The possible maps into `T_d` have exactly
  one factor that is a twist of `A` or its dual ... and only in weight four", `tensor:su-cubic-cohomology`);
* `quo_wt4`: in weight four, `f(X) ≡ Σ_i γ_i ι_i(X^{[a_i]})` modulo `J`, where `ι_i` puts its
  argument in the upper block of position `i` and `t` in the other two positions ("Their value has
  the form `γ₁X^{[r₁]} ⊗ t ⊗ t + γ₂ t ⊗ X^{[r₂]} ⊗ t + γ₃ t ⊗ t ⊗ X^{[r₃]}`", `tensor:su-cubic-cohomology`).

All proved; no cited axiom (the inputs of `tensor:gl-cohomology` are hypotheses).
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

local notation "LG" => (⊤ : Subgroup (GL (Fin m) K))

section Setting

variable {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃] {ρ₁ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₁}
  {ρ₂ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₂}
  {ρ₃ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₃}
  {e₁ : V₁ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))} {e₂ : V₂ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))}
  {e₃ : V₃ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} {N₁ N₂ N₃ : ℤ}

omit [Fintype K] in
/-- The weight projections commute with the Levi. -/
theorem piW3_comm_levi (h₁ : IsBlock3 ρ₁ e₁ a₁ N₁ b₁) (h₂ : IsBlock3 ρ₂ e₂ a₂ N₂ b₂)
    (h₃ : IsBlock3 ρ₃ e₃ a₃ N₃ b₃) (d : ℕ) (A : LG) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    piW3 e₁ e₂ e₃ d (tp ρ₁ (tp ρ₂ ρ₃) A w) = tp ρ₁ (tp ρ₂ ρ₃) A (piW3 e₁ e₂ e₃ d w) :=
  piW3_comm e₁ e₂ e₃ (ρ₁ A) (ρ₂ A) (ρ₃ A) (bq3_comm_of_block h₁ A) (bq3_comm_of_block h₂ A)
    (bq3_comm_of_block h₃ A) d w

omit [Fintype K] [CharP K 2] in
theorem coordMap_lTensor {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W']
    [Module K W'] (f : W →ₗ[K] W') (y : (Fin m → K) ⊗[K] W) (Z : Fin m → K) :
    coordMap (LinearMap.lTensor _ f y) Z = f (coordMap y Z) := by
  simp only [coordMap_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  induction y using TensorProduct.inductionOn with
  | tmul u w => simp [coordV_tmul]
  | add y y' hy hy' => simp only [map_add, hy, hy']

/-- **No maps from the quotient radical parameters outside weight four** (`tensor:su-cubic-cohomology`). -/
theorem quo_nomap (hGL : GLInputs (K := K) LG) (hm : 6 ≤ m) (h₁ : IsBlock3 ρ₁ e₁ a₁ N₁ b₁)
    (h₂ : IsBlock3 ρ₂ e₂ a₂ N₂ b₂) (h₃ : IsBlock3 ρ₃ e₃ a₃ N₃ b₃) (Nχ : ℤ)
    (hχ : ∀ a, dch K m (2 ^ a * Nχ) ≠ 1) (J : Submodule K (V₁ ⊗[K] (V₂ ⊗[K] V₃)))
    (hJ : ∀ g, ∀ x ∈ J, tp ρ₁ (tp ρ₂ ρ₃) g x ∈ J)
    (h1 : ∀ a, H1QuotZero (tp (parD (chiA (dch K m Nχ) a) a) (tp ρ₁ (tp ρ₂ ρ₃)))
      (tJV J).toAddSubgroup ⊥)
    (d : ℕ) (hπJ : ∀ x ∈ J, piW3 e₁ e₂ e₃ d x ∈ J) (hd : ∀ β, wt3 β = d → ¬ SpecialB β)
    (f : (Fin m → K) → V₁ ⊗[K] (V₂ ⊗[K] V₃)) (hπf : ∀ X, piW3 e₁ e₂ e₃ d (f X) = f X)
    (hadd : ∀ X Y, f (X + Y) - (f X + f Y) ∈ J)
    (heq : ∀ (A : LG) X, f ((((dch K m Nχ A)⁻¹ : Kˣ) : K) • ((A : GL (Fin m) K) *ᵥ X)) -
      tp ρ₁ (tp ρ₂ ρ₃) A (f X) ∈ J) :
    ∀ X, f X ∈ J := by
  obtain ⟨y, hyfix, hyπ, hy⟩ := add_vec_lift (tp ρ₁ (tp ρ₂ ρ₃)) J hJ (piW3 e₁ e₂ e₃ d)
    (fun A w => piW3_comm_levi h₁ h₂ h₃ d A w) hπJ
    (fun w => by rw [piW3_mul, iteT rfl]) (dch K m Nχ) h1 f hπf hadd heq
  have hy0 : ∀ a, y a = 0 := by
    intro a
    have := fixed_weight_eq h₁ h₂ h₃ (parD (chiA (dch K m Nχ) a) a) d
      (fun β hw hs => quo_h0_beta hGL hm Nχ a (hχ a) h₁ h₂ h₃ β hs) (y a) (hyfix a) (hyπ a)
    rw [this]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [iteF (fun h => hd β h.1 h.2)]
  intro X
  have := hy X
  simpa [hy0, coordMap_apply] using this

end Setting

/-! ## The special blocks -/

section Special

variable {V V₁ V₂ V₃ : Type} [AddCommGroup V] [Module K V] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]

/-- The basis vector `t` of the middle block. -/
noncomputable def tvec (e : V ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))) : V := e.symm (0, (1, 0))

/-- A vector of the upper block. -/
noncomputable def uvec (e : V ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))) : (Fin m → K) →ₗ[K] V :=
  e.symm.toLinearMap ∘ₗ LinearMap.inl K (Fin m → K) (K × (Fin m → K))

/-- The coordinate of the middle block. -/
noncomputable def midf (e : V ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))) : V →ₗ[K] K :=
  LinearMap.fst K K (Fin m → K) ∘ₗ LinearMap.snd K (Fin m → K) (K × (Fin m → K)) ∘ₗ e.toLinearMap

/-- The coordinates of the upper block. -/
noncomputable def upf (e : V ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))) : V →ₗ[K] (Fin m → K) :=
  LinearMap.fst K (Fin m → K) (K × (Fin m → K)) ∘ₗ e.toLinearMap

variable (e₁ : V₁ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)))
  (e₂ : V₂ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))) (e₃ : V₃ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)))

/-- `x ⊗ t ⊗ t`. -/
noncomputable def ιs₁ : (Fin m → K) →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  (TensorProduct.mk K V₁ (V₂ ⊗[K] V₃)).flip (tvec e₂ ⊗ₜ tvec e₃) ∘ₗ uvec e₁
/-- `t ⊗ x ⊗ t`. -/
noncomputable def ιs₂ : (Fin m → K) →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  TensorProduct.mk K V₁ (V₂ ⊗[K] V₃) (tvec e₁) ∘ₗ
    (TensorProduct.mk K V₂ V₃).flip (tvec e₃) ∘ₗ uvec e₂
/-- `t ⊗ t ⊗ x`. -/
noncomputable def ιs₃ : (Fin m → K) →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  TensorProduct.mk K V₁ (V₂ ⊗[K] V₃) (tvec e₁) ∘ₗ TensorProduct.mk K V₂ V₃ (tvec e₂) ∘ₗ uvec e₃

omit [Fintype K] [CharP K 2] in
theorem ιs₁_apply (x : Fin m → K) : ιs₁ e₁ e₂ e₃ x = uvec e₁ x ⊗ₜ (tvec e₂ ⊗ₜ tvec e₃) := rfl
omit [Fintype K] [CharP K 2] in
theorem ιs₂_apply (x : Fin m → K) : ιs₂ e₁ e₂ e₃ x = tvec e₁ ⊗ₜ (uvec e₂ x ⊗ₜ tvec e₃) := rfl
omit [Fintype K] [CharP K 2] in
theorem ιs₃_apply (x : Fin m → K) : ιs₃ e₁ e₂ e₃ x = tvec e₁ ⊗ₜ (tvec e₂ ⊗ₜ uvec e₃ x) := rfl

/-- The coefficient of `· ⊗ t ⊗ t`. -/
noncomputable def Ps₁ : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] (Fin m → K) :=
  (TensorProduct.rid K (Fin m → K)).toLinearMap ∘ₗ TensorProduct.map (upf e₁)
    ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (midf e₂) (midf e₃))
/-- The coefficient of `t ⊗ · ⊗ t`. -/
noncomputable def Ps₂ : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] (Fin m → K) :=
  (TensorProduct.lid K (Fin m → K)).toLinearMap ∘ₗ TensorProduct.map (midf e₁)
    ((TensorProduct.rid K (Fin m → K)).toLinearMap ∘ₗ TensorProduct.map (upf e₂) (midf e₃))
/-- The coefficient of `t ⊗ t ⊗ ·`. -/
noncomputable def Ps₃ : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] (Fin m → K) :=
  (TensorProduct.lid K (Fin m → K)).toLinearMap ∘ₗ TensorProduct.map (midf e₁)
    ((TensorProduct.lid K (Fin m → K)).toLinearMap ∘ₗ TensorProduct.map (midf e₂) (upf e₃))

omit [Fintype K] [CharP K 2] in
theorem bq3_one_eq (e : V ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))) (v : V) :
    bq3 e 1 v = midf e v • tvec e := by
  rw [bq3_one, tvec, ← map_smul]
  congr 1
  simp [midf]

omit [Fintype K] [CharP K 2] in
theorem bq3_two_eq (e : V ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))) (v : V) :
    bq3 e 2 v = uvec e (upf e v) := rfl

omit [Fintype K] [CharP K 2] in
theorem Qb3_211 (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Qb3 e₁ e₂ e₃ (2, 1, 1) w = ιs₁ e₁ e₂ e₃ (Ps₁ e₁ e₂ e₃ w) := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      simp only [Qb3, TensorProduct.map_tmul, bq3_one_eq, bq3_two_eq, Ps₁, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, TensorProduct.rid_tmul, map_smul, ιs₁_apply,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_eq_mul, smul_smul]
      congr 1
      ring
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype K] [CharP K 2] in
theorem Qb3_121 (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Qb3 e₁ e₂ e₃ (1, 2, 1) w = ιs₂ e₁ e₂ e₃ (Ps₂ e₁ e₂ e₃ w) := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      simp only [Qb3, TensorProduct.map_tmul, bq3_one_eq, bq3_two_eq, Ps₂, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, TensorProduct.rid_tmul, map_smul, ιs₂_apply,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype K] [CharP K 2] in
theorem Qb3_112 (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Qb3 e₁ e₂ e₃ (1, 1, 2) w = ιs₃ e₁ e₂ e₃ (Ps₃ e₁ e₂ e₃ w) := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      simp only [Qb3, TensorProduct.map_tmul, bq3_one_eq, bq3_two_eq, Ps₃, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul, ιs₃_apply,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype K] [CharP K 2] in
theorem sum_special {W : Type} [AddCommGroup W] (F : Fin 3 × Fin 3 × Fin 3 → W) :
    ∑ β, (if wt3 β = 4 ∧ SpecialB β then F β else 0) = F (2, 1, 1) + F (1, 2, 1) + F (1, 1, 2) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp [SpecialB, wt3]
  abel

end Special

section Equiv

variable {V V₁ V₂ V₃ : Type} [AddCommGroup V] [Module K V] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]

omit [Fintype K] in
theorem upf_block {ρ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V} {e} {a b : ℕ} {N : ℤ}
    (h : IsBlock3 ρ e a N b) (A : LG) (v : V) : upf e (ρ A v) = tw a A *ᵥ upf e v :=
  congrArg Prod.fst (h A v)

omit [Fintype K] in
theorem midf_block {ρ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V} {e} {a b : ℕ} {N : ℤ}
    (h : IsBlock3 ρ e a N b) (A : LG) (v : V) :
    midf e (ρ A v) = ((dch K m N A : Kˣ) : K) * midf e v :=
  congrArg (fun x => x.2.1) (h A v)

variable {ρ₁ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₁}
  {ρ₂ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₂}
  {ρ₃ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₃}
  {e₁ : V₁ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))} {e₂ : V₂ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))}
  {e₃ : V₃ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} {N₁ N₂ N₃ : ℤ}
  (h₁ : IsBlock3 ρ₁ e₁ a₁ N₁ b₁) (h₂ : IsBlock3 ρ₂ e₂ a₂ N₂ b₂) (h₃ : IsBlock3 ρ₃ e₃ a₃ N₃ b₃)
include h₁ h₂ h₃

omit [Fintype K] in
theorem Ps₁_equiv (A : LG) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Ps₁ e₁ e₂ e₃ (tp ρ₁ (tp ρ₂ ρ₃) A w) =
      (((dch K m N₂ * dch K m N₃) A : Kˣ) : K) • (tw a₁ A *ᵥ Ps₁ e₁ e₂ e₃ w) := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      simp only [tp_apply, TensorProduct.map_tmul, Ps₁, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, TensorProduct.rid_tmul, upf_block h₁, midf_block h₂,
        midf_block h₃, smul_eq_mul, Matrix.mulVec_smul, smul_smul, MonoidHom.mul_apply,
        Units.val_mul]
      congr 1
      ring
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add, Matrix.mulVec_add, smul_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mulVec_add, smul_add]

omit [Fintype K] in
theorem Ps₂_equiv (A : LG) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Ps₂ e₁ e₂ e₃ (tp ρ₁ (tp ρ₂ ρ₃) A w) =
      (((dch K m N₁ * dch K m N₃) A : Kˣ) : K) • (tw a₂ A *ᵥ Ps₂ e₁ e₂ e₃ w) := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      simp only [tp_apply, TensorProduct.map_tmul, Ps₂, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, TensorProduct.rid_tmul, midf_block h₁, upf_block h₂,
        midf_block h₃, Matrix.mulVec_smul, smul_smul, MonoidHom.mul_apply,
        Units.val_mul]
      congr 1
      ring
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add, Matrix.mulVec_add, smul_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mulVec_add, smul_add]

omit [Fintype K] in
theorem Ps₃_equiv (A : LG) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Ps₃ e₁ e₂ e₃ (tp ρ₁ (tp ρ₂ ρ₃) A w) =
      (((dch K m N₁ * dch K m N₂) A : Kˣ) : K) • (tw a₃ A *ᵥ Ps₃ e₁ e₂ e₃ w) := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      simp only [tp_apply, TensorProduct.map_tmul, Ps₃, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, midf_block h₁, midf_block h₂,
        upf_block h₃, Matrix.mulVec_smul, smul_smul, MonoidHom.mul_apply,
        Units.val_mul]
      congr 1
      ring
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add, Matrix.mulVec_add, smul_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mulVec_add, smul_add]

end Equiv

omit [Fintype K] in
/-- **A fixed tensor of `W_a^* ⊗ W` followed by a projection onto a twisted natural module**
(`tensor:su-cubic-cohomology`): the composite is a scalar, and it vanishes unless the twists agree on `K`
(`twist_schur`, through `SL_m(K)`). -/
theorem coord_schur (hm : 2 ≤ m) {W : Type} [AddCommGroup W] [Module K W]
    (ρ : Representation K (⊤ : Subgroup (GL (Fin m) K)) W) (ψ θ : LG →* Kˣ) (a a' : ℕ)
    (y : (Fin m → K) ⊗[K] W) (hy : ∀ A, tp (parD ψ a) ρ A y = y) (P : W →ₗ[K] (Fin m → K))
    (hP : ∀ A w, P (ρ A w) = ((θ A : Kˣ) : K) • (tw a' A *ᵥ P w))
    (hψ1 : ∀ A : LG, (A : GL (Fin m) K) ∈ slG K m → ψ A = 1)
    (hθ1 : ∀ A : LG, (A : GL (Fin m) K) ∈ slG K m → θ A = 1) :
    ∃ μ : K, ∀ Z, P (coordMap y (vtw a Z)) = μ • vtw a' Z := by
  set F : (Fin m → K) →ₗ[K] (Fin m → K) := P ∘ₗ coordMap y
  set M := LinearMap.toMatrix' F
  have hF : ∀ Z, F Z = M *ᵥ Z := fun Z => (LinearMap.toMatrix'_mulVec F Z).symm
  have hcomm : ∀ A : GL (Fin m) K, A ∈ slG K m → M * tw a A = tw a' A * M := by
    intro A hA
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun Z => ?_
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hF]
    have h1 := fixed_vec_equiv ρ ψ a y hy ⟨A, trivial⟩ Z
    rw [hψ1 ⟨A, trivial⟩ hA, Units.val_one, one_smul] at h1
    simp only [F, LinearMap.comp_apply]
    rw [h1, hP, hθ1 ⟨A, trivial⟩ hA, Units.val_one, one_smul]
  obtain ⟨μ, hμ, hfrob⟩ := twist_schur hm M a a' hcomm
  refine ⟨μ, fun Z => ?_⟩
  have : P (coordMap y (vtw a Z)) = μ • vtw a Z := by
    change F (vtw a Z) = _
    rw [hF, hμ, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [this]
  by_cases h0 : μ = 0
  · simp [h0]
  · congr 1
    ext i
    exact hfrob h0 (Z i)

omit [Fintype K] [CharP K 2] in
theorem coordMap_add {W : Type} [AddCommGroup W] [Module K W] (y y' : (Fin m → K) ⊗[K] W)
    (Z : Fin m → K) : coordMap (y + y') Z = coordMap y Z + coordMap y' Z := by
  simp only [coordMap_apply, map_add, smul_add, Finset.sum_add_distrib]

omit [Fintype K] [CharP K 2] in
theorem chiA_sl (Nχ : ℤ) (a : ℕ) (A : LG) (hA : (A : GL (Fin m) K) ∈ slG K m) :
    chiA (dch K m Nχ) a A = 1 := by
  simp [chiA, dch_sl Nχ A hA]

/-- **The weight-four values on the quotient radical** (`tensor:su-cubic-cohomology`). -/
theorem quo_wt4 {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃] {ρ₁ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₁}
    {ρ₂ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₂}
    {ρ₃ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₃}
    {e₁ : V₁ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))}
    {e₂ : V₂ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))}
    {e₃ : V₃ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} {N₁ N₂ N₃ : ℤ}
    (hGL : GLInputs (K := K) LG) (hm : 6 ≤ m) (h₁ : IsBlock3 ρ₁ e₁ a₁ N₁ b₁)
    (h₂ : IsBlock3 ρ₂ e₂ a₂ N₂ b₂) (h₃ : IsBlock3 ρ₃ e₃ a₃ N₃ b₃) (Nχ : ℤ)
    (hχ : ∀ a, dch K m (2 ^ a * Nχ) ≠ 1) (J : Submodule K (V₁ ⊗[K] (V₂ ⊗[K] V₃)))
    (hJ : ∀ g, ∀ x ∈ J, tp ρ₁ (tp ρ₂ ρ₃) g x ∈ J)
    (h1 : ∀ a, H1QuotZero (tp (parD (chiA (dch K m Nχ) a) a) (tp ρ₁ (tp ρ₂ ρ₃)))
      (tJV J).toAddSubgroup ⊥)
    (hπJ : ∀ x ∈ J, piW3 e₁ e₂ e₃ 4 x ∈ J)
    (f : (Fin m → K) → V₁ ⊗[K] (V₂ ⊗[K] V₃)) (hπf : ∀ X, piW3 e₁ e₂ e₃ 4 (f X) = f X)
    (hadd : ∀ X Y, f (X + Y) - (f X + f Y) ∈ J)
    (heq : ∀ (A : LG) X, f ((((dch K m Nχ A)⁻¹ : Kˣ) : K) • ((A : GL (Fin m) K) *ᵥ X)) -
      tp ρ₁ (tp ρ₂ ρ₃) A (f X) ∈ J) :
    ∃ μ₁ μ₂ μ₃ : K, ∀ X, f X - (ιs₁ e₁ e₂ e₃ (μ₁ • vtw a₁ X) + ιs₂ e₁ e₂ e₃ (μ₂ • vtw a₂ X) +
      ιs₃ e₁ e₂ e₃ (μ₃ • vtw a₃ X)) ∈ J := by
  obtain ⟨y, hyfix, hyπ, hy⟩ := add_vec_lift (tp ρ₁ (tp ρ₂ ρ₃)) J hJ (piW3 e₁ e₂ e₃ 4)
    (fun A w => piW3_comm_levi h₁ h₂ h₃ 4 A w) hπJ
    (fun w => by rw [piW3_mul, iteT rfl]) (dch K m Nχ) h1 f hπf hadd heq
  -- each fixed tensor lives in the special blocks
  have hsplit : ∀ a Z, coordMap (y a) Z = ιs₁ e₁ e₂ e₃ (Ps₁ e₁ e₂ e₃ (coordMap (y a) Z)) +
      ιs₂ e₁ e₂ e₃ (Ps₂ e₁ e₂ e₃ (coordMap (y a) Z)) +
        ιs₃ e₁ e₂ e₃ (Ps₃ e₁ e₂ e₃ (coordMap (y a) Z)) := by
    intro a Z
    have hya := fixed_weight_eq h₁ h₂ h₃ (parD (chiA (dch K m Nχ) a) a) 4
      (fun β hw hs => quo_h0_beta hGL hm Nχ a (hχ a) h₁ h₂ h₃ β hs) (y a) (hyfix a) (hyπ a)
    rw [sum_special] at hya
    conv_lhs => rw [hya]
    rw [coordMap_add, coordMap_add, coordMap_lTensor, coordMap_lTensor, coordMap_lTensor,
      Qb3_211, Qb3_121, Qb3_112]
  have hsl : ∀ A : LG, (A : GL (Fin m) K) ∈ slG K m → ∀ N N' : ℤ,
      (dch K m N * dch K m N') A = 1 := fun A hA N N' => by
    rw [MonoidHom.mul_apply, dch_sl N A hA, dch_sl N' A hA, one_mul]
  have hs₁ : ∀ a, ∃ μ : K, ∀ Z, Ps₁ e₁ e₂ e₃ (coordMap (y a) (vtw a Z)) = μ • vtw a₁ Z :=
    fun a => coord_schur (by omega) _ _ _ a a₁ (y a) (hyfix a) _ (Ps₁_equiv h₁ h₂ h₃)
      (chiA_sl Nχ a) (fun A hA => hsl A hA N₂ N₃)
  have hs₂ : ∀ a, ∃ μ : K, ∀ Z, Ps₂ e₁ e₂ e₃ (coordMap (y a) (vtw a Z)) = μ • vtw a₂ Z :=
    fun a => coord_schur (by omega) _ _ _ a a₂ (y a) (hyfix a) _ (Ps₂_equiv h₁ h₂ h₃)
      (chiA_sl Nχ a) (fun A hA => hsl A hA N₁ N₃)
  have hs₃ : ∀ a, ∃ μ : K, ∀ Z, Ps₃ e₁ e₂ e₃ (coordMap (y a) (vtw a Z)) = μ • vtw a₃ Z :=
    fun a => coord_schur (by omega) _ _ _ a a₃ (y a) (hyfix a) _ (Ps₃_equiv h₁ h₂ h₃)
      (chiA_sl Nχ a) (fun A hA => hsl A hA N₁ N₂)
  choose μ₁ hμ₁ using hs₁
  choose μ₂ hμ₂ using hs₂
  choose μ₃ hμ₃ using hs₃
  set e := Nat.log 2 (Fintype.card K)
  refine ⟨∑ a ∈ Finset.range e, μ₁ a, ∑ a ∈ Finset.range e, μ₂ a,
    ∑ a ∈ Finset.range e, μ₃ a, fun X => ?_⟩
  have hF : ∑ a ∈ Finset.range e, coordMap (y a) (vtw a X) =
      ιs₁ e₁ e₂ e₃ ((∑ a ∈ Finset.range e, μ₁ a) • vtw a₁ X) +
        ιs₂ e₁ e₂ e₃ ((∑ a ∈ Finset.range e, μ₂ a) • vtw a₂ X) +
          ιs₃ e₁ e₂ e₃ ((∑ a ∈ Finset.range e, μ₃ a) • vtw a₃ X) := by
    simp only [Finset.sum_smul, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsplit a, hμ₁, hμ₂, hμ₃]
  rw [← hF]
  exact hy X

end GroupIso.W6CubH1
