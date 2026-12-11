import GroupIso.Classical.W6CubH1.OddBlocks

/-!
# The weight grading of a cubic module with three blocks per factor (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`), namespace
`GroupIso.W6CubH1`. Each factor `V_i ≅ X × (Y × X)` has an upper block (weight two), a middle block
(weight one) and a lower block (weight zero): "Give the summands `A, K t, A^{σ,*}` of `V` weights
two, one, zero" (`tensor:su-cubic-cohomology`).

* `bq3 e c`: the projections onto the blocks of weight `c`;
* `piW3 e₁ e₂ e₃ d`: the projection of `V₁ ⊗ V₂ ⊗ V₃` onto weight `d` (`0 ≤ d ≤ 6`);
* `piW3_sum`, `piW3_mul`: a complete family of orthogonal projections; `piW3_comm`: commutes
  with block-diagonal maps (the Levi); `piW3_rad`: a unitriangular map (the radical) raises
  weight;
* `PairWt2`: a tensor of two factors of weight two (`J(T)` "has weights two, three, and four",
  `tensor:su-cubic-cohomology`), and the weights of `v ⊗ η`.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical
open scoped TensorProduct

variable {K : Type} [Field K] {X Y V : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y]
  [Module K Y] [AddCommGroup V] [Module K V]

/-- The block projections of `V ≅ X × (Y × X)`: weight `2` (upper), `1` (middle), `0` (lower). -/
noncomputable def bq3 (e : V ≃ₗ[K] X × (Y × X)) (c : Fin 3) : V →ₗ[K] V :=
  match c with
  | 0 => e.symm.toLinearMap ∘ₗ LinearMap.inr K X (Y × X) ∘ₗ LinearMap.inr K Y X ∘ₗ
      LinearMap.snd K Y X ∘ₗ LinearMap.snd K X (Y × X) ∘ₗ e.toLinearMap
  | 1 => e.symm.toLinearMap ∘ₗ LinearMap.inr K X (Y × X) ∘ₗ LinearMap.inl K Y X ∘ₗ
      LinearMap.fst K Y X ∘ₗ LinearMap.snd K X (Y × X) ∘ₗ e.toLinearMap
  | 2 => e.symm.toLinearMap ∘ₗ LinearMap.inl K X (Y × X) ∘ₗ LinearMap.fst K X (Y × X) ∘ₗ
      e.toLinearMap

theorem bq3_zero (e : V ≃ₗ[K] X × (Y × X)) (v : V) : bq3 e 0 v = e.symm (0, (0, (e v).2.2)) := rfl
theorem bq3_one (e : V ≃ₗ[K] X × (Y × X)) (v : V) : bq3 e 1 v = e.symm (0, ((e v).2.1, 0)) := rfl
theorem bq3_two (e : V ≃ₗ[K] X × (Y × X)) (v : V) : bq3 e 2 v = e.symm ((e v).1, (0, 0)) := rfl

theorem bq3_mul (e : V ≃ₗ[K] X × (Y × X)) (c c' : Fin 3) :
    bq3 e c ∘ₗ bq3 e c' = if c = c' then bq3 e c else 0 := by
  ext v
  fin_cases c <;> fin_cases c' <;> simp [bq3_zero, bq3_one, bq3_two]

theorem bq3_add (e : V ≃ₗ[K] X × (Y × X)) : bq3 e 0 + bq3 e 1 + bq3 e 2 = LinearMap.id := by
  ext v
  simp only [LinearMap.add_apply, bq3_zero, bq3_one, bq3_two, LinearMap.id_apply, ← map_add,
    Prod.mk_add_mk, add_zero, zero_add]
  rw [LinearEquiv.symm_apply_eq]

/-- Block projections commute with block-diagonal maps. -/
theorem bq3_comm (e : V ≃ₗ[K] X × (Y × X)) (f : V →ₗ[K] V) (σ : X →ₗ[K] X) (μ : Y →ₗ[K] Y)
    (τ : X →ₗ[K] X) (hf : ∀ v, e (f v) = (σ (e v).1, (μ (e v).2.1, τ (e v).2.2))) (c : Fin 3) :
    bq3 e c ∘ₗ f = f ∘ₗ bq3 e c := by
  ext v
  apply e.injective
  fin_cases c <;> simp [bq3_zero, bq3_one, bq3_two, hf]

/-- A unitriangular map (adding to each block functions of the lower blocks). -/
def IsUni3 (e : V ≃ₗ[K] X × (Y × X)) (f : V →ₗ[K] V) : Prop :=
  ∃ (α : Y →ₗ[K] X) (N : X →ₗ[K] X) (l : X →ₗ[K] Y), ∀ v,
    e (f v) = ((e v).1 + α (e v).2.1 + N (e v).2.2, ((e v).2.1 + l (e v).2.2, (e v).2.2))

theorem bq3_rad (e : V ≃ₗ[K] X × (Y × X)) (f : V →ₗ[K] V) (hf : IsUni3 e f) :
    (∀ c, bq3 e c ∘ₗ f ∘ₗ bq3 e c = bq3 e c) ∧
      ∀ c c' : Fin 3, c' < c → bq3 e c' ∘ₗ f ∘ₗ bq3 e c = 0 := by
  obtain ⟨α, N, l, hf⟩ := hf
  refine ⟨fun c => ?_, fun c c' h => ?_⟩
  · ext v
    apply e.injective
    fin_cases c <;> simp [bq3_zero, bq3_one, bq3_two, hf]
  · ext v
    apply e.injective
    fin_cases c <;> fin_cases c' <;> simp_all [bq3_zero, bq3_one, bq3_two]

variable {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃] (e₁ : V₁ ≃ₗ[K] X × (Y × X)) (e₂ : V₂ ≃ₗ[K] X × (Y × X))
  (e₃ : V₃ ≃ₗ[K] X × (Y × X))

/-- The projection onto a triple of blocks. -/
noncomputable def Qb3 (β : Fin 3 × Fin 3 × Fin 3) :
    V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  TensorProduct.map (bq3 e₁ β.1) (TensorProduct.map (bq3 e₂ β.2.1) (bq3 e₃ β.2.2))

/-- The weight of a triple of blocks. -/
def wt3 (β : Fin 3 × Fin 3 × Fin 3) : ℕ := (β.1 : ℕ) + (β.2.1 : ℕ) + (β.2.2 : ℕ)

/-- The projection onto the weight `d` part. -/
noncomputable def piW3 (d : ℕ) : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  ∑ β, if wt3 β = d then Qb3 e₁ e₂ e₃ β else 0

theorem Qb3_mul (β β' : Fin 3 × Fin 3 × Fin 3) :
    Qb3 e₁ e₂ e₃ β ∘ₗ Qb3 e₁ e₂ e₃ β' = if β = β' then Qb3 e₁ e₂ e₃ β else 0 := by
  unfold Qb3
  rw [map_map_comp, bq3_mul, bq3_mul, bq3_mul]
  obtain ⟨b₁, b₂, b₃⟩ := β
  obtain ⟨c₁, c₂, c₃⟩ := β'
  by_cases h₁ : b₁ = c₁ <;> by_cases h₂ : b₂ = c₂ <;> by_cases h₃ : b₃ = c₃ <;>
    simp [h₁, h₂, h₃, TensorProduct.map_zero_left, TensorProduct.map_zero_right]

theorem Qb3_sum : ∑ β, Qb3 e₁ e₂ e₃ β = LinearMap.id := by
  simp only [Qb3, Fintype.sum_prod_type, Fin.sum_univ_three, ← TensorProduct.map_add_left,
    ← TensorProduct.map_add_right]
  rw [bq3_add, bq3_add, bq3_add, TensorProduct.map_id, TensorProduct.map_id]

theorem wt3_lt (β : Fin 3 × Fin 3 × Fin 3) : wt3 β < 7 := by
  obtain ⟨b₁, b₂, b₃⟩ := β
  have := b₁.2; have := b₂.2; have := b₃.2
  simp only [wt3]
  omega

theorem piW3_apply (d : ℕ) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    piW3 e₁ e₂ e₃ d w = ∑ β, if wt3 β = d then Qb3 e₁ e₂ e₃ β w else 0 := by
  simp only [piW3, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> simp

theorem piW3_sum (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    ∑ d ∈ Finset.range 7, piW3 e₁ e₂ e₃ d w = w := by
  simp only [piW3_apply]
  rw [Finset.sum_comm]
  have : ∀ β : Fin 3 × Fin 3 × Fin 3, ∑ d ∈ Finset.range 7,
      (if wt3 β = d then Qb3 e₁ e₂ e₃ β w else 0) = Qb3 e₁ e₂ e₃ β w := by
    intro β
    rw [Finset.sum_ite_eq]
    simp [wt3_lt β]
  simp only [this]
  rw [← LinearMap.sum_apply, Qb3_sum, LinearMap.id_apply]

theorem piW3_mul (d d' : ℕ) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    piW3 e₁ e₂ e₃ d (piW3 e₁ e₂ e₃ d' w) = if d = d' then piW3 e₁ e₂ e₃ d w else 0 := by
  have hQ : ∀ β β', Qb3 e₁ e₂ e₃ β (Qb3 e₁ e₂ e₃ β' w) =
      if β = β' then Qb3 e₁ e₂ e₃ β w else 0 := fun β β' => by
    have := LinearMap.congr_fun (Qb3_mul e₁ e₂ e₃ β β') w
    rw [LinearMap.comp_apply] at this
    rw [this]
    split_ifs <;> simp
  have h1 : ∀ β, Qb3 e₁ e₂ e₃ β (∑ β', if wt3 β' = d' then Qb3 e₁ e₂ e₃ β' w else 0) =
      if wt3 β = d' then Qb3 e₁ e₂ e₃ β w else 0 := by
    intro β
    rw [map_sum, Finset.sum_eq_single β]
    · split_ifs <;> simp [hQ]
    · intro β' _ hne
      split_ifs <;> simp [hQ, Ne.symm hne]
    · simp
  rw [piW3_apply e₁ e₂ e₃ d, piW3_apply e₁ e₂ e₃ d']
  simp only [h1]
  by_cases h : d = d'
  · subst h
    rw [iteT rfl, piW3_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> rfl
  · rw [iteF h]
    refine Finset.sum_eq_zero fun β _ => ?_
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    · rfl
    · rfl

/-- The weight projections commute with maps that are block diagonal in every factor. -/
theorem piW3_comm (f₁ : V₁ →ₗ[K] V₁) (f₂ : V₂ →ₗ[K] V₂) (f₃ : V₃ →ₗ[K] V₃)
    (h₁ : ∀ c, bq3 e₁ c ∘ₗ f₁ = f₁ ∘ₗ bq3 e₁ c) (h₂ : ∀ c, bq3 e₂ c ∘ₗ f₂ = f₂ ∘ₗ bq3 e₂ c)
    (h₃ : ∀ c, bq3 e₃ c ∘ₗ f₃ = f₃ ∘ₗ bq3 e₃ c) (d : ℕ) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    piW3 e₁ e₂ e₃ d (TensorProduct.map f₁ (TensorProduct.map f₂ f₃) w) =
      TensorProduct.map f₁ (TensorProduct.map f₂ f₃) (piW3 e₁ e₂ e₃ d w) := by
  simp only [piW3, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map f₁ _), Qb3,
      map_map_comp, map_map_comp, h₁, h₂, h₃]
  · simp

theorem exists_lower3 (β β' : Fin 3 × Fin 3 × Fin 3) (hw : wt3 β' ≤ wt3 β) (hne : β' ≠ β) :
    β'.1 < β.1 ∨ β'.2.1 < β.2.1 ∨ β'.2.2 < β.2.2 := by
  revert hw hne
  revert β β'
  decide

/-- **The radical raises weight** (`tensor:su-cubic-cohomology`): if each `f_i` is unitriangular, then
`π_{d'} (f - 1) π_d = 0` for `d' ≤ d`. -/
theorem piW3_rad (f₁ : V₁ →ₗ[K] V₁) (f₂ : V₂ →ₗ[K] V₂) (f₃ : V₃ →ₗ[K] V₃)
    (h₁ : IsUni3 e₁ f₁) (h₂ : IsUni3 e₂ f₂) (h₃ : IsUni3 e₃ f₃) (d d' : ℕ) (hd : d' ≤ d)
    (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    piW3 e₁ e₂ e₃ d' (TensorProduct.map f₁ (TensorProduct.map f₂ f₃) (piW3 e₁ e₂ e₃ d w) -
      piW3 e₁ e₂ e₃ d w) = 0 := by
  obtain ⟨r₁, z₁⟩ := bq3_rad e₁ f₁ h₁
  obtain ⟨r₂, z₂⟩ := bq3_rad e₂ f₂ h₂
  obtain ⟨r₃, z₃⟩ := bq3_rad e₃ f₃ h₃
  have key : ∀ β' β : Fin 3 × Fin 3 × Fin 3, wt3 β' = d' → wt3 β = d →
      Qb3 e₁ e₂ e₃ β' ∘ₗ TensorProduct.map f₁ (TensorProduct.map f₂ f₃) ∘ₗ Qb3 e₁ e₂ e₃ β =
        Qb3 e₁ e₂ e₃ β' ∘ₗ Qb3 e₁ e₂ e₃ β := by
    intro β' β hβ' hβ
    rw [Qb3_mul]
    by_cases hb : β' = β
    · subst hb
      rw [iteT rfl]
      unfold Qb3
      rw [map_map_comp, map_map_comp, r₁, r₂, r₃]
    · rw [iteF hb]
      unfold Qb3
      rw [map_map_comp, map_map_comp]
      rcases exists_lower3 β β' (hβ'.trans_le (hd.trans hβ.ge)) hb with h | h | h
      · rw [z₁ _ _ h, TensorProduct.map_zero_left]
      · rw [z₂ _ _ h, TensorProduct.map_zero_left, TensorProduct.map_zero_right]
      · rw [z₃ _ _ h, TensorProduct.map_zero_right, TensorProduct.map_zero_right]
  simp only [piW3, LinearMap.sum_apply, map_sub, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun β _ => ?_
  refine Finset.sum_eq_zero fun β' _ => ?_
  by_cases hβ' : wt3 β' = d'
  · by_cases hβ : wt3 β = d
    · rw [iteT hβ', iteT hβ]
      have := LinearMap.congr_fun (key β' β hβ' hβ) w
      simp only [LinearMap.comp_apply] at this
      rw [this, sub_self]
    · rw [iteF hβ, LinearMap.zero_apply, map_zero, map_zero, sub_self]
  · rw [iteF hβ', LinearMap.zero_apply, LinearMap.zero_apply, sub_self]

/-! ## Tensors of two factors of weight two -/

section Pair

variable {Vi Vj : Type} [AddCommGroup Vi] [Module K Vi] [AddCommGroup Vj] [Module K Vj]

/-- A tensor of two factors of weight two: its block components of weight `≠ 2` vanish. -/
def PairWt2 (ei : Vi ≃ₗ[K] X × (Y × X)) (ej : Vj ≃ₗ[K] X × (Y × X)) (η : Vi ⊗[K] Vj) : Prop :=
  ∀ ci cj : Fin 3, (ci : ℕ) + cj ≠ 2 → TensorProduct.map (bq3 ei ci) (bq3 ej cj) η = 0

theorem pair_split3 (ei : Vi ≃ₗ[K] X × (Y × X)) (ej : Vj ≃ₗ[K] X × (Y × X)) (η : Vi ⊗[K] Vj)
    (h : PairWt2 ei ej η) :
    ∑ ci : Fin 3, ∑ cj : Fin 3, (if (ci : ℕ) + cj = 2 then
      TensorProduct.map (bq3 ei ci) (bq3 ej cj) η else 0) = η := by
  have hid : ∑ ci : Fin 3, ∑ cj : Fin 3, TensorProduct.map (bq3 ei ci) (bq3 ej cj) η = η := by
    have h := LinearMap.congr_fun (show TensorProduct.map (bq3 ei 0 + bq3 ei 1 + bq3 ei 2)
      (bq3 ej 0 + bq3 ej 1 + bq3 ej 2) = LinearMap.id by
        rw [bq3_add, bq3_add, TensorProduct.map_id]) η
    simp only [TensorProduct.map_add_left, TensorProduct.map_add_right, LinearMap.add_apply,
      LinearMap.id_apply] at h
    simp only [Fin.sum_univ_three]
    refine Eq.trans ?_ h
    abel
  refine Eq.trans ?_ hid
  refine Finset.sum_congr rfl fun ci _ => Finset.sum_congr rfl fun cj _ => ?_
  by_cases hc : (ci : ℕ) + cj = 2
  · rw [iteT hc]
  · rw [iteF hc, h ci cj hc]

omit [AddCommGroup Vi] [Module K Vi] [AddCommGroup Vj] [Module K Vj] in
theorem pair_sum_eq {W U : Type} [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    (P : Prop) [Decidable P] (C : Fin 3 → Fin 3 → Prop) [∀ i j, Decidable (C i j)]
    (hC : ∀ i j : Fin 3, (i : ℕ) + j = 2 → (C i j ↔ P))
    (M : Fin 3 → Fin 3 → W) (hM : ∀ i j : Fin 3, (i : ℕ) + j ≠ 2 → M i j = 0) (F : W →ₗ[K] U) :
    ∑ i : Fin 3, ∑ j : Fin 3, (if C i j then F (M i j) else 0) =
      if P then F (∑ i : Fin 3, ∑ j : Fin 3, if (i : ℕ) + j = 2 then M i j else 0) else 0 := by
  by_cases hP : P
  · rw [iteT hP, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (i : ℕ) + j = 2
    · rw [iteT h, iteT ((hC i j h).2 hP)]
    · rw [iteF h, hM i j h, map_zero, ite_self]
  · rw [iteF hP]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h : (i : ℕ) + j = 2
    · rw [iteF (fun hc => hP ((hC i j h).1 hc))]
    · rw [hM i j h, map_zero, ite_self]

theorem wt3_mk (b₁ b₂ b₃ : Fin 3) : wt3 (b₁, b₂, b₃) = (b₁ : ℕ) + b₂ + b₃ := rfl

theorem piW3_tmul (v : V₁) (η : V₂ ⊗[K] V₃) (h : PairWt2 e₂ e₃ η) (d : ℕ) :
    piW3 e₁ e₂ e₃ d (v ⊗ₜ η) = ∑ c : Fin 3, if (c : ℕ) + 2 = d then bq3 e₁ c v ⊗ₜ η else 0 := by
  rw [piW3_apply]
  simp only [Qb3, TensorProduct.map_tmul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  refine (pair_sum_eq ((b₁ : ℕ) + 2 = d) (fun i j => wt3 (b₁, i, j) = d)
    (fun i j hij => by simp only [wt3_mk]; omega)
    (fun b₂ b₃ => TensorProduct.map (bq3 e₂ b₂) (bq3 e₃ b₃) η) (fun b₂ b₃ hb => h b₂ b₃ hb)
    (TensorProduct.mk K V₁ (V₂ ⊗[K] V₃) (bq3 e₁ b₁ v))).trans ?_
  rw [pair_split3 e₂ e₃ η h]
  rfl

theorem Qb3_kappa₂ (β : Fin 3 × Fin 3 × Fin 3) (η : V₁ ⊗[K] V₃) (y : V₂) :
    Qb3 e₁ e₂ e₃ β (kappa₂ (η ⊗ₜ y)) =
      kappa₂ (TensorProduct.map (bq3 e₁ β.1) (bq3 e₃ β.2.2) η ⊗ₜ bq3 e₂ β.2.1 y) := by
  have : Qb3 e₁ e₂ e₃ β ∘ₗ kappa₂ = kappa₂ ∘ₗ TensorProduct.map
      (TensorProduct.map (bq3 e₁ β.1) (bq3 e₃ β.2.2)) (bq3 e₂ β.2.1) :=
    TensorProduct.ext_threefold fun x z y => by simp [Qb3, kappa₂]
  exact LinearMap.congr_fun this (η ⊗ₜ y)

theorem Qb3_kappa₃ (β : Fin 3 × Fin 3 × Fin 3) (η : V₁ ⊗[K] V₂) (z : V₃) :
    Qb3 e₁ e₂ e₃ β (kappa₃ (η ⊗ₜ z)) =
      kappa₃ (TensorProduct.map (bq3 e₁ β.1) (bq3 e₂ β.2.1) η ⊗ₜ bq3 e₃ β.2.2 z) := by
  have : Qb3 e₁ e₂ e₃ β ∘ₗ kappa₃ = kappa₃ ∘ₗ TensorProduct.map
      (TensorProduct.map (bq3 e₁ β.1) (bq3 e₂ β.2.1)) (bq3 e₃ β.2.2) :=
    TensorProduct.ext_threefold fun x y z => by simp [Qb3, kappa₃]
  exact LinearMap.congr_fun this (η ⊗ₜ z)

theorem piW3_kappa₂ (η : V₁ ⊗[K] V₃) (y : V₂) (h : PairWt2 e₁ e₃ η) (d : ℕ) :
    piW3 e₁ e₂ e₃ d (kappa₂ (η ⊗ₜ y)) =
      ∑ c : Fin 3, if (c : ℕ) + 2 = d then kappa₂ (η ⊗ₜ bq3 e₂ c y) else 0 := by
  rw [piW3_apply]
  simp only [Qb3_kappa₂, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  refine (pair_sum_eq ((b₂ : ℕ) + 2 = d) (fun i j => wt3 (i, b₂, j) = d)
    (fun i j hij => by simp only [wt3_mk]; omega)
    (fun b₁ b₃ => TensorProduct.map (bq3 e₁ b₁) (bq3 e₃ b₃) η) (fun b₁ b₃ hb => h b₁ b₃ hb)
    (kappa₂ ∘ₗ (TensorProduct.mk K (V₁ ⊗[K] V₃) V₂).flip (bq3 e₂ b₂ y))).trans ?_
  rw [pair_split3 e₁ e₃ η h]
  rfl

theorem piW3_kappa₃ (η : V₁ ⊗[K] V₂) (z : V₃) (h : PairWt2 e₁ e₂ η) (d : ℕ) :
    piW3 e₁ e₂ e₃ d (kappa₃ (η ⊗ₜ z)) =
      ∑ c : Fin 3, if (c : ℕ) + 2 = d then kappa₃ (η ⊗ₜ bq3 e₃ c z) else 0 := by
  rw [piW3_apply]
  simp only [Qb3_kappa₃, Fintype.sum_prod_type]
  have e : ∀ F : Fin 3 → Fin 3 → Fin 3 → V₁ ⊗[K] (V₂ ⊗[K] V₃),
      ∑ i, ∑ j, ∑ k, F i j k = ∑ k, ∑ i, ∑ j, F i j k := fun F =>
    calc ∑ i, ∑ j, ∑ k, F i j k = ∑ i, ∑ k, ∑ j, F i j k :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, F i j k := Finset.sum_comm
  rw [e]
  refine Finset.sum_congr rfl fun b₃ _ => ?_
  refine (pair_sum_eq ((b₃ : ℕ) + 2 = d) (fun i j => wt3 (i, j, b₃) = d)
    (fun i j hij => by simp only [wt3_mk]; omega)
    (fun b₁ b₂ => TensorProduct.map (bq3 e₁ b₁) (bq3 e₂ b₂) η) (fun b₁ b₂ hb => h b₁ b₂ hb)
    (kappa₃ ∘ₗ (TensorProduct.mk K (V₁ ⊗[K] V₂) V₃).flip (bq3 e₃ b₃ z))).trans ?_
  rw [pair_split3 e₁ e₂ η h]
  rfl

end Pair

/-- **`J(T)` is homogeneous, of weights two to four** (`tensor:su-cubic-cohomology`): if the
invariant tensors of every two factors have weight two, every weight projection maps `J(T)` into
itself, and the weights five and six of `J(T)` vanish. -/
theorem piW3_pairing {G : Type} [Group G] (ρ₁ : Representation K G V₁)
    (ρ₂ : Representation K G V₂) (ρ₃ : Representation K G V₃)
    (hP₁ : ∀ η ∈ pB₁ ρ₂ ρ₃, PairWt2 e₂ e₃ η) (hP₂ : ∀ η ∈ pB₂ ρ₁ ρ₃, PairWt2 e₁ e₃ η)
    (hP₃ : ∀ η ∈ pB₃ ρ₁ ρ₂, PairWt2 e₁ e₂ η) (d : ℕ) (x : V₁ ⊗[K] (V₂ ⊗[K] V₃))
    (hx : x ∈ pairingSub ρ₁ ρ₂ ρ₃) :
    piW3 e₁ e₂ e₃ d x ∈ pairingSub ρ₁ ρ₂ ρ₃ ∧ (5 ≤ d → piW3 e₁ e₂ e₃ d x = 0) := by
  obtain ⟨⟨y₁, y₂, y₃⟩, rfl⟩ := hx
  have hsum : ∀ (F : Fin 3 → V₁ ⊗[K] (V₂ ⊗[K] V₃)), (∀ c, F c ∈ pairingSub ρ₁ ρ₂ ρ₃) →
      (∑ c : Fin 3, if (c : ℕ) + 2 = d then F c else 0) ∈ pairingSub ρ₁ ρ₂ ρ₃ ∧
        (5 ≤ d → (∑ c : Fin 3, if (c : ℕ) + 2 = d then F c else 0) = 0) := by
    intro F hF
    refine ⟨Submodule.sum_mem _ fun c _ => ?_, fun hd => Finset.sum_eq_zero fun c _ => ?_⟩
    · split_ifs
      · exact hF c
      · exact Submodule.zero_mem _
    · rw [iteF (by have := c.2; omega)]
  have hadd : ∀ a b : V₁ ⊗[K] (V₂ ⊗[K] V₃),
      (piW3 e₁ e₂ e₃ d a ∈ pairingSub ρ₁ ρ₂ ρ₃ ∧ (5 ≤ d → piW3 e₁ e₂ e₃ d a = 0)) →
      (piW3 e₁ e₂ e₃ d b ∈ pairingSub ρ₁ ρ₂ ρ₃ ∧ (5 ≤ d → piW3 e₁ e₂ e₃ d b = 0)) →
      (piW3 e₁ e₂ e₃ d (a + b) ∈ pairingSub ρ₁ ρ₂ ρ₃ ∧
        (5 ≤ d → piW3 e₁ e₂ e₃ d (a + b) = 0)) := by
    intro a b ha hb
    rw [map_add]
    exact ⟨Submodule.add_mem _ ha.1 hb.1, fun hd => by rw [ha.2 hd, hb.2 hd, add_zero]⟩
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply]
  refine hadd _ _ ?_ (hadd _ _ ?_ ?_)
  · induction y₁ using TensorProduct.inductionOn with
    | tmul v η =>
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, piW3_tmul e₁ e₂ e₃ v _ (hP₁ _ η.2)]
      exact hsum _ fun c => ⟨(bq3 e₁ c v ⊗ₜ η, 0, 0), by simp [pairingMap]⟩
    | add y y' hy hy' =>
      rw [map_add]
      exact hadd _ _ hy hy'
  · induction y₂ using TensorProduct.inductionOn with
    | tmul η y =>
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, piW3_kappa₂ e₁ e₂ e₃ _ y (hP₂ _ η.2)]
      exact hsum _ fun c => ⟨(0, η ⊗ₜ bq3 e₂ c y, 0), by simp [pairingMap]⟩
    | add y y' hy hy' =>
      rw [map_add, map_add]
      exact hadd _ _ hy hy'
  · induction y₃ using TensorProduct.inductionOn with
    | tmul η z =>
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, piW3_kappa₃ e₁ e₂ e₃ _ z (hP₃ _ η.2)]
      exact hsum _ fun c => ⟨(0, 0, η ⊗ₜ bq3 e₃ c z), by simp [pairingMap]⟩
    | add y y' hy hy' =>
      rw [map_add, map_add]
      exact hadd _ _ hy hy'

end GroupIso.W6CubH1
