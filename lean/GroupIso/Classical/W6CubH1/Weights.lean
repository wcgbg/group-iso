import GroupIso.Classical.W6CubH1.PairJ

/-!
# The weight grading of a cubic module with two blocks per factor (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab` and `su_cubic_h1_stab_trivChar` (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`), namespace `GroupIso.W6CubH1`. Each factor `V_i ≅ X × X` has an upper
block (weight one) and a lower block (weight zero): "Give the lower summand weight zero and `A`
weight one. The radical strictly raises weight and `J(T)` is homogeneous" (`tensor:su-cubic-cohomology`).

* `bq e b`: the projections onto the blocks of `V ≅ X × X` (`true`: upper);
* `piW e₁ e₂ e₃ d`: the projection of `V₁ ⊗ V₂ ⊗ V₃` onto weight `d`, the sum of the block
  projections of the triples of blocks with `d` upper blocks;
* `piW_sum`, `piW_mul`: a complete family of orthogonal projections; `piW_comm`: commutes with
  block-diagonal maps (the Levi); `piW_rad`: a map that is the identity plus a map from the lower
  to the upper block in each factor (the radical) raises weight.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical
open scoped TensorProduct

variable {K : Type} [Field K] {X V : Type} [AddCommGroup X] [Module K X] [AddCommGroup V]
  [Module K V]

/-- The block projections of `V ≅ X × X`: `true` onto the first (upper), `false` onto the second
(lower) block. -/
noncomputable def bq (e : V ≃ₗ[K] X × X) : Bool → V →ₗ[K] V
  | true => e.symm.toLinearMap ∘ₗ LinearMap.inl K X X ∘ₗ LinearMap.fst K X X ∘ₗ e.toLinearMap
  | false => e.symm.toLinearMap ∘ₗ LinearMap.inr K X X ∘ₗ LinearMap.snd K X X ∘ₗ e.toLinearMap

theorem bq_true_apply (e : V ≃ₗ[K] X × X) (v : V) : bq e true v = e.symm ((e v).1, 0) := rfl

theorem bq_false_apply (e : V ≃ₗ[K] X × X) (v : V) : bq e false v = e.symm (0, (e v).2) := rfl

theorem bq_mul (e : V ≃ₗ[K] X × X) (b b' : Bool) :
    bq e b ∘ₗ bq e b' = if b = b' then bq e b else 0 := by
  ext v
  cases b <;> cases b' <;> simp [bq_true_apply, bq_false_apply]

theorem bq_add (e : V ≃ₗ[K] X × X) : bq e true + bq e false = LinearMap.id := by
  ext v
  simp only [LinearMap.add_apply, bq_true_apply, bq_false_apply, LinearMap.id_apply]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, LinearEquiv.symm_apply_apply]

/-- Block projections commute with block-diagonal maps. -/
theorem bq_comm (e : V ≃ₗ[K] X × X) (f : V →ₗ[K] V) (σ τ : X →ₗ[K] X)
    (hf : ∀ v, e (f v) = (σ (e v).1, τ (e v).2)) (b : Bool) : bq e b ∘ₗ f = f ∘ₗ bq e b := by
  ext v
  apply e.injective
  cases b <;> simp [bq_true_apply, bq_false_apply, hf]

/-- A map that adds to the upper block a function of the lower block is unitriangular. -/
theorem bq_rad (e : V ≃ₗ[K] X × X) (f : V →ₗ[K] V) (N : X →ₗ[K] X)
    (hf : ∀ v, e (f v) = ((e v).1 + N (e v).2, (e v).2)) :
    (∀ b, bq e b ∘ₗ f ∘ₗ bq e b = bq e b) ∧ bq e false ∘ₗ f ∘ₗ bq e true = 0 := by
  refine ⟨fun b => ?_, ?_⟩
  · ext v
    apply e.injective
    cases b <;> simp [bq_true_apply, bq_false_apply, hf]
  · ext v
    apply e.injective
    simp [bq_true_apply, bq_false_apply, hf]

variable {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃] (e₁ : V₁ ≃ₗ[K] X × X) (e₂ : V₂ ≃ₗ[K] X × X)
  (e₃ : V₃ ≃ₗ[K] X × X)

/-- The projection onto a triple of blocks. -/
noncomputable def Qb (β : Bool × Bool × Bool) : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  TensorProduct.map (bq e₁ β.1) (TensorProduct.map (bq e₂ β.2.1) (bq e₃ β.2.2))

/-- The weight of a triple of blocks: the number of upper blocks. -/
def wt (β : Bool × Bool × Bool) : ℕ := β.1.toNat + β.2.1.toNat + β.2.2.toNat

/-- The projection onto the weight `d` part. -/
noncomputable def piW (d : ℕ) : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  ∑ β, if wt β = d then Qb e₁ e₂ e₃ β else 0

theorem map_map_comp {A B C : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] (f f' : A →ₗ[K] A) (g g' : B →ₗ[K] B) (h h' : C →ₗ[K] C) :
    TensorProduct.map f (TensorProduct.map g h) ∘ₗ TensorProduct.map f' (TensorProduct.map g' h') =
      TensorProduct.map (f ∘ₗ f') (TensorProduct.map (g ∘ₗ g') (h ∘ₗ h')) := by
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]

theorem Qb_mul (β β' : Bool × Bool × Bool) :
    Qb e₁ e₂ e₃ β ∘ₗ Qb e₁ e₂ e₃ β' = if β = β' then Qb e₁ e₂ e₃ β else 0 := by
  unfold Qb
  rw [map_map_comp, bq_mul, bq_mul, bq_mul]
  obtain ⟨b₁, b₂, b₃⟩ := β
  obtain ⟨c₁, c₂, c₃⟩ := β'
  by_cases h₁ : b₁ = c₁ <;> by_cases h₂ : b₂ = c₂ <;> by_cases h₃ : b₃ = c₃ <;>
    simp [h₁, h₂, h₃, TensorProduct.map_zero_left, TensorProduct.map_zero_right]

theorem Qb_sum : ∑ β, Qb e₁ e₂ e₃ β = LinearMap.id := by
  simp only [Qb, Fintype.sum_prod_type, Fintype.sum_bool, ← TensorProduct.map_add_left,
    ← TensorProduct.map_add_right]
  rw [bq_add, bq_add, bq_add, TensorProduct.map_id, TensorProduct.map_id]

theorem wt_lt (β : Bool × Bool × Bool) : wt β < 4 := by
  obtain ⟨b₁, b₂, b₃⟩ := β
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

theorem piW_sum (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) : ∑ d ∈ Finset.range 4, piW e₁ e₂ e₃ d w = w := by
  simp only [piW, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  have : ∀ β : Bool × Bool × Bool, ∑ d ∈ Finset.range 4,
      (if wt β = d then Qb e₁ e₂ e₃ β else 0) w = Qb e₁ e₂ e₃ β w := by
    intro β
    rw [Finset.sum_eq_single (wt β)]
    · simp
    · intro d _ hd
      simp [Ne.symm hd]
    · intro h
      exact absurd (Finset.mem_range.2 (wt_lt β)) h
  simp only [this]
  rw [← LinearMap.sum_apply, Qb_sum, LinearMap.id_apply]

theorem iteT {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem iteF {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

theorem piW_mul (d d' : ℕ) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    piW e₁ e₂ e₃ d (piW e₁ e₂ e₃ d' w) = if d = d' then piW e₁ e₂ e₃ d w else 0 := by
  have hQ : ∀ β β', Qb e₁ e₂ e₃ β (Qb e₁ e₂ e₃ β' w) = if β = β' then Qb e₁ e₂ e₃ β w else 0 :=
    fun β β' => by
      have := LinearMap.congr_fun (Qb_mul e₁ e₂ e₃ β β') w
      rw [LinearMap.comp_apply] at this
      rw [this]
      by_cases h : β = β'
      · rw [iteT h, iteT h]
      · rw [iteF h, iteF h, LinearMap.zero_apply]
  have inner : ∀ β : Bool × Bool × Bool, ∑ β', (if wt β = d then Qb e₁ e₂ e₃ β else 0)
      ((if wt β' = d' then Qb e₁ e₂ e₃ β' else 0) w) =
      if wt β = d ∧ wt β = d' then Qb e₁ e₂ e₃ β w else 0 := by
    intro β
    rw [Finset.sum_eq_single β]
    · by_cases h1 : wt β = d
      · by_cases h2 : wt β = d'
        · rw [iteT h1, iteT h2, iteT ⟨h1, h2⟩, hQ, iteT rfl]
        · rw [iteT h1, iteF h2, iteF (show ¬(wt β = d ∧ wt β = d') from fun h => h2 h.2),
            LinearMap.zero_apply, map_zero]
      · rw [iteF h1, iteF (show ¬(wt β = d ∧ wt β = d') from fun h => h1 h.1),
          LinearMap.zero_apply]
    · intro β' _ hne
      by_cases h1 : wt β = d
      · by_cases h2 : wt β' = d'
        · rw [iteT h1, iteT h2, hQ, iteF (show ¬β = β' from fun h => hne h.symm)]
        · rw [iteT h1, iteF h2, LinearMap.zero_apply, map_zero]
      · rw [iteF h1, LinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ β) h
  unfold piW
  rw [LinearMap.sum_apply]
  conv_lhs => arg 2; ext β; rw [LinearMap.sum_apply, map_sum, inner β]
  by_cases h : d = d'
  · subst h
    rw [iteT rfl, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : wt β = d
    · rw [iteT (show wt β = d ∧ wt β = d from ⟨hβ, hβ⟩), iteT hβ]
    · rw [iteF (show ¬(wt β = d ∧ wt β = d) from fun h' => hβ h'.1), iteF hβ,
        LinearMap.zero_apply]
  · rw [iteF h]
    refine Finset.sum_eq_zero fun β _ => ?_
    exact iteF (show ¬(wt β = d ∧ wt β = d') from fun h' => h (h'.1.symm.trans h'.2))

/-- The weight projections commute with maps that are block diagonal in every factor. -/
theorem piW_comm (f₁ : V₁ →ₗ[K] V₁) (f₂ : V₂ →ₗ[K] V₂) (f₃ : V₃ →ₗ[K] V₃)
    (σ₁ τ₁ σ₂ τ₂ σ₃ τ₃ : X →ₗ[K] X) (h₁ : ∀ v, e₁ (f₁ v) = (σ₁ (e₁ v).1, τ₁ (e₁ v).2))
    (h₂ : ∀ v, e₂ (f₂ v) = (σ₂ (e₂ v).1, τ₂ (e₂ v).2))
    (h₃ : ∀ v, e₃ (f₃ v) = (σ₃ (e₃ v).1, τ₃ (e₃ v).2)) (d : ℕ) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    piW e₁ e₂ e₃ d (TensorProduct.map f₁ (TensorProduct.map f₂ f₃) w) =
      TensorProduct.map f₁ (TensorProduct.map f₂ f₃) (piW e₁ e₂ e₃ d w) := by
  simp only [piW, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map f₁ _), Qb,
      map_map_comp, map_map_comp, bq_comm e₁ f₁ σ₁ τ₁ h₁, bq_comm e₂ f₂ σ₂ τ₂ h₂,
      bq_comm e₃ f₃ σ₃ τ₃ h₃]
  · simp

theorem exists_lower (β β' : Bool × Bool × Bool) (hw : wt β' ≤ wt β) (hne : β' ≠ β) :
    (β'.1 = false ∧ β.1 = true) ∨ (β'.2.1 = false ∧ β.2.1 = true) ∨
      (β'.2.2 = false ∧ β.2.2 = true) := by
  revert hw hne
  revert β β'
  decide

/-- **The radical raises weight** (`tensor:su-cubic-cohomology`): if each `f_i` is the identity plus a map
from the lower to the upper block, then `π_e (f - 1) π_d = 0` for `e ≤ d`. -/
theorem piW_rad (f₁ : V₁ →ₗ[K] V₁) (f₂ : V₂ →ₗ[K] V₂) (f₃ : V₃ →ₗ[K] V₃) (N₁ N₂ N₃ : X →ₗ[K] X)
    (h₁ : ∀ v, e₁ (f₁ v) = ((e₁ v).1 + N₁ (e₁ v).2, (e₁ v).2))
    (h₂ : ∀ v, e₂ (f₂ v) = ((e₂ v).1 + N₂ (e₂ v).2, (e₂ v).2))
    (h₃ : ∀ v, e₃ (f₃ v) = ((e₃ v).1 + N₃ (e₃ v).2, (e₃ v).2)) (d d' : ℕ) (hd : d' ≤ d)
    (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    piW e₁ e₂ e₃ d' (TensorProduct.map f₁ (TensorProduct.map f₂ f₃) (piW e₁ e₂ e₃ d w) -
      piW e₁ e₂ e₃ d w) = 0 := by
  obtain ⟨r₁, z₁⟩ := bq_rad e₁ f₁ N₁ h₁
  obtain ⟨r₂, z₂⟩ := bq_rad e₂ f₂ N₂ h₂
  obtain ⟨r₃, z₃⟩ := bq_rad e₃ f₃ N₃ h₃
  -- the block components of `f`
  have key : ∀ β' β : Bool × Bool × Bool, wt β' = d' → wt β = d →
      Qb e₁ e₂ e₃ β' ∘ₗ TensorProduct.map f₁ (TensorProduct.map f₂ f₃) ∘ₗ Qb e₁ e₂ e₃ β =
        Qb e₁ e₂ e₃ β' ∘ₗ Qb e₁ e₂ e₃ β := by
    intro β' β hβ' hβ
    rw [Qb_mul]
    by_cases hb : β' = β
    · subst hb
      rw [iteT rfl]
      unfold Qb
      rw [map_map_comp, map_map_comp, r₁, r₂, r₃]
    · rw [iteF hb]
      unfold Qb
      rw [map_map_comp, map_map_comp]
      rcases exists_lower β β' (hβ'.trans_le (hd.trans hβ.ge)) hb with ⟨ha, hb'⟩ | ⟨ha, hb'⟩ |
        ⟨ha, hb'⟩
      · rw [ha, hb', z₁, TensorProduct.map_zero_left]
      · rw [ha, hb', z₂, TensorProduct.map_zero_left, TensorProduct.map_zero_right]
      · rw [ha, hb', z₃, TensorProduct.map_zero_right, TensorProduct.map_zero_right]
  simp only [piW, LinearMap.sum_apply, map_sub, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun β _ => ?_
  refine Finset.sum_eq_zero fun β' _ => ?_
  by_cases hβ' : wt β' = d'
  · by_cases hβ : wt β = d
    · rw [iteT hβ', iteT hβ]
      have := LinearMap.congr_fun (key β' β hβ' hβ) w
      simp only [LinearMap.comp_apply] at this
      rw [this, sub_self]
    · rw [iteF hβ, LinearMap.zero_apply, map_zero, map_zero, sub_self]
  · rw [iteF hβ', LinearMap.zero_apply, LinearMap.zero_apply, sub_self]

end GroupIso.W6CubH1
