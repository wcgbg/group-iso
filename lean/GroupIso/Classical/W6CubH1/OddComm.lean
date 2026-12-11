import GroupIso.Classical.W6CubH1.OddQuot

/-!
# The commutation identity on the quotient radical (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`), namespace
`GroupIso.W6CubH1`:

* the action of the radical on the blocks of one factor: a quotient element `u(X)` maps `t` to
  `t + X^{[a]}` and fixes the upper block (`rq_t`, `rq_u`), a central element fixes `t` (`rc_t`);
* `Φ₁₂`, `Φ₁₃`: the coordinates of the products of blocks `A ⊗ A ⊗ K t` and `A ⊗ K t ⊗ A`
  (weight five), which see only weight five (`Φ₁₂_piW3`, `Φ₁₃_piW3`);
* `Φ₁₂_act`, `Φ₁₃_act`: their values on `u(X)(γ₁ Y ⊗ t ⊗ t + γ₂ t ⊗ Y ⊗ t + γ₃ t ⊗ t ⊗ Y)`;
* `gammas_eq`: the commutation identity `(u(X) - I) F(Y) = (u(Y) - I) F(X)` in weight five forces
  `γ₁ = γ₂ = γ₃` ("Two different coordinate vectors make the summands independent, hence all
  three parameters agree", `tensor:su-cubic-cohomology`);
* `piW3_ttt`: the weights of `u(X)(t ⊗ t ⊗ t)`: its weight-four part is
  `X^{[a₁]} ⊗ t ⊗ t + t ⊗ X^{[a₂]} ⊗ t + t ⊗ t ⊗ X^{[a₃]}` ("Subtract the coboundary of the
  corresponding tensor in the product of the three `K t` factors", `tensor:su-cubic-cohomology`).

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

variable {K : Type} [Field K] {m : ℕ}

section Factor

variable {V : Type} [AddCommGroup V] [Module K V] (e : V ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)))

theorem upf_tvec : upf e (tvec e) = 0 := by simp [upf, tvec]
theorem upf_uvec (x : Fin m → K) : upf e (uvec e x) = x := by simp [upf, uvec]
theorem midf_tvec : midf e (tvec e) = 1 := by simp [midf, tvec]
theorem midf_uvec (x : Fin m → K) : midf e (uvec e x) = 0 := by simp [midf, uvec]

theorem bq3_tvec : bq3 e 1 (tvec e) = tvec e := by simp [bq3_one, tvec]
theorem bq3_uvec (x : Fin m → K) : bq3 e 2 (uvec e x) = uvec e x := by simp [bq3_two, uvec]

theorem upf_bq3 (c : Fin 3) (v : V) : upf e (bq3 e c v) = if c = 2 then upf e v else 0 := by
  fin_cases c <;> simp [upf, bq3_zero, bq3_one, bq3_two]

theorem midf_bq3 (c : Fin 3) (v : V) : midf e (bq3 e c v) = if c = 1 then midf e v else 0 := by
  fin_cases c <;> simp [midf, bq3_zero, bq3_one, bq3_two]

variable (f : V →ₗ[K] V)

/-- The shape of a quotient radical element on one factor. -/
def IsRQ (x : Fin m → K) : Prop :=
  ∃ (Nq : (Fin m → K) →ₗ[K] (Fin m → K)) (l : (Fin m → K) →ₗ[K] K), ∀ v,
    e (f v) = ((e v).1 + (e v).2.1 • x + Nq (e v).2.2, ((e v).2.1 + l (e v).2.2, (e v).2.2))

/-- The shape of a central radical element on one factor. -/
def IsRC : Prop :=
  ∃ Nc : (Fin m → K) →ₗ[K] (Fin m → K), ∀ v, e (f v) = ((e v).1 + Nc (e v).2.2, (e v).2)

theorem rq_t {x : Fin m → K} (h : IsRQ e f x) : f (tvec e) = tvec e + uvec e x := by
  obtain ⟨Nq, l, hf⟩ := h
  apply e.injective
  rw [hf]
  simp [tvec, uvec]

theorem rq_u {x : Fin m → K} (h : IsRQ e f x) (y : Fin m → K) : f (uvec e y) = uvec e y := by
  obtain ⟨Nq, l, hf⟩ := h
  apply e.injective
  rw [hf]
  simp [uvec]

theorem rq_uni {x : Fin m → K} (h : IsRQ e f x) : IsUni3 e f := by
  obtain ⟨Nq, l, hf⟩ := h
  exact ⟨LinearMap.smulRight LinearMap.id x, Nq, l, fun v => by rw [hf]; rfl⟩

theorem rc_t (h : IsRC e f) : f (tvec e) = tvec e := by
  obtain ⟨Nc, hf⟩ := h
  apply e.injective
  rw [hf]
  simp [tvec]

theorem rc_uni (h : IsRC e f) : IsUni3 e f := by
  obtain ⟨Nc, hf⟩ := h
  exact ⟨0, Nc, 0, fun v => by rw [hf]; simp⟩

end Factor

section Coord

variable {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃] (e₁ : V₁ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)))
  (e₂ : V₂ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))) (e₃ : V₃ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)))

/-- The coordinate `(k, l)` of the product of blocks `A ⊗ A ⊗ K t`. -/
noncomputable def Φ₁₂ (k l : Fin m) : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj k ∘ₗ upf e₁)
    ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj l ∘ₗ upf e₂)
      (midf e₃))

/-- The coordinate `(k, l)` of the product of blocks `A ⊗ K t ⊗ A`. -/
noncomputable def Φ₁₃ (k l : Fin m) : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj k ∘ₗ upf e₁)
    ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (midf e₂)
      (LinearMap.proj l ∘ₗ upf e₃))

theorem Φ₁₂_tmul (k l : Fin m) (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    Φ₁₂ e₁ e₂ e₃ k l (v₁ ⊗ₜ (v₂ ⊗ₜ v₃)) = upf e₁ v₁ k * (upf e₂ v₂ l * midf e₃ v₃) := by
  simp [Φ₁₂]

theorem Φ₁₃_tmul (k l : Fin m) (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    Φ₁₃ e₁ e₂ e₃ k l (v₁ ⊗ₜ (v₂ ⊗ₜ v₃)) = upf e₁ v₁ k * (midf e₂ v₂ * upf e₃ v₃ l) := by
  simp [Φ₁₃]

theorem Φ₁₂_Qb3 (k l : Fin m) (β : Fin 3 × Fin 3 × Fin 3) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Φ₁₂ e₁ e₂ e₃ k l (Qb3 e₁ e₂ e₃ β w) = if β = (2, 2, 1) then Φ₁₂ e₁ e₂ e₃ k l w else 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      obtain ⟨b₁, b₂, b₃⟩ := β
      simp only [Qb3, TensorProduct.map_tmul, Φ₁₂_tmul, upf_bq3, midf_bq3, Prod.mk.injEq]
      by_cases h1 : b₁ = 2 <;> by_cases h2 : b₂ = 2 <;> by_cases h3 : b₃ = 1 <;> simp [h1, h2, h3]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy]
      split_ifs <;> simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    split_ifs <;> simp

theorem Φ₁₃_Qb3 (k l : Fin m) (β : Fin 3 × Fin 3 × Fin 3) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Φ₁₃ e₁ e₂ e₃ k l (Qb3 e₁ e₂ e₃ β w) = if β = (2, 1, 2) then Φ₁₃ e₁ e₂ e₃ k l w else 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      obtain ⟨b₁, b₂, b₃⟩ := β
      simp only [Qb3, TensorProduct.map_tmul, Φ₁₃_tmul, upf_bq3, midf_bq3, Prod.mk.injEq]
      by_cases h1 : b₁ = 2 <;> by_cases h2 : b₂ = 1 <;> by_cases h3 : b₃ = 2 <;> simp [h1, h2, h3]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy]
      split_ifs <;> simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    split_ifs <;> simp

/-- `Φ₁₂` sees only weight five. -/
theorem Φ₁₂_piW3 (k l : Fin m) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Φ₁₂ e₁ e₂ e₃ k l (piW3 e₁ e₂ e₃ 5 w) = Φ₁₂ e₁ e₂ e₃ k l w := by
  rw [piW3_apply, map_sum]
  rw [Finset.sum_eq_single (2, 2, 1)]
  · simp [wt3_mk, Φ₁₂_Qb3]
  · intro β _ hβ
    split_ifs <;> simp [Φ₁₂_Qb3, hβ]
  · simp

/-- `Φ₁₃` sees only weight five. -/
theorem Φ₁₃_piW3 (k l : Fin m) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Φ₁₃ e₁ e₂ e₃ k l (piW3 e₁ e₂ e₃ 5 w) = Φ₁₃ e₁ e₂ e₃ k l w := by
  rw [piW3_apply, map_sum]
  rw [Finset.sum_eq_single (2, 1, 2)]
  · simp [wt3_mk, Φ₁₃_Qb3]
  · intro β _ hβ
    split_ifs <;> simp [Φ₁₃_Qb3, hβ]
  · simp

variable {f₁ : V₁ →ₗ[K] V₁} {f₂ : V₂ →ₗ[K] V₂} {f₃ : V₃ →ₗ[K] V₃} {x₁ x₂ x₃ : Fin m → K}
  (h₁ : IsRQ e₁ f₁ x₁) (h₂ : IsRQ e₂ f₂ x₂) (h₃ : IsRQ e₃ f₃ x₃)
include h₁ h₂ h₃

theorem Φ₁₂_act (k l : Fin m) (y₁ y₂ y₃ : Fin m → K) :
    Φ₁₂ e₁ e₂ e₃ k l (TensorProduct.map f₁ (TensorProduct.map f₂ f₃)
      (ιs₁ e₁ e₂ e₃ y₁ + ιs₂ e₁ e₂ e₃ y₂ + ιs₃ e₁ e₂ e₃ y₃)) = y₁ k * x₂ l + x₁ k * y₂ l := by
  simp only [map_add, ιs₁_apply, ιs₂_apply, ιs₃_apply, TensorProduct.map_tmul, rq_t e₁ f₁ h₁,
    rq_t e₂ f₂ h₂, rq_t e₃ f₃ h₃, rq_u e₁ f₁ h₁, rq_u e₂ f₂ h₂, rq_u e₃ f₃ h₃, Φ₁₂_tmul,
    upf_tvec, upf_uvec, midf_tvec, midf_uvec, Pi.add_apply, Pi.zero_apply]
  ring

theorem Φ₁₃_act (k l : Fin m) (y₁ y₂ y₃ : Fin m → K) :
    Φ₁₃ e₁ e₂ e₃ k l (TensorProduct.map f₁ (TensorProduct.map f₂ f₃)
      (ιs₁ e₁ e₂ e₃ y₁ + ιs₂ e₁ e₂ e₃ y₂ + ιs₃ e₁ e₂ e₃ y₃)) = y₁ k * x₃ l + x₁ k * y₃ l := by
  simp only [map_add, ιs₁_apply, ιs₂_apply, ιs₃_apply, TensorProduct.map_tmul, rq_t e₁ f₁ h₁,
    rq_t e₂ f₂ h₂, rq_t e₃ f₃ h₃, rq_u e₁ f₁ h₁, rq_u e₂ f₂ h₂, rq_u e₃ f₃ h₃, Φ₁₃_tmul,
    upf_tvec, upf_uvec, midf_tvec, midf_uvec, Pi.add_apply, Pi.zero_apply]
  ring

omit h₁ h₂ h₃ in
/-- The pure tensor `t ⊗ t ⊗ t`. -/
noncomputable abbrev ttt : V₁ ⊗[K] (V₂ ⊗[K] V₃) := tvec e₁ ⊗ₜ (tvec e₂ ⊗ₜ tvec e₃)

theorem act_ttt : TensorProduct.map f₁ (TensorProduct.map f₂ f₃) (ttt e₁ e₂ e₃) - ttt e₁ e₂ e₃ =
    (ιs₁ e₁ e₂ e₃ x₁ + ιs₂ e₁ e₂ e₃ x₂ + ιs₃ e₁ e₂ e₃ x₃) +
      (uvec e₁ x₁ ⊗ₜ (uvec e₂ x₂ ⊗ₜ tvec e₃) + uvec e₁ x₁ ⊗ₜ (tvec e₂ ⊗ₜ uvec e₃ x₃) +
        tvec e₁ ⊗ₜ (uvec e₂ x₂ ⊗ₜ uvec e₃ x₃)) + uvec e₁ x₁ ⊗ₜ (uvec e₂ x₂ ⊗ₜ uvec e₃ x₃) := by
  simp only [ttt, TensorProduct.map_tmul, rq_t e₁ f₁ h₁, rq_t e₂ f₂ h₂, rq_t e₃ f₃ h₃,
    TensorProduct.add_tmul, TensorProduct.tmul_add, ιs₁_apply, ιs₂_apply, ιs₃_apply]
  abel

end Coord

section Weights

variable {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃] (e₁ : V₁ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)))
  (e₂ : V₂ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))) (e₃ : V₃ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)))
  {f₁ : V₁ →ₗ[K] V₁} {f₂ : V₂ →ₗ[K] V₂} {f₃ : V₃ →ₗ[K] V₃} {x₁ x₂ x₃ : Fin m → K}
  (h₁ : IsRQ e₁ f₁ x₁) (h₂ : IsRQ e₂ f₂ x₂) (h₃ : IsRQ e₃ f₃ x₃)
include h₁ h₂ h₃

/-- **The weights of `u(X)(t ⊗ t ⊗ t) - t ⊗ t ⊗ t`** (`tensor:su-cubic-cohomology`): nothing below weight
four. -/
theorem piW3_act_ttt_lt (d : ℕ) (hd : d < 4) :
    piW3 e₁ e₂ e₃ d (TensorProduct.map f₁ (TensorProduct.map f₂ f₃) (ttt e₁ e₂ e₃) -
      ttt e₁ e₂ e₃) = 0 := by
  rw [act_ttt e₁ e₂ e₃ h₁ h₂ h₃]
  simp only [map_add, ιs₁_apply, ιs₂_apply, ιs₃_apply]
  rw [piW3_blk e₁ e₂ e₃ (bq3_uvec e₁ x₁) (bq3_tvec e₂) (bq3_tvec e₃),
    piW3_blk e₁ e₂ e₃ (bq3_tvec e₁) (bq3_uvec e₂ x₂) (bq3_tvec e₃),
    piW3_blk e₁ e₂ e₃ (bq3_tvec e₁) (bq3_tvec e₂) (bq3_uvec e₃ x₃),
    piW3_blk e₁ e₂ e₃ (bq3_uvec e₁ x₁) (bq3_uvec e₂ x₂) (bq3_tvec e₃),
    piW3_blk e₁ e₂ e₃ (bq3_uvec e₁ x₁) (bq3_tvec e₂) (bq3_uvec e₃ x₃),
    piW3_blk e₁ e₂ e₃ (bq3_tvec e₁) (bq3_uvec e₂ x₂) (bq3_uvec e₃ x₃),
    piW3_blk e₁ e₂ e₃ (bq3_uvec e₁ x₁) (bq3_uvec e₂ x₂) (bq3_uvec e₃ x₃)]
  simp only [Fin.isValue, Fin.val_two, Fin.val_one]
  simp [show 2 + 1 + 1 ≠ d by omega, show 2 + 2 + 1 ≠ d by omega,
    show 2 + 2 + 2 ≠ d by omega]

/-- **The weight-four part of `u(X)(t ⊗ t ⊗ t)`** (`tensor:su-cubic-cohomology`):
`X^{[a₁]} ⊗ t ⊗ t + t ⊗ X^{[a₂]} ⊗ t + t ⊗ t ⊗ X^{[a₃]}`. -/
theorem piW3_act_ttt_four :
    piW3 e₁ e₂ e₃ 4 (TensorProduct.map f₁ (TensorProduct.map f₂ f₃) (ttt e₁ e₂ e₃) -
      ttt e₁ e₂ e₃) = ιs₁ e₁ e₂ e₃ x₁ + ιs₂ e₁ e₂ e₃ x₂ + ιs₃ e₁ e₂ e₃ x₃ := by
  rw [act_ttt e₁ e₂ e₃ h₁ h₂ h₃]
  simp only [map_add, ιs₁_apply, ιs₂_apply, ιs₃_apply]
  rw [piW3_blk e₁ e₂ e₃ (bq3_uvec e₁ x₁) (bq3_tvec e₂) (bq3_tvec e₃),
    piW3_blk e₁ e₂ e₃ (bq3_tvec e₁) (bq3_uvec e₂ x₂) (bq3_tvec e₃),
    piW3_blk e₁ e₂ e₃ (bq3_tvec e₁) (bq3_tvec e₂) (bq3_uvec e₃ x₃),
    piW3_blk e₁ e₂ e₃ (bq3_uvec e₁ x₁) (bq3_uvec e₂ x₂) (bq3_tvec e₃),
    piW3_blk e₁ e₂ e₃ (bq3_uvec e₁ x₁) (bq3_tvec e₂) (bq3_uvec e₃ x₃),
    piW3_blk e₁ e₂ e₃ (bq3_tvec e₁) (bq3_uvec e₂ x₂) (bq3_uvec e₃ x₃),
    piW3_blk e₁ e₂ e₃ (bq3_uvec e₁ x₁) (bq3_uvec e₂ x₂) (bq3_uvec e₃ x₃)]
  simp only [Fin.isValue, Fin.val_two, Fin.val_one]
  simp

end Weights

section Gammas

variable [CharP K 2] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂] [AddCommGroup V₃] [Module K V₃] (e₁ : V₁ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)))
  (e₂ : V₂ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))) (e₃ : V₃ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)))

theorem vtw_ev (a : ℕ) (i : Fin m) : vtw a (ev i : Fin m → K) = ev i := by
  ext j
  simp only [vtw, ev, Pi.single_apply]
  split_ifs <;> simp

/-- **The commutation identity forces one common parameter** (`tensor:su-cubic-cohomology`). -/
theorem gammas_eq (hm : 2 ≤ m) (a₁ a₂ a₃ : ℕ) (f₁ : (Fin m → K) → V₁ →ₗ[K] V₁)
    (f₂ : (Fin m → K) → V₂ →ₗ[K] V₂) (f₃ : (Fin m → K) → V₃ →ₗ[K] V₃)
    (hf₁ : ∀ X, IsRQ e₁ (f₁ X) (vtw a₁ X)) (hf₂ : ∀ X, IsRQ e₂ (f₂ X) (vtw a₂ X))
    (hf₃ : ∀ X, IsRQ e₃ (f₃ X) (vtw a₃ X)) (μ₁ μ₂ μ₃ : K)
    (h12 : ∀ X Y k l, Φ₁₂ e₁ e₂ e₃ k l (TensorProduct.map (f₁ X) (TensorProduct.map (f₂ X) (f₃ X))
        (ιs₁ e₁ e₂ e₃ (μ₁ • vtw a₁ Y) + ιs₂ e₁ e₂ e₃ (μ₂ • vtw a₂ Y) +
          ιs₃ e₁ e₂ e₃ (μ₃ • vtw a₃ Y))) =
      Φ₁₂ e₁ e₂ e₃ k l (TensorProduct.map (f₁ Y) (TensorProduct.map (f₂ Y) (f₃ Y))
        (ιs₁ e₁ e₂ e₃ (μ₁ • vtw a₁ X) + ιs₂ e₁ e₂ e₃ (μ₂ • vtw a₂ X) +
          ιs₃ e₁ e₂ e₃ (μ₃ • vtw a₃ X))))
    (h13 : ∀ X Y k l, Φ₁₃ e₁ e₂ e₃ k l (TensorProduct.map (f₁ X) (TensorProduct.map (f₂ X) (f₃ X))
        (ιs₁ e₁ e₂ e₃ (μ₁ • vtw a₁ Y) + ιs₂ e₁ e₂ e₃ (μ₂ • vtw a₂ Y) +
          ιs₃ e₁ e₂ e₃ (μ₃ • vtw a₃ Y))) =
      Φ₁₃ e₁ e₂ e₃ k l (TensorProduct.map (f₁ Y) (TensorProduct.map (f₂ Y) (f₃ Y))
        (ιs₁ e₁ e₂ e₃ (μ₁ • vtw a₁ X) + ιs₂ e₁ e₂ e₃ (μ₂ • vtw a₂ X) +
          ιs₃ e₁ e₂ e₃ (μ₃ • vtw a₃ X)))) :
    μ₂ = μ₁ ∧ μ₃ = μ₁ := by
  classical
  set i : Fin m := ⟨0, by omega⟩
  set j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hji : j ≠ i := Ne.symm hij
  have e12 := h12 (ev i) (ev j) j i
  have e13 := h13 (ev i) (ev j) j i
  rw [Φ₁₂_act e₁ e₂ e₃ (hf₁ _) (hf₂ _) (hf₃ _), Φ₁₂_act e₁ e₂ e₃ (hf₁ _) (hf₂ _) (hf₃ _)] at e12
  rw [Φ₁₃_act e₁ e₂ e₃ (hf₁ _) (hf₂ _) (hf₃ _), Φ₁₃_act e₁ e₂ e₃ (hf₁ _) (hf₂ _) (hf₃ _)] at e13
  simp only [vtw_ev] at e12 e13
  simp [ev, hij, hji, vtw] at e12 e13
  exact ⟨e12.symm, e13.symm⟩

end Gammas

end GroupIso.W6CubH1
