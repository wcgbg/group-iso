import GroupIso.Classical.W5HomRange.Frame
import GroupIso.Classical.P6bDerTr.UnitFrame
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Unitary test elements and their coordinate equations

Helpers for the unitary case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`.

In an orthonormal frame of a `σ`-Hermitian form the special unitary group is
`SU_n = {M : (M^σ)ᵀ M = 1, det M = 1}`.

* `blk x y a b c d`: the identity with the `2 × 2` block `[[a, b], [c, d]]` on the coordinates
  `x, y`; its row and column sums, products, transpose and determinant.
* `uGL a b = blk x y a b (-σ b) (σ a)` for `a σ(a) + b σ(b) = 1`, an element of `SU_n`.
* `tw_unitary`: an element of `U_n` acts on `V^{[r]}` by `M^{τ}` with `τ = Frob^r` and on its dual
  by `M^{τ}` with `τ = Frob^r ∘ σ` (`tauR`), since `M^{-T} = M^σ`.
* `u_alpha_cond` (`u_beta_cond`, `u_gamma_cond`): for coordinates of the closed form
  `model α β γ δ'` satisfying the coordinate equations at every `uGL a b`, a nonzero `α` forces
  the source and position `1` to carry the same field automorphism and positions `2, 3` to be
  paired (`τ₃ = τ₂ ∘ σ`), read off at `(x; x, z, z)` and `(z; z, x, y)`; the automorphisms agree on
  every element since the entries `a, b/a` of `uGL` range over all of `K` (norms of a finite field).
* `u_delta_zero`: the diagonal term `δ' Σ_a e_a^{⊗3}` satisfies the equation of `uGL a b`,
  `a, b ≠ 0`, only for `δ' = 0`.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical

section Blk

variable {K : Type} [Field K] {n : ℕ}

/-- The identity with the block `[[a, b], [c, d]]` on the coordinates `x, y`. -/
def blk (x y : Fin n) (a b c d : K) : Matrix (Fin n) (Fin n) K := of fun i j =>
  if i = x then (if j = x then a else if j = y then b else 0)
  else if i = y then (if j = x then c else if j = y then d else 0)
  else (if i = j then 1 else 0)

theorem sum_blk_row {x y : Fin n} (hxy : x ≠ y) (a b c d : K) (f : Fin n → K) (i : Fin n) :
    ∑ i', blk x y a b c d i i' * f i' =
      if i = x then a * f x + b * f y else if i = y then c * f x + d * f y else f i := by
  by_cases hx : i = x
  · subst hx
    rw [Finset.sum_eq_add i y hxy (fun c _ hc => by simp [blk, hc.1, hc.2]) (by simp) (by simp)]
    simp [blk, Ne.symm hxy]
  · by_cases hy : i = y
    · subst hy
      rw [Finset.sum_eq_add x i hxy (fun c _ hc => by simp [blk, hc.1, hc.2, hx]) (by simp)
        (by simp)]
      simp [blk, hx]
    · rw [Finset.sum_eq_single i]
      · simp [blk, hx, hy]
      · intro j _ hj; simp [blk, hx, hy, Ne.symm hj]
      · simp

theorem blk_transpose (x y : Fin n) (a b c d : K) : (blk x y a b c d)ᵀ = blk x y a c b d := by
  ext i j
  simp only [blk, transpose_apply, of_apply]
  split_ifs <;> subst_vars <;> first | rfl | (exfalso; tauto)

theorem sum_blk_col {x y : Fin n} (hxy : x ≠ y) (a b c d : K) (f : Fin n → K) (j : Fin n) :
    ∑ j', blk x y a b c d j' j * f j' =
      if j = x then a * f x + c * f y else if j = y then b * f x + d * f y else f j := by
  have : ∀ j', blk x y a b c d j' j = blk x y a c b d j j' := fun j' => by
    rw [← blk_transpose, transpose_apply]
  simp only [this]
  exact sum_blk_row hxy a c b d f j

theorem blk_map {x y : Fin n} (τ : K →+* K) (a b c d : K) :
    (blk x y a b c d).map τ = blk x y (τ a) (τ b) (τ c) (τ d) := by
  ext i j
  simp only [blk, map_apply, of_apply]
  split_ifs <;> simp

theorem blk_mapE {x y : Fin n} (τ : K ≃+* K) (a b c d : K) :
    (blk x y a b c d).map τ = blk x y (τ a) (τ b) (τ c) (τ d) :=
  blk_map (τ : K →+* K) a b c d

theorem blk_one {x y : Fin n} (hxy : x ≠ y) : blk x y (1 : K) 0 0 1 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  simp only [blk, of_apply]
  split_ifs <;> simp_all

theorem blk_mul {x y : Fin n} (hxy : x ≠ y) (a b c d a' b' c' d' : K) :
    blk x y a b c d * blk x y a' b' c' d' =
      blk x y (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext i j
  rw [Matrix.mul_apply, sum_blk_row hxy a b c d (fun k => blk x y a' b' c' d' k j)]
  simp only [blk, of_apply]
  split_ifs <;> subst_vars <;> first | (exfalso; tauto) | ring

theorem blk_det {x y : Fin n} (hxy : x ≠ y) (a b c d : K) :
    (blk x y a b c d).det = a * d - b * c := by
  set A : Matrix (Fin n) (Fin 2) K := of fun i k => if i = ![x, y] k then 1 else 0
  set B : Matrix (Fin 2) (Fin n) K := of fun k j =>
    ![if j = x then a - 1 else if j = y then b else 0,
      if j = x then c else if j = y then d - 1 else 0] k
  have h1 : blk x y a b c d = 1 + A * B := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, blk, A, B,
      of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs <;> subst_vars <;> simp_all
  have hBA : ∀ k k', (B * A) k k' = B k (![x, y] k') := by
    intro k k'
    simp only [Matrix.mul_apply, A, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h2 : 1 + B * A = !![a, b; c, d] := by
    ext k k'
    rw [Matrix.add_apply, hBA]
    fin_cases k <;> fin_cases k' <;> simp [B, Ne.symm hxy]
  rw [h1, det_one_add_mul_comm, h2, det_fin_two_of]

end Blk

section UGL

variable {K : Type} [Field K] {n : ℕ} (σ : K ≃+* K)

/-- The unitary block `[[a, b], [-σ b, σ a]]` in `GL`, for `a σ(a) + b σ(b) = 1`. -/
noncomputable def uGL (_hσ : ∀ c, σ (σ c) = c) {x y : Fin n} (hxy : x ≠ y) (a b : K)
    (h : a * σ a + b * σ b = 1) : GL (Fin n) K :=
  ⟨blk x y a b (-σ b) (σ a), blk x y (σ a) (-b) (σ b) a,
    by rw [blk_mul hxy, ← blk_one hxy]; congr 1 <;> first | ring1 | linear_combination h,
    by rw [blk_mul hxy, ← blk_one hxy]; congr 1 <;> first | ring1 | linear_combination h⟩

variable {σ}

theorem uGL_val (hσ : ∀ c, σ (σ c) = c) {x y : Fin n} (hxy : x ≠ y) (a b : K)
    (h : a * σ a + b * σ b = 1) :
    ((uGL σ hσ hxy a b h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      blk x y a b (-σ b) (σ a) := rfl

theorem uGL_unitary (hσ : ∀ c, σ (σ c) = c) {x y : Fin n} (hxy : x ≠ y) (a b : K)
    (h : a * σ a + b * σ b = 1) :
    (((uGL σ hσ hxy a b h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ *
      (uGL σ hσ hxy a b h : GL (Fin n) K) = 1 := by
  rw [uGL_val, blk_mapE, blk_transpose]
  simp only [map_neg, hσ]
  rw [blk_mul hxy, ← blk_one hxy]
  congr 1 <;> first | ring1 | linear_combination h

theorem uGL_det (hσ : ∀ c, σ (σ c) = c) {x y : Fin n} (hxy : x ≠ y) (a b : K)
    (h : a * σ a + b * σ b = 1) :
    Matrix.GeneralLinearGroup.det (uGL σ hσ hxy a b h) = 1 := by
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, uGL_val, blk_det hxy, Units.val_one]
  linear_combination h

end UGL

section Tau

variable {K : Type} [Field K] {n : ℕ} (p : ℕ) [Fact p.Prime] [CharP K p] (σ : K ≃+* K)

/-- The field automorphism by which a unitary matrix acts on `V^{[r]}` (`d = false`) or its dual
(`d = true`) in an orthonormal frame. -/
noncomputable def tauR (r : ℕ) (d : Bool) : K →+* K :=
  if d then (iterateFrobenius K p r).comp (σ : K →+* K) else iterateFrobenius K p r

variable {p σ}

/-- **Unitary matrices on basic modules**: `tw(M) = M^{τ}`. -/
theorem tw_unitary (r : ℕ) (d : Bool) (M : GL (Fin n) K)
    (hM : ((M : Matrix (Fin n) (Fin n) K).map σ)ᵀ * M = 1) :
    tw p r d M = (M : Matrix (Fin n) (Fin n) K).map (tauR p σ r d) := by
  cases d with
  | false => rw [tw_false]; rfl
  | true =>
    have hinv : Units.val M⁻¹ = ((M : Matrix (Fin n) (Fin n) K).map σ)ᵀ :=
      Units.inv_eq_of_mul_eq_one_left hM
    rw [tw_true, ← map_inv, twistHom_val, hinv]
    ext i j
    simp [tauR]

theorem tw_uGL (hσ : ∀ c, σ (σ c) = c) (r : ℕ) (d : Bool) {x y : Fin n} (hxy : x ≠ y) (a b : K)
    (h : a * σ a + b * σ b = 1) :
    tw p r d (uGL σ hσ hxy a b h) = blk x y (tauR p σ r d a) (tauR p σ r d b)
      (-tauR p σ r d (σ b)) (tauR p σ r d (σ a)) := by
  rw [tw_unitary r d _ (uGL_unitary hσ hxy a b h), uGL_val, blk_map, map_neg]

end Tau

section Norm

variable {K : Type} [Field K] [Fintype K] {σ : K ≃+* K}

/-- Every element of the fixed field is a norm `l σ(l)` (zero included). -/
theorem exists_norm_eq' (h1 : σ ≠ RingEquiv.refl K) (h2 : ∀ x, σ (σ x) = x) {c : K}
    (hcσ : σ c = c) : ∃ l : K, l * σ l = c := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  · exact P6bDerTr.exists_norm_eq σ h1 h2 hc hcσ

/-- Two ring endomorphisms with `τ(b) ψ(a) = τ(a) ψ(b)` whenever `a σ(a) + b σ(b) = 1` agree. -/
theorem ringHom_eq_of_norm (h1 : σ ≠ RingEquiv.refl K) (h2 : ∀ x, σ (σ x) = x)
    (htwo : (2 : K) ≠ 0) (τ ψ : K →+* K)
    (h : ∀ a b, a * σ a + b * σ b = 1 → τ b * ψ a = τ a * ψ b) (c : K) : τ c = ψ c := by
  have key : ∀ c : K, 1 + c * σ c ≠ 0 → τ c = ψ c := by
    intro c hc
    have hfix : σ (1 + c * σ c)⁻¹ = (1 + c * σ c)⁻¹ := by
      rw [map_inv₀, map_add, map_one, map_mul, h2, mul_comm]
    obtain ⟨a, ha⟩ := exists_norm_eq' h1 h2 hfix
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp only [zero_mul] at ha
      exact inv_ne_zero hc ha.symm
    have hab : a * σ a + c * a * σ (c * a) = 1 := by
      rw [map_mul]
      calc a * σ a + c * a * (σ c * σ a) = (a * σ a) * (1 + c * σ c) := by ring
        _ = 1 := by rw [ha, inv_mul_cancel₀ hc]
    have e := h a (c * a) hab
    rw [map_mul, map_mul] at e
    have hτa : τ a ≠ 0 := (map_ne_zero τ).2 ha0
    have hψa : ψ a ≠ 0 := (map_ne_zero ψ).2 ha0
    have : (τ c - ψ c) * (τ a * ψ a) = 0 := by linear_combination e
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hτa hψa))
  by_cases hc : 1 + c * σ c = 0
  · by_cases hc1 : 1 + (c + 1) * σ (c + 1) = 0
    · have hc2 : 1 + (c - 1) * σ (c - 1) ≠ 0 := by
        intro hc2
        rw [map_add, map_one] at hc1
        rw [map_sub, map_one] at hc2
        exact htwo (by linear_combination hc1 + hc2 - 2 * hc)
      have := key (c - 1) hc2
      rw [map_sub, map_sub, map_one, map_one] at this
      linear_combination this
    · have := key (c + 1) hc1
      rw [map_add, map_add, map_one, map_one] at this
      linear_combination this
  · exact key c hc

end Norm

section Cond

variable {K : Type} [Field K] [Fintype K] {n : ℕ} {p : ℕ} [Fact p.Prime] [CharP K p]
  {σ : K ≃+* K} {r₀ r₁ r₂ r₃ : ℕ} {d₀ d₁ d₂ d₃ : Bool}

/-- **The pairings of a nonzero `α`-term, unitary case.** -/
theorem u_alpha_cond (h1 : σ ≠ RingEquiv.refl K) (hσ : ∀ x, σ (σ x) = x) (htwo : (2 : K) ≠ 0)
    {α β γ δ : K} {F : Fin n → Fin n → Fin n → Fin n → K}
    (hF : ∀ a i j l, F a i j l = model α β γ δ a i j l) {x y z : Fin n} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z)
    (hU : ∀ a b (h : a * σ a + b * σ b = 1),
      CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (uGL σ hσ hxy a b h)) (hα : α ≠ 0) :
    (∀ c, tauR p σ r₀ d₀ c = tauR p σ r₁ d₁ c) ∧
      ∀ c, tauR p σ r₃ d₃ c = tauR p σ r₂ d₂ (σ c) := by
  have hU' : ∀ a b (h : a * σ a + b * σ b = 1),
      CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ (model α β γ δ) (uGL σ hσ hxy a b h) :=
    fun a b h => coefEq_congr hF (hU a b h)
  clear hU hF
  constructor
  · intro c
    have hfix : σ (1 - c * σ c) = 1 - c * σ c := by
      rw [map_sub, map_one, map_mul, hσ, mul_comm]
    obtain ⟨b, hb⟩ := exists_norm_eq' h1 hσ hfix
    have hcb : c * σ c + b * σ b = 1 := by rw [hb]; ring
    have e := hU' c b hcb x x z z
    simp only [tw_uGL, sum_blk_row hxy, sum_blk_col hxy] at e
    simp [model, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz] at e
    exact e.resolve_right hα
  · intro c
    symm
    refine ringHom_eq_of_norm h1 hσ htwo (tauR p σ r₂ d₂) ((tauR p σ r₃ d₃).comp σ.symm)
      (fun a b hab => ?_) (σ c) |>.trans ?_
    · have e := hU' a b hab z z x y
      simp only [tw_uGL, sum_blk_row hxy, sum_blk_col hxy] at e
      simp [model, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz] at e
      have hs : ∀ u, σ.symm u = σ u := fun u => by
        rw [RingEquiv.symm_apply_eq, hσ]
      simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.coe_toRingHom, hs]
      have h0 : ((tauR p σ r₂ d₂) b * (tauR p σ r₃ d₃) (σ a) -
          (tauR p σ r₂ d₂) a * (tauR p σ r₃ d₃) (σ b)) * α = 0 := by linear_combination -e
      linear_combination (mul_eq_zero.1 h0).resolve_right hα
    · simp [RingEquiv.symm_apply_apply]

/-- **The pairings of a nonzero `β`-term, unitary case.** -/
theorem u_beta_cond (h1 : σ ≠ RingEquiv.refl K) (hσ : ∀ x, σ (σ x) = x) (htwo : (2 : K) ≠ 0)
    {α β γ δ : K} {F : Fin n → Fin n → Fin n → Fin n → K}
    (hF : ∀ a i j l, F a i j l = model α β γ δ a i j l) {x y z : Fin n} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z)
    (hU : ∀ a b (h : a * σ a + b * σ b = 1),
      CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (uGL σ hσ hxy a b h)) (hβ : β ≠ 0) :
    (∀ c, tauR p σ r₀ d₀ c = tauR p σ r₂ d₂ c) ∧
      ∀ c, tauR p σ r₃ d₃ c = tauR p σ r₁ d₁ (σ c) :=
  u_alpha_cond (F := fun a i j l => F a j i l) (α := β) (β := α) (γ := γ) (δ := δ) h1 hσ htwo
    (fun a i j l => by rw [hF, model_swap12]) hxy hxz hyz (fun a b h => (hU a b h).swap12) hβ

/-- **The pairings of a nonzero `γ`-term, unitary case.** -/
theorem u_gamma_cond (h1 : σ ≠ RingEquiv.refl K) (hσ : ∀ x, σ (σ x) = x) (htwo : (2 : K) ≠ 0)
    {α β γ δ : K} {F : Fin n → Fin n → Fin n → Fin n → K}
    (hF : ∀ a i j l, F a i j l = model α β γ δ a i j l) {x y z : Fin n} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z)
    (hU : ∀ a b (h : a * σ a + b * σ b = 1),
      CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (uGL σ hσ hxy a b h)) (hγ : γ ≠ 0) :
    (∀ c, tauR p σ r₀ d₀ c = tauR p σ r₃ d₃ c) ∧
      ∀ c, tauR p σ r₁ d₁ c = tauR p σ r₂ d₂ (σ c) :=
  u_alpha_cond (F := fun a i j l => F a l j i) (α := γ) (β := β) (γ := α) (δ := δ) h1 hσ htwo
    (fun a i j l => by rw [hF, model_swap13]) hxy hxz hyz (fun a b h => (hU a b h).swap13) hγ

/-- **No diagonal term, unitary case.** -/
theorem u_delta_zero (h1 : σ ≠ RingEquiv.refl K) (hσ : ∀ x, σ (σ x) = x) (htwo : (2 : K) ≠ 0)
    {δ : K} {x y : Fin n} (hxy : x ≠ y)
    (hU : ∀ a b (h : a * σ a + b * σ b = 1),
      CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ (model 0 0 0 δ) (uGL σ hσ hxy a b h)) : δ = 0 := by
  have hfix : σ (2 : K)⁻¹ = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  obtain ⟨a, ha⟩ := exists_norm_eq' h1 hσ hfix
  have ha0 : a ≠ 0 := by
    rintro rfl; simp only [zero_mul] at ha; exact inv_ne_zero htwo ha.symm
  have hab : a * σ a + a * σ a = 1 := by rw [ha]; field_simp; norm_num
  have e := hU a a hab x x y y
  simp only [tw_uGL, sum_blk_row hxy, sum_blk_col hxy] at e
  have hσa : σ a ≠ 0 := (map_ne_zero σ).2 ha0
  simp [model, hxy, Ne.symm hxy, ha0, hσa] at e
  exact e

end Cond

end GroupIso.W5HomRange
