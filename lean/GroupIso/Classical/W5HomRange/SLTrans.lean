import GroupIso.Classical.W5HomRange.SLCoef

/-!
# Transvections: the pairing conditions and the vanishing of the diagonal term

Helpers for the special linear case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`.

For coordinates of the closed form `model α β γ δ'` satisfying the coordinate equations at the
transvections `1 + c E_{xy}`:

* `alpha_cond`: if `α ≠ 0`, the positions `2, 3` carry a natural and a dual module with the same
  Frobenius twist (so `Σ_b e_b ⊗ e_b` is an invariant pairing tensor of `T₂ ⊗ T₃`), and the source
  and position `1` carry the same module. Read off at the coordinates `(z; z, x, y)`, `(z; z, y, x)`,
  `(x; y, z, z)` and `(y; x, z, z)`, where a single transvection moves one index.
* `beta_cond`, `gamma_cond`: the same for the other two pairings, by permuting the positions.
* `coefEq_FA` (`F_B`, `F_C`): conversely, the insertion maps then satisfy the coordinate equations
  at every group element.
* `delta_zero`: the remaining diagonal term `δ' Σ_a e_a^{⊗3}` satisfies no transvection equation
  unless `δ' = 0`; among the four positions (the source counted dually) two have the same
  variance, which gives a coordinate moved by exactly one transvection term.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical

variable {K : Type} [Field K] {n : ℕ} {p : ℕ} [Fact p.Prime] [CharP K p]
  {r₀ r₁ r₂ r₃ : ℕ} {d₀ d₁ d₂ d₃ : Bool}

theorem coefEq_congr {F F' : Fin n → Fin n → Fin n → Fin n → K} (h : ∀ a i j l, F a i j l = F' a i j l)
    {g : GL (Fin n) K} (hF : CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F g) :
    CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F' g := by
  have : F = F' := funext fun a => funext fun i => funext fun j => funext fun l => h a i j l
  rwa [← this]

/-- **The pairings of a nonzero `α`-term.** -/
theorem alpha_cond {α β γ δ : K} {F : Fin n → Fin n → Fin n → Fin n → K}
    (hF : ∀ a i j l, F a i j l = model α β γ δ a i j l) {x y z : Fin n} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z)
    (hT : ∀ c : K, CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (tGL hxy c)) (hα : α ≠ 0) :
    (d₂ ≠ d₃ ∧ ∀ c, iterateFrobenius K p r₂ c = iterateFrobenius K p r₃ c) ∧
      (d₀ = d₁ ∧ ∀ c, iterateFrobenius K p r₀ c = iterateFrobenius K p r₁ c) := by
  have hT' : ∀ c : K, CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ (model α β γ δ) (tGL hxy c) :=
    fun c => coefEq_congr hF (hT c)
  clear hT
  refine ⟨⟨?_, fun c => ?_⟩, ⟨?_, fun c => ?_⟩⟩
  · have e1 := hT' 1 z z x y
    have e2 := hT' 1 z z y x
    clear hT' hF
    cases d₀ <;> cases d₁ <;> cases d₂ <;> cases d₃ <;>
    simp only [tw_tGL, Bool.false_eq_true, ↓reduceIte, sum_transvection_row,
      sum_transvection_col] at e1 e2 <;>
    simp [model, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz] at e1 e2 <;>
    simp_all
  · have e1 := hT' c z z x y
    have e2 := hT' c z z y x
    have f1 := hT' 1 z z x y
    clear hT' hF
    cases d₀ <;> cases d₁ <;> cases d₂ <;> cases d₃ <;>
    simp only [tw_tGL, Bool.false_eq_true, ↓reduceIte, sum_transvection_row,
      sum_transvection_col] at e1 e2 f1 <;>
    simp [model, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz] at e1 e2 f1 <;>
    first
      | (apply mul_right_cancel₀ hα; linear_combination -1 * e1)
      | (apply mul_right_cancel₀ hα; linear_combination e2)
      | simp_all
  · have e3 := hT' 1 x y z z
    have e4 := hT' 1 y x z z
    clear hT' hF
    cases d₀ <;> cases d₁ <;> cases d₂ <;> cases d₃ <;>
    simp only [tw_tGL, Bool.false_eq_true, ↓reduceIte, sum_transvection_row,
      sum_transvection_col] at e3 e4 <;>
    simp [model, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz] at e3 e4 <;>
    first | rfl | (exfalso; exact hα (by simpa using e3))
  · have e3 := hT' c x y z z
    have e4 := hT' c y x z z
    clear hT' hF
    cases d₀ <;> cases d₁ <;> cases d₂ <;> cases d₃ <;>
    simp only [tw_tGL, Bool.false_eq_true, ↓reduceIte, sum_transvection_row,
      sum_transvection_col] at e3 e4 <;>
    simp [model, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz] at e3 e4 <;>
    simp_all

omit [Fact p.Prime] [CharP K p] in
theorem model_swap12 (α β γ δ : K) (a i j l : Fin n) :
    model α β γ δ a j i l = model β α γ δ a i j l := by
  have c3 : (l = a ∧ j = i) ↔ (l = a ∧ i = j) := by rw [eq_comm (a := j)]
  have c4 : (j = a ∧ i = a ∧ l = a) ↔ (i = a ∧ j = a ∧ l = a) := by tauto
  simp only [model, c3, c4]
  ring

omit [Fact p.Prime] [CharP K p] in
theorem model_swap13 (α β γ δ : K) (a i j l : Fin n) :
    model α β γ δ a l j i = model γ β α δ a i j l := by
  have c1 : (l = a ∧ j = i) ↔ (l = a ∧ i = j) := by rw [eq_comm (a := j)]
  have c2 : (j = a ∧ l = i) ↔ (j = a ∧ i = l) := by rw [eq_comm (a := l)]
  have c3 : (i = a ∧ l = j) ↔ (i = a ∧ j = l) := by rw [eq_comm (a := l)]
  have c4 : (l = a ∧ j = a ∧ i = a) ↔ (i = a ∧ j = a ∧ l = a) := by tauto
  simp only [model, c1, c2, c3, c4]
  ring

/-- **The pairings of a nonzero `β`-term.** -/
theorem beta_cond {α β γ δ : K} {F : Fin n → Fin n → Fin n → Fin n → K}
    (hF : ∀ a i j l, F a i j l = model α β γ δ a i j l) {x y z : Fin n} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z)
    (hT : ∀ c : K, CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (tGL hxy c)) (hβ : β ≠ 0) :
    (d₁ ≠ d₃ ∧ ∀ c, iterateFrobenius K p r₁ c = iterateFrobenius K p r₃ c) ∧
      (d₀ = d₂ ∧ ∀ c, iterateFrobenius K p r₀ c = iterateFrobenius K p r₂ c) :=
  alpha_cond (F := fun a i j l => F a j i l) (α := β) (β := α) (γ := γ) (δ := δ)
    (fun a i j l => by rw [hF, model_swap12]) hxy hxz hyz (fun c => (hT c).swap12) hβ

/-- **The pairings of a nonzero `γ`-term.** -/
theorem gamma_cond {α β γ δ : K} {F : Fin n → Fin n → Fin n → Fin n → K}
    (hF : ∀ a i j l, F a i j l = model α β γ δ a i j l) {x y z : Fin n} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z)
    (hT : ∀ c : K, CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (tGL hxy c)) (hγ : γ ≠ 0) :
    (d₂ ≠ d₁ ∧ ∀ c, iterateFrobenius K p r₂ c = iterateFrobenius K p r₁ c) ∧
      (d₀ = d₃ ∧ ∀ c, iterateFrobenius K p r₀ c = iterateFrobenius K p r₃ c) :=
  alpha_cond (F := fun a i j l => F a l j i) (α := γ) (β := β) (γ := α) (δ := δ)
    (fun a i j l => by rw [hF, model_swap13]) hxy hxz hyz (fun c => (hT c).swap13) hγ

/-! ## The insertion maps satisfy the equations -/

theorem tw_congr {r r' : ℕ} (d : Bool) (h : ∀ c, iterateFrobenius K p r c = iterateFrobenius K p r' c)
    (g : GL (Fin n) K) : tw p r d g = tw p r' d g := by
  have : twistHom p n r g = twistHom p n r' g :=
    Units.ext (by rw [twistHom_val, twistHom_val]; ext i j; exact h _)
  cases d with
  | false => rw [tw_false, tw_false]; ext i j; exact h _
  | true => rw [tw_true, tw_true, this]

/-- A natural and a dual module with the same twist: `M Nᵀ = 1`. -/
theorem tw_mul_transpose {r r' : ℕ} {d d' : Bool} (hd : d ≠ d')
    (h : ∀ c, iterateFrobenius K p r c = iterateFrobenius K p r' c) (g : GL (Fin n) K) :
    tw p r d g * (tw p r' d' g)ᵀ = 1 := by
  rw [tw_congr d' (fun c => (h c).symm) g]
  cases d <;> cases d'
  · exact absurd rfl hd
  · rw [tw_false, tw_true, Matrix.transpose_transpose, ← twistHom_val, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]
  · rw [tw_true, tw_false, ← twistHom_val, ← Matrix.transpose_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.transpose_one]
  · exact absurd rfl hd

omit [Fact p.Prime] [CharP K p] in
theorem model_FA (a i j l : Fin n) :
    model (1 : K) 0 0 0 a i j l = if i = a ∧ j = l then 1 else 0 := by
  simp [model]

/-- **`F_A` satisfies the equations** when the source equals position `1` and positions `2, 3`
are paired. -/
theorem coefEq_FA (h01 : d₀ = d₁ ∧ ∀ c, iterateFrobenius K p r₀ c = iterateFrobenius K p r₁ c)
    (h23 : d₂ ≠ d₃ ∧ ∀ c, iterateFrobenius K p r₂ c = iterateFrobenius K p r₃ c)
    (g : GL (Fin n) K) : CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ (model 1 0 0 0) g := by
  intro a i j l
  have hM : tw p r₀ d₀ g = tw p r₁ d₁ g := by rw [h01.1]; exact tw_congr d₁ h01.2 g
  have hN := tw_mul_transpose h23.1 h23.2 g
  simp only [model_FA]
  have lhs : ∑ a', tw p r₀ d₀ g a' a * (if i = a' ∧ j = l then (1 : K) else 0) =
      if j = l then tw p r₁ d₁ g i a else 0 := by
    rw [hM]
    by_cases hjl : j = l
    · simp [hjl, Finset.sum_ite_eq]
    · simp [hjl]
  have rhs : ∀ i', ∑ j', tw p r₂ d₂ g j j' * ∑ l', tw p r₃ d₃ g l l' *
      (if i' = a ∧ j' = l' then (1 : K) else 0) =
      if i' = a then (tw p r₂ d₂ g * (tw p r₃ d₃ g)ᵀ) j l else 0 := fun i' => by
    by_cases hi : i' = a
    · simp [hi, Matrix.mul_apply]
    · simp [hi]
  rw [lhs]
  simp only [rhs]
  simp only [hN, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  by_cases hjl : j = l
  · subst hjl; simp
  · simp [hjl, Matrix.one_apply_ne hjl]

theorem coefEq_FB (h02 : d₀ = d₂ ∧ ∀ c, iterateFrobenius K p r₀ c = iterateFrobenius K p r₂ c)
    (h13 : d₁ ≠ d₃ ∧ ∀ c, iterateFrobenius K p r₁ c = iterateFrobenius K p r₃ c)
    (g : GL (Fin n) K) : CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ (model 0 1 0 0) g :=
  coefEq_congr (fun a i j l => model_swap12 1 0 0 0 a i j l)
    (coefEq_FA (r₁ := r₂) (r₂ := r₁) (d₁ := d₂) (d₂ := d₁) h02 h13 g).swap12

theorem coefEq_FC (h03 : d₀ = d₃ ∧ ∀ c, iterateFrobenius K p r₀ c = iterateFrobenius K p r₃ c)
    (h21 : d₂ ≠ d₁ ∧ ∀ c, iterateFrobenius K p r₂ c = iterateFrobenius K p r₁ c)
    (g : GL (Fin n) K) : CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ (model 0 0 1 0) g :=
  coefEq_congr (fun a i j l => model_swap13 1 0 0 0 a i j l)
    (coefEq_FA (r₁ := r₃) (r₃ := r₁) (d₁ := d₃) (d₃ := d₁) h03 h21 g).swap13

/-! ## The diagonal term vanishes -/

/-- **No diagonal term**: `δ' Σ_a e_a ⊗ e_a ⊗ e_a` satisfies the transvection equations only for
`δ' = 0`. -/
theorem delta_zero {δ : K} {x y : Fin n} (hxy : x ≠ y)
    (hT : CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ (model 0 0 0 δ) (tGL hxy 1)) : δ = 0 := by
  have e1 := hT y x x x
  have e2 := hT x y y y
  have e3 := hT y x y y
  have e4 := hT x y x x
  clear hT
  cases d₀ <;> cases d₁ <;> cases d₂ <;> cases d₃ <;>
  simp only [tw_tGL, Bool.false_eq_true, ↓reduceIte, sum_transvection_row,
    sum_transvection_col] at e1 e2 e3 e4 <;>
  simp [model, hxy, Ne.symm hxy] at e1 e2 e3 e4 <;>
  first | exact e1 | exact e2 | exact e4 | exact e3.symm

end GroupIso.W5HomRange
