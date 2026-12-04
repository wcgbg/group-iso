import GroupIso.Classical.W5HomRange.OCoef

/-!
# Pairing conditions and the diagonal term, orthogonal case

Helpers for the orthogonal case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`.

For coordinates of the closed form `model α β γ δ'` on the orthonormal block `R`:

* `o_alpha_cond` (`o_beta_cond`, `o_gamma_cond`): if `α ≠ 0`, the source and position `1` carry
  the same Frobenius twist, and so do positions `2, 3`. Read off from the reflections in
  `e_x + c e_y` at `(x; x, z, z)`, `(z; z, x, x)` and `(z; z, x, y)`; the twists agree on all
  squares `c²`, hence everywhere (`ringHom_eq_of_sq`: `x = ((x+1)/2)² - ((x-1)/2)²`).
* `o_delta_zero`: the diagonal term `δ' Σ_a e_a^{⊗3}` satisfies the equation of the reflection in
  `e_x + e_y + e_s + e_t` (entries `±1/2`) only for `δ' = 0`.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical

section Alg

variable {K : Type} [Field K]

/-- Ring endomorphisms agreeing on squares agree (characteristic not two). -/
theorem ringHom_eq_of_sq (h2 : (2 : K) ≠ 0) (f g : K →+* K) (h : ∀ c, f (c * c) = g (c * c))
    (x : K) : f x = g x := by
  have hx : x = (x + 1) / 2 * ((x + 1) / 2) - (x - 1) / 2 * ((x - 1) / 2) := by
    field_simp; ring
  rw [hx, map_sub, map_sub, h, h]

/-- From `f(1 - k) = g(1 - k)` for `k = 2/(1 + c²)`: agreement on squares. -/
theorem sq_of_k (h2 : (2 : K) ≠ 0) (f g : K →+* K)
    (h : ∀ c : K, 1 + c * c ≠ 0 → f (2 / (1 + c * c)) = g (2 / (1 + c * c))) (c : K) :
    f (c * c) = g (c * c) := by
  by_cases hc : 1 + c * c = 0
  · have : c * c = -1 := by linear_combination hc
    rw [this, map_neg, map_neg, map_one, map_one]
  · have e := h c hc
    rw [map_div₀, map_div₀, map_ofNat, map_ofNat] at e
    have hf : f (1 + c * c) ≠ 0 := (map_ne_zero f).2 hc
    have hg : g (1 + c * c) ≠ 0 := (map_ne_zero g).2 hc
    have : f (1 + c * c) = g (1 + c * c) := by
      rw [div_eq_div_iff hf hg] at e
      exact (mul_left_cancel₀ h2 e).symm
    rw [map_add, map_add, map_one, map_one] at this
    linear_combination this

end Alg

section Two

variable {K : Type} [Field K] {n : ℕ}

theorem Qw_two (w' : Fin n → K) {x y : Fin n} (hxy : x ≠ y) (hx : w' x = 1) (hy : w' y = 1)
    (a b : K) : Qw w' (Pi.single x a + Pi.single y b) = a * a + b * b := by
  simp only [Qw, Pi.add_apply, Pi.single_apply]
  rw [Finset.sum_eq_add x y hxy (fun c _ hc => by simp [hc.1, hc.2]) (by simp) (by simp)]
  simp [hxy, Ne.symm hxy, hx, hy]

theorem sum_two (v : Fin n → K) {x y : Fin n} (hxy : x ≠ y) (a b : K) (g : Fin n → K) :
    ∑ i', v i' * (Pi.single x a + Pi.single y b : Fin n → K) i' * g i' =
      v x * a * g x + v y * b * g y := by
  simp only [Pi.add_apply, Pi.single_apply]
  rw [Finset.sum_eq_add x y hxy (fun c _ hc => by simp [hc.1, hc.2]) (by simp) (by simp)]
  simp [hxy, Ne.symm hxy]

theorem sum_reflM_two_row (w' : Fin n → K) {x y : Fin n} (hxy : x ≠ y) (hx : w' x = 1)
    (hy : w' y = 1) (a b : K) (g : Fin n → K) (i : Fin n) :
    ∑ i', reflM w' (Pi.single x a + Pi.single y b) i i' * g i' =
      g i - 2 / (a * a + b * b) * (Pi.single x a + Pi.single y b : Fin n → K) i *
        (a * g x + b * g y) := by
  rw [sum_reflM_row, Qw_two w' hxy hx hy, sum_two w' hxy, hx, hy, one_mul, one_mul]

theorem sum_reflM_two_col (w' : Fin n → K) {x y : Fin n} (hxy : x ≠ y) (hx : w' x = 1)
    (hy : w' y = 1) (a b : K) (g : Fin n → K) (i : Fin n) :
    ∑ i', reflM w' (Pi.single x a + Pi.single y b) i' i * g i' =
      g i - 2 / (a * a + b * b) * (w' i * (Pi.single x a + Pi.single y b : Fin n → K) i) *
        (a * g x + b * g y) := by
  rw [sum_reflM_col, Qw_two w' hxy hx hy]
  congr 2
  simpa using sum_two (fun _ => (1 : K)) hxy a b g

end Two

section Cond

variable {K : Type} [Field K] {n : ℕ} {w : Fin n → K} {R : Finset (Fin n)}
  {f₀ f₁ f₂ f₃ : K →+* K} {F : Fin n → Fin n → Fin n → Fin n → K}

theorem exists_fresh_tuple (R : Finset (Fin n)) (T : Finset (Fin n)) (hT : T.card ≤ 6)
    (hR : 8 ≤ R.card) : ∃ p q, p ∈ R ∧ q ∈ R ∧ p ≠ q ∧ p ∉ T ∧ q ∉ T :=
  exists_fresh2 R T (by omega)

/-- The equation of the reflection in `e_x + c e_y` (`x, y ∈ R`) at a tuple avoiding fresh indices,
in evaluated form. -/
theorem RE_two (hE : OrthEqs w R f₀ f₁ f₂ f₃ F) (hw : ∀ i ∈ R, w i = 1) (hR : 8 ≤ R.card)
    {x y : Fin n} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) (c : K) (hc : 1 + c * c ≠ 0)
    (a i j l : Fin n) :
    ∑ a', reflM (fun k => f₀ (w k)) (Pi.single x 1 + Pi.single y (f₀ c)) a' a * F a' i j l =
      ∑ i', reflM (fun k => f₁ (w k)) (Pi.single x 1 + Pi.single y (f₁ c)) i i' *
        ∑ j', reflM (fun k => f₂ (w k)) (Pi.single x 1 + Pi.single y (f₂ c)) j j' *
          ∑ l', reflM (fun k => f₃ (w k)) (Pi.single x 1 + Pi.single y (f₃ c)) l l' *
            F a i' j' l' := by
  classical
  obtain ⟨p, q, hp, hq, hpq, hpT, hqT⟩ := exists_fresh_tuple R {a, i, j, l, x, y} (by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_le_five (a := i) (b := j) (c := l) (d := x) (e := y)
    omega) hR
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpT hqT
  have hu : Qw w (Pi.single x (1 : K) + Pi.single y c) ≠ 0 := by
    rw [Qw_two w hxy (hw x hx) (hw y hy)]; simpa using hc
  have e := hE _ p q hu hp hq hpq
    (by simp [Ne.symm hpT.2.2.2.2.1, Ne.symm hpT.2.2.2.2.2])
    (by simp [Ne.symm hqT.2.2.2.2.1, Ne.symm hqT.2.2.2.2.2]) a i j l
    (Ne.symm hpT.1) (Ne.symm hqT.1) (Ne.symm hpT.2.1) (Ne.symm hqT.2.1) (Ne.symm hpT.2.2.1)
    (Ne.symm hqT.2.2.1) (Ne.symm hpT.2.2.2.1) (Ne.symm hqT.2.2.2.1)
  unfold RE CoefAt at e
  simpa only [comp_single2, map_one] using e

/-- **The twists of a nonzero `α`-term, orthogonal case.** -/
theorem o_alpha_cond (hE : OrthEqs w R f₀ f₁ f₂ f₃ F) (hw : ∀ i ∈ R, w i = 1)
    (hR : 8 ≤ R.card) (h2 : (2 : K) ≠ 0) {α β γ δ : K}
    (hF : ∀ a ∈ R, ∀ i ∈ R, ∀ j ∈ R, ∀ l ∈ R, F a i j l = model α β γ δ a i j l)
    {x y z : Fin n} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hα : α ≠ 0) :
    (∀ c, f₀ c = f₁ c) ∧ ∀ c, f₂ c = f₃ c := by
  have hw' : ∀ (f : K →+* K) (k : Fin n), k ∈ R → f (w k) = 1 := fun f k hk => by
    rw [hw k hk, map_one]
  have hmod : ∀ a i j l, a ∈ R → i ∈ R → j ∈ R → l ∈ R → F a i j l = model α β γ δ a i j l :=
    fun a i j l ha hi hj hl => hF a ha i hi j hj l hl
  constructor
  · refine ringHom_eq_of_sq h2 f₀ f₁ (sq_of_k h2 f₀ f₁ fun c hc => ?_)
    have e := RE_two hE hw hR hx hy hxy c hc x x z z
    simp only [sum_reflM_two_row (fun k => f₁ (w k)) hxy (hw' f₁ x hx) (hw' f₁ y hy),
      sum_reflM_two_row (fun k => f₂ (w k)) hxy (hw' f₂ x hx) (hw' f₂ y hy),
      sum_reflM_two_row (fun k => f₃ (w k)) hxy (hw' f₃ x hx) (hw' f₃ y hy)] at e
    rw [sum_reflM_two_col (fun k => f₀ (w k)) hxy (hw' f₀ x hx) (hw' f₀ y hy)] at e
    simp only [hmod _ _ _ _ hx hx hz hz, hmod _ _ _ _ hy hx hz hz, hmod _ _ _ _ hx hy hz hz,
      model, Pi.add_apply, Pi.single_apply, hw' f₀ x hx, hxy, hxz, hyz, Ne.symm hxy,
      Ne.symm hxz, Ne.symm hyz] at e
    simp at e
    rw [map_div₀, map_div₀, map_ofNat, map_ofNat, map_add, map_add, map_one, map_one, map_mul,
      map_mul]
    exact e.resolve_right hα
  · refine ringHom_eq_of_sq h2 f₂ f₃ (fun c => ?_)
    by_cases hc : 1 + c * c = 0
    · have : c * c = -1 := by linear_combination hc
      rw [this, map_neg, map_neg, map_one, map_one]
    by_cases hc0 : c = 0
    · subst hc0; simp
    by_cases hc1 : c * c = 1
    · rw [hc1, map_one, map_one]
    have e1 := RE_two hE hw hR hx hy hxy c hc z z x x
    have e2 := RE_two hE hw hR hx hy hxy c hc z z x y
    simp only [sum_reflM_two_row (fun k => f₁ (w k)) hxy (hw' f₁ x hx) (hw' f₁ y hy),
      sum_reflM_two_row (fun k => f₂ (w k)) hxy (hw' f₂ x hx) (hw' f₂ y hy),
      sum_reflM_two_row (fun k => f₃ (w k)) hxy (hw' f₃ x hx) (hw' f₃ y hy)] at e1 e2
    rw [sum_reflM_two_col (fun k => f₀ (w k)) hxy (hw' f₀ x hx) (hw' f₀ y hy)] at e1 e2
    simp only [hmod _ _ _ _ hz hz hx hx, hmod _ _ _ _ hz hz hx hy, hmod _ _ _ _ hz hz hy hx,
      hmod _ _ _ _ hz hz hy hy, model, Pi.add_apply, Pi.single_apply, hxy, hxz, hyz,
      Ne.symm hxy, Ne.symm hxz, Ne.symm hyz] at e1 e2
    simp at e1 e2
    have hq2 : 1 + f₂ c * f₂ c ≠ 0 := by
      have := (map_ne_zero f₂).2 hc; rwa [map_add, map_one, map_mul] at this
    have hq3 : 1 + f₃ c * f₃ c ≠ 0 := by
      have := (map_ne_zero f₃).2 hc; rwa [map_add, map_one, map_mul] at this
    rw [map_mul, map_mul]
    set c2 := f₂ c
    set c3 := f₃ c
    set k2 := 2 / (1 + c2 * c2) with hk2def
    set k3 := 2 / (1 + c3 * c3) with hk3def
    have hk2 : k2 * (1 + c2 * c2) = 2 := div_mul_cancel₀ _ hq2
    have hk3 : k3 * (1 + c3 * c3) = 2 := div_mul_cancel₀ _ hq3
    have hk0 : k2 ≠ 0 := div_ne_zero h2 hq2
    clear_value k2 k3 c2 c3
    have E1 : (1 - k2) * (1 - k3) + (k2 * c2) * (k3 * c3) = 1 := by
      have : ((1 - k2) * (1 - k3) + (k2 * c2) * (k3 * c3) - 1) * α = 0 := by
        linear_combination -e1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hα)
    have E2 : (k2 * c2) * (1 - k3) - (k3 * c3) * (1 - k2) = 0 := by
      have : ((k2 * c2) * (1 - k3) - (k3 * c3) * (1 - k2)) * α = 0 := by
        linear_combination -e2 - (α * k2 * c2) * hk3
      exact (mul_eq_zero.1 this).resolve_right hα
    have H1 : (1 - k2) * (1 - k2) + (k2 * c2) * (k2 * c2) = 1 := by
      linear_combination k2 * hk2
    have hkk : 1 - k3 = 1 - k2 := by
      linear_combination (-(1 - k3)) * H1 + (1 - k2) * E1 + (k2 * c2) * E2
    have hk : k2 = k3 := by linear_combination hkk
    have : k2 * (c2 * c2 - c3 * c3) = 0 := by linear_combination hk2 - hk3 - (1 + c3 * c3) * hk
    linear_combination (mul_eq_zero.1 this).resolve_left hk0

end Cond

section Swap

variable {K : Type} [Field K] {n : ℕ} {N₀ N₁ N₂ N₃ : Matrix (Fin n) (Fin n) K}
  {F : Fin n → Fin n → Fin n → Fin n → K}

theorem coefAt_swap12 {a i j l : Fin n} (h : CoefAt N₀ N₁ N₂ N₃ F a j i l) :
    CoefAt N₀ N₂ N₁ N₃ (fun a i j l => F a j i l) a i j l := by
  unfold CoefAt at *
  simp only
  rw [h]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem coefAt_swap13 {a i j l : Fin n} (h : CoefAt N₀ N₁ N₂ N₃ F a l j i) :
    CoefAt N₀ N₃ N₂ N₁ (fun a i j l => F a l j i) a i j l := by
  unfold CoefAt at *
  simp only
  rw [h]
  simp only [Finset.mul_sum]
  conv_lhs => rw [sum3_rev]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

variable {w : Fin n → K} {R : Finset (Fin n)} {f₀ f₁ f₂ f₃ : K →+* K}

theorem OrthEqs.swap12 (hE : OrthEqs w R f₀ f₁ f₂ f₃ F) :
    OrthEqs w R f₀ f₂ f₁ f₃ (fun a i j l => F a j i l) :=
  fun u p q hu hp hq hpq hup huq a i j l ha ha' hi hi' hj hj' hl hl' =>
    coefAt_swap12 (hE u p q hu hp hq hpq hup huq a j i l ha ha' hj hj' hi hi' hl hl')

theorem OrthEqs.swap13 (hE : OrthEqs w R f₀ f₁ f₂ f₃ F) :
    OrthEqs w R f₀ f₃ f₂ f₁ (fun a i j l => F a l j i) :=
  fun u p q hu hp hq hpq hup huq a i j l ha ha' hi hi' hj hj' hl hl' =>
    coefAt_swap13 (hE u p q hu hp hq hpq hup huq a l j i ha ha' hl hl' hj hj' hi hi')

/-- **The twists of a nonzero `β`-term, orthogonal case.** -/
theorem o_beta_cond (hE : OrthEqs w R f₀ f₁ f₂ f₃ F) (hw : ∀ i ∈ R, w i = 1)
    (hR : 8 ≤ R.card) (h2 : (2 : K) ≠ 0) {α β γ δ : K}
    (hF : ∀ a ∈ R, ∀ i ∈ R, ∀ j ∈ R, ∀ l ∈ R, F a i j l = model α β γ δ a i j l)
    {x y z : Fin n} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hβ : β ≠ 0) :
    (∀ c, f₀ c = f₂ c) ∧ ∀ c, f₁ c = f₃ c :=
  o_alpha_cond (F := fun a i j l => F a j i l) (α := β) (β := α) (γ := γ) (δ := δ) hE.swap12 hw
    hR h2 (fun a ha i hi j hj l hl => by rw [hF a ha j hj i hi l hl, model_swap12]) hx hy hz
    hxy hxz hyz hβ

/-- **The twists of a nonzero `γ`-term, orthogonal case.** -/
theorem o_gamma_cond (hE : OrthEqs w R f₀ f₁ f₂ f₃ F) (hw : ∀ i ∈ R, w i = 1)
    (hR : 8 ≤ R.card) (h2 : (2 : K) ≠ 0) {α β γ δ : K}
    (hF : ∀ a ∈ R, ∀ i ∈ R, ∀ j ∈ R, ∀ l ∈ R, F a i j l = model α β γ δ a i j l)
    {x y z : Fin n} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hγ : γ ≠ 0) :
    (∀ c, f₀ c = f₃ c) ∧ ∀ c, f₂ c = f₁ c :=
  o_alpha_cond (F := fun a i j l => F a l j i) (α := γ) (β := β) (γ := α) (δ := δ) hE.swap13 hw
    hR h2 (fun a ha i hi j hj l hl => by rw [hF a ha l hl j hj i hi, model_swap13]) hx hy hz
    hxy hxz hyz hγ

end Swap

section Delta

variable {K : Type} [Field K] {n : ℕ} {w : Fin n → K} {R : Finset (Fin n)}
  {f₀ f₁ f₂ f₃ : K →+* K} {G : Fin n → Fin n → Fin n → Fin n → K}

/-- The vector `e_x + e_y + e_s + e_t`. -/
def u4 (x y s t : Fin n) : Fin n → K :=
  Pi.single x 1 + Pi.single y 1 + Pi.single s 1 + Pi.single t 1

theorem u4_apply (x y s t i : Fin n) :
    (u4 x y s t : Fin n → K) i = (if i = x then 1 else 0) + (if i = y then 1 else 0) +
      (if i = s then 1 else 0) + (if i = t then 1 else 0) := by
  simp [u4, Pi.single_apply]

theorem sum_u4 (v g : Fin n → K) (x y s t : Fin n) :
    ∑ i', v i' * (u4 x y s t : Fin n → K) i' * g i' =
      v x * g x + v y * g y + v s * g s + v t * g t := by
  simp only [u4_apply, mul_add, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem comp_u4 (f : K →+* K) (x y s t : Fin n) :
    (fun k => f ((u4 x y s t : Fin n → K) k)) = u4 x y s t := by
  ext k; simp only [u4_apply]; split_ifs <;> simp

/-- **No diagonal term, orthogonal case.** -/
theorem o_delta_zero (hE : OrthEqs w R f₀ f₁ f₂ f₃ G) (hw : ∀ i ∈ R, w i = 1)
    (hR : 10 ≤ R.card) (h2 : (2 : K) ≠ 0) {δ : K}
    (hG : ∀ a ∈ R, ∀ i ∈ R, ∀ j ∈ R, ∀ l ∈ R,
      G a i j l = if i = a ∧ j = a ∧ l = a then δ else 0)
    {x y s t : Fin n} (hx : x ∈ R) (hy : y ∈ R) (hs : s ∈ R) (ht : t ∈ R) (hxy : x ≠ y)
    (hxs : x ≠ s) (hxt : x ≠ t) (hys : y ≠ s) (hyt : y ≠ t) (hst : s ≠ t) : δ = 0 := by
  classical
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  obtain ⟨p, q, hp, hq, hpq, hpT, hqT⟩ := exists_fresh2 R {x, y, s, t} (by
    have := Finset.card_le_four (a := x) (b := y) (c := s) (d := t)
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpT hqT
  have hQ : ∀ f : K →+* K, Qw (fun k => f (w k)) (u4 x y s t) = 4 := by
    intro f
    have := sum_u4 (fun k => f (w k)) (u4 x y s t) x y s t
    rw [Qw, show (∑ i, f (w i) * ((u4 x y s t : Fin n → K) i * (u4 x y s t : Fin n → K) i)) =
      ∑ i, f (w i) * (u4 x y s t : Fin n → K) i * (u4 x y s t : Fin n → K) i from
      Finset.sum_congr rfl fun i _ => by ring, this]
    simp only [u4_apply, hxy, hxs, hxt, hys, hyt, hst, Ne.symm hxy, Ne.symm hxs, Ne.symm hxt,
      Ne.symm hys, Ne.symm hyt, Ne.symm hst, ↓reduceIte, add_zero, zero_add,
      hw x hx, hw y hy, hw s hs, hw t ht, map_one]
    norm_num
  have hu : Qw w (u4 x y s t : Fin n → K) ≠ 0 := by
    have := hQ (RingHom.id K); simpa using this ▸ h4
  have e := hE _ p q hu hp hq hpq
    (by simp [u4_apply, hpT.1, hpT.2.1, hpT.2.2.1, hpT.2.2.2])
    (by simp [u4_apply, hqT.1, hqT.2.1, hqT.2.2.1, hqT.2.2.2])
    x x x y (Ne.symm hpT.1) (Ne.symm hqT.1) (Ne.symm hpT.1) (Ne.symm hqT.1) (Ne.symm hpT.1)
    (Ne.symm hqT.1) (Ne.symm hpT.2.1) (Ne.symm hqT.2.1)
  unfold RE CoefAt at e
  simp only [comp_u4, sum_reflM_row, sum_reflM_col, hQ, sum_u4] at e
  have hc : ∀ g : Fin n → K, ∑ a', (u4 x y s t : Fin n → K) a' * g a' = g x + g y + g s + g t :=
    fun g => by simpa using sum_u4 (fun _ => (1 : K)) g x y s t
  simp only [hc] at e
  simp only [u4_apply] at e
  simp [hG, hx, hy, hs, ht, hw x hx, hw y hy, hw s hs, hw t ht, hxy, hxs, hxt, hys, hyt,
    Ne.symm hxy, Ne.symm hxs, Ne.symm hxt] at e
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  field_simp at e
  have : δ * 8 = 0 := by linear_combination e
  exact (mul_eq_zero.1 this).resolve_right h8

end Delta

end GroupIso.W5HomRange
