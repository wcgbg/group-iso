import GroupIso.Classical.W4SqR.CompDisj
import GroupIso.Cited.Structural.SteinbergLectures

/-!
# Levi blocks of a tensor square

Helpers (wave 4, key `SqR`) for `GroupIso.Classical.sp_square_commutant_le_of_cited`,
`GroupIso.Classical.su_square_contains_sl` and `GroupIso.Classical.leviGrade_compDisjoint`
(`family:sp-square`, `family:su-square`, `family:orthogonal-density`). A Levi subgroup acting on `V = K^n` preserves a
decomposition of `V` into blocks with coordinate matrices `Q_i : K^{a_i} → V` (left inverses
`P_i`); the blocks `Q_i X Q_jᵀ` of `T = Mat(n, K)` (with `X ↦ g X gᵀ`) are images of the
two-sided modules `X ↦ R_i(h) X R_j(h)ᵀ`.

* `biMap P R : X ↦ P X Rᵀ` for rectangular matrices; `rectRep R₁ R₂` the two-sided module.
* `block_compDisjoint`: composition-disjointness of two-sided modules for a group `H` acting
  through `ψ : H → D` transfers to the corresponding blocks of `T`.
* `compDisjoint_left_mul`, `compDisjoint_right_mul`: separation of a block on which one element
  acts by left (right) multiplication with a matrix that has no nonzero fixed vector on the
  relevant columns, from a block on which it acts trivially (for `compDisjoint_of_coprime_aeval`).
* `rectRep_multiplicity`: `E^{⊕k}` and `F^{⊕k'}` are composition-disjoint when `E` and `F` are.
* `rectRep_transpose`: `F ⊗ E ≅ E ⊗ F`.

All proved.
-/

namespace GroupIso.W4SqR

open GroupIso.Classical Matrix Polynomial

section Blocks

variable {K : Type*} [Field K]

/-- `X ↦ P X Rᵀ`, for rectangular matrices. -/
def biMap {a b c d : ℕ} (P : Matrix (Fin a) (Fin b) K) (R : Matrix (Fin c) (Fin d) K) :
    Matrix (Fin b) (Fin d) K →ₗ[K] Matrix (Fin a) (Fin c) K where
  toFun X := P * X * Rᵀ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

@[simp] theorem biMap_apply {a b c d : ℕ} (P : Matrix (Fin a) (Fin b) K)
    (R : Matrix (Fin c) (Fin d) K) (X : Matrix (Fin b) (Fin d) K) : biMap P R X = P * X * Rᵀ :=
  rfl

theorem biMap_mul {a b c d e f : ℕ} (P : Matrix (Fin a) (Fin b) K) (R : Matrix (Fin c) (Fin d) K)
    (P' : Matrix (Fin b) (Fin e) K) (R' : Matrix (Fin d) (Fin f) K) :
    biMap P R ∘ₗ biMap P' R' = biMap (P * P') (R * R') :=
  LinearMap.ext fun X => by simp [Matrix.mul_assoc, Matrix.transpose_mul]

theorem biMap_injective {n a b : ℕ} {Q₁ : Matrix (Fin n) (Fin a) K} {P₁ : Matrix (Fin a) (Fin n) K}
    {Q₂ : Matrix (Fin n) (Fin b) K} {P₂ : Matrix (Fin b) (Fin n) K} (h₁ : P₁ * Q₁ = 1)
    (h₂ : P₂ * Q₂ = 1) : Function.Injective (biMap Q₁ Q₂) := by
  intro X Y hXY
  have := congrArg (biMap P₁ P₂) hXY
  simp only [biMap_apply] at this
  have e : ∀ Z : Matrix (Fin a) (Fin b) K, P₁ * (Q₁ * Z * Q₂ᵀ) * P₂ᵀ = Z := fun Z => by
    rw [show P₁ * (Q₁ * Z * Q₂ᵀ) * P₂ᵀ = (P₁ * Q₁) * Z * (P₂ * Q₂)ᵀ by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc], h₁, h₂]
    simp
  rw [e, e] at this
  exact this

theorem range_biMap_proj {n a b : ℕ} {Q₁ : Matrix (Fin n) (Fin a) K}
    {P₁ : Matrix (Fin a) (Fin n) K} {Q₂ : Matrix (Fin n) (Fin b) K}
    {P₂ : Matrix (Fin b) (Fin n) K} (h₁ : P₁ * Q₁ = 1) (h₂ : P₂ * Q₂ = 1) :
    LinearMap.range (biMap (Q₁ * P₁) (Q₂ * P₂)) =
      (⊤ : Submodule K (Matrix (Fin a) (Fin b) K)).map (biMap Q₁ Q₂) := by
  ext X
  simp only [LinearMap.mem_range, Submodule.map_top]
  constructor
  · rintro ⟨Y, rfl⟩
    exact ⟨P₁ * Y * P₂ᵀ, by simp [Matrix.mul_assoc, Matrix.transpose_mul]⟩
  · rintro ⟨Y, rfl⟩
    refine ⟨Q₁ * Y * Q₂ᵀ, ?_⟩
    simp only [biMap_apply]
    rw [show Q₁ * P₁ * (Q₁ * Y * Q₂ᵀ) * (Q₂ * P₂)ᵀ = Q₁ * (P₁ * Q₁) * Y * (P₂ * Q₂)ᵀ * Q₂ᵀ by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc], h₁, h₂]
    simp

variable {H D : Type*} [Group H] [Group D]

/-- The two-sided module `X ↦ R₁(h) X R₂(h)ᵀ` on rectangular matrices. -/
noncomputable def rectRep {a b : ℕ} (R₁ : H →* GL (Fin a) K) (R₂ : H →* GL (Fin b) K) :
    Representation K H (Matrix (Fin a) (Fin b) K) where
  toFun h :=
    { toFun := fun X => ((R₁ h : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * X *
        ((R₂ h : GL (Fin b) K) : Matrix (Fin b) (Fin b) K)ᵀ
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  map_one' := by ext X : 1; simp
  map_mul' g h := by ext X : 1; simp [Matrix.mul_assoc, Matrix.transpose_mul]

@[simp] theorem rectRep_apply {a b : ℕ} (R₁ : H →* GL (Fin a) K) (R₂ : H →* GL (Fin b) K) (h : H)
    (X : Matrix (Fin a) (Fin b) K) :
    rectRep R₁ R₂ h X = ((R₁ h : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * X *
      ((R₂ h : GL (Fin b) K) : Matrix (Fin b) (Fin b) K)ᵀ := rfl

theorem matPairRep_eq_rectRep {a : ℕ} (R₁ R₂ : H →* GL (Fin a) K) :
    Cited.matPairRep R₁ R₂ = rectRep R₁ R₂ := rfl

/-- The block map `X ↦ Q X Q'ᵀ` is equivariant from the two-sided module `rectRep R R'` to `T`. -/
theorem biMap_equivariant {n e f : ℕ} (ρ : Representation K D (Matrix (Fin n) (Fin n) K))
    (M : D → Matrix (Fin n) (Fin n) K) (hρ : ∀ g X, ρ g X = M g * X * (M g)ᵀ) (ψ : H →* D)
    {Q : Matrix (Fin n) (Fin e) K} {Q' : Matrix (Fin n) (Fin f) K}
    {R : H →* GL (Fin e) K} {R' : H →* GL (Fin f) K}
    (hR : ∀ h, M (ψ h) * Q = Q * (R h : Matrix (Fin e) (Fin e) K))
    (hR' : ∀ h, M (ψ h) * Q' = Q' * (R' h : Matrix (Fin f) (Fin f) K)) :
    ∀ h X, biMap Q Q' (rectRep R R' h X) = (ρ.comp ψ) h (biMap Q Q' X) := by
  intro h X
  simp only [biMap_apply, rectRep_apply, MonoidHom.comp_apply, hρ]
  rw [show M (ψ h) * (Q * X * Q'ᵀ) * (M (ψ h))ᵀ = (M (ψ h) * Q) * X * (M (ψ h) * Q')ᵀ by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc], hR h, hR' h]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Blocks of `T`.** Composition-disjointness of two two-sided modules for `H` transfers to the
corresponding blocks `Q₁ X Q₂ᵀ`, `Q₃ X Q₄ᵀ` of `T = Mat(n, K)` for a group `D` acting by
`X ↦ M(g) X M(g)ᵀ`, when `H` acts through `ψ` with `M(ψ h) Q_i = Q_i R_i(h)`. -/
theorem block_compDisjoint {n a b c d : ℕ} (ρ : Representation K D (Matrix (Fin n) (Fin n) K))
    (M : D → Matrix (Fin n) (Fin n) K) (hρ : ∀ g X, ρ g X = M g * X * (M g)ᵀ) (ψ : H →* D)
    {Q₁ : Matrix (Fin n) (Fin a) K} {P₁ : Matrix (Fin a) (Fin n) K}
    {Q₂ : Matrix (Fin n) (Fin b) K} {P₂ : Matrix (Fin b) (Fin n) K}
    {Q₃ : Matrix (Fin n) (Fin c) K} {P₃ : Matrix (Fin c) (Fin n) K}
    {Q₄ : Matrix (Fin n) (Fin d) K} {P₄ : Matrix (Fin d) (Fin n) K}
    (h₁ : P₁ * Q₁ = 1) (h₂ : P₂ * Q₂ = 1) (h₃ : P₃ * Q₃ = 1) (h₄ : P₄ * Q₄ = 1)
    (R₁ : H →* GL (Fin a) K) (R₂ : H →* GL (Fin b) K) (R₃ : H →* GL (Fin c) K)
    (R₄ : H →* GL (Fin d) K)
    (hR₁ : ∀ h, M (ψ h) * Q₁ = Q₁ * (R₁ h : Matrix (Fin a) (Fin a) K))
    (hR₂ : ∀ h, M (ψ h) * Q₂ = Q₂ * (R₂ h : Matrix (Fin b) (Fin b) K))
    (hR₃ : ∀ h, M (ψ h) * Q₃ = Q₃ * (R₃ h : Matrix (Fin c) (Fin c) K))
    (hR₄ : ∀ h, M (ψ h) * Q₄ = Q₄ * (R₄ h : Matrix (Fin d) (Fin d) K))
    (hd : CompDisjoint (rectRep R₁ R₂) ⊤ (rectRep R₃ R₄) ⊤) :
    CompDisjoint ρ (LinearMap.range (biMap (Q₁ * P₁) (Q₂ * P₂)))
      ρ (LinearMap.range (biMap (Q₃ * P₃) (Q₄ * P₄))) := by
  refine compDisjoint_of_comp ψ ?_
  rw [range_biMap_proj h₁ h₂, range_biMap_proj h₃ h₄]
  exact compDisjoint_map_left _ (biMap_injective h₁ h₂) (biMap_equivariant ρ M hρ ψ hR₁ hR₂)
    (compDisjoint_map_right _ (biMap_injective h₃ h₄) (biMap_equivariant ρ M hρ ψ hR₃ hR₄) hd)

/-- `F ⊗ E ≅ E ⊗ F` (transpose). -/
theorem rectRep_transpose_right {W : Type*} [AddCommGroup W] [Module K W] {a b : ℕ}
    {ρ : Representation K H W} {U : Submodule K W} (R₁ : H →* GL (Fin a) K)
    (R₂ : H →* GL (Fin b) K) (h : CompDisjoint ρ U (rectRep R₁ R₂) ⊤) :
    CompDisjoint ρ U (rectRep R₂ R₁) ⊤ := by
  have := compDisjoint_map_right (ρ₁ := rectRep R₁ R₂) (ρ := rectRep R₂ R₁)
    (Matrix.transposeLinearEquiv (Fin a) (Fin b) K K).toLinearMap
    (Matrix.transposeLinearEquiv (Fin a) (Fin b) K K).injective
    (fun h X => by simp [Matrix.transpose_mul, Matrix.mul_assoc]) h
  rwa [Submodule.map_top, LinearEquiv.range] at this

theorem rectRep_transpose_left {W : Type*} [AddCommGroup W] [Module K W] {a b : ℕ}
    {ρ : Representation K H W} {U : Submodule K W} (R₁ : H →* GL (Fin a) K)
    (R₂ : H →* GL (Fin b) K) (h : CompDisjoint (rectRep R₁ R₂) ⊤ ρ U) :
    CompDisjoint (rectRep R₂ R₁) ⊤ ρ U :=
  compDisjoint_symm (rectRep_transpose_right R₁ R₂ (compDisjoint_symm h))

/-- The column idempotents of `Mat(c × l)`: each column is a copy of `K^c`. -/
theorem rectRep_cols {c l : ℕ} (R : H →* GL (Fin c) K) :
  ∃ e : Fin l → Module.End K (Matrix (Fin c) (Fin l) K),
      (∀ i j, e i * e j = if i = j then e i else 0) ∧
      (∀ i h X, e i (rectRep R 1 h X) = rectRep R 1 h (e i X)) ∧
      LinearMap.range (∑ i ∈ Finset.univ, e i) = ⊤ ∧
      ∀ i, ∃ ι : (Fin c → K) →ₗ[K] Matrix (Fin c) (Fin l) K, Function.Injective ι ∧
        (∀ h v, ι (matRep R h v) = rectRep R 1 h (ι v)) ∧
        LinearMap.range (e i) = (⊤ : Submodule K (Fin c → K)).map ι := by
  refine ⟨fun i => biMap (1 : Matrix (Fin c) (Fin c) K) (Matrix.single i i (1 : K)), ?_, ?_, ?_,
    ?_⟩
  · intro i j
    refine LinearMap.ext fun X => ?_
    simp only [mul_apply_eq_comp, biMap_apply, Matrix.one_mul, Matrix.transpose_single,
      Matrix.mul_assoc]
    split_ifs with hij
    · subst hij; simp [Matrix.single_mul_single_same]
    · have : Matrix.single j j (1 : K) * Matrix.single i i 1 = 0 := by
        ext p q
        simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : j = p ∧ j = x
        · obtain ⟨rfl, rfl⟩ := h1
          simp [hij]
        · simp [h1]
      rw [this]; simp
  · intro i h X
    simp [Matrix.mul_assoc]
  · rw [eq_top_iff]
    intro X _
    refine ⟨X, ?_⟩
    simp only [LinearMap.sum_apply, biMap_apply, Matrix.one_mul, Matrix.transpose_single]
    rw [← Matrix.mul_sum]
    have : ∑ i : Fin l, Matrix.single i i (1 : K) = 1 := by
      ext p q
      rw [Matrix.sum_apply]
      simp only [Matrix.single_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq
        rw [Finset.sum_eq_single p (fun x _ hx => by simp [hx]) (by simp)]
        simp
      · simp only [hpq, ↓reduceIte]
        exact Finset.sum_eq_zero fun x _ => by
          simp only [ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact absurd rfl hpq
    rw [this, Matrix.mul_one]
  · intro i
    set ι : (Fin c → K) →ₗ[K] Matrix (Fin c) (Fin l) K :=
      { toFun := fun v => Matrix.vecMulVec v (Pi.single i 1)
        map_add' := fun v w => by simp [Matrix.add_vecMulVec]
        map_smul' := fun s v => by simp [Matrix.smul_vecMulVec] }
    refine ⟨ι, fun v w hvw => ?_, fun h v => ?_, ?_⟩
    · funext p
      have := congrFun (congrFun hvw p) i
      simpa [ι, Matrix.vecMulVec_apply] using this
    · simp only [rectRep_apply, MonoidHom.one_apply, Units.val_one, Matrix.transpose_one,
        Matrix.mul_one, matRep_apply]
      ext p q
      simp [ι, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, mul_assoc]
    · ext X
      simp only [LinearMap.mem_range, Submodule.map_top, biMap_apply, Matrix.one_mul,
        Matrix.transpose_single]
      constructor
      · rintro ⟨Y, rfl⟩
        refine ⟨fun p => Y p i, ?_⟩
        ext p q
        simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMulVec_apply, Matrix.mul_apply,
          Matrix.single_apply, Pi.single_apply]
        by_cases hq : q = i
        · subst hq; simp
        · simp [hq, Ne.symm hq]
      · rintro ⟨v, rfl⟩
        refine ⟨ι v, ?_⟩
        ext p q
        simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMulVec_apply, Matrix.mul_apply,
          Matrix.single_apply, Pi.single_apply]
        by_cases hq : q = i
        · subst hq; simp
        · simp [hq, Ne.symm hq]

/-- **Multiplicities.** If `E` and `F` are composition-disjoint, so are `E^{⊕k}` and `F^{⊕k'}`
(as `X ↦ E(h) X` on `Mat(a × k)` and `X ↦ F(h) X` on `Mat(b × k')`). -/
theorem rectRep_multiplicity {a b k k' : ℕ} (E : H →* GL (Fin a) K) (F : H →* GL (Fin b) K)
    (h : CompDisjoint (matRep E) ⊤ (matRep F) ⊤) :
    CompDisjoint (rectRep E (1 : H →* GL (Fin k) K)) ⊤ (rectRep F (1 : H →* GL (Fin k') K)) ⊤ := by
  classical
  obtain ⟨e, he1, he2, he3, he4⟩ := rectRep_cols (l := k) E
  obtain ⟨e', he1', he2', he3', he4'⟩ := rectRep_cols (l := k') F
  rw [← he3, ← he3']
  refine compDisjoint_sum_idem e e' he1 he1' he2 he2' _ _ fun i _ j _ => ?_
  obtain ⟨ι, hι, hιe, hιr⟩ := he4 i
  obtain ⟨ι', hι', hιe', hιr'⟩ := he4' j
  rw [hιr, hιr']
  exact compDisjoint_map_left ι hι hιe (compDisjoint_map_right ι' hι' hιe' h)

/-- `E^{⊕l} = E ⊗ K^l` inherits composition-disjointness from `E`. -/
theorem rectRep_one_left {W : Type*} [AddCommGroup W] [Module K W] {c l : ℕ}
    (R : H →* GL (Fin c) K) {ρ : Representation K H W} {U : Submodule K W}
    (h : CompDisjoint (matRep R) ⊤ ρ U) :
    CompDisjoint (rectRep R (1 : H →* GL (Fin l) K)) ⊤ ρ U := by
  classical
  obtain ⟨e, he1, he2, he3, he4⟩ := rectRep_cols (l := l) R
  rw [← he3]
  refine compDisjoint_sum_idem_left e he1 he2 _ fun i _ => ?_
  obtain ⟨ι, hι, hιe, hιr⟩ := he4 i
  rw [hιr]
  exact compDisjoint_map_left ι hι hιe h

/-- **No trivial factor in the natural module.** If the image of `R` contains every transvection
`1 + u φᵀ` (`φ ⬝ u = 0`) and `m ≥ 2`, then `K^m` (via `R`) is composition-disjoint from every
subspace on which `ρ'` acts trivially. -/
theorem matRep_compDisjoint_trivial {W' : Type*} [AddCommGroup W'] [Module K W'] {m : ℕ}
    (hm : 2 ≤ m) (R : H →* GL (Fin m) K)
    (hR : ∀ u φ : Fin m → K, φ ⬝ᵥ u = 0 →
      ∃ h, ((R h : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 + Matrix.vecMulVec u φ)
    (ρ' : Representation K H W') (U' : Submodule K W') (htriv : ∀ h, ∀ y ∈ U', ρ' h y = y) :
    CompDisjoint (matRep R) ⊤ ρ' U' := by
  intro N P N' P' _ hN' hs hs' ⟨f, hfN, hfP, _, hfe⟩
  have key : ∀ h, ∀ x ∈ N, matRep R h x - x ∈ P := by
    intro h x hx
    refine (hfP _ (N.sub_mem (hs.invN h x hx) hx)).1 ?_
    have := hfe h x hx
    rw [htriv h _ (hN' (hfN x hx))] at this
    rwa [map_sub]
  obtain ⟨x, hxN, hxP⟩ := IsConcreteLE.exists_of_lt hs.le
  have hx0 : x ≠ 0 := fun h0 => hxP (h0 ▸ P.zero_mem)
  have hu : ∀ u, u ∉ K ∙ x → u ∈ P := by
    intro u hux
    have hxu : x ∉ K ∙ u := by
      intro hxu
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hxu
      have hc0 : c ≠ 0 := by rintro rfl; exact hx0 (by rw [← hc, zero_smul])
      apply hux
      refine Submodule.mem_span_singleton.2 ⟨c⁻¹, ?_⟩
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    obtain ⟨φ, hφx, hφu⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxu inferInstance
    have hφu0 : φ u = 0 := by
      have : φ u ∈ (K ∙ u).map φ := ⟨u, Submodule.mem_span_singleton_self u, rfl⟩
      rw [hφu] at this
      exact (Submodule.mem_bot K).1 this
    set φv : Fin m → K := fun i => (φ x)⁻¹ * φ (Pi.single i 1)
    have hφv : ∀ v, φv ⬝ᵥ v = (φ x)⁻¹ * φ v := by
      intro v
      conv_rhs => rw [show v = ∑ i, v i • Pi.single i (1 : K) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, dotProduct, φv]
      exact Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨h, hh⟩ := hR u φv (by rw [hφv, hφu0, mul_zero])
    have := key h x hxN
    rw [matRep_apply, hh, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
      hφv, inv_mul_cancel₀ hφx, op_smul_eq_smul, one_smul, add_sub_cancel_left] at this
    exact this
  have hspan : K ∙ x ≠ ⊤ := by
    intro htop
    have h1 := finrank_span_singleton (K := K) hx0
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨u, -, hu0⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.2 hspan)
  apply hxP
  have h1 : u ∈ P := hu u hu0
  have h2 : x + u ∈ P := hu (x + u) fun hxu => hu0 (by
    have := (K ∙ x).sub_mem hxu (Submodule.mem_span_singleton_self x)
    rwa [add_sub_cancel_left] at this)
  have := P.sub_mem h2 h1
  rwa [add_sub_cancel_right] at this

end Blocks

section Sep

variable {K : Type*} [Field K] {D : Type*} [Group D] {n : ℕ}

theorem aeval_left_mul (ρ : Representation K D (Matrix (Fin n) (Fin n) K)) (z : D)
    (Z : Matrix (Fin n) (Fin n) K) (U : Submodule K (Matrix (Fin n) (Fin n) K))
    (hU : ∀ Y ∈ U, Z * Y ∈ U) (hz : ∀ Y ∈ U, ρ z Y = Z * Y) (p : K[X]) :
    ∀ Y ∈ U, aeval (ρ z) p Y = aeval Z p * Y := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro Y _
    simp only [aeval_C, Module.algebraMap_end_apply]
    rw [← Algebra.smul_def]
  | add p q hp hq => intro Y hY; simp [hp Y hY, hq Y hY, Matrix.add_mul]
  | monomial m a ih =>
    intro Y hY
    have e1 : aeval (ρ z) (C a * X ^ (m + 1)) = aeval (ρ z) (C a * X ^ m) * ρ z := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    have e2 : aeval Z (C a * X ^ (m + 1)) = aeval Z (C a * X ^ m) * Z := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    rw [e1, e2, mul_apply_eq_comp, hz Y hY, ih _ (hU Y hY), Matrix.mul_assoc]

theorem aeval_right_mul (ρ : Representation K D (Matrix (Fin n) (Fin n) K)) (z : D)
    (Z : Matrix (Fin n) (Fin n) K) (U : Submodule K (Matrix (Fin n) (Fin n) K))
    (hU : ∀ Y ∈ U, Y * Zᵀ ∈ U) (hz : ∀ Y ∈ U, ρ z Y = Y * Zᵀ) (p : K[X]) :
    ∀ Y ∈ U, aeval (ρ z) p Y = Y * (aeval Z p)ᵀ := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro Y _
    simp only [aeval_C, Module.algebraMap_end_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_transpose]
    ext i j
    simp [Matrix.mul_diagonal, mul_comm]
  | add p q hp hq => intro Y hY; simp [hp Y hY, hq Y hY, Matrix.mul_add]
  | monomial m a ih =>
    intro Y hY
    have e1 : aeval (ρ z) (C a * X ^ (m + 1)) = aeval (ρ z) (C a * X ^ m) * ρ z := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    have e2 : aeval Z (C a * X ^ (m + 1)) = aeval Z (C a * X ^ m) * Z := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    rw [e1, e2, mul_apply_eq_comp, hz Y hY, ih _ (hU Y hY), Matrix.transpose_mul,
      Matrix.mul_assoc]

/-- A matrix without nonzero fixed vectors on an invariant subspace `S` is killed on `S` by a
polynomial coprime to `X - 1`. -/
theorem exists_coprime_aeval_mat (Z : Matrix (Fin n) (Fin n) K) (S : Submodule K (Fin n → K))
    (hS : ∀ v ∈ S, Z *ᵥ v ∈ S) (hfix : ∀ v ∈ S, Z *ᵥ v = v → v = 0) :
    ∃ P : K[X], IsCoprime P (X - C 1) ∧ ∀ v ∈ S, aeval Z P *ᵥ v = 0 := by
  obtain ⟨P, hP, hPv⟩ := exists_coprime_aeval (Matrix.toLin' Z) (S := S) (fun v hv => hS v hv)
    (fun v hv h => hfix v hv h)
  refine ⟨P, hP, fun v hv => ?_⟩
  have := hPv v hv
  have e : aeval (Matrix.toLin' Z) P = Matrix.toLin' (aeval Z P) := by
    have := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K]
      _).toAlgHom Z P
    exact this
  rw [e, Matrix.toLin'_apply] at this
  exact this

/-- **Separation by left multiplication.** If `z` acts on `U₁` as left multiplication by `Z`,
the columns of `U₁` lie in a `Z`-invariant subspace `S` without nonzero `Z`-fixed vectors, and `z`
acts trivially on `U₂`, then `U₁` and `U₂` are composition-disjoint. -/
theorem compDisjoint_left_mul (ρ : Representation K D (Matrix (Fin n) (Fin n) K)) (z : D)
    (Z : Matrix (Fin n) (Fin n) K) (S : Submodule K (Fin n → K))
    (hS : ∀ v ∈ S, Z *ᵥ v ∈ S) (hfix : ∀ v ∈ S, Z *ᵥ v = v → v = 0)
    (U₁ U₂ : Submodule K (Matrix (Fin n) (Fin n) K)) (hU₁ : ∀ Y ∈ U₁, Z * Y ∈ U₁)
    (hz₁ : ∀ Y ∈ U₁, ρ z Y = Z * Y) (hcol : ∀ Y ∈ U₁, ∀ j, (fun i => Y i j) ∈ S)
    (hz₂ : ∀ Y ∈ U₂, ρ z Y = Y) : CompDisjoint ρ U₁ ρ U₂ := by
  obtain ⟨P, hP, hPv⟩ := exists_coprime_aeval_mat Z S hS hfix
  refine compDisjoint_of_coprime_aeval ρ ρ U₁ U₂ z P (X - C 1) hP (fun Y hY => ?_)
    (fun Y hY => by simp [hz₂ Y hY])
  rw [aeval_left_mul ρ z Z U₁ hU₁ hz₁ P Y hY]
  ext i j
  have := congrFun (hPv _ (hcol Y hY j)) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

/-- **Separation by right multiplication**: as `compDisjoint_left_mul`, with `z` acting on `U₁`
by `Y ↦ Y Zᵀ` and the rows of `U₁` in `S`. -/
theorem compDisjoint_right_mul (ρ : Representation K D (Matrix (Fin n) (Fin n) K)) (z : D)
    (Z : Matrix (Fin n) (Fin n) K) (S : Submodule K (Fin n → K))
    (hS : ∀ v ∈ S, Z *ᵥ v ∈ S) (hfix : ∀ v ∈ S, Z *ᵥ v = v → v = 0)
    (U₁ U₂ : Submodule K (Matrix (Fin n) (Fin n) K)) (hU₁ : ∀ Y ∈ U₁, Y * Zᵀ ∈ U₁)
    (hz₁ : ∀ Y ∈ U₁, ρ z Y = Y * Zᵀ) (hrow : ∀ Y ∈ U₁, ∀ i, (fun j => Y i j) ∈ S)
    (hz₂ : ∀ Y ∈ U₂, ρ z Y = Y) : CompDisjoint ρ U₁ ρ U₂ := by
  obtain ⟨P, hP, hPv⟩ := exists_coprime_aeval_mat Z S hS hfix
  refine compDisjoint_of_coprime_aeval ρ ρ U₁ U₂ z P (X - C 1) hP (fun Y hY => ?_)
    (fun Y hY => by simp [hz₂ Y hY])
  rw [aeval_right_mul ρ z Z U₁ hU₁ hz₁ P Y hY]
  ext i j
  have := congrFun (hPv _ (hrow Y hY i)) j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this

end Sep

section SL

variable {K : Type*} [Field K] {m : ℕ}

theorem twistDualHom_zero_true_coe [CharP K 2] (g : GL (Fin m) K) :
    ((twistDualHom 2 m 0 true g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ := by
  ext i j
  simp [twistDualHom, twistHom, dualHom]

theorem transv_mul {u φ : Fin m → K} (h : φ ⬝ᵥ u = 0) (c d : K) :
    (1 + c • Matrix.vecMulVec u φ) * (1 + d • Matrix.vecMulVec u φ) =
      1 + (c + d) • Matrix.vecMulVec u φ := by
  have h0 : Matrix.vecMulVec u φ * Matrix.vecMulVec u φ = 0 := by
    rw [Matrix.vecMulVec_mul_vecMulVec, h, zero_smul]
    ext i j; simp [Matrix.vecMulVec_apply]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, h0, smul_zero, add_zero, add_smul]
  abel

theorem det_transv {u φ : Fin m → K} (h : φ ⬝ᵥ u = 0) (c : K) :
    (1 + c • Matrix.vecMulVec u φ).det = 1 := by
  rw [← Matrix.vecMulVec_smul, Matrix.vecMulVec_eq (ι := Unit),
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [h]

/-- The transvection `1 + c u φᵀ` (`φ ⬝ u = 0`) as an element of `SL(m, K)`. -/
noncomputable def transvSL {u φ : Fin m → K} (h : φ ⬝ᵥ u = 0) (c : K) : slG K m :=
  ⟨⟨1 + c • Matrix.vecMulVec u φ, 1 + (-c) • Matrix.vecMulVec u φ,
      by rw [transv_mul h, add_neg_cancel, zero_smul, add_zero],
      by rw [transv_mul h, neg_add_cancel, zero_smul, add_zero]⟩, by
    rw [slG, MonoidHom.mem_ker]
    exact Units.ext (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact det_transv h c)⟩

@[simp] theorem transvSL_coe {u φ : Fin m → K} (h : φ ⬝ᵥ u = 0) (c : K) :
    (((transvSL h c : slG K m) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      1 + c • Matrix.vecMulVec u φ := rfl

theorem transvSL_inv_coe {u φ : Fin m → K} (h : φ ⬝ᵥ u = 0) (c : K) :
    ((((transvSL h c : slG K m) : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      1 + (-c) • Matrix.vecMulVec u φ := rfl

/-- The natural module of `SL(m, K)` contains every transvection. -/
theorem sl_transv (u φ : Fin m → K) (h : φ ⬝ᵥ u = 0) :
    ∃ g : slG K m, (((slG K m).subtype g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      1 + Matrix.vecMulVec u φ :=
  ⟨transvSL h 1, by simp⟩

/-- The dual module of `SL(m, K)` contains every transvection. -/
theorem sl_dual_transv [CharP K 2] (u φ : Fin m → K) (h : φ ⬝ᵥ u = 0) :
    ∃ g : slG K m,
      ((((twistDualHom 2 m 0 true).comp (slG K m).subtype) g : GL (Fin m) K) :
        Matrix (Fin m) (Fin m) K) = 1 + Matrix.vecMulVec u φ := by
  have h' : u ⬝ᵥ φ = 0 := by rw [dotProduct_comm]; exact h
  refine ⟨transvSL h' (-1), ?_⟩
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, twistDualHom_zero_true_coe, transvSL_inv_coe,
    neg_neg, one_smul, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_vecMulVec]

end SL

end GroupIso.W4SqR
