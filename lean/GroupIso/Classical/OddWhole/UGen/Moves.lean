import GroupIso.Classical.OddWhole.UGen.Embed
import GroupIso.MatrixGroup.LC.SelNonalt
import Mathlib.Algebra.Algebra.ZMod

/-!
# `family:unitary-coordinate-generators`: the moves on two and three coordinates

Helpers for the proof of `family:unitary-coordinate-generators` (proof of `family:unitary-coordinate-generators`), for a finite field `K` with an involution `σ ≠ 1` and the standard Hermitian form
`h(u, w) = ∑ᵢ σ(uᵢ) wᵢ` (Gram matrix `1`), whose norm on scalars is `N(x) = x σ(x)`.

* `norm_onto` (`family:unitary-coordinate-generators`): every `m ≠ 0` with `σ(m) = m` is a norm `l σ(l)`. It follows from
  `σ x = x^r` and `|K| = r²` (`MatrixGroup.LCSel.involution_eq_of_finite`) and
  `Deg2.R2b.norm_surj`.
* `exists_trace_one`: some `θ` has trace `θ + σ(θ) = 1`.
* `pairMat σ x y l`: for `N(x) + N(y) = N(l) ≠ 0`, the matrix of determinant one that maps
  `(x, y, z)` to `(l, 0, z)`. Its rows, conjugated by `σ`, are the orthonormal basis
  `(x, y, 0)/l`, `(-σy, σx, 0)/σl`, `(0, 0, 1)`: the isometry of `family:unitary-coordinate-generators` on a block of
  two coordinates, written out.
* `tripMat σ x y z θ`: in characteristic two, for `N(x) = N(y) = N(z) = 1` and `θ + σ(θ) = 1`, the
  matrix of determinant one that maps `(l x, l y, l z)` to `(l x y z, 0, 0)`. Its rows, conjugated
  by `σ`, are the orthonormal basis `σ(x y z) (x, y, z)`, `(θ x, y, (θ + 1) z)`,
  `(σθ x, y, (σθ + 1) z)`: the isometry of `family:unitary-coordinate-generators` on a block of three coordinates,
  written out.
* `gens σ n` is the generating set of the statement; `blkSub σ S` is the subgroup of `SU_n` of
  the elements that agree with the identity matrix outside `S × S`.
* `pair_move` and `triple_move` realise the two matrices on three coordinates `a, b, c ∈ S` by
  elements of `⟨gens σ n⟩ ∩ blkSub σ S`.

Everything here is proved and uses no cited axiom.
-/
namespace GroupIso.Classical.P6UGen

open Matrix

/-! ## The norm and the trace -/

section Field

variable {K : Type*} [Field K]

/-- **The norm is onto** (`family:unitary-coordinate-generators`): for a finite field `K` with an involution `σ ≠ 1`,
every `m ≠ 0` with `σ(m) = m` is a norm `l σ(l)`. -/
theorem norm_onto [Fintype K] (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K)
    (hσσ : ∀ x, σ (σ x) = x) {m : K} (hm : m ≠ 0) (hmσ : σ m = m) : ∃ l : K, l * σ l = m := by
  obtain ⟨p, hp⟩ := CharP.exists K
  obtain ⟨-, hpp, -⟩ := FiniteField.card K p
  have : Fact p.Prime := ⟨hpp⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have h2 : σ.trans σ = RingEquiv.refl K := RingEquiv.ext fun x => hσσ x
  obtain ⟨heven, hσr⟩ := GroupIso.MatrixGroup.LCSel.involution_eq_of_finite (p := p) σ hσ h2
  set f := Module.finrank (ZMod p) K
  have hK : Fintype.card K = p ^ f := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hf1 : 1 ≤ f := Module.finrank_pos
  have hr : 2 ≤ p ^ (f / 2) := by
    have h1 : 1 ≤ f / 2 := by obtain ⟨j, hj⟩ := heven; omega
    calc 2 ≤ p := hpp.two_le
      _ = p ^ 1 := (pow_one _).symm
      _ ≤ p ^ (f / 2) := Nat.pow_le_pow_right hpp.pos h1
  have hq : Fintype.card K = p ^ (f / 2) * p ^ (f / 2) := by
    rw [hK, ← pow_add]
    congr 1
    obtain ⟨j, hj⟩ := heven
    omega
  obtain ⟨l, hl⟩ := GroupIso.Deg2.R2b.norm_surj hr hq hm (by rw [← hσr, hmσ])
  exact ⟨l, by rw [hσr, ← pow_succ', hl]⟩

/-- Some `θ` has trace `θ + σ(θ) = 1`, when `σ ≠ 1` is an involution. -/
theorem exists_trace_one (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K) (hσσ : ∀ x, σ (σ x) = x) :
    ∃ θ : K, θ + σ θ = 1 := by
  have hε : ∃ ε : K, ε + σ ε ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ : ∃ c, σ c ≠ c := by
      by_contra h'
      push Not at h'
      exact hσ (RingEquiv.ext h')
    have h2 : (2 : K) = 0 := by have := h 1; rw [map_one] at this; linear_combination this
    apply hc
    linear_combination h c - c * h2
  obtain ⟨ε, hε⟩ := hε
  refine ⟨ε / (ε + σ ε), ?_⟩
  rw [map_div₀, map_add, hσσ, add_comm (σ ε) ε, ← add_div, div_self hε]

end Field

/-! ## The two matrices on three coordinates -/

section Mat

variable {K : Type*} [Field K]

/-- The matrix `(x, y, z) ↦ (l, 0, z)`, of determinant one and `σ`-unitary when
`N(x) + N(y) = N(l) ≠ 0` (`family:unitary-coordinate-generators`): rows `(σx, σy, 0)/σl`, `(-y, x, 0)/l` and
`(0, 0, 1)`. -/
noncomputable def pairMat (σ : K ≃+* K) (x y l : K) : Matrix (Fin 3) (Fin 3) K :=
  !![σ x / σ l, σ y / σ l, 0; -y / l, x / l, 0; 0, 0, 1]

/-- The matrix `(l x, l y, l z) ↦ (l x y z, 0, 0)`, of determinant one and `σ`-unitary in
characteristic two when `N(x) = N(y) = N(z) = 1` and `θ + σ(θ) = 1` (`family:unitary-coordinate-generators`). -/
noncomputable def tripMat (σ : K ≃+* K) (x y z θ : K) : Matrix (Fin 3) (Fin 3) K :=
  !![y * z, x * z, x * y; σ θ * σ x, σ y, (σ θ + 1) * σ z; θ * σ x, σ y, (θ + 1) * σ z]

variable (σ : K ≃+* K)

theorem pairMat_unitary (hσσ : ∀ x, σ (σ x) = x) {x y l : K} (hl0 : l ≠ 0)
    (hl : l * σ l = x * σ x + y * σ y) :
    ((pairMat σ x y l).map σ)ᵀ * pairMat σ x y l = 1 := by
  have hσl : σ l ≠ 0 := (map_ne_zero σ).2 hl0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairMat, Matrix.mul_apply, Fin.sum_univ_three, hσσ, map_div₀, map_neg] <;>
    field_simp <;>
    first | ring1 | linear_combination -hl

theorem pairMat_det {x y l : K} (hl0 : l ≠ 0) (hl : l * σ l = x * σ x + y * σ y) :
    (pairMat σ x y l).det = 1 := by
  have hσl : σ l ≠ 0 := (map_ne_zero σ).2 hl0
  rw [Matrix.det_fin_three]
  simp [pairMat]
  field_simp
  linear_combination -hl

theorem tripMat_unitary (hσσ : ∀ x, σ (σ x) = x) {x y z θ : K} (h2 : (2 : K) = 0)
    (hx : x * σ x = 1) (hy : y * σ y = 1) (hz : z * σ z = 1) (hθ : θ + σ θ = 1) :
    ((tripMat σ x y z θ).map σ)ᵀ * tripMat σ x y z θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tripMat, Matrix.mul_apply, Fin.sum_univ_three, hσσ]
  · linear_combination (z * σ z) * hy + hz + (θ * σ θ * x * σ x) * h2
  · linear_combination (x * σ y) * hz + (x * σ y) * hθ + (x * σ y) * h2
  · linear_combination (x * σ z) * hy + (x * σ z) * hθ + (x * σ z * (θ * σ θ + 1)) * h2
  · linear_combination (y * σ x) * hz + (y * σ x) * hθ + (y * σ x) * h2
  · linear_combination (z * σ z) * hx + hz + (y * σ y) * h2
  · linear_combination (y * σ z) * hx + (y * σ z) * hθ + (2 * y * σ z) * h2
  · linear_combination (z * σ x) * hy + (z * σ x) * hθ + (z * σ x * (θ * σ θ + 1)) * h2
  · linear_combination (z * σ y) * hx + (z * σ y) * hθ + (2 * z * σ y) * h2
  · linear_combination (y * σ y) * hx + hy + ((θ + 1) * (σ θ + 1) * z * σ z) * h2

theorem tripMat_det {x y z θ : K} (h2 : (2 : K) = 0) (hx : x * σ x = 1) (hy : y * σ y = 1)
    (hz : z * σ z = 1) (hθ : θ + σ θ = 1) : (tripMat σ x y z θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [tripMat]
  linear_combination (z * σ z * (θ - σ θ) - (θ - σ θ)) * hy + (2 * (θ - σ θ)) * hz +
    (z * σ z * (θ - σ θ) - y * σ y * (θ - σ θ)) * hx + hθ - σ θ * h2

end Mat

/-! ## Generators and block subgroups -/

variable {K : Type*} [Field K] {n : ℕ}

/-- The generating set of `family:unitary-coordinate-generators`: the elements of `SU_n` that agree
with the identity matrix outside `I × I`, for the three-element sets `I`. -/
def gens (σ : K ≃+* K) (n : ℕ) : Set (GL (Fin n) K) :=
  ⋃ I : Finset (Fin n), ⋃ (_ : I.card = 3),
    {g : GL (Fin n) K | g ∈ suG σ 1 ∧ ∀ i j, (i ∉ I ∨ j ∉ I) →
      (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j}

theorem mem_suG_iff (σ : K ≃+* K) (g : GL (Fin n) K) :
    g ∈ suG σ 1 ↔ ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * g = 1 ∧
      (g : Matrix (Fin n) (Fin n) K).det = 1 := by
  simp only [suG, uG, formStab, slG, Subgroup.mem_inf, MonoidHom.mem_ker, Units.ext_iff,
    Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, Matrix.mul_one]
  rfl

/-- The inverse of a `σ`-unitary matrix is its `σ`-conjugate transpose. -/
theorem coe_inv_of_unitary (σ : K ≃+* K) (g : GL (Fin n) K)
    (hu : ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * g = 1) :
    ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ := by
  rw [Matrix.coe_units_inv, Matrix.inv_eq_left_inv hu]

/-- The elements of `SU_n` that agree with the identity matrix outside `S × S`. -/
def blkSub (σ : K ≃+* K) (S : Finset (Fin n)) : Subgroup (GL (Fin n) K) where
  carrier := {g | g ∈ suG σ 1 ∧ ∀ i j, (i ∉ S ∨ j ∉ S) →
    (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j}
  one_mem' := ⟨one_mem _, fun _ _ _ => rfl⟩
  mul_mem' {g h} hg hh := by
    refine ⟨mul_mem hg.1 hh.1, fun i j hij => ?_⟩
    rw [Units.val_mul, Matrix.mul_apply]
    rcases hij with hi | hj
    · rw [Finset.sum_congr rfl fun k _ => by rw [hg.2 i k (Or.inl hi)]]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      exact hh.2 i j (Or.inl hi)
    · rw [Finset.sum_congr rfl fun k _ => by rw [hh.2 k j (Or.inr hj)]]
      simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      exact hg.2 i j (Or.inr hj)
  inv_mem' {g} hg := by
    refine ⟨inv_mem hg.1, fun i j hij => ?_⟩
    rw [coe_inv_of_unitary σ g ((mem_suG_iff σ g).1 hg.1).1, Matrix.transpose_apply,
      Matrix.map_apply, hg.2 j i hij.symm, Matrix.one_apply, Matrix.one_apply]
    by_cases h : j = i
    · simp [h]
    · simp [h, Ne.symm h]

theorem mem_blkSub (σ : K ≃+* K) (S : Finset (Fin n)) (g : GL (Fin n) K) :
    g ∈ blkSub σ S ↔ g ∈ suG σ 1 ∧ ∀ i j, (i ∉ S ∨ j ∉ S) →
      (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j :=
  Iff.rfl

/-- The Hermitian norm `∑ᵢ σ(vᵢ) vᵢ` of a vector. -/
def hermNorm (σ : K ≃+* K) (v : Fin n → K) : K := ∑ i, σ (v i) * v i

/-- Unitary matrices preserve the Hermitian norm. -/
theorem hermNorm_mulVec (σ : K ≃+* K) (A : Matrix (Fin n) (Fin n) K) (hA : (A.map σ)ᵀ * A = 1)
    (v : Fin n → K) : hermNorm σ (A *ᵥ v) = hermNorm σ v := by
  have h1 : (fun i => σ ((A *ᵥ v) i)) = A.map σ *ᵥ (fun i => σ (v i)) :=
    funext fun i => RingHom.map_mulVec (σ : K →+* K) A v i
  have h2 : hermNorm σ (A *ᵥ v) = (fun i => σ ((A *ᵥ v) i)) ⬝ᵥ (A *ᵥ v) := rfl
  rw [h2, h1, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hA,
    Matrix.one_mulVec]
  rfl

/-- An element of `blkSub σ S` maps vectors supported on `S` to vectors supported on `S`. -/
theorem blkSub_mulVec_out (σ : K ≃+* K) {S : Finset (Fin n)} {g : GL (Fin n) K}
    (hg : g ∈ blkSub σ S) (v : Fin n → K) (i : Fin n) (hi : i ∉ S) :
    ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) i = v i := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun k _ => by rw [hg.2 i k (Or.inl hi)]]
  simp [Matrix.one_apply]

/-- A `σ`-unitary matrix of determinant one, embedded on three coordinates of `S`, lies in the
group generated by `gens σ n` and in `blkSub σ S`. -/
theorem exists_gen_emb (σ : K ≃+* K) (S : Finset (Fin n)) (e : Fin 3 → Fin n)
    (he : Function.Injective e) (heS : ∀ k, e k ∈ S) (A : Matrix (Fin 3) (Fin 3) K)
    (hA : (A.map σ)ᵀ * A = 1) (hd : A.det = 1) :
    ∃ g : GL (Fin n) K, g ∈ Subgroup.closure (gens σ n) ∧ g ∈ blkSub σ S ∧
      (g : Matrix (Fin n) (Fin n) K) = emb e he A := by
  have hu := emb_unitary e he (σ : K →+* K) A hA
  let g : GL (Fin n) K :=
    ⟨emb e he A, ((emb e he A).map σ)ᵀ, mul_eq_one_comm.1 hu, hu⟩
  have hsu : g ∈ suG σ 1 := (mem_suG_iff σ g).2 ⟨hu, by simp [g, emb_det, hd]⟩
  have hout : ∀ i j, (i ∉ Set.range e ∨ j ∉ Set.range e) →
      (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j :=
    fun i j h => emb_apply_out e he A i j h
  refine ⟨g, Subgroup.subset_closure ?_, ⟨hsu, fun i j h => hout i j ?_⟩, rfl⟩
  · refine Set.mem_iUnion.2 ⟨Finset.univ.map ⟨e, he⟩, Set.mem_iUnion.2 ⟨by simp, hsu, ?_⟩⟩
    intro i j h
    apply hout
    simpa using h
  · rcases h with h | h
    · exact Or.inl fun ⟨k, hk⟩ => h (hk ▸ heS k)
    · exact Or.inr fun ⟨k, hk⟩ => h (hk ▸ heS k)

/-! ## The moves -/

theorem injective_three {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem not_mem_range_three {a b c k : Fin n} (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) :
    k ∉ Set.range ![a, b, c] := by
  rintro ⟨j, hj⟩
  fin_cases j <;> simp_all [eq_comm]

/-- **The move on two coordinates** (`family:unitary-coordinate-generators`): for distinct `a, b, c ∈ S`
and `N(v_a) + N(v_b) = N(l) ≠ 0`, an element of `⟨gens σ n⟩ ∩ blkSub σ S` maps `v` to the vector
with `l` at `a`, `0` at `b` and the coordinates of `v` elsewhere. -/
theorem pair_move (σ : K ≃+* K) (hσσ : ∀ x, σ (σ x) = x) {S : Finset (Fin n)} {a b c : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (v : Fin n → K) {l : K} (hl0 : l ≠ 0) (hl : l * σ l = v a * σ (v a) + v b * σ (v b)) :
    ∃ g : GL (Fin n) K, g ∈ Subgroup.closure (gens σ n) ∧ g ∈ blkSub σ S ∧
      (g : Matrix (Fin n) (Fin n) K) *ᵥ v = Function.update (Function.update v a l) b 0 := by
  have he := injective_three hab hac hbc
  obtain ⟨g, hcl, hbl, hg⟩ := exists_gen_emb σ S ![a, b, c] he
    (fun k => by fin_cases k <;> simp [ha, hb, hc]) (pairMat σ (v a) (v b) l)
    (pairMat_unitary σ hσσ hl0 hl) (pairMat_det σ hl0 hl)
  refine ⟨g, hcl, hbl, ?_⟩
  have hσl : σ l ≠ 0 := (map_ne_zero σ).2 hl0
  rw [hg]
  funext k
  by_cases hka : k = a
  · subst hka
    have := emb_mulVec_e ![k, b, c] he (pairMat σ (v k) (v b) l) v 0
    simp only [Matrix.cons_val_zero] at this
    rw [this, Function.update_of_ne hab, Function.update_self]
    simp [Fin.sum_univ_three, pairMat]
    field_simp
    linear_combination -hl
  by_cases hkb : k = b
  · subst hkb
    have := emb_mulVec_e ![a, k, c] he (pairMat σ (v a) (v k) l) v 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
    rw [this, Function.update_self]
    simp [Fin.sum_univ_three, pairMat]
    field_simp
    ring
  by_cases hkc : k = c
  · subst hkc
    have := emb_mulVec_e ![a, b, k] he (pairMat σ (v a) (v b) l) v 2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
    rw [this, Function.update_of_ne hbc.symm, Function.update_of_ne hac.symm]
    simp [Fin.sum_univ_three, pairMat]
  · rw [emb_mulVec_out _ he _ v k (not_mem_range_three hka hkb hkc),
      Function.update_of_ne hkb, Function.update_of_ne hka]

/-- **The move on three coordinates** (`family:unitary-coordinate-generators`): for distinct `a, b, c ∈ S` with
`v_a, v_b, v_c ≠ 0` and all three pair sums `N(v_a) + N(v_b)`, … zero (so the characteristic is
two), an element of `⟨gens σ n⟩ ∩ blkSub σ S` maps `v` to a vector with some `μ ≠ 0` at `a`, `0`
at `b` and `c`, and the coordinates of `v` elsewhere. -/
theorem triple_move [Fintype K] (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K)
    (hσσ : ∀ x, σ (σ x) = x) {S : Finset (Fin n)} {a b c : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (v : Fin n → K) (hva : v a ≠ 0) (hvb : v b ≠ 0) (hvc : v c ≠ 0)
    (hNab : v a * σ (v a) + v b * σ (v b) = 0) (hNac : v a * σ (v a) + v c * σ (v c) = 0)
    (hNbc : v b * σ (v b) + v c * σ (v c) = 0) :
    ∃ g : GL (Fin n) K, g ∈ Subgroup.closure (gens σ n) ∧ g ∈ blkSub σ S ∧ ∃ μ : K, μ ≠ 0 ∧
      (g : Matrix (Fin n) (Fin n) K) *ᵥ v =
        Function.update (Function.update (Function.update v a μ) b 0) c 0 := by
  set m := v a * σ (v a) with hm
  have hm0 : m ≠ 0 := mul_ne_zero hva ((map_ne_zero σ).2 hva)
  have h2 : (2 : K) = 0 := by
    have : 2 * m = 0 := by linear_combination hNab + hNac - hNbc
    exact (mul_eq_zero.1 this).resolve_right hm0
  have hmσ : σ m = m := by rw [hm, map_mul, hσσ, mul_comm]
  obtain ⟨l, hl⟩ := norm_onto σ hσ hσσ hm0 hmσ
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl; exact hm0 hl.symm
  have hσl : σ l ≠ 0 := (map_ne_zero σ).2 hl0
  obtain ⟨θ, hθ⟩ := exists_trace_one σ hσ hσσ
  set x := v a / l with hx
  set y := v b / l with hy
  set z := v c / l with hz
  have hNb : v b * σ (v b) = m := by linear_combination hNab - m * h2
  have hNc : v c * σ (v c) = m := by linear_combination hNac - m * h2
  have hxx : x * σ x = 1 := by
    rw [hx, map_div₀]; field_simp; linear_combination -hl
  have hyy : y * σ y = 1 := by
    rw [hy, map_div₀]; field_simp; linear_combination hNb - hl
  have hzz : z * σ z = 1 := by
    rw [hz, map_div₀]; field_simp; linear_combination hNc - hl
  have hva' : v a = l * x := by rw [hx]; field_simp
  have hvb' : v b = l * y := by rw [hy]; field_simp
  have hvc' : v c = l * z := by rw [hz]; field_simp
  have he := injective_three hab hac hbc
  obtain ⟨g, hcl, hbl, hg⟩ := exists_gen_emb σ S ![a, b, c] he
    (fun k => by fin_cases k <;> simp [ha, hb, hc]) (tripMat σ x y z θ)
    (tripMat_unitary σ hσσ h2 hxx hyy hzz hθ) (tripMat_det σ h2 hxx hyy hzz hθ)
  have hx0 : x ≠ 0 := div_ne_zero hva hl0
  have hy0 : y ≠ 0 := div_ne_zero hvb hl0
  have hz0 : z ≠ 0 := div_ne_zero hvc hl0
  refine ⟨g, hcl, hbl, l * x * y * z, by simp [hl0, hx0, hy0, hz0], ?_⟩
  rw [hg]
  funext k
  by_cases hka : k = a
  · subst hka
    have := emb_mulVec_e ![k, b, c] he (tripMat σ x y z θ) v 0
    simp only [Matrix.cons_val_zero] at this
    rw [this, Function.update_of_ne hac, Function.update_of_ne hab, Function.update_self]
    simp [Fin.sum_univ_three, tripMat, hva', hvb', hvc']
    linear_combination (l * x * y * z) * h2
  by_cases hkb : k = b
  · subst hkb
    have := emb_mulVec_e ![a, k, c] he (tripMat σ x y z θ) v 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
    rw [this, Function.update_of_ne hbc, Function.update_self]
    simp [Fin.sum_univ_three, tripMat, hva', hvb', hvc']
    linear_combination (l * σ θ) * hxx + l * hyy + (l * (σ θ + 1)) * hzz + (l * (σ θ + 1)) * h2
  by_cases hkc : k = c
  · subst hkc
    have := emb_mulVec_e ![a, b, k] he (tripMat σ x y z θ) v 2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
    rw [this, Function.update_self]
    simp [Fin.sum_univ_three, tripMat, hva', hvb', hvc']
    linear_combination (l * θ) * hxx + l * hyy + (l * (θ + 1)) * hzz + (l * (θ + 1)) * h2
  · rw [emb_mulVec_out _ he _ v k (not_mem_range_three hka hkb hkc),
      Function.update_of_ne hkc, Function.update_of_ne hkb, Function.update_of_ne hka]

end GroupIso.Classical.P6UGen
