import GroupIso.MatrixGroup.Nonalt.Hyp
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Large totally isotropic subspaces and hyperbolic families

Elementary tools for `classical_nonalternating` (`transport:structural-guarantees-recursive-data`), for the form
`h(x, y) = σ(x)ᵀ G y` of `Hyp.lean` with `G` invertible.

* `orth W = {v | h(x, v) = 0 for x ∈ W}`, of dimension at least `a - dim W` (`finrank_orth`).
* `exists_large_ts` (Witt index bound, abstract form): if every subspace `U ≤ W^⊥` of dimension
  `d₀` meeting a totally singular `W` trivially contains a vector `u ≠ 0` extending `W`, then some
  totally singular subspace `W` has `dim V < 2 dim W + d₀`.
* `exists_dual`: a linearly independent family `e_1, …, e_w` has a dual family `f_j` with
  `h(e_i, f_j) = δ_ij`.
* `adjF`, `adjF_dual`, `hf_adjF_ne`, `hf_adjF_self`: the dual family made totally isotropic
  off the diagonal, `f'_k = f_k - c_k e_k - Σ_{j < k} ε h(f_j, f_k) e_j`.
-/

namespace GroupIso.Deg2.R2b

open Matrix Module

/-! ### Submodules of a given dimension -/

theorem exists_le_finrank_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U₀ : Submodule K V) [FiniteDimensional K U₀] {d : ℕ} (hd : d ≤ finrank K U₀) :
    ∃ U : Submodule K V, U ≤ U₀ ∧ finrank K U = d := by
  let b := Module.finBasis K U₀
  let v : Fin d → V := fun i => (b (Fin.castLE hd i) : V)
  have hv : LinearIndependent K v :=
    (b.linearIndependent.comp _ (Fin.castLE_injective hd)).map' U₀.subtype
      (Submodule.ker_subtype U₀)
  refine ⟨Submodule.span K (Set.range v), ?_, by rw [finrank_span_eq_card hv, Fintype.card_fin]⟩
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact (b _).2

/-! ### The abstract Witt bound -/

/-- **Witt index bound, abstract form.** Let `TS` be a property of subspaces of `V` (totally
singular), with `TS ⊥`, and `orthF W` subspaces with `dim V ≤ dim orthF W + dim W`. If every
subspace `U ≤ orthF W` of dimension `d₀` with `U ∩ W = 0` contains a vector `u ≠ 0` with
`TS (W + K u)`, then some `W` with `TS W` has `dim V < 2 dim W + d₀`. -/
theorem exists_large_ts {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (TS : Submodule K V → Prop) (orthF : Submodule K V → Submodule K V)
    (d₀ : ℕ) (hbot : TS ⊥) (horth : ∀ W, TS W → finrank K V ≤ finrank K (orthF W) + finrank K W)
    (hext : ∀ W, TS W → ∀ U : Submodule K V, U ≤ orthF W → U ⊓ W = ⊥ → finrank K U = d₀ →
      ∃ u ∈ U, u ≠ 0 ∧ TS (W ⊔ K ∙ u)) :
    ∃ W, TS W ∧ finrank K V < 2 * finrank K W + d₀ := by
  by_contra H
  push Not at H
  have key : ∀ k, ∃ W, TS W ∧ finrank K W = k := by
    intro k
    induction k with
    | zero => exact ⟨⊥, hbot, finrank_bot K V⟩
    | succ k ih =>
      obtain ⟨W, hW, hk⟩ := ih
      have hle := H W hW
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
      have hWC := Submodule.finrank_add_eq_of_isCompl hC
      have hsi := Submodule.finrank_sup_add_finrank_inf_eq (orthF W) C
      have hsup : finrank K ↥(orthF W ⊔ C) ≤ finrank K V := Submodule.finrank_le _
      have ho := horth W hW
      have hU₀ : d₀ ≤ finrank K ↥(orthF W ⊓ C) := by omega
      obtain ⟨U, hUle, hUd⟩ := exists_le_finrank_eq (orthF W ⊓ C) hU₀
      have hUW : U ⊓ W = ⊥ := by
        refine eq_bot_iff.2 fun x hx => ?_
        have hxC : x ∈ C := (hUle hx.1).2
        have : x ∈ W ⊓ C := ⟨hx.2, hxC⟩
        rw [hC.inf_eq_bot] at this
        exact this
      obtain ⟨u, huU, hu0, hTS⟩ := hext W hW U (hUle.trans inf_le_left) hUW hUd
      refine ⟨W ⊔ K ∙ u, hTS, ?_⟩
      have huW : u ∉ W := fun h => hu0 (by
        have : u ∈ U ⊓ W := ⟨huU, h⟩
        rwa [hUW] at this)
      have hdisj : W ⊓ K ∙ u = ⊥ := by
        refine eq_bot_iff.2 fun x hx => ?_
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx.2
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd ((Submodule.smul_mem_iff W hc).1 hx.1) huW
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (K ∙ u)
      rw [hdisj, finrank_bot, finrank_span_singleton hu0] at h1
      omega
  obtain ⟨W, -, hW⟩ := key (finrank K V + 1)
  have := Submodule.finrank_le W
  omega

/-! ### The orthogonal of a subspace -/

section Orth

variable {K : Type*} [Field K] {a : ℕ} (σ : K →+* K) (G : Matrix (Fin a) (Fin a) K)

/-- The orthogonal `{v | h(x, v) = 0 for all x ∈ W}`. -/
def orth (W : Submodule K (Fin a → K)) : Submodule K (Fin a → K) where
  carrier := {v | ∀ x ∈ W, hf σ G x v = 0}
  add_mem' hv hw x hx := by simp [hv x hx, hw x hx]
  zero_mem' x _ := hf_zero_right x
  smul_mem' c v hv x hx := by simp [hv x hx]

variable {σ G}

theorem mem_orth {W : Submodule K (Fin a → K)} {v : Fin a → K} :
    v ∈ orth σ G W ↔ ∀ x ∈ W, hf σ G x v = 0 := Iff.rfl

/-- `dim W^⊥ ≥ a - dim W`. -/
theorem finrank_orth (W : Submodule K (Fin a → K)) :
    a ≤ finrank K (orth σ G W) + finrank K W := by
  let b := Module.finBasis K W
  let e : Fin (finrank K W) → Fin a → K := fun i => (b i : Fin a → K)
  let Φ := (rowM σ G e).mulVecLin
  have hker : LinearMap.ker Φ ≤ orth σ G W := by
    intro v hv x hx
    have hv' : ∀ i, hf σ G (e i) v = 0 := fun i => by
      have := congrFun (LinearMap.mem_ker.1 hv) i
      rw [Matrix.mulVecLin_apply, rowM_mulVec] at this
      exact this
    have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • e i := by
      have := b.sum_repr ⟨x, hx⟩
      have := congrArg Subtype.val this
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [hx']
    simp [hv']
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hr : finrank K (LinearMap.range Φ) ≤ finrank K W := by
    have := Submodule.finrank_le (LinearMap.range Φ)
    simpa using this
  have hk := Submodule.finrank_mono hker
  rw [finrank_fin_fun] at hrn
  omega

end Orth

/-! ### Dual families -/

section Dual

variable {K : Type*} [Field K] {a : ℕ} {σ : K →+* K} {G : Matrix (Fin a) (Fin a) K}

/-- **Dual families**: for `G` invertible, `σ` an involution and `e_1, …, e_w` linearly
independent, there are `f_j` with `h(e_i, f_j) = δ_ij`: the rows `σ(e_j)ᵀ G` of `rowM e` are
linearly independent, so `x ↦ (h(e_j, x))_j` is onto. -/
theorem exists_dual (hσ : ∀ c, σ (σ c) = c) (hG : IsUnit G.det) {w : ℕ}
    {e : Fin w → Fin a → K} (he : LinearIndependent K e) :
    ∃ f : Fin w → Fin a → K, IsDual σ G e f := by
  have hrows : LinearIndependent K (rowM σ G e).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : (∑ j, σ (c j) • e j) = 0 := by
      have hinj : Function.Injective (fun v : Fin a → K => v ᵥ* G) :=
        vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det G).2 hG)
      have h2 : (∑ j, c j • cv σ (e j)) ᵥ* G = 0 ᵥ* G := by
        rw [zero_vecMul, ← hc, sum_vecMul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_vecMul]; rfl
      have h3 := hinj h2
      funext r
      have := congrFun h3 r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cv, Pi.zero_apply] at this
      have := congrArg σ this
      simp only [map_sum, map_mul, hσ, map_zero] at this
      simpa [Finset.sum_apply, mul_comm] using this
    have h4 := Fintype.linearIndependent_iff.1 he _ h1
    intro j
    have := congrArg σ (h4 j)
    rwa [hσ, map_zero] at this
  have hrank : (rowM σ G e).rank = w := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hrows, Fintype.card_fin]
  have hsurj : LinearMap.range (rowM σ G e).mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun]; exact hrank)
  have hf : ∀ j, ∃ v, (rowM σ G e).mulVecLin v = Pi.single j 1 := fun j => by
    have : Pi.single j (1 : K) ∈ LinearMap.range (rowM σ G e).mulVecLin := by
      rw [hsurj]; exact Submodule.mem_top
    exact this
  choose f hf using hf
  refine ⟨f, fun i j => ?_⟩
  have := congrFun (hf j) i
  rw [Matrix.mulVecLin_apply, rowM_mulVec] at this
  simp only [Pi.single_apply] at this
  exact this

/-! ### Adjusting the dual family -/

variable (σ G) in
/-- The coefficients `a_jk` of `e_j` in `f'_k`: `c_k` on the diagonal, `ε h(f_j, f_k)` for
`j < k`. -/
def adjC (ε : K) {w : ℕ} (f : Fin w → Fin a → K) (c : Fin w → K) (j k : Fin w) : K :=
  if j = k then c k else if j < k then ε * hf σ G (f j) (f k) else 0

variable (σ G) in
/-- `f'_k = f_k - Σ_j a_jk e_j`. -/
def adjF (ε : K) {w : ℕ} (e f : Fin w → Fin a → K) (c : Fin w → K) (k : Fin w) : Fin a → K :=
  f k - ∑ j, adjC σ G ε f c j k • e j

theorem adjF_dual {ε : K} {w : ℕ} {e f : Fin w → Fin a → K} (he : IsoFam σ G e)
    (hd : IsDual σ G e f) (c : Fin w → K) : IsDual σ G e (adjF σ G ε e f c) := by
  intro i k
  simp [adjF, hd i k, he i _]

/-- `h(f'_j, f'_k) = h(f_j, f_k) - ε a_jk - σ(a_kj)`. -/
theorem hf_adjF {ε : K} (hsym : ∀ x y, hf σ G y x = ε * σ (hf σ G x y))
    {w : ℕ} {e f : Fin w → Fin a → K} (he : IsoFam σ G e) (hd : IsDual σ G e f)
    (c : Fin w → K) (j k : Fin w) :
    hf σ G (adjF σ G ε e f c j) (adjF σ G ε e f c k) =
      hf σ G (f j) (f k) - ε * adjC σ G ε f c j k - σ (adjC σ G ε f c k j) := by
  have hfe : ∀ b i, hf σ G (f b) (e i) = if i = b then ε else 0 := fun b i => by
    rw [hsym (e i) (f b), hd i b]; split_ifs <;> simp
  have hd' : ∀ i, hf σ G (e i) (f k) = if i = k then 1 else 0 := fun i => hd i k
  simp only [adjF, hf_sub_left, hf_sub_right, hf_sum_left, hf_sum_right, hf_smul_left,
    hf_smul_right, hfe, hd', he _ _, mul_zero, Finset.sum_const_zero, sub_zero, mul_ite,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem hf_adjF_ne {ε : K} (hε : ε * ε = 1) (hσε : σ ε = ε)
    (hsym : ∀ x y, hf σ G y x = ε * σ (hf σ G x y))
    {w : ℕ} {e f : Fin w → Fin a → K} (he : IsoFam σ G e) (hd : IsDual σ G e f)
    (c : Fin w → K) {j k : Fin w} (hjk : j ≠ k) :
    hf σ G (adjF σ G ε e f c j) (adjF σ G ε e f c k) = 0 := by
  rw [hf_adjF hsym he hd]
  rcases lt_or_gt_of_ne hjk with h | h
  · simp only [adjC, hjk, h, ite_false, ite_true, hjk.symm, h.not_gt, map_zero, sub_zero]
    rw [← mul_assoc, hε, one_mul, sub_self]
  · simp only [adjC, hjk, h.not_gt, ite_false, hjk.symm, h, ite_true, map_mul, hσε]
    rw [hsym (f k) (f j)]
    ring

theorem hf_adjF_self {ε : K} (hsym : ∀ x y, hf σ G y x = ε * σ (hf σ G x y))
    {w : ℕ} {e f : Fin w → Fin a → K} (he : IsoFam σ G e) (hd : IsDual σ G e f)
    (c : Fin w → K) (k : Fin w) :
    hf σ G (adjF σ G ε e f c k) (adjF σ G ε e f c k) = hf σ G (f k) (f k) - ε * c k - σ (c k) := by
  rw [hf_adjF hsym he hd]
  simp [adjC]

end Dual

end GroupIso.Deg2.R2b
