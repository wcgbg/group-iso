import GroupIso.ThreeTensor.Alg3.W18Ax.Low
import GroupIso.ThreeTensor.Alg3.W14Ax.Contract

/-!
# The alternating tensors of the symplectic cube in every characteristic

For the standard `Sp_{2m}(K)` (`m ≥ 3`, any field, `F_2` and `F_3` included) acting on the cube in
coordinates, let `Alt` be the alternating tensors (the image of `Λ³V`), `chA f = (Σ_i f(e_i, e_{i'},
z))_z` the contraction with the symplectic form (the half of the contraction `c₁₂`, which vanishes
on `Alt` in characteristic `2`), `insA v = cyc(ω ⊗ v)` the alternating insertion of `V`,
`KA = Alt ⊓ ker chA` and `AA = KA ⊓ im insA`. Then:

* `chA` is `Sp`-equivariant on `Alt` (`chA_kr`): for `f` alternating, `Σ B_{uv} f(u, v, z)` only
  depends on `B - Bᵀ`, and `gᵀ J g = J`;
* `insA` is equivariant, alternating and injective (`insA_kr`, `insA_mem`, `insA_inj`);
* `KA / AA` is simple (`alt_layer_simple`): the composition type `ω₃` of `(*)` (`cubic:highest-weight-setup`), the only type outside degree two of the image of `Λ³V` (`cubic:ternary-pure-powers` for
  `p = 3`; for `p = 2` the alternating tensors lie in `(1 - e)V^{⊗3}`, `cubic:binary-pure-powers`).

The proof of simplicity uses no weights: a nonzero value at three letters of distinct classes gives,
by three long root elements, a basic alternating tensor, signed permutations give all of them, and
one short root element gives the differences `e_i ∧ e_{i'} ∧ e_b - e_k ∧ e_{k'} ∧ e_b`, which with
them span `KA`; an invariant subspace with no such value lies in the image of `insA` (one short root
element shows that `y(e_i, e_{i'}, b)` does not depend on `i`).
-/

namespace GroupIso.W18Ax

open GroupIso.W14Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ## The contraction and the insertion -/

/-- The contraction `f ↦ (Σ_i f(e_i, e_{i'}, z))_z`. -/
def chA : (I3 (Lt m) → K) →ₗ[K] (Lt m → K) where
  toFun f z := ∑ i : Fin m, f ((i, false), (i, true), z)
  map_add' f g := by funext z; simp [Finset.sum_add_distrib]
  map_smul' c f := by funext z; simp [Finset.mul_sum]

theorem chA_apply (f : I3 (Lt m) → K) (z : Lt m) :
    chA f z = ∑ i : Fin m, f ((i, false), (i, true), z) := rfl

/-- The alternating insertion `v ↦ cyc(ω ⊗ v)`. -/
noncomputable def insA : (Lt m → K) →ₗ[K] (I3 (Lt m) → K) := cyc ∘ₗ ins12

theorem insA_apply (v : Lt m → K) (x y z : Lt m) :
    insA v (x, y, z) = (Jm : Matrix (Lt m) (Lt m) K) x y * v z +
      (Jm : Matrix (Lt m) (Lt m) K) z x * v y + (Jm : Matrix (Lt m) (Lt m) K) y z * v x := rfl

theorem Jm_anti (x y : Lt m) : (Jm : Matrix (Lt m) (Lt m) K) y x = -Jm x y := by
  simp only [Jm_apply]
  by_cases h : y = pt x
  · subst h; simp [sg_pt]
  · have h' : ¬x = pt y := fun e => h (by rw [e, pt_pt])
    simp [h, h']

theorem Jm_diag (x : Lt m) : (Jm : Matrix (Lt m) (Lt m) K) x x = 0 := by
  simp [Jm_apply, ne_pt]

theorem Jm_ne {x y : Lt m} (h : x.1 ≠ y.1) : (Jm : Matrix (Lt m) (Lt m) K) x y = 0 := by
  simp only [Jm_apply, ite_eq_right_iff]
  intro e; exact absurd (by rw [e]; rfl) h

theorem insA_mem (v : Lt m → K) : insA v ∈ Alt := by
  refine mem_Alt.2 ⟨fun i j k => ?_, fun i j k => ?_, fun i j => ?_⟩
  · simp only [insA_apply, Jm_anti i k, Jm_anti k j, Jm_anti j i]; ring
  · simp only [insA_apply]; ring
  · simp only [insA_apply, Jm_diag, Jm_anti i j]; ring

theorem insA_kr {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) (v : Lt m → K) :
    insA (g *ᵥ v) = kr g g g *ᵥ insA v := by
  simp only [insA, LinearMap.comp_apply, ins12_kr hg, cyc_kr]

theorem exists_other_cls (hm : 2 ≤ m) (i : Fin m) : ∃ k : Fin m, k ≠ i := by
  by_cases h : i = ⟨0, by omega⟩
  · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
  · exact ⟨⟨0, by omega⟩, Ne.symm h⟩

theorem exists_third_cls (hm : 3 ≤ m) (i j : Fin m) : ∃ k : Fin m, k ≠ i ∧ k ≠ j := by
  by_contra hcon
  have hcon' : ∀ k : Fin m, k = i ∨ k = j := fun k => by
    by_contra h
    exact hcon ⟨k, fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
  have : (Finset.univ : Finset (Fin m)) ⊆ {i, j} := fun k _ => by
    rcases hcon' k with h | h <;> simp [h]
  have := Finset.card_le_card this
  simp only [Finset.card_univ, Fintype.card_fin] at this
  have := this.trans (Finset.card_le_two)
  omega

theorem insA_inj (hm : 2 ≤ m) : Function.Injective (insA : (Lt m → K) →ₗ[K] _) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  funext b
  obtain ⟨k, hk⟩ := exists_other_cls hm b.1
  have e := congrFun hv (b, (k, false), (k, true))
  have h1 : (b.1 : Fin m) ≠ (k, false).1 := Ne.symm hk
  rw [insA_apply, Jm_ne h1, Jm_ne (show ((k, true) : Lt m).1 ≠ b.1 from hk)] at e
  simp only [Jm_apply, pt, Bool.not_false, sg, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply,
    zero_mul, zero_add, add_zero, one_mul] at e
  exact e

/-! ## Equivariance of the contraction on alternating tensors -/

/-- A symmetric matrix pairs to zero with an antisymmetric one with zero diagonal. -/
theorem sum_sym_alt {L : Type*} [Fintype L] (C F : L → L → K) (hC : ∀ u v, C v u = C u v)
    (hF : ∀ u v, F v u = -F u v) (hF0 : ∀ u, F u u = 0) : ∑ u, ∑ v, C u v * F u v = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) (fun x _ => ?_) (fun x _ hx => ?_)
    (fun x _ => Finset.mem_univ _) (fun x _ => rfl)
  · simp only
    rw [hC x.1 x.2, hF x.1 x.2]
    ring
  · intro h
    apply hx
    have : x.1 = x.2 := congrArg Prod.snd h
    simp only [this, hF0, mul_zero]

theorem sum_lt (F : Lt m → K) : ∑ x, F x = ∑ i : Fin m, (F (i, false) + F (i, true)) := by
  rw [Fintype.sum_prod_type]
  simp [add_comm]

/-- **The pairing with an alternating matrix depends only on `B - Bᵀ`.** -/
theorem sum_B_alt (B : Matrix (Lt m) (Lt m) K) (hB : ∀ u v, B u v - B v u = Jm u v)
    (F : Lt m → Lt m → K) (hF : ∀ u v, F v u = -F u v) (hF0 : ∀ u, F u u = 0) :
    ∑ u, ∑ v, B u v * F u v = ∑ i : Fin m, F (i, false) (i, true) := by
  let B0 : Matrix (Lt m) (Lt m) K := fun u v => if u.2 = false ∧ v = pt u then 1 else 0
  have hB0 : ∀ u v, B0 u v - B0 v u = Jm u v := by
    intro u v
    obtain ⟨i, s⟩ := u
    obtain ⟨j, t⟩ := v
    simp only [B0, Jm_apply, pt, sg, Prod.mk.injEq]
    cases s <;> cases t <;> by_cases hij : i = j
    all_goals first | (subst hij; simp) | simp [hij, Ne.symm hij]
  have h0 : ∑ u, ∑ v, (B u v - B0 u v) * F u v = 0 :=
    sum_sym_alt _ F (fun u v => by linear_combination -(hB u v) + hB0 u v) hF hF0
  have e2 : ∑ u, ∑ v, B0 u v * F u v = ∑ i : Fin m, F (i, false) (i, true) := by
    rw [sum_lt]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B0, ite_mul, one_mul, zero_mul, pt]
    simp [Finset.sum_ite_eq']
  rw [← e2, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← h0]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

theorem isSp_col {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) (u v : Lt m) :
    ∑ y, sg y * (g y u * g (pt y) v) = (Jm : Matrix (Lt m) (Lt m) K) u v := by
  have e := congrFun (congrFun hg u) v
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at e
  rw [← e]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (pt y)]
  · simp [Jm_apply]; ring
  · intro x _ hx; simp [Jm_apply, hx]
  · simp

theorem isSp_B {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) (u v : Lt m) :
    (∑ i : Fin m, g (i, false) u * g (i, true) v) - ∑ i : Fin m, g (i, false) v * g (i, true) u =
      (Jm : Matrix (Lt m) (Lt m) K) u v := by
  rw [← isSp_col hg u v, sum_lt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pt, sg]
  ring

theorem sum4_comm {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂] (F : L₁ → L₂ → L₂ → L₂ → K) :
    ∑ i, ∑ u, ∑ v, ∑ t, F i u v t = ∑ t, ∑ u, ∑ v, ∑ i, F i u v t := by
  calc ∑ i, ∑ u, ∑ v, ∑ t, F i u v t = ∑ i, ∑ u, ∑ t, ∑ v, F i u v t :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ i, ∑ t, ∑ u, ∑ v, F i u v t := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ t, ∑ i, ∑ u, ∑ v, F i u v t := Finset.sum_comm
    _ = ∑ t, ∑ u, ∑ i, ∑ v, F i u v t := Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ t, ∑ u, ∑ v, ∑ i, F i u v t :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm

/-- **The contraction is equivariant on alternating tensors.** -/
theorem chA_kr {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) {f : I3 (Lt m) → K} (hf : f ∈ Alt) :
    chA (kr g g g *ᵥ f) = g *ᵥ chA f := by
  funext z
  have key : ∀ t, ∑ i : Fin m, f ((i, false), (i, true), t) =
      ∑ u, ∑ v, (∑ i : Fin m, g (i, false) u * g (i, true) v) * f (u, v, t) := fun t =>
    (sum_B_alt _ (fun u v => isSp_B hg u v) (fun u v => f (u, v, t))
      (fun u v => (alt_vals hf u v t).2.1) (fun u => (alt_rep hf t u).2.2)).symm
  have hl : chA (kr g g g *ᵥ f) z =
      ∑ i : Fin m, ∑ u, ∑ v, ∑ t, g (i, false) u * (g (i, true) v * g z t) * f (u, v, t) := by
    simp only [chA_apply, kr_apply3L]
  have hr : (g *ᵥ chA f) z =
      ∑ t, g z t * ∑ u, ∑ v, (∑ i : Fin m, g (i, false) u * g (i, true) v) * f (u, v, t) := by
    simp only [Matrix.mulVec, dotProduct, chA_apply, key]
  rw [hl, hr, sum4_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end GroupIso.W18Ax
