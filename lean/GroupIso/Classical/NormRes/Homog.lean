import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Abel

/-!
# Homogeneous cochains and the prism homotopy

Support for `family:normal-restriction` (`family:general-linear-cohomology-intertwining-maps`). The proof of the lemma uses
homogeneous cochains: functions `F : X^{j+1} → M` with the differential
`(δF)(x₀, …, x_{j+1}) = Σ_i (-1)^i F(x₀, …, x̂_i, …, x_{j+1})` (`family:normal-restriction`), and the
operator of `family:normal-restriction`

  `(PF)(x₀, …, x_{j-1}) = Σ_{i=0}^{j-1} (-1)^i F(u x₀, …, u x_i, v x_i, …, v x_{j-1})`,

`P = 0` in degree zero, which satisfies `δP + Pδ = v^* - u^*` for any two maps `u, v : X → Y`
(`family:normal-restriction`). Everything here is about plain functions of tuples; the group actions enter
only through `prism_equivariant`, which says that `P` preserves the equivariance that `u` and `v`
share.

* `hd`: the homogeneous differential, with `hd_cons` (expansion in the first argument) and
  `hd_comp` (it commutes with pullback along a map of sets).
* `prism u v n`: the operator `P` from functions of `n + 1` arguments to functions of `n`
  arguments, defined by recursion on the first argument: `P_0 = 0` and
  `(P_{n+1}F)(x₀, x') = F(u x₀, v x₀, v x') - (P_n F(u x₀, -))(x')`. Expanding the recursion gives
  the displayed sum.
* `prism_homotopy`: `δ(P_n F) + P_{n+1}(δF) = v^*F - u^*F` (`family:normal-restriction`).
* `prism_equivariant`: if `u ∘ α = β ∘ u`, `v ∘ α = β ∘ v` and `F(β y) = M(F' y)` for an additive
  `M`, then `(P F)(α x) = M((P F')(x))`.

The auxiliary declarations are in the namespace `GroupIso.Classical.P6NormRes`.
-/

namespace GroupIso.Classical.P6NormRes

open Finset

variable {V : Type*} [AddCommGroup V]

/-! ## The homogeneous differential -/

/-- The homogeneous differential `(δF)(x₀, …, x_n) = Σ_i (-1)^i F(x₀, …, x̂_i, …, x_n)`
(`family:normal-restriction`). -/
def hd {X : Type*} {n : ℕ} (F : (Fin n → X) → V) : (Fin (n + 1) → X) → V :=
  fun x => ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • F (x ∘ j.succAbove)

theorem hd_apply {X : Type*} {n : ℕ} (F : (Fin n → X) → V) (x : Fin (n + 1) → X) :
    hd F x = ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • F (x ∘ j.succAbove) := rfl

theorem hd_zero {X : Type*} {n : ℕ} : hd (0 : (Fin n → X) → V) = 0 := by
  funext x; simp [hd]

theorem hd_add {X : Type*} {n : ℕ} (F G : (Fin n → X) → V) : hd (F + G) = hd F + hd G := by
  funext x; simp [hd, smul_add, sum_add_distrib]

theorem hd_sub {X : Type*} {n : ℕ} (F G : (Fin n → X) → V) : hd (F - G) = hd F - hd G := by
  funext x; simp [hd, smul_sub, sum_sub_distrib]

theorem hd_neg {X : Type*} {n : ℕ} (F : (Fin n → X) → V) : hd (-F) = -hd F := by
  funext x; simp [hd, sum_neg_distrib]

/-- `δ` commutes with every additive map applied to the values. -/
theorem hd_map {X : Type*} {W : Type*} [AddCommGroup W] {n : ℕ} (M : V →+ W)
    (F : (Fin n → X) → V) : hd (fun x => M (F x)) = fun x => M (hd F x) := by
  funext x; simp [hd, map_sum, map_zsmul]

/-- `δ` commutes with pullback along a map of sets `w : X → Y`. -/
theorem hd_comp {X Y : Type*} {n : ℕ} (w : X → Y) (F : (Fin n → Y) → V) :
    hd (fun x => F (w ∘ x)) = fun x => hd F (w ∘ x) := by
  funext x; rfl

theorem cons_comp_succAbove_succ {X : Type*} {n : ℕ} (a : X) (y : Fin (n + 1) → X)
    (j : Fin (n + 1)) : (Fin.cons a y : Fin (n + 2) → X) ∘ j.succ.succAbove =
      Fin.cons a (y ∘ j.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp

/-- Expansion of `δ` in the first argument: `(δG)(a, y) = G(y) - (δ G(a, -))(y)`. -/
theorem hd_cons {X : Type*} {n : ℕ} (G : (Fin (n + 1) → X) → V) (a : X) (y : Fin (n + 1) → X) :
    hd G (Fin.cons a y) = G y - hd (fun z => G (Fin.cons a z)) y := by
  rw [hd_apply, Fin.sum_univ_succ, hd_apply, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero]
    congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [cons_comp_succAbove_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

/-! ## The prism operator -/

/-- The operator `P` of `family:normal-restriction` for two maps `u, v : X → Y`, from functions of `n + 1`
arguments to functions of `n` arguments: `P_0 = 0` and
`(P_{n+1}F)(x₀, x') = F(u x₀, v x₀, v x') - (P_n F(u x₀, -))(x')`. Unfolding the recursion gives
`(P F)(x₀, …, x_{n-1}) = Σ_i (-1)^i F(u x₀, …, u x_i, v x_i, …, v x_{n-1})`. -/
def prism {X Y : Type*} (u v : X → Y) : ∀ n : ℕ, ((Fin (n + 1) → Y) → V) → (Fin n → X) → V
  | 0, _ => 0
  | n + 1, F => fun x =>
      F (Fin.cons (u (x 0)) (v ∘ x)) - prism u v n (fun y => F (Fin.cons (u (x 0)) y)) (Fin.tail x)

theorem prism_zero {X Y : Type*} (u v : X → Y) (F : (Fin 1 → Y) → V) : prism u v 0 F = 0 := rfl

theorem prism_succ {X Y : Type*} (u v : X → Y) (n : ℕ) (F : (Fin (n + 2) → Y) → V)
    (x : Fin (n + 1) → X) :
    prism u v (n + 1) F x =
      F (Fin.cons (u (x 0)) (v ∘ x)) - prism u v n (fun y => F (Fin.cons (u (x 0)) y)) (Fin.tail x) :=
  rfl

theorem prism_sub {X Y : Type*} (u v : X → Y) :
    ∀ (n : ℕ) (F G : (Fin (n + 1) → Y) → V), prism u v n (F - G) = prism u v n F - prism u v n G
  | 0, _, _ => by simp [prism_zero]
  | n + 1, F, G => by
    funext x
    simp only [prism_succ, Pi.sub_apply]
    have := prism_sub u v n (fun y => F (Fin.cons (u (x 0)) y)) (fun y => G (Fin.cons (u (x 0)) y))
    rw [show (fun y => F (Fin.cons (u (x 0)) y) - G (Fin.cons (u (x 0)) y)) =
      (fun y => F (Fin.cons (u (x 0)) y)) - (fun y => G (Fin.cons (u (x 0)) y)) from rfl, this]
    simp only [Pi.sub_apply]
    abel

/-- **The prism homotopy** (`family:normal-restriction`): for any two maps `u, v : X → Y`,
`δ(P_n F) + P_{n+1}(δF) = v^*F - u^*F` on functions of `n + 1` arguments. -/
theorem prism_homotopy {X Y : Type*} (u v : X → Y) :
    ∀ (n : ℕ) (F : (Fin (n + 1) → Y) → V) (x : Fin (n + 1) → X),
      hd (prism u v n F) x + prism u v (n + 1) (hd F) x = F (v ∘ x) - F (u ∘ x)
  | 0, F, x => by
    rw [prism_zero, hd_zero, Pi.zero_apply, zero_add, prism_succ, prism_zero, Pi.zero_apply,
      sub_zero, hd_cons]
    congr 1
    rw [hd_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  | n + 1, F, x => by
    obtain ⟨a, x', rfl⟩ : ∃ a x', x = Fin.cons a x' := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    set Fa : (Fin (n + 1) → Y) → V := fun y => F (Fin.cons (u a) y) with hFa
    set Faa : (Fin n → Y) → V := fun w => Fa (Fin.cons (v a) w) with hFaa
    have ih := prism_homotopy u v n Fa x'
    -- the first term
    have h1 : hd (prism u v (n + 1) F) (Fin.cons a x') =
        prism u v (n + 1) F x' - hd Faa (v ∘ x') + hd (prism u v n Fa) x' := by
      rw [hd_cons]
      have : (fun z => prism u v (n + 1) F (Fin.cons a z)) =
          (fun z => Faa (v ∘ z)) - prism u v n Fa := by
        funext z
        simp only [prism_succ, Fin.cons_zero, Fin.tail_cons, Pi.sub_apply, hFaa, hFa,
          Fin.comp_cons]
      rw [this, hd_sub, hd_comp]
      simp only [Pi.sub_apply]
      abel
    -- the second term
    have h2 : prism u v (n + 2) (hd F) (Fin.cons a x') =
        F (v ∘ Fin.cons a x') - (Fa (v ∘ x') - hd Faa (v ∘ x')) - prism u v (n + 1) F x' +
          prism u v (n + 1) (hd Fa) x' := by
      rw [prism_succ]
      simp only [Fin.cons_zero, Fin.tail_cons]
      have e1 : hd F (Fin.cons (u a) (v ∘ Fin.cons a x')) =
          F (v ∘ Fin.cons a x') - (Fa (v ∘ x') - hd Faa (v ∘ x')) := by
        rw [hd_cons, Fin.comp_cons, hd_cons]
      have e2 : (fun y => hd F (Fin.cons (u a) y)) = F - hd Fa := by
        funext y; rw [hd_cons]; rfl
      rw [e1, e2, prism_sub]
      simp only [Pi.sub_apply]
      abel
    rw [h1, h2]
    have e3 : Fa (u ∘ x') = F (u ∘ Fin.cons a x') := by rw [Fin.comp_cons]
    have e4 : Fa (u ∘ x') =
        Fa (v ∘ x') - (hd (prism u v n Fa) x' + prism u v (n + 1) (hd Fa) x') := by
      rw [ih]; abel
    rw [← e3, e4]
    abel

/-- **`P` preserves a shared equivariance.** If `u ∘ α = β ∘ u` and `v ∘ α = β ∘ v` and
`F(β ∘ y) = M(F'(y))` for all `y`, with `M` additive, then `(P F)(α ∘ x) = M((P F')(x))`. -/
theorem prism_equivariant {X Y W : Type*} [AddCommGroup W] (u v : X → Y) (α : X → X)
    (β : Y → Y) (hu : ∀ x, u (α x) = β (u x)) (hv : ∀ x, v (α x) = β (v x)) (M : W →+ V) :
    ∀ (n : ℕ) (F : (Fin (n + 1) → Y) → V) (F' : (Fin (n + 1) → Y) → W),
      (∀ y, F (β ∘ y) = M (F' y)) → ∀ x, prism u v n F (α ∘ x) = M (prism u v n F' x)
  | 0, _, _, _, _ => by simp [prism_zero]
  | n + 1, F, F', hF, x => by
    rw [prism_succ, prism_succ, map_sub]
    have hcons : ∀ (a : Y) (z : Fin (n + 1) → Y),
        (Fin.cons (β a) (β ∘ z) : Fin (n + 2) → Y) = β ∘ Fin.cons a z := by
      intro a z; rw [Fin.comp_cons]
    congr 1
    · simp only [Function.comp_apply, hu]
      rw [show v ∘ α ∘ x = β ∘ (v ∘ x) by funext i; simp [hv], hcons, hF]
    · simp only [Function.comp_apply, hu]
      have : Fin.tail (α ∘ x) = α ∘ Fin.tail x := rfl
      rw [this]
      refine prism_equivariant u v α β hu hv M n _ _ (fun y => ?_) _
      rw [hcons, hF]

end GroupIso.Classical.P6NormRes
