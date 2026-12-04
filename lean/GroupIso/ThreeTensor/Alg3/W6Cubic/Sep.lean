import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.LinearAlgebra.Pi

/-!
# Multiplication by separating functions

A helper for the prime-field descent of `tensor:cubic-cohomology`, used for `GroupIso.W5Cubic.fp_cubic_h1_one`: an additive subgroup `S` of `X → M`
(`X` finite, `M` a `K`-module) that is closed under multiplication by the constants and by a
family of functions `X → K` separating the points of `X` is closed under multiplication by every
function `X → K` (`closed_mul_all`). The indicator of a point is a product of affine functions of
the separating family. In the descent, `X` indexes the Frobenius-twisted components of a
prime-field tensor product of `K`-spaces, and the separating functions are `r ↦ λ^{p^r}`.
-/

namespace GroupIso.W6Cubic

open scoped BigOperators

variable {X K M : Type*} [Fintype X] [DecidableEq X] [Field K] [AddCommGroup M] [Module K M]

/-- **Closure under multiplication by all functions.** -/
theorem closed_mul_all (S : AddSubgroup (X → M)) (hconst : ∀ c : K, ∀ y ∈ S, c • y ∈ S)
    (gs : Set (X → K)) (hgs : ∀ g ∈ gs, ∀ y ∈ S, (fun x => g x • y x) ∈ S)
    (hsep : ∀ x x', x ≠ x' → ∃ g ∈ gs, g x ≠ g x') :
    ∀ c : X → K, ∀ y ∈ S, (fun x => c x • y x) ∈ S := by
  let C : Set (X → K) := {c | ∀ y ∈ S, (fun x => c x • y x) ∈ S}
  have hC_const : ∀ a : K, (fun _ => a) ∈ C := fun a y hy => hconst a y hy
  have hC_add : ∀ c ∈ C, ∀ c' ∈ C, c + c' ∈ C := fun c hc c' hc' y hy => by
    have := S.add_mem (hc y hy) (hc' y hy)
    convert this using 1
    funext x
    simp [add_smul]
  have hC_mul : ∀ c ∈ C, ∀ c' ∈ C, c * c' ∈ C := fun c hc c' hc' y hy => by
    have := hc _ (hc' y hy)
    convert this using 1
    funext x
    simp [mul_smul]
  have hC_sub_const : ∀ c ∈ C, ∀ a : K, (fun x => c x - a) ∈ C := fun c hc a => by
    have := hC_add c hc _ (hC_const (-a))
    convert this using 1
    funext x
    simp [sub_eq_add_neg]
  have hC_prod : ∀ (s : Finset X) (h : X → X → K), (∀ x ∈ s, h x ∈ C) →
      (fun z => ∏ x ∈ s, h x z) ∈ C := by
    intro s h hs
    induction s using Finset.induction_on with
    | empty => simpa using hC_const 1
    | insert a s ha ih =>
      have e : (fun z => ∏ x ∈ insert a s, h x z) = h a * fun z => ∏ x ∈ s, h x z := by
        funext z
        simp [Finset.prod_insert ha]
      rw [e]
      exact hC_mul _ (hs a (Finset.mem_insert_self _ _)) _
        (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
  -- the indicator of a point
  have hδ : ∀ x₀ : X, (fun z => if z = x₀ then (1 : K) else 0) ∈ C := by
    intro x₀
    have hg : ∀ x, ∃ g : X → K, g ∈ C ∧ (x ≠ x₀ → g x₀ ≠ g x) := by
      intro x
      by_cases hx : x = x₀
      · exact ⟨fun _ => 0, hC_const 0, fun h => absurd hx h⟩
      · obtain ⟨g, hg, hne⟩ := hsep x₀ x (Ne.symm hx)
        exact ⟨g, hgs g hg, fun _ => hne⟩
    choose g hgC hgne using hg
    let h : X → X → K := fun x z => (g x z - g x x) * (g x x₀ - g x x)⁻¹
    have hh : ∀ x, h x ∈ C := fun x =>
      hC_mul _ (hC_sub_const _ (hgC x) _) _ (hC_const _)
    have e : (fun z => if z = x₀ then (1 : K) else 0) =
        fun z => ∏ x ∈ Finset.univ.erase x₀, h x z := by
      funext z
      by_cases hz : z = x₀
      · subst hz
        simp only [↓reduceIte]
        refine (Finset.prod_eq_one fun x hx => ?_).symm
        have hne := hgne x (Finset.ne_of_mem_erase hx)
        exact mul_inv_cancel₀ (sub_ne_zero.2 hne)
      · simp only [hz, ↓reduceIte]
        refine (Finset.prod_eq_zero (i := z) (Finset.mem_erase.2 ⟨hz, Finset.mem_univ _⟩) ?_).symm
        simp [h]
    rw [e]
    exact hC_prod _ h fun x _ => hh x
  intro c
  have e : c = ∑ x₀ : X, (fun _ => c x₀) * (fun z => if z = x₀ then (1 : K) else 0) := by
    funext z
    simp [Finset.sum_apply]
  have hsum : ∀ s : Finset X,
      (∑ x₀ ∈ s, (fun _ => c x₀) * (fun z => if z = x₀ then (1 : K) else 0)) ∈ C := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact hC_const 0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hC_add _ (hC_mul _ (hC_const _) _ (hδ a)) _ ih
  rw [e]
  exact hsum Finset.univ

/-- **Membership from closure.** If `S` is closed under multiplication by all functions, and
for every point `x₀` every generator `m` of `N x₀` is the `x₀`-component of an element of `S`,
then every `y` with `y x ∈ N x` for all `x` lies in `S`. -/
theorem mem_of_closed (S : AddSubgroup (X → M))
    (hS : ∀ c : X → K, ∀ y ∈ S, (fun x => c x • y x) ∈ S)
    (N : X → Submodule K M) (gens : X → Set M) (hgens : ∀ x, Submodule.span K (gens x) = N x)
    (h : ∀ x₀, ∀ m ∈ gens x₀, ∃ y ∈ S, y x₀ = m) (y : X → M) (hy : ∀ x, y x ∈ N x) :
    y ∈ S := by
  have hsingle : ∀ x₀, ∀ m ∈ N x₀, Pi.single x₀ m ∈ S := by
    intro x₀
    let Q : Submodule K M :=
      { carrier := {m | Pi.single x₀ m ∈ S}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, Pi.single_add] at *
          exact S.add_mem ha hb
        zero_mem' := by simp only [Set.mem_ofPred_eq, Pi.single_zero]; exact S.zero_mem
        smul_mem' := fun c m hm => by
          have := hS (fun _ => c) _ hm
          show Pi.single x₀ (c • m) ∈ S
          convert this using 1
          funext x
          by_cases hx : x = x₀
          · subst hx; simp
          · simp [hx] }
    have : N x₀ ≤ Q := by
      rw [← hgens, Submodule.span_le]
      intro m hm
      obtain ⟨z, hz, hzm⟩ := h x₀ m hm
      have := hS (fun x => if x = x₀ then 1 else 0) z hz
      show Pi.single x₀ m ∈ S
      convert this using 1
      funext x
      by_cases hx : x = x₀
      · subst hx; simp [hzm]
      · simp [hx]
    exact fun m hm => this hm
  rw [← Finset.univ_sum_single y]
  exact sum_mem fun x _ => hsingle x _ (hy x)

end GroupIso.W6Cubic
