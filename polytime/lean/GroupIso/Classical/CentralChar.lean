import GroupIso.Classical.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Coprime.Basic

/-!
# Separation of composition factors by a central character

An elementary tool for the P1 obligation recorded in `Cited/Structural/SteinbergLectures.lean`
("Separations that are not axioms"): the `Z`-components of the odd-dimensional unitary Levi
`GL_m(K) × U_1` (`family:su-square`: `E ⊗ Z`, `F ⊗ Z`, `Z ⊗ Z`) and of the non-split orthogonal
Levi `GL_m(K) × T_0` (`family:orthogonal-density`: grades one and three) are separated from the other
Levi components by the action of the torus factor, which is trivial on `E` and `F = E^{\bar *}`
and nontrivial on `Z`.

* `compDisjoint_of_coprime_aeval`: if a single group element `z` is killed on `U` by a polynomial
  `P` and on `U'` by a polynomial `Q` coprime to `P`, then `U` and `U'` are composition-disjoint.
  For the non-split orthogonal Levi, a generator of `T_0` (order `q + 1`) acts on the grades one
  and three with minimal polynomial dividing `X² - (ζ + ζ⁻¹) X + 1`, `ζ ≠ 1`, and trivially on the
  extreme grades (`Q = X - 1`).
* `compDisjoint_of_scalar`: the scalar case (`z` acts by `c` on `U` and by `c' ≠ c` on `U'`), for
  the unitary Levi, where `U_1` acts on the one-dimensional `Z` by a scalar.

Both are proved.
-/

namespace GroupIso.Classical

open Polynomial

variable {k G W W' : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W] [AddCommGroup W']
  [Module k W']

/-- A map that is equivariant modulo `P'` on an invariant `N` is also equivariant modulo `P'` for
every polynomial in one group element. -/
theorem aeval_equivariant_mod (ρ : Representation k G W) (ρ' : Representation k G W')
    (N : Submodule k W) (P' : Submodule k W') (f : W →ₗ[k] W') (z : G)
    (hN : ∀ x ∈ N, ρ z x ∈ N) (hP' : ∀ y ∈ P', ρ' z y ∈ P')
    (hf : ∀ x ∈ N, f (ρ z x) - ρ' z (f x) ∈ P') (R : k[X]) :
    ∀ x ∈ N, f (aeval (ρ z) R x) - aeval (ρ' z) R (f x) ∈ P' := by
  -- powers first
  have hpow : ∀ m : ℕ, ∀ x ∈ N, f ((ρ z ^ m) x) - (ρ' z ^ m) (f x) ∈ P' := by
    intro m
    induction m with
    | zero => intro x _; simp
    | succ m ih =>
      intro x hx
      have hPm : ∀ y ∈ P', (ρ' z ^ m) y ∈ P' := by
        intro y hy
        clear ih
        induction m generalizing y with
        | zero => simpa using hy
        | succ l ihl =>
          rw [pow_succ, mul_apply_eq_comp]
          exact ihl _ (hP' y hy)
      have e : f ((ρ z ^ (m + 1)) x) - (ρ' z ^ (m + 1)) (f x) =
          (f ((ρ z ^ m) (ρ z x)) - (ρ' z ^ m) (f (ρ z x))) +
            (ρ' z ^ m) (f (ρ z x) - ρ' z (f x)) := by
        rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, map_sub]
        abel
      rw [e]
      exact P'.add_mem (ih _ (hN x hx)) (hPm _ (hf x hx))
  intro x hx
  rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    ← Finset.sum_sub_distrib]
  refine P'.sum_mem fun m _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub]
  exact P'.smul_mem _ (hpow m x hx)

/-- A polynomial in an invariant-preserving endomorphism preserves the invariant subspace. -/
theorem aeval_mem_of_inv (T : Module.End k W') (P' : Submodule k W') (hP' : ∀ y ∈ P', T y ∈ P')
    (R : k[X]) : ∀ y ∈ P', aeval T R y ∈ P' := by
  have hpow : ∀ m : ℕ, ∀ y ∈ P', (T ^ m) y ∈ P' := by
    intro m
    induction m with
    | zero => intro y hy; simpa using hy
    | succ m ih =>
      intro y hy
      rw [pow_succ, mul_apply_eq_comp]
      exact ih _ (hP' y hy)
  intro y hy
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  exact P'.sum_mem fun m _ => by
    rw [LinearMap.smul_apply]
    exact P'.smul_mem _ (hpow m y hy)

/-- **Separation by coprime polynomials in one group element.** If `P(ρ(z))` vanishes on `U` and
`Q(ρ'(z))` vanishes on `U'`, with `P` and `Q` coprime, then no simple subquotient of `U` is
isomorphic to a simple subquotient of `U'`. Used for the `Z`-components of the odd-dimensional
unitary and non-split orthogonal Levis (`family:su-square`, `family:orthogonal-density`). -/
theorem compDisjoint_of_coprime_aeval (ρ : Representation k G W) (ρ' : Representation k G W')
    (U : Submodule k W) (U' : Submodule k W') (z : G) (P Q : k[X]) (hPQ : IsCoprime P Q)
    (hP : ∀ x ∈ U, aeval (ρ z) P x = 0) (hQ : ∀ y ∈ U', aeval (ρ' z) Q y = 0) :
    CompDisjoint ρ U ρ' U' := by
  rintro N Pn N' P' hNU hNU2 hs hs' ⟨f, hfN, hfP, -, hfeq⟩
  obtain ⟨x, hxN, hxP⟩ := IsConcreteLE.exists_of_lt hs.le
  apply hxP
  rw [← hfP x hxN]
  -- `P(ρ'(z)) f(x) ∈ P'` and `Q(ρ'(z)) f(x) = 0`
  have h1 : aeval (ρ' z) P (f x) ∈ P' := by
    have := aeval_equivariant_mod ρ ρ' N P' f z (hs.invN z) (hs'.invP z) (hfeq z) P x hxN
    rwa [hP x (hNU hxN), map_zero, zero_sub, neg_mem_iff] at this
  have h2 : aeval (ρ' z) Q (f x) = 0 := hQ _ (hNU2 (hfN x hxN))
  obtain ⟨a, b, hab⟩ := hPQ
  have e : f x = aeval (ρ' z) a (aeval (ρ' z) P (f x)) + aeval (ρ' z) b (aeval (ρ' z) Q (f x)) := by
    have := congrArg (fun R => aeval (ρ' z) R (f x)) hab
    simp only [map_add, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
      one_apply_eq_self] at this
    exact this.symm
  rw [e, h2, map_zero, add_zero]
  exact aeval_mem_of_inv (ρ' z) P' (hs'.invP z) a _ h1

/-- **Separation by a central character**, scalar case: if `z` acts on `U` by `c` and on `U'` by
`c' ≠ c`, then `U` and `U'` are composition-disjoint (`family:su-square`: `U_1` acts on the
one-dimensional `Z` of the odd-dimensional unitary Levi by a scalar, trivially on `E` and `F`). -/
theorem compDisjoint_of_scalar (ρ : Representation k G W) (ρ' : Representation k G W')
    (U : Submodule k W) (U' : Submodule k W') (z : G) (c c' : k) (hc : c ≠ c')
    (hz : ∀ x ∈ U, ρ z x = c • x) (hz' : ∀ y ∈ U', ρ' z y = c' • y) :
    CompDisjoint ρ U ρ' U' := by
  refine compDisjoint_of_coprime_aeval ρ ρ' U U' z (X - C c) (X - C c') ?_ (fun x hx => ?_)
    (fun y hy => ?_)
  · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hc).isUnit
  · simp [hz x hx]
  · simp [hz' y hy]

end GroupIso.Classical
