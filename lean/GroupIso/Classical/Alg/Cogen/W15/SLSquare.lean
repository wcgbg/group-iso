import GroupIso.Classical.CharTwo.Squares
import GroupIso.Classical.CharTwo.BinaryAcyclic

/-!
# The special linear square models in characteristic two

A helper for `W14Cogen.factorEnvCover_alg` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:representation-reduction`), namespace
`GroupIso.W15Cogen`. The stable derived group of a linear factor is `SL_n(K)` (not `GL(n, K)`), and
the Lean statements of `family:gl-square` and `family:binary-acyclic` are made for `GL(n, K)`. The
proof of `family:representation-reduction` uses the same models for `SL_n(K)`: "On a nonorthogonal
nontrivial injective in `I_rem` use its identity map. Its first cohomology vanishes by
Lemma `family:binary-acyclic`; for special linear groups the intermediate-group assertion of
Lemma `family:finite-gl` gives the same vanishing" (`family:representation-reduction`). Over `K` of
characteristic two, `n ≥ 8`:

* `slG_eq_top_of_binary`: over `F_2`, `SL_n = GL_n`.
* `sl_square_envAlg`: the enveloping algebra of `SL_n(K)` on `T = V ⊗ V` is `End_{K[x]}(T)`
  ([BensonDoty09, Cor 4.4] for `|K| > 2`, `family:gl-square` for `|K| = 2`).
* `sl_square_models`: hence `T` and `T/A` are injective and indecomposable over it, with essential
  simple socles `A = Λ² V` and `Γ/A ≅ V^{[1]}` (`sqX_injective_models`).
* `sl_square_h1`: `H^1(SL_n(K), T) = 0` and `H^1(SL_n(K), T/A) = 0`, by the intermediate-group
  assertion of `family:finite-gl` (`family:representation-reduction`).
* `sl_pair_h1`: `H^1(SL_n(K), V^{[a], δ₁} ⊗ V^{[b], δ₂}) = 0` for all twists and duals (the
  twisted products and the adjoint module, `family:representation-reduction`), by the same assertion.
* `family_sl_square`: the four facts together.

All proved; no new citation.
-/

namespace GroupIso.W15Cogen

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

omit [Fintype K] [CharP K 2] in
/-- Over a field with two elements every invertible matrix has determinant one. -/
theorem slG_eq_top_of_binary (hK : ∀ a : K, a = 0 ∨ a = 1) : slG K n = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  show Matrix.GeneralLinearGroup.det g = 1
  apply Units.ext
  rcases hK (Matrix.GeneralLinearGroup.det g : Kˣ) with h | h
  · exact absurd h (Units.ne_zero _)
  · exact h

omit [Fintype K] in
/-- **The enveloping algebra of `SL_n(K)` on `T = V ⊗ V`** (`family:general-linear-symplectic-unitary-tensor-squares`), `n ≥ 3`: it is
`End_{K[x]}(T)`, the commutant of `x = 1 + τ`. For `|K| > 2` this is [BensonDoty09, Cor 4.4]
(`envAlg_sqRep_eq_commutant_of_large`); for `|K| = 2`, `SL_n = GL_n` and it is the binary case of
`family:gl-square` (`gl_square_envAlg_binary`). -/
theorem sl_square_envAlg (hn : 3 ≤ n) :
    envAlg (sqRep (slG K n)) = commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) := by
  by_cases hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1
  · exact envAlg_sqRep_eq_commutant_of_large hK (slG K n) (Or.inr rfl)
  · push Not at hK
    have hK' : ∀ a : K, a = 0 ∨ a = 1 := fun a => (em (a = 0)).imp id (hK a)
    rw [slG_eq_top_of_binary hK']
    exact gl_square_envAlg_binary hK' hn

omit [Fintype K] in
/-- **The injective models of `SL_n(K)` on `T`** (`family:general-linear-symplectic-unitary-tensor-squares`), `n ≥ 3`: `T` and
`T/A = Sym² V` are injective and indecomposable over the enveloping algebra, every nonzero
invariant subspace of `T` contains `A`, and every invariant subspace strictly above `A` contains
`Γ` (`sqX_injective_models` with `sl_square_envAlg`). -/
theorem sl_square_models (hn : 3 ≤ n) :
    let ρ := sqRep (slG K n)
    IsAInjectiveK ρ ρ ⊤ ⊥ ∧ IsAInjectiveK ρ ρ ⊤ altSub ∧
    IsIndecK ρ ⊤ ⊥ ∧ IsIndecK ρ ⊤ altSub ∧
    (∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, ρ g x ∈ X) → X ≠ ⊥ →
      altSub ≤ X) ∧
    (∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, ρ g x ∈ X) → altSub < X →
      symSub ≤ X) :=
  sqX_injective_models (sqRep (slG K n)) hn (sl_square_envAlg hn)

/-- **`H^1(SL_n(K), V^{[a], δ₁} ⊗ V^{[b], δ₂}) = 0`** (`family:representation-reduction`), `n ≥ 8`: for all
Frobenius twists and duals (in particular the twisted products and the adjoint module `V ⊗ V^*`), in
the matrix coordinates `X ↦ A X Bᵀ`, by the intermediate-group assertion of `family:finite-gl`. -/
theorem sl_pair_h1 (hn : 8 ≤ n) (a b : ℕ) (d₁ d₂ : Bool) :
    H1Zero (Cited.matPairRep ((twistDualHom 2 n a d₁).comp (slG K n).subtype)
      ((twistDualHom 2 n b d₂).comp (slG K n).subtype)) :=
  h1Zero_matPairRep_of_glTensorRep (slG K n).subtype a b d₁ d₂
    ((family_finite_gl (p := 2) n hn (slG K n) le_rfl).1 _ (by simp))

/-- **`H^1(SL_n(K), T) = 0` and `H^1(SL_n(K), T/A) = 0`** (`family:representation-reduction`), `n ≥ 8`: the
intermediate-group assertion of `family:finite-gl` for `V ⊗ V` and for `Sym² V = T/A`. -/
theorem sl_square_h1 (hn : 8 ≤ n) :
    H1Zero (sqRep (slG K n)) ∧
      H1QuotZero (sqRep (slG K n)) ⊤ (altSub (K := K) (n := n)).toAddSubgroup := by
  have hT := sl_pair_h1 (K := K) hn 0 0 false false
  have hA := h1QuotZero_altSub_of_symSqRep (slG K n).subtype
    ((family_finite_gl (p := 2) n hn (slG K n) le_rfl).2 0).1
  have hrep : ∀ g X, Cited.matPairRep ((twistDualHom 2 n 0 false).comp (slG K n).subtype)
      ((twistDualHom 2 n 0 false).comp (slG K n).subtype) g X = sqRep (slG K n) g X := by
    intro g X
    simp only [Cited.matPairRep_apply, MonoidHom.comp_apply, twistDualHom_zero_false]
    rfl
  have hrep' : ∀ g X, Cited.matPairRep (slG K n).subtype (slG K n).subtype g X =
      sqRep (slG K n) g X := fun g X => rfl
  exact ⟨(h1QuotZero_congr _ _ hrep _ _).1 hT, (h1QuotZero_congr _ _ hrep' _ _).1 hA⟩

/-- **The special linear square models** (`family:general-linear-symplectic-unitary-tensor-squares`, `family:representation-reduction`), `p = 2`, `n ≥ 8`: the
enveloping algebra of `SL_n(K)` on `T = V ⊗ V` is `End_{K[x]}(T)`; `T` and `T/A` are injective and
indecomposable over it, with essential simple socles `A` and `Γ/A`; and their first cohomology
vanishes. This is the special linear analogue of `family_gl_square` and of the general linear
clauses of `family_binary_acyclic`. -/
theorem family_sl_square (hn : 8 ≤ n) :
    let ρ := sqRep (slG K n)
    envAlg ρ = commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) ∧
    IsAInjectiveK ρ ρ ⊤ ⊥ ∧ IsAInjectiveK ρ ρ ⊤ altSub ∧
    IsIndecK ρ ⊤ ⊥ ∧ IsIndecK ρ ⊤ altSub ∧
    (∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, ρ g x ∈ X) → X ≠ ⊥ →
      altSub ≤ X) ∧
    (∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, ρ g x ∈ X) → altSub < X →
      symSub ≤ X) ∧
    H1Zero ρ ∧ H1QuotZero ρ ⊤ (altSub (K := K) (n := n)).toAddSubgroup :=
  by
  intro ρ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sl_square_models (K := K) (n := n) (by omega)
  exact ⟨sl_square_envAlg (by omega), h1, h2, h3, h4, h5, h6, sl_square_h1 hn⟩

end GroupIso.W15Cogen
