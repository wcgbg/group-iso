import GroupIso.Classical.OddChar
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import GroupIso.Cited.Textbook.Taylor92
import GroupIso.Classical.Cocycles
import Mathlib.FieldTheory.Finite.Basic
import GroupIso.Cited.Structural.BensonDoty09
import GroupIso.Cited.Structural.DipperDotyHu
import GroupIso.Classical.BinaryTransport
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import GroupIso.Classical.QuadSing

/-!
# Characteristic two

Appendix C.4, `app:classical-char2` (the cubic results of `family:char2-invariant-tools` and `family:cohomology-cubic-pairing-quotients` are in
`Pairing.lean`):

* **`family:binary-adjoint`**: `family_binary_adjoint`, proved using
  `binary_adjoint_chainProps`, `binary_adjoint_jointChainAlgebra` and
  `chainInjectives_of_jointChainAlgebra`.
* **`family:gl-square`**: `family_gl_square`, proved from the binary case
  `gl_square_envAlg_binary` and the injective models `sqX_injective_models`. For `|K| > 2`, `envAlg_sqRep_eq_commutant_of_large` computes the
  enveloping algebra from [BensonDoty09]. `gammaModA_equiv` (proved) identifies `Γ/A ≅ V^{[1]}`.
* **`family:sp-square`**: `family_sp_square`, proved from `sp_square_envAlg_of_cited` and
  `spG_perfect`, with `family_augmentation_descent` for the prime-field
  assertion; the coordinate transports `sqHom_equivariant`, `sqHom_twist_noCommon`,
  `sp_square_envFp_transport` and the relations `x² = y² = xy = yx = 0` (`sp_square_relations`) are
  proved.
* **`family:sp-injectives`**: `family_sp_injectives`, proved from the first assertion of
  `family:sp-square` (`sp_square_envAlg`, i.e. `sp_square_envAlg_of_cited`) and
  `sp_injective_models`.
* **`family:su-square`**: `family_su_square`, proved from `su_square_contains_sl`,
  `su_square_scalars`, `sqX_injective_models` and `family_derived_transfer`.
* **`family:unitary-h1-transfer`**: `family_unitary_h1_transfer`.
* **`family:binary-acyclic`**: `family_binary_acyclic`, proved using
  `u_twist_pair_h1`, `su_h1_of_u_h1`, `su_adjoint_h1`, `su_twist_adjoint_h1` and `sp_square_h1`,
  with `family_finite_gl` and `family_trivial_h2`. This includes the
  general-linear tensor squares (from `ffss99_gl_h1_short` through the coordinate transports of
  `BinaryTransport.lean`), `u_square_h1`, `su_square_h1` (from `u_square_h1`, `su_h1_of_u_h1`,
  `u_twist_pair_h1`), `su_hermitian_h1`, `ellMat_sqRep_spG`, and the symplectic injectives
  `sp_injectives_h1` (from `sp_square_h1`), including the additional `I_0` case.
* **`family:orthogonal-h1`**: `family_orthogonal_h1`.
* **`family:orthogonal-density`**: `family_orthogonal_density`.
* **`family:dickson`**: `family_dickson`.
* **`family:orthogonal-image`**: `family_orthogonal_image`.
* **`family:orthogonal-projection`**: `family_orthogonal_projection`.
* **`family:binary-images`**: `family_binary_images`.

Dual right ideals of the enveloping algebras are identified by equation
`family:dual-right-evaluation` (`Duality.lean` for the idempotent `1`).

Cited inputs: degree-two Schur–Weyl duality `GroupIso.Cited.bensonDoty09_schurWeyl_two`
(`family:gl-square`, `family:su-square`) and its symplectic form
`GroupIso.Cited.dipperDotyHu_sp_schurWeyl_two` (`family:sp-square`); the cohomology of finite general
linear groups `ffss99_gl_h1_short` and perfectness `steinberg81_derived_perfect_centralExt_split`
(`family:binary-acyclic`, `family:binary-adjoint`); in derived form, the adjoint
constituent `guralnickTiep05_adjoint_absIrred` (`family:binary-adjoint`) and Steinberg's theorems
`steinberg_twistProduct_absIrred`, `steinberg_eqTwist_disjoint`,
`steinberg_leviSquare_disjoint`, `steinberg_spSquare_twist_disjoint` (the square, adjoint and
orthogonal lemmas and `family:binary-images`). `family:orthogonal-density` cites only the standard
root-subgroup descriptions of [Taylor92, Ch. 11] (`family:orthogonal-statements`); its argument (`family:orthogonal-density`) is the
paper's own, with the Levi projections from `steinberg_leviSquare_disjoint`.

Coordinates: `T = V ⊗ V ≅ Mat(n, K)` with `g · X = g X gᵀ`, `x = 1 + τ` (`sqX`), `A = im x`
(`altSub`), `Γ = ker x` (`symSub`), and for a form with Gram matrix `J`: `ω = J⁻¹` (`omegaMat`),
`ℓ` (`ellMat`), `y(t) = ℓ(x t) ω` (`yOp`).
-/

namespace GroupIso.Classical

open Matrix

section Common

variable {K : Type*} [Field K] {n : ℕ}

/-- The action `X ↦ g X gᵀ` of a subgroup of `GL(n, K)` on `T = V ⊗ V ≅ Mat(n, K)`. -/
noncomputable def sqRep (G : Subgroup (GL (Fin n) K)) :
    Representation K G (Matrix (Fin n) (Fin n) K) where
  toFun g :=
    { toFun := fun X => ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  map_one' := by ext X : 1; simp
  map_mul' g h := by ext X : 1; simp [Matrix.mul_assoc, Matrix.transpose_mul]

/-- The commutant `{a : a s = s a for all s ∈ S}` (e.g. `End_{K[x]}(T)`, `End_C(T)`). -/
def commutant {W : Type*} [AddCommGroup W] [Module K W] (S : Set (Module.End K W)) :
    Submodule K (Module.End K W) where
  carrier := {a | ∀ s ∈ S, a * s = s * a}
  add_mem' ha hb s hs := by rw [add_mul, mul_add, ha s hs, hb s hs]
  zero_mem' s _ := by simp
  smul_mem' c a ha s hs := by rw [smul_mul_assoc, mul_smul_comm, ha s hs]

/-- The operator `y(t) = ℓ(x t) ω` of `family:sp-square`. -/
noncomputable def yOp (J : Matrix (Fin n) (Fin n) K) : Module.End K (Matrix (Fin n) (Fin n) K) :=
  (LinearMap.toSpanSingleton K _ (omegaMat J)).comp ((ellMat J).comp sqX)

/-- `N/P` is injective over the `K`-algebra spanned by `ρA(G)`: for every `K[G]`-module `U` on
which `G` acts through that algebra, maps from submodules of `U` to `N/P` extend to `U`. -/
def IsAInjectiveK {G W WA : Type*} [Group G] [AddCommGroup W] [Module K W] [AddCommGroup WA]
    [Module K WA] (ρA : Representation K G WA) (ρ : Representation K G W) (N P : Submodule K W) :
    Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module K U] (σ : Representation K G U),
    (∀ c : G →₀ K, (c.sum fun g k => k • ρA g) = 0 → (c.sum fun g k => k • σ g) = 0) →
    ∀ (U₀ : Submodule K U), (∀ g, ∀ u ∈ U₀, σ g u ∈ U₀) → ∀ f : U →ₗ[K] W, (∀ u ∈ U₀, f u ∈ N) →
      (∀ g, ∀ u ∈ U₀, f (σ g u) - ρ g (f u) ∈ P) →
      ∃ f' : U →ₗ[K] W, (∀ u, f' u ∈ N) ∧ (∀ g u, f' (σ g u) - ρ g (f' u) ∈ P) ∧
        ∀ u ∈ U₀, f' u - f u ∈ P

/-- `N/P` is indecomposable: it is nonzero and has no decomposition into two nonzero invariant
subquotients `N₁/P ⊕ N₂/P`. -/
def IsIndecK {G W : Type*} [Group G] [AddCommGroup W] [Module K W] (ρ : Representation K G W)
    (N P : Submodule K W) : Prop :=
  P < N ∧ ∀ N₁ N₂ : Submodule K W, P ≤ N₁ → P ≤ N₂ → (∀ g, ∀ x ∈ N₁, ρ g x ∈ N₁) →
    (∀ g, ∀ x ∈ N₂, ρ g x ∈ N₂) → N₁ ⊓ N₂ = P → N₁ ⊔ N₂ = N → N₁ = P ∨ N₂ = P

/-- The direct sum of two representations. -/
def prodRep {k G W W' : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]
    [AddCommGroup W'] [Module k W'] (ρ : Representation k G W) (ρ' : Representation k G W') :
    Representation k G (W × W') where
  toFun g := (ρ g).prodMap (ρ' g)
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp

/-- The diagonal action on `T ⊕ T`. -/
noncomputable def sqRep2 (G : Subgroup (GL (Fin n) K)) :
    Representation K G (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) where
  toFun g := (sqRep G g).prodMap (sqRep G g)
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp

end Common

end GroupIso.Classical
