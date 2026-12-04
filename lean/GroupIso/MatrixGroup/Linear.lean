import GroupIso.MatrixGroup.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Linear vocabulary for §5

`matrix:step-1-invariant-subspaces-imprimitive-systems`, `matrix:step-2-large-local-components-diagonal-links`: invariant subspaces, invariant composition flags, linear imprimitivity
systems and linear primitivity, the fully deleted permutation module, classical groups and
standard modules.

A matrix group is a subgroup `H ≤ GL(V)` (`GLin K V`), acting on `V` by evaluation. Quotients
`U/L` of invariant subspaces are handled *relatively*: a subspace of `U/L` is a subspace `W` with
`L ≤ W ≤ U`. This avoids quotient types in the statements.

* `IsInvariant`, `IsIrreducibleRel`, `IsCompositionFlag`, `gradedKer` (`matrix:step-1-invariant-subspaces-imprimitive-systems`).
* `IsDecompRel`, `IsPermutedBy`, `IsLinearlyPrimitiveRel` (`matrix:step-1-invariant-subspaces-imprimitive-systems`).
* `stabSub`, `blockKer`: the stabiliser of a block `U/L` and the kernel of its action.
* `augSub`, `constSub`, `IsFullyDeletedModule` (`matrix:step-1-invariant-subspaces-imprimitive-systems`).
* `IsClassicalMatrixGroup`, `IsClassicalNatural`, `IsStandardModule` (`matrix:step-1-invariant-subspaces-imprimitive-systems`, `matrix:step-2-large-local-components-diagonal-links`).
-/

namespace GroupIso.MatrixGroup

open Matrix

/-- The general linear group of a vector space. -/
abbrev GLin (K V : Type*) [Semiring K] [AddCommMonoid V] [Module K V] :=
  LinearMap.GeneralLinearGroup K V

section Subspaces

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- `U` is invariant under every element of `S`. -/
def IsInvariant (S : Subgroup (GLin K V)) (U : Submodule K V) : Prop :=
  ∀ h ∈ S, ∀ v ∈ U, (h : V →ₗ[K] V) v ∈ U

/-- `U/L` is irreducible under `S`: there is no `S`-invariant subspace strictly between. -/
def IsIrreducibleRel (S : Subgroup (GLin K V)) (L U : Submodule K V) : Prop :=
  L < U ∧ ∀ W : Submodule K V, IsInvariant S W → L ≤ W → W ≤ U → W = L ∨ W = U

/-- **Invariant composition flag** (`matrix:step-1-invariant-subspaces-imprimitive-systems`): `0 = F 0 < F 1 < ⋯ < F ℓ = V`,
invariant, with irreducible successive quotients. -/
structure IsCompositionFlag (S : Subgroup (GLin K V)) (ℓ : ℕ) (F : ℕ → Submodule K V) :
    Prop where
  zero : F 0 = ⊥
  top : F ℓ = ⊤
  invariant : ∀ i ≤ ℓ, IsInvariant S (F i)
  irreducible : ∀ i < ℓ, IsIrreducibleRel S (F i) (F (i + 1))

/-- The kernel of the action of `S` on the associated graded space `⊕ F (i+1) / F i`. -/
def gradedKer (S : Subgroup (GLin K V)) (ℓ : ℕ) (F : ℕ → Submodule K V) : Set S :=
  {h | ∀ i < ℓ, ∀ v ∈ F (i + 1), ((h : GLin K V) : V →ₗ[K] V) v - v ∈ F i}

/-- A direct-sum decomposition of `U/L` into the nonzero summands `Y a / L`. -/
def IsDecompRel {k : ℕ} (L U : Submodule K V) (Y : Fin k → Submodule K V) : Prop :=
  (∀ a, L < Y a ∧ Y a ≤ U) ∧ (L ⊔ ⨆ a, Y a) = U ∧
    ∀ a, Y a ⊓ (L ⊔ ⨆ (b : Fin k) (_ : b ≠ a), Y b) = L

/-- Every element of `S` permutes the subspaces `Y a`. -/
def IsPermutedBy (S : Subgroup (GLin K V)) {k : ℕ} (Y : Fin k → Submodule K V) : Prop :=
  ∀ h ∈ S, ∀ a, ∃ b, (Y a).map (h : V →ₗ[K] V) = Y b

/-- `S` permutes the subspaces `Y a` transitively. -/
def IsTransitiveOn (S : Subgroup (GLin K V)) {k : ℕ} (Y : Fin k → Submodule K V) : Prop :=
  ∀ a b, ∃ h ∈ S, (Y a).map (h : V →ₗ[K] V) = Y b

/-- **Linear primitivity** (`matrix:step-1-invariant-subspaces-imprimitive-systems`): `U/L` is irreducible under `S` and has no
linear imprimitivity system, i.e. no decomposition into `k ≥ 2` nonzero summands permuted by
`S`. -/
def IsLinearlyPrimitiveRel (S : Subgroup (GLin K V)) (L U : Submodule K V) : Prop :=
  IsIrreducibleRel S L U ∧
    ∀ k, 2 ≤ k → ∀ Y : Fin k → Submodule K V, IsDecompRel L U Y → ¬ IsPermutedBy S Y

theorem map_mul_eq (g h : GLin K V) (U : Submodule K V) :
    U.map ((g * h : GLin K V) : V →ₗ[K] V) = (U.map (h : V →ₗ[K] V)).map (g : V →ₗ[K] V) := by
  rw [Units.val_mul, Module.End.mul_eq_comp, Submodule.map_comp]

theorem map_one_eq (U : Submodule K V) : U.map ((1 : GLin K V) : V →ₗ[K] V) = U := by
  rw [Units.val_one, Module.End.one_eq_id, Submodule.map_id]

theorem map_inv_eq {h : GLin K V} {U : Submodule K V} (hU : U.map (h : V →ₗ[K] V) = U) :
    U.map ((h⁻¹ : GLin K V) : V →ₗ[K] V) = U := by
  conv_lhs => rw [← hU]
  rw [← map_mul_eq, inv_mul_cancel, map_one_eq]

/-- The stabiliser in `S` of a subspace. -/
def stabSub (S : Subgroup (GLin K V)) (U : Submodule K V) : Subgroup (GLin K V) where
  carrier := {h | h ∈ S ∧ U.map (h : V →ₗ[K] V) = U}
  one_mem' := ⟨S.one_mem, map_one_eq U⟩
  mul_mem' := fun {g h} hg hh => ⟨S.mul_mem hg.1 hh.1, by rw [map_mul_eq, hh.2, hg.2]⟩
  inv_mem' := fun {h} hh => ⟨S.inv_mem hh.1, map_inv_eq hh.2⟩

/-- The kernel of the action of the stabiliser of the block `U/L` on that block. -/
def blockKer (S : Subgroup (GLin K V)) (L U : Submodule K V) : Subgroup (GLin K V) where
  carrier := {h | h ∈ S ∧ U.map (h : V →ₗ[K] V) = U ∧ L.map (h : V →ₗ[K] V) = L ∧
    ∀ u ∈ U, (h : V →ₗ[K] V) u - u ∈ L}
  one_mem' := ⟨S.one_mem, map_one_eq U, map_one_eq L, fun u _ => by simp⟩
  mul_mem' := fun {g h} hg hh => by
    refine ⟨S.mul_mem hg.1 hh.1, by rw [map_mul_eq, hh.2.1, hg.2.1],
      by rw [map_mul_eq, hh.2.2.1, hg.2.2.1], fun u hu => ?_⟩
    have h1 := hh.2.2.2 u hu
    have h2 := hg.2.2.2 u hu
    have h3 : (g : V →ₗ[K] V) ((h : V →ₗ[K] V) u - u) ∈ L := by
      rw [← hg.2.2.1]; exact Submodule.mem_map_of_mem h1
    have : ((g * h : GLin K V) : V →ₗ[K] V) u - u =
        (g : V →ₗ[K] V) ((h : V →ₗ[K] V) u - u) + ((g : V →ₗ[K] V) u - u) := by
      rw [Units.val_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, map_sub]; abel
    rw [this]; exact L.add_mem h3 h2
  inv_mem' := fun {h} hh => by
    refine ⟨S.inv_mem hh.1, map_inv_eq hh.2.1, map_inv_eq hh.2.2.1, fun u hu => ?_⟩
    have hu' : ((h⁻¹ : GLin K V) : V →ₗ[K] V) u ∈ U := by
      rw [← map_inv_eq hh.2.1]; exact Submodule.mem_map_of_mem hu
    have h1 := hh.2.2.2 _ hu'
    have e : (h : V →ₗ[K] V) (((h⁻¹ : GLin K V) : V →ₗ[K] V) u) = u := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Module.End.one_eq_id, LinearMap.id_apply]
    rw [e] at h1
    rw [← neg_sub]; exact L.neg_mem h1

end Subspaces

/-! ## The fully deleted permutation module -/

section FullyDeleted

variable (K : Type*) [CommRing K] (m : ℕ)

/-- The sum-zero subspace `P_aug = {x : Σ xᵢ = 0}` of `K^m`. -/
def augSub : Submodule K (Fin m → K) :=
  LinearMap.ker (∑ i : Fin m, LinearMap.proj i)

/-- The constant vectors `K·(1, …, 1)`. -/
def constSub : Submodule K (Fin m → K) :=
  K ∙ (fun _ => (1 : K))

/-- The permutation action of `Sym(m)` on `K^m`: `(σ x)_i = x_{σ⁻¹ i}`. -/
def permLin (σ : Equiv.Perm (Fin m)) : (Fin m → K) →ₗ[K] (Fin m → K) :=
  LinearMap.funLeft K K σ.symm

end FullyDeleted

/-- **The fully deleted permutation module** (`matrix:step-1-invariant-subspaces-imprimitive-systems`). The group `S` acts on `X`
(through `ρ`) as the fully deleted permutation module `U_m = P_aug/(P_aug ∩ K·1)` of `Alt_m`:
there are an isomorphism `ι : S ≅ Alt_m` and a linear map `π : K^m → X` mapping `P_aug` onto `X`
with kernel `P_aug ∩ K·1` there, and intertwining the actions on `P_aug`. -/
def IsFullyDeletedModule {K : Type*} [CommRing K] {S X : Type*} [Group S] [AddCommGroup X]
    [Module K X] (ρ : S →* (X →ₗ[K] X)) (m : ℕ) : Prop :=
  ∃ ι : S ≃* alternatingGroup (Fin m), ∃ π : (Fin m → K) →ₗ[K] X,
    (augSub K m).map π = ⊤ ∧ augSub K m ⊓ LinearMap.ker π = augSub K m ⊓ constSub K m ∧
    ∀ s : S, ∀ x ∈ augSub K m, π (permLin K m (ι s : Equiv.Perm (Fin m)) x) = ρ s (π x)


/-! ## Classical groups and standard modules -/

section Classical

variable {K : Type*} [CommRing K] {a : ℕ}

/-- The quadratic form `x ↦ xᵀ Q x`. -/
def quadForm (Q : Matrix (Fin a) (Fin a) K) (x : Fin a → K) : K := x ⬝ᵥ Q *ᵥ x

/-- The isometry group of a quadratic form. -/
def orthSub (Q : Matrix (Fin a) (Fin a) K) : Subgroup (GL (Fin a) K) where
  carrier := {g | ∀ x, quadForm Q ((g : Matrix (Fin a) (Fin a) K) *ᵥ x) = quadForm Q x}
  one_mem' := fun x => by simp
  mul_mem' := fun {g h} hg hh x => by
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hg, hh]
  inv_mem' := fun {g} hg x => by
    have := hg (((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ x)
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec, eq_comm] at this

/-- A subspace of dimension at least `w` on which the bilinear form `B(x, y) = σ(x)ᵀ B y`
vanishes (Witt index at least `w`). -/
def HasIsotropic (σ : K →+* K) (B : Matrix (Fin a) (Fin a) K) (w : ℕ) : Prop :=
  ∃ U : Submodule K (Fin a → K), w ≤ Module.finrank K U ∧
    ∀ x ∈ U, ∀ y ∈ U, (fun i => σ (x i)) ⬝ᵥ B *ᵥ y = 0

/-- **Classical groups** in natural coordinates (`matrix:step-1-invariant-subspaces-imprimitive-systems`, `matrix:step-2-large-local-components-diagonal-links`, `matrix:local-structural-input-its-construction`):
`T ≤ GL(a, K)` is `SL_a(K)`, a symplectic group `Sp_a(K, B)`, a special unitary group
`SU_a(K/K₀, B)` or an orthogonal group `Ω_a(K, Q)` (the derived group of the isometry group of a
quadratic form whose polar form is nondegenerate; in characteristic `2` this forces even
dimension). The forms are nondegenerate, of Witt index at least `w`, and `a ≥ a₀`. With
`a₀ = 64`, `w = 32` this is the stable range of `matrix:step-2-large-local-components-diagonal-links`. -/
def IsClassicalMatrixGroup (a₀ w : ℕ) (T : Subgroup (GL (Fin a) K)) : Prop :=
  a₀ ≤ a ∧
  ((T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1} ∨
   (∃ B : Matrix (Fin a) (Fin a) K, IsUnit B.det ∧ Bᵀ = -B ∧ (∀ i, B i i = 0) ∧
      HasIsotropic (RingHom.id K) B w ∧
      (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K)ᵀ * B * g = B}) ∨
   (∃ σ : K ≃+* K, σ ≠ RingEquiv.refl K ∧ σ.trans σ = RingEquiv.refl K ∧
      ∃ B : Matrix (Fin a) (Fin a) K, IsUnit B.det ∧ (B.map σ)ᵀ = B ∧
      HasIsotropic (σ : K →+* K) B w ∧
      (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1 ∧
        ((g : Matrix (Fin a) (Fin a) K).map σ)ᵀ * B * g = B}) ∨
   (∃ Q : Matrix (Fin a) (Fin a) K, IsUnit (Q + Qᵀ).det ∧
      (∃ U : Submodule K (Fin a → K), w ≤ Module.finrank K U ∧ ∀ x ∈ U, quadForm Q x = 0) ∧
      T = ⁅orthSub Q, orthSub Q⁆))

end Classical

section Standard

variable {p : ℕ} {S X : Type*} [Group S] [AddCommGroup X] [Module (ZMod p) X]

/-- `S` acts on `X` (through `ρ`) as a classical group on its natural module over a finite field
`K` of characteristic `p`, viewed over `F_p` (`matrix:step-1-invariant-subspaces-imprimitive-systems`): there is an `F_p`-linear
isomorphism `e : X ≅ K^a` conjugating every `ρ s` to a `K`-linear map, and the group of these
`K`-linear maps is classical (with the bounds `a₀`, `w`). -/
def IsClassicalNatural (a₀ w : ℕ) (ρ : S →* (X →ₗ[ZMod p] X)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod p) K) (a : ℕ)
    (e : X ≃ₗ[ZMod p] (Fin a → K)) (T : Subgroup (GL (Fin a) K)),
    IsClassicalMatrixGroup a₀ w T ∧
    (∀ s : S, ∃ g ∈ T, ∀ y, e (ρ s (e.symm y)) = (g : Matrix (Fin a) (Fin a) K) *ᵥ y) ∧
    ∀ g ∈ T, ∃ s : S, ∀ y, e (ρ s (e.symm y)) = (g : Matrix (Fin a) (Fin a) K) *ᵥ y

/-- **Standard module** (`matrix:step-1-invariant-subspaces-imprimitive-systems`): a natural module of a classical group in
characteristic `p` (over its defining field, restricted to `F_p`), or the fully deleted
permutation module of an alternating group over `F_p`. -/
def IsStandardModule (ρ : S →* (X →ₗ[ZMod p] X)) : Prop :=
  IsClassicalNatural 0 0 ρ ∨ ∃ m, IsFullyDeletedModule ρ m

end Standard

end GroupIso.MatrixGroup
