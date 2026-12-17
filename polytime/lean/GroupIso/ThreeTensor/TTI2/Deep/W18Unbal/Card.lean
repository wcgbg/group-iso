import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Matrices commuting with a division subalgebra

An elementary counting fact for `W17Unbal.pair_field_dim` (`tensor:paired-pair-larger-unpaired-argument`, `tensor:g7-unbalanced-pairing`): if `𝕂` is a
subalgebra of `K^{n × n}` (`K` finite) in which every nonzero element is a unit, then `K^n` is a
vector space over `𝕂` of some dimension `a`, so `|K|^n = |𝕂|^a`, and a matrix commuting with `𝕂`
is a `𝕂`-linear map, determined by the images of an `a`-element `𝕂`-basis: there are at most
`|K|^{n a}` of them (a form of the bound `|GL_a(𝕂)| < |𝕂|^{a²}` used at `transport:structural-guarantees-recursive-data`, `matrix:local-structural-input-its-construction`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open Matrix Module

variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

/-- **Matrices commuting with a division subalgebra.** For a subalgebra `E ≤ K^{n × n}` in which
every element is a unit or zero, there is `a` with `|K|^n = |E|^a`, and at most `|K|^{n a}`
matrices commute with every element of `E`. -/
theorem card_comm_le (E : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (hE : ∀ X : E, IsUnit X ∨ X = 0) :
    ∃ a : ℕ, Fintype.card K ^ n = Nat.card E ^ a ∧
      Nat.card {M : Matrix (Fin n) (Fin n) K // ∀ X ∈ E, M * X = X * M} ≤
        Fintype.card K ^ (n * a) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, by simp, ?_⟩
    have hs : Subsingleton {M : Matrix (Fin 0) (Fin 0) K // ∀ X ∈ E, M * X = X * M} :=
      ⟨fun M M' => Subtype.ext (Subsingleton.elim _ _)⟩
    have : Finite {M : Matrix (Fin 0) (Fin 0) K // ∀ X ∈ E, M * X = X * M} := Finite.of_subsingleton
    simpa using Finite.card_le_one_iff_subsingleton.2 hs
  have : Nontrivial E := ⟨⟨0, 1, fun h => by
    have := congrArg (fun X : E => (X : Matrix (Fin n) (Fin n) K) ⟨0, hn⟩ ⟨0, hn⟩) h
    simp at this⟩⟩
  let _ : DivisionRing E := DivisionRing.ofIsUnitOrEqZero hE
  let _ : Module E (Fin n → K) :=
    { smul := fun X v => (X : Matrix (Fin n) (Fin n) K) *ᵥ v
      one_smul := fun v => Matrix.one_mulVec v
      mul_smul := fun X Y v => (Matrix.mulVec_mulVec v _ _).symm
      smul_zero := fun X => Matrix.mulVec_zero _
      smul_add := fun X v w => Matrix.mulVec_add _ v w
      add_smul := fun X Y v => Matrix.add_mulVec _ _ v
      zero_smul := fun v => Matrix.zero_mulVec v }
  have hsmul : ∀ (X : E) (v : Fin n → K), X • v = (X : Matrix (Fin n) (Fin n) K) *ᵥ v :=
    fun _ _ => rfl
  have : Fintype E := Fintype.ofFinite E
  have : Module.Finite E (Fin n → K) := Module.Finite.of_finite
  refine ⟨finrank E (Fin n → K), ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, ← Module.card_eq_pow_finrank (K := E) (V := Fin n → K)]
    simp
  · set a := finrank E (Fin n → K)
    let b : Basis (Fin a) E (Fin n → K) := Module.finBasis E (Fin n → K)
    let Φ : {M : Matrix (Fin n) (Fin n) K // ∀ X ∈ E, M * X = X * M} → (Fin a → Fin n → K) :=
      fun M i => (M : Matrix (Fin n) (Fin n) K) *ᵥ b i
    have hΦ : Function.Injective Φ := by
      intro M M' h
      let lin : {M : Matrix (Fin n) (Fin n) K // ∀ X ∈ E, M * X = X * M} →
          ((Fin n → K) →ₗ[E] (Fin n → K)) := fun M =>
        { toFun := fun v => (M : Matrix (Fin n) (Fin n) K) *ᵥ v
          map_add' := fun v w => Matrix.mulVec_add _ v w
          map_smul' := fun X v => by
            simp only [hsmul, RingHom.id_apply, Matrix.mulVec_mulVec, M.2 X X.2] }
      have hl : lin M = lin M' := b.ext fun i => congrFun h i
      apply Subtype.ext
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      have := LinearMap.congr_fun hl v
      simpa [Matrix.toLin'_apply, lin] using this
    calc Nat.card {M : Matrix (Fin n) (Fin n) K // ∀ X ∈ E, M * X = X * M}
        ≤ Nat.card (Fin a → Fin n → K) := Nat.card_le_card_of_injective Φ hΦ
      _ = Fintype.card K ^ (n * a) := by
        rw [Nat.card_eq_fintype_card]; simp [pow_mul]

end GroupIso.W18Unbal
