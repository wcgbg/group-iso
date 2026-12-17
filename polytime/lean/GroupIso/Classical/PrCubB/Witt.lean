import GroupIso.Classical.Basic
import GroupIso.MatrixGroup.LC.SelNonalt
import Mathlib.Algebra.Algebra.ZMod

/-!
# Witt index of a finite Hermitian space

Helper for `GroupIso.Classical.unitary_wittGE` (`family:classical-groups-over-finite-fields`, `tensor:su-cubic-cohomology`), namespace
`GroupIso.Classical.P6bPrCubB`.

`unitary_ts_large`: a nondegenerate Hermitian form on `k^n` over a finite field, for an involution
`σ ≠ 1`, has a totally isotropic subspace `W` with `n < 2 dim W + 2`. The involution is
`x ↦ x^r` with `|k| = r²` (`GroupIso.MatrixGroup.LCSel.involution_eq_of_finite`), so the norm
`k → k^σ` is onto and every two-dimensional subspace contains an isotropic vector
(`GroupIso.Deg2.R2b.su_isotropic`); a maximal totally isotropic subspace then has codimension at
most one in its orthogonal (`GroupIso.Deg2.R2b.exists_witt_hf`).
-/

namespace GroupIso.Classical.P6bPrCubB

open Matrix Module

/-- **Large totally isotropic subspaces of a finite Hermitian space**: `n < 2 dim W + 2`. -/
theorem unitary_ts_large {k : Type} [Field k] [Fintype k] {n : ℕ} (σ : k ≃+* k)
    (H : Matrix (Fin n) (Fin n) k) (hV : (ClForm.unitary σ H).Valid) :
    ∃ W : Submodule k (Fin n → k), (∀ x ∈ W, ∀ y ∈ W, (fun i => σ (x i)) ⬝ᵥ H *ᵥ y = 0) ∧
      n < 2 * finrank k W + 2 := by
  obtain ⟨hσ1, hσ2, hH, -⟩ := hV
  obtain ⟨p, hp⟩ := CharP.exists k
  have := hp
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  set f := finrank (ZMod p) k
  have hK : Fintype.card k = p ^ f := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  obtain ⟨heven, hσr⟩ :=
    GroupIso.MatrixGroup.LCSel.involution_eq_of_finite (p := p) σ hσ1 (RingEquiv.ext hσ2)
  have hr : 2 ≤ p ^ (f / 2) := by
    have h2 : 1 ≤ f / 2 := by
      obtain ⟨m, hm⟩ := heven
      have : 1 ≤ f := Module.finrank_pos
      omega
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one _).symm
      _ ≤ p ^ (f / 2) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos h2
  have hq : Fintype.card k = p ^ (f / 2) * p ^ (f / 2) := by
    rw [hK, ← pow_add]
    congr 1
    obtain ⟨m, hm⟩ := heven
    omega
  set τ : k →+* k := σ.toRingHom with hτ
  have hτσ : ∀ x, τ x = σ x := fun _ => rfl
  have hσσ : ∀ c, τ (τ c) = c := hσ2
  have hH' : (H.map τ)ᵀ = H := hH
  have hsym := GroupIso.Deg2.R2b.su_hsym hσσ hH'
  obtain ⟨W, hW, hWa⟩ := GroupIso.Deg2.R2b.exists_witt_hf hsym 2 fun U hU =>
    GroupIso.Deg2.R2b.su_isotropic hr hq (fun x => by rw [hτσ, hσr]) hsym U hU
  exact ⟨W, hW, hWa⟩

end GroupIso.Classical.P6bPrCubB
