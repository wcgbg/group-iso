import GroupIso.MatrixGroup.Nonalt.PRank
import GroupIso.MatrixGroup.Nonalt.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# A criterion for a matrix group modulo its centre not to be alternating

Used by `classical_nonalternating` (`transport:structural-guarantees-recursive-data`). Let `T ≤ GL(a, K)`, `|K| = p^f`, and let
`ι : (K^P, +) → T` be an injective homomorphism whose image meets the centre `Z(T)` trivially,
with `10 |P| ≥ a² + 2` and `|P| ≥ 324`. Then `T/Z(T)` is not isomorphic to any alternating group.

Proof: if `T/Z(T) ≅ Alt_n`, the elementary abelian group `K^P` of order `p^{f |P|}` embeds in
`Sym(n)`, so `p f |P| ≤ n` (`card_pow_le_of_faithful`), while `n!/2 = |T/Z(T)| ≤ |T| ≤ p^{f a²}`;
this contradicts `factorial_gt`.
-/

namespace GroupIso.Deg2.R2b

open Matrix

/-- **Nonalternating criterion.** -/
theorem nonalternating_of_embedding {K : Type*} [Field K] [Fintype K] {p f a : ℕ}
    [hp : Fact p.Prime] (hK : Fintype.card K = p ^ f) (hf : 1 ≤ f)
    (T : Subgroup (GL (Fin a) K)) {P : Type} [Fintype P]
    (ι : Multiplicative (P → K) →* T)
    (hcen : ∀ x, ι x ∈ Subgroup.center T → x = 1)
    (hk : 324 ≤ Fintype.card P) (hka : a ^ 2 + 2 ≤ 10 * Fintype.card P) :
    GroupIso.Deg2.IsNonalternating (↥T ⧸ Subgroup.center ↥T) := by
  classical
  intro n
  refine ⟨fun e => ?_⟩
  have hp2 : 2 ≤ p := hp.out.two_le
  -- the embedding into `Sym(n)`
  let ψ : Multiplicative (P → K) →* Equiv.Perm (Fin n) :=
    (alternatingGroup (Fin n)).subtype.comp
      (e.toMonoidHom.comp ((QuotientGroup.mk' (Subgroup.center T)).comp ι))
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have h1 : e (QuotientGroup.mk' (Subgroup.center T) (ι x)) = 1 :=
      Subtype.ext (by simpa [ψ] using hx)
    have h2 : QuotientGroup.mk' (Subgroup.center T) (ι x) = 1 := by
      rw [← map_one e.symm, ← h1, MulEquiv.symm_apply_apply]
    exact hcen x ((QuotientGroup.eq_one_iff _).1 h2)
  let _ : MulAction (Multiplicative (P → K)) (Fin n) := MulAction.compHom _ ψ
  have : FaithfulSMul (Multiplicative (P → K)) (Fin n) := ⟨fun {x y} h => hψ (by
    ext i
    exact congrArg Fin.val (h i))⟩
  have hcardA : Nat.card (Multiplicative (P → K)) = p ^ (f * Fintype.card P) := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_eq_fintype_card (α := K), hK,
      Nat.card_eq_fintype_card (α := P), ← pow_mul]
  have hpg : IsPGroup p (Multiplicative (P → K)) := IsPGroup.of_card hcardA
  have hrank := card_pow_le_of_faithful (p := p) _ (Fin n) rfl (Multiplicative (P → K)) hpg
  rw [hcardA, ← pow_mul, Nat.card_eq_fintype_card, Fintype.card_fin] at hrank
  have hn : p * f * Fintype.card P ≤ n := by
    have := (Nat.pow_le_pow_iff_right hp2).1 hrank
    calc p * f * Fintype.card P = f * Fintype.card P * p := by ring
      _ ≤ n := this
  have hn2 : 2 ≤ n := by
    have : 1 * 1 * 324 ≤ p * f * Fintype.card P :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) hf) hk
    omega
  -- `n! ≤ 2 p^{f a²}`
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn2
  have hAlt : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hTZ : Nat.card (↥T ⧸ Subgroup.center ↥T) ≤ Nat.card T :=
    Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective)
  have hT : Nat.card T ≤ p ^ (f * a ^ 2) := by
    have h1 : Nat.card T ≤ Nat.card (GL (Fin a) K) := Subgroup.card_le_card_group T
    have h2 : Nat.card (GL (Fin a) K) ≤ Nat.card (Matrix (Fin a) (Fin a) K) :=
      Nat.card_le_card_of_injective _ Units.val_injective
    have h3 : Nat.card (Matrix (Fin a) (Fin a) K) = p ^ (f * a ^ 2) := by
      rw [Nat.card_eq_fintype_card]
      show Fintype.card (Fin a → Fin a → K) = _
      rw [Fintype.card_fun, Fintype.card_fun, hK, Fintype.card_fin, ← pow_mul, ← pow_mul]
      ring_nf
    omega
  have hcard : Nat.card (↥T ⧸ Subgroup.center ↥T) = Nat.card (alternatingGroup (Fin n)) :=
    Nat.card_congr e.toEquiv
  have hlt := factorial_gt hp2 hf hk hka hn
  omega

end GroupIso.Deg2.R2b
