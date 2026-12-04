import GroupIso.MTC.Leaves.SemisimpleStep
import GroupIso.MTC.RadLayer
import GroupIso.MTC.Obstruction
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The semisimple quotient and the structure of the obstruction spaces

`lem:semisimple-quotient` and `lem:obstruction-space-structure`.

* `lem_semisimple_quotient` (**`lem:semisimple-quotient`**): for `q = 2^f`, solve
  `x̄^* x̄ = h + J` in `(F/J)^×` and compute generators of `U(F/J)`, in time `poly(ℓ)`. Stated with
  the instance format `SSQInst` (`MTC/Leaves/SSQInst.lean`). Reduced to the computation in
  `∏_j Mat(a_j, K_j)`, `Leaves.starq_semisimple`, itself proved from its fixed-factor case
  `W7MTC.starq_fixed`, proved through `W8MTC.normal_gens` (generators of the isometry groups of
  the normal forms of the forms, `lem:semisimple-quotient`); the
  restriction of scalars to `F_2`, the
  involution in coordinates and the lifts to `F` are proved (`MTC/Leaves/`). Elements of `F/J` are represented by lifts in `F`; a lift of a
  unit of `F/J` is a unit of `F` because `J` is nilpotent, so solutions are asked for in `F^×`.
  Generators of `U(F/J)` are given by lifts `u_k ∈ F^×` whose classes generate `U(F/J)`: every
  `g ∈ F^×` with `g^* g ≡ 1 (mod J)` is congruent modulo `J` to a product of the `u_k^{±1}`.
* `lem_obstruction_space_structure` (**`lem:obstruction-space-structure`**): the obstruction space
  `Q_i` of a radical layer of `F` decomposes into `H_i`-invariant subspaces of dimension at most
  `2n`. Stated over the `Layer` structure of `Lifting.lean`, for the layer
  `(F, J^i, J^{i+1})` of the paper's algebra `F` (eq. (4.2)). Such a layer exists for every
  `i ≥ 1` (`exists_radLayer`, `RadLayer.lean`), so the statement is not vacuous. Proved, following
  the paper (`lem:obstruction-space-structure`), from `Obstruction.lean`: `Φ(a)[z] = [a z a^*]` makes `Q_i` a
  module over the semisimple ring `F/J`, `L_g = Φ((g⁻¹)^*)`, and every simple summand has
  dimension at most `2n` by the faithful action of `F` on `K^n × K^n`.
* `flag_of_isInternal`: the partial sums of such a decomposition form an invariant flag with
  quotients of dimension at most `2n` (the "in particular" part of
  `lem:obstruction-space-structure`); proved, and `lem_obstruction_space_structure_flag` combines
  the two.

Internal steps: the polynomial-time computation of the subspaces `W_{i,j}` through the matrix
factors of `struct:algebra` (`lem:obstruction-space-structure`) is a step of the algorithm of
`thm:matrix-tuple-now`.
-/

namespace GroupIso.MTC

open Turing.MultiTapeTM Matrix

/-- **`lem:semisimple-quotient`**. Let `q = 2^f`. Given `F` (eq. (4.2)) with an
`F_q`-basis and `h ∈ F^×` with `h^* = h`, one can deterministically, in time `poly(ℓ)`:
(1) find `x̄₀ ∈ (F/J)^×` with `x̄₀^* x̄₀ = h + J`, or determine that none exists; and (2) compute
generators of `U(F/J) = {ū ∈ (F/J)^× : ū^* ū = 1 + J}`.

Reduced (`Leaves.lem_semisimple_quotient_of_step`): restriction of scalars to `F_2` and
`struct:algebra` (`MTC/Leaves/Restrict*.lean`), the involution in the coordinates of the
quotient map and the lift of the answers to `F` (`MTC/Leaves/SSQ*.lean`) are proved; the
computation in `∏_j Mat(a_j, K_j)` (`Leaves.starq_semisimple`, `lem:semisimple-quotient`) is proved
from its fixed-factor case `W7MTC.starq_fixed` (`lem:semisimple-quotient`), which is proved from the
isometry problem of `σ`-Hermitian forms `W8MTC.form_isom` (`lem:semisimple-quotient`), itself proved
from the normal forms `W8MTC.form_normal` and the generators of their isometry groups
`W8MTC.normal_gens` (`lem:semisimple-quotient`). All proved (wave 8). -/
theorem lem_semisimple_quotient : ∃ alg : SSQInst → SSQOut,
    ComputableInPolyTime alg SSQInst.enc SSQInst.encOut ∧
      ∀ x : SSQInst, x.ValidFq → x.SpecFq (alg x) :=
  Leaves.lem_semisimple_quotient_of_step

/-! ### The obstruction spaces -/

/-- **`lem:obstruction-space-structure`**. Let `q = 2^f`, let `F ≤ E` be the
`*`-algebra of eq. (4.2), `J = rad F`, and `i ≥ 1`. For the radical layer `(F, J^i, J^{i+1})`
(any `Layer` with these data; one exists for every `i ≥ 1` by `exists_radLayer`), the
obstruction space `Q_i` is an internal direct sum `⊕_j W_{i,j}` of nonzero subspaces with
`L_g(W_{i,j}) = W_{i,j}` for every `g ∈ H_i` and `dim_{F_q} W_{i,j} ≤ 2n`. (`r_i = 0` exactly
when `Q_i = 0`.) The proof (`lem:obstruction-space-structure`) decomposes `Q_i` as a module over `F/J` through
`Φ(a)[z] = [a z a^*]` (`exists_isInternal_phi`). -/
theorem lem_obstruction_space_structure {K : Type*} [Field K] [Fintype K] [CharP K 2] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) K) (i : ℕ) (hi : 1 ≤ i) (Λ : Layer K (E n K))
    (hσ : Λ.σ = estar n K) (hF : Λ.F = FAlg B) (hI : Λ.I = radF B ^ i)
    (hI' : Λ.I' = radF B ^ (i + 1)) :
    ∃ (r : ℕ) (W : Fin r → Submodule K Λ.Q), (∀ j, W j ≠ ⊥) ∧
      (∀ j (g : Λ.H), (W j).map (Λ.L g) = W j) ∧
      (∀ j, Module.finrank K ↥(W j) ≤ 2 * n) ∧ DirectSum.IsInternal W := by
  -- squaring is a bijection of `K`, so `Φ(λ) = λ²` gives every scalar
  have hsq : ∀ c : K, ∃ d : K, d * d = c := by
    have hinj : Function.Injective (fun x : K => x * x) := by
      intro x y (h : x * x = y * y)
      have h1 : (x + y) * (x + y) = 0 := by
        rw [CharTwo.add_mul_self, h, CharTwo.add_self_eq_zero]
      have h2 := mul_self_eq_zero.1 h1
      rwa [← CharTwo.sub_eq_add, sub_eq_zero] at h2
    exact fun c => Finite.surjective_of_injective hinj c
  have hscal : ∀ c : K, ∃ a : Λ.F, Λ.PhiHom a = algebraMap K (Module.End K Λ.Q) c := by
    intro c
    obtain ⟨d, rfl⟩ := hsq c
    exact ⟨algebraMap K Λ.F d, Λ.Phi_algebraMap d⟩
  have hJ : ∀ a ∈ Ring.jacobson Λ.F, Λ.PhiHom a = 0 := fun a ha =>
    phi_rad_eq_zero i hi Λ hσ hI hI' a (mem_radF_of_mem_jacobson Λ.F hF a ha)
  obtain ⟨r, W, hne, hinv, hdim, hint⟩ := exists_isInternal_phi Λ.F Λ.PhiHom hscal hJ
  have hle : ∀ j (g : Λ.H), (W j).map (Λ.L g) ≤ W j := fun j g => by
    rw [Λ.L_eq_Phi g]
    exact hinv j _
  refine ⟨r, W, hne, fun j g => le_antisymm (hle j g) fun v hv => ?_, hdim, hint⟩
  refine ⟨Λ.L g⁻¹ v, hle j g⁻¹ ⟨v, hv, rfl⟩, ?_⟩
  change (Λ.L g * Λ.L g⁻¹) v = v
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- The partial sums `Q_j = W_0 ⊕ ⋯ ⊕ W_{j-1}` of an invariant internal direct sum decomposition
into nonzero pieces of dimension at most `d` form an invariant flag
`0 = Q_0 < Q_1 < ⋯ < Q_r = V` with `dim Q_{j+1} ≤ dim Q_j + d`. -/
theorem flag_of_isInternal {K V G : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Monoid G] (ρ : Representation K G V) {r : ℕ}
    (W : Fin r → Submodule K V) (hW : ∀ j, W j ≠ ⊥) (hinv : ∀ j g, (W j).map (ρ g) = W j)
    (hint : DirectSum.IsInternal W) (d : ℕ) (hdim : ∀ j, Module.finrank K ↥(W j) ≤ d) :
    let Qf : ℕ → Submodule K V := fun j => ⨆ (k : Fin r) (_ : (k : ℕ) < j), W k
    Qf 0 = ⊥ ∧ Qf r = ⊤ ∧ (∀ j < r, Qf j < Qf (j + 1)) ∧
      (∀ j g, (Qf j).map (ρ g) = Qf j) ∧
      ∀ j < r, Module.finrank K ↥(Qf (j + 1)) ≤ Module.finrank K ↥(Qf j) + d := by
  intro Qf
  have hsucc : ∀ j (hj : j < r), Qf (j + 1) = Qf j ⊔ W ⟨j, hj⟩ := by
    intro j hj
    apply le_antisymm
    · refine iSup₂_le fun k hk => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
      · exact le_sup_of_le_left (le_iSup₂_of_le k hk le_rfl)
      · exact le_sup_of_le_right (by rw [show k = ⟨j, hj⟩ from Fin.ext hk])
    · exact sup_le (iSup₂_mono' fun k hk => ⟨k, Nat.lt_succ_of_lt hk, le_rfl⟩)
        (le_iSup₂_of_le (⟨j, hj⟩ : Fin r) (Nat.lt_succ_self j) le_rfl)
  refine ⟨?_, ?_, fun j hj => ?_, fun j g => ?_, fun j hj => ?_⟩
  · simp [Qf]
  · simp only [Qf]
    rw [← hint.submodule_iSup_eq_top]
    exact le_antisymm (iSup₂_le fun k _ => le_iSup W k) (iSup_le fun k => le_iSup₂_of_le k k.2 le_rfl)
  · rw [hsucc j hj]
    refine lt_of_le_of_ne le_sup_left fun h => hW ⟨j, hj⟩ ?_
    have hle : W ⟨j, hj⟩ ≤ Qf j := by rw [h]; exact le_sup_right
    refine (hint.submodule_iSupIndep ⟨j, hj⟩).eq_bot_of_le (hle.trans ?_)
    exact iSup₂_le fun k hk => le_iSup₂_of_le k (fun e => by rw [e] at hk; exact lt_irrefl _ hk)
      le_rfl
  · simp only [Qf, Submodule.map_iSup, hinv]
  · rw [hsucc j hj]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left (hdim _) _)

/-- **`lem:obstruction-space-structure`**, "in particular": `Q_i` has an
`H_i`-invariant flag `0 = Q_{i,0} < ⋯ < Q_{i,r_i} = Q_i` with `dim(Q_{i,j}/Q_{i,j-1}) ≤ 2n`. -/
theorem lem_obstruction_space_structure_flag {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {m n : ℕ} (B : Fin m → Matrix (Fin n) (Fin n) K) (i : ℕ) (hi : 1 ≤ i)
    (Λ : Layer K (E n K)) (hσ : Λ.σ = estar n K) (hF : Λ.F = FAlg B) (hI : Λ.I = radF B ^ i)
    (hI' : Λ.I' = radF B ^ (i + 1)) :
    ∃ (r : ℕ) (Qf : ℕ → Submodule K Λ.Q), Qf 0 = ⊥ ∧ Qf r = ⊤ ∧
      (∀ j < r, Qf j < Qf (j + 1)) ∧ (∀ j (g : Λ.H), (Qf j).map (Λ.L g) = Qf j) ∧
      ∀ j < r, Module.finrank K ↥(Qf (j + 1)) ≤ Module.finrank K ↥(Qf j) + 2 * n := by
  obtain ⟨r, W, hW, hinv, hdim, hint⟩ := lem_obstruction_space_structure B i hi Λ hσ hF hI hI'
  exact ⟨r, fun j => ⨆ (k : Fin r) (_ : (k : ℕ) < j), W k,
    flag_of_isInternal Λ.L W hW hinv hint (2 * n) hdim⟩

end GroupIso.MTC
