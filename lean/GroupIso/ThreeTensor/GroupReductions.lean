import GroupIso.ThreeTensor.State
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Set.Card

/-!
# The group reductions (Steps G1–G7): mathematical cores

Appendix `tensor:group-details`. The algorithm of `tensor:algorithm` is not
defined in Lean, so the lemmas about its steps are formalized through their mathematical cores
(conventions.md, kind 3); cost and constructibility claims are internal to
`tensor:three-tensor`.

* `tensor:degree-two-exit`: `tensor_degree_two_exit`, transporters are
  preserved by an equivariant linear isomorphism `φ : N ≅ N'/P'`.
* `tensor:balanced-subspace`: `tensor_balanced_subspace`, the orbit split of
  Steps G4–G5: coset recovery, the `2/3` bound on the grades, the G4 orbit bound `|H·L| ≤ 2^s`,
  and for G5 the count `|H·L| ≤ |𝕂|^{m²}` of the images `B ⊗ W'` (`card_submodule_le`) and the
  arithmetic of the orbit exponent.
* `tensor:affine-normalization`: `tensor_affine_normalization`, the change of
  origin by `b`.
* `tensor:affine-direct-exits`: `tensor_affine_direct_exits`.
* `tensor:affine-parameter-separation`: `tensor_affine_parameter_separation`.

## Internal steps

`tensor:pairing-coordinate-formulas`, `tensor:g7-centralizer-progress`,
`tensor:g7-offdiagonal-progress`, `tensor:g7-field-value-exits`,
`tensor:projected-pairing-contractions`, `tensor:scalar-pairing-extraction`,
`tensor:balanced-pairing-contractions`, `tensor:g7-unbalanced-pairing`,
`tensor:affine-reduction`, `tensor:g7-image-budget` and
`tensor:group-local-bounds` are statements about the execution of Steps G1–G7 (inputs
reached, branch lists, costs). They are recorded as internal proof steps of
`tensor:three-tensor` in the formalization map.
-/

namespace GroupIso.ThreeTensor

open GroupIso

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]
  {L : Representation k G W} {c : G → W}

/-- **`tensor:degree-two-exit`**, mathematical core of the correctness of
Step G2: an equivariant linear isomorphism `φ : W ≅ W'` (here `φ : N ≅ N'/P'`, applied to the
comparison centered at the source, with translations `δ_h` and target `w`), with
`φ ρ_h φ⁻¹ = ρ'_h`, transports the affine comparison exactly: `{h : α_h(x) = y}` equals the
transporter of `φ(x)` to `φ(y)` under `v ↦ ρ'_h(v) + φ(c_h)`. The time bound and the structural
assertion (when the group reductions construct such a presentation) depend on the
classification results of §§5–7 and are internal to `tensor:group-reduction` (itself an
internal proof step of `tensor:three-tensor`). -/
theorem tensor_degree_two_exit {W' : Type*} [AddCommGroup W'] [Module k W']
    (L' : Representation k G W') (φ : W ≃ₗ[k] W') (hφ : ∀ h v, φ (L h v) = L' h (φ v))
    (x y : W) : ATrans L c x y = ATrans L' (fun h => φ (c h)) (φ x) (φ y) := by
  ext h
  simp only [ATrans, Set.mem_ofPred_eq, affAct, ← hφ, ← map_add]
  exact φ.apply_eq_iff_eq.symm

section Balanced

open Module

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- The stabilizer `Stab_H(L) = {h | h L = L}` of a subspace `L` of an `H`-module. -/
def subStab (ρ : Representation K G A) (L : Submodule K A) : Subgroup G where
  carrier := {h | L.map (ρ h) = L}
  one_mem' := by
    show L.map (ρ 1) = L
    rw [map_one, Module.End.one_eq_id, Submodule.map_id]
  mul_mem' {a b} ha hb := by
    show L.map (ρ (a * b)) = L
    rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp, show L.map (ρ b) = L from hb,
      show L.map (ρ a) = L from ha]
  inv_mem' {a} ha := by
    show L.map (ρ a⁻¹) = L
    have ha' : L.map (ρ a) = L := ha
    conv_lhs => rw [← ha']
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_eq_id, Submodule.map_id]

/-- Orbit representatives of `L` give a cover of `H` by cosets of `Stab_H(L)`. -/
theorem exists_mul_mem_subStab (ρ : Representation K G A) (L : Submodule K A) {J : Type*}
    (u : J → G) (hu : ∀ h, ∃ j, L.map (ρ h) = L.map (ρ (u j))) (h : G) :
    ∃ j, ∃ κ ∈ subStab ρ L, h = u j * κ := by
  obtain ⟨j, hj⟩ := hu h
  refine ⟨j, (u j)⁻¹ * h, ?_, by group⟩
  show L.map (ρ ((u j)⁻¹ * h)) = L
  rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp, hj, ← Submodule.map_comp,
    ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id,
    Submodule.map_id]

/-- An irreducible module permutes the summands of a decomposition transitively, since an orbit
sum is invariant (`tensor:balanced-subspace`). -/
theorem transitive_of_irreducible {ι : Type*} (ρ : Representation K G A)
    (D : ι → Submodule K A) (hind : iSupIndep D) (hne : ∀ ν, D ν ≠ ⊥)
    (hperm : ∀ h ν, ∃ ω, (D ν).map (ρ h) = D ω)
    (hirr : ∀ U : Submodule K A, (∀ h, U.map (ρ h) ≤ U) → U = ⊥ ∨ U = ⊤) (ν ω : ι) :
    ∃ h, (D ν).map (ρ h) = D ω := by
  by_contra hno
  push Not at hno
  set O := ⨆ h, (D ν).map (ρ h) with hO
  have hOinv : ∀ g, O.map (ρ g) ≤ O := by
    intro g
    rw [hO, Submodule.map_iSup]
    refine iSup_le fun h => ?_
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul]
    exact le_iSup (fun h => (D ν).map (ρ h)) (g * h)
  have hOne : O ≠ ⊥ := by
    intro h0
    apply hne ν
    have : (D ν).map (ρ 1) ≤ O := le_iSup (fun h => (D ν).map (ρ h)) 1
    rw [map_one, Module.End.one_eq_id, Submodule.map_id, h0] at this
    exact le_bot_iff.1 this
  have hOtop : O = ⊤ := (hirr O hOinv).resolve_left hOne
  have hOle : O ≤ ⨆ (j) (_ : j ≠ ω), D j := by
    refine iSup_le fun h => ?_
    obtain ⟨j, hj⟩ := hperm h ν
    rw [hj]
    have hjω : j ≠ ω := fun e => hno h (e ▸ hj)
    exact le_iSup₂ (f := fun j (_ : j ≠ ω) => D j) j hjω
  apply hne ω
  exact (hind ω).eq_bot_of_le ((le_top.trans_eq hOtop.symm).trans hOle)

/-- Extension by zero from the first `⌊m/2⌋` coordinates, `B^{⌊m/2⌋} → B^m`. Under
`B ⊗_𝕂 𝕂^m ≅ B^m` its image is `B ⊗_𝕂 W`, with `W` spanned by the first `⌊m/2⌋` coordinate
vectors (Step G5, `tensor:G5`). -/
def extendHalf (K B : Type*) [Field K] [AddCommGroup B] [Module K B] (m : ℕ) :
    (Fin (m / 2) → B) →ₗ[K] (Fin m → B) where
  toFun f j := if h : (j : ℕ) < m / 2 then f ⟨j, h⟩ else 0
  map_add' f g := by funext j; by_cases h : (j : ℕ) < m / 2 <;> simp [h]
  map_smul' t f := by funext j; by_cases h : (j : ℕ) < m / 2 <;> simp [h]

theorem extendHalf_injective (B : Type*) [AddCommGroup B] [Module K B] (m : ℕ) :
    Function.Injective (extendHalf K B m) := by
  intro f g hfg
  funext i
  have := congrFun hfg ⟨i, lt_of_lt_of_le i.2 (Nat.div_le_self m 2)⟩
  simpa [extendHalf, i.2] using this

/-- Every subspace of `𝕂^m` is spanned by `m` vectors (a basis padded with zeros). -/
theorem span_range_surjective (𝕂 : Type*) [Field 𝕂] (m : ℕ) :
    Function.Surjective fun v : Fin m → Fin m → 𝕂 => Submodule.span 𝕂 (Set.range v) := by
  classical
  intro U
  set n := finrank 𝕂 U
  have hn : n ≤ m := by simpa using Submodule.finrank_le U
  let b := Module.finBasis 𝕂 U
  refine ⟨fun i => if h : (i : ℕ) < n then (b ⟨i, h⟩ : Fin m → 𝕂) else 0, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases h : (i : ℕ) < n
    · simp [h]
    · simp [h]
  · intro u hu
    have h1 : (⟨u, hu⟩ : U) ∈ Submodule.span 𝕂 (Set.range b) := by rw [b.span_eq]; trivial
    have h2 := Submodule.mem_map_of_mem (f := U.subtype) h1
    rw [Submodule.map_span, ← Set.range_comp] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨j, rfl⟩
    have hj : (j : ℕ) < n := j.2
    exact ⟨⟨j, lt_of_lt_of_le hj hn⟩, by simp [hj]⟩

/-- `𝕂^m` over a finite field has finitely many subspaces, at most `|𝕂|^{m²}` (the count of
Step G5, `tensor:balanced-subspace`, where `|𝕂|^{m²} = p^{f m²}`). -/
theorem card_submodule_le (𝕂 : Type*) [Field 𝕂] [Fintype 𝕂] (m : ℕ) :
    Finite (Submodule 𝕂 (Fin m → 𝕂)) ∧
      Nat.card (Submodule 𝕂 (Fin m → 𝕂)) ≤ Fintype.card 𝕂 ^ (m * m) := by
  refine ⟨Finite.of_surjective _ (span_range_surjective 𝕂 m), ?_⟩
  calc Nat.card (Submodule 𝕂 (Fin m → 𝕂)) ≤ Nat.card (Fin m → Fin m → 𝕂) :=
        Nat.card_le_card_of_surjective _ (span_range_surjective 𝕂 m)
    _ = Fintype.card 𝕂 ^ (m * m) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
          ← pow_mul]

/-- **`tensor:balanced-subspace`**, mathematical core. In Steps G4 and G5 the
flagged comparisons recover the full transporter, and every nonzero grade of the new `k`th
argument has `dim A'_k ≤ (2/3) dim A_k` and `log_p |H·L| = O(dim A_k - dim A'_k)`:

1. (recovery) if `u_j` are representatives of the orbit `H·L`, the cosets `u_j Stab_H(L)` cover
   `H`, and `Trans_α(x, y) = ⋃_j u_j·Trans_{Stab_H(L), α}(x, α_{u_j⁻¹}(y))` for every affine
   action `α`;
2. (Step G4) if the irreducible `A = A_k` is the direct sum of `s ≥ 2` nonzero summands `D_ν`
   permuted by `H`, then `H` is transitive on them, they have equal dimension, and
   `L = Σ_{ν ∈ S} D_ν` with `|S| = ⌊s/2⌋` has `dim L ≤ (2/3) dim A` and
   `dim A/L ≤ (2/3) dim A`; its orbit has at most `2^s` members, and `s ≤ dim A`;
3. (Step G5) if `A ≅ B^m` (that is, `B ⊗_𝕂 𝕂^m`) with `m ≥ 2`, then `L = B ⊗_𝕂 W` with
   `dim W = ⌊m/2⌋` has `dim L ≤ (2/3) dim A` and `dim A/L ≤ (2/3) dim A`;
4. (the orbit of Step G5) if every image `h L` has the form `Φ(W')` for a `𝕂`-subspace
   `W' ≤ 𝕂^m` (by normality and the description of simple submodules, `tensor:balanced-subspace`), then
   `|H·L| ≤ |𝕂|^{m²} = p^{f m²}`;
5. (the orbit exponent of Step G5) `C_* d < f a²` and `f a m ≤ d` give `C_* f m² ≤ f a m`.

The two new arguments are `L` and `A/L`. The orbit count by equivariant maps and the threshold estimate are proved in `W7Deep.orbit_card_le` and `W7Deep.orbit_bound_core`. -/
theorem tensor_balanced_subspace {B W ι J 𝕂 : Type*} [FiniteDimensional K A] [AddCommGroup B]
    [Module K B] [FiniteDimensional K B] [AddCommGroup W] [Module K W] [Fintype ι]
    [DecidableEq ι] [Field 𝕂] [Fintype 𝕂] (ρ : Representation K G A) :
    (∀ (L : Submodule K A) (u : J → G), (∀ h, ∃ j, L.map (ρ h) = L.map (ρ (u j))) →
      ∀ (Lw : Representation K G W) (c : G → W), AffCocycle Lw c → ∀ x y : W,
        ATrans Lw c x y = ⋃ j, (u j * ·) ''
          {κ | κ ∈ subStab ρ L ∧ affAct Lw c κ x = affAct Lw c (u j)⁻¹ y}) ∧
    (∀ D : ι → Submodule K A, iSupIndep D → ⨆ ν, D ν = ⊤ → (∀ ν, D ν ≠ ⊥) →
      (∀ h ν, ∃ ω, (D ν).map (ρ h) = D ω) →
      (∀ U : Submodule K A, (∀ h, U.map (ρ h) ≤ U) → U = ⊥ ∨ U = ⊤) →
      2 ≤ Fintype.card ι → ∀ S : Finset ι, S.card = Fintype.card ι / 2 →
        (∀ ν ω, ∃ h, (D ν).map (ρ h) = D ω) ∧
        (∀ ν ω, finrank K (D ν) = finrank K (D ω)) ∧
        3 * finrank K ↥(⨆ ν ∈ S, D ν) ≤ 2 * finrank K A ∧
        3 * (finrank K A - finrank K ↥(⨆ ν ∈ S, D ν)) ≤ 2 * finrank K A ∧
        (Set.range fun h => (⨆ ν ∈ S, D ν).map (ρ h)).ncard ≤ 2 ^ Fintype.card ι ∧
        Fintype.card ι ≤ finrank K A) ∧
    (∀ m, 2 ≤ m → ∀ e : (Fin m → B) ≃ₗ[K] A,
      3 * finrank K ↥((LinearMap.range (extendHalf K B m)).map (e : (Fin m → B) →ₗ[K] A)) ≤
          2 * finrank K A ∧
      3 * (finrank K A -
          finrank K ↥((LinearMap.range (extendHalf K B m)).map (e : (Fin m → B) →ₗ[K] A))) ≤
        2 * finrank K A) ∧
    (∀ (m : ℕ) (L : Submodule K A) (Φ : Submodule 𝕂 (Fin m → 𝕂) → Submodule K A),
      (∀ h, ∃ W', L.map (ρ h) = Φ W') →
        (Set.range fun h => L.map (ρ h)).ncard ≤ Fintype.card 𝕂 ^ (m * m)) ∧
    ∀ Cst d f a m : ℕ, Cst * d < f * a ^ 2 → f * a * m ≤ d → Cst * (f * m ^ 2) ≤ f * a * m := by
  refine ⟨fun L u hu Lw c hc x y => trans_eq_iUnion_cover hc (subStab ρ L) u
    (exists_mul_mem_subStab ρ L u hu) x y, ?_, ?_, ?_, ?_⟩
  · intro D hind htop hne hperm hirr hs S hS
    have htrans := transitive_of_irreducible ρ D hind hne hperm hirr
    have hdim : ∀ ν ω, finrank K (D ν) = finrank K (D ω) := by
      intro ν ω
      obtain ⟨h, hh⟩ := htrans ν ω
      rw [← hh]
      exact (LinearEquiv.finrank_map_eq (repEquiv ρ h) (D ν)).symm
    obtain ⟨ν₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    set dd := finrank K (D ν₀) with hdd
    have hsum : ∀ T : Finset ι, finrank K ↥(⨆ ν ∈ T, D ν) = T.card * dd := by
      intro T
      rw [finrank_biSup_eq_sum hind T, Finset.sum_congr rfl fun ν _ => hdim ν ν₀,
        Finset.sum_const, smul_eq_mul]
    have hA : finrank K A = Fintype.card ι * dd := by
      have : (⨆ ν ∈ (Finset.univ : Finset ι), D ν) = ⊤ := by simpa using htop
      rw [← finrank_top K A, ← this, hsum, Finset.card_univ]
    have hd1 : 1 ≤ dd := by
      rw [Nat.one_le_iff_ne_zero, hdd]
      intro h0
      exact hne ν₀ (Submodule.finrank_eq_zero.1 h0)
    set s := Fintype.card ι
    refine ⟨htrans, hdim, ?_, ?_, ?_, ?_⟩
    · rw [hsum, hS, hA]
      calc 3 * (s / 2 * dd) = (3 * (s / 2)) * dd := by ring
        _ ≤ (2 * s) * dd := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (s * dd) := by ring
    · rw [hsum, hS, hA, ← Nat.sub_mul]
      calc 3 * ((s - s / 2) * dd) = (3 * (s - s / 2)) * dd := by ring
        _ ≤ (2 * s) * dd := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (s * dd) := by ring
    · classical
      have hsub : (Set.range fun h => (⨆ ν ∈ S, D ν).map (ρ h)) ⊆
          (fun T : Finset ι => ⨆ ν ∈ T, D ν) '' Set.univ := by
        rintro _ ⟨h, rfl⟩
        choose π hπ using hperm h
        refine ⟨S.image π, Set.mem_univ _, ?_⟩
        simp only [Submodule.map_iSup, hπ, Finset.iSup_finset_image]
      calc (Set.range fun h => (⨆ ν ∈ S, D ν).map (ρ h)).ncard
          ≤ ((fun T : Finset ι => ⨆ ν ∈ T, D ν) '' Set.univ).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (Set.univ : Set (Finset ι)).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = 2 ^ s := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_finset]
    · rw [hA]
      calc s = s * 1 := (mul_one s).symm
        _ ≤ s * dd := Nat.mul_le_mul_left _ hd1
  · intro m hm e
    have hL : finrank K ↥((LinearMap.range (extendHalf K B m)).map (e : (Fin m → B) →ₗ[K] A)) =
        m / 2 * finrank K B := by
      rw [LinearEquiv.finrank_map_eq, LinearMap.finrank_range_of_inj (extendHalf_injective B m),
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hA : finrank K A = m * finrank K B := by
      rw [← e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [hL, hA]
    refine ⟨?_, ?_⟩
    · calc 3 * (m / 2 * finrank K B) = (3 * (m / 2)) * finrank K B := by ring
        _ ≤ (2 * m) * finrank K B := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (m * finrank K B) := by ring
    · rw [← Nat.sub_mul]
      calc 3 * ((m - m / 2) * finrank K B) = (3 * (m - m / 2)) * finrank K B := by ring
        _ ≤ (2 * m) * finrank K B := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (m * finrank K B) := by ring
  · intro m L Φ hΦ
    obtain ⟨hfin, hcard⟩ := card_submodule_le 𝕂 m
    have hsub : (Set.range fun h => L.map (ρ h)) ⊆ Set.range Φ := by
      rintro _ ⟨h, rfl⟩
      obtain ⟨W', hW'⟩ := hΦ h
      exact ⟨W', hW'.symm⟩
    calc (Set.range fun h => L.map (ρ h)).ncard ≤ (Set.range Φ).ncard :=
          Set.ncard_le_ncard hsub (Set.finite_range Φ)
      _ = (Φ '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Submodule 𝕂 (Fin m → 𝕂))).ncard :=
          Set.ncard_image_le Set.finite_univ
      _ ≤ Fintype.card 𝕂 ^ (m * m) := by rw [Set.ncard_univ]; exact hcard
  · intro Cst d f a m h1 h2
    have h3 : Cst * m * (f * a) < a * (f * a) := by
      calc Cst * m * (f * a) = Cst * (f * a * m) := by ring
        _ ≤ Cst * d := Nat.mul_le_mul_left _ h2
        _ < f * a ^ 2 := h1
        _ = a * (f * a) := by ring
    have h4 : Cst * m ≤ a := (Nat.lt_of_mul_lt_mul_right h3).le
    calc Cst * (f * m ^ 2) = (Cst * m) * (f * m) := by ring
      _ ≤ a * (f * m) := Nat.mul_le_mul_right _ h4
      _ = f * a * m := by ring

end Balanced

section Affine

/-- **`tensor:affine-normalization`**, mathematical core. Let `J` be an
invariant subspace (here `J(Z) = im 𝒥`). If `b` solves the linear system
`(ρ_s - I)b + J = c_s + J` on generators `s`, i.e. `c^b_s = c_s + b - ρ_s b ∈ J`, then
`c^b_h ∈ J` for every `h`, `c^b` is again a cocycle (so the action on `Z/J` becomes linear), and
the update `(tensor:origin-update)`, `v ↦ v + b`, preserves the complete transporter and (with
`y = x`) the source stabilizer. When `c = 0`, `b = 0` works. The construction of `𝒥`, its
controlled presentation and the existence of `b` for the reachable inputs (from
`tensor:insertion-support` and `tensor:cubic-cohomology`, §6) are not formalized here. -/
theorem tensor_affine_normalization (hc : AffCocycle L c) (J : Submodule k W)
    (hJ : ∀ g, ∀ v ∈ J, L g v ∈ J) {S : Set G} (hS : Subgroup.closure S = ⊤) (b : W)
    (hgen : ∀ s ∈ S, c s + b - L s b ∈ J) :
    AffCocycle L (fun h => c h + b - L h b) ∧ (∀ h, c h + b - L h b ∈ J) ∧
      ∀ x y, ATrans L c x y = ATrans L (fun h => c h + b - L h b) (x + b) (y + b) := by
  have hcb : AffCocycle L (fun h => c h + b - L h b) := by
    intro g h
    simp only [hc g h, map_mul, mul_apply_eq_comp, map_add, map_sub]
    abel
  refine ⟨hcb, AffCocycle.mem_of_closure hcb J hJ hS hgen, fun x y => ?_⟩
  ext h
  simp only [ATrans, Set.mem_ofPred_eq, affAct, map_add]
  constructor
  · intro e; rw [← e]; abel
  · intro e
    have : L h x + c h + b = y + b := by rw [← e]; abel
    exact add_right_cancel this

/-- **`tensor:affine-direct-exits`**, mathematical core. Put
`δ_h = α_h(x) - x` and `w = y - x`.

1. If `δ_s ∈ J` on generators, then `δ_h ∈ J` for all `h`; so the comparison lives in `J`
   (exit (a) by the degree-2 algorithm), and it is empty when `w ∉ J`.
2. If `b` solves `(ρ_s - I)b = c_s` on generators, then `α_h(x) = y ⟺ ρ_h(x + b) = y + b` for
   every `h`, an ordinary comparison with the same group (exit (c)). -/
theorem tensor_affine_direct_exits (hc : AffCocycle L c) {S : Set G}
    (hS : Subgroup.closure S = ⊤) (x y : W) :
    (∀ J : Submodule k W, (∀ g, ∀ v ∈ J, L g v ∈ J) →
      (∀ s ∈ S, affAct L c s x - x ∈ J) →
        (∀ h, affAct L c h x - x ∈ J) ∧ (y - x ∉ J → ATrans L c x y = ∅)) ∧
    ∀ b : W, (∀ s ∈ S, L s b - b = c s) →
      ∀ h, affAct L c h x = y ↔ L h (x + b) = y + b := by
  refine ⟨fun J hJ hgen => ?_, fun b hb h => ?_⟩
  · have hδ : AffCocycle L (fiberCocycle L c x) :=
      (transport_fiber (a := 1) (y := x) hc J hJ (by simp [affAct_one hc])).2.1
    have hall := AffCocycle.mem_of_closure hδ J hJ hS hgen
    refine ⟨hall, fun hw => ?_⟩
    ext h
    simp only [ATrans, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro e
    exact hw (e ▸ hall h)
  · have hcob := AffCocycle.eq_coboundary_of_closure hc hS b fun s hs => (hb s hs).symm
    simp only [affAct, hcob h, map_add]
    constructor
    · intro e; rw [← e]; abel
    · intro e
      have : L h x + (L h b - b) + b = y + b := by rw [← e]; abel
      exact add_right_cancel this

/-- **`tensor:affine-parameter-separation`** (`tensor:G7-proof`).
Every affine solution matches the parameters. A parameter witness `u` restricts the
original equation to the coset of the parameter stabilizer, with target pulled back by `u⁻¹`. -/
theorem tensor_affine_parameter_separation {Sb : Type*} [AddCommGroup Sb] [Module k Sb]
    (σ : Representation k G Sb) (Jb : Sb →ₗ[k] W) (hJ : ∀ h r, L h (Jb r) = Jb (σ h r))
    (η : G → Sb) (hcη : ∀ h, c h = Jb (η h)) (Ω : Set W)
    (hΩρ : ∀ h, ∀ t ∈ Ω, L h t ∈ Ω) (_hΩJ : ∀ r, ∀ t ∈ Ω, t + Jb r ∈ Ω) (s : W → Sb)
    (hsρ : ∀ h, ∀ t ∈ Ω, s (L h t) = σ h (s t)) (hsJ : ∀ r, ∀ t ∈ Ω, s (t + Jb r) = s t + r)
    {x y : W} (hx : x ∈ Ω) (_hy : y ∈ Ω) :
    (∀ h, affAct L c h x = y → affAct σ η h (s x) = s y) ∧
    (Function.Injective Jb → AffCocycle L c → ∀ u, affAct σ η u (s x) = s y →
      ATrans L c x y = (u * ·) '' {k | affAct σ η k (s x) = s x ∧
        affAct L c k x = affAct L c u⁻¹ y} ∧
      ATrans L c x x = {k | affAct σ η k (s x) = s x ∧ affAct L c k x = x}) := by
  have hs_alpha : ∀ h, s (affAct L c h x) = affAct σ η h (s x) := fun h => by
    simp only [affAct, hcη]; rw [hsJ _ _ (hΩρ h x hx), hsρ h x hx]
  have param_match (h : G) {z : W} (e : affAct L c h x = z) : affAct σ η h (s x) = s z := by
    rw [← hs_alpha, e]
  refine ⟨fun h e => param_match h e, fun hJinj hc u hu => ?_⟩
  have hη : AffCocycle σ η := by
    intro g h
    apply hJinj
    rw [← hcη, hc g h, hcη, hcη, map_add, hJ]
  refine ⟨?_, ?_⟩
  · ext h
    constructor
    · intro e
      change affAct L c h x = y at e
      refine ⟨u⁻¹ * h, ⟨?_, ?_⟩, by group⟩
      · rw [affAct_mul_iff.2 hη, param_match h e, ← hu, affAct_inv_affAct hη]
      · rw [affAct_mul_iff.2 hc, e]
    · rintro ⟨k, ⟨_, hk⟩, rfl⟩
      change affAct L c (u * k) x = y
      rw [affAct_mul_iff.2 hc, hk, affAct_affAct_inv hc]
  · exact Set.ext fun h => ⟨fun e => ⟨param_match h e, e⟩, And.right⟩

end Affine

end GroupIso.ThreeTensor
