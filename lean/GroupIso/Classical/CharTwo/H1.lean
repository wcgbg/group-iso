import GroupIso.Classical.CharTwo.Squares
import GroupIso.Classical.P6bC2Adj.H1Unitary

/-!
# Characteristic two (Appendix C.4): part H1

Split verbatim from `GroupIso/Classical/CharTwo.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.

`unitary_h1_conj_invariant` is proved (P6, wave 2; `Classical/P6bC2Adj/H1Unitary.lean`), so
`family_unitary_h1_transfer` is proved.
-/

namespace GroupIso.Classical

open Matrix

/-! ## First cohomology in characteristic two -/

section UnitaryTransfer

variable {K : Type} [Field K] {n : ℕ}

/-- `SU_n(K/K₀)` as the kernel of the determinant on `U_n(K/K₀)`, a normal subgroup of `U`. -/
abbrev suKer (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) : Subgroup (uG σ H) :=
  (Matrix.GeneralLinearGroup.det.comp (uG σ H).subtype).ker

theorem mem_suKer {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K} (u : uG σ H) :
    u ∈ suKer σ H ↔ (u : GL (Fin n) K) ∈ suG σ H := by
  rw [MonoidHom.mem_ker]
  show Matrix.GeneralLinearGroup.det (u : GL (Fin n) K) = 1 ↔ (u : GL (Fin n) K) ∈ uG σ H ⊓ slG K n
  rw [Subgroup.mem_inf]
  exact ⟨fun h => ⟨u.2, MonoidHom.mem_ker.2 h⟩,
    fun h => (MonoidHom.mem_ker (f := Matrix.GeneralLinearGroup.det)).1 h.2⟩

/-- `[U : SU]` is odd in characteristic 2 (`family:unitary-h1-transfer`): the determinant embeds `U/SU` in
`K^×`, whose order `|K| - 1` is odd. -/
theorem suKer_index_ne_zero [Fintype K] [CharP K 2] (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) :
    ((suKer σ H).index : K) ≠ 0 := by
  intro h0
  have h2 : 2 ∣ (suKer σ H).index := (CharP.cast_eq_zero_iff K 2 _).1 h0
  have hidx : (suKer σ H).index ∣ Nat.card K - 1 := by
    rw [Subgroup.index_ker, ← Nat.card_units]
    exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨m, -, hm⟩ := FiniteField.card K 2
  have hev : 2 ∣ Nat.card K := by
    rw [Nat.card_eq_fintype_card, hm]
    exact dvd_pow_self 2 m.ne_zero
  have hpos : 0 < Nat.card K := Nat.card_pos
  have h3 := dvd_trans h2 hidx
  omega

end UnitaryTransfer

/-- The torus-weight step of `family:unitary-h1-transfer`. Under the
hypotheses of `family_unitary_h1_transfer`, `U = U_n(K/K₀)` acts trivially on `H^1(D, M)`,
`D = SU_n(K/K₀)` (here the kernel `suKer` of the determinant): for every `D`-cocycle `d` and
`g ∈ U`, the conjugate `g · d` differs from `d` by a coboundary.

Proved (P6, wave 2; `P6bC2Adj.unitary_h1_conj_invariant_aux` in
`Classical/P6bC2Adj/H1Unitary.lean`, with the simultaneous weight decomposition of
`Classical/P6bC2Adj/Weights.lean`), without cited axioms and in any characteristic. As in the
paper, `U = D T` and the inner `D`-action on `H^1` is trivial; a cocycle is split into simultaneous
eigenvectors of the coordinate tori (the diagonal torus `T` has order prime to the
characteristic); an eigenvector whose character is nontrivial on `S = T ∩ D` is a coboundary, and
otherwise the character is the same nontrivial character at every coordinate, which is
impossible: by `family_unitary_coordinate_generators` a nonzero eigenvector is nonzero at an
element `ℓ` of a coordinate `SU_3` subgroup on a triple `J`, and a weight component of its value
`d(ℓ)` is fixed by the coordinate tori outside `J ∪ S`, `|S| ≤ r`, which is nonempty since
`n > r + 3`. The normalization of the cocycle on `S` (`family:unitary-h1-transfer`) is not needed. -/
theorem unitary_h1_conj_invariant {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (σ : K ≃+* K) (hσ : (ClForm.unitary σ (1 : Matrix (Fin n) (Fin n) K)).Valid)
    {M : Type} [AddCommGroup M] [Module K M] (ρ : Representation K (uG σ (1 : Matrix (Fin n) (Fin n) K)) M) (r : ℕ)
    (hwt : ∀ (v : M) (χ : uG σ (1 : Matrix (Fin n) (Fin n) K) → K), v ≠ 0 →
      (∀ t : uG σ (1 : Matrix (Fin n) (Fin n) K), (∀ i j, i ≠ j → ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0) → ρ t v = χ t • v) →
      ∃ S : Finset (Fin n), S.card ≤ r ∧ ∀ t : uG σ (1 : Matrix (Fin n) (Fin n) K),
        (∀ i j, i ≠ j → ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0) →
        (∀ i ∈ S, ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i i = 1) → χ t = 1)
    (hn : r + 3 < n) :
    ∀ d : suKer σ (1 : Matrix (Fin n) (Fin n) K) → M,
      AffCocycle (ρ.comp (suKer σ (1 : Matrix (Fin n) (Fin n) K)).subtype) d →
      ∀ g : uG σ (1 : Matrix (Fin n) (Fin n) K),
        AffCoboundary (ρ.comp (suKer σ (1 : Matrix (Fin n) (Fin n) K)).subtype)
          (fun ℓ => conjCochain ρ (suKer σ (1 : Matrix (Fin n) (Fin n) K)) g d ℓ - d ℓ) :=
  P6bC2Adj.unitary_h1_conj_invariant_aux σ hσ (suKer σ 1) (fun u => mem_suKer u) ρ r hwt hn

/-- **`family:unitary-h1-transfer`**. Let `U = U_n(K/K₀) ≥ D = SU_n(K/K₀)` in
characteristic 2 (orthonormal basis, `H = 1`), and `M` a `K[U]`-module. If every weight of the
diagonal norm-one torus `T` on `M` is supported on at most `r` coordinates (it is trivial on the
elements of `T` with `t_i = 1` for `i ∈ S`, for some `|S| ≤ r`), and `n > r + 3`, then restriction
identifies `H^1(U, M)` with `H^1(D, M)`: a `U`-cocycle that is a coboundary on `D` is a coboundary,
and every `D`-cocycle agrees with the restriction of a `U`-cocycle up to a `D`-coboundary.

The proof (`family:unitary-h1-transfer`) is elementary: `U` acts trivially on `H^1(D, M)`
(`unitary_h1_conj_invariant`, the torus-weight step, which uses
`family_unitary_coordinate_generators`), and `[U : D]` is odd (`suKer_index_ne_zero`), so
`family_normal_restriction_one` applies. Here the theorem is derived from these pieces. -/
theorem family_unitary_h1_transfer {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (σ : K ≃+* K) (hσ : (ClForm.unitary σ (1 : Matrix (Fin n) (Fin n) K)).Valid)
    {M : Type} [AddCommGroup M] [Module K M] (ρ : Representation K (uG σ (1 : Matrix (Fin n) (Fin n) K)) M) (r : ℕ)
    (hwt : ∀ (v : M) (χ : uG σ (1 : Matrix (Fin n) (Fin n) K) → K), v ≠ 0 →
      (∀ t : uG σ (1 : Matrix (Fin n) (Fin n) K), (∀ i j, i ≠ j → ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0) → ρ t v = χ t • v) →
      ∃ S : Finset (Fin n), S.card ≤ r ∧ ∀ t : uG σ (1 : Matrix (Fin n) (Fin n) K),
        (∀ i j, i ≠ j → ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0) →
        (∀ i ∈ S, ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i i = 1) → χ t = 1)
    (hn : r + 3 < n) :
    let ι : suG σ (1 : Matrix (Fin n) (Fin n) K) →* uG σ (1 : Matrix (Fin n) (Fin n) K) := Subgroup.inclusion inf_le_left
    (∀ c : uG σ (1 : Matrix (Fin n) (Fin n) K) → M, AffCocycle ρ c → AffCoboundary (ρ.comp ι) (c ∘ ι) → AffCoboundary ρ c) ∧
    (∀ c : suG σ (1 : Matrix (Fin n) (Fin n) K) → M, AffCocycle (ρ.comp ι) c → ∃ c' : uG σ (1 : Matrix (Fin n) (Fin n) K) → M, AffCocycle ρ c' ∧
      AffCoboundary (ρ.comp ι) (fun g => c g - c' (ι g))) := by
  intro ι
  have : Finite (uG σ (1 : Matrix (Fin n) (Fin n) K)) := by
    have : Finite (Matrix (Fin n) (Fin n) K) := inferInstanceAs (Finite (Fin n → Fin n → K))
    exact Finite.of_injective (fun u : uG σ (1 : Matrix (Fin n) (Fin n) K) =>
      ((u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) (fun a b h => Subtype.ext (Units.ext h))
  obtain ⟨hinj, -, hsurj⟩ := family_normal_restriction_one ρ
    (suKer σ (1 : Matrix (Fin n) (Fin n) K)) (suKer_index_ne_zero σ 1)
  -- `SU_n` and the kernel `suKer` of the determinant are the same subgroup
  have hιapp : ∀ h : suG σ (1 : Matrix (Fin n) (Fin n) K),
      ((ι h : uG σ (1 : Matrix (Fin n) (Fin n) K)) : GL (Fin n) K) = h := fun h => rfl
  let ofL : suKer σ (1 : Matrix (Fin n) (Fin n) K) → suG σ (1 : Matrix (Fin n) (Fin n) K) :=
    fun ℓ => ⟨((ℓ : uG σ (1 : Matrix (Fin n) (Fin n) K)) : GL (Fin n) K), (mem_suKer (ℓ : uG σ (1 : Matrix (Fin n) (Fin n) K))).1 ℓ.2⟩
  let toL : suG σ (1 : Matrix (Fin n) (Fin n) K) → suKer σ (1 : Matrix (Fin n) (Fin n) K) :=
    fun h => ⟨ι h, (mem_suKer (ι h)).2 (by rw [hιapp]; exact h.2)⟩
  have hιofL : ∀ ℓ, ι (ofL ℓ) = (ℓ : uG σ (1 : Matrix (Fin n) (Fin n) K)) :=
    fun ℓ => Subtype.ext (hιapp (ofL ℓ))
  have hofL_mul : ∀ x y, ofL (x * y) = ofL x * ofL y := fun x y => Subtype.ext rfl
  have hofLtoL : ∀ h, ofL (toL h) = h := fun h => Subtype.ext (hιapp h)
  have htoL : ∀ h, (toL h : uG σ (1 : Matrix (Fin n) (Fin n) K)) = ι h := fun h => rfl
  refine ⟨fun c hc hcb => hinj c hc ?_, fun c hc => ?_⟩
  · obtain ⟨b, hb⟩ := hcb
    refine ⟨b, fun ℓ => ?_⟩
    show c ℓ = ρ ℓ b - b
    have e := hb (ofL ℓ)
    rw [Function.comp_apply, MonoidHom.comp_apply, hιofL] at e
    exact e
  · have hd : AffCocycle (ρ.comp (suKer σ (1 : Matrix (Fin n) (Fin n) K)).subtype)
        (fun ℓ => c (ofL ℓ)) := by
      intro x y
      show c (ofL (x * y)) = c (ofL x) + ρ (x : uG σ (1 : Matrix (Fin n) (Fin n) K)) (c (ofL y))
      rw [hofL_mul, hc (ofL x) (ofL y), MonoidHom.comp_apply, hιofL]
    obtain ⟨c', hc', hcb⟩ := hsurj (fun ℓ => c (ofL ℓ)) hd
      (unitary_h1_conj_invariant σ hσ ρ r hwt hn (fun ℓ => c (ofL ℓ)) hd)
    obtain ⟨b, hb⟩ := hcb
    refine ⟨c', hc', b, fun h => ?_⟩
    show c h - c' (ι h) = ρ (ι h) b - b
    have e : c (ofL (toL h)) - c' (toL h : uG σ (1 : Matrix (Fin n) (Fin n) K)) = ρ (toL h : uG σ (1 : Matrix (Fin n) (Fin n) K)) b - b := hb (toL h)
    rw [hofLtoL, htoL] at e
    exact e

end GroupIso.Classical
