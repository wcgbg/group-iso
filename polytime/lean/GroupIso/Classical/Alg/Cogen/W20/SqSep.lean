import GroupIso.Classical.Alg.Cogen.W20.Sep

/-!
# The untwisted square separates from all the other twisted squares

A helper for `W17Cogen.envCoverK_fqOut_square` (`family:binary-images`), namespace
`GroupIso.W20CogenSL`. Over the defining field `K = F_{2^f}` of a special linear factor (image
`SL_n(K)`, `n ≥ 64`), the untwisted square `V_δ ⊗ V_δ` is composition-disjoint from every twisted
square `V_δ^{[i]} ⊗ V_δ^{[k]}`, `(i, k) ≢ (0, 0)` (equal twists: `Cited.steinberg_eqTwist_disjoint`
with the square's lack of trivial composition factors, `slSquare_nontriv`; distinct twists: the
twisted product is absolutely irreducible of the same dimension, `slPair_full`), so some
`c ∈ K[D]` acts as `1` on the former and as `0` on the latter (`exists_sep_family`):
`sep_untwisted`. Its trace descent (`descent_Y`, the Frobenius bookkeeping of
`trace_descent_twist` at the level of one twisted product) gives the elements of `F_2[D]` acting as
scalars on the untwisted part of the square component and as `0` on its twisted parts.

All proved; the cited inputs are those of `SLPieces.lean`.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical Matrix GroupIso.W15Cogen

section Sep

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

local notation "SLF" => (ClForm.linear : ClForm K n)

/-- The untwisted square is composition-disjoint from the other twisted squares. -/
theorem untwisted_compDisjoint (hn : 64 ≤ n) {f : ℕ} (he : Fintype.card K = 2 ^ f) (δ : Bool)
    {i k : ℕ} (hi : i < f) (hk : k < f) (hik : ¬(i = 0 ∧ k = 0)) :
    CompDisjoint (slPair (K := K) (n := n) 0 δ 0 δ) ⊤ (slPair (K := K) (n := n) i δ k δ) ⊤ := by
  have hf0 : 0 < f := by omega
  by_cases hik' : i = k
  · subst hik'
    have hi0 : i ≠ 0 := fun h => hik ⟨h, h⟩
    intro N P N' P' _ _ hs hs' hiso
    refine Cited.steinberg_eqTwist_disjoint (p := 2) (SLF) trivial ⟨hn, trivial⟩ 0 δ δ i δ δ
      ?_ N P N' P' hs (slSquare_nontriv hn he 0 δ hs) hs' hiso
    rintro ⟨-, h2, -⟩
    have h2' : 0 ≡ i [MOD f] := by
      have : Nat.log 2 (Fintype.card K) = f := by rw [he]; exact Nat.log_pow (by norm_num) f
      rw [← this]; exact h2
    exact not_modEq_of_lt hf0 hi (Ne.symm hi0) h2'
  · obtain ⟨S, hS, hS0, hS1⟩ := slPair_eq_sub (K := K) hn 0 δ δ
    exact W4SqR.compDisjoint_symm (compDisjoint_of_full_le (slPair_full hn he hi hk hik' δ δ)
      le_rfl S hS hS0 hS1)

theorem map_pow_mod {f : ℕ} (he : Fintype.card K = 2 ^ f) (i : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    M.map (fun z => z ^ 2 ^ i) = M.map (fun z => z ^ 2 ^ (i % f)) := by
  ext a b
  simp only [map_apply]
  have := fr_mod (p := 2) he i (M a b)
  simpa [fr_apply] using this

/-- **The separating element of `K[G]`** for the untwisted square: it acts on
`V_δ^{[i]} ⊗ V_δ^{[k]}` as `1` if `i ≡ k ≡ 0 (mod f)` and as `0` otherwise. -/
theorem sep_untwisted (hn : 64 ≤ n) {f : ℕ} (he : Fintype.card K = 2 ^ f) {G : Type*} [Group G]
    [Finite G]
    (ρ : G →* GL (Fin n) K) (hmem : ∀ g, ρ g ∈ slG K n) (hsurj : ∀ h ∈ slG K n, ∃ g, ρ g = h)
    (δ : Bool) :
    ∃ c : MonoidAlgebra K G, ∀ (i k : ℕ) (Y : Matrix (Fin n) (Fin n) K),
      ∑ g ∈ c.coeff.support, c.coeff g •
        ((((if δ then dualHom n (ρ g) else ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
            fun z => z ^ 2 ^ i) * Y *
          ((((if δ then dualHom n (ρ g) else ρ g : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K).map fun z => z ^ 2 ^ k)ᵀ)) =
        (if i % f = 0 ∧ k % f = 0 then (1 : K) else 0) • Y := by
  classical
  have hf0 : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0, pow_zero] at he; exact absurd he (Fintype.one_lt_card).ne'
    · exact h0
  let σ : G →* (SLF).derived := ρ.codRestrict _ hmem
  have hσv : ∀ g, ((σ g : (SLF).derived) : GL (Fin n) K) = ρ g := fun _ => rfl
  have hσ : Function.Surjective σ := by
    rintro ⟨h, hh⟩
    obtain ⟨g, hg⟩ := hsurj h hh
    exact ⟨g, Subtype.ext hg⟩
  let Pc : ℕ → ℕ → Representation K G (Matrix (Fin n) (Fin n) K) :=
    fun i k => (slPair (K := K) (n := n) i δ k δ).comp σ
  obtain ⟨z, hz1, hz0⟩ := exists_sep_family (k := K) (G := G)
    (fun _ : Unit => Pc 0 0)
    (fun x : {x : Fin f × Fin f // ¬((x.1 : ℕ) = 0 ∧ (x.2 : ℕ) = 0)} => Pc x.1.1 x.1.2)
    (fun _ x => compDisjoint_comp_surj σ hσ (untwisted_compDisjoint hn he δ x.1.1.2 x.1.2.2 x.2))
  have hact : ∀ (τ : Representation K G (Matrix (Fin n) (Fin n) K)) Y,
      τ.asAlgebraHom z Y = ∑ g ∈ z.coeff.support, z.coeff g • τ g Y := by
    intro τ Y
    rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  have hPc : ∀ (i k : ℕ) (g : G) (Y : Matrix (Fin n) (Fin n) K), Pc (i % f) (k % f) g Y =
      (((if δ then dualHom n (ρ g) else ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
          fun z => z ^ 2 ^ i) * Y *
        ((((if δ then dualHom n (ρ g) else ρ g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K).map fun z => z ^ 2 ^ k)ᵀ) := by
    intro i k g Y
    show slPair (K := K) (n := n) (i % f) δ (k % f) δ (σ g) Y = _
    rw [slPair_apply, hσv, twistDualHom_val, twistDualHom_val, map_pow_mod he i,
      map_pow_mod he k]
    rfl
  refine ⟨z, fun i k Y => ?_⟩
  have hi : i % f < f := Nat.mod_lt _ hf0
  have hk : k % f < f := Nat.mod_lt _ hf0
  rw [← Finset.sum_congr rfl fun g _ => congrArg (z.coeff g • ·) (hPc i k g Y), ← hact]
  by_cases h : i % f = 0 ∧ k % f = 0
  · simp only [h, and_self, ↓reduceIte, one_smul]
    rw [hz1 ()]
    rfl
  · simp only [h, ↓reduceIte, zero_smul]
    have := hz0 ⟨(⟨i % f, hi⟩, ⟨k % f, hk⟩), h⟩
    rw [this]
    rfl

/-- **The twisted products are irreducible**: for `0 < j < f`, an `L`-subspace of `Mat(n, K)`
invariant under `Y ↦ A Y (A^{[j]})ᵀ` (`A` running over the image `SL_n(K)` of `ρ` or of its
contragredient) is `0` or everything (`slPair_full`). -/
theorem twisted_irred (hn : 64 ≤ n) {f : ℕ} (he : Fintype.card K = 2 ^ f) {G : Type*} [Group G]
    (ρ : G →* GL (Fin n) K) (hmem : ∀ g, ρ g ∈ slG K n) (hsurj : ∀ h ∈ slG K n, ∃ g, ρ g = h)
    (δ : Bool) {j : ℕ} (hj0 : 0 < j) (hjf : j < f) (V : Submodule K (Matrix (Fin n) (Fin n) K))
    (hV : ∀ g, ∀ Y ∈ V,
      ((if δ then dualHom n (ρ g) else ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Y *
        ((((if δ then dualHom n (ρ g) else ρ g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K).map fun z => z ^ 2 ^ j)ᵀ) ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  let σ : G →* (SLF).derived := ρ.codRestrict _ hmem
  have hσ : Function.Surjective σ := by
    rintro ⟨h, hh⟩
    obtain ⟨g, hg⟩ := hsurj h hh
    exact ⟨g, Subtype.ext hg⟩
  have hfull := slPair_full (K := K) hn he (Nat.zero_lt_of_lt hjf) hjf (Nat.ne_of_lt hj0) δ δ
  have hfull' : envAlg ((slPair (K := K) (n := n) 0 δ j δ).comp σ) = ⊤ := by
    rw [← hfull, envAlg, envAlg, MonoidHom.coe_comp, hσ.range_comp]
  refine inv_eq_bot_or_top hfull' V fun g Y hY => ?_
  have := hV g Y hY
  show slPair (K := K) (n := n) 0 δ j δ (σ g) Y ∈ V
  have hσv : ((σ g : (SLF).derived) : GL (Fin n) K) = ρ g := rfl
  rw [slPair_apply, twistDualHom_val, twistDualHom_val, hσv]
  convert this using 3
  · ext x y
    simp
  · ext x y
    simp [iterateFrobenius_def]

end Sep

section Descent

variable {p : ℕ} [hp : Fact p.Prime] {L : Type} [Field L] [Fintype L] [CharP L p]

/-- **The descent on one twisted product.** If `c ∈ L[G]` acts on every twisted product
`X ↦ A(g)^{[i]} X (A(g)^{[k]})ᵀ` as `κ(i, k) ∈ L`, then `Σ_g Tr(μ c_g) g` acts on
`Y ↦ A Y (A^{[j]})ᵀ` as `Σ_{l < f} Fr^l(μ κ(f - l, j + (f - l)))`. -/
theorem descent_Y [Algebra (ZMod p) L] {f n : ℕ} (hf : Fintype.card L = p ^ f) {G : Type*}
    (A : G → Matrix (Fin n) (Fin n) L) (s : Finset G) (c : G → L) (κ : ℕ → ℕ → L)
    (hc : ∀ i k : ℕ, ∀ Y : Matrix (Fin n) (Fin n) L,
      ∑ g ∈ s, c g • ((A g).map (fr (p := p) i) * Y * ((A g).map (fr (p := p) k))ᵀ) =
        κ i k • Y)
    (μ : L) (Y : Matrix (Fin n) (Fin n) L) (j : ℕ) :
    ∑ g ∈ s, cL (p := p) (L := L) (Algebra.trace (ZMod p) L (μ * c g)) •
        (A g * Y * ((A g).map (fr (p := p) j))ᵀ) =
      (∑ l ∈ Finset.range f, fr (p := p) l (μ * κ (f - l) (j + (f - l)))) • Y := by
  simp only [cL_trace hf, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlf : l < f := Finset.mem_range.1 hl
  have key := hc (f - l) (j + (f - l)) (Y.map (fr (p := p) (f - l)))
  have key' := congrArg (fun M => M.map (fr (p := p) l)) key
  have e1 : l + (f - l) = f * 1 := by omega
  have e2 : l + (j + (f - l)) = j + f * 1 := by omega
  have hA : ∀ (A : Matrix (Fin n) (Fin n) L) (r : ℕ), A.map (fr (p := p) (r + f * 1)) =
      A.map (fr (p := p) r) := by
    intro A r
    ext a b
    simp only [map_apply]
    rw [← fr_add, fr_period hf]
  have hA0 : ∀ A : Matrix (Fin n) (Fin n) L, A.map (fr (p := p) (f * 1)) = A := by
    intro A
    ext a b
    simp only [map_apply, fr_period hf]
  simp only [frM_sum_smul, frM_smul, Matrix.map_mul, Matrix.transpose_map, frM_frM, e1, e2,
    hA, hA0] at key'
  have hsm : ∀ g, fr (p := p) l (μ * c g) • (A g * Y * ((A g).map (fr (p := p) j))ᵀ) =
      fr (p := p) l μ • (fr (p := p) l (c g) • (A g * Y * ((A g).map (fr (p := p) j))ᵀ)) := by
    intro g
    rw [map_mul, mul_smul]
  rw [Finset.sum_congr rfl fun g _ => hsm g, ← Finset.smul_sum, key', map_mul, mul_smul]

end Descent

end GroupIso.W20CogenSL
