import GroupIso.Classical.Alg.Cogen.W20.SqSep

/-!
# The equal-twist squares of `Ω(Q)` separate from the distinct-twist products

A helper for `W19CogenTy.envCoverK_fqOut_omega` (`family:combined-characteristic-two-action`, `family:orthogonal-image`), namespace
`GroupIso.W21CogenO`. Let `K` be a finite field of characteristic two, `|K| = 2^f`, and
`ρ : G → Ω(Q)` onto, `Q` stable. On `Mat(n, K)` the group acts by the twisted products
`X ↦ ρ(g)^{[i]} X (ρ(g)^{[k]})ᵀ` (`V^{[i]} ⊗ V^{[k]}`; for `Ω(Q)` the dual of `V` is `V` by polar
duality, `family:binary-images`, so only the natural module occurs here).

* `omPair_full`: for `i ≢ k (mod f)` the product is absolutely irreducible
  ([SteinbergLectures, Thms 41, 43], `Cited.steinberg_twistProduct_absIrred`);
* `omSq_compDisjoint`: so it shares no simple subquotient with an equal-twist square
  `V^{[i]} ⊗ V^{[i]}`, which has the proper invariant subspace of symmetric matrices
  (`compDisjoint_of_full_le`);
* `sep_omega`: hence ("disjoint composition types separate by the two-sided Chinese remainder
  argument", `family:binary-images`) some `c ∈ K[G]` acts as `1` on every equal-twist square and as
  `0` on every distinct-twist product. Unlike the special linear case (`W20CogenSL.sep_untwisted`)
  the equal-twist squares are not separated from each other: they share the trivial composition
  factor `K ω`;
* `omTwisted_irred`: the twisted products `j ≢ 0` are irreducible.

All proved; the cited input is `Cited.steinberg_twistProduct_absIrred`.
-/

namespace GroupIso.W21CogenO

open GroupIso.Classical Matrix GroupIso.W15Cogen GroupIso.W20CogenSL GroupIso.Cited

section Pieces

variable {K : Type} [Field K] [Fintype K] [hK2 : CharP K 2] {n : ℕ}
  (Q : QuadraticForm K (Fin n → K))

local notation "OF" => (ClForm.orthogonal Q : ClForm K n)

/-- The piece `V^{[i]} ⊗ V^{[k]}` of `Ω(Q)` on `Mat(n, K)`. -/
noncomputable abbrev omPair (i k : ℕ) : Representation K (OF).derived (Matrix (Fin n) (Fin n) K) :=
  clPairRep 2 (OF) i false k false

omit [Fintype K] in
theorem omPair_apply (i k : ℕ) (g : (OF).derived) (X : Matrix (Fin n) (Fin n) K) :
    omPair Q i k g X =
      (twistHom 2 n i (g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      (twistHom 2 n k (g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := rfl

omit hK2 in
theorem twistPeriod_omega {e : ℕ} (he : Fintype.card K = 2 ^ e) : twistPeriod 2 (OF) = e := by
  simp only [twistPeriod, he]
  exact Nat.log_pow (by norm_num) e

variable {Q}

theorem omPair_full (hV : (OF).Valid) (hS : (OF).Stable) {e : ℕ} (he : Fintype.card K = 2 ^ e)
    {i k : ℕ} (hi : i < e) (hk : k < e) (hik : i ≠ k) : envAlg (omPair Q i k) = ⊤ :=
  Cited.steinberg_twistProduct_absIrred (p := 2) (OF) hV hS i k false false
    (by rw [twistPeriod_omega Q he]; exact not_modEq_of_lt hi hk hik)

omit [Fintype K] in
theorem omPair_sym (i : ℕ) (g : (OF).derived) :
    ∀ X ∈ W20CogenSL.symSub K n, omPair Q i i g X ∈ W20CogenSL.symSub K n := by
  intro X hX
  rw [omPair_apply]
  change (_ * X * _)ᵀ = _
  rw [transpose_mul, transpose_mul, transpose_transpose, show Xᵀ = X from hX, Matrix.mul_assoc]

/-- **An equal-twist square and a distinct-twist product share no simple subquotient.** -/
theorem omSq_compDisjoint (hV : (OF).Valid) (hS : (OF).Stable) {e : ℕ}
    (he : Fintype.card K = 2 ^ e) {i i' k' : ℕ} (hi' : i' < e) (hk' : k' < e) (hik' : i' ≠ k') :
    CompDisjoint (omPair Q i i) ⊤ (omPair Q i' k') ⊤ := by
  have hn : 64 ≤ n := hS.1
  refine W4SqR.compDisjoint_symm (compDisjoint_of_full_le (omPair_full hV hS he hi' hk' hik')
    le_rfl (W20CogenSL.symSub K n) (omPair_sym i) ?_ (symSub_ne_top (by omega)))
  rcases symSub_ne_bot (k := K) (n := n) with h | h
  · exact h
  · omega

end Pieces

section Sep

variable {K : Type} [Field K] [Fintype K] [hK2 : CharP K 2] {n : ℕ}
  {Q : QuadraticForm K (Fin n → K)}

local notation "OF" => (ClForm.orthogonal Q : ClForm K n)

/-- **The separating element of `K[G]`**: it acts on `V^{[i]} ⊗ V^{[k]}` as `1` if
`i ≡ k (mod f)` and as `0` otherwise. -/
theorem sep_omega (hV : (OF).Valid) (hS : (OF).Stable) {f : ℕ} (he : Fintype.card K = 2 ^ f)
    {G : Type*} [Group G] [Finite G] (ρ : G →* GL (Fin n) K) (hmem : ∀ g, ρ g ∈ omegaG Q)
    (hsurj : ∀ h ∈ omegaG Q, ∃ g, ρ g = h) :
    ∃ c : MonoidAlgebra K G, ∀ (i k : ℕ) (Y : Matrix (Fin n) (Fin n) K),
      ∑ g ∈ c.coeff.support, c.coeff g •
        (((ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (fun z => z ^ 2 ^ i) * Y *
          (((ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (fun z => z ^ 2 ^ k))ᵀ) =
        (if i % f = k % f then (1 : K) else 0) • Y := by
  classical
  have hf0 : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0, pow_zero] at he; exact absurd he (Fintype.one_lt_card).ne'
    · exact h0
  let σ : G →* (OF).derived := ρ.codRestrict _ hmem
  have hσv : ∀ g, ((σ g : (OF).derived) : GL (Fin n) K) = ρ g := fun _ => rfl
  have hσ : Function.Surjective σ := by
    rintro ⟨h, hh⟩
    obtain ⟨g, hg⟩ := hsurj h hh
    exact ⟨g, Subtype.ext hg⟩
  let Pc : ℕ → ℕ → Representation K G (Matrix (Fin n) (Fin n) K) :=
    fun i k => (omPair Q i k).comp σ
  obtain ⟨z, hz1, hz0⟩ := exists_sep_family (k := K) (G := G)
    (fun i : Fin f => Pc i i)
    (fun x : {x : Fin f × Fin f // x.1 ≠ x.2} => Pc x.1.1 x.1.2)
    (fun s x => compDisjoint_comp_surj σ hσ (omSq_compDisjoint hV hS he x.1.1.2 x.1.2.2
      (fun h => x.2 (Fin.ext h))))
  have hact : ∀ (τ : Representation K G (Matrix (Fin n) (Fin n) K)) Y,
      τ.asAlgebraHom z Y = ∑ g ∈ z.coeff.support, z.coeff g • τ g Y := by
    intro τ Y
    rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  have hPc : ∀ (i k : ℕ) (g : G) (Y : Matrix (Fin n) (Fin n) K), Pc (i % f) (k % f) g Y =
      ((ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (fun z => z ^ 2 ^ i) * Y *
        (((ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (fun z => z ^ 2 ^ k))ᵀ := by
    intro i k g Y
    show omPair Q (i % f) (k % f) (σ g) Y = _
    have ht : ∀ (r : ℕ) (h : GL (Fin n) K), ((twistHom 2 n r h : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) = (h : Matrix (Fin n) (Fin n) K).map (fun z => z ^ 2 ^ r) := by
      intro r h; ext; simp [twistHom, iterateFrobenius_def]
    rw [omPair_apply, hσv, ht, ht, map_pow_mod he i, map_pow_mod he k]
  refine ⟨z, fun i k Y => ?_⟩
  have hi : i % f < f := Nat.mod_lt _ hf0
  have hk : k % f < f := Nat.mod_lt _ hf0
  rw [← Finset.sum_congr rfl fun g _ => congrArg (z.coeff g • ·) (hPc i k g Y), ← hact]
  by_cases h : i % f = k % f
  · simp only [h, ↓reduceIte, one_smul]
    rw [hz1 ⟨k % f, hk⟩]
    rfl
  · simp only [h, ↓reduceIte, zero_smul]
    have := hz0 ⟨(⟨i % f, hi⟩, ⟨k % f, hk⟩), fun h' => h (congrArg Fin.val h')⟩
    rw [this]
    rfl

/-- **The twisted products are irreducible**: for `0 < j < f`, an `K`-subspace of `Mat(n, K)`
invariant under `Y ↦ ρ(g) Y (ρ(g)^{[j]})ᵀ` is `0` or everything (`omPair_full`). -/
theorem omTwisted_irred (hV : (OF).Valid) (hS : (OF).Stable) {f : ℕ}
    (he : Fintype.card K = 2 ^ f) {G : Type*} [Group G] (ρ : G →* GL (Fin n) K)
    (hmem : ∀ g, ρ g ∈ omegaG Q) (hsurj : ∀ h ∈ omegaG Q, ∃ g, ρ g = h) {j : ℕ} (hj0 : 0 < j)
    (hjf : j < f) (V : Submodule K (Matrix (Fin n) (Fin n) K))
    (hV' : ∀ g, ∀ Y ∈ V,
      ((ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Y *
        (((ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map fun z => z ^ 2 ^ j)ᵀ ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  let σ : G →* (OF).derived := ρ.codRestrict _ hmem
  have hσ : Function.Surjective σ := by
    rintro ⟨h, hh⟩
    obtain ⟨g, hg⟩ := hsurj h hh
    exact ⟨g, Subtype.ext hg⟩
  have hfull := omPair_full hV hS he (Nat.zero_lt_of_lt hjf) hjf (Nat.ne_of_lt hj0)
  have hfull' : envAlg ((omPair Q 0 j).comp σ) = ⊤ := by
    rw [← hfull, envAlg, envAlg, MonoidHom.coe_comp, hσ.range_comp]
  refine inv_eq_bot_or_top hfull' V fun g Y hY => ?_
  have := hV' g Y hY
  show omPair Q 0 j (σ g) Y ∈ V
  have hσv : ((σ g : (OF).derived) : GL (Fin n) K) = ρ g := rfl
  rw [omPair_apply, hσv]
  convert this using 3
  · ext x y
    simp [twistHom]
  · ext x y
    simp [twistHom, iterateFrobenius_def]

end Sep

end GroupIso.W21CogenO
