import GroupIso.Classical.Alg.Cogen.W21Sp.Data
import GroupIso.Classical.Alg.Cogen.W20.SqElem

/-!
# The square of a symplectic factor: the untwisted part separates from the twisted products

A helper for `W21CogenSp.envCover0_spSquare` (`family:binary-images`), namespace
`GroupIso.W21CogenSp`. Over the defining field `K = F_{2^f}` of a symplectic factor (image `Sp(B)`,
stable), the Frobenius conjugates `T^{[i]} = V^{[i]} ⊗ V^{[i]}` of the square are
composition-disjoint from the twisted products `V^{[i]} ⊗ V^{[k]}`, `i ≢ k`: these are absolutely
irreducible of dimension `n²` ([SteinbergLectures, Thms 41, 43], `Cited.steinberg_twistProduct_absIrred`,
`family:binary-images`), while the former have the invariant symmetric matrices. "Disjoint
composition types separate by the two-sided Chinese remainder argument" (`family:binary-images`): some
`c ∈ K[D]` acts as `1` on every `T^{[i]}` and as `0` on every `V^{[i]} ⊗ V^{[k]}`, `i ≢ k`
(`sep_sp`). The squares `T^{[i]}` share the trivial type, so they cannot be separated from each
other; but `c` acts on all of them alike, and its trace descent (`W20CogenSL.descent_Y`, `family:binary-images`) is an element of `F_2[D]` acting as the identity on the untwisted part `T` of
`V ⊗_{F_2} V` and as `0` on its twisted parts (`exists_xS`).

* `spPair`, `spPair_full`, `spPair_sym`, `sp_compDisjoint`, `sep_sp`;
* `sp_twisted_irred`: the twisted products `V ⊗ V^{[j]}`, `0 < j < f`, are irreducible;
* `exists_xS`: the separating element of `F_2[D]`.

All proved; the cited input is `Cited.steinberg_twistProduct_absIrred`.
-/

namespace GroupIso.W21CogenSp

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL

section Sep

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

/-- The twisted products `V^{[i]} ⊗ V^{[k]}` of `Sp(B)`. -/
noncomputable abbrev spPair (B : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (i k : ℕ) :
    Representation K (ClForm.symplectic B).derived (Matrix (Fin (2 * m)) (Fin (2 * m)) K) :=
  Cited.clPairRep 2 (ClForm.symplectic B) i false k false

omit [Fintype K] in
theorem spPair_apply (B : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (i k : ℕ)
    (g : (ClForm.symplectic B).derived) (X : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    spPair B i k g X =
      (twistDualHom 2 (2 * m) i false (g : GL (Fin (2 * m)) K) : Matrix _ _ K) * X *
      (twistDualHom 2 (2 * m) k false (g : GL (Fin (2 * m)) K) : Matrix _ _ K)ᵀ := rfl

omit [CharP K 2] in
theorem twistPeriod_sp {f : ℕ} (he : Fintype.card K = 2 ^ f)
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    Cited.twistPeriod 2 (ClForm.symplectic B) = f := by
  simp only [Cited.twistPeriod, he]
  exact Nat.log_pow (by norm_num) f

/-- **The distinct-twist products are absolutely irreducible** ([SteinbergLectures, Thms 41, 43]). -/
theorem spPair_full {B : Matrix (Fin (2 * m)) (Fin (2 * m)) K}
    (hB : (ClForm.symplectic B).Valid) (hS : (ClForm.symplectic B).Stable) {f : ℕ}
    (he : Fintype.card K = 2 ^ f) {i k : ℕ} (hi : i < f) (hk : k < f) (hik : i ≠ k) :
    GroupIso.Classical.envAlg (spPair B i k) = ⊤ :=
  Cited.steinberg_twistProduct_absIrred (p := 2) (ClForm.symplectic B) hB hS i k false false
    (by rw [twistPeriod_sp he]; exact not_modEq_of_lt hi hk hik)

omit [Fintype K] in
/-- The equal-twist squares preserve the symmetric matrices. -/
theorem spPair_sym (B : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (i : ℕ)
    (g : (ClForm.symplectic B).derived) :
    ∀ X ∈ W20CogenSL.symSub K (2 * m), spPair B i i g X ∈ W20CogenSL.symSub K (2 * m) := by
  intro X hX
  rw [spPair_apply]
  change (_ * X * _)ᵀ = _
  rw [transpose_mul, transpose_mul, transpose_transpose, show Xᵀ = X from hX, Matrix.mul_assoc]

/-- **The squares `T^{[i]}` are composition-disjoint from the distinct-twist products.** -/
theorem sp_compDisjoint {B : Matrix (Fin (2 * m)) (Fin (2 * m)) K}
    (hB : (ClForm.symplectic B).Valid) (hS : (ClForm.symplectic B).Stable) {f : ℕ}
    (he : Fintype.card K = 2 ^ f) (i : ℕ) {k k' : ℕ} (hk : k < f) (hk' : k' < f) (hkk : k ≠ k') :
    CompDisjoint (spPair B i i) ⊤ (spPair B k k') ⊤ := by
  have hn : 64 ≤ 2 * m := hS.1
  have hS0 : W20CogenSL.symSub K (2 * m) ≠ ⊥ := by
    rcases W20CogenSL.symSub_ne_bot (k := K) (n := 2 * m) with h | h
    · exact h
    · omega
  exact W4SqR.compDisjoint_symm (compDisjoint_of_full_le (spPair_full hB hS he hk hk' hkk)
    le_rfl _ (spPair_sym B i) hS0 (W20CogenSL.symSub_ne_top (by omega)))

/-- **The separating element of `K[G]`** for the squares: it acts on `V^{[i]} ⊗ V^{[k]}` as `1` if
`i ≡ k (mod f)` and as `0` otherwise. -/
theorem sep_sp {B : Matrix (Fin (2 * m)) (Fin (2 * m)) K}
    (hB : (ClForm.symplectic B).Valid) (hS : (ClForm.symplectic B).Stable) {f : ℕ}
    (he : Fintype.card K = 2 ^ f) {G : Type*} [Group G] [Finite G]
    (ρ : G →* GL (Fin (2 * m)) K) (hmem : ∀ g, ρ g ∈ spG B)
    (hsurj : ∀ h ∈ spG B, ∃ g, ρ g = h) :
    ∃ c : MonoidAlgebra K G, ∀ (i k : ℕ) (Y : Matrix (Fin (2 * m)) (Fin (2 * m)) K),
      ∑ g ∈ c.coeff.support, c.coeff g •
        (((ρ g : GL (Fin (2 * m)) K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K).map
            (fun z => z ^ 2 ^ i) * Y *
          ((((ρ g : GL (Fin (2 * m)) K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K).map
            fun z => z ^ 2 ^ k)ᵀ)) =
        (if i % f = k % f then (1 : K) else 0) • Y := by
  classical
  have hf0 : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0, pow_zero] at he; exact absurd he (Fintype.one_lt_card).ne'
    · exact h0
  let σ : G →* (ClForm.symplectic B).derived := ρ.codRestrict _ hmem
  have hσv : ∀ g, ((σ g : (ClForm.symplectic B).derived) : GL (Fin (2 * m)) K) = ρ g :=
    fun _ => rfl
  have hσ : Function.Surjective σ := by
    rintro ⟨h, hh⟩
    obtain ⟨g, hg⟩ := hsurj h hh
    exact ⟨g, Subtype.ext hg⟩
  let Pc : ℕ → ℕ → Representation K G (Matrix (Fin (2 * m)) (Fin (2 * m)) K) :=
    fun i k => (spPair B i k).comp σ
  obtain ⟨z, hz1, hz0⟩ := exists_sep_family (k := K) (G := G)
    (fun i : Fin f => Pc i i)
    (fun x : {x : Fin f × Fin f // x.1 ≠ x.2} => Pc x.1.1 x.1.2)
    (fun i x => compDisjoint_comp_surj σ hσ (sp_compDisjoint hB hS he i x.1.1.2 x.1.2.2
      (fun h => x.2 (Fin.ext h))))
  have hact : ∀ (τ : Representation K G (Matrix (Fin (2 * m)) (Fin (2 * m)) K)) Y,
      τ.asAlgebraHom z Y = ∑ g ∈ z.coeff.support, z.coeff g • τ g Y := by
    intro τ Y
    rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  have hPc : ∀ (i k : ℕ) (g : G) (Y : Matrix (Fin (2 * m)) (Fin (2 * m)) K),
      Pc (i % f) (k % f) g Y =
      ((ρ g : GL (Fin (2 * m)) K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K).map
          (fun z => z ^ 2 ^ i) * Y *
        ((((ρ g : GL (Fin (2 * m)) K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K).map
          fun z => z ^ 2 ^ k)ᵀ) := by
    intro i k g Y
    show spPair B (i % f) (k % f) (σ g) Y = _
    rw [spPair_apply, hσv, twistDualHom_val, twistDualHom_val, map_pow_mod he i,
      map_pow_mod he k]
    rfl
  refine ⟨z, fun i k Y => ?_⟩
  have hi : i % f < f := Nat.mod_lt _ hf0
  have hk : k % f < f := Nat.mod_lt _ hf0
  rw [← Finset.sum_congr rfl fun g _ => congrArg (z.coeff g • ·) (hPc i k g Y), ← hact]
  by_cases h : i % f = k % f
  · simp only [h, ↓reduceIte, one_smul]
    exact (LinearMap.congr_fun (hz1 ⟨k % f, hk⟩) Y).trans rfl
  · simp only [h, ↓reduceIte, zero_smul]
    have := hz0 ⟨(⟨i % f, hi⟩, ⟨k % f, hk⟩), fun h' => h (congrArg Fin.val h')⟩
    rw [this]
    rfl

/-- **The twisted products are irreducible**: for `0 < j < f`, an `L`-subspace of `Mat(2m, K)`
invariant under `Y ↦ A Y (A^{[j]})ᵀ` (`A` running over the image `Sp(B)` of `ρ`) is `0` or
everything. -/
theorem sp_twisted_irred {B : Matrix (Fin (2 * m)) (Fin (2 * m)) K}
    (hB : (ClForm.symplectic B).Valid) (hS : (ClForm.symplectic B).Stable) {f : ℕ}
    (he : Fintype.card K = 2 ^ f) {G : Type*} [Group G]
    (ρ : G →* GL (Fin (2 * m)) K) (hmem : ∀ g, ρ g ∈ spG B)
    (hsurj : ∀ h ∈ spG B, ∃ g, ρ g = h) {j : ℕ} (hj0 : 0 < j) (hjf : j < f)
    (V : Submodule K (Matrix (Fin (2 * m)) (Fin (2 * m)) K))
    (hV : ∀ g, ∀ Y ∈ V,
      ((ρ g : GL (Fin (2 * m)) K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K) * Y *
        ((((ρ g : GL (Fin (2 * m)) K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K).map
          fun z => z ^ 2 ^ j)ᵀ) ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  let σ : G →* (ClForm.symplectic B).derived := ρ.codRestrict _ hmem
  have hσ : Function.Surjective σ := by
    rintro ⟨h, hh⟩
    obtain ⟨g, hg⟩ := hsurj h hh
    exact ⟨g, Subtype.ext hg⟩
  have hfull := spPair_full hB hS he (Nat.zero_lt_of_lt hjf) hjf (Nat.ne_of_lt hj0)
  have hfull' : GroupIso.Classical.envAlg ((spPair B 0 j).comp σ) = ⊤ := by
    rw [← hfull, GroupIso.Classical.envAlg, GroupIso.Classical.envAlg, MonoidHom.coe_comp, hσ.range_comp]
  refine inv_eq_bot_or_top hfull' V fun g Y hY => ?_
  have := hV g Y hY
  show spPair B 0 j (σ g) Y ∈ V
  have hσv : ((σ g : (ClForm.symplectic B).derived) : GL (Fin (2 * m)) K) = ρ g := rfl
  rw [spPair_apply, twistDualHom_val, twistDualHom_val, hσv]
  convert this using 3
  · ext x y
    simp
  · ext x y
    simp [iterateFrobenius_def]

end Sep

/-! ### The separating element of `F_2[D]` -/

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {L : Type} [Field L] [Fintype L]
  [CharP L I.p]

local notation "𝒥" => sqJ I a false 0 0

/-- **The separating element of the square component**: some `x ∈ F_2[D]` acts as the identity on
the untwisted square `T = T_0` and as `0` on the twisted products `T_j`, `0 < j < f`. -/
theorem exists_xS (hp : I.p = 2) (S : SpSq I a L) :
    ∃ x : kD 𝒥, ∀ (j : Fin S.f) (Y : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L),
      actT S.ρ false j x Y = if (j : ℕ) = 0 then Y else 0 := by
  classical
  have he : Fintype.card L = 2 ^ S.f := by rw [S.hf, hp]
  obtain ⟨c, hc⟩ := @sep_sp L _ _ (charP_two_of hp) S.m S.B S.hB S.hS S.f he (𝒥).grp _ _ S.ρ
    S.hmem S.hsurj
  have hfr : ∀ i (M : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L),
      M.map (fr (p := I.p) i) = M.map fun z => z ^ 2 ^ i := by
    intro i M
    ext x y
    simp only [map_apply, fr_apply, hp]
  let _ : Algebra (ZMod I.p) L := ZMod.algebra L I.p
  obtain ⟨μ, hμ⟩ := exists_trace_one (p := I.p) S.hf S.hf1
  let κ : ℕ → ℕ → L := fun i k => if i % S.f = k % S.f then 1 else 0
  have hc' : ∀ (i k : ℕ) (Y : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L),
      ∑ g ∈ c.coeff.support, c.coeff g •
        ((rhoM 𝒥 S.ρ false g).map (fr (p := I.p) i) * Y *
          ((rhoM 𝒥 S.ρ false g).map (fr (p := I.p) k))ᵀ) = κ i k • Y := by
    intro i k Y
    simp only [hfr]
    exact hc i k Y
  refine ⟨∑ g ∈ c.coeff.support, Algebra.trace (ZMod I.p) L (μ * c.coeff g) •
    MonoidAlgebra.of (ZMod I.p) (𝒥).grp g, fun j Y => ?_⟩
  rw [actT_sum]
  have hd := descent_Y (p := I.p) S.hf (rhoM 𝒥 S.ρ false) c.coeff.support
    c.coeff κ hc' μ Y j
  simp only [fr_apply] at hd
  refine hd.trans ?_
  have hκ : ∀ l ∈ Finset.range S.f, κ (S.f - l) (j + (S.f - l)) =
      if (j : ℕ) = 0 then 1 else 0 := by
    intro l _
    simp only [κ]
    have : (S.f - l) % S.f = ((j : ℕ) + (S.f - l)) % S.f ↔ (j : ℕ) = 0 := by
      constructor
      · intro h
        have h2 := Nat.ModEq.add_right_cancel' (S.f - l) (show (0 + (S.f - l)) ≡
          ((j : ℕ) + (S.f - l)) [MOD S.f] by rw [zero_add]; exact h)
        rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt j.2] at h2
        exact h2.symm
      · intro h
        rw [h, zero_add]
    by_cases hj : (j : ℕ) = 0
    · simp [hj]
    · rw [ite_eq_right_iff.2 (fun h => absurd (this.1 h) hj),
        ite_eq_right_iff.2 (fun h => absurd h hj)]
  rw [Finset.sum_congr rfl fun l hl => by rw [hκ l hl]]
  by_cases hj : (j : ℕ) = 0
  · simp only [hj, ↓reduceIte, mul_one]
    have := cL_trace (p := I.p) S.hf μ
    simp only [fr_apply] at this
    rw [← this, hμ, map_one, one_smul]
  · rw [Finset.sum_eq_zero fun l _ => by
      simp [hj, (Fact.out : I.p.Prime).ne_zero], zero_smul]
    simp [hj]

end GroupIso.W21CogenSp
