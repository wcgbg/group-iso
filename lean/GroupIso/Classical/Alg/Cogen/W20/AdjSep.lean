import GroupIso.Classical.Alg.Cogen.W20.AdjCoord
import GroupIso.Classical.Alg.Cogen.W20.SqElem

/-!
# One adjoint component: the untwisted part separates from the twisted products

A helper for `W17Cogen.envCoverK_fqOut_adjoint` (`family:binary-images`), namespace
`GroupIso.W20CogenSL`. Over the defining field `K = F_{2^f}` of a special linear factor (image
`SL_n(K)`, `n ≥ 64`), the Frobenius conjugates `V^{[i]} ⊗ V^{*[i]}` of the adjoint module `gl_n` are
composition-disjoint from the twisted products `V^{[i]} ⊗ V^{*[k]}`, `i ≢ k` (these are absolutely
irreducible of dimension `n²`, `slPair_full`, while the former have the invariant scalar line,
`slPair_eq_sub`): "Disjoint composition types separate by the two-sided Chinese remainder
argument" (`family:binary-images`). So some `c ∈ K[D]` acts as `1` on every `V^{[i]} ⊗ V^{*[i]}` and
as `0` on every `V^{[i]} ⊗ V^{*[k]}`, `i ≢ k` (`sep_adj`); its trace descent (`descent_Y2`, `family:binary-images`) is an element of `F_2[D]` acting as the identity on the untwisted part `gl_n(K)` of
the adjoint component `V ⊗_{F_2} V^*` and as `0` on its twisted parts (`exists_xS`).

All proved; the cited inputs are `Cited.steinberg_twistProduct_absIrred` (through `slPair_full`).
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical Matrix GroupIso.W15Cogen GroupIso.Classical.Alg GroupIso.W12Cogen

section Sep

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

local notation "SLF" => (ClForm.linear : ClForm K n)

/-- The adjoint conjugates are composition-disjoint from the twisted products. -/
theorem adj_compDisjoint (hn : 64 ≤ n) {f : ℕ} (he : Fintype.card K = 2 ^ f) (δ : Bool)
    {i k k' : ℕ} (hk : k < f) (hk' : k' < f) (hkk : k ≠ k') :
    CompDisjoint (slPair (K := K) (n := n) i δ i (!δ)) ⊤
      (slPair (K := K) (n := n) k δ k' (!δ)) ⊤ := by
  obtain ⟨S, hS, hS0, hS1⟩ := slPair_eq_sub (K := K) hn i δ (!δ)
  exact W4SqR.compDisjoint_symm (compDisjoint_of_full_le (slPair_full hn he hk hk' hkk δ (!δ))
    le_rfl S hS hS0 hS1)

/-- **The separating element of `K[G]`** for the adjoint conjugates: it acts on
`V_δ^{[i]} ⊗ V_{!δ}^{[k]}` as `1` if `i ≡ k (mod f)` and as `0` otherwise. -/
theorem sep_adj (hn : 64 ≤ n) {f : ℕ} (he : Fintype.card K = 2 ^ f) {G : Type*} [Group G]
    [Finite G]
    (ρ : G →* GL (Fin n) K) (hmem : ∀ g, ρ g ∈ slG K n) (hsurj : ∀ h ∈ slG K n, ∃ g, ρ g = h)
    (δ : Bool) :
    ∃ c : MonoidAlgebra K G, ∀ (i k : ℕ) (Y : Matrix (Fin n) (Fin n) K),
      ∑ g ∈ c.coeff.support, c.coeff g •
        ((((if δ then dualHom n (ρ g) else ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
            fun z => z ^ 2 ^ i) * Y *
          ((((if !δ then dualHom n (ρ g) else ρ g : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K).map fun z => z ^ 2 ^ k)ᵀ)) =
        (if i % f = k % f then (1 : K) else 0) • Y := by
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
    fun i k => (slPair (K := K) (n := n) i δ k (!δ)).comp σ
  obtain ⟨z, hz1, hz0⟩ := exists_sep_family (k := K) (G := G)
    (fun i : Fin f => Pc i i)
    (fun x : {x : Fin f × Fin f // x.1 ≠ x.2} => Pc x.1.1 x.1.2)
    (fun i x => compDisjoint_comp_surj σ hσ (adj_compDisjoint hn he δ x.1.1.2 x.1.2.2
      (fun h => x.2 (Fin.ext h))))
  have hact : ∀ (τ : Representation K G (Matrix (Fin n) (Fin n) K)) Y,
      τ.asAlgebraHom z Y = ∑ g ∈ z.coeff.support, z.coeff g • τ g Y := by
    intro τ Y
    rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  have hPc : ∀ (i k : ℕ) (g : G) (Y : Matrix (Fin n) (Fin n) K), Pc (i % f) (k % f) g Y =
      (((if δ then dualHom n (ρ g) else ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
          fun z => z ^ 2 ^ i) * Y *
        ((((if !δ then dualHom n (ρ g) else ρ g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K).map fun z => z ^ 2 ^ k)ᵀ) := by
    intro i k g Y
    show slPair (K := K) (n := n) (i % f) δ (k % f) (!δ) (σ g) Y = _
    rw [slPair_apply, hσv, twistDualHom_val, twistDualHom_val, map_pow_mod he i,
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

end Sep

section Descent

variable {p : ℕ} [hp : Fact p.Prime] {L : Type} [Field L] [Fintype L] [CharP L p]

/-- **The descent on one twisted product**, for two matrix families: if `c ∈ L[G]` acts on every
twisted product `X ↦ A₁(g)^{[i]} X (A₂(g)^{[k]})ᵀ` as `κ(i, k) ∈ L`, then `Σ_g Tr(μ c_g) g` acts on
`Y ↦ A₁ Y (A₂^{[j]})ᵀ` as `Σ_{l < f} Fr^l(μ κ(f - l, j + (f - l)))`. -/
theorem descent_Y2 [Algebra (ZMod p) L] {f n : ℕ} (hf : Fintype.card L = p ^ f) {G : Type*}
    (A₁ A₂ : G → Matrix (Fin n) (Fin n) L) (s : Finset G) (c : G → L) (κ : ℕ → ℕ → L)
    (hc : ∀ i k : ℕ, ∀ Y : Matrix (Fin n) (Fin n) L,
      ∑ g ∈ s, c g • ((A₁ g).map (fr (p := p) i) * Y * ((A₂ g).map (fr (p := p) k))ᵀ) =
        κ i k • Y)
    (μ : L) (Y : Matrix (Fin n) (Fin n) L) (j : ℕ) :
    ∑ g ∈ s, cL (p := p) (L := L) (Algebra.trace (ZMod p) L (μ * c g)) •
        (A₁ g * Y * ((A₂ g).map (fr (p := p) j))ᵀ) =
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
  have hsm : ∀ g, fr (p := p) l (μ * c g) • (A₁ g * Y * ((A₂ g).map (fr (p := p) j))ᵀ) =
      fr (p := p) l μ • (fr (p := p) l (c g) • (A₁ g * Y * ((A₂ g).map (fr (p := p) j))ᵀ)) := by
    intro g
    rw [map_mul, mul_smul]
  rw [Finset.sum_congr rfl fun g _ => hsm g, ← Finset.smul_sum, key', map_mul, mul_smul]

end Descent

/-! ### The separating element of `F_2[D]` -/

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (adjJ I a δ t₁ t₂).p]

local notation "𝒜" => adjJ I a δ t₁ t₂

omit hcI in
/-- **The separating element of the adjoint component**: some `x ∈ F_2[D]` acts as the identity
on the untwisted part `gl_n(L)` and as `0` on the twisted products `j ≠ 0`. -/
theorem exists_xS (hp : I.p = 2) (S : SqData 𝒜 a L) :
    ∃ x : kD 𝒜, ∀ (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L),
      actP S.ρ δ (!δ) j x Y = if (j : ℕ) = 0 then Y else 0 := by
  classical
  have he : Fintype.card L = 2 ^ S.f := by rw [S.hf, hp]
  obtain ⟨c, hc⟩ := @sep_adj L _ _ (charP_two_of hp) S.n S.hn S.f he (𝒜).grp _ _ S.ρ S.hmem
    S.hsurj δ
  have hfr : ∀ i (M : Matrix (Fin S.n) (Fin S.n) L),
      M.map (fr (p := I.p) i) = M.map fun z => z ^ 2 ^ i := by
    intro i M
    ext x y
    simp only [map_apply, fr_apply, hp]
  let _ : Algebra (ZMod I.p) L := ZMod.algebra L I.p
  obtain ⟨μ, hμ⟩ := exists_trace_one (p := I.p) S.hf S.hf1
  let κ : ℕ → ℕ → L := fun i k => if i % S.f = k % S.f then 1 else 0
  have hc' : ∀ (i k : ℕ) (Y : Matrix (Fin S.n) (Fin S.n) L),
      ∑ g ∈ c.coeff.support, c.coeff g •
        ((rhoM 𝒜 S.ρ δ g).map (fr (p := I.p) i) * Y *
          ((rhoM 𝒜 S.ρ (!δ) g).map (fr (p := I.p) k))ᵀ) = κ i k • Y := by
    intro i k Y
    simp only [hfr]
    exact hc i k Y
  refine ⟨∑ g ∈ c.coeff.support, Algebra.trace (ZMod I.p) L (μ * c.coeff g) •
    MonoidAlgebra.of (ZMod I.p) (𝒜).grp g, fun j Y => ?_⟩
  rw [actP_sum]
  have hd := descent_Y2 (p := I.p) S.hf (rhoM 𝒜 S.ρ δ) (rhoM 𝒜 S.ρ (!δ)) c.coeff.support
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

end GroupIso.W20CogenSL
