import GroupIso.ThreeTensor.F1Tens.FieldQuot
import Mathlib.NumberTheory.Chebyshev

/-!
# The full statement of `tensor:compatible-field-quotients`, proof of `tensor:compatible-field-quotients`.
`GroupIso.ThreeTensor.tensor_compatible_field_quotients` (`ThreeTensor/Algebras.lean`) states the
existence of compatible embeddings into one finite field. This file adds the remaining clauses:

* the field contains `𝔽` compatibly with all quotient maps (`K ⊇ 𝔽`);
* the degree formula `[K : 𝔽] = lcm_v [K_{v} : 𝔽]`, with `[K_{v} : 𝔽] ≤ a`, so that the degree
  divides `lcm(1, …, a)`, and `lcm(1, …, a) ≤ exp((log 4 + 4) a)` (`lcm_Icc_le_exp`, from
  Chebyshev's bound) (`tensor:compatible-field-quotients`);
* uniqueness up to a common `𝔽`-Frobenius automorphism (`tensor:compatible-field-quotients`):
  `compatSys_unique` (by the vertex exponents and the Chinese remainder theorem) and the
  Frobenius form;
* the transport clause (`tensor:compatible-field-quotients`): any compatible system into a field of the same
  size differs from the constructed one by one field isomorphism.

The combined statement is `tensor_compatible_field_quotients_full`.
-/

namespace GroupIso.ThreeTensor

open Module

namespace F1Tens

/-- **`lcm(1, …, a) = exp(O(a))`** (`tensor:compatible-field-quotients`):
`lcm(1, …, a) ≤ exp((log 4 + 4) a)`, from Chebyshev's bound `ψ(x) ≤ (log 4 + 4) x`
(`Chebyshev.psi_le_const_mul_self`) and `ψ(a) = log lcm(1, …, a)`
(`Chebyshev.psi_eq_log_lcmUpto`); the manuscript argues through central binomial coefficients. -/
theorem lcm_Icc_le_exp (a : ℕ) :
    (((Finset.Icc 1 a).lcm id : ℕ) : ℝ) ≤ Real.exp ((Real.log 4 + 4) * a) := by
  have h1 := Chebyshev.psi_eq_log_lcmUpto a
  have h2 := Chebyshev.psi_le_const_mul_self (x := (a : ℝ)) (Nat.cast_nonneg a)
  have hpos : (0 : ℝ) < (Nat.lcmUpto a : ℝ) := by exact_mod_cast Nat.lcmUpto_pos a
  change (Nat.lcmUpto a : ℝ) ≤ _
  rw [← Real.exp_log hpos, ← h1]
  exact Real.exp_le_exp.2 h2

/-! ### Uniqueness of compatible families -/

section Abstract

variable {ι : Type*} [DecidableEq ι] (𝓘 : Finset ι) {G : Type*} [Group G] (τ : G)
  (E : Finset ι → Type*) [∀ I, MulAction G (E I)] (C : ∀ I J, E I → E J → Prop)

/-- **Uniqueness of glued families** (`tensor:compatible-field-quotients`). In the abstract setting of
`exists_compatible_family`, two compatible families `ψ, ψ'` differ by one common power of `τ`:
the vertex exponents are pairwise compatible modulo the `gcd` of the periods (by the pair
families), so the Chinese remainder theorem gives a common exponent, which then works on every
admissible set (by generation by the singletons, and by restriction for `∅`). -/
theorem unique_compatible_family
    (hsmul : ∀ I J (f : E I) (g : E J) (z : ℤ), C I J f g → C I J (τ ^ z • f) (τ ^ z • g))
    (horb : ∀ I, I ⊆ 𝓘 → I.card ≤ 3 → ∀ f g : E I, ∃ z : ℤ, g = τ ^ z • f)
    (huniq : ∀ I J (f f' : E I) (g : E J), I ⊆ J → J ⊆ 𝓘 → J.card ≤ 3 → C I J f g →
      C I J f' g → f = f')
    (hgen : ∀ I, I ⊆ 𝓘 → I.card ≤ 3 → I.Nonempty → ∀ h h' : E I,
      (∀ v ∈ I, ∃ x : E {v}, C {v} I x h ∧ C {v} I x h') → h = h')
    (ψ ψ' : ∀ I, I ⊆ 𝓘 → I.card ≤ 3 → E I)
    (hψ : ∀ I J (hIJ : I ⊆ J) (hJ : J ⊆ 𝓘) (hJc : J.card ≤ 3),
      C I J (ψ I (hIJ.trans hJ) ((Finset.card_le_card hIJ).trans hJc)) (ψ J hJ hJc))
    (hψ' : ∀ I J (hIJ : I ⊆ J) (hJ : J ⊆ 𝓘) (hJc : J.card ≤ 3),
      C I J (ψ' I (hIJ.trans hJ) ((Finset.card_le_card hIJ).trans hJc)) (ψ' J hJ hJc)) :
    ∃ z : ℤ, ∀ I hI hIc, ψ' I hI hIc = τ ^ z • ψ I hI hIc := by
  classical
  have hs : ∀ {v}, v ∈ 𝓘 → ({v} : Finset ι) ⊆ 𝓘 ∧ ({v} : Finset ι).card ≤ 3 := fun hv =>
    ⟨Finset.singleton_subset_iff.2 hv, by simp⟩
  rcases 𝓘.eq_empty_or_nonempty with h𝓘 | ⟨v₀, hv₀⟩
  · obtain ⟨z, hz⟩ := horb ∅ (Finset.empty_subset _) (by simp)
      (ψ ∅ (Finset.empty_subset _) (by simp)) (ψ' ∅ (Finset.empty_subset _) (by simp))
    refine ⟨z, fun I hI hIc => ?_⟩
    have : I = ∅ := Finset.subset_empty.1 (h𝓘 ▸ hI)
    subst this
    exact hz
  have hvz : ∀ v (hv : v ∈ 𝓘), ∃ z : ℤ,
      ψ' {v} (hs hv).1 (hs hv).2 = τ ^ z • ψ {v} (hs hv).1 (hs hv).2 :=
    fun v hv => horb _ (hs hv).1 (hs hv).2 _ _
  choose zv hzv using hvz
  let b : ι → ℤ := fun v => if hv : v ∈ 𝓘 then zv v hv else 0
  let m : ι → ℕ := fun v => if hv : v ∈ 𝓘 then MulAction.period τ (ψ {v} (hs hv).1 (hs hv).2)
    else 0
  -- an exponent valid on a set `J ∋ v` is congruent to the vertex exponent of `v`
  have hrestr : ∀ v (hv : v ∈ 𝓘) J (hvJ : v ∈ J) (hJ : J ⊆ 𝓘) (hJc : J.card ≤ 3) (z : ℤ),
      ψ' J hJ hJc = τ ^ z • ψ J hJ hJc → (m v : ℤ) ∣ b v - z := by
    intro v hv J hvJ hJ hJc z hz
    have h1 := hψ {v} J (Finset.singleton_subset_iff.2 hvJ) hJ hJc
    have h2 := hψ' {v} J (Finset.singleton_subset_iff.2 hvJ) hJ hJc
    have h3 := hsmul _ _ _ _ z h1
    rw [← hz] at h3
    have h4 := huniq _ _ _ _ _ (Finset.singleton_subset_iff.2 hvJ) hJ hJc h2 h3
    simp only [m, b, hv, ↓reduceDIte]
    exact (zpow_smul_eq_zpow_smul_iff τ (zv v hv) z _).1 ((hzv v hv).symm.trans h4)
  obtain ⟨c, hc⟩ := exists_int_crt 𝓘 m b fun v hv w hw => by
    have hJ : ({v, w} : Finset ι) ⊆ 𝓘 :=
      Finset.insert_subset_iff.2 ⟨hv, Finset.singleton_subset_iff.2 hw⟩
    have hJc : ({v, w} : Finset ι).card ≤ 3 := Finset.card_le_two.trans (by norm_num)
    obtain ⟨z, hz⟩ := horb _ hJ hJc (ψ _ hJ hJc) (ψ' _ hJ hJc)
    have h1 := hrestr v hv _ (by simp) hJ hJc z hz
    have h2 := hrestr w hw _ (by simp) hJ hJc z hz
    have g1 := (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left (m v) (m w))).trans h1
    have g2 := (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right (m v) (m w))).trans h2
    simpa using dvd_sub g1 g2
  have hvert : ∀ v (hv : v ∈ 𝓘), ψ' {v} (hs hv).1 (hs hv).2 = τ ^ c • ψ {v} (hs hv).1 (hs hv).2 := by
    intro v hv
    rw [hzv v hv]
    refine (zpow_smul_eq_zpow_smul_iff τ (zv v hv) c _).2 ?_
    have := hc v hv
    simp only [m, b, hv, ↓reduceDIte] at this
    simpa using dvd_neg.2 this
  refine ⟨c, fun I hI hIc => ?_⟩
  rcases I.eq_empty_or_nonempty with rfl | hIn
  · have h1 := hψ' ∅ {v₀} (Finset.empty_subset _) (hs hv₀).1 (hs hv₀).2
    have h2 := hsmul _ _ _ _ c (hψ ∅ {v₀} (Finset.empty_subset _) (hs hv₀).1 (hs hv₀).2)
    rw [← hvert v₀ hv₀] at h2
    exact huniq _ _ _ _ _ (Finset.empty_subset _) (hs hv₀).1 (hs hv₀).2 h1 h2
  · refine hgen I hI hIc hIn _ _ fun v hv => ⟨ψ' {v} (hs (hI hv)).1 (hs (hI hv)).2,
      hψ' {v} I (Finset.singleton_subset_iff.2 hv) hI hIc, ?_⟩
    have h2 := hsmul _ _ _ _ c (hψ {v} I (Finset.singleton_subset_iff.2 hv) hI hIc)
    rwa [← hvert v (hI hv)] at h2

end Abstract

/-! ### Compatible systems of field embeddings -/

variable (p : ℕ) [Fact p.Prime] {𝔽 A : Type*} [Field 𝔽] [Fintype 𝔽] [Algebra (ZMod p) 𝔽]
  [AddCommGroup A] [Module 𝔽 A] [Module (ZMod p) A] [IsScalarTower (ZMod p) 𝔽 A]

omit [Fintype 𝔽] in
/-- The scalar operators lie in every `𝓑_I`. -/
theorem scal_mem {ι : Type*} (ops : ι → Set (Module.End (ZMod p) A)) (I : Finset ι) (t : 𝔽) :
    scalarOp p t ∈ markAlg (𝔽 := 𝔽) p ops I :=
  Algebra.subset_adjoin (Or.inl ⟨t, rfl⟩)

/-- **Compatibility** of a system of embeddings `ψ_I : 𝕂_I → K` (`I ⊆ 𝓘`, `|I| ≤ 3`): the images
of `b + P_I` and `b + P_{I'}` agree whenever `b ∈ 𝓑_I`, `I ⊆ I'` (`tensor:compatible-field-quotients`). -/
def CompatSys {ι : Type*} (ops : ι → Set (Module.End (ZMod p) A)) (𝓘 : Finset ι)
    (Kq : Finset ι → Type*) [∀ I, Field (Kq I)] (φ : ∀ I, markAlg (𝔽 := 𝔽) p ops I →+* Kq I)
    {K : Type*} [Field K] (ψ : ∀ I : Finset ι, I ⊆ 𝓘 → I.card ≤ 3 → (Kq I →+* K)) : Prop :=
  ∀ (I I' : Finset ι) (hII' : I ⊆ I') (hI' : I' ⊆ 𝓘) (hc : I'.card ≤ 3)
    (b : Module.End (ZMod p) A) (hb : b ∈ markAlg (𝔽 := 𝔽) p ops I)
    (hb' : b ∈ markAlg (𝔽 := 𝔽) p ops I'),
      ψ I (hII'.trans hI') ((Finset.card_le_card hII').trans hc) (φ I ⟨b, hb⟩) =
        ψ I' hI' hc (φ I' ⟨b, hb'⟩)

omit [Fintype 𝔽] in
/-- The quotient fields have characteristic `p`. -/
theorem charP_quot {ι : Type*} (ops : ι → Set (Module.End (ZMod p) A)) (Kq : Finset ι → Type*)
    [∀ I, Field (Kq I)] (φ : ∀ I, markAlg (𝔽 := 𝔽) p ops I →+* Kq I) (I : Finset ι) :
    CharP (Kq I) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  rw [← map_natCast (φ I) p, ← map_natCast (algebraMap (ZMod p) (markAlg (𝔽 := 𝔽) p ops I)),
    ZMod.natCast_self, map_zero, map_zero]

/-- A field receiving a ring homomorphism from a field of characteristic `p` has characteristic
`p`. -/
theorem charP_of_ringHom {K L : Type*} [Field K] [Field L] [CharP K p] (ψ : K →+* L) :
    CharP L p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast ψ p,
    CharP.cast_eq_zero, map_zero]

attribute [local instance] postcompAction

set_option synthInstance.maxHeartbeats 40000 in
omit [Fintype 𝔽] in
/-- **Uniqueness of compatible systems** (`tensor:compatible-field-quotients`): two compatible systems of
embeddings into one finite field differ by one common automorphism of that field (a power of
the Frobenius over `F_p`). -/
theorem compatSys_unique {ι : Type*} [DecidableEq ι] (ops : ι → Set (Module.End (ZMod p) A))
    (𝓘 : Finset ι) (Kq : Finset ι → Type) [∀ I, Field (Kq I)]
    (φ : ∀ I, markAlg (𝔽 := 𝔽) p ops I →+* Kq I)
    (hsurj : ∀ I ⊆ 𝓘, I.card ≤ 3 → Function.Surjective (φ I))
    {K : Type} [Field K] [Finite K] (ψ ψ' : ∀ I : Finset ι, I ⊆ 𝓘 → I.card ≤ 3 → (Kq I →+* K))
    (hψ : CompatSys p ops 𝓘 Kq φ ψ) (hψ' : CompatSys p ops 𝓘 Kq φ ψ') :
    ∃ σ : K ≃+* K, ∀ I hI hc x, ψ' I hI hc x = σ (ψ I hI hc x) := by
  classical
  have : ∀ I, CharP (Kq I) p := charP_quot p ops Kq φ
  have : CharP K p := charP_of_ringHom p (ψ ∅ (Finset.empty_subset _) (by simp))
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  let _ : ∀ I, Algebra (ZMod p) (Kq I) := fun I => ZMod.algebra (Kq I) p
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  have : Algebra.IsAlgebraic (ZMod p) K := Algebra.IsAlgebraic.of_finite (ZMod p) K
  let τ : K ≃ₐ[ZMod p] K := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
  let C : ∀ I J, (Kq I →+* K) → (Kq J →+* K) → Prop := fun I J f g =>
    ∀ (b : Module.End (ZMod p) A) (hb : b ∈ markAlg (𝔽 := 𝔽) p ops I)
      (hb' : b ∈ markAlg (𝔽 := 𝔽) p ops J), f (φ I ⟨b, hb⟩) = g (φ J ⟨b, hb'⟩)
  have hsmul : ∀ I J (f : Kq I →+* K) (g : Kq J →+* K) (z : ℤ), C I J f g →
      C I J (τ ^ z • f) (τ ^ z • g) := fun I J f g z h b hb hb' => by
    simp only [postcomp_smul_apply]
    rw [h b hb hb']
  have horb : ∀ I, I ⊆ 𝓘 → I.card ≤ 3 → ∀ f g : Kq I →+* K, ∃ z : ℤ, g = τ ^ z • f := by
    intro I _ _ f g
    obtain ⟨n, hn⟩ := exists_frobenius_pow_comp p f g
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩
  have huniq : ∀ I J (f f' : Kq I →+* K) (g : Kq J →+* K), I ⊆ J → J ⊆ 𝓘 → J.card ≤ 3 →
      C I J f g → C I J f' g → f = f' := by
    intro I J f f' g hIJ hJ hJc h h'
    refine RingHom.ext fun y => ?_
    obtain ⟨⟨b, hb⟩, rfl⟩ := hsurj I (hIJ.trans hJ) ((Finset.card_le_card hIJ).trans hJc) y
    rw [h b hb (markAlg_mono p ops hIJ hb), h' b hb (markAlg_mono p ops hIJ hb)]
  have hgen : ∀ I, I ⊆ 𝓘 → I.card ≤ 3 → I.Nonempty → ∀ h h' : Kq I →+* K,
      (∀ v ∈ I, ∃ x : Kq {v} →+* K, C {v} I x h ∧ C {v} I x h') → h = h' := by
    intro I hI hIc hIn h h' hloc
    have hcl : ∀ b, b ∈ Subring.closure
        (⋃ v ∈ I, ((markAlg (𝔽 := 𝔽) p ops {v}).toSubring : Set (Module.End (ZMod p) A))) →
        b ∈ markAlg (𝔽 := 𝔽) p ops I := fun b hb =>
      Subalgebra.mem_toSubring.1 ((Subring.closure_le (t := (markAlg (𝔽 := 𝔽) p ops I).toSubring)).2
        (Set.iUnion₂_subset fun v hv =>
          markAlg_mono p ops (Finset.singleton_subset_iff.2 hv)) hb)
    have key : ∀ b (hb : b ∈ Subring.closure
        (⋃ v ∈ I, ((markAlg (𝔽 := 𝔽) p ops {v}).toSubring : Set (Module.End (ZMod p) A)))),
        h (φ I ⟨b, hcl b hb⟩) = h' (φ I ⟨b, hcl b hb⟩) := by
      intro b hb
      induction hb using Subring.closure_induction with
      | mem x hx =>
        obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.1 hx
        obtain ⟨y, hy, hy'⟩ := hloc v hv
        rw [← hy x hxv, ← hy' x hxv]
      | zero =>
        change h (φ I 0) = h' (φ I 0)
        simp
      | one =>
        change h (φ I 1) = h' (φ I 1)
        simp
      | add x y hx hy ihx ihy =>
        change h (φ I (⟨x, hcl x hx⟩ + ⟨y, hcl y hy⟩)) = h' (φ I (⟨x, hcl x hx⟩ + ⟨y, hcl y hy⟩))
        simp only [map_add, ihx, ihy]
      | neg x hx ihx =>
        change h (φ I (-⟨x, hcl x hx⟩)) = h' (φ I (-⟨x, hcl x hx⟩))
        simp only [map_neg, ihx]
      | mul x y hx hy ihx ihy =>
        change h (φ I (⟨x, hcl x hx⟩ * ⟨y, hcl y hy⟩)) = h' (φ I (⟨x, hcl x hx⟩ * ⟨y, hcl y hy⟩))
        simp only [map_mul, ihx, ihy]
    refine RingHom.ext fun y => ?_
    obtain ⟨⟨b, hb⟩, rfl⟩ := hsurj I hI hIc y
    exact key b (markAlg_le_closure p ops hIn hb)
  obtain ⟨z, hz⟩ := unique_compatible_family 𝓘 τ (fun I => Kq I →+* K) C hsmul horb huniq hgen
    ψ ψ' (fun I J hIJ hJ hJc b hb hb' => hψ I J hIJ hJ hJc b hb hb')
    (fun I J hIJ hJ hJc b hb hb' => hψ' I J hIJ hJ hJc b hb hb')
  exact ⟨(τ ^ z).toRingEquiv, fun I hI hc x => by rw [hz I hI hc]; rfl⟩

/-! ### Degrees over `𝔽` -/

/-- `x^{q^{kj}} = x` from `x^{q^k} = x`. -/
theorem pow_pow_mul_eq {L : Type*} [Monoid L] {x : L} {q k : ℕ} (h : x ^ q ^ k = x) (j : ℕ) :
    x ^ q ^ (k * j) = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

omit [Fintype 𝔽] in
/-- A finite field over `𝔽` has positive degree. -/
theorem degOver_pos {F : Type*} [Field F] [Finite F] (ι : 𝔽 →+* F) : 0 < degOver ι := by
  let _ : Algebra 𝔽 F := ι.toAlgebra
  have : Module.Finite 𝔽 F := Module.Finite.of_finite
  exact Module.finrank_pos

omit [Fintype 𝔽] in
/-- `|F| = |𝔽|^{[F : 𝔽]}`. -/
theorem card_eq_pow_degOver {F : Type*} [Field F] [Finite F] (ι : 𝔽 →+* F) :
    Nat.card F = Nat.card 𝔽 ^ degOver ι := by
  let _ : Algebra 𝔽 F := ι.toAlgebra
  have : Module.Finite 𝔽 F := Module.Finite.of_finite
  exact Module.natCard_eq_pow_finrank

/-- Every element of a finite field `F ⊇ 𝔽` satisfies `y^{q^{[F : 𝔽]}} = y`. -/
theorem pow_card_pow_degOver {F : Type*} [Field F] [Finite F] (ι : 𝔽 →+* F) (y : F) :
    y ^ (Fintype.card 𝔽 ^ degOver ι) = y := by
  have := Fintype.ofFinite F
  rw [← Nat.card_eq_fintype_card, ← card_eq_pow_degOver ι, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card y

omit [Fintype 𝔽] in
/-- Degrees multiply in towers: `[F : 𝔽] ∣ [E : 𝔽]` for `𝔽 → F → E`. -/
theorem degOver_dvd {F E : Type*} [Field F] [Field E] [Finite E] (ι : 𝔽 →+* F) (χ : F →+* E) :
    degOver ι ∣ degOver (χ.comp ι) := by
  let _ : Algebra 𝔽 F := ι.toAlgebra
  let _ : Algebra F E := χ.toAlgebra
  let _ : Algebra 𝔽 E := (χ.comp ι).toAlgebra
  have : IsScalarTower 𝔽 F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Finite F := Finite.of_injective χ χ.injective
  have : Module.Finite 𝔽 F := Module.Finite.of_finite
  have : Module.Finite F E := Module.Finite.of_finite
  exact Dvd.intro _ (Module.finrank_mul_finrank 𝔽 F E)

/-- If every element satisfies `x^{q^m} = x`, then `[F : 𝔽] ∣ m` (the order of the Frobenius is
the degree). -/
theorem degOver_dvd_of_pow {F : Type*} [Field F] [Finite F] (ι : 𝔽 →+* F) (m : ℕ)
    (h : ∀ x : F, x ^ (Fintype.card 𝔽 ^ m) = x) : degOver ι ∣ m := by
  let _ : Algebra 𝔽 F := ι.toAlgebra
  change Module.finrank 𝔽 F ∣ m
  rw [← FiniteField.orderOf_frobeniusAlgHom 𝔽 F]
  refine orderOf_dvd_of_pow_eq_one (AlgHom.ext fun x => ?_)
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply]
  exact h x

end F1Tens

variable (p : ℕ) [Fact p.Prime] {𝔽 A : Type*} [Field 𝔽] [Fintype 𝔽] [Algebra (ZMod p) 𝔽]
  [AddCommGroup A] [Module 𝔽 A] [Module (ZMod p) A] [IsScalarTower (ZMod p) 𝔽 A]

set_option synthInstance.maxHeartbeats 40000 in
open F1Tens in
/-- **`tensor:compatible-field-quotients`, full statement** (`tensor:compatible-field-quotients`). Let
`A = 𝔽^a` with `[𝔽 : F_p] = f`, `2r < a`, and let `𝓘` be a finite set of marks with operator
sets `ops v`. Suppose that for every `I ⊆ 𝓘` with `|I| ≤ 3` the algebra `𝓑_I` generated by the
scalars `𝔽` and the operators of the marks in `I` has a field quotient `φ_I : 𝓑_I → 𝕂_I` whose
annihilator `A_I` has `𝔽`-dimension at least `a - r` (`F_p`-dimension at least `f(a - r)`). Then
there are a finite field `𝕂 ⊇ 𝔽` (along `κ : 𝔽 → 𝕂`) and embeddings `ψ_I : 𝕂_I → 𝕂` such that

* the images of `b + P_I` and `b + P_{I'}` agree whenever `b ∈ 𝓑_I`, `I ⊆ I'`, `|I'| ≤ 3`
  (`CompatSys`), and the scalars of `𝔽` go to `κ` (`𝕂 ⊇ 𝔽` compatibly);
* `[𝕂 : 𝔽] = lcm_{v ∈ 𝓘} [𝕂_{v} : 𝔽]`, each `[𝕂_{v} : 𝔽] ≤ a`, hence `[𝕂 : 𝔽]` divides
  `lcm(1, …, a) ≤ exp((log 4 + 4) a)` (`tensor:compatible-field-quotients`);
* the system is unique up to a common `𝔽`-Frobenius automorphism: every compatible system `ψ'`
  into `𝕂` over `𝔽` is `ψ'_I = Frob_q^n ∘ ψ_I` for one `n`, `q = |𝔽|` (`tensor:compatible-field-quotients`);
* every compatible system into a finite field of the same size is `θ ∘ ψ` for one field
  isomorphism `θ`; in particular conjugating the represented algebras, which transports the
  quotient maps and the compatibility conditions, transports the construction by one common field
  isomorphism (`tensor:compatible-field-quotients`).

The bound `lcm(1, …, a) = exp(O(a))` is the explicit `lcm(1, …, a) ≤ exp((log 4 + 4) a)`
(`lcm_Icc_le_exp`). Not stated: the construction in `p^{O(d)}` times a polynomial (`tensor:compatible-field-quotients`), which the main line uses in the specialised form `W14T23.t3_field_maps`
(`TTI2/Deep/T/T23.lean`) and `W17FMaps`.

Proof: `tensor_compatible_field_quotients` gives compatible embeddings into some finite field
`L`; restrict them to the subfield `𝕂 = {x ∈ L : x^{q^m} = x}`, `m = lcm_v [𝕂_{v} : 𝔽]`, which
contains all images (the algebras are generated by the scalars and the singleton algebras) and
has degree dividing `m` (`degOver_dvd_of_pow`) and divisible by every `[𝕂_{v} : 𝔽]`
(`degOver_dvd`). Uniqueness is `compatSys_unique`; an automorphism fixing `𝔽` is a power of the
`𝔽`-Frobenius (`FiniteField.bijective_frobeniusAlgHom_pow`). -/
theorem tensor_compatible_field_quotients_full {ι : Type*} [DecidableEq ι]
    (ops : ι → Set (Module.End (ZMod p) A)) (𝓘 : Finset ι) (f a r : ℕ)
    (hf : finrank (ZMod p) 𝔽 = f) (ha : finrank 𝔽 A = a) (hr : 2 * r < a)
    (Kq : Finset ι → Type) [∀ I, Field (Kq I)]
    (φ : ∀ I, markAlg (𝔽 := 𝔽) p ops I →+* Kq I)
    (hφ : ∀ I ⊆ 𝓘, I.card ≤ 3 → Function.Surjective (φ I) ∧
      f * (a - r) ≤
        finrank (ZMod p) (annOf p (RingHom.ker (φ I) : Set (markAlg (𝔽 := 𝔽) p ops I)))) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (κ : 𝔽 →+* K)
      (ψ : ∀ I : Finset ι, I ⊆ 𝓘 → I.card ≤ 3 → (Kq I →+* K)),
      CompatSys p ops 𝓘 Kq φ ψ ∧
      (∀ I hI hc t, ψ I hI hc (φ I ⟨scalarOp p t, scal_mem p ops I t⟩) = κ t) ∧
      degOver κ = 𝓘.lcm (fun v => degOver ((φ {v}).comp
        (scalarHom p (markAlg (𝔽 := 𝔽) p ops {v}) (scal_mem p ops {v})))) ∧
      (∀ v ∈ 𝓘, degOver ((φ {v}).comp
        (scalarHom p (markAlg (𝔽 := 𝔽) p ops {v}) (scal_mem p ops {v}))) ≤ a) ∧
      degOver κ ∣ (Finset.Icc 1 a).lcm id ∧
      (((Finset.Icc 1 a).lcm id : ℕ) : ℝ) ≤ Real.exp ((Real.log 4 + 4) * a) ∧
      (∀ ψ' : ∀ I : Finset ι, I ⊆ 𝓘 → I.card ≤ 3 → (Kq I →+* K),
        CompatSys p ops 𝓘 Kq φ ψ' →
        (∀ I hI hc t, ψ' I hI hc (φ I ⟨scalarOp p t, scal_mem p ops I t⟩) = κ t) →
        ∃ n : ℕ, ∀ I hI hc x, ψ' I hI hc x = ψ I hI hc x ^ (Fintype.card 𝔽 ^ n)) ∧
      (∀ (K' : Type) [Field K'] [Finite K']
        (ψ' : ∀ I : Finset ι, I ⊆ 𝓘 → I.card ≤ 3 → (Kq I →+* K')),
        CompatSys p ops 𝓘 Kq φ ψ' → Nat.card K' = Nat.card K →
        ∃ θ : K ≃+* K', ∀ I hI hc x, ψ' I hI hc x = θ (ψ I hI hc x)) := by
  classical
  obtain ⟨hfin, hdim, hf0⟩ := finrank_setup_fieldQuot p (𝔽 := 𝔽) (A := A) f a hf ha (by omega)
  have : Finite A := Module.finite_of_finite (ZMod p)
  have : Finite (Module.End (ZMod p) A) :=
    Finite.of_injective (fun g : Module.End (ZMod p) A => (g : A → A)) DFunLike.coe_injective
  have : Module.Finite 𝔽 A := Module.finite_of_finrank_pos (by omega : 0 < finrank 𝔽 A)
  obtain ⟨L, hL, hLf, ψ, hψ⟩ := tensor_compatible_field_quotients p ops 𝓘 f a r hf ha hr Kq φ hφ
  have hE : (∅ : Finset ι) ⊆ 𝓘 := Finset.empty_subset _
  have hEc : (∅ : Finset ι).card ≤ 3 := by simp
  have : ∀ I, CharP (Kq I) p := charP_quot p ops Kq φ
  have : CharP L p := charP_of_ringHom p (ψ ∅ hE hEc)
  have : ExpChar L p := ExpChar.prime (Fact.out : p.Prime)
  have hq : Fintype.card 𝔽 = p ^ f := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := 𝔽), ZMod.card, hf]
  let sc : ∀ I, 𝔽 →+* Kq I := fun I =>
    (φ I).comp (scalarHom p (markAlg (𝔽 := 𝔽) p ops I) (scal_mem p ops I))
  let e : ι → ℕ := fun v => degOver (sc {v})
  let mm := 𝓘.lcm e
  let κL : 𝔽 →+* L := (ψ ∅ hE hEc).comp (sc ∅)
  have hscalL : ∀ I hI hc t, ψ I hI hc (φ I ⟨scalarOp p t, scal_mem p ops I t⟩) = κL t :=
    fun I hI hc t => (hψ ∅ I (Finset.empty_subset _) hI hc (scalarOp p t) (scal_mem p ops ∅ t)
      (scal_mem p ops I t)).symm
  have hs : ∀ {v}, v ∈ 𝓘 → ({v} : Finset ι) ⊆ 𝓘 ∧ ({v} : Finset ι).card ≤ 3 := fun hv =>
    ⟨Finset.singleton_subset_iff.2 hv, by simp⟩
  have hfinq : ∀ I (hI : I ⊆ 𝓘) (hc : I.card ≤ 3), Finite (Kq I) := fun I hI hc =>
    Finite.of_surjective _ (hφ I hI hc).1
  -- the degrees of the singleton fields
  have he : ∀ v ∈ 𝓘, 0 < e v ∧ e v ≤ a := by
    intro v hv
    obtain ⟨hsurj, hann⟩ := hφ {v} (hs hv).1 (hs hv).2
    have := hfinq {v} (hs hv).1 (hs hv).2
    refine ⟨degOver_pos (sc {v}), ?_⟩
    have hpos : 0 < finrank (ZMod p)
        (annOf p (RingHom.ker (φ {v}) : Set (markAlg (𝔽 := 𝔽) p ops {v}))) :=
      lt_of_lt_of_le (Nat.mul_pos hf0 (by omega)) hann
    have hne : annOf p (RingHom.ker (φ {v}) : Set (markAlg (𝔽 := 𝔽) p ops {v})) ≠ ⊥ :=
      fun h => by rw [h, finrank_bot] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [← ha]
    exact finrank_le_of_fieldQuot p _ (scal_mem p ops {v}) (φ {v}) hsurj hw0
      fun b hb => (mem_annOf p).1 hw b hb
  have hmm0 : mm ≠ 0 := by
    intro h
    obtain ⟨v, hv, hv0⟩ := Finset.lcm_eq_zero_iff.1 h
    exact (he v hv).1.ne' hv0
  -- the subfield `{x : x^{q^m} = x}`
  let S : Subfield L := (iterateFrobenius L p (f * mm)).eqLocusField (RingHom.id L)
  have hqm : Fintype.card 𝔽 ^ mm = p ^ (f * mm) := by rw [hq, ← pow_mul]
  have hmem : ∀ x : L, x ∈ S ↔ x ^ (Fintype.card 𝔽 ^ mm) = x := fun x => by
    rw [hqm]; exact Iff.rfl
  have hκS : ∀ t, κL t ∈ S := fun t => by
    rw [hmem]
    have h1 : (κL t) ^ (Fintype.card 𝔽 ^ 1) = κL t := by
      rw [pow_one, ← map_pow, FiniteField.pow_card]
    have h2 := pow_pow_mul_eq h1 mm
    rwa [one_mul] at h2
  have hvS : ∀ v (hv : v ∈ 𝓘) (y : Kq {v}), ψ {v} (hs hv).1 (hs hv).2 y ∈ S := by
    intro v hv y
    have := hfinq {v} (hs hv).1 (hs hv).2
    rw [hmem]
    obtain ⟨j, hj⟩ := Finset.dvd_lcm (f := e) hv
    have h1 : (ψ {v} (hs hv).1 (hs hv).2 y) ^ (Fintype.card 𝔽 ^ e v) =
        ψ {v} (hs hv).1 (hs hv).2 y := by
      rw [← map_pow, pow_card_pow_degOver (sc {v}) y]
    have h2 := pow_pow_mul_eq h1 j
    rwa [← hj] at h2
  have hmemS : ∀ I (hI : I ⊆ 𝓘) (hc : I.card ≤ 3) (b : Module.End (ZMod p) A)
      (hb : b ∈ markAlg (𝔽 := 𝔽) p ops I), ψ I hI hc (φ I ⟨b, hb⟩) ∈ S := by
    intro I hI hc b hb
    refine Algebra.adjoin_induction (p := fun b hb => ψ I hI hc (φ I ⟨b, hb⟩) ∈ S)
      ?_ ?_ ?_ ?_ hb
    · intro x hx
      rcases hx with ⟨t, rfl⟩ | hx
      · rw [hscalL I hI hc t]
        exact hκS t
      · obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.1 hx
        have hxv' : x ∈ markAlg (𝔽 := 𝔽) p ops {v} :=
          Algebra.subset_adjoin (Or.inr (Set.mem_biUnion (Finset.mem_singleton_self v) hxv))
        have key := hψ {v} I (Finset.singleton_subset_iff.2 hv) hI hc x hxv'
          (markAlg_mono p ops (Finset.singleton_subset_iff.2 hv) hxv')
        have h2 := hvS v (hI hv) (φ {v} ⟨x, hxv'⟩)
        rw [key] at h2
        exact h2
    · intro r
      have e1 : (⟨algebraMap (ZMod p) (Module.End (ZMod p) A) r,
          (markAlg (𝔽 := 𝔽) p ops I).algebraMap_mem r⟩ : markAlg (𝔽 := 𝔽) p ops I) =
          ((r.val : ℕ) : markAlg (𝔽 := 𝔽) p ops I) := by
        apply Subtype.ext
        simp only [SubringClass.coe_natCast]
        rw [← map_natCast (algebraMap (ZMod p) (Module.End (ZMod p) A)), ZMod.natCast_zmod_val]
      rw [e1, map_natCast, map_natCast]
      exact natCast_mem S _
    · intro x y hx hy ihx ihy
      have := S.add_mem ihx ihy
      rwa [← map_add, ← map_add] at this
    · intro x y hx hy ihx ihy
      have := S.mul_mem ihx ihy
      rwa [← map_mul, ← map_mul] at this
  have hψS : ∀ I (hI : I ⊆ 𝓘) (hc : I.card ≤ 3) (y : Kq I), ψ I hI hc y ∈ S := by
    intro I hI hc y
    obtain ⟨⟨b, hb⟩, rfl⟩ := (hφ I hI hc).1 y
    exact hmemS I hI hc b hb
  let ψS : ∀ I : Finset ι, I ⊆ 𝓘 → I.card ≤ 3 → (Kq I →+* S) := fun I hI hc =>
    (ψ I hI hc).codRestrict S (hψS I hI hc)
  let κS : 𝔽 →+* S := κL.codRestrict S hκS
  have hcompS : CompatSys p ops 𝓘 Kq φ ψS := fun I I' hII' hI' hc b hb hb' =>
    Subtype.ext (hψ I I' hII' hI' hc b hb hb')
  have hscalS : ∀ I hI hc t, ψS I hI hc (φ I ⟨scalarOp p t, scal_mem p ops I t⟩) = κS t :=
    fun I hI hc t => Subtype.ext (hscalL I hI hc t)
  have hdeg : degOver κS = mm := by
    refine Nat.dvd_antisymm (degOver_dvd_of_pow κS mm fun x => Subtype.ext ?_)
      (Finset.lcm_dvd fun v hv => ?_)
    · rw [SubmonoidClass.coe_pow]
      exact (hmem x).1 x.2
    · have hκ : κS = (ψS {v} (hs hv).1 (hs hv).2).comp (sc {v}) :=
        RingHom.ext fun t => (hscalS {v} (hs hv).1 (hs hv).2 t).symm
      rw [hκ]
      exact degOver_dvd (sc {v}) _
  refine ⟨S, inferInstance, inferInstance, κS, ψS, hcompS, hscalS, hdeg, fun v hv => (he v hv).2,
    ?_, lcm_Icc_le_exp a, ?_, ?_⟩
  · rw [hdeg]
    exact Finset.lcm_dvd fun v hv =>
      Finset.dvd_lcm (Finset.mem_Icc.2 ⟨(he v hv).1, (he v hv).2⟩)
  · intro ψ' hψ' hscal'
    obtain ⟨σ, hσ⟩ := compatSys_unique p ops 𝓘 Kq φ (fun I hI hc => (hφ I hI hc).1) ψS ψ'
      hcompS hψ'
    let _ : Algebra 𝔽 S := κS.toAlgebra
    have hfix : ∀ t : 𝔽, σ (algebraMap 𝔽 S t) = algebraMap 𝔽 S t := fun t => by
      change σ (κS t) = κS t
      have h1 := hσ ∅ hE hEc (φ ∅ ⟨scalarOp p t, scal_mem p ops ∅ t⟩)
      rw [hscal', hscalS] at h1
      exact h1.symm
    let σ' : S ≃ₐ[𝔽] S := AlgEquiv.ofRingEquiv (f := σ) hfix
    obtain ⟨⟨n, hlt⟩, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow 𝔽 S).2 σ'.toAlgHom
    refine ⟨n, fun I hI hc x => ?_⟩
    have h1 := congrArg (fun g : S →ₐ[𝔽] S => g (ψS I hI hc x)) hn
    simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] at h1
    rw [hσ, h1]
    rfl
  · intro K' _ _ ψ' hψ' hcard
    have := Fintype.ofFinite S
    have := Fintype.ofFinite K'
    let θ₀ : S ≃+* K' := FiniteField.ringEquivOfCardEq (K := S) (K' := K') (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard])
    let ψ'' : ∀ I : Finset ι, I ⊆ 𝓘 → I.card ≤ 3 → (Kq I →+* S) := fun I hI hc =>
      (θ₀.symm : K' →+* S).comp (ψ' I hI hc)
    have hψ'' : CompatSys p ops 𝓘 Kq φ ψ'' := fun I I' hII' hI' hc b hb hb' => by
      simp only [ψ'', RingHom.coe_comp, Function.comp_apply]
      rw [hψ' I I' hII' hI' hc b hb hb']
    obtain ⟨σ, hσ⟩ := compatSys_unique p ops 𝓘 Kq φ (fun I hI hc => (hφ I hI hc).1) ψS ψ''
      hcompS hψ''
    refine ⟨σ.trans θ₀, fun I hI hc x => ?_⟩
    rw [RingEquiv.trans_apply, ← hσ]
    simp [ψ'']

end GroupIso.ThreeTensor
