import GroupIso.ThreeTensor.TTI2.Deep.W17Paired.Core

/-!
# Scalar quotients: uniqueness, compatibility and the translation law

Part of the mathematical core of `tensor:scalar-pairing-extraction` (statement of `tensor:scalar-pairing-extraction`, proof of `tensor:G7-proof`), for one orientation of the self-dual pattern:

> perform the following test on every set `𝒱` of at most three marks: the represented algebra
> `B_{T,𝒱}` must have a quotient onto the specified field `𝔽`, restricting to the identity on `𝔽`,
> with annihilator of `𝔽`-dimension at least `a - r`. (`tensor:scalar-pairing-extraction`)
>
> There is at most one such quotient. [...] For nested sets of at most three marks, restricting
> the larger quotient to the smaller algebra still fixes `𝔽` and has an annihilator of the
> required dimension. Uniqueness therefore makes the quotient maps compatible. In this scalar case
> no choice of a common extension field is needed. (`tensor:scalar-pairing-extraction`)
>
> Take the unique quotient value of `D_{j,T,v}` in the first orientation and denote it by
> `ℓ_{1,j,T}(x)`. The rank-defect proof [...] proves that this is independent of `v` and is
> `F_p`-linear in `x`. (`tensor:scalar-pairing-extraction`)
>
> Equation `(tensor:g7-projected-shift)` leaves all tested algebras unchanged under
> `T ↦ T + 𝒥t`. It proves both translation invariance of `Ω` and the second identity in
> `(tensor:g7-constructed-extraction)`. (`tensor:scalar-pairing-extraction`)

* `ScalarQuot`, `scalarQuot_unique`, `scalarQuot_restrict`: scalar quotients (onto `𝔽`, identity
  on `𝔽`, annihilator of dimension at least `N`) are unique when `2N > dim_{F_p} A`, and restrict
  to smaller algebras;
* `scalarQuotData`: scalar quotients of the algebras of all sets of at most three marks are
  compatible, so they form a `QuotData` with all fields equal to `𝔽` (no common extension);
* `sd_scalar_test_iff`: the test is invariant under the pairing translations;
* `sd_scalar_extraction`: **the scalar values `ℓ_{1,j,T}`** are additive (`F_p`-linear) maps,
  characterized as the unique quotient values, and `ℓ_{1,j,T+𝒥ℓ} = ℓ_{1,j,T} + ℓ_{1,j}` (the
  second identity of `(tensor:g7-constructed-extraction)` in this orientation).

The `H`-covariance (the first identity of `(tensor:g7-constructed-extraction)`, `tensor:scalar-pairing-extraction`) is in `W17Paired/Covar.lean`, for conjugation by semilinear similitudes; the
identification of the `H`-action with such maps and the computation are not formalized.
-/

namespace GroupIso.W17Paired

open Module GroupIso.ThreeTensor

variable (p : ℕ) [Fact p.Prime] {𝔽 A : Type*} [Field 𝔽] [Algebra (ZMod p) 𝔽]
  [AddCommGroup A] [Module 𝔽 A] [Module (ZMod p) A] [IsScalarTower (ZMod p) 𝔽 A]

/-! ### Scalar quotients -/

/-- **A scalar quotient** of an algebra `𝓑 ∋ 𝔽` (`tensor:scalar-pairing-extraction`): a ring homomorphism
`𝓑 → 𝔽` that is the identity on the scalars of `𝔽`, whose kernel has annihilator of
`F_p`-dimension at least `N`. -/
def ScalarQuot (𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A)) (h𝔽 : ∀ t : 𝔽, scalarOp p t ∈ 𝓑)
    (N : ℕ) (φ : 𝓑 →+* 𝔽) : Prop :=
  (∀ t, φ ⟨scalarOp p t, h𝔽 t⟩ = t) ∧ N ≤ finrank (ZMod p) (annOf p (RingHom.ker φ : Set 𝓑))

variable {p}

/-- A scalar quotient is surjective. -/
theorem ScalarQuot.surj {𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A)}
    {h𝔽 : ∀ t : 𝔽, scalarOp p t ∈ 𝓑} {N : ℕ} {φ : 𝓑 →+* 𝔽} (h : ScalarQuot p 𝓑 h𝔽 N φ) :
    Function.Surjective φ := fun t => ⟨_, h.1 t⟩

/-- **There is at most one scalar quotient** (`tensor:scalar-pairing-extraction`): two scalar quotients with
annihilators of total dimension more than `dim A` have the same kernel, and agree since every
element is congruent to a scalar modulo the kernel. -/
theorem scalarQuot_unique [Module.Finite (ZMod p) A]
    {𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A)} {h𝔽 : ∀ t : 𝔽, scalarOp p t ∈ 𝓑} {N : ℕ}
    (hN : finrank (ZMod p) A < 2 * N) {φ φ' : 𝓑 →+* 𝔽} (h : ScalarQuot p 𝓑 h𝔽 N φ)
    (h' : ScalarQuot p 𝓑 h𝔽 N φ') : φ = φ' := by
  have hk : RingHom.ker φ' = RingHom.ker φ :=
    ker_eq_of_finrank_annOf p 𝓑 φ φ' h.surj h'.surj (by have := h.2; have := h'.2; omega)
  ext b
  have hb : b - ⟨scalarOp p (φ b), h𝔽 _⟩ ∈ RingHom.ker φ' := by
    rw [hk, RingHom.mem_ker, map_sub, h.1, sub_self]
  rw [RingHom.mem_ker, map_sub, h'.1, sub_eq_zero] at hb
  exact hb.symm

/-- **The restriction of a scalar quotient to a smaller algebra is a scalar quotient** (`tensor:scalar-pairing-extraction`): it still fixes `𝔽`, and its kernel lies in the larger kernel, so its annihilator is
at least as large. -/
theorem scalarQuot_restrict [Module.Finite (ZMod p) A]
    {𝓑 𝓑' : Subalgebra (ZMod p) (Module.End (ZMod p) A)} (hle : 𝓑 ≤ 𝓑')
    {h𝔽 : ∀ t : 𝔽, scalarOp p t ∈ 𝓑} {N : ℕ} {φ' : 𝓑' →+* 𝔽}
    (h' : ScalarQuot p 𝓑' (fun t => hle (h𝔽 t)) N φ') :
    ScalarQuot p 𝓑 h𝔽 N (φ'.comp (Subalgebra.inclusion hle).toRingHom) := by
  refine ⟨fun t => h'.1 t, h'.2.trans (Submodule.finrank_mono fun w hw => ?_)⟩
  rw [mem_annOf] at hw ⊢
  intro b hb
  exact hw ⟨b, hle b.2⟩ hb

/-- The scalars lie in every algebra `markAlg`. -/
theorem scalarOp_mem' {ι : Type*} {ops : ι → Set (Module.End (ZMod p) A)} (I : Finset ι)
    (t : 𝔽) : scalarOp p t ∈ markAlg (𝔽 := 𝔽) p ops I :=
  scalarOp_mem p t

/-- **The test of `tensor:scalar-pairing-extraction` on a set `I` of marks** (`tensor:scalar-pairing-extraction`): `B_{T,I}` has a scalar quotient. -/
def ScalarTest {ι : Type*} (ops : ι → Set (Module.End (ZMod p) A)) (I : Finset ι) (N : ℕ) :
    Prop :=
  ∃ φ, ScalarQuot p (markAlg (𝔽 := 𝔽) p ops I) (scalarOp_mem' I) N φ

/-- **Scalar quotients form compatible field quotients** (`tensor:scalar-pairing-extraction`: "Uniqueness
therefore makes the quotient maps compatible. In this scalar case no choice of a common extension
field is needed"): if every set of at most three marks in `𝓘` passes the test and `2N > dim A`,
the scalar quotients, with all fields `𝔽` and identity embeddings, are a `QuotData`. -/
noncomputable def scalarQuotData [Module.Finite (ZMod p) A] {ι : Type*}
    {ops : ι → Set (Module.End (ZMod p) A)} {𝓘 : Finset ι} {N : ℕ}
    (hN : finrank (ZMod p) A < 2 * N)
    (htest : ∀ I ⊆ 𝓘, I.card ≤ 3 → ScalarTest (𝔽 := 𝔽) ops I N) :
    QuotData (𝔽 := 𝔽) p ops 𝓘 N where
  Kq _ := 𝔽
  φ I hI hc := (htest I hI hc).choose
  surj I hI hc := (htest I hI hc).choose_spec.surj
  ann I hI hc := (htest I hI hc).choose_spec.2
  K := 𝔽
  ψ _ _ _ := RingHom.id 𝔽
  compat I I' hII' hI' hc b hb hb' := by
    have hle := markAlg_mono (𝔽 := 𝔽) p ops hII'
    have h1 := scalarQuot_unique hN
      (htest I (hII'.trans hI') ((Finset.card_le_card hII').trans hc)).choose_spec
      (scalarQuot_restrict hle (htest I' hI' hc).choose_spec)
    simp only [RingHom.id_apply]
    rw [h1]
    rfl

/-- In the scalar case, the common image of `𝔽` is the identity. -/
theorem iota_scalarQuotData [Module.Finite (ZMod p) A] {ι J : Type*} {pt : ι → A}
    {P : ι → Module.End (ZMod p) A} {M : J → A →ₗ[ZMod p] Module.End (ZMod p) A} {𝓘 : Finset ι}
    {N : ℕ} (hN : finrank (ZMod p) A < 2 * N)
    (htest : ∀ I ⊆ 𝓘, I.card ≤ 3 → ScalarTest (𝔽 := 𝔽) (markOps p P (cD p pt P M)) I N)
    (t : 𝔽) : iota (scalarQuotData hN htest) t = t :=
  (htest ∅ (Finset.empty_subset _) (by simp)).choose_spec.1 t

/-- The test passes on a smaller algebra (restriction of the scalar quotient). -/
theorem scalarTest_of_le [Module.Finite (ZMod p) A] {ι : Type*}
    {ops ops' : ι → Set (Module.End (ZMod p) A)} {I : Finset ι} {N : ℕ}
    (hle : markAlg (𝔽 := 𝔽) p ops' I ≤ markAlg (𝔽 := 𝔽) p ops I)
    (h : ScalarTest (𝔽 := 𝔽) ops I N) : ScalarTest (𝔽 := 𝔽) ops' I N :=
  ⟨_, scalarQuot_restrict hle h.choose_spec⟩

/-! ### The self-dual pattern -/

section SelfDual

variable [Fintype 𝔽] [Module.Finite (ZMod p) A] [Fintype A] {b : A → A → 𝔽}

omit [Fintype 𝔽] [Fintype A] in
/-- **The test is invariant under the pairing translations** (`tensor:scalar-pairing-extraction`: equation
`(tensor:g7-projected-shift)` "leaves all tested algebras unchanged under `T ↦ T + 𝒥t`. It
proves [...] translation invariance of `Ω`"). -/
theorem sd_scalar_test_iff (hb : ReflForm b) {J : Type*}
    {M M' : J → A →ₗ[ZMod p] Module.End (ZMod p) A} {ℓ₁ : J → A → 𝔽}
    (hD' : ∀ j v, cD p sdPt (sdProj p hb) M' j v =
      cD p sdPt (sdProj p hb) M j v + scalarOp p (ℓ₁ j (sdPt v)) ∘ₗ sdProj p hb v)
    (I : Finset (SDMark b)) (N : ℕ) :
    ScalarTest (𝔽 := 𝔽) (markOps p (sdProj p hb) (cD p sdPt (sdProj p hb) M')) I N ↔
      ScalarTest (𝔽 := 𝔽) (markOps p (sdProj p hb) (cD p sdPt (sdProj p hb) M)) I N := by
  have e := sd_algebras_eq p hb M M' ℓ₁ hD' I
  exact ⟨scalarTest_of_le e.symm.le, scalarTest_of_le e.le⟩

/-- **The scalar pairing values of one orientation** (`tensor:scalar-pairing-extraction`, for the self-dual pattern): suppose every set of at most three marks passes the test
for `T`, with `N > 12 f` (`f(a - r)`) and `2N > dim_{F_p} A`. Then the test also passes for
`T' = T + 𝒥ℓ`, and there are additive (`F_p`-linear) maps `ℓ_{1,j,T} : A → 𝔽` such that the value
of the (unique) scalar quotient of `B_{T,{v}}` at `D_{j,T,v}` is `ℓ_{1,j,T}(x)` for every mark `v`
above `x`, and the value of the scalar quotient of `B_{T',{v}}` at `D_{j,T',v}` is
`ℓ_{1,j,T}(x) + ℓ_{1,j}(x)`: the second identity of `(tensor:g7-constructed-extraction)` in this
orientation. -/
theorem sd_scalar_extraction (hb : ReflForm b) (hnd : ∀ x : A, x ≠ 0 → ∃ y, b y x ≠ 0)
    {J : Type*} (q₀ : A →ₗ[ZMod p] A →ₗ[ZMod p] ZMod p) (hq₀ : ∀ u, (∀ z, q₀ u z = 0) → u = 0)
    (tr : 𝔽 →ₗ[ZMod p] ZMod p) (hqb : ∀ u w, q₀ u w = tr (b u w))
    (T T' : J → A → A → A → ZMod p) (ℓ₁ ℓ₂ ℓ₃ : J → A → 𝔽)
    (hT' : ∀ j x y z, T' j x y z =
      T j x y z + tr (ℓ₁ j x * b y z + ℓ₂ j y * b x z + ℓ₃ j z * b x y))
    (M M' : J → A →ₗ[ZMod p] Module.End (ZMod p) A) (hM : ∀ j x y z, q₀ (M j x y) z = T j x y z)
    (hM' : ∀ j x y z, q₀ (M' j x y) z = T' j x y z) {N : ℕ}
    (hN : 12 * finrank (ZMod p) 𝔽 < N) (hN2 : finrank (ZMod p) A < 2 * N)
    (htest : ∀ I : Finset (SDMark b), I.card ≤ 3 →
      ScalarTest (𝔽 := 𝔽) (markOps p (sdProj p hb) (cD p sdPt (sdProj p hb) M)) I N) :
    (∀ I : Finset (SDMark b), I.card ≤ 3 →
      ScalarTest (𝔽 := 𝔽) (markOps p (sdProj p hb) (cD p sdPt (sdProj p hb) M')) I N) ∧
    ∃ ℓT : J → A →+ 𝔽,
      (∀ j (v : SDMark b) (φ : markAlg (𝔽 := 𝔽) p
          (markOps p (sdProj p hb) (cD p sdPt (sdProj p hb) M)) {v} →+* 𝔽),
        ScalarQuot p _ (scalarOp_mem' {v}) N φ →
          φ ⟨_, cD_mem p (Finset.mem_singleton_self v) j⟩ = ℓT j (sdPt v)) ∧
      (∀ j (v : SDMark b) (φ' : markAlg (𝔽 := 𝔽) p
          (markOps p (sdProj p hb) (cD p sdPt (sdProj p hb) M')) {v} →+* 𝔽),
        ScalarQuot p _ (scalarOp_mem' {v}) N φ' →
          φ' ⟨_, cD_mem p (Finset.mem_singleton_self v) j⟩ = ℓT j (sdPt v) + ℓ₁ j (sdPt v)) := by
  have hD' := sd_projected_shift p hb q₀ hq₀ tr hqb T T' ℓ₁ ℓ₂ ℓ₃ hT' M M' hM hM'
  refine ⟨fun I hc => (sd_scalar_test_iff hb hD' I N).2 (htest I hc), ?_⟩
  have htest' : ∀ I ⊆ (Finset.univ : Finset (SDMark b)), I.card ≤ 3 →
      ScalarTest (𝔽 := 𝔽) (markOps p (sdProj p hb) (cD p sdPt (sdProj p hb) M)) I N :=
    fun I _ hc => htest I hc
  set Q := scalarQuotData hN2 htest'
  obtain ⟨lam, hlam⟩ := sd_values p hb hnd hN Q
  have hv1 : ∀ v : SDMark b, v ∈ ({v} : Finset (SDMark b)) := Finset.mem_singleton_self
  -- every scalar quotient of `B_{T,{v}}` is the one chosen in `Q`
  have huniq : ∀ (v : SDMark b) (φ : markAlg (𝔽 := 𝔽) p
      (markOps p (sdProj p hb) (cD p sdPt (sdProj p hb) M)) {v} →+* 𝔽),
      ScalarQuot p _ (scalarOp_mem' {v}) N φ →
        φ = Q.φ {v} (Finset.subset_univ _) (card_singleton_le v) := fun v φ hφ =>
    scalarQuot_unique hN2 hφ (htest' {v} (Finset.subset_univ _) (card_singleton_le v)).choose_spec
  refine ⟨lam, fun j v φ hφ => ?_, fun j v φ' hφ' => ?_⟩
  · refine Eq.trans ?_ (hlam j v)
    rw [huniq v φ hφ]
    rfl
  · have e := sd_algebras_eq p hb M M' ℓ₁ hD' {v}
    have hφ'' := scalarQuot_restrict (h𝔽 := scalarOp_mem' {v}) e.symm.le hφ'
    have h1 := huniq v _ hφ''
    have h2 := sd_value_shift p hb hD' hN Q j v
    rw [iota_scalarQuotData, hlam j v] at h2
    refine Eq.trans ?_ h2
    exact RingHom.congr_fun h1 ⟨_, cD_shift_mem hD' (hv1 v) j⟩

end SelfDual

end GroupIso.W17Paired
