import GroupIso.Classical.CharTwo.Common

/-!
# Injectivity over an enveloping algebra from a cogenerating functional

A criterion for `IsAInjectiveK` (`family:dual-right-evaluation`, equation `family:dual-right-evaluation`), copied
with its proof from `GroupIso.Classical.P6bC2Sq.isAInjectiveK_of_functional` (another branch of the
same wave, file `Classical/P6bC2Sq/InjGeneral.lean`): let `𝒜 = Span_K ρA(G)`, acting on `W` through
a linear map `π` with `π(ρA(g)) = ρ(g)`, let `e ∈ 𝒜` be an idempotent and `μ` a linear functional
on `W` vanishing on `P`. If `N/P` is identified with the dual of the right ideal `e𝒜` by
`t ↦ (b ↦ μ(π(e b) t))` (injective modulo `P`: `huniq`; onto the functionals of `e𝒜`: `hsurj`),
then `N/P` is injective over `𝒜`.

New here:

* `hsurj_of_faithful`: the surjectivity hypothesis follows from faithfulness of the pairing on the
  right ideal (`μ(π(e b) N) = 0` forces `e b = 0`), by finite-dimensional duality.
* `isIndecK_of_socle`: indecomposability from an essential socle.
* `mem_envAlg_invariant`: a subspace invariant under the group is invariant under its enveloping
  algebra.

Helpers for `GroupIso.Classical.orthInjModels_spec` (`family:orthogonal-image`).
-/

namespace GroupIso.Classical.P6bC2Img

open GroupIso.Classical

section General

variable {K : Type} [Field K]

/-- `c ↦ Σ_g c_g ρ(g)`. -/
noncomputable def linRep {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
    (ρ : Representation K G W) : (G →₀ K) →ₗ[K] Module.End K W :=
  Finsupp.linearCombination K (fun g => ρ g)

theorem linRep_apply {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
    (ρ : Representation K G W) (c : G →₀ K) : linRep ρ c = c.sum fun g k => k • ρ g := by
  simp [linRep, Finsupp.linearCombination_apply]

theorem linRep_single {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
    (ρ : Representation K G W) (g : G) : linRep ρ (Finsupp.single g 1) = ρ g := by
  simp [linRep]

/-- A representation `σ` satisfying the linear relations of `ρA` is acted on by `End(WA)` through
a linear map sending `Σ c_g ρA(g)` to `Σ c_g σ(g)`. -/
theorem exists_act {G WA U : Type*} [Group G] [AddCommGroup WA] [Module K WA] [AddCommGroup U]
    [Module K U] (ρA : Representation K G WA) (σ : Representation K G U)
    (hrel : ∀ c : G →₀ K, linRep ρA c = 0 → linRep σ c = 0) :
    ∃ act : Module.End K WA →ₗ[K] Module.End K U, ∀ c, act (linRep ρA c) = linRep σ c := by
  have hker : LinearMap.ker (linRep ρA) ≤ LinearMap.ker (linRep σ) := fun c hc => hrel c hc
  let ψ : LinearMap.range (linRep ρA) →ₗ[K] Module.End K U :=
    ((LinearMap.ker (linRep ρA)).liftQ (linRep σ) hker) ∘ₗ
      ((linRep ρA).quotKerEquivRange.symm : LinearMap.range (linRep ρA) →ₗ[K] _)
  obtain ⟨act, hact⟩ := LinearMap.exists_extend ψ
  refine ⟨act, fun c => ?_⟩
  have := LinearMap.congr_fun hact ⟨linRep ρA c, LinearMap.mem_range_self _ c⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at this
  rw [this]
  simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- A linear map sending `ρA(g)` to `σ(g)` is multiplicative on the enveloping algebra. -/
theorem act_mul {G WA U : Type*} [Group G] [AddCommGroup WA] [Module K WA] [AddCommGroup U]
    [Module K U] (ρA : Representation K G WA) (σ : Representation K G U)
    (act : Module.End K WA →ₗ[K] Module.End K U) (hact : ∀ g, act (ρA g) = σ g)
    {a b : Module.End K WA} (ha : a ∈ envAlg ρA) (hb : b ∈ envAlg ρA) :
    act (a * b) = act a * act b := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hx
      obtain ⟨h, rfl⟩ := hy
      rw [← map_mul, hact, hact, hact, map_mul]
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | smul c y _ hy => rw [mul_smul_comm, map_smul, map_smul, hy, mul_smul_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]
  | smul c x _ hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_mul_assoc]

/-- A subspace invariant under `σ(G)` is invariant under the image of the enveloping algebra. -/
theorem act_mem {G WA U : Type*} [Group G] [AddCommGroup WA] [Module K WA] [AddCommGroup U]
    [Module K U] (ρA : Representation K G WA) (σ : Representation K G U)
    (act : Module.End K WA →ₗ[K] Module.End K U) (hact : ∀ g, act (ρA g) = σ g)
    (U₀ : Submodule K U) (hU₀ : ∀ g, ∀ u ∈ U₀, σ g u ∈ U₀) {b : Module.End K WA}
    (hb : b ∈ envAlg ρA) : ∀ u ∈ U₀, act b u ∈ U₀ := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    intro u hu
    rw [hact]
    exact hU₀ g u hu
  | zero => intro u _; simp
  | add x y _ _ hx hy =>
    intro u hu
    rw [map_add, LinearMap.add_apply]
    exact add_mem (hx u hu) (hy u hu)
  | smul c x _ hx =>
    intro u hu
    rw [map_smul, LinearMap.smul_apply]
    exact U₀.smul_mem c (hx u hu)

/-- **Injectivity from a cogenerating functional** (equation `family:dual-right-evaluation`): see the module docstring. -/
theorem isAInjectiveK_of_functional {G WA W : Type*} [Group G] [AddCommGroup WA] [Module K WA]
    [AddCommGroup W] [Module K W] (ρA : Representation K G WA) (ρ : Representation K G W)
    (N P : Submodule K W) (hN : ∀ g, ∀ x ∈ N, ρ g x ∈ N) (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P)
    (π : Module.End K WA →ₗ[K] Module.End K W) (hπ : ∀ g, π (ρA g) = ρ g)
    (e : Module.End K WA) (he : e ∈ envAlg ρA) (hee : e * e = e)
    (μ : W →ₗ[K] K) (hμP : ∀ t ∈ P, μ t = 0)
    (huniq : ∀ t ∈ N, (∀ b ∈ envAlg ρA, μ (π (e * b) t) = 0) → t ∈ P)
    (hsurj : ∀ χ : Module.End K WA →ₗ[K] K, (∀ b ∈ envAlg ρA, χ (e * b) = χ b) →
      ∃ t ∈ N, ∀ b ∈ envAlg ρA, μ (π (e * b) t) = χ b) :
    IsAInjectiveK ρA ρ N P := by
  intro U _ _ σ hrel U₀ hU₀ f hfN hf
  have hmulA : ∀ {a b}, a ∈ envAlg ρA → b ∈ envAlg ρA → a * b ∈ envAlg ρA := by
    intro a b ha hb
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g, rfl⟩ := hx
        obtain ⟨h, rfl⟩ := hy
        exact Submodule.subset_span ⟨g * h, map_mul ρA g h⟩
      | zero => rw [mul_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  have hgA : ∀ g, ρA g ∈ envAlg ρA := fun g => Submodule.subset_span ⟨g, rfl⟩
  -- the action of the enveloping algebra on `U`
  obtain ⟨act, hact⟩ := exists_act ρA σ (fun c hc => by
    have := hrel c (by rw [linRep_apply] at hc; exact hc)
    rw [linRep_apply]; exact this)
  have hactg : ∀ g, act (ρA g) = σ g := fun g => by
    rw [← linRep_single, hact, linRep_single]
  have hactmul : ∀ {a b}, a ∈ envAlg ρA → b ∈ envAlg ρA → act (a * b) = act a * act b :=
    fun ha hb => act_mul ρA σ act hactg ha hb
  have hπmul : ∀ {a b}, a ∈ envAlg ρA → b ∈ envAlg ρA → π (a * b) = π a * π b :=
    fun ha hb => act_mul ρA ρ π hπ ha hb
  have hU₀b : ∀ b ∈ envAlg ρA, ∀ u ∈ U₀, act b u ∈ U₀ :=
    fun b hb => act_mem ρA σ act hactg U₀ hU₀ hb
  have hNb : ∀ b ∈ envAlg ρA, ∀ t ∈ N, π b t ∈ N := fun b hb => act_mem ρA ρ π hπ N hN hb
  have hPb : ∀ b ∈ envAlg ρA, ∀ t ∈ P, π b t ∈ P := fun b hb => act_mem ρA ρ π hπ P hP hb
  -- `f` is equivariant modulo `P` for the whole enveloping algebra on `U₀`
  have hfb : ∀ b ∈ envAlg ρA, ∀ u ∈ U₀, f (act b u) - π b (f u) ∈ P := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      intro u hu
      rw [hactg, hπ]
      exact hf g u hu
    | zero => intro u _; simp
    | add x y _ _ hx hy =>
      intro u hu
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add]
      convert add_mem (hx u hu) (hy u hu) using 1
      abel
    | smul c x _ hx =>
      intro u hu
      rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub]
      exact P.smul_mem c (hx u hu)
  -- the functional on `U₀` and its extension to `U`
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (μ ∘ₗ π e ∘ₗ f ∘ₗ U₀.subtype)
  have hφu : ∀ u ∈ U₀, φ u = μ (π e (f u)) := fun u hu => LinearMap.congr_fun hφ ⟨u, hu⟩
  -- `u ↦ (b ↦ φ(e b u))` and `t ↦ (b ↦ μ(π(e b) t))`, as functionals on the enveloping algebra
  let Χ : U →ₗ[K] (envAlg ρA →ₗ[K] K) := LinearMap.mk₂ K
    (fun u b => φ (act (e * (b : Module.End K WA)) u))
    (fun u₁ u₂ b => by simp)
    (fun c u b => by simp)
    (fun u b₁ b₂ => by simp [mul_add])
    (fun c u b => by simp)
  let Θ : N →ₗ[K] (envAlg ρA →ₗ[K] K) := LinearMap.mk₂ K
    (fun t b => μ (π (e * (b : Module.End K WA)) t))
    (fun t₁ t₂ b => by simp)
    (fun c t b => by simp)
    (fun t b₁ b₂ => by simp [mul_add])
    (fun c t b => by simp)
  have hΧ : ∀ u, Χ u ∈ LinearMap.range Θ := by
    intro u
    let χ : Module.End K WA →ₗ[K] K :=
      φ ∘ₗ LinearMap.applyₗ u ∘ₗ act ∘ₗ LinearMap.mulLeft K e
    have hχ : ∀ b, χ b = φ (act (e * b) u) := fun b => rfl
    obtain ⟨t, htN, ht⟩ := hsurj χ (fun b _ => by rw [hχ, hχ, ← mul_assoc, hee])
    refine ⟨⟨t, htN⟩, LinearMap.ext fun b => ?_⟩
    show μ (π (e * (b : Module.End K WA)) t) = φ (act (e * (b : Module.End K WA)) u)
    rw [ht b b.2, hχ]
  let bU := Module.Free.chooseBasis K U
  let pre : Module.Free.ChooseBasisIndex K U → N := fun i => Classical.choose (hΧ (bU i))
  have hpre : ∀ i, Θ (pre i) = Χ (bU i) := fun i => Classical.choose_spec (hΧ (bU i))
  let s : U →ₗ[K] N := bU.constr K pre
  have hs : Θ ∘ₗ s = Χ := bU.ext fun i => by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, hpre]
  let f' : U →ₗ[K] W := N.subtype ∘ₗ s
  have hf'N : ∀ u, f' u ∈ N := fun u => (s u).2
  have key : ∀ u, ∀ b ∈ envAlg ρA, μ (π (e * b) (f' u)) = φ (act (e * b) u) := by
    intro u b hb
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun hs u) ⟨b, hb⟩
    simpa [Θ, Χ, f'] using h1
  refine ⟨f', hf'N, fun g u => ?_, fun u hu => ?_⟩
  · refine huniq _ (N.sub_mem (hf'N _) (hN g _ (hf'N u))) fun b hb => ?_
    have hb' : b * ρA g ∈ envAlg ρA := hmulA hb (hgA g)
    have h1 : π (e * b) (ρ g (f' u)) = π (e * (b * ρA g)) (f' u) := by
      rw [← mul_assoc, hπmul (hmulA he hb) (hgA g), hπ g]; rfl
    have h2 : act (e * (b * ρA g)) u = act (e * b) (σ g u) := by
      rw [← mul_assoc, hactmul (hmulA he hb) (hgA g), hactg g]; rfl
    rw [map_sub, map_sub, key _ b hb, h1, key u _ hb', h2, sub_self]
  · refine huniq _ (N.sub_mem (hf'N _) (hfN u hu)) fun b hb => ?_
    have heb := hmulA he hb
    rw [map_sub, map_sub, key u b hb, hφu _ (hU₀b _ heb u hu)]
    have h1 : π e (f (act (e * b) u) - π (e * b) (f u)) ∈ P := hPb e he _ (hfb _ heb u hu)
    have h2 := hμP _ h1
    have h3 : π e (π (e * b) (f u)) = π (e * b) (f u) := by
      rw [← mul_apply_eq_comp, ← hπmul he heb, ← mul_assoc, hee]
    rw [map_sub, map_sub, h3] at h2
    exact h2

/-- The enveloping algebra is closed under products. -/
theorem envAlg_mul_mem {G WA : Type*} [Group G] [AddCommGroup WA] [Module K WA]
    (ρA : Representation K G WA) {a b : Module.End K WA} (ha : a ∈ envAlg ρA)
    (hb : b ∈ envAlg ρA) : a * b ∈ envAlg ρA := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hx
      obtain ⟨h, rfl⟩ := hy
      exact Submodule.subset_span ⟨g * h, map_mul ρA g h⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- **Surjectivity from faithfulness** (finite-dimensional duality): if `μ(π(e b) N) = 0` forces
`e b = 0` for `b ∈ 𝒜`, then every functional `χ` with `χ(e b) = χ(b)` on `𝒜` is of the form
`b ↦ μ(π(e b) t)` with `t ∈ N`. -/
theorem hsurj_of_faithful {G WA W : Type*} [Group G] [AddCommGroup WA] [Module K WA]
    [FiniteDimensional K WA] [AddCommGroup W] [Module K W] (ρA : Representation K G WA)
    (N : Submodule K W) (π : Module.End K WA →ₗ[K] Module.End K W) (e : Module.End K WA)
    (μ : W →ₗ[K] K)
    (hfaith : ∀ b ∈ envAlg ρA, (∀ t ∈ N, μ (π (e * b) t) = 0) → e * b = 0) :
    ∀ χ : Module.End K WA →ₗ[K] K, (∀ b ∈ envAlg ρA, χ (e * b) = χ b) →
      ∃ t ∈ N, ∀ b ∈ envAlg ρA, μ (π (e * b) t) = χ b := by
  intro χ hχ
  set E := envAlg ρA
  let Θ : N →ₗ[K] Module.Dual K E := LinearMap.mk₂ K
    (fun t b => μ (π (e * (b : Module.End K WA)) t))
    (fun t₁ t₂ b => by simp)
    (fun c t b => by simp)
    (fun t b₁ b₂ => by simp [mul_add])
    (fun c t b => by simp)
  have hΘ : ∀ t b, Θ t b = μ (π (e * (b : Module.End K WA)) t) := fun _ _ => rfl
  let χ' : Module.Dual K E := χ ∘ₗ E.subtype
  have hmem : χ' ∈ LinearMap.range Θ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range Θ),
      Submodule.mem_dualAnnihilator]
    intro b hb
    rw [Submodule.mem_dualCoannihilator] at hb
    have h0 : e * (b : Module.End K WA) = 0 :=
      hfaith b b.2 fun t ht => by
        have := hb (Θ ⟨t, ht⟩) (LinearMap.mem_range_self _ _)
        rwa [hΘ] at this
    show χ (b : Module.End K WA) = 0
    rw [← hχ b b.2, h0, map_zero]
  obtain ⟨t, ht⟩ := hmem
  refine ⟨t, t.2, fun b hb => ?_⟩
  have := LinearMap.congr_fun ht ⟨b, hb⟩
  rw [hΘ] at this
  exact this

/-- A subspace invariant under `ρ(G)` is invariant under the enveloping algebra. -/
theorem mem_envAlg_invariant {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
    (ρ : Representation K G W) (M : Submodule K W) (hM : ∀ g, ∀ x ∈ M, ρ g x ∈ M)
    {b : Module.End K W} (hb : b ∈ envAlg ρ) : ∀ x ∈ M, b x ∈ M := by
  induction hb using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    exact hM g
  | zero => intro x _; simp
  | add y z _ _ hy hz => intro x hx; exact M.add_mem (hy x hx) (hz x hx)
  | smul c y _ hy => intro x hx; exact M.smul_mem c (hy x hx)

/-- **Indecomposability from an essential socle**: if `P < N` and every invariant `M` with
`P < M ≤ N` contains a fixed `S` with `S ≰ P`, then `N/P` is indecomposable. -/
theorem isIndecK_of_socle {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
    (ρ : Representation K G W) (N P S : Submodule K W) (hlt : P < N) (hS : ¬ S ≤ P)
    (hsoc : ∀ M : Submodule K W, (∀ g, ∀ x ∈ M, ρ g x ∈ M) → P < M → M ≤ N → S ≤ M) :
    IsIndecK ρ N P := by
  refine ⟨hlt, fun N₁ N₂ hP₁ hP₂ h₁ h₂ hinf hsup => ?_⟩
  by_contra hne
  push Not at hne
  have hS₁ := hsoc N₁ h₁ (lt_of_le_of_ne hP₁ (Ne.symm hne.1)) (hsup ▸ le_sup_left)
  have hS₂ := hsoc N₂ h₂ (lt_of_le_of_ne hP₂ (Ne.symm hne.2)) (hsup ▸ le_sup_right)
  exact hS (hinf ▸ le_inf hS₁ hS₂)


/-- `a ↦ a ⊕ a`, `End(W) → End(W ⊕ W)` (copied from `P6bC2Sq.diagEnd`). -/
def diagEnd (W : Type*) [AddCommGroup W] [Module K W] :
    Module.End K W →ₗ[K] Module.End K (W × W) where
  toFun a := a.prodMap a
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

/-- The criterion of `isAInjectiveK_of_functional` for `(W ⊕ 0)/(P₀ ⊕ 0)` inside `W ⊕ W`, with
surjectivity replaced by faithfulness (`hsurj_of_faithful`); adapted from
`P6bC2Sq.isAInjectiveK_prod`. -/
theorem isAInjectiveK_prod {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (ρ : Representation K G W) (P₀ : Submodule K W)
    (hP₀ : ∀ g, ∀ x ∈ P₀, ρ g x ∈ P₀)
    (e : Module.End K W) (he : e ∈ envAlg ρ) (hee : e * e = e) (μ : W →ₗ[K] K)
    (hμP : ∀ t ∈ P₀, μ t = 0)
    (huniq : ∀ t, (∀ b ∈ envAlg ρ, μ ((e * b) t) = 0) → t ∈ P₀)
    (hfaith : ∀ b ∈ envAlg ρ, (∀ t, μ ((e * b) t) = 0) → e * b = 0) :
    IsAInjectiveK ρ (prodRep ρ ρ) (Submodule.prod ⊤ ⊥) (Submodule.prod P₀ ⊥) := by
  refine isAInjectiveK_of_functional ρ (prodRep ρ ρ) _ _ ?_ ?_ (diagEnd W) (fun _ => rfl) e he hee
    (μ.comp (LinearMap.fst K W W)) ?_ ?_
    (hsurj_of_faithful ρ _ (diagEnd W) e _ fun b hb h => hfaith b hb fun t =>
      h (t, 0) ⟨trivial, Submodule.zero_mem _⟩)
  · rintro g ⟨x₁, x₂⟩ ⟨-, hx₂⟩
    refine ⟨trivial, ?_⟩
    change x₂ ∈ (⊥ : Submodule K W) at hx₂
    change ρ g x₂ ∈ (⊥ : Submodule K W)
    rw [Submodule.mem_bot] at hx₂ ⊢
    rw [hx₂, map_zero]
  · rintro g ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    refine ⟨hP₀ g x₁ hx₁, ?_⟩
    change x₂ ∈ (⊥ : Submodule K W) at hx₂
    change ρ g x₂ ∈ (⊥ : Submodule K W)
    rw [Submodule.mem_bot] at hx₂ ⊢
    rw [hx₂, map_zero]
  · rintro ⟨t₁, t₂⟩ ⟨ht₁, -⟩
    exact hμP t₁ ht₁
  · rintro ⟨t₁, t₂⟩ ⟨-, ht₂⟩ h
    exact ⟨huniq t₁ fun b hb => h b hb, ht₂⟩

/-- Indecomposability of `(W ⊕ 0)/(P₀ ⊕ 0)` from an essential socle `S₀/P₀` (copied from
`P6bC2Sq.isIndecK_prod`). -/
theorem isIndecK_prod {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
    (ρ : Representation K G W) (P₀ S₀ : Submodule K W) (hlt : P₀ < ⊤) (hS : ¬ S₀ ≤ P₀)
    (hsoc : ∀ X : Submodule K W, (∀ g, ∀ x ∈ X, ρ g x ∈ X) → P₀ < X → S₀ ≤ X) :
    IsIndecK (prodRep ρ ρ) (Submodule.prod ⊤ ⊥) (Submodule.prod P₀ ⊥) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, -, ht⟩ := IsConcreteLE.exists_of_lt hlt
    refine lt_of_le_of_ne (Submodule.prod_mono le_top le_rfl) fun h => ht ?_
    have : (t, (0 : W)) ∈ Submodule.prod P₀ ⊥ := h ▸ ⟨trivial, Submodule.zero_mem _⟩
    exact this.1
  intro N₁ N₂ hP₁ hP₂ h₁ h₂ hinf hsup
  by_contra hne
  push Not at hne
  have key : ∀ N : Submodule K (W × W), Submodule.prod P₀ ⊥ ≤ N →
      (∀ g, ∀ x ∈ N, prodRep ρ ρ g x ∈ N) → N ≤ Submodule.prod ⊤ ⊥ → N ≠ Submodule.prod P₀ ⊥ →
      ∀ s ∈ S₀, ((s, 0) : W × W) ∈ N := by
    intro N hP hN hle hne s hs
    let X := N.comap (LinearMap.inl K W W)
    have hX : ∀ g, ∀ x ∈ X, ρ g x ∈ X := fun g x hx => by
      have := hN g _ hx
      change (ρ g x, ρ g 0) ∈ N at this
      rwa [map_zero] at this
    have hPX : P₀ < X := by
      refine lt_of_le_of_ne (fun p hp => hP ⟨hp, Submodule.zero_mem _⟩) fun h => hne ?_
      refine le_antisymm (fun z hz => ?_) hP
      have hz2 : z.2 = 0 := (Submodule.mem_bot K).1 (hle hz).2
      refine ⟨?_, by rw [hz2]; exact Submodule.zero_mem _⟩
      have : z.1 ∈ X := by
        change (z.1, (0 : W)) ∈ N
        rw [← hz2]
        exact hz
      rw [← h] at this
      exact this
    exact hsoc X hX hPX hs
  have hle₁ : N₁ ≤ Submodule.prod ⊤ ⊥ := hsup ▸ le_sup_left
  have hle₂ : N₂ ≤ Submodule.prod ⊤ ⊥ := hsup ▸ le_sup_right
  apply hS
  intro s hs
  have : ((s, 0) : W × W) ∈ N₁ ⊓ N₂ :=
    ⟨key N₁ hP₁ h₁ hle₁ hne.1 s hs, key N₂ hP₂ h₂ hle₂ hne.2 s hs⟩
  rw [hinf] at this
  exact this.1

end General

end GroupIso.Classical.P6bC2Img
