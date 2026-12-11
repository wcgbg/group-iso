import GroupIso.Classical.CharTwo.W4ImgR.Subquot

/-!
# Base change of matrix representations and descent of composition factors

Helpers for `GroupIso.Classical.P6bC2Img.orthogonal_sqTwistNoCommon` (`family:orthogonal-image`: the twist separation over `K` "passes to `F`"). Let `F ⊇ K` be fields, `σ`
a representation of `G` on `Mat(n, K)` and `ρ` one on `Mat(n, F)` with `ρ(g) ∘ ι = ι ∘ σ(g)`
(`ι` the entrywise inclusion `ιm`). A `K`-subspace `M` has the base change `M_F = span_F ι(M)`
(`bcSub`).

* `RankOneRich σ N P`: every rank-one map `x ↦ μ(x) y` of `N/P` (`μ` vanishing on `P`, `y ∈ N`) is
  induced by the enveloping algebra. This is the absolute irreducibility of `N/P` used in the
  paper, in the form the explicit elements of `𝓑` provide.
* `bcSub_simple`: base changes of rank-one rich steps are simple over `F`.
* `subquotIso_descent`: an isomorphism over `F` of base changes of simple subquotients descends to
  an isomorphism over `K` (`Hom_F(S_F, S'_F) = Hom_K(S, S') ⊗ F`, via a `K`-basis of the span of
  the matrix entries).
* `noCommon_of_richChains`: if `σ`, `σ'` have chains of invariant subspaces with rank-one rich
  steps, and nontrivial steps of `σ` are never isomorphic over `K` to steps of `σ'`, then over `F`
  every isomorphism between a simple subquotient of `ρ` and one of `ρ'` is between trivial modules.
-/

namespace GroupIso.W4ImgR

open GroupIso.Classical Matrix

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

variable (F) in
/-- The entrywise inclusion `Mat(n, K) → Mat(n, F)`. -/
def ιm : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) F where
  toFun Y := Y.map (algebraMap K F)
  map_add' Y Z := by ext; simp
  map_smul' c Y := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
    rw [Algebra.smul_def]

@[simp] theorem ιm_apply (Y : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (ιm F Y) i j = algebraMap K F (Y i j) := rfl

theorem ιm_single (c d : Fin n) :
    (ιm F (single c d (1 : K)) : Matrix (Fin n) (Fin n) F) = single c d 1 := by
  ext i j; simp [single]

variable (F) in
/-- The base change `M_F = span_F ι(M)` of a `K`-subspace `M ≤ Mat(n, K)`. -/
def bcSub (M : Submodule K (Matrix (Fin n) (Fin n) K)) :
    Submodule F (Matrix (Fin n) (Fin n) F) :=
  Submodule.span F ((ιm F : Matrix (Fin n) (Fin n) K →ₗ[K] _) '' (M : Set _))

theorem ιm_mem_bcSub {M : Submodule K (Matrix (Fin n) (Fin n) K)} {y : Matrix (Fin n) (Fin n) K}
    (hy : y ∈ M) : ιm F y ∈ bcSub F M :=
  Submodule.subset_span ⟨y, hy, rfl⟩

theorem bcSub_mono {M M' : Submodule K (Matrix (Fin n) (Fin n) K)} (h : M ≤ M') :
    bcSub F M ≤ bcSub F M' :=
  Submodule.span_mono (Set.image_mono h)

theorem bcSub_bot : bcSub F (⊥ : Submodule K (Matrix (Fin n) (Fin n) K)) = ⊥ := by
  rw [bcSub, Submodule.bot_coe, Set.image_singleton, map_zero, Submodule.span_singleton_eq_bot]

theorem bcSub_top : bcSub F (⊤ : Submodule K (Matrix (Fin n) (Fin n) K)) = ⊤ := by
  rw [eq_top_iff]
  intro Z _
  rw [matrix_eq_sum_single Z]
  refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun d _ => ?_
  have : single c d (Z c d) = Z c d • (ιm F (single c d (1 : K)) : Matrix (Fin n) (Fin n) F) := by
    rw [ιm_single, smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (ιm_mem_bcSub trivial)

/-- The base change `φ_F` of a `K`-linear endomorphism `φ` of `Mat(n, K)`. -/
noncomputable def bcEnd (φ : Module.End K (Matrix (Fin n) (Fin n) K)) :
    Module.End F (Matrix (Fin n) (Fin n) F) where
  toFun Z := ∑ c, ∑ d, Z c d • ιm F (φ (single c d 1))
  map_add' Z Z' := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a Z := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem sum_single_smul (Y : Matrix (Fin n) (Fin n) K) :
    Y = ∑ c, ∑ d, Y c d • single c d (1 : K) := by
  conv_lhs => rw [matrix_eq_sum_single Y]
  simp only [smul_single, smul_eq_mul, mul_one]

theorem bcEnd_ιm (φ : Module.End K (Matrix (Fin n) (Fin n) K)) (Y : Matrix (Fin n) (Fin n) K) :
    bcEnd φ (ιm F Y) = (ιm F (φ Y) : Matrix (Fin n) (Fin n) F) := by
  change ∑ c, ∑ d, (ιm F Y : Matrix (Fin n) (Fin n) F) c d • ιm F (φ (single c d 1)) = _
  conv_rhs => rw [sum_single_smul Y]
  simp only [map_sum, map_smul, ιm_apply, algebraMap_smul]

/-- An `F`-linear map extending `ι ∘ φ` is `φ_F`. -/
theorem eq_bcEnd {φ : Module.End K (Matrix (Fin n) (Fin n) K)}
    (ψ : Module.End F (Matrix (Fin n) (Fin n) F)) (h : ∀ Y, ψ (ιm F Y) = ιm F (φ Y)) :
    ψ = bcEnd φ := by
  refine LinearMap.ext fun Z => ?_
  change ψ Z = ∑ c, ∑ d, Z c d • ιm F (φ (single c d 1))
  conv_lhs => rw [matrix_eq_sum_single Z]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [← h, ιm_single, ← map_smul, smul_single, smul_eq_mul, mul_one]

/-- **Decomposition along a `K`-basis of the entries**: finitely many matrices over `F` are
`F`-combinations, with `K`-linearly independent coefficients, of matrices over `K`. -/
theorem exists_decomp {J : Type*} [Fintype J] (z : J → Matrix (Fin n) (Fin n) F) :
    ∃ (r : ℕ) (b : Fin r → F) (w : J → Fin r → Matrix (Fin n) (Fin n) K),
      LinearIndependent K b ∧ ∀ j, z j = ∑ i, b i • ιm F (w j i) := by
  classical
  set S : Submodule K F :=
    Submodule.span K (Set.range fun p : J × Fin n × Fin n => z p.1 p.2.1 p.2.2) with hS
  have : FiniteDimensional K S := FiniteDimensional.span_of_finite K (Set.finite_range _)
  set bS := Module.finBasis K S
  have hmem : ∀ j a c, z j a c ∈ S := fun j a c => Submodule.subset_span ⟨(j, a, c), rfl⟩
  refine ⟨Module.finrank K S, fun i => (bS i : F),
    fun j i => Matrix.of fun a c => bS.repr ⟨z j a c, hmem j a c⟩ i, ?_, fun j => ?_⟩
  · exact bS.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  · ext a c
    have e := congrArg (fun x : S => (x : F)) (bS.sum_repr ⟨z j a c, hmem j a c⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at e
    rw [Matrix.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_apply, ιm_apply, Matrix.of_apply, smul_eq_mul, Algebra.smul_def]
    ring

/-- Coefficients along `K`-independent scalars: `Σ b_i • ι(w_i) = 0` forces every `w_i = 0`. -/
theorem decomp_eq_zero {r : ℕ} {b : Fin r → F} (hb : LinearIndependent K b)
    {w : Fin r → Matrix (Fin n) (Fin n) K} (h : ∑ i, b i • ιm F (w i) = 0) : ∀ i, w i = 0 := by
  intro i
  ext a c
  have e := congrFun (congrFun h a) c
  simp only [Matrix.sum_apply, Matrix.smul_apply, ιm_apply, smul_eq_mul, Matrix.zero_apply] at e
  have := (Fintype.linearIndependent_iff.1 hb) (fun i => w i a c) (by
    simp only [Algebra.smul_def]; rw [← e]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  exact this i

/-- **Rational components of a vector of a base change**: if `Σ b_i • ι(w_i) ∈ M_F` with `b`
`K`-linearly independent, then every `w_i ∈ M`. -/
theorem mem_of_decomp_mem {M : Submodule K (Matrix (Fin n) (Fin n) K)} {r : ℕ} {b : Fin r → F}
    (hb : LinearIndependent K b) {w : Fin r → Matrix (Fin n) (Fin n) K}
    (h : ∑ i, b i • ιm F (w i) ∈ bcSub F M) : ∀ i, w i ∈ M := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl M
  set π : Module.End K (Matrix (Fin n) (Fin n) K) :=
    C.subtype ∘ₗ Submodule.projectionOnto C M hC.symm
  have hker : ∀ y, π y = 0 ↔ y ∈ M := by
    intro y
    rw [← LinearMap.mem_ker, LinearMap.ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype C),
      Submodule.ker_projectionOnto]
  have hle : bcSub F M ≤ LinearMap.ker (bcEnd (F := F) π) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, bcEnd_ιm, (hker y).2 hy, map_zero]
  have h0 := hle h
  rw [LinearMap.mem_ker, map_sum] at h0
  simp only [map_smul, bcEnd_ιm] at h0
  exact fun i => (hker _).1 (decomp_eq_zero hb h0 i)

theorem ιm_mem_bcSub_iff {M : Submodule K (Matrix (Fin n) (Fin n) K)}
    {y : Matrix (Fin n) (Fin n) K} : (ιm F y : Matrix (Fin n) (Fin n) F) ∈ bcSub F M ↔ y ∈ M := by
  refine ⟨fun h => ?_, ιm_mem_bcSub⟩
  have hb : LinearIndependent K (fun _ : Fin 1 => (1 : F)) :=
    linearIndependent_unique_iff.2 one_ne_zero
  exact mem_of_decomp_mem (w := fun _ => y) hb (by simpa using h) 0

variable {G : Type*} [Group G]

/-- Every rank-one map `x ↦ μ(x) y` of `N/P` is induced by the enveloping algebra. -/
def RankOneRich (σ : Representation K G (Matrix (Fin n) (Fin n) K))
    (N P : Submodule K (Matrix (Fin n) (Fin n) K)) : Prop :=
  ∀ μ : Matrix (Fin n) (Fin n) K →ₗ[K] K, (∀ x ∈ P, μ x = 0) → ∀ y ∈ N,
    ∃ a ∈ envAlg σ, ∀ x ∈ N, a x - μ x • y ∈ P

/-- A chain `0 = c₀ ≤ c₁ ≤ ⋯ ≤ c_L = Mat(n, K)` of invariant subspaces with rank-one rich steps. -/
def RichChain (σ : Representation K G (Matrix (Fin n) (Fin n) K))
    (c : ℕ → Submodule K (Matrix (Fin n) (Fin n) K)) (L : ℕ) : Prop :=
  c 0 = ⊥ ∧ c L = ⊤ ∧ (∀ t, c t ≤ c (t + 1)) ∧ (∀ t g, ∀ x ∈ c t, σ g x ∈ c t) ∧
    ∀ t < L, RankOneRich σ (c (t + 1)) (c t)

theorem envAlg_inv {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    {ρ : Representation k G W} {X : Submodule k W} (hX : ∀ g, ∀ x ∈ X, ρ g x ∈ X)
    {a : Module.End k W} (ha : a ∈ envAlg ρ) : ∀ x ∈ X, a x ∈ X := by
  induction ha using Submodule.span_induction with
  | mem a h => obtain ⟨g, rfl⟩ := h; exact hX g
  | zero => intro x _; exact X.zero_mem
  | add a b _ _ ha hb => intro x hx; exact X.add_mem (ha x hx) (hb x hx)
  | smul c a _ ha => intro x hx; exact X.smul_mem c (ha x hx)

theorem exists_functional {M : Submodule K (Matrix (Fin n) (Fin n) K)}
    {z : Matrix (Fin n) (Fin n) K} (hz : z ∉ M) :
    ∃ μ : Matrix (Fin n) (Fin n) K →ₗ[K] K, (∀ x ∈ M, μ x = 0) ∧ μ z = 1 := by
  obtain ⟨f, hf, hM⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  refine ⟨(f z)⁻¹ • f, fun x hx => ?_, by simp [hf]⟩
  have : f x ∈ M.map f := ⟨x, hx, rfl⟩
  rw [hM, Submodule.mem_bot] at this
  simp [this]

/-- Rank-one rich steps are simple over `K`. -/
theorem isSimpleSubquot_of_rich {σ : Representation K G (Matrix (Fin n) (Fin n) K)}
    {N P : Submodule K (Matrix (Fin n) (Fin n) K)} (hlt : P < N)
    (hN : ∀ g, ∀ x ∈ N, σ g x ∈ N) (hP : ∀ g, ∀ x ∈ P, σ g x ∈ P) (hr : RankOneRich σ N P) :
    IsSimpleSubquot σ N P := by
  refine ⟨hlt, hN, hP, fun X hPX hXN hX => ?_⟩
  by_cases h : X ≤ P
  · exact Or.inl (le_antisymm h hPX)
  · right
    obtain ⟨z, hzX, hzP⟩ := IsConcreteLE.not_le_iff_exists.1 h
    obtain ⟨μ, hμP, hμz⟩ := exists_functional hzP
    refine le_antisymm hXN fun y hy => ?_
    obtain ⟨a, ha, hax⟩ := hr μ hμP y hy
    have h1 := hax z (hXN hzX)
    rw [hμz, one_smul] at h1
    have := X.sub_mem (envAlg_inv hX ha z hzX) (hPX h1)
    rwa [sub_sub_cancel] at this

section Compat

variable {σ : Representation K G (Matrix (Fin n) (Fin n) K)}
  {ρ : Representation F G (Matrix (Fin n) (Fin n) F)}

theorem ρ_eq_bcEnd (hρ : ∀ g Y, ρ g (ιm F Y) = ιm F (σ g Y)) (g : G) : ρ g = bcEnd (σ g) :=
  eq_bcEnd _ (hρ g)

theorem bcSub_inv (hρ : ∀ g Y, ρ g (ιm F Y) = ιm F (σ g Y))
    {M : Submodule K (Matrix (Fin n) (Fin n) K)}
    (hM : ∀ g, ∀ x ∈ M, σ g x ∈ M) : ∀ g, ∀ z ∈ bcSub F M, ρ g z ∈ bcSub F M := by
  intro g z hz
  have : bcSub F M ≤ (bcSub F M).comap (ρ g) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hρ]
    exact ιm_mem_bcSub (hM g y hy)
  exact this hz

theorem bcEnd_inv (hρ : ∀ g Y, ρ g (ιm F Y) = ιm F (σ g Y))
    {X : Submodule F (Matrix (Fin n) (Fin n) F)}
    (hX : ∀ g, ∀ z ∈ X, ρ g z ∈ X) {a : Module.End K (Matrix (Fin n) (Fin n) K)}
    (ha : a ∈ envAlg σ) : ∀ z ∈ X, bcEnd a z ∈ X := by
  induction ha using Submodule.span_induction with
  | mem a h => obtain ⟨g, rfl⟩ := h; rw [← ρ_eq_bcEnd hρ]; exact hX g
  | zero =>
    intro z _
    have : bcEnd (F := F) (0 : Module.End K (Matrix (Fin n) (Fin n) K)) z = 0 := by
      simp [bcEnd]
    rw [this]; exact X.zero_mem
  | add a b _ _ ha hb =>
    intro z hz
    have : bcEnd (a + b) z = bcEnd a z + bcEnd b z := by
      simp only [bcEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
        smul_add, Finset.sum_add_distrib]
    rw [this]; exact X.add_mem (ha z hz) (hb z hz)
  | smul c a _ ha =>
    intro z hz
    have : bcEnd (c • a) z = algebraMap K F c • bcEnd a z := by
      simp only [bcEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
        Finset.smul_sum, algebraMap_smul]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    rw [this]; exact X.smul_mem _ (ha z hz)

/-- **Base changes of rank-one rich steps are simple over `F`.** -/
theorem bcSub_simple (hρ : ∀ g Y, ρ g (ιm F Y) = ιm F (σ g Y))
    {N P : Submodule K (Matrix (Fin n) (Fin n) K)} (hr : RankOneRich σ N P)
    (X : Submodule F (Matrix (Fin n) (Fin n) F)) (hPX : bcSub F P ≤ X) (hXN : X ≤ bcSub F N)
    (hX : ∀ g, ∀ z ∈ X, ρ g z ∈ X) : X = bcSub F P ∨ X = bcSub F N := by
  by_cases h : X ≤ bcSub F P
  · exact Or.inl (le_antisymm h hPX)
  · right
    obtain ⟨z, hzX, hzP⟩ := IsConcreteLE.not_le_iff_exists.1 h
    obtain ⟨r, b, w, hb, hw⟩ := exists_decomp (K := K) (fun _ : Unit => z)
    have hz := hw ()
    have hwN : ∀ i, w () i ∈ N := mem_of_decomp_mem hb (hz ▸ hXN hzX)
    obtain ⟨i₀, hi₀⟩ : ∃ i, w () i ∉ P := by
      by_contra hc
      push Not at hc
      exact hzP (hz ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ιm_mem_bcSub (hc i)))
    obtain ⟨μ, hμP, hμ1⟩ := exists_functional hi₀
    refine le_antisymm hXN (Submodule.span_le.2 ?_)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, hax⟩ := hr μ hμP y hy
    set cF : F := ∑ i, b i * algebraMap K F (μ (w () i))
    have hc0 : cF ≠ 0 := by
      intro hc
      have := (Fintype.linearIndependent_iff.1 hb) (fun i => μ (w () i)) (by
        simp only [Algebra.smul_def]; rw [← hc]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _) i₀
      rw [hμ1] at this; exact one_ne_zero this
    have h1 : bcEnd a z ∈ X := bcEnd_inv hρ hX ha z hzX
    have h2 : bcEnd a z - cF • (ιm F y : Matrix (Fin n) (Fin n) F) ∈ X := by
      apply hPX
      have : bcEnd a z - cF • ιm F y = ∑ i, b i • ιm F (a (w () i) - μ (w () i) • y) := by
        rw [hz, map_sum]
        simp only [map_smul, bcEnd_ιm, map_sub, smul_sub, Finset.sum_sub_distrib, cF,
          Finset.sum_smul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← algebraMap_smul F (μ (w () i)) (ιm F y), smul_smul]
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ιm_mem_bcSub (hax _ (hwN i)))
    have h3 : cF • (ιm F y : Matrix (Fin n) (Fin n) F) ∈ X := by
      have := X.sub_mem h1 h2; rwa [sub_sub_cancel] at this
    have := X.smul_mem cF⁻¹ h3
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this

end Compat

/-- **Descent of isomorphisms of base changes.** If base changes of simple subquotients `N/P`,
`N'/P'` are isomorphic over `F`, then `N/P ≅ N'/P'` over `K`. -/
theorem subquotIso_descent {σ σ' : Representation K G (Matrix (Fin n) (Fin n) K)}
    {ρ ρ' : Representation F G (Matrix (Fin n) (Fin n) F)}
    (hρ : ∀ g Y, ρ g (ιm F Y) = ιm F (σ g Y)) (hρ' : ∀ g Y, ρ' g (ιm F Y) = ιm F (σ' g Y))
    {N P N' P' : Submodule K (Matrix (Fin n) (Fin n) K)} (hs : IsSimpleSubquot σ N P)
    (hs' : IsSimpleSubquot σ' N' P')
    (h : SubquotIso ρ (bcSub F N) (bcSub F P) ρ' (bcSub F N') (bcSub F P')) :
    SubquotIso σ N P σ' N' P' := by
  obtain ⟨hlt, hN, hP, hsimple⟩ := hs
  obtain ⟨hlt', hN', hP', hsimple'⟩ := hs'
  obtain ⟨f, f1, f2, -, f4⟩ := h
  obtain ⟨r, b, w, hb, hw⟩ := exists_decomp (K := K) (fun p : Fin n × Fin n => f (single p.1 p.2 1))
  -- the rational components `f_i` of `f`
  let fi : Fin r → Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K := fun i =>
    { toFun := fun Y => ∑ c, ∑ d, Y c d • w (c, d) i
      map_add' := fun Y Z => by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a Y => by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hf : ∀ Y, f (ιm F Y) = ∑ i, b i • ιm F (fi i Y) := by
    intro Y
    have e1 : ∀ c d, f ((Y c d) • (single c d (1 : F))) =
        ∑ i, b i • ιm F ((Y c d) • w (c, d) i) := by
      intro c d
      rw [← algebraMap_smul F (Y c d) (single c d (1 : F)), map_smul, hw (c, d), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_comm, algebraMap_smul]
    calc f (ιm F Y) = ∑ c, ∑ d, f ((Y c d) • (single c d (1 : F))) := by
          conv_lhs => rw [sum_single_smul Y]
          simp only [map_sum, map_smul, ιm_single]
      _ = ∑ c, ∑ d, ∑ i, b i • ιm F ((Y c d) • w (c, d) i) := by simp only [e1]
      _ = ∑ i, b i • ιm F (fi i Y) := by
          simp only [fi, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.smul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          conv_rhs => rw [Finset.sum_comm]
  have hcomp : ∀ y ∈ N, ∀ i, fi i y ∈ N' := fun y hy =>
    mem_of_decomp_mem hb (hf y ▸ f1 _ (ιm_mem_bcSub hy))
  have hcompP : ∀ y ∈ P, ∀ i, fi i y ∈ P' := fun y hy =>
    mem_of_decomp_mem hb (hf y ▸ (f2 _ (ιm_mem_bcSub (hlt.le hy))).2 (ιm_mem_bcSub hy))
  have hequiv : ∀ g, ∀ y ∈ N, ∀ i, fi i (σ g y) - σ' g (fi i y) ∈ P' := by
    intro g y hy
    refine mem_of_decomp_mem hb ?_
    have := f4 g _ (ιm_mem_bcSub hy)
    rw [hρ, hf, hf, map_sum] at this
    simp only [map_smul, hρ'] at this
    simpa only [map_sub, smul_sub, Finset.sum_sub_distrib] using this
  obtain ⟨x₀, hx₀N, hx₀P⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨i, hi⟩ : ∃ i, fi i x₀ ∉ P' := by
    by_contra hc
    push Not at hc
    have : f (ιm F x₀) ∈ bcSub F P' := by
      rw [hf]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ιm_mem_bcSub (hc i))
    exact hx₀P (ιm_mem_bcSub_iff.1 ((f2 _ (ιm_mem_bcSub hx₀N)).1 this))
  set φ := fi i
  refine ⟨φ, fun y hy => hcomp y hy i, fun y hy => ⟨fun hφ => ?_, fun hyP => hcompP y hyP i⟩,
    fun z hz => ?_, fun g y hy => hequiv g y hy i⟩
  · -- the kernel `{y ∈ N : φ y ∈ P'}` is invariant and misses `x₀`, so it is `P`
    set K0 : Submodule K (Matrix (Fin n) (Fin n) K) := N ⊓ P'.comap φ
    have hK0 : K0 = P ∨ K0 = N := hsimple K0 (le_inf hlt.le fun y hy => hcompP y hy i)
      inf_le_left (fun g y hy => ⟨hN g y hy.1, by
        have := P'.add_mem (hequiv g y hy.1 i) (hP' g _ hy.2)
        rwa [sub_add_cancel] at this⟩)
    rcases hK0 with h0 | h0
    · have : y ∈ K0 := ⟨hy, hφ⟩
      rwa [h0] at this
    · exact absurd (show x₀ ∈ K0 by rw [h0]; exact hx₀N).2 hi
  · -- the image `φ(N) + P'` is invariant and not `P'`, so it is `N'`
    set I0 : Submodule K (Matrix (Fin n) (Fin n) K) := N.map φ ⊔ P'
    have hI0 : I0 = P' ∨ I0 = N' := hsimple' I0 le_sup_right
      (sup_le (by rintro _ ⟨y, hy, rfl⟩; exact hcomp y hy i) hlt'.le) (by
        intro g z hz
        obtain ⟨_, ⟨y, hy, rfl⟩, p, hp, rfl⟩ := Submodule.mem_sup.1 hz
        rw [map_add]
        refine I0.add_mem ?_ (Submodule.mem_sup_right (hP' g p hp))
        have e : σ' g (φ y) = φ (σ g y) - (φ (σ g y) - σ' g (φ y)) := by abel
        rw [e]
        exact I0.sub_mem (Submodule.mem_sup_left ⟨_, hN g y hy, rfl⟩)
          (Submodule.mem_sup_right (hequiv g y hy i)))
    rcases hI0 with h0 | h0
    · exact absurd (show φ x₀ ∈ I0 from Submodule.mem_sup_left ⟨x₀, hx₀N, rfl⟩) (h0 ▸ hi)
    · have : z ∈ I0 := h0 ▸ hz
      obtain ⟨_, ⟨y, hy, rfl⟩, p, hp, hyp⟩ := Submodule.mem_sup.1 this
      refine ⟨y, hy, ?_⟩
      rw [← hyp, sub_add_cancel_left]; exact P'.neg_mem hp

theorem bc_triv {σ : Representation K G (Matrix (Fin n) (Fin n) K)}
    {ρ : Representation F G (Matrix (Fin n) (Fin n) F)} (hρ : ∀ g Y, ρ g (ιm F Y) = ιm F (σ g Y))
    {N P : Submodule K (Matrix (Fin n) (Fin n) K)} (h : ∀ g, ∀ x ∈ N, σ g x - x ∈ P) :
    ∀ g, ∀ z ∈ bcSub F N, ρ g z - z ∈ bcSub F P := by
  intro g z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    rw [hρ, ← map_sub]; exact ιm_mem_bcSub (h g y hy)
  | zero => simp
  | add x y _ _ hx hy =>
    have : ρ g (x + y) - (x + y) = (ρ g x - x) + (ρ g y - y) := by rw [map_add]; abel
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ c hx

/-- **No common nontrivial simple subquotient over `F`, from rank-one rich chains over `K`.** -/
theorem noCommon_of_richChains {σ σ' : Representation K G (Matrix (Fin n) (Fin n) K)}
    {ρ ρ' : Representation F G (Matrix (Fin n) (Fin n) F)}
    (hρ : ∀ g Y, ρ g (ιm F Y) = ιm F (σ g Y)) (hρ' : ∀ g Y, ρ' g (ιm F Y) = ιm F (σ' g Y))
    {c c' : ℕ → Submodule K (Matrix (Fin n) (Fin n) K)} {L L' : ℕ}
    (hc : RichChain σ c L) (hc' : RichChain σ' c' L')
    (hK : ∀ t s, IsSimpleSubquot σ (c (t + 1)) (c t) →
      (∃ g, ∃ x ∈ c (t + 1), σ g x - x ∉ c t) → IsSimpleSubquot σ' (c' (s + 1)) (c' s) →
      ¬SubquotIso σ (c (t + 1)) (c t) σ' (c' (s + 1)) (c' s)) :
    ∀ N P N' P', IsSimpleSubquot ρ N P → IsSimpleSubquot ρ' N' P' → SubquotIso ρ N P ρ' N' P' →
      ∀ g, ∀ x ∈ N, ρ g x - x ∈ P := by
  intro N P N' P' hNP hNP' hiso
  obtain ⟨h0, hL, hmono, hinv, hrich⟩ := hc
  obtain ⟨h0', hL', hmono', hinv', hrich'⟩ := hc'
  have chainF := fun {σ : Representation K G (Matrix (Fin n) (Fin n) K)}
      {ρ : Representation F G (Matrix (Fin n) (Fin n) F)} (hρ : ∀ g Y, ρ g (ιm F Y) = ιm F (σ g Y))
      {c : ℕ → Submodule K (Matrix (Fin n) (Fin n) K)} {L : ℕ} (h0 : c 0 = ⊥) (hL : c L = ⊤)
      (hmono : ∀ t, c t ≤ c (t + 1)) (hinv : ∀ t g, ∀ x ∈ c t, σ g x ∈ c t)
      (hrich : ∀ t < L, RankOneRich σ (c (t + 1)) (c t)) {N P} (hNP : IsSimpleSubquot ρ N P) =>
    exists_chain_iso (ρ := ρ) (fun t => bcSub F (c t)) L (by simp only [h0, bcSub_bot])
      (by simp only [hL, bcSub_top]) (fun t => bcSub_mono (hmono t))
      (fun t => bcSub_inv hρ (hinv t))
      (fun t ht X h1 h2 h3 => bcSub_simple hρ (hrich t ht) X h1 h2 h3) hNP
  obtain ⟨t, -, hlt, iso1, htriv⟩ := chainF hρ h0 hL hmono hinv hrich hNP
  obtain ⟨s, -, hlt', iso2, -⟩ := chainF hρ' h0' hL' hmono' hinv' hrich' hNP'
  have hltK : c t < c (t + 1) := by
    refine lt_of_le_of_ne (hmono t) fun h => hlt.ne ?_; rw [h]
  have hltK' : c' s < c' (s + 1) := by
    refine lt_of_le_of_ne (hmono' s) fun h => hlt'.ne ?_; rw [h]
  have hsK : IsSimpleSubquot σ (c (t + 1)) (c t) := by
    refine isSimpleSubquot_of_rich hltK (hinv _) (hinv _) (hrich t ?_)
    by_contra hge
    push Not at hge
    have : c (t + 1) ≤ c t := by
      have e1 : ∀ u, L ≤ u → c u = ⊤ := by
        intro u hu
        induction u, hu using Nat.le_induction with
        | base => exact hL
        | succ u _ ih => exact eq_top_iff.2 (ih ▸ hmono u)
      rw [e1 t hge]; exact le_top
    exact (not_le_of_gt hltK) this
  have hsK' : IsSimpleSubquot σ' (c' (s + 1)) (c' s) := by
    refine isSimpleSubquot_of_rich hltK' (hinv' _) (hinv' _) (hrich' s ?_)
    by_contra hge
    push Not at hge
    have : c' (s + 1) ≤ c' s := by
      have e1 : ∀ u, L' ≤ u → c' u = ⊤ := by
        intro u hu
        induction u, hu using Nat.le_induction with
        | base => exact hL'
        | succ u _ ih => exact eq_top_iff.2 (ih ▸ hmono' u)
      rw [e1 s hge]; exact le_top
    exact (not_le_of_gt hltK') this
  by_cases htK : ∀ g, ∀ x ∈ c (t + 1), σ g x - x ∈ c t
  · exact htriv (bc_triv hρ htK)
  · exfalso
    push Not at htK
    refine hK t s hsK htK hsK' (subquotIso_descent hρ hρ' hsK hsK' ?_)
    -- `(c_{t+1}/c_t)_F ≅ N/P ≅ N'/P' ≅ (c'_{s+1}/c'_s)_F`
    have hNi := hNP.invN
    have hNi' := hNP'.invN
    have hBi := bcSub_inv hρ (hinv (t + 1))
    have hBi' := bcSub_inv hρ' (hinv' (s + 1))
    exact subquotIso_trans hBi hNi (subquotIso_symm hNi hBi (bcSub_inv hρ (hinv t)) iso1)
      (subquotIso_trans hNi hNi' hiso iso2)

end GroupIso.W4ImgR
