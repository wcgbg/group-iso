import GroupIso.Classical.CohomTransfer
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Cohomological glue for the symplectic cubic quotients

Helpers for `GroupIso.Classical.sp_pairing_coh_injective` and
`GroupIso.Classical.sp_pairing_h1_surj` (`tensor:sp-cubic-cohomology`), namespace
`GroupIso.Classical.P6bPrCubB`. Everything here is linear algebra on cochains.

* Bridges between the cocycle predicates of `Classical/Cocycles.lean` and Mathlib's
  `groupCohomology` in degrees one and two; `coboundary₁_of_map_injective` and
  `coboundary₂_of_map_injective`: if a map `H^d(G, A) → H^d(H, B)` induced by `f : H →* G` and
  an intertwiner `ψ` is injective, a `d`-cocycle whose image under `ψ ∘ (· ∘ f)` is a coboundary
  is a coboundary.
* The setting of `tensor:sp-cubic-cohomology`: insertions `F_i : V_i → W` (`i ∈ ι`) whose sum
  `fsum F : ⊕_i V_i → W` is injective, with image `J`.
  - `glue_h1MapInj`, `glue_h2MapInj`: if for each `i` there is an `H`-equivariant map
    `D_i : W → Q_i` with `D_i F_j = δ_{ij} ψ_i`, and the maps `H^d(G, V_i) → H^d(H, Q_i)` induced by
    `ψ_i` are injective, then `H^d(G, J) → H^d(G, W)` is injective (`d = 1, 2`).
  - `glue_h1MapSurj`: if `H^1(G, J) → H^1(G, W)` is injective and
    `dim H^1(G, W) ≤ Σ_i dim H^1(G, V_i)` (finite `G`, finite-dimensional modules), it is onto.
-/

namespace GroupIso.Classical.P6bPrCubB

open CategoryTheory groupCohomology GroupIso.Classical

section Bridge

variable {k G W : Type} [Field k] [Group G] [AddCommGroup W] [Module k W]
  (ρ : Representation k G W)

theorem mem_cocycles₁_of_aff {c : G → W} (hc : AffCocycle ρ c) :
    c ∈ cocycles₁ (Rep.of ρ) := by
  rw [mem_cocycles₁_iff]
  intro g h
  rw [hc g h, add_comm]

theorem aff_of_mem_cocycles₁ {c : G → W} (hc : c ∈ cocycles₁ (Rep.of ρ)) : AffCocycle ρ c := by
  intro g h
  rw [(mem_cocycles₁_iff (A := Rep.of ρ) c).1 hc g h, add_comm]

theorem mem_coboundaries₁_iff' {c : G → W} :
    c ∈ coboundaries₁ (Rep.of ρ) ↔ ∃ b, ∀ g, c g = ρ g b - b := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, fun g => rfl⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, funext fun g => (hb g).symm⟩

theorem mem_cocycles₂_of {f : G → G → W}
    (hf : ∀ g h l, ρ g (f h l) - f (g * h) l + f g (h * l) - f g h = 0) :
    (fun gh : G × G => f gh.1 gh.2) ∈ cocycles₂ (Rep.of ρ) := by
  rw [mem_cocycles₂_def]
  exact hf

theorem mem_coboundaries₂_iff' {f : G → G → W} :
    (fun gh : G × G => f gh.1 gh.2) ∈ coboundaries₂ (Rep.of ρ) ↔
      ∃ b : G → W, ∀ g h, f g h = ρ g (b h) - b (g * h) + b g := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, fun g h => (congrFun hb (g, h)).symm⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, funext fun gh => (hb gh.1 gh.2).symm⟩

variable {H V : Type} [Group H] [AddCommGroup V] [Module k V]

/-- **Degree one**: if `H^1(G, A) → H^1(H, B)` (induced by `f : H →* G` and `ψ`) is injective, a
cocycle whose image is a coboundary is a coboundary. -/
theorem coboundary₁_of_map_injective (f : H →* G) (σ : Representation k H V)
    (ψ : Representation.IntertwiningMap (ρ.comp f) σ)
    (hinj : Function.Injective (groupCohomology.map (A := Rep.of ρ) (B := Rep.of σ) f
      (Rep.ofHom ψ) 1).hom)
    {c : G → W} (hc : AffCocycle ρ c) (hres : ∃ y, ∀ h, ψ (c (f h)) = σ h y - y) :
    ∃ b, ∀ g, c g = ρ g b - b := by
  have hc' := mem_cocycles₁_of_aff ρ hc
  have h0 : (H1π (Rep.of ρ)).hom ⟨c, hc'⟩ = 0 := by
    apply hinj
    rw [map_zero, H1π_comp_map_apply, H1π_eq_zero_iff]
    obtain ⟨y, hy⟩ := hres
    exact (mem_coboundaries₁_iff' σ).2 ⟨y, fun h => hy h⟩
  rw [H1π_eq_zero_iff] at h0
  exact (mem_coboundaries₁_iff' ρ).1 h0

/-- **Degree two**: if `H^2(G, A) → H^2(H, B)` is injective, a `2`-cocycle whose image is a
coboundary is a coboundary. -/
theorem coboundary₂_of_map_injective (f : H →* G) (σ : Representation k H V)
    (ψ : Representation.IntertwiningMap (ρ.comp f) σ)
    (hinj : Function.Injective (groupCohomology.map (A := Rep.of ρ) (B := Rep.of σ) f
      (Rep.ofHom ψ) 2).hom)
    {c : G → G → W} (hc : ∀ g h l, ρ g (c h l) - c (g * h) l + c g (h * l) - c g h = 0)
    (hres : ∃ y : H → V, ∀ h h', ψ (c (f h) (f h')) = σ h (y h') - y (h * h') + y h) :
    ∃ b : G → W, ∀ g h, c g h = ρ g (b h) - b (g * h) + b g := by
  have hc' := mem_cocycles₂_of ρ hc
  have h0 : (H2π (Rep.of ρ)).hom ⟨_, hc'⟩ = 0 := by
    apply hinj
    rw [map_zero, H2π_comp_map_apply, H2π_eq_zero_iff]
    obtain ⟨y, hy⟩ := hres
    exact (mem_coboundaries₂_iff' σ (f := fun h h' => ψ (c (f h) (f h')))).2 ⟨y, hy⟩
  rw [H2π_eq_zero_iff] at h0
  exact (mem_coboundaries₂_iff' ρ).1 h0

end Bridge

section Glue

variable {k G : Type} [Field k] [Group G] {ι : Type} [Fintype ι]
  {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The sum of the insertions, `(v_i)_i ↦ Σ_i F_i v_i`. -/
noncomputable def fsum (F : ι → V →ₗ[k] W) : (ι → V) →ₗ[k] W :=
  ∑ i, F i ∘ₗ LinearMap.proj i

theorem fsum_apply (F : ι → V →ₗ[k] W) (v : ι → V) : fsum F v = ∑ i, F i (v i) := by
  simp [fsum, LinearMap.sum_apply]

variable (ρ : ι → Representation k G V) (τ : Representation k G W) (F : ι → V →ₗ[k] W)

/-- `fsum` intertwines the componentwise action with `τ`. -/
theorem fsum_equivariant (hF : ∀ i g v, F i (ρ i g v) = τ g (F i v)) (g : G) (v : ι → V) :
    fsum F (fun i => ρ i g (v i)) = τ g (fsum F v) := by
  simp only [fsum_apply, map_sum, hF]

/-- `fsum` turns componentwise coboundaries into a coboundary. -/
theorem fsum_coboundary (hF : ∀ i g v, F i (ρ i g v) = τ g (F i v)) (g : G) (y : ι → V) :
    fsum F (fun i => ρ i g (y i) - y i) = τ g (fsum F y) - fsum F y := by
  rw [← fsum_equivariant ρ τ F hF, ← map_sub]
  rfl

/-- **Injectivity in degree one** (`tensor:sp-cubic-cohomology`). -/
theorem glue_h1MapInj (hF : ∀ i g v, F i (ρ i g v) = τ g (F i v))
    (hinjF : Function.Injective (fsum F)) {H : Type} [Group H] (f : H →* G)
    {Q : ι → Type} [∀ i, AddCommGroup (Q i)] [∀ i, Module k (Q i)]
    (σ : ∀ i, Representation k H (Q i))
    (ψ : ∀ i, Representation.IntertwiningMap ((ρ i).comp f) (σ i))
    (hstab : ∀ i, Function.Injective (groupCohomology.map (A := Rep.of (ρ i))
      (B := Rep.of (σ i)) f (Rep.ofHom (ψ i)) 1).hom)
    (D : ∀ i, W →ₗ[k] Q i) (hD : ∀ i h w, D i (τ (f h) w) = σ i h (D i w))
    (hDF : ∀ i v, D i (F i v) = ψ i v) (hDF' : ∀ i j, j ≠ i → ∀ v, D i (F j v) = 0) :
    H1MapInj τ (LinearMap.range (fsum F)).toAddSubgroup ⊤ := by
  intro c hcJ hc hcb
  obtain ⟨b, -, hb⟩ := hcb
  choose x hx using hcJ
  -- the coordinates of `c` are cocycles
  have hxc : ∀ i, AffCocycle (ρ i) fun g => x g i := by
    intro i g h
    have e : fsum F (x (g * h)) = fsum F (fun i => x g i + ρ i g (x h i)) := by
      rw [hx, hc g h, ← hx g, ← hx h, ← fsum_equivariant ρ τ F hF, ← map_add]
      rfl
    exact congrFun (hinjF e) i
  -- `D_i` reads off coordinate `i`
  have hDx : ∀ i h, D i (c (f h)) = ψ i (x (f h) i) := by
    intro i h
    rw [← hx, fsum_apply, map_sum, Finset.sum_eq_single i (fun j _ hj => hDF' i j hj _)
      (fun hi => absurd (Finset.mem_univ i) hi), hDF]
  have hcob : ∀ i, ∃ y, ∀ g, x g i = ρ i g y - y := by
    intro i
    refine coboundary₁_of_map_injective (ρ i) f (σ i) (ψ i) (hstab i) (hxc i)
      ⟨D i b, fun h => ?_⟩
    rw [← hDx, hb, map_sub, hD]
  choose y hy using hcob
  refine ⟨fsum F y, LinearMap.mem_range_self _ _, fun g => ?_⟩
  rw [← hx g, ← fsum_coboundary ρ τ F hF]
  congr 1
  funext i
  exact hy i g

/-- **Injectivity in degree two** (`tensor:sp-cubic-cohomology`). -/
theorem glue_h2MapInj (hF : ∀ i g v, F i (ρ i g v) = τ g (F i v))
    (hinjF : Function.Injective (fsum F)) {H : Type} [Group H] (f : H →* G)
    {Q : ι → Type} [∀ i, AddCommGroup (Q i)] [∀ i, Module k (Q i)]
    (σ : ∀ i, Representation k H (Q i))
    (ψ : ∀ i, Representation.IntertwiningMap ((ρ i).comp f) (σ i))
    (hstab : ∀ i, Function.Injective (groupCohomology.map (A := Rep.of (ρ i))
      (B := Rep.of (σ i)) f (Rep.ofHom (ψ i)) 2).hom)
    (D : ∀ i, W →ₗ[k] Q i) (hD : ∀ i h w, D i (τ (f h) w) = σ i h (D i w))
    (hDF : ∀ i v, D i (F i v) = ψ i v) (hDF' : ∀ i j, j ≠ i → ∀ v, D i (F j v) = 0) :
    H2MapInj τ (LinearMap.range (fsum F)).toAddSubgroup ⊤ := by
  intro c hcJ hc hcb
  obtain ⟨b, -, hb⟩ := hcb
  choose x hx using hcJ
  have hxc : ∀ i g h l, ρ i g (x h l i) - x (g * h) l i + x g (h * l) i - x g h i = 0 := by
    intro i g h l
    have e : fsum F (fun i => ρ i g (x h l i) - x (g * h) l i + x g (h * l) i - x g h i) =
        fsum F 0 := by
      rw [map_zero, ← hc g h l, ← hx, ← hx, ← hx, ← hx, ← fsum_equivariant ρ τ F hF, ← map_sub,
        ← map_add, ← map_sub]
      rfl
    exact congrFun (hinjF e) i
  have hDx : ∀ i h h', D i (c (f h) (f h')) = ψ i (x (f h) (f h') i) := by
    intro i h h'
    rw [← hx, fsum_apply, map_sum, Finset.sum_eq_single i (fun j _ hj => hDF' i j hj _)
      (fun hi => absurd (Finset.mem_univ i) hi), hDF]
  have hcob : ∀ i, ∃ y : G → V, ∀ g h, x g h i = ρ i g (y h) - y (g * h) + y g := by
    intro i
    refine coboundary₂_of_map_injective (ρ i) f (σ i) (ψ i) (hstab i) (c := fun g h => x g h i)
      (hxc i) ⟨fun h => D i (b (f h)), fun h h' => ?_⟩
    simp only [map_mul]
    rw [← hDx, hb, map_add, map_sub, hD]
  choose y hy using hcob
  refine ⟨fun g => fsum F (fun i => y i g), fun g => LinearMap.mem_range_self _ _, fun g h => ?_⟩
  rw [← hx g h, ← fsum_equivariant ρ τ F hF, ← map_sub, ← map_add]
  congr 1
  funext i
  exact hy i g h

/-- **Surjectivity in degree one by dimensions** (`tensor:sp-cubic-cohomology`). -/
theorem glue_h1MapSurj [Finite G] [FiniteDimensional k V] [FiniteDimensional k W]
    (hF : ∀ i g v, F i (ρ i g v) = τ g (F i v)) (hinjF : Function.Injective (fsum F))
    (hinj : H1MapInj τ (LinearMap.range (fsum F)).toAddSubgroup ⊤)
    (hdim : Module.finrank k (groupCohomology (Rep.of τ) 1) ≤
      ∑ i, Module.finrank k (groupCohomology (Rep.of (ρ i)) 1)) :
    H1MapSurj τ (LinearMap.range (fsum F)).toAddSubgroup ⊤ := by
  classical
  set Z : ι → Submodule k (G → V) := fun i => cocycles₁ (Rep.of (ρ i))
  set ZT := cocycles₁ (Rep.of τ)
  -- the pushforward of cocycles
  let Ψ₀ : ((i : ι) → Z i) →ₗ[k] (G → W) :=
    ∑ i, (F i).compLeft G ∘ₗ (Z i).subtype ∘ₗ LinearMap.proj i
  have hΨ₀ : ∀ z g, Ψ₀ z g = fsum F (fun i => (z i : G → V) g) := by
    intro z g
    simp [Ψ₀, fsum_apply, LinearMap.sum_apply, Finset.sum_apply]
  have hΨ₀mem : ∀ z, Ψ₀ z ∈ ZT := by
    intro z
    refine mem_cocycles₁_of_aff τ fun g h => ?_
    rw [hΨ₀, hΨ₀, hΨ₀, ← fsum_equivariant ρ τ F hF, ← map_add]
    congr 1
    funext i
    exact aff_of_mem_cocycles₁ (ρ i) (z i).2 g h
  let Ψ : ((i : ι) → Z i) →ₗ[k] ZT := LinearMap.codRestrict ZT Ψ₀ hΨ₀mem
  let Φ := (H1π (Rep.of τ)).hom ∘ₗ Ψ
  let Pr : ((i : ι) → Z i) →ₗ[k] ((i : ι) → groupCohomology (Rep.of (ρ i)) 1) :=
    LinearMap.pi fun i => (H1π (Rep.of (ρ i))).hom ∘ₗ LinearMap.proj i
  -- finiteness
  have hsurjπ : ∀ {X : Type} [AddCommGroup X] [Module k X] (σ : Representation k G X),
      Function.Surjective (H1π (Rep.of σ)).hom := fun σ =>
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have : ∀ i, Module.Finite k (groupCohomology (Rep.of (ρ i)) 1) := fun i =>
    Module.Finite.of_surjective _ (hsurjπ (ρ i))
  have : Module.Finite k (groupCohomology (Rep.of τ) 1) :=
    Module.Finite.of_surjective _ (hsurjπ τ)
  -- the kernel of `Φ` lies in the kernel of `Pr`
  have hker : LinearMap.ker Φ ≤ LinearMap.ker Pr := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    have hz' : Ψ₀ z ∈ coboundaries₁ (Rep.of τ) := by
      have := (H1π_eq_zero_iff (A := Rep.of τ) (Ψ z)).1 hz
      exact this
    obtain ⟨b, hb⟩ := (mem_coboundaries₁_iff' τ).1 hz'
    obtain ⟨j, hjJ, hj⟩ := hinj (Ψ₀ z) (fun g => by rw [hΨ₀]; exact LinearMap.mem_range_self _ _)
      (aff_of_mem_cocycles₁ τ (hΨ₀mem z)) ⟨b, AddSubgroup.mem_top _, hb⟩
    obtain ⟨y, rfl⟩ := hjJ
    funext i
    rw [Pi.zero_apply]
    show (H1π (Rep.of (ρ i))).hom (z i) = 0
    rw [H1π_eq_zero_iff]
    refine (mem_coboundaries₁_iff' (ρ i)).2 ⟨y i, fun g => ?_⟩
    have e : fsum F (fun i => (z i : G → V) g) = fsum F (fun i => ρ i g (y i) - y i) := by
      rw [← hΨ₀, hj g, fsum_coboundary ρ τ F hF]
    exact congrFun (hinjF e) i
  -- dimension count
  have hrkΦ := LinearMap.finrank_range_add_finrank_ker Φ
  have hrkPr := LinearMap.finrank_range_add_finrank_ker Pr
  have hPrtop : LinearMap.range Pr = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    choose z hz using fun i => hsurjπ (ρ i) (w i)
    exact ⟨z, funext fun i => hz i⟩
  have hfinPr : Module.finrank k (LinearMap.range Pr) =
      ∑ i, Module.finrank k (groupCohomology (Rep.of (ρ i)) 1) := by
    rw [hPrtop, finrank_top, Module.finrank_pi_fintype]
  have hle := Submodule.finrank_mono hker
  have hΦtop : LinearMap.range Φ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    have e1 : Module.finrank k (LinearMap.range Φ) + Module.finrank k (LinearMap.ker Φ) =
        Module.finrank k (LinearMap.range Pr) + Module.finrank k (LinearMap.ker Pr) :=
      hrkΦ.trans hrkPr.symm
    have e2 : Module.finrank k (groupCohomology (Rep.of τ) 1) ≤
        Module.finrank k (LinearMap.range Pr) := hfinPr ▸ hdim
    change Module.finrank k (groupCohomology (Rep.of τ) 1) ≤ _
    omega
  -- conclusion
  intro c _ hc
  have hcZ := mem_cocycles₁_of_aff τ hc
  obtain ⟨z, hz⟩ : ∃ z, Φ z = (H1π (Rep.of τ)).hom ⟨c, hcZ⟩ := by
    have : (H1π (Rep.of τ)).hom ⟨c, hcZ⟩ ∈ LinearMap.range Φ := by
      rw [hΦtop]
      exact Submodule.mem_top
    exact this
  have hdiff := (H1π_eq_iff (A := Rep.of τ) ⟨c, hcZ⟩ (Ψ z)).1 hz.symm
  obtain ⟨b, hb⟩ := (mem_coboundaries₁_iff' τ).1 hdiff
  refine ⟨Ψ₀ z, fun g => by rw [hΨ₀]; exact LinearMap.mem_range_self _ _,
    aff_of_mem_cocycles₁ τ (hΨ₀mem z), b, AddSubgroup.mem_top _, fun g => ?_⟩
  exact hb g

end Glue

end GroupIso.Classical.P6bPrCubB
