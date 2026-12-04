import GroupIso.MatrixGroup.Components

/-!
# `app:matrix-links`: the centre of the commutant of a homogeneous module

`app:matrix-operations` ("An endomorphism field represented on an `r`-dimensional simple module has
at most `p^r` elements; enumerating that field, when necessary, also fits the same bound"), used
for the kernels `J_i` of `app:matrix-links`.

Let `S ≤ GL(V)` act semisimply and homogeneously on `V`, and let `E = End_S(V)`. An element `f`
of the centre of `E` that kills one nonzero vector is zero (`eq_zero_of_center`): its kernel
contains a simple submodule `X`; every simple submodule `Y` is the image of `X` under an
`S`-map `φ`, and `φ` composed with a projection onto `X` lies in `E`, so `f` commutes with it and
kills `Y`; the simple submodules span `V`. Hence `f ↦ f w` is injective on the centre, and the
centre has dimension at most `dim V` (`finrank_center_le`).

All proved.
-/

namespace GroupIso.MatrixGroup.LCLinks

section Rep

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `ψ` commutes with every element of `S`. -/
def CommS (S : Subgroup (GLin K V)) (ψ : V →ₗ[K] V) : Prop :=
  ∀ s ∈ S, ψ ∘ₗ (s : V →ₗ[K] V) = (s : V →ₗ[K] V) ∘ₗ ψ

/-- `ψ` lies in the centre of `End_S(V)`. -/
def CenterS (S : Subgroup (GLin K V)) (ψ : V →ₗ[K] V) : Prop :=
  CommS S ψ ∧ ∀ χ, CommS S χ → ψ ∘ₗ χ = χ ∘ₗ ψ

theorem isInvariant_iSup {S : Subgroup (GLin K V)} {ι : Sort*} {Y : ι → Submodule K V}
    (h : ∀ i, IsInvariant S (Y i)) : IsInvariant S (⨆ i, Y i) := by
  intro s hs v hv
  have : (⨆ i, Y i) ≤ (⨆ i, Y i).comap (s : V →ₗ[K] V) :=
    iSup_le fun i x hx => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i (h i s hs x hx))
  exact this hv

/-- In a semisimple module, the simple submodules span. -/
theorem iSup_simple_eq_top [FiniteDimensional K V] {S : Subgroup (GLin K V)}
    (hss : IsSemisimpleRestr S) : (⨆ (Y : Submodule K V) (_ : IsSimpleSub S Y), Y) = ⊤ := by
  set T := ⨆ (Y : Submodule K V) (_ : IsSimpleSub S Y), Y with hT
  have hTinv : IsInvariant S T := isInvariant_iSup fun Y =>
    isInvariant_iSup (Y := fun (_ : IsSimpleSub S Y) => Y) fun hY => hY.1
  obtain ⟨C, hC, hc⟩ := hss T hTinv
  by_contra hne
  have hCne : C ≠ ⊥ := by
    intro h
    rw [h] at hc
    exact hne (eq_top_of_isCompl_bot hc)
  obtain ⟨Y, hYC, hY⟩ := exists_simpleSub_le S hC hCne
  have hYT : Y ≤ T := le_iSup₂_of_le Y hY le_rfl
  have : Y ≤ T ⊓ C := le_inf hYT hYC
  rw [hc.inf_eq_bot, le_bot_iff] at this
  exact hY.2.1.ne' this

/-- **An element of the centre of `End_S(V)` killing a nonzero vector is zero**, for `V`
semisimple and homogeneous under `S`. -/
theorem eq_zero_of_center [FiniteDimensional K V] {S : Subgroup (GLin K V)}
    (hss : IsSemisimpleRestr S) (hhom : IsHomogeneousRestr S) {f : V →ₗ[K] V}
    (hf : CenterS S f) {w : V} (hw : w ≠ 0) (hfw : f w = 0) : f = 0 := by
  -- the kernel of `f` is invariant and contains a simple submodule `X`
  have hNinv : IsInvariant S (LinearMap.ker f) := by
    intro s hs v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := congrArg (fun φ : V →ₗ[K] V => φ v) (hf.1 s hs)
    simp only [LinearMap.comp_apply, hv, map_zero] at this
    exact this
  have hNne : LinearMap.ker f ≠ ⊥ := fun h => hw (by
    have : w ∈ LinearMap.ker f := hfw
    rwa [h, Submodule.mem_bot] at this)
  obtain ⟨X, hXN, hX⟩ := exists_simpleSub_le S hNinv hNne
  obtain ⟨C, hC, hc⟩ := hss X hX.1
  -- every simple submodule lies in the kernel
  have hY : ∀ Y, IsSimpleSub S Y → Y ≤ LinearMap.ker f := by
    intro Y hYs
    obtain ⟨φ, hφY, -, hφS⟩ := hhom X Y hX hYs
    let ψ : V →ₗ[K] V := φ ∘ₗ X.subtype ∘ₗ Submodule.projectionOnto X C hc
    have hψ : CommS S ψ := by
      intro s hs
      apply LinearMap.ext
      intro v
      obtain ⟨x, c, rfl⟩ : ∃ x : X, ∃ c : C, (x : V) + c = v := by
        have : v ∈ X ⊔ C := by rw [hc.sup_eq_top]; trivial
        obtain ⟨x, hx, c, hc', rfl⟩ := Submodule.mem_sup.1 this
        exact ⟨⟨x, hx⟩, ⟨c, hc'⟩, rfl⟩
      have hsx : (s : V →ₗ[K] V) x ∈ X := hX.1 s hs x x.2
      have hsc : (s : V →ₗ[K] V) c ∈ C := hC s hs c c.2
      have e1 : Submodule.projectionOnto X C hc ((s : V →ₗ[K] V) ((x : V) + c)) = ⟨_, hsx⟩ := by
        have h1 := Submodule.projectionOnto_apply_left hc (⟨_, hsx⟩ : X)
        have h2 := Submodule.projectionOnto_apply_right hc (⟨_, hsc⟩ : C)
        simp only at h1 h2
        rw [map_add, map_add, h1, h2, add_zero]
      have e2 : Submodule.projectionOnto X C hc ((x : V) + c) = x := by
        rw [map_add, Submodule.projectionOnto_apply_left, Submodule.projectionOnto_apply_right,
          add_zero]
      simp only [ψ, LinearMap.comp_apply, Submodule.subtype_apply]
      rw [e1, e2]
      exact hφS s hs x x.2
    intro y hy
    rw [← hφY] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hfx : f x = 0 := hXN hx
    have h1 : ψ x = φ x := by
      simp only [ψ, LinearMap.comp_apply]
      rw [show x = ((⟨x, hx⟩ : X) : V) from rfl, Submodule.projectionOnto_apply_left]
      rfl
    have h2 := congrArg (fun χ : V →ₗ[K] V => χ x) (hf.2 ψ hψ)
    simp only [LinearMap.comp_apply, hfx, map_zero, h1] at h2
    exact h2
  have htop := iSup_simple_eq_top hss
  have : (⊤ : Submodule K V) ≤ LinearMap.ker f := by
    rw [← htop]
    exact iSup₂_le fun Y hYs => hY Y hYs
  exact LinearMap.ker_eq_top.1 (top_le_iff.1 this)

/-- **The centre of `End_S(V)` has dimension at most `dim V`**, for `V` semisimple and
homogeneous under `S`. -/
theorem finrank_center_le [FiniteDimensional K V] {S : Subgroup (GLin K V)}
    (hss : IsSemisimpleRestr S) (hhom : IsHomogeneousRestr S) (F : Submodule K (V →ₗ[K] V))
    (hF : ∀ f ∈ F, CenterS S f) : Module.finrank K F ≤ Module.finrank K V := by
  by_cases hV : ∃ w : V, w ≠ 0
  · obtain ⟨w, hw⟩ := hV
    let ev : F →ₗ[K] V := (LinearMap.applyₗ w).comp F.subtype
    have hinj : Function.Injective ev := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro f hf
      have h0 : (f : V →ₗ[K] V) w = 0 := hf
      exact Subtype.ext (eq_zero_of_center hss hhom (hF f f.2) hw h0)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  · push Not at hV
    have : Subsingleton V := ⟨fun a b => by rw [hV a, hV b]⟩
    have : Subsingleton (V →ₗ[K] V) := inferInstance
    have : Subsingleton F := inferInstance
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _

end Rep

end GroupIso.MatrixGroup.LCLinks
