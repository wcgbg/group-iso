import GroupIso.ThreeTensor.Alg3.W10Ax.TensorBase
import GroupIso.ThreeTensor.Alg3.W10Ax.Square
import GroupIso.Cited.Structural.SteinbergSquareLayer
import GroupIso.ThreeTensor.Alg3.W11Ax.EqTwist

/-!
# Actual submodules with one type outside degree two, one classical factor

`cubic_witness` (`cubic:socle-witness`, `cubic:different-twists`, the step of `cubic:detection` used by
`GroupIso.W8Cubic.comp_detect_K`): for one stable classical factor `D = F.derived` over its
defining field `K` and the cubic module `T = V_{s₁} ⊗_K V_{s₂} ⊗_K V_{s₃}` of twisted natural or
dual modules, every simple subquotient `N/P` of `T` not occurring in degree at most two lies in
an actual submodule `Q ≤ T` that has a simple subquotient isomorphic to `N/P` and all of whose
simple subquotients occur in degree at most two or are isomorphic to `N/P`. From wave 8 to
wave 9 this was the derived-form axiom `Cited.steinberg_cubic_witness`.

Proof (`cubic:different-twists`). If the three exponents are congruent modulo the twist period (one
twist class), this is `W11Ax.cubic_witness_eqTwist` (the highest-weight construction of `cubic:detection`: proved for `SL_n(K)`, `SU(σ, H)`, `Sp(J)` and `Ω(Q)` in characteristic `p > 3` and
in characteristic `2` and `3`, citing only `Cited.steinberg_su_mixed_restrict` for `SU_n(3)`;
until wave 21 the residual cases were the axiom `steinberg_cubic_witness_eqTwist_rest`; in wave 10
the axiom
`Cited.steinberg_cubic_witness_eqTwist` covered the whole twist class). Otherwise some position
`c` has an exponent
outside the classes of the other two positions `a, b` (exactly two equal exponents, or three
distinct exponents). Rearrange `T ≅ S ⊗_K V_c` with `S = V_a ⊗_K V_b` (`witness_arr`), and apply
`witness_layer`:

* `N/P` lies in a layer `(N₀/P₀) ⊗ V_c` of a composition factor `N₀/P₀` of `S` (`layer`);
* if `N₀/P₀` is a trivial or Frobenius-natural type, its layers have a two-position (or
  one-position) presentation, so they occur in degree at most two (`cubic:different-twists`);
* otherwise `N₀/P₀` is absolutely irreducible and lies in an actual square submodule `M'` with no
  other type outside degree one (`W10Ax.square_witness`, `cubic:different-twists`), and the
  layers `(N₀/P₀) ⊗ V_c` are simple (`Cited.steinberg_squareLayer_simple`, Steinberg's
  tensor-product theorem, `cubic:different-twists`);
* `Q = M' ⊗ V_c` (`cubic:different-twists`).

The generic facts about subquotients along a surjection of groups (`W8Cubic.isSimpleSubquot_iff`,
`inv_comp_iff`, `sq_comp_iff`, `sqIso_comp`) were moved here unchanged from
`W8Cubic/KDetect.lean`, which imports this file.
-/

namespace GroupIso.W8Cubic

open GroupIso.Classical GroupIso.W7Cubic

section Conv

variable {k H G W : Type*} [Field k] [Group H] [Group G] [AddCommGroup W] [Module k W]

theorem isSimpleSubquot_iff (ρ : Representation k H W) (N P : Submodule k W) :
    IsSimpleSubquot ρ N P ↔ SQ (fun h => ρ h) N P ∧ N ≠ P :=
  ⟨fun h => ⟨⟨h.le.le, h.invN, h.invP, h.simple⟩, ne_of_gt h.le⟩,
    fun h => ⟨lt_of_le_of_ne h.1.le (Ne.symm h.2), h.1.invN, h.1.invP, h.1.simple⟩⟩

theorem inv_comp_iff (ρ : Representation k H W) {π : G →* H} (hπ : Function.Surjective π)
    (X : Submodule k W) : Inv (fun g => ρ (π g)) X ↔ Inv (fun h => ρ h) X :=
  ⟨fun hX h x hx => by obtain ⟨g, rfl⟩ := hπ h; exact hX g x hx, fun hX g x hx => hX (π g) x hx⟩

theorem sq_comp_iff (ρ : Representation k H W) {π : G →* H} (hπ : Function.Surjective π)
    (N P : Submodule k W) : SQ (fun g => ρ (π g)) N P ↔ SQ (fun h => ρ h) N P := by
  constructor
  · intro h
    exact ⟨h.le, (inv_comp_iff ρ hπ N).1 h.invN, (inv_comp_iff ρ hπ P).1 h.invP,
      fun X h1 h2 h3 => h.simple X h1 h2 ((inv_comp_iff ρ hπ X).2 h3)⟩
  · intro h
    exact ⟨h.le, (inv_comp_iff ρ hπ N).2 h.invN, (inv_comp_iff ρ hπ P).2 h.invP,
      fun X h1 h2 h3 => h.simple X h1 h2 ((inv_comp_iff ρ hπ X).1 h3)⟩

theorem sqIso_comp {W' : Type*} [AddCommGroup W'] [Module k W'] (ρ : Representation k H W)
    (ρ' : Representation k H W') (π : G →* H) {N P : Submodule k W} {N' P' : Submodule k W'}
    (h : SQIso (fun h => ρ h) N P (fun h => ρ' h) N' P') :
    SQIso (fun g => ρ (π g)) N P (fun g => ρ' (π g)) N' P' := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  exact ⟨f, h1, h2, h3, fun g => h4 (π g)⟩

end Conv

end GroupIso.W8Cubic

namespace GroupIso.W10Ax

open GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.Classical
open scoped TensorProduct

section Abstract

variable {K G M U C T : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup U]
  [Module K U] [AddCommGroup C] [Module K C] [AddCommGroup T] [Module K T]

/-- The image of an invariant subspace under a map equivariant modulo an invariant `L`, plus `L`,
is invariant (the form of `inv_map_sup` over the field of the maps). -/
theorem inv_map_supK {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    {A : G → V →ₗ[K] V} {B : G → V' →ₗ[K] V'} (φ : V →ₗ[K] V') {L : Submodule K V'}
    {X : Submodule K V} (hX : Inv A X) (hL : Inv B L)
    (he : ∀ g, ∀ x ∈ X, φ (A g x) - B g (φ x) ∈ L) : Inv B (X.map φ ⊔ L) := by
  intro g y hy
  obtain ⟨a, ⟨x, hx, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add]
  refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (hL g b hb))
  have e : B g (φ x) = φ (A g x) - (φ (A g x) - B g (φ x)) := by abel
  rw [e]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_, hX g x hx, rfl⟩)
    (Submodule.mem_sup_right (he g x hx))

/-- **Transfer of the simple subquotients of a layer along an isomorphism**, over the field of
the layers (the form of `tsub_transfer` without restriction of scalars). If `f` induces an
isomorphism `N₀/P₀ ≅ N_U/P_U`, every nonzero simple subquotient `Y/P_Y` of `M ⊗ C` between
`P₀ ⊗ C` and `N₀ ⊗ C` is isomorphic to a nonzero simple subquotient of `U ⊗ C` between
`P_U ⊗ C` and `N_U ⊗ C`. -/
theorem tsub_transferK [FiniteDimensional K C] {AM : G → M →ₗ[K] M} {AU : G → U →ₗ[K] U}
    {AC : G → C →ₗ[K] C} {N₀ P₀ : Submodule K M} {NU PU : Submodule K U}
    (hiso : SQIso AM N₀ P₀ AU NU PU) (hPU : Inv AU PU) (hPUN : PU ≤ NU)
    {Y PY : Submodule K (M ⊗[K] C)} (hs : SQ (tfam AM AC) Y PY) (hne : Y ≠ PY)
    (hP : tsub C P₀ ≤ PY) (hN : Y ≤ tsub C N₀) :
    ∃ Y' PY' : Submodule K (U ⊗[K] C), SQ (tfam AU AC) Y' PY' ∧ Y' ≠ PY' ∧
      tsub C PU ≤ PY' ∧ Y' ≤ tsub C NU ∧ SQIso (tfam AM AC) Y PY (tfam AU AC) Y' PY' := by
  obtain ⟨f, hfN, hfP, -, hfe⟩ := hiso
  set Fm : M ⊗[K] C →ₗ[K] U ⊗[K] C := LinearMap.rTensor C f with hFm
  set L : Submodule K (U ⊗[K] C) := tsub C PU with hL
  have hLinv : Inv (tfam AU AC) L := inv_tsub hPU
  have key1 : ∀ t ∈ tsub C N₀, Fm t ∈ tsub C NU := fun _ ht =>
    tsub_induction (q := fun t => LinearMap.rTensor C f t ∈ tsub C NU) (by simp) (fun x hx c => by
      rw [LinearMap.rTensor_tmul]; exact tmul_mem_tsub (hfN x hx) c)
      (fun s t hs ht => by rw [map_add]; exact Submodule.add_mem _ hs ht) ht
  have key2 : ∀ g, ∀ t ∈ tsub C N₀, Fm (tfam AM AC g t) - tfam AU AC g (Fm t) ∈ L :=
    fun g _ ht =>
    tsub_induction (q := fun t => LinearMap.rTensor C f (tfam AM AC g t) -
      tfam AU AC g (LinearMap.rTensor C f t) ∈ tsub C PU) (by simp) (fun x hx c => by
      rw [tfam_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, tfam_tmul,
        ← TensorProduct.sub_tmul]
      exact tmul_mem_tsub (hfe g x hx) _)
      (fun s t hs ht => by
        simp only [map_add]
        rw [add_sub_add_comm]
        exact Submodule.add_mem _ hs ht) ht
  have he : ∀ g, ∀ y ∈ Y, Fm (tfam AM AC g y) - tfam AU AC g (Fm y) ∈ L :=
    fun g y hy => key2 g y (hN hy)
  have hiso' : SQIso (tfam AM AC) Y PY (tfam AU AC) (Y.map Fm ⊔ L) (PY.map Fm ⊔ L) := by
    refine ⟨Fm, fun y hy => Submodule.mem_sup_left ⟨y, hy, rfl⟩,
      fun y hy => ⟨fun h => ?_, fun h => Submodule.mem_sup_left ⟨y, h, rfl⟩⟩,
      fun y' hy' => ?_, fun g y hy => Submodule.mem_sup_right (he g y hy)⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.1 h
      have hyq : y - q ∈ tsub C N₀ := Submodule.sub_mem _ (hN hy) (hN (hs.le hq))
      have hfyq : LinearMap.rTensor C f (y - q) ∈ tsub C PU := by
        have hab' : LinearMap.rTensor C f q + b = LinearMap.rTensor C f y := hab
        have : LinearMap.rTensor C f (y - q) = b := by
          rw [map_sub, ← hab', add_sub_cancel_left]
        rw [this]
        exact hb
      have h1 : y - q ∈ PY := hP (mem_tsub_of_rTensor f hfP hyq hfyq)
      have := PY.add_mem h1 hq
      rwa [sub_add_cancel] at this
    · obtain ⟨_, ⟨y, hy, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hy'
      refine ⟨y, hy, ?_⟩
      rw [sub_add_cancel_left]
      exact Submodule.mem_sup_right (L.neg_mem hb)
  have hYinv := inv_map_supK Fm hs.invN hLinv he
  have hPYinv := inv_map_supK Fm hs.invP hLinv fun g y hy => he g y (hs.le hy)
  have hs' := hs.of_sqIso hiso' (sup_le_sup_right (Submodule.map_mono hs.le) _) hYinv hPYinv
  refine ⟨_, _, hs', ne_of_sqIso hs hne hiso', le_sup_right, sup_le ?_ ?_, hiso'⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact key1 y (hN hy)
  · exact fun x hx => tsub_mono hPUN hx

/-- A nonzero simple subquotient lying in a simple subquotient `N/P` is `N/P` itself. -/
theorem sq_eq_of_simple {V : Type*} [AddCommGroup V] [Module K V] {A : G → V →ₗ[K] V}
    {N P N₂ P₂ : Submodule K V} (hs : SQ A N P) (hs₂ : SQ A N₂ P₂) (hne : N₂ ≠ P₂)
    (hP : P ≤ P₂) (hN : N₂ ≤ N) : N₂ = N ∧ P₂ = P := by
  have hPN : P₂ ⊓ N = P := by
    rcases hs.simple (P₂ ⊓ N) (le_inf hP hs.le) inf_le_right (hs₂.invP.inf hs.invN) with h | h
    · exact h
    · exact absurd (le_antisymm hs₂.le (hN.trans (h ▸ inf_le_left))) (Ne.symm hne)
  have hP₂ : P₂ = P := by
    rw [← hPN]
    exact (inf_eq_left.2 (hs₂.le.trans hN)).symm
  subst hP₂
  rcases hs.simple N₂ hs₂.le hN hs₂.invN with h | h
  · exact absurd h hne
  · exact ⟨h, rfl⟩

/-- **Actual submodules with one type outside `Deg`, one factor** (`cubic:socle-witness`, `cubic:different-twists`, abstract form). Let `Ψ : T ≅ M ⊗_K C` be an equivariant isomorphism (the
rearrangement of a cubic module as a square `M` times a third position `C`). Suppose that every
nonzero simple subquotient `N₀/P₀` of `M` that is not `Low` has a simple layer
`(N₀ ⊗ C)/(P₀ ⊗ C)` and lies in an actual submodule `M'` with no other type outside `Low`
(`h_ax`), and that the simple subquotients of `T` isomorphic to simple subquotients of a layer of
a `Low` type have `Deg` (`h_low`). Then every nonzero simple subquotient `N/P` of `T` without
`Deg` lies in an actual submodule `Q ≤ T` that has a simple subquotient isomorphic to `N/P` and
all of whose nonzero simple subquotients have `Deg` or are isomorphic to `N/P`. -/
theorem witness_layer [FiniteDimensional K M] [FiniteDimensional K C] [Nontrivial C]
    (AS : G → M →ₗ[K] M) (AC : G → C →ₗ[K] C) (AT : G → T →ₗ[K] T) (Ψ : T ≃ₗ[K] M ⊗[K] C)
    (hΨ : ∀ g t, Ψ (AT g t) = tfam AS AC g (Ψ t))
    (Deg : Submodule K T → Submodule K T → Prop) (Low : Submodule K M → Submodule K M → Prop)
    (h_ax : ∀ N₀ P₀ : Submodule K M, SQ AS N₀ P₀ → N₀ ≠ P₀ → ¬Low N₀ P₀ →
      SQ (tfam AS AC) (tsub C N₀) (tsub C P₀) ∧
      ∃ M' : Submodule K M, Inv AS M' ∧
        (∃ N' P', N' ≤ M' ∧ SQ AS N' P' ∧ N' ≠ P' ∧ SQIso AS N' P' AS N₀ P₀) ∧
        ∀ N' P', N' ≤ M' → SQ AS N' P' → N' ≠ P' → Low N' P' ∨ SQIso AS N' P' AS N₀ P₀)
    (h_low : ∀ N₀ P₀ : Submodule K M, SQ AS N₀ P₀ → N₀ ≠ P₀ → Low N₀ P₀ →
      ∀ Y PY : Submodule K (M ⊗[K] C), SQ (tfam AS AC) Y PY → Y ≠ PY → tsub C P₀ ≤ PY →
        Y ≤ tsub C N₀ → ∀ N₃ P₃ : Submodule K T, SQ AT N₃ P₃ →
          SQIso AT N₃ P₃ (tfam AS AC) Y PY → Deg N₃ P₃)
    (N P : Submodule K T) (hs : SQ AT N P) (hne : N ≠ P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule K T, Inv AT Q ∧
      (∃ N' P', N' ≤ Q ∧ SQ AT N' P' ∧ N' ≠ P' ∧ SQIso AT N' P' AT N P) ∧
      ∀ N' P', N' ≤ Q → SQ AT N' P' → N' ≠ P' → Deg N' P' ∨ SQIso AT N' P' AT N P := by
  set A := tfam AS AC with hA
  have hinj : Function.Injective Ψ.toLinearMap := Ψ.injective
  have hιe : ∀ g x, Ψ.toLinearMap (AT g x) = A g (Ψ.toLinearMap x) := hΨ
  have hrange : ∀ X : Submodule K (M ⊗[K] C), X ≤ LinearMap.range Ψ.toLinearMap := fun X y _ =>
    ⟨Ψ.symm y, by simp⟩
  have hinvT : Inv AS (⊤ : Submodule K M) := fun _ _ _ => Submodule.mem_top
  have hinvB : Inv AS (⊥ : Submodule K M) := fun g x hx => by
    rw [(Submodule.mem_bot K).1 hx, map_zero]; exact Submodule.zero_mem _
  have hmono : Monotone (tsub (K := K) (M := M) C) := fun _ _ h => tsub_mono h
  have hinvι : ∀ X, Inv AS X → Inv A (tsub C X) := fun _ hX => inv_tsub hX
  -- the layer of `N/P`
  obtain ⟨hs₁, hiso₁⟩ := sq_map_inj Ψ.toLinearMap hinj hιe hs
  obtain ⟨N₀, P₀, hs₀, hne₀, -, -, N₂, P₂, hs₂, hne₂, hP₂, hN₂, hiso₂⟩ :=
    layer (AM := AS) (A := A) (tsub C) hmono hinvι ⊤ ⊥ hinvT hinvB bot_le _ _ hs₁
      (ne_of_sqIso hs hne hiso₁) (by rw [tsub_bot]; exact bot_le) (by rw [tsub_top]; exact le_top)
  have hisoNP : SQIso AT N P A N₂ P₂ := sqIso_trans hs₁.le hiso₁ hiso₂
  have hlow : ¬Low N₀ P₀ := fun hl =>
    hnd (h_low N₀ P₀ hs₀ hne₀ hl N₂ P₂ hs₂ hne₂ hP₂ hN₂ N P hs hisoNP)
  obtain ⟨hsL, M', hM', ⟨NX, PX, hNX, hsX, hneX, hisoX⟩, hone⟩ := h_ax N₀ P₀ hs₀ hne₀ hlow
  obtain ⟨rfl, rfl⟩ := sq_eq_of_simple hsL hs₂ hne₂ hP₂ hN₂
  -- every nonzero simple subquotient of a layer of a type isomorphic to `N₀/P₀` is the layer
  -- of `N₀/P₀`, hence isomorphic to `N/P`
  have htype : ∀ N₁ P₁ : Submodule K M, SQ AS N₁ P₁ → SQIso AS N₁ P₁ AS N₀ P₀ →
      ∀ Y PY, SQ A Y PY → Y ≠ PY → tsub C P₁ ≤ PY → Y ≤ tsub C N₁ →
        SQIso A Y PY AT N P := by
    intro N₁ P₁ hs₁' hiso Y PY hsY hneY hPY hYN
    obtain ⟨Y', PY', hsY', hneY', hPY', hYN', hisoY⟩ :=
      tsub_transferK hiso hs₀.invP hs₀.le hsY hneY hPY hYN
    obtain ⟨rfl, rfl⟩ := sq_eq_of_simple hsL hsY' hneY' hPY' hYN'
    exact sqIso_trans hsY'.le hisoY (sqIso_symm hs hsL hisoNP)
  refine ⟨(tsub C M').comap Ψ.toLinearMap, fun g x hx => ?_, ?_, fun N' P' hN' hs' hne' => ?_⟩
  · show Ψ (AT g x) ∈ tsub C M'
    rw [hΨ]
    exact inv_tsub hM' g _ hx
  · -- a constituent of the layer of `N_X/P_X`
    have hlt : tsub C PX < tsub C NX := tsub_lt (lt_of_le_of_ne hsX.le (Ne.symm hneX))
    obtain ⟨Y, hPY, hYN, hsY⟩ := exists_sq_above (inv_tsub (B := AC) hsX.invP)
      (inv_tsub (B := AC) hsX.invN) hlt
    obtain ⟨hsc, hisoc⟩ := sq_comap_inj Ψ.toLinearMap hinj hΨ hsY (hrange _)
    have hneY : Y ≠ tsub C PX := ne_of_gt hPY
    refine ⟨Y.comap Ψ.toLinearMap, (tsub C PX).comap Ψ.toLinearMap,
      Submodule.comap_mono (hYN.trans (tsub_mono hNX)), hsc, fun he => hneY ?_,
      sqIso_trans hsY.le hisoc (htype NX PX hsX hisoX Y _ hsY hneY le_rfl hYN)⟩
    exact Submodule.comap_injective_of_surjective Ψ.surjective he
  · -- the constituents of `Q`
    obtain ⟨hs₁', hiso₁'⟩ := sq_map_inj Ψ.toLinearMap hinj hιe hs'
    have hle : N'.map Ψ.toLinearMap ≤ tsub C M' := by
      rintro _ ⟨x, hx, rfl⟩
      exact hN' hx
    obtain ⟨N₄, P₄, hs₄, hne₄, -, hN₄, N₅, P₅, hs₅, hne₅, hP₅, hN₅, hiso₅⟩ :=
      layer (AM := AS) (A := A) (tsub C) hmono hinvι M' ⊥ hM' hinvB bot_le _ _ hs₁'
        (ne_of_sqIso hs' hne' hiso₁') (by rw [tsub_bot]; exact bot_le) hle
    have hiso' : SQIso AT N' P' A N₅ P₅ := sqIso_trans hs₁'.le hiso₁' hiso₅
    rcases hone N₄ P₄ hN₄ hs₄ hne₄ with h | h
    · exact Or.inl (h_low N₄ P₄ hs₄ hne₄ h N₅ P₅ hs₅ hne₅ hP₅ hN₅ N' P' hs' hiso')
    · exact Or.inr (sqIso_trans hs₅.le hiso' (htype N₄ P₄ hs₄ h N₅ P₅ hs₅ hne₅ hP₅ hN₅))

end Abstract

section Rearrange

variable {K X Y Z : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

theorem assoc_symm_map (f : X →ₗ[K] X) (g : Y →ₗ[K] Y) (h : Z →ₗ[K] Z) (t : X ⊗[K] (Y ⊗[K] Z)) :
    (TensorProduct.assoc K X Y Z).symm (TensorProduct.map f (TensorProduct.map g h) t) =
      TensorProduct.map (TensorProduct.map f g) h ((TensorProduct.assoc K X Y Z).symm t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | tmul y z => simp
    | add u v hu hv =>
      simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
      rw [hu, hv]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem comm_map (f : X →ₗ[K] X) (g : Y →ₗ[K] Y) (t : X ⊗[K] Y) :
    TensorProduct.comm K X Y (TensorProduct.map f g t) =
      TensorProduct.map g f (TensorProduct.comm K X Y t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add s t hs ht => simp only [map_add, hs, ht]

theorem swap23_map (f : X →ₗ[K] X) (g : Y →ₗ[K] Y) (h : Y →ₗ[K] Y) (t : X ⊗[K] (Y ⊗[K] Y)) :
    ((LinearEquiv.lTensor X (TensorProduct.comm K Y Y)).trans
        (TensorProduct.assoc K X Y Y).symm) (TensorProduct.map f (TensorProduct.map g h) t) =
      TensorProduct.map (TensorProduct.map f h) g
        (((LinearEquiv.lTensor X (TensorProduct.comm K Y Y)).trans
          (TensorProduct.assoc K X Y Y).symm) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | tmul y z => simp
    | add u v hu hv =>
      simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
      rw [hu, hv]
  | add s t hs ht => simp only [map_add, hs, ht]

end Rearrange

section Concrete

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- The evaluation of the one-factor product `KProd K (fun _ => n) (fun _ => F)` at its factor. -/
abbrev evOne (F : ClForm K n) : KProd K (fun _ : Fin 1 => n) (fun _ => F) →* F.derived :=
  Pi.evalMonoidHom (fun _ : Fin 1 => F.derived) 0

omit [Fintype K] in
theorem evOne_surjective (F : ClForm K n) : Function.Surjective (evOne F) :=
  fun a => ⟨fun _ => a, rfl⟩

/-- **The witness for a rearrangement `T ≅ (V_a ⊗ V_b) ⊗ V_c` with a new exponent at `c`**
(`cubic:different-twists`). Let `D = F.derived` be a stable derived classical group over a finite
field `K`, viewed as the one-factor product, and `T` a representation with an equivariant
isomorphism `T ≅ (V_a ⊗_K V_b) ⊗_K V_c` of twisted natural or dual modules, where the exponent of
`c` lies outside the classes of the exponents of `a` and `b` modulo the twist period. Every
simple subquotient `N/P` of `T` not occurring in degree at most two lies in an actual submodule
`Q ≤ T` that has a simple subquotient isomorphic to `N/P` and all of whose simple subquotients
occur in degree at most two or are isomorphic to `N/P`. -/
theorem witness_arr (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (a b c : ℕ × Bool)
    (h₁ : ¬c.1 ≡ a.1 [MOD Cited.twistPeriod p F]) (h₂ : ¬c.1 ≡ b.1 [MOD Cited.twistPeriod p F])
    {T : Type} [AddCommGroup T] [Module K T]
    (ρT : Representation K (KProd K (fun _ : Fin 1 => n) (fun _ => F)) T)
    (Ψ : T ≃ₗ[K] ((Fin n → K) ⊗[K] (Fin n → K)) ⊗[K] (Fin n → K))
    (hΨ : ∀ g t, Ψ (ρT g t) = TensorProduct.map (TensorProduct.map
      (Cited.lineRep p F (some a) (evOne F g)) (Cited.lineRep p F (some b) (evOne F g)))
      (Cited.lineRep p F (some c) (evOne F g)) (Ψ t))
    (N P : Submodule K T) (hs : IsSimpleSubquot ρT N P) (hnd : ¬OccursDeg2 (p := p) ρT N P) :
    ∃ Q : Submodule K T, (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
        OccursDeg2 (p := p) ρT N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  classical
  set π := evOne F with hπdef
  have hπ : Function.Surjective π := evOne_surjective F
  have : Nontrivial (Fin n → K) := by
    have : 0 < n := by have := hS.1; omega
    have : Nonempty (Fin n) := ⟨⟨0, this⟩⟩
    infer_instance
  let ρD := (Cited.lineRep p F (some a)).tprod (Cited.lineRep p F (some b))
  let ρC := Cited.lineRep p F (some c)
  let AS : KProd K (fun _ : Fin 1 => n) (fun _ => F) →
      (Fin n → K) ⊗[K] (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] (Fin n → K) := fun g => ρD (π g)
  let AC : KProd K (fun _ : Fin 1 => n) (fun _ => F) → (Fin n → K) →ₗ[K] (Fin n → K) :=
    fun g => ρC (π g)
  let Low : Submodule K ((Fin n → K) ⊗[K] (Fin n → K)) →
      Submodule K ((Fin n → K) ⊗[K] (Fin n → K)) → Prop := fun N₀ P₀ =>
    ∃ (u : Option (ℕ × Bool)) (N' P' : Submodule K (Fin (u.elim 1 fun _ => n) → K)),
      SQ (fun g => Cited.lineRep p F u (π g)) N' P' ∧ N' ≠ P' ∧
        SQIso AS N₀ P₀ (fun g => Cited.lineRep p F u (π g)) N' P'
  -- the square axiom and Steinberg's tensor-product theorem
  have h_ax : ∀ N₀ P₀ : Submodule K ((Fin n → K) ⊗[K] (Fin n → K)), SQ AS N₀ P₀ → N₀ ≠ P₀ →
      ¬Low N₀ P₀ → SQ (tfam AS AC) (tsub (Fin n → K) N₀) (tsub (Fin n → K) P₀) ∧
      ∃ M' : Submodule K ((Fin n → K) ⊗[K] (Fin n → K)), Inv AS M' ∧
        (∃ N' P', N' ≤ M' ∧ SQ AS N' P' ∧ N' ≠ P' ∧ SQIso AS N' P' AS N₀ P₀) ∧
        ∀ N' P', N' ≤ M' → SQ AS N' P' → N' ≠ P' → Low N' P' ∨ SQIso AS N' P' AS N₀ P₀ := by
    intro N₀ P₀ hs₀ hne₀ hlow
    have hsD : IsSimpleSubquot ρD N₀ P₀ :=
      (isSimpleSubquot_iff ρD N₀ P₀).2 ⟨(sq_comp_iff ρD hπ N₀ P₀).1 hs₀, hne₀⟩
    have hnd1 : ¬Cited.OccursDeg1 p F ρD N₀ P₀ := by
      rintro ⟨u, N', P', hsq, hiso⟩
      obtain ⟨hsq', hne'⟩ := (isSimpleSubquot_iff _ N' P').1 hsq
      exact hlow ⟨u, N', P', (sq_comp_iff _ hπ N' P').2 hsq', hne', sqIso_comp ρD _ π hiso⟩
    obtain ⟨habs, M', hM', ⟨NX, PX, hNX, hsX, hisoX⟩, hone⟩ :=
      square_witness F hV hS a b N₀ P₀ hsD hnd1
    have hL := Cited.steinberg_squareLayer_simple F hV hS a b c h₁ h₂ N₀ P₀ hsD habs hnd1
    obtain ⟨hL', -⟩ := (isSimpleSubquot_iff _ _ _).1 hL
    refine ⟨(sq_comp_iff (ρD.tprod ρC) hπ _ _).2 hL', M', fun g x hx => hM' (π g) x hx, ?_,
      fun N' P' hN' hs' hne' => ?_⟩
    · obtain ⟨hsX', hneX⟩ := (isSimpleSubquot_iff _ _ _).1 hsX
      exact ⟨NX, PX, hNX, (sq_comp_iff ρD hπ _ _).2 hsX', hneX, sqIso_comp ρD ρD π hisoX⟩
    · rcases hone N' P' hN' ((isSimpleSubquot_iff _ _ _).2 ⟨(sq_comp_iff ρD hπ _ _).1 hs', hne'⟩)
        with h | h
      · obtain ⟨u, N'', P'', hsq, hiso⟩ := h
        obtain ⟨hsq', hne''⟩ := (isSimpleSubquot_iff _ _ _).1 hsq
        exact Or.inl ⟨u, N'', P'', (sq_comp_iff _ hπ _ _).2 hsq', hne'', sqIso_comp ρD _ π hiso⟩
      · exact Or.inr (sqIso_comp ρD ρD π h)
  -- the layers of the trivial and Frobenius-natural types occur in degree at most two
  have h_low : ∀ N₀ P₀ : Submodule K ((Fin n → K) ⊗[K] (Fin n → K)), SQ AS N₀ P₀ → N₀ ≠ P₀ →
      Low N₀ P₀ → ∀ Y PY : Submodule K (((Fin n → K) ⊗[K] (Fin n → K)) ⊗[K] (Fin n → K)),
        SQ (tfam AS AC) Y PY → Y ≠ PY → tsub (Fin n → K) P₀ ≤ PY → Y ≤ tsub (Fin n → K) N₀ →
        ∀ N₃ P₃ : Submodule K T, SQ (fun g => ρT g) N₃ P₃ →
          SQIso (fun g => ρT g) N₃ P₃ (tfam AS AC) Y PY → OccursDeg2 (p := p) ρT N₃ P₃ := by
    intro N₀ P₀ hs₀ hne₀ hlow Y PY hsY hneY hPY hYN N₃ P₃ hs₃ hiso₃
    obtain ⟨u, NU, PU, hsU, hneU, hisoU⟩ := hlow
    obtain ⟨Y', PY', hsY', hneY', -, -, hisoY'⟩ :=
      tsub_transferK (AC := AC) hisoU hsU.invP hsU.le hsY hneY hPY hYN
    have hiso := sqIso_trans hsY.le hiso₃ hisoY'
    rcases u with _ | ⟨r, d⟩
    · exact ⟨none, some ((0 : Fin 1), c.1, c.2), Y', PY',
        (isSimpleSubquot_iff _ _ _).2 ⟨hsY', hneY'⟩, hiso⟩
    · exact ⟨some ((0 : Fin 1), r, d), some ((0 : Fin 1), c.1, c.2), Y', PY',
        (isSimpleSubquot_iff _ _ _).2 ⟨hsY', hneY'⟩, hiso⟩
  obtain ⟨hs', hne⟩ := (isSimpleSubquot_iff ρT N P).1 hs
  obtain ⟨Q, hQ, ⟨N', P', hN'Q, hs'', hne'', hiso⟩, hall⟩ :=
    witness_layer AS AC (fun g => ρT g) Ψ hΨ (fun N P => OccursDeg2 (p := p) ρT N P) Low h_ax
      h_low N P hs' hne hnd
  refine ⟨Q, hQ, ⟨N', P', hN'Q, (isSimpleSubquot_iff _ _ _).2 ⟨hs'', hne''⟩, hiso⟩,
    fun N' P' hN' hs₄ => ?_⟩
  obtain ⟨hs₄', hne₄⟩ := (isSimpleSubquot_iff _ _ _).1 hs₄
  exact hall N' P' hN' hs₄' hne₄

/-- **Actual submodules with exactly one composition type outside degree two, one classical
factor** (`cubic:socle-witness`, `cubic:different-twists`; in waves 8 and 9 the derived-form axiom
`Cited.steinberg_cubic_witness`, whose statement is unchanged).

Let `D = F.derived` be a stable derived classical group (`SL_n(K)`, `Sp(J)`, `SU(σ, H)` or
`Ω(Q)`, `n ≥ 64`, Witt index `≥ 32`) over a finite field `K` of characteristic `p`, viewed as the
product `KProd K ns Fm` with one factor, and let `T = V_{s₁} ⊗_K V_{s₂} ⊗_K V_{s₃}` be a tensor
product of three twisted natural or dual modules of `D` (`cubeRep (sRep s₁) (sRep s₂) (sRep s₃)`).
If a simple subquotient `N/P` of `T` does not occur in degree at most two (`OccursDeg2`), then
there is a `D`-submodule `Q ≤ T` that has a simple subquotient isomorphic to `N/P` and every simple
subquotient of which occurs in degree at most two or is isomorphic to `N/P`.

Proof: one twist class, `W11Ax.cubic_witness_eqTwist` (`cubic:detection`); otherwise
a position with a new exponent and `witness_arr` (`cubic:different-twists`), through the
rearrangements `T ≅ (V_{s₁} ⊗ V_{s₂}) ⊗ V_{s₃}`, `(V_{s₁} ⊗ V_{s₃}) ⊗ V_{s₂}` and
`(V_{s₂} ⊗ V_{s₃}) ⊗ V_{s₁}`. -/
theorem cubic_witness (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (s₁ s₂ s₃ : Slot 1) :
    let ρT := cubeRep (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p s₃)
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
      IsSimpleSubquot ρT N P → ¬OccursDeg2 (p := p) ρT N P →
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
        (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
          OccursDeg2 (p := p) ρT N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  obtain ⟨i₁, r₁, d₁⟩ := s₁
  obtain ⟨i₂, r₂, d₂⟩ := s₂
  obtain ⟨i₃, r₃, d₃⟩ := s₃
  obtain rfl : i₁ = 0 := Subsingleton.elim _ _
  obtain rfl : i₂ = 0 := Subsingleton.elim _ _
  obtain rfl : i₃ = 0 := Subsingleton.elim _ _
  set m := Cited.twistPeriod p F
  by_cases h12 : r₁ ≡ r₂ [MOD m]
  · by_cases h13 : r₁ ≡ r₃ [MOD m]
    · exact W11Ax.cubic_witness_eqTwist F hV hS _ _ _ h12 h13
    · intro ρT N P hs hnd
      exact witness_arr F hV hS (r₁, d₁) (r₂, d₂) (r₃, d₃) (fun h => h13 h.symm)
        (fun h => h13 (h12.trans h.symm)) ρT (TensorProduct.assoc K _ _ _).symm
        (fun g t => assoc_symm_map _ _ _ t) N P hs hnd
  · by_cases h13 : r₁ ≡ r₃ [MOD m]
    · intro ρT N P hs hnd
      exact witness_arr F hV hS (r₁, d₁) (r₃, d₃) (r₂, d₂) (fun h => h12 h.symm)
        (fun h => h12 (h13.trans h.symm)) ρT
        ((LinearEquiv.lTensor _ (TensorProduct.comm K _ _)).trans (TensorProduct.assoc K _ _ _).symm)
        (fun g t => swap23_map _ _ _ t) N P hs hnd
    · by_cases h23 : r₂ ≡ r₃ [MOD m]
      · intro ρT N P hs hnd
        exact witness_arr F hV hS (r₂, d₂) (r₃, d₃) (r₁, d₁) h12 h13 ρT
          (TensorProduct.comm K _ _) (fun g t => comm_map _ _ t) N P hs hnd
      · intro ρT N P hs hnd
        exact witness_arr F hV hS (r₁, d₁) (r₂, d₂) (r₃, d₃) (fun h => h13 h.symm)
          (fun h => h23 h.symm) ρT (TensorProduct.assoc K _ _ _).symm
          (fun g t => assoc_symm_map _ _ _ t) N P hs hnd

end Concrete

end GroupIso.W10Ax
