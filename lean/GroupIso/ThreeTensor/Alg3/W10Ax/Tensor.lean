import GroupIso.ThreeTensor.Alg3.W9Cubic.Square
import GroupIso.ThreeTensor.Alg3.W10Ax.TensorBase

/-!
# Tensor products with a simple module: transfer and isotypic constituents

Generic helpers for `GroupIso.W10Ax.cubic_witness_two_one` (`cubic:detection`, partition `2 + 1`,
`cubic:detection`, `cubic:field-descent`), in the language of `GroupIso.W7Cubic.SQ`; the layers
`tsub C X = X ⊗ C` and their simplicity are in `W10Ax/TensorBase.lean`.

* `tsub_transfer`: an isomorphism `N₀/P₀ ≅ N_U/P_U` carries the (prime-field) simple
  subquotients of the layer `(N₀/P₀) ⊗ C` to isomorphic ones of `(N_U/P_U) ⊗ C`.
* `sq_isotypic_uniq`: the `F`-simple subquotients of a `K`-simple subquotient (`K ⊇ F` finite)
  are pairwise isomorphic (the restriction of scalars is isotypic, `cubic:field-descent`).
-/

namespace GroupIso.W10Ax

open GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.Classical
open scoped TensorProduct

section Transfer

variable {F K G M U C : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup M] [Module K M]
  [Module F M] [IsScalarTower F K M] [AddCommGroup U] [Module K U] [Module F U]
  [IsScalarTower F K U] [AddCommGroup C] [Module K C]

/-- The image of an invariant subspace under a map equivariant modulo an invariant `L`, plus `L`,
is invariant. -/
theorem inv_map_sup {V V' : Type*} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} (φ : V →ₗ[F] V') {L : Submodule F V'}
    {X : Submodule F V} (hX : Inv A X) (hL : Inv B L)
    (he : ∀ g, ∀ x ∈ X, φ (A g x) - B g (φ x) ∈ L) : Inv B (X.map φ ⊔ L) := by
  intro g y hy
  obtain ⟨a, ⟨x, hx, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add]
  refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (hL g b hb))
  have e : B g (φ x) = φ (A g x) - (φ (A g x) - B g (φ x)) := by abel
  rw [e]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_, hX g x hx, rfl⟩)
    (Submodule.mem_sup_right (he g x hx))

/-- **Transfer of the simple subquotients of a layer along an isomorphism** (the layers
`(N₀/P₀) ⊗ C` of `cubic:different-twists` depend only on the type of `N₀/P₀`). If `f` induces an
isomorphism `N₀/P₀ ≅ N_U/P_U`, every nonzero (`F`-)simple subquotient `Y/P_Y` of `M ⊗ C` between
`P₀ ⊗ C` and `N₀ ⊗ C` is isomorphic to a nonzero simple subquotient of `U ⊗ C` between
`P_U ⊗ C` and `N_U ⊗ C`. -/
theorem tsub_transfer [FiniteDimensional K C] {AM : G → M →ₗ[K] M} {AU : G → U →ₗ[K] U}
    {AC : G → C →ₗ[K] C} {N₀ P₀ : Submodule K M} {NU PU : Submodule K U}
    (hiso : SQIso AM N₀ P₀ AU NU PU) (hPU : Inv AU PU) (hPUN : PU ≤ NU)
    {Y PY : Submodule F (M ⊗[K] C)} (hs : SQ (resA (F := F) (tfam AM AC)) Y PY) (hne : Y ≠ PY)
    (hP : (tsub C P₀).restrictScalars F ≤ PY) (hN : Y ≤ (tsub C N₀).restrictScalars F) :
    ∃ Y' PY' : Submodule F (U ⊗[K] C), SQ (resA (F := F) (tfam AU AC)) Y' PY' ∧ Y' ≠ PY' ∧
      (tsub C PU).restrictScalars F ≤ PY' ∧ Y' ≤ (tsub C NU).restrictScalars F ∧
      SQIso (resA (F := F) (tfam AM AC)) Y PY (resA (F := F) (tfam AU AC)) Y' PY' := by
  obtain ⟨f, hfN, hfP, -, hfe⟩ := hiso
  set Fm : M ⊗[K] C →ₗ[F] U ⊗[K] C := (LinearMap.rTensor C f).restrictScalars F with hFm
  set L : Submodule F (U ⊗[K] C) := (tsub C PU).restrictScalars F with hL
  have hLinv : Inv (resA (F := F) (tfam AU AC)) L := fun g x hx => inv_tsub (B := AC) hPU g x hx
  have key1 : ∀ t ∈ tsub C N₀, LinearMap.rTensor C f t ∈ tsub C NU := fun _ ht =>
    tsub_induction (q := fun t => LinearMap.rTensor C f t ∈ tsub C NU) (by simp) (fun x hx c => by
      rw [LinearMap.rTensor_tmul]; exact tmul_mem_tsub (hfN x hx) c)
      (fun s t hs ht => by rw [map_add]; exact Submodule.add_mem _ hs ht) ht
  have key2 : ∀ g, ∀ t ∈ tsub C N₀, LinearMap.rTensor C f (tfam AM AC g t) -
      tfam AU AC g (LinearMap.rTensor C f t) ∈ tsub C PU := fun g _ ht =>
    tsub_induction (q := fun t => LinearMap.rTensor C f (tfam AM AC g t) -
      tfam AU AC g (LinearMap.rTensor C f t) ∈ tsub C PU) (by simp) (fun x hx c => by
      rw [tfam_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, tfam_tmul,
        ← TensorProduct.sub_tmul]
      exact tmul_mem_tsub (hfe g x hx) _)
      (fun s t hs ht => by
        simp only [map_add]
        rw [add_sub_add_comm]
        exact Submodule.add_mem _ hs ht) ht
  have he : ∀ g, ∀ y ∈ Y, Fm (resA (F := F) (tfam AM AC) g y) -
      resA (F := F) (tfam AU AC) g (Fm y) ∈ L := fun g y hy => key2 g y (hN hy)
  have hiso' : SQIso (resA (F := F) (tfam AM AC)) Y PY (resA (F := F) (tfam AU AC))
      (Y.map Fm ⊔ L) (PY.map Fm ⊔ L) := by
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
  have hYinv := inv_map_sup Fm hs.invN hLinv he
  have hPYinv := inv_map_sup Fm hs.invP hLinv fun g y hy => he g y (hs.le hy)
  have hs' := hs.of_sqIso hiso' (sup_le_sup_right (Submodule.map_mono hs.le) _) hYinv hPYinv
  refine ⟨_, _, hs', ne_of_sqIso hs hne hiso', le_sup_right, sup_le ?_ ?_, hiso'⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact key1 y (hN hy)
  · exact fun x hx => tsub_mono hPUN hx

end Transfer

section Isotypic

variable {F K G V : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module K V]
  [Module F V] [IsScalarTower F K V] {A : G → V →ₗ[K] V}

/-- **The isotypic step with a prescribed constituent.** Inside a `K`-simple subquotient
`N'/P'`, every nonzero `F`-simple subquotient `N/P` (with `P' ≤ P`, `N ≤ N'`) is isomorphic to
`Y/P'`, for any given `F`-simple `Y/P'` with `P' < Y ≤ N'` (the proof of
`W8Cubic.sq_isotypic`, with `Y` given). -/
theorem sq_isotypic_of [Fintype K] [FiniteDimensional F V] {N' P' : Submodule K V}
    (hs' : SQ A N' P') {Y : Submodule F V} (hLY : P'.restrictScalars F < Y)
    (hYN : Y ≤ N'.restrictScalars F) (hsY : SQ (resA (F := F) A) Y (P'.restrictScalars F))
    {N P : Submodule F V} (hs : SQ (resA (F := F) A) N P) (hne : N ≠ P)
    (hP : P'.restrictScalars F ≤ P) (hN : N ≤ N'.restrictScalars F) :
    SQIso (resA (F := F) A) N P (resA (F := F) A) Y (P'.restrictScalars F) := by
  classical
  set L := P'.restrictScalars F
  have hLinv : Inv (resA (F := F) A) L := inv_res hs'.invP
  -- the `K`-span of `Y` is `N'`
  have hspan : Submodule.span K (Y : Set V) = N' := by
    have hle : Submodule.span K (Y : Set V) ≤ N' := Submodule.span_le.2 hYN
    have hP'le : P' ≤ Submodule.span K (Y : Set V) := fun x hx =>
      Submodule.subset_span (hLY.le hx)
    rcases hs'.simple _ hP'le hle (inv_span hsY.invN) with h | h
    · exfalso
      obtain ⟨y, hy, hyL⟩ := IsConcreteLE.exists_of_lt hLY
      exact hyL (show y ∈ P' from h ▸ Submodule.subset_span hy)
    · exact h
  -- the multiples `λ Y ⊔ L`
  let W : K → Submodule F V := fun c => Y.map (smulF c) ⊔ L
  have hW : ∀ c, Inv (resA (F := F) A) (W c) := fun c => (inv_smulF hsY.invN c).sup hLinv
  have hNle : N ≤ L ⊔ ⨆ c ∈ (Finset.univ : Finset K), W c := by
    refine hN.trans ?_
    rw [← hspan]
    refine (span_le_iSup Y).trans (le_sup_of_le_right (iSup₂_mono fun c _ => le_sup_left))
  obtain ⟨c, -, N₁, P₁, hLP₁, hN₁W, hs₁, hne₁, hiso₁⟩ :=
    sq_of_iSup W hW hLinv Finset.univ (fun c _ => le_sup_right) _ _ hs hne hP hNle
  have hc : c ≠ 0 := by
    rintro rfl
    have hW0 : W 0 = L := by
      refine le_antisymm (sup_le ?_ le_rfl) le_sup_right
      rintro _ ⟨y, -, rfl⟩
      simp
    exact hne₁ (le_antisymm (hN₁W.trans (hW0.trans_le hLP₁)) hs₁.le)
  -- `W c = λ Y`, and multiplication by `λ` is an isomorphism `Y/L ≅ W c/L`
  have hLc : L ≤ Y.map (smulF c) := by
    intro x hx
    refine ⟨c⁻¹ • x, hLY.le (show c⁻¹ • x ∈ P' from P'.smul_mem _ hx), ?_⟩
    simp [smul_smul, mul_inv_cancel₀ hc]
  have hWc : W c = Y.map (smulF c) := sup_eq_left.2 hLc
  have hisoc : SQIso (resA (F := F) A) Y L (resA (F := F) A) (W c) L := by
    refine ⟨smulF c, fun x hx => le_sup_left (α := Submodule F V) ⟨x, hx, rfl⟩,
      fun x _ => ⟨fun h => ?_, fun h => ?_⟩, fun y hy => ?_, fun g x _ => ?_⟩
    · show x ∈ P'
      have : c⁻¹ • (c • x) ∈ P' := P'.smul_mem _ h
      simpa [smul_smul, inv_mul_cancel₀ hc] using this
    · exact P'.smul_mem c h
    · rw [hWc] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, by simp⟩
    · rw [smulF_apply, resA_apply, resA_apply, smulF_apply, map_smul, sub_self]
      exact L.zero_mem
  have hsc : SQ (resA (F := F) A) (W c) L :=
    hsY.of_sqIso hisoc le_sup_right (hW c) hLinv
  -- `N₁/P₁ = W c / L`
  have hP₁ : P₁ = L := by
    rcases hsc.simple P₁ hLP₁ (hs₁.le.trans hN₁W) hs₁.invP with h | h
    · exact h
    · exact absurd (le_antisymm (hN₁W.trans h.ge) hs₁.le) hne₁
  subst hP₁
  have hN₁ : N₁ = W c := by
    rcases hsc.simple N₁ hs₁.le hN₁W hs₁.invN with h | h
    · exact absurd h hne₁
    · exact h
  subst hN₁
  exact sqIso_trans hs₁.le hiso₁ (sqIso_symm hsY hsc hisoc)

/-- **The `F`-constituents of a `K`-simple subquotient are pairwise isomorphic** (`K ⊇ F` finite;
`cubic:field-descent`: the restriction of scalars of a simple module is isotypic). -/
theorem sq_isotypic_uniq [Fintype K] [FiniteDimensional F V] {N' P' : Submodule K V}
    (hs' : SQ A N' P') {N₁ P₁ N₂ P₂ : Submodule F V} (hs₁ : SQ (resA (F := F) A) N₁ P₁)
    (hne₁ : N₁ ≠ P₁) (hP₁ : P'.restrictScalars F ≤ P₁) (hN₁ : N₁ ≤ N'.restrictScalars F)
    (hs₂ : SQ (resA (F := F) A) N₂ P₂) (hne₂ : N₂ ≠ P₂) (hP₂ : P'.restrictScalars F ≤ P₂)
    (hN₂ : N₂ ≤ N'.restrictScalars F) :
    SQIso (resA (F := F) A) N₁ P₁ (resA (F := F) A) N₂ P₂ := by
  have hLN : P'.restrictScalars F < N'.restrictScalars F := by
    refine lt_of_le_of_ne (Submodule.restrictScalars_mono F hs'.le) fun he => hne₁ ?_
    exact le_antisymm (hN₁.trans (he ▸ hP₁)) hs₁.le
  obtain ⟨Y, hLY, hYN, hsY⟩ := exists_sq_above (inv_res hs'.invP) (inv_res hs'.invN) hLN
  have i1 := sq_isotypic_of hs' hLY hYN hsY hs₁ hne₁ hP₁ hN₁
  have i2 := sq_isotypic_of hs' hLY hYN hsY hs₂ hne₂ hP₂ hN₂
  exact sqIso_trans hLY.le i1 (sqIso_symm hs₂ hsY i2)

end Isotypic

end GroupIso.W10Ax

