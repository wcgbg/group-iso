import GroupIso.ThreeTensor.Alg3.W10Ax.BaseChange
import Mathlib.RingTheory.Flat.Basic

/-!
# Actual submodules with one type outside degree two: the descent, in abstract form

The heart of `GroupIso.W10Ax.cubic_witness_two_one` (`cubic:detection`, partition `2 + 1`;
`cubic:socle-witness`, `cubic:detection`, `cubic:field-descent`), for abstract data. Let `K ⊇ F_p` be a finite
field, `S` a `K`-space with `f` families `A_s` of `K`-linear maps (the twisted squares of the
repeated factor), `B` a simple `F_p`-representation (the third position), and `T` an
`F_p`-representation with an equivariant `F_p`-linear isomorphism
`Ψ : T ≅ (⊕_s S) ⊗_K (K ⊗_{F_p} B)` (the decomposition of the prime-field module over the defining
field of the repeated factor, `cubic:field-descent`).

`witness_core`: if every simple subquotient `N₀/P₀` of a component `S` that is not "low" is
absolutely irreducible and lies in an actual submodule `M'` with no other type outside the low
ones (`h_ax`, the square submodules of `cubic:different-twists`), and if the prime-field
constituents of the layers `(N₀/P₀) ⊗ C` (`C ≤ K ⊗ B` invariant) of a low `N₀/P₀` have the
property `Deg` (`h_low`, `cubic:different-twists`), then every simple subquotient `N/P` of `T`
without `Deg` lies in an actual submodule `Q ≤ T` all of whose simple subquotients have `Deg` or
are isomorphic to `N/P`.

Proof. `K ⊗ B` is a sum of simple invariant subspaces `C` (`bfam_sum_simple`), so `N/P` is
isomorphic to a simple subquotient of one `S ⊗_K C` (`sq_of_iSup`, `sq_comap_inj`), lying in a
layer `(N₀/P₀) ⊗ C` (`layer`). The layer is not low (`h_low`). Take `Q = Ψ⁻¹(M' ⊗ C)`. The layer
`(N₀ ⊗ C)/(P₀ ⊗ C)` is `K`-simple (`tsub_sq`: `N₀/P₀` absolutely irreducible, `C` simple), so its
prime-field constituents are pairwise isomorphic (`sq_isotypic_uniq`); the layers of `M' ⊗ C`
are low or isomorphic to it (`layer`, `tsub_transfer`).
-/

namespace GroupIso.W10Ax

open GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.Classical
open scoped TensorProduct

section Core

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]
  {G : Type} {f : ℕ} {S : Type} [AddCommGroup S] [Module K S] [Module (ZMod p) S]
  [IsScalarTower (ZMod p) K S] [FiniteDimensional K S]
  {B : Type} [AddCommGroup B] [Module (ZMod p) B]

/-- The componentwise family on `Fin f → S`. -/
noncomputable def piFam (AS : Fin f → G → S →ₗ[K] S) : G → (Fin f → S) →ₗ[K] (Fin f → S) :=
  fun g => LinearMap.pi fun s => AS s g ∘ₗ LinearMap.proj s

omit [Fintype K] [FiniteDimensional K S] in
theorem piFam_single (AS : Fin f → G → S →ₗ[K] S) (g : G) (s : Fin f) (x : S) :
    piFam AS g (Pi.single s x) = Pi.single s (AS s g x) := by
  funext t
  by_cases h : t = s
  · subst h
    simp [piFam]
  · simp [piFam, h]

variable (K f S B) in
/-- The inclusion `S ⊗_K C → (⊕_s S) ⊗_K (K ⊗ B)` of the component `s`. -/
noncomputable def iotaSC (s : Fin f) (C : Submodule K (K ⊗[ZMod p] B)) :
    S ⊗[K] C →ₗ[K] (Fin f → S) ⊗[K] (K ⊗[ZMod p] B) :=
  TensorProduct.map (LinearMap.single K (fun _ : Fin f => S) s) C.subtype

omit [Fintype K] [Module (ZMod p) S] [IsScalarTower (ZMod p) K S] in
theorem iotaSC_injective (s : Fin f) (C : Submodule K (K ⊗[ZMod p] B)) :
    Function.Injective (iotaSC K f S B s C) :=
  TensorProduct.map_injective_of_flat_flat _ _
    (fun x y h => by simpa using congr_fun h s) C.injective_subtype

omit [Fintype K] [Module (ZMod p) S] [IsScalarTower (ZMod p) K S] [FiniteDimensional K S] in
theorem iotaSC_equivariant (AS : Fin f → G → S →ₗ[K] S) (AB : G → B →ₗ[ZMod p] B) (s : Fin f)
    {C : Submodule K (K ⊗[ZMod p] B)} (hC : Inv (bfam K AB) C) (g : G) (z : S ⊗[K] C) :
    iotaSC K f S B s C (tfam (AS s) (cfam AB hC) g z) =
      tfam (piFam AS) (bfam K AB) g (iotaSC K f S B s C z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x c =>
    simp only [iotaSC, tfam_tmul, TensorProduct.map_tmul, LinearMap.coe_single,
      Submodule.coe_subtype, cfam_apply]
    rw [piFam_single]
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- **Actual submodules with one type outside `Deg`, abstract form** (`cubic:socle-witness`, `cubic:detection`, `cubic:field-descent`). See the module docstring. -/
theorem witness_core [FiniteDimensional (ZMod p) B] [Nontrivial B] {T : Type} [AddCommGroup T]
    [Module (ZMod p) T] (AS : Fin f → G → S →ₗ[K] S) (AB : G → B →ₗ[ZMod p] B)
    (hB : ∀ U : Submodule (ZMod p) B, (∀ g, ∀ x ∈ U, AB g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hsplit : ∀ s g, ∃ g₁ g₂, AS s g₁ = AS s g ∧ AB g₁ = 1 ∧ AS s g₂ = 1 ∧ AB g₂ = AB g)
    (ρT : G → T →ₗ[ZMod p] T)
    (Ψ : T ≃ₗ[ZMod p] (Fin f → S) ⊗[K] (K ⊗[ZMod p] B))
    (hΨ : ∀ g t, Ψ (ρT g t) = tfam (piFam AS) (bfam K AB) g (Ψ t))
    (Deg : Submodule (ZMod p) T → Submodule (ZMod p) T → Prop)
    (Low : Fin f → Submodule K S → Submodule K S → Prop)
    (h_ax : ∀ s (N₀ P₀ : Submodule K S), SQ (AS s) N₀ P₀ → N₀ ≠ P₀ → ¬Low s N₀ P₀ →
      (∀ φ : Module.End K S, (∀ x ∈ N₀, φ x ∈ N₀) → (∀ x ∈ P₀, φ x ∈ P₀) →
        ∃ a ∈ Submodule.span K (Set.range (AS s)), ∀ x ∈ N₀, a x - φ x ∈ P₀) ∧
      ∃ M' : Submodule K S, Inv (AS s) M' ∧
        (∃ N' P', N' ≤ M' ∧ SQ (AS s) N' P' ∧ N' ≠ P' ∧ SQIso (AS s) N' P' (AS s) N₀ P₀) ∧
        ∀ N' P', N' ≤ M' → SQ (AS s) N' P' → N' ≠ P' →
          Low s N' P' ∨ SQIso (AS s) N' P' (AS s) N₀ P₀)
    (h_low : ∀ s (C : Submodule K (K ⊗[ZMod p] B)) (hC : Inv (bfam K AB) C)
      (N₀ P₀ : Submodule K S), SQ (AS s) N₀ P₀ → N₀ ≠ P₀ → Low s N₀ P₀ →
      ∀ Y PY : Submodule (ZMod p) (S ⊗[K] C),
        SQ (resA (F := ZMod p) (tfam (AS s) (cfam AB hC))) Y PY → Y ≠ PY →
        (tsub C P₀).restrictScalars (ZMod p) ≤ PY → Y ≤ (tsub C N₀).restrictScalars (ZMod p) →
        ∀ N₃ P₃ : Submodule (ZMod p) T, SQ ρT N₃ P₃ →
          SQIso ρT N₃ P₃ (resA (F := ZMod p) (tfam (AS s) (cfam AB hC))) Y PY → Deg N₃ P₃)
    (N P : Submodule (ZMod p) T) (hs : SQ ρT N P) (hne : N ≠ P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule (ZMod p) T, Inv ρT Q ∧
      (∃ N' P', N' ≤ Q ∧ SQ ρT N' P' ∧ N' ≠ P' ∧ SQIso ρT N' P' ρT N P) ∧
      ∀ N' P', N' ≤ Q → SQ ρT N' P' → N' ≠ P' → Deg N' P' ∨ SQIso ρT N' P' ρT N P := by
  classical
  have : Finite K := inferInstance
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  have : Finite S := Module.finite_of_finite K
  set AW := tfam (piFam AS) (bfam K AB) with hAW
  -- the components `S ⊗ C`
  obtain ⟨sC, hsC, hsup⟩ := bfam_sum_simple (K := K) hB
  let idx : Finset (Fin f × Submodule K (K ⊗[ZMod p] B)) := Finset.univ ×ˢ sC
  let Wsub : Fin f × Submodule K (K ⊗[ZMod p] B) →
      Submodule (ZMod p) ((Fin f → S) ⊗[K] (K ⊗[ZMod p] B)) := fun sc =>
    (LinearMap.range (iotaSC K f S B sc.1 sc.2)).restrictScalars (ZMod p)
  -- step 1: transport `N/P` to `W`
  have hiso₁ := sqIso_of_equiv (A := ρT) (B := resA (F := ZMod p) AW) Ψ hΨ N P
  have hs₁ := hs.of_sqIso hiso₁ (Submodule.map_mono hs.le) (inv_map_equiv Ψ hΨ hs.invN)
    (inv_map_equiv Ψ hΨ hs.invP)
  have hne₁ := ne_of_sqIso hs hne hiso₁
  -- step 2: into one component
  have hbot : Inv (resA (F := ZMod p) AW) (⊥ : Submodule (ZMod p) _) := by
    intro g x hx
    rw [(Submodule.mem_bot _).1 hx, map_zero]
    exact Submodule.zero_mem _
  have hWinv : ∀ sc : Fin f × Submodule K (K ⊗[ZMod p] B), sc ∈ idx →
      Inv (resA (F := ZMod p) AW) (Wsub sc) := by
    rintro ⟨s, C⟩ hsc g _ ⟨z, rfl⟩
    have hC := (hsC C (Finset.mem_product.1 hsc).2).1
    exact ⟨tfam (AS s) (cfam AB hC) g z, iotaSC_equivariant AS AB s hC g z⟩
  -- an invariant family on all indices (`⊥` outside `idx`)
  let Wsub' : Fin f × Submodule K (K ⊗[ZMod p] B) →
      Submodule (ZMod p) ((Fin f → S) ⊗[K] (K ⊗[ZMod p] B)) := fun sc =>
    if sc ∈ idx then Wsub sc else ⊥
  have hW'inv : ∀ sc, Inv (resA (F := ZMod p) AW) (Wsub' sc) := by
    intro sc
    by_cases h : sc ∈ idx
    · simpa [Wsub', h] using hWinv sc h
    · simpa [Wsub', h] using hbot
  have hcover : N.map Ψ.toLinearMap ≤ ⊥ ⊔ ⨆ sc ∈ idx, Wsub' sc := by
    intro x hx
    clear hx
    refine Submodule.mem_sup_right ?_
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      have hw : w ∈ ⨆ C ∈ sC, C := hsup ▸ Submodule.mem_top
      induction hw using Submodule.iSup_induction' with
      | mem C w hw =>
        induction hw using Submodule.iSup_induction' with
        | mem hC w hw =>
          rw [show v = ∑ s, Pi.single s (v s) from (Finset.univ_sum_single v).symm,
            TensorProduct.sum_tmul]
          refine Submodule.sum_mem _ fun s _ => ?_
          have hmem : (s, C) ∈ idx := Finset.mem_product.2 ⟨Finset.mem_univ _, hC⟩
          refine Submodule.mem_iSup_of_mem (s, C) (Submodule.mem_iSup_of_mem hmem ?_)
          simp only [Wsub', hmem, ↓reduceIte]
          exact ⟨v s ⊗ₜ ⟨w, hw⟩, by simp [iotaSC]⟩
        | zero => simp
        | add w w' _ _ h h' => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ h h'
      | zero => simp
      | add w w' _ _ h h' => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ h h'
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  obtain ⟨⟨s, C⟩, hsc, N₁, P₁, -, hN₁W, hs₁', hne₁', hiso₁'⟩ :=
    sq_of_iSup Wsub' hW'inv hbot idx (fun _ _ => bot_le) _ _ hs₁ hne₁ bot_le hcover
  obtain ⟨hCinv, hC0, hCmin⟩ := hsC C (Finset.mem_product.1 hsc).2
  simp only [Wsub', hsc, ↓reduceIte] at hN₁W
  have : FiniteDimensional K C := inferInstance
  have hCnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.2 hC0
  have : Finite (S ⊗[K] C) := Module.finite_of_finite K
  have : FiniteDimensional (ZMod p) (S ⊗[K] C) := Module.Finite.of_finite
  set AC := cfam AB hCinv with hAC
  set ASC := tfam (AS s) AC with hASC
  set ιF : S ⊗[K] C →ₗ[ZMod p] (Fin f → S) ⊗[K] (K ⊗[ZMod p] B) :=
    (iotaSC K f S B s C).restrictScalars (ZMod p) with hιF
  have hιFinj : Function.Injective ιF := iotaSC_injective s C
  have hιFe : ∀ g z, ιF (resA (F := ZMod p) ASC g z) = resA (F := ZMod p) AW g (ιF z) :=
    fun g z => iotaSC_equivariant AS AB s hCinv g z
  obtain ⟨hs₂, hiso₂⟩ := sq_comap_inj ιF hιFinj hιFe hs₁' hN₁W
  have hne₂ : N₁.comap ιF ≠ P₁.comap ιF := by
    intro h
    exact hne₁' (le_antisymm (fun y hy => by
      obtain ⟨z, rfl⟩ := hN₁W hy
      exact (h ▸ hy : z ∈ P₁.comap ιF)) hs₁'.le)
  -- the composite isomorphism `N/P ≅ N₁'/P₁'` (in `S ⊗ C`)
  have hisoNP : SQIso ρT N P (resA (F := ZMod p) ASC) (N₁.comap ιF) (P₁.comap ιF) :=
    sqIso_trans (Submodule.map_mono hs.le) hiso₁
      (sqIso_trans hs₁'.le hiso₁' (sqIso_symm hs₂ hs₁' hiso₂))
  -- the embedding `ιT : S ⊗ C → T`
  set ιT : S ⊗[K] C →ₗ[ZMod p] T := Ψ.symm.toLinearMap ∘ₗ ιF with hιT
  have hιTinj : Function.Injective ιT := Ψ.symm.injective.comp hιFinj
  have hιTe : ∀ g z, ιT (resA (F := ZMod p) ASC g z) = ρT g (ιT z) := by
    intro g z
    apply Ψ.injective
    simp only [hιT, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      hΨ]
    exact hιFe g z
  -- the `tsub` map
  let ι : Submodule K S → Submodule (ZMod p) (S ⊗[K] C) := fun X =>
    (tsub C X).restrictScalars (ZMod p)
  have hιmono : Monotone ι := fun X Y h => tsub_mono h
  have hιinv : ∀ X, Inv (AS s) X → Inv (resA (F := ZMod p) ASC) (ι X) :=
    fun X hX g x hx => inv_tsub (B := AC) hX g x hx
  have hιbot : ι ⊥ = ⊥ := by
    simp only [ι, tsub_bot, Submodule.restrictScalars_bot]
  have hιtop : ι ⊤ = ⊤ := by
    simp only [ι, tsub_top, Submodule.restrictScalars_top]
  have hbotS : Inv (AS s) (⊥ : Submodule K S) := by
    intro g x hx
    rw [(Submodule.mem_bot K).1 hx, map_zero]
    exact Submodule.zero_mem _
  have htopS : Inv (AS s) (⊤ : Submodule K S) := fun _ _ _ => Submodule.mem_top
  -- step 3: the layer of `N/P`
  obtain ⟨N₀, P₀, hs₀, hne₀, -, -, N₂, P₂, hs₂', hne₂', hP₂, hN₂, hiso₃⟩ :=
    layer ι hιmono hιinv ⊤ ⊥ htopS hbotS bot_le _ _ hs₂ hne₂ (hιbot ▸ bot_le)
      (hιtop ▸ le_top)
  have hisoN₂ : SQIso ρT N P (resA (F := ZMod p) ASC) N₂ P₂ :=
    sqIso_trans hs₂.le hisoNP hiso₃
  -- step 4: the layer is not low
  by_cases hlow : Low s N₀ P₀
  · exact absurd (h_low s C hCinv N₀ P₀ hs₀ hne₀ hlow N₂ P₂ hs₂' hne₂' hP₂ hN₂ N P hs
      hisoN₂) hnd
  obtain ⟨habs, M', hM', ⟨NX, PX, hNXM, hsX, hneX, hisoX⟩, hone⟩ :=
    h_ax s N₀ P₀ hs₀ hne₀ hlow
  -- step 5: the layer `(N₀ ⊗ C)/(P₀ ⊗ C)` is `K`-simple
  have hsplitC : ∀ g, ∃ g₁ g₂, AS s g₁ = AS s g ∧ AC g₁ = 1 ∧ AS s g₂ = 1 ∧ AC g₂ = AC g := by
    intro g
    obtain ⟨g₁, g₂, h1, h2, h3, h4⟩ := hsplit s g
    refine ⟨g₁, g₂, h1, ?_, h3, ?_⟩
    · ext x
      simp [hAC, cfam_apply, bfam, h2]
    · ext x
      simp [hAC, cfam_apply, bfam, h4]
  have hYs : SQ ASC (tsub C N₀) (tsub C P₀) :=
    tsub_sq hsplitC hs₀ habs (cfam_simple AB hCinv hCmin)
  -- the constituents of the layers isomorphic to `N₀/P₀`
  have hX : ∀ N₄ P₄ : Submodule K S, SQIso (AS s) N₄ P₄ (AS s) N₀ P₀ →
      ∀ Y PY : Submodule (ZMod p) (S ⊗[K] C), SQ (resA (F := ZMod p) ASC) Y PY → Y ≠ PY →
        ι P₄ ≤ PY → Y ≤ ι N₄ → SQIso (resA (F := ZMod p) ASC) Y PY (resA (F := ZMod p) ASC)
          N₂ P₂ := by
    intro N₄ P₄ hiso Y PY hsY hneY hPY hYN
    obtain ⟨Y', PY', hsY', hneY', hPY', hY'N, hisoY⟩ :=
      tsub_transfer (F := ZMod p) hiso hs₀.invP hs₀.le hsY hneY hPY hYN
    exact sqIso_trans hsY'.le hisoY (sq_isotypic_uniq hYs hsY' hneY' hPY' hY'N hs₂' hne₂' hP₂ hN₂)
  -- step 6: the actual submodule
  set QK : Submodule (ZMod p) (S ⊗[K] C) := ι M' with hQK
  refine ⟨QK.map ιT, inv_map ιT hιTe (hιinv M' hM'), ?_, ?_⟩
  · -- the occurrence
    have hPXlt : ι PX < ι NX := tsub_lt (lt_of_le_of_ne hsX.le (Ne.symm hneX))
    obtain ⟨Z, hPZ, hZN, hsZ⟩ := exists_sq_above (hιinv PX hsX.invP) (hιinv NX hsX.invN) hPXlt
    have hneZ : Z ≠ ι PX := (ne_of_gt hPZ)
    have hisoZ := hX NX PX hisoX Z (ι PX) hsZ hneZ le_rfl hZN
    obtain ⟨hsZT, hisoZT⟩ := sq_map_inj ιT hιTinj hιTe hsZ
    refine ⟨Z.map ιT, (ι PX).map ιT, Submodule.map_mono (hZN.trans (hιmono hNXM)), hsZT,
      ne_of_sqIso hsZ hneZ hisoZT, ?_⟩
    exact sqIso_trans hsZ.le (sqIso_symm hsZ hsZT hisoZT)
      (sqIso_trans hs₂'.le hisoZ (sqIso_symm hs hs₂' hisoN₂))
  · -- every simple subquotient of `Q`
    intro N' P' hN'Q hs' hne'
    have hN'r : N' ≤ LinearMap.range ιT := fun y hy => by
      obtain ⟨z, -, rfl⟩ := hN'Q hy
      exact ⟨z, rfl⟩
    obtain ⟨hs₄, hiso₄⟩ := sq_comap_inj ιT hιTinj hιTe hs' hN'r
    have hne₄ : N'.comap ιT ≠ P'.comap ιT := by
      intro h
      exact hne' (le_antisymm (fun y hy => by
        obtain ⟨z, rfl⟩ := hN'r hy
        exact (h ▸ hy : z ∈ P'.comap ιT)) hs'.le)
    have hN₄Q : N'.comap ιT ≤ ι M' := by
      intro z hz
      obtain ⟨z', hz', he⟩ := hN'Q hz
      rw [← hιTinj he]
      exact hz'
    obtain ⟨N₄, P₄, hs₅, hne₅, -, hN₄M, N₅, P₅, hs₅', hne₅', hP₅, hN₅, hiso₅⟩ :=
      layer ι hιmono hιinv M' ⊥ hM' hbotS bot_le _ _ hs₄ hne₄ (hιbot ▸ bot_le) hN₄Q
    have hisoN' : SQIso ρT N' P' (resA (F := ZMod p) ASC) N₅ P₅ :=
      sqIso_trans hs₄.le (sqIso_symm hs₄ hs' hiso₄) hiso₅
    rcases hone N₄ P₄ hN₄M hs₅ hne₅ with hl | hiso
    · exact Or.inl (h_low s C hCinv N₄ P₄ hs₅ hne₅ hl N₅ P₅ hs₅' hne₅' hP₅ hN₅ N' P' hs'
        hisoN')
    · right
      have h6 := hX N₄ P₄ hiso N₅ P₅ hs₅' hne₅' hP₅ hN₅
      exact sqIso_trans hs₅'.le hisoN' (sqIso_trans hs₂'.le h6 (sqIso_symm hs hs₂' hisoN₂))

end Core

end GroupIso.W10Ax
