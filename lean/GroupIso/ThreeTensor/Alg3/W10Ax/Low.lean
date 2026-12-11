import GroupIso.ThreeTensor.Alg3.W10Ax.Core

/-!
# The low layers: prime-field constituents of degree at most two

Steps of `GroupIso.W10Ax.cubic_witness_two_one` (`cubic:detection`, partition `2 + 1`, `cubic:different-twists`: "a Frobenius-natural type times the occurrence still has a two-position
presentation, and a trivial type leaves one position"). A layer `(N_U/P_U) ⊗ C` of a subquotient
of the trivial line or of a twisted natural module `U` of the repeated factor, with `C` an
invariant subspace of `K ⊗_{F_p} B`, embeds in `U ⊗_K (K ⊗ B) = U ⊗_{F_p} B`.

* `cbEquiv`: `M ⊗_K (K ⊗_{F_p} B) ≅ M ⊗_{F_p} B` (`TensorProduct.AlgebraTensorModule.cancelBaseChange`),
  equivariant (`cbEquiv_equivariant`).
* `low_to_tensor`: a simple subquotient of `U ⊗_K C` is isomorphic to one of `U ⊗_{F_p} B`.
* `trivial_tensor`: if the group acts trivially on `U`, a simple subquotient of `U ⊗_{F_p} B` is
  isomorphic to one of `B` (a sum of copies of `B`).
-/

namespace GroupIso.W10Ax

open GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.Classical
open scoped TensorProduct

section CB

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] {G : Type}
  {M B : Type} [AddCommGroup M] [Module K M] [Module (ZMod p) M] [IsScalarTower (ZMod p) K M]
  [AddCommGroup B] [Module (ZMod p) B]

variable (K M B) in
/-- `M ⊗_K (K ⊗_{F_p} B) ≅ M ⊗_{F_p} B`, as an `F_p`-linear equivalence. -/
noncomputable def cbEquiv : M ⊗[K] (K ⊗[ZMod p] B) ≃ₗ[ZMod p] M ⊗[ZMod p] B :=
  let e := (TensorProduct.AlgebraTensorModule.cancelBaseChange (ZMod p) K K M B).toAddEquiv
  e.toLinearEquiv fun r x => addHom_zmod_smul e.toAddMonoidHom r x

@[simp] theorem cbEquiv_tmul (m : M) (c : K) (b : B) :
    cbEquiv K M B (m ⊗ₜ (c ⊗ₜ[ZMod p] b)) = (c • m) ⊗ₜ b := rfl

theorem cbEquiv_equivariant (AM : G → M →ₗ[K] M) (AB : G → B →ₗ[ZMod p] B) (g : G)
    (z : M ⊗[K] (K ⊗[ZMod p] B)) :
    cbEquiv K M B (tfam AM (bfam K AB) g z) =
      TensorProduct.map ((AM g).restrictScalars (ZMod p)) (AB g) (cbEquiv K M B z) := by
  induction z using TensorProduct.inductionOn with
  | tmul m w =>
    induction w using TensorProduct.inductionOn with
    | tmul c b =>
      rw [tfam_tmul, bfam_tmul, cbEquiv_tmul, cbEquiv_tmul, TensorProduct.map_tmul,
        LinearMap.restrictScalars_apply, map_smul]
    | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- **A layer embeds in `U ⊗_{F_p} B`.** For an invariant `C ≤ K ⊗_{F_p} B`, a nonzero simple
subquotient of `U ⊗_K C` (over `F_p`) is isomorphic to one of `U ⊗_{F_p} B`. -/
theorem low_to_tensor (AU : G → M →ₗ[K] M) (AB : G → B →ₗ[ZMod p] B)
    {C : Submodule K (K ⊗[ZMod p] B)} (hC : Inv (bfam K AB) C)
    {Y PY : Submodule (ZMod p) (M ⊗[K] C)} (hs : SQ (resA (F := ZMod p) (tfam AU (cfam AB hC))) Y PY)
    (hne : Y ≠ PY) :
    ∃ Y' PY' : Submodule (ZMod p) (M ⊗[ZMod p] B),
      SQ (fun g => TensorProduct.map ((AU g).restrictScalars (ZMod p)) (AB g)) Y' PY' ∧
      Y' ≠ PY' ∧ SQIso (resA (F := ZMod p) (tfam AU (cfam AB hC))) Y PY
        (fun g => TensorProduct.map ((AU g).restrictScalars (ZMod p)) (AB g)) Y' PY' := by
  set ι : M ⊗[K] C →ₗ[ZMod p] M ⊗[ZMod p] B :=
    (cbEquiv K M B).toLinearMap ∘ₗ (LinearMap.lTensor M C.subtype).restrictScalars (ZMod p)
    with hι
  have hinj : Function.Injective ι := (cbEquiv K M B).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ C.injective_subtype)
  have hιe : ∀ g z, ι (resA (F := ZMod p) (tfam AU (cfam AB hC)) g z) =
      TensorProduct.map ((AU g).restrictScalars (ZMod p)) (AB g) (ι z) := by
    intro g z
    simp only [hι, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.restrictScalars_apply,
      resA_apply]
    rw [← cbEquiv_equivariant]
    congr 1
    induction z using TensorProduct.inductionOn with
    | tmul m c => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  obtain ⟨hs', hiso⟩ := sq_map_inj ι hinj hιe hs
  exact ⟨_, _, hs', ne_of_sqIso hs hne hiso, hiso⟩

end CB

section Trivial

variable {p : ℕ} [Fact p.Prime] {G U B : Type} [AddCommGroup U] [Module (ZMod p) U]
  [FiniteDimensional (ZMod p) U] [AddCommGroup B] [Module (ZMod p) B]

/-- **A trivial factor leaves one position** (`cubic:different-twists`). If the group acts trivially on
`U`, a nonzero simple subquotient of `U ⊗_{F_p} B` is isomorphic to a nonzero simple
subquotient of `B`: `U ⊗ B` is the sum of the copies `u_l ⊗ B` of `B`. -/
theorem trivial_tensor (AU : G → U →ₗ[ZMod p] U) (hAU : ∀ g, AU g = 1)
    (AB : G → B →ₗ[ZMod p] B) {Y PY : Submodule (ZMod p) (U ⊗[ZMod p] B)}
    (hs : SQ (fun g => TensorProduct.map (AU g) (AB g)) Y PY) (hne : Y ≠ PY) :
    ∃ N' P' : Submodule (ZMod p) B, SQ AB N' P' ∧ N' ≠ P' ∧
      SQIso (fun g => TensorProduct.map (AU g) (AB g)) Y PY AB N' P' := by
  classical
  set A := fun g => TensorProduct.map (AU g) (AB g) with hA
  let b := Module.finBasis (ZMod p) U
  let ι : Fin (Module.finrank (ZMod p) U) → B →ₗ[ZMod p] U ⊗[ZMod p] B :=
    fun l => TensorProduct.mk (ZMod p) U B (b l)
  have hιe : ∀ l g y, ι l (AB g y) = A g (ι l y) := by
    intro l g y
    simp [ι, hA, hAU]
  have hW : ∀ l, Inv A (LinearMap.range (ι l)) := by
    rintro l g _ ⟨y, rfl⟩
    exact ⟨AB g y, hιe l g y⟩
  have hbot : Inv A (⊥ : Submodule (ZMod p) (U ⊗[ZMod p] B)) := by
    intro g x hx
    rw [(Submodule.mem_bot _).1 hx, map_zero]
    exact Submodule.zero_mem _
  have hle : Y ≤ ⊥ ⊔ ⨆ l ∈ (Finset.univ : Finset (Fin (Module.finrank (ZMod p) U))),
      LinearMap.range (ι l) := by
    intro t ht
    clear ht
    refine Submodule.mem_sup_right ?_
    induction t using TensorProduct.inductionOn with
    | tmul u y =>
      rw [← b.sum_repr u, TensorProduct.sum_tmul]
      refine Submodule.sum_mem _ fun l _ => ?_
      refine Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem (Finset.mem_univ _)
        ⟨b.repr u l • y, ?_⟩)
      simp [ι, TensorProduct.smul_tmul]
    | add s t hs ht => exact Submodule.add_mem _ hs ht
  obtain ⟨l, -, N₁, P₁, -, hN₁W, hs₁, hne₁, hiso₁⟩ :=
    sq_of_iSup (fun l => LinearMap.range (ι l)) hW hbot Finset.univ (fun _ _ => bot_le) Y PY hs
      hne bot_le hle
  have hinj : Function.Injective (ι l) := by
    intro y y' hyy
    have h1 := congrArg (fun t => TensorProduct.lid (ZMod p) B
      (LinearMap.rTensor B (b.coord l) t)) hyy
    simpa [ι] using h1
  obtain ⟨hs₀, hiso₀⟩ := sq_comap_inj (ι l) hinj (hιe l) hs₁ hN₁W
  have hne₀ : N₁.comap (ι l) ≠ P₁.comap (ι l) := by
    intro h
    apply hne₁
    refine le_antisymm (fun y hy => ?_) hs₁.le
    obtain ⟨x, rfl⟩ := hN₁W hy
    exact (h ▸ hy : x ∈ P₁.comap (ι l))
  exact ⟨_, _, hs₀, hne₀, sqIso_trans hs₁.le hiso₁ (sqIso_symm hs₀ hs₁ hiso₀)⟩

end Trivial

end GroupIso.W10Ax
