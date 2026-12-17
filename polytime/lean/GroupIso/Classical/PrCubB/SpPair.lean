import GroupIso.Classical.PrCubB.CohGlue
import GroupIso.Classical.PrCubB.SpFacts

/-!
# The symplectic pairing maps in degrees one and two

Helpers for `GroupIso.Classical.sp_pairing_coh_injective` and
`GroupIso.Classical.sp_pairing_h1_surj` (`tensor:sp-cubic-cohomology`), namespace
`GroupIso.Classical.P6bPrCubB`.

Let `G = Sp(J)`, `V = K^{2m}`, `T = V^{[a]} ⊗ V^{[b]} ⊗ V^{[c]}`. Each `B_i` has dimension at most
one (`finrank_invariants_le_one`), so `B_i ≤ K η_i` for one invariant tensor `η_i`; the positions
with `η_i ≠ 0` are the eligible ones, `F_i = κ_{i, η_i} : V^{[a_i]} → T` are the pairing insertions,
and `J(T)` is the image of the injective map `⊕_{eligible i} V^{[a_i]} → T` (`sp_setup`).

* `theta₁`, `theta₂`, `theta₃`: the maps `D_i` of `tensor:sp-cubic-cohomology` before the projection to
  `W^{[a_i]}`: project the other two positions with functionals `λ_p, λ_q` vanishing on `W`,
  normalized by `(λ_p ⊗ λ_q)(η_i) = 1` (`exists_norm_pair`). They are `Sp(W)`-equivariant,
  `θ_i F_i = 1`, and `θ_i F_j` takes values in `U^{[a_i]}` for `j ≠ i` (the coordinates of
  invariant tensors along `λ_p` are `Sp(W)`-fixed, hence in `U`). Composed with
  `V^{[a_i]} → V^{[a_i]}/U^{[a_i]}` this is `D_i κ_j = δ_{ij} pr_W`.
* `sp_coh_injective_aux`: with the stabilization maps injective, `glue_h1MapInj` and
  `glue_h2MapInj` give injectivity of `H^d(G, J(T)) → H^d(G, T)`, `d = 1, 2`.
* `sp_h1_surj_aux`: when two twists agree on `K`, the twisted form gives a nonzero invariant
  (`sp_inv_exists`), so every position counted by the dimension formula is eligible and
  `glue_h1MapSurj` applies.
-/

namespace GroupIso.Classical.P6bPrCubB

open Matrix Module GroupIso.Classical GroupIso.Cited
open scoped TensorProduct

section Theta

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

/-- `κ₂` as a linear equivalence. -/
noncomputable def kappa₂E : (V ⊗[k] V) ⊗[k] V ≃ₗ[k] V ⊗[k] (V ⊗[k] V) :=
  (TensorProduct.assoc k V V V).trans
    (TensorProduct.congr (LinearEquiv.refl k V) (TensorProduct.comm k V V))

@[simp] theorem kappa₂E_tmul (x z y : V) : kappa₂E ((x ⊗ₜ[k] z) ⊗ₜ[k] y) = x ⊗ₜ (y ⊗ₜ z) := by
  simp [kappa₂E]

@[simp] theorem kappa₂E_symm_tmul (x y z : V) :
    kappa₂E.symm (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = (x ⊗ₜ z) ⊗ₜ y := by
  rw [LinearEquiv.symm_apply_eq, kappa₂E_tmul]

@[simp] theorem kappa₂_tmul' (x z y : V) :
    kappa₂ (K := k) ((x ⊗ₜ[k] z) ⊗ₜ[k] y) = x ⊗ₜ (y ⊗ₜ z) := by
  simp [kappa₂]

@[simp] theorem kappa₃_tmul' (x y z : V) :
    kappa₃ (K := k) ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = x ⊗ₜ (y ⊗ₜ z) := by
  simp [kappa₃]

/-- The functional `x ⊗ y ↦ α(x) β(y)`. -/
noncomputable def pf (α β : Module.Dual k V) : Module.Dual k (V ⊗[k] V) :=
  α ∘ₗ tensorCoord β

@[simp] theorem pf_tmul (α β : Module.Dual k V) (x y : V) : pf α β (x ⊗ₜ y) = β y * α x := by
  simp [pf]

/-- `θ₁(x ⊗ y ⊗ z) = α(y) β(z) x`. -/
noncomputable def theta₁ (α β : Module.Dual k V) : V ⊗[k] (V ⊗[k] V) →ₗ[k] V :=
  tensorCoord (pf α β)

/-- `θ₂(x ⊗ y ⊗ z) = α(x) β(z) y`. -/
noncomputable def theta₂ (α β : Module.Dual k V) : V ⊗[k] (V ⊗[k] V) →ₗ[k] V :=
  tensorCoordL (pf α β) ∘ₗ kappa₂E.symm.toLinearMap

/-- `θ₃(x ⊗ y ⊗ z) = α(x) β(y) z`. -/
noncomputable def theta₃ (α β : Module.Dual k V) : V ⊗[k] (V ⊗[k] V) →ₗ[k] V :=
  tensorCoordL (pf α β) ∘ₗ (TensorProduct.assoc k V V V).symm.toLinearMap

variable (α β : Module.Dual k V)

@[simp] theorem theta₁_tmul (x y z : V) :
    theta₁ α β (x ⊗ₜ (y ⊗ₜ z)) = (β z * α y) • x := by
  simp [theta₁]

@[simp] theorem theta₂_tmul (x y z : V) :
    theta₂ α β (x ⊗ₜ (y ⊗ₜ z)) = (β z * α x) • y := by
  simp [theta₂]

@[simp] theorem theta₃_tmul (x y z : V) :
    theta₃ α β (x ⊗ₜ (y ⊗ₜ z)) = (β y * α x) • z := by
  simp [theta₃]

theorem theta₁_map (A₁ A₂ A₃ : V →ₗ[k] V) (h₂ : α ∘ₗ A₂ = α) (h₃ : β ∘ₗ A₃ = β)
    (t : V ⊗[k] (V ⊗[k] V)) :
    theta₁ α β (TensorProduct.map A₁ (TensorProduct.map A₂ A₃) t) = A₁ (theta₁ α β t) := by
  suffices H : theta₁ α β ∘ₗ TensorProduct.map A₁ (TensorProduct.map A₂ A₃) =
      A₁ ∘ₗ theta₁ α β from LinearMap.congr_fun H t
  refine TensorProduct.ext_threefold' fun x y z => ?_
  have e₂ := LinearMap.congr_fun h₂ y
  have e₃ := LinearMap.congr_fun h₃ z
  simp only [LinearMap.comp_apply] at e₂ e₃
  simp [e₂, e₃]

theorem theta₂_map (A₁ A₂ A₃ : V →ₗ[k] V) (h₁ : α ∘ₗ A₁ = α) (h₃ : β ∘ₗ A₃ = β)
    (t : V ⊗[k] (V ⊗[k] V)) :
    theta₂ α β (TensorProduct.map A₁ (TensorProduct.map A₂ A₃) t) = A₂ (theta₂ α β t) := by
  suffices H : theta₂ α β ∘ₗ TensorProduct.map A₁ (TensorProduct.map A₂ A₃) =
      A₂ ∘ₗ theta₂ α β from LinearMap.congr_fun H t
  refine TensorProduct.ext_threefold' fun x y z => ?_
  have e₁ := LinearMap.congr_fun h₁ x
  have e₃ := LinearMap.congr_fun h₃ z
  simp only [LinearMap.comp_apply] at e₁ e₃
  simp [e₁, e₃]

theorem theta₃_map (A₁ A₂ A₃ : V →ₗ[k] V) (h₁ : α ∘ₗ A₁ = α) (h₂ : β ∘ₗ A₂ = β)
    (t : V ⊗[k] (V ⊗[k] V)) :
    theta₃ α β (TensorProduct.map A₁ (TensorProduct.map A₂ A₃) t) = A₃ (theta₃ α β t) := by
  suffices H : theta₃ α β ∘ₗ TensorProduct.map A₁ (TensorProduct.map A₂ A₃) =
      A₃ ∘ₗ theta₃ α β from LinearMap.congr_fun H t
  refine TensorProduct.ext_threefold' fun x y z => ?_
  have e₁ := LinearMap.congr_fun h₁ x
  have e₂ := LinearMap.congr_fun h₂ y
  simp only [LinearMap.comp_apply] at e₁ e₂
  simp [e₁, e₂]

/-! The nine values `θ_i κ_j`. -/

theorem theta₁_ins₁ (η : V ⊗[k] V) (v : V) : theta₁ α β (v ⊗ₜ η) = pf α β η • v := by
  simp [theta₁]

theorem theta₁_ins₂ (η : V ⊗[k] V) (v : V) :
    theta₁ α β (kappa₂ (η ⊗ₜ v)) = α v • tensorCoord β η := by
  induction η using TensorProduct.inductionOn with
  | tmul x z => rw [kappa₂_tmul', theta₁_tmul, tensorCoord_tmul, smul_smul, mul_comm]
  | add s t hs ht => rw [TensorProduct.add_tmul, map_add, map_add, hs, ht, map_add, smul_add]

theorem theta₁_ins₃ (η : V ⊗[k] V) (v : V) :
    theta₁ α β (kappa₃ (η ⊗ₜ v)) = β v • tensorCoord α η := by
  induction η using TensorProduct.inductionOn with
  | tmul x y => rw [kappa₃_tmul', theta₁_tmul, tensorCoord_tmul, smul_smul]
  | add s t hs ht => rw [TensorProduct.add_tmul, map_add, map_add, hs, ht, map_add, smul_add]

theorem theta₂_ins₁ (η : V ⊗[k] V) (v : V) :
    theta₂ α β (v ⊗ₜ η) = α v • tensorCoord β η := by
  induction η using TensorProduct.inductionOn with
  | tmul y z => rw [theta₂_tmul, tensorCoord_tmul, smul_smul, mul_comm]
  | add s t hs ht => rw [TensorProduct.tmul_add, map_add, hs, ht, map_add, smul_add]

theorem theta₂_ins₂ (η : V ⊗[k] V) (v : V) :
    theta₂ α β (kappa₂ (η ⊗ₜ v)) = pf α β η • v := by
  induction η using TensorProduct.inductionOn with
  | tmul x z => rw [kappa₂_tmul', theta₂_tmul, pf_tmul]
  | add s t hs ht => rw [TensorProduct.add_tmul, map_add, map_add, hs, ht, map_add, add_smul]

theorem theta₂_ins₃ (η : V ⊗[k] V) (v : V) :
    theta₂ α β (kappa₃ (η ⊗ₜ v)) = β v • tensorCoordL α η := by
  induction η using TensorProduct.inductionOn with
  | tmul x y => rw [kappa₃_tmul', theta₂_tmul, tensorCoordL_tmul, smul_smul]
  | add s t hs ht => rw [TensorProduct.add_tmul, map_add, map_add, hs, ht, map_add, smul_add]

theorem theta₃_ins₁ (η : V ⊗[k] V) (v : V) :
    theta₃ α β (v ⊗ₜ η) = α v • tensorCoordL β η := by
  induction η using TensorProduct.inductionOn with
  | tmul y z => rw [theta₃_tmul, tensorCoordL_tmul, smul_smul, mul_comm]
  | add s t hs ht => rw [TensorProduct.tmul_add, map_add, hs, ht, map_add, smul_add]

theorem theta₃_ins₂ (η : V ⊗[k] V) (v : V) :
    theta₃ α β (kappa₂ (η ⊗ₜ v)) = β v • tensorCoordL α η := by
  induction η using TensorProduct.inductionOn with
  | tmul x z => rw [kappa₂_tmul', theta₃_tmul, tensorCoordL_tmul, smul_smul]
  | add s t hs ht => rw [TensorProduct.add_tmul, map_add, map_add, hs, ht, map_add, smul_add]

theorem theta₃_ins₃ (η : V ⊗[k] V) (v : V) :
    theta₃ α β (kappa₃ (η ⊗ₜ v)) = pf α β η • v := by
  induction η using TensorProduct.inductionOn with
  | tmul x y => rw [kappa₃_tmul', theta₃_tmul, pf_tmul]
  | add s t hs ht => rw [TensorProduct.add_tmul, map_add, map_add, hs, ht, map_add, add_smul]

end Theta

section Span

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- A subspace of dimension at most one lies in the line of one of its elements. -/
theorem exists_span_inv (B : Submodule K Y) [FiniteDimensional K Y] (hB : finrank K B ≤ 1) :
    ∃ η ∈ B, B ≤ K ∙ η := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hB
  refine ⟨v, v.2, fun w hw => ?_⟩
  obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
  exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩

theorem lTensor_span_one (B : Submodule K Y) {η : Y} (hB : B ≤ K ∙ η) (x : X ⊗[K] B) :
    ∃ v : X, LinearMap.lTensor X B.subtype x = v ⊗ₜ η := by
  induction x using TensorProduct.inductionOn with
  | tmul v b =>
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hB b.2)
    exact ⟨c • v, by rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, ← hc,
      TensorProduct.smul_tmul]⟩
  | add s t hs ht =>
    obtain ⟨v, hv⟩ := hs
    obtain ⟨w, hw⟩ := ht
    exact ⟨v + w, by rw [map_add, hv, hw, TensorProduct.add_tmul]⟩

theorem rTensor_span_one (B : Submodule K Y) {η : Y} (hB : B ≤ K ∙ η) (x : B ⊗[K] X) :
    ∃ v : X, LinearMap.rTensor X B.subtype x = η ⊗ₜ v := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hB b.2)
    exact ⟨c • v, by rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, ← hc,
      TensorProduct.smul_tmul]⟩
  | add s t hs ht =>
    obtain ⟨v, hv⟩ := hs
    obtain ⟨w, hw⟩ := ht
    exact ⟨v + w, by rw [map_add, hv, hw, TensorProduct.tmul_add]⟩

/-- `v ⊗ η = 0` with `η ≠ 0` forces `v = 0`. -/
theorem eq_zero_of_tmul_eq_zero {v : X} {η : Y} (hη : η ≠ 0) (h : v ⊗ₜ[K] η = 0) : v = 0 := by
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero K hη
  have := congrArg (tensorCoord μ) h
  rw [tensorCoord_tmul, map_zero, smul_eq_zero] at this
  exact this.resolve_left hμ

theorem eq_zero_of_tmul_eq_zero' {v : X} {η : Y} (hη : η ≠ 0) (h : η ⊗ₜ[K] v = 0) : v = 0 := by
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero K hη
  have := congrArg (tensorCoordL μ) h
  rw [tensorCoordL_tmul, map_zero, smul_eq_zero] at this
  exact this.resolve_left hμ

section PairingMapGeneric

variable {D V₁ V₂ V₃ : Type} [Group D] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂] [AddCommGroup V₃] [Module K V₃] (ρ₁ : Representation K D V₁)
  (ρ₂ : Representation K D V₂) (ρ₃ : Representation K D V₃)

theorem pairingMap_three (x₁ : V₁ ⊗[K] pB₁ ρ₂ ρ₃) (x₂ : pB₂ ρ₁ ρ₃ ⊗[K] V₂)
    (x₃ : pB₃ ρ₁ ρ₂ ⊗[K] V₃) :
    pairingMap ρ₁ ρ₂ ρ₃ (x₁, x₂, x₃) = LinearMap.lTensor V₁ (pB₁ ρ₂ ρ₃).subtype x₁ +
      kappa₂ (LinearMap.rTensor V₂ (pB₂ ρ₁ ρ₃).subtype x₂) +
      kappa₃ (LinearMap.rTensor V₃ (pB₃ ρ₁ ρ₂).subtype x₃) := by
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply, add_assoc]

theorem pairingMap_ins₁ (v : V₁) (η : pB₁ ρ₂ ρ₃) :
    pairingMap ρ₁ ρ₂ ρ₃ (v ⊗ₜ η, 0, 0) = v ⊗ₜ (η : V₂ ⊗[K] V₃) := by
  simp [pairingMap]

theorem pairingMap_ins₂ (v : V₂) (η : pB₂ ρ₁ ρ₃) :
    pairingMap ρ₁ ρ₂ ρ₃ (0, η ⊗ₜ v, 0) = kappa₂ ((η : V₁ ⊗[K] V₃) ⊗ₜ v) := by
  simp [pairingMap]

theorem pairingMap_ins₃ (v : V₃) (η : pB₃ ρ₁ ρ₂) :
    pairingMap ρ₁ ρ₂ ρ₃ (0, 0, η ⊗ₜ v) = kappa₃ ((η : V₁ ⊗[K] V₂) ⊗ₜ v) := by
  simp [pairingMap]

end PairingMapGeneric

/-- A sum over the positions satisfying `P`, when the other terms vanish. -/
theorem sum_elig {M : Type} [AddCommMonoid M] (P : Fin 3 → Prop) [DecidablePred P]
    (g : Fin 3 → M) (hg : ∀ j, ¬ P j → g j = 0) : ∑ i : {j // P j}, g i.1 = ∑ j, g j := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) g]
  exact Finset.sum_filter_of_ne fun j _ h => by_contra fun hP => h (hg j hP)

end Span

section SpPos

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {N : ℕ} (J : Matrix (Fin N) (Fin N) K)
  (hV : (ClForm.symplectic J).Valid) (hN : 10 ≤ N) {u u' : Fin N → K}
  (huu : u ⬝ᵥ J *ᵥ u' = 1)

omit [Fintype K] in
theorem cubeRep_sp (a b c : ℕ) (g : spG J) (t : (Fin N → K) ⊗[K] ((Fin N → K) ⊗[K] (Fin N → K))) :
    cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c) g t =
      TensorProduct.map (spTwistRep J a g)
        (TensorProduct.map (spTwistRep J b g) (spTwistRep J c g)) t := by
  simp only [cubeRep, Representation.tprod_apply]

include hV hN huu in
/-- **Position one** (`tensor:sp-cubic-cohomology`). -/
theorem sp_pos₁ (a b c : ℕ) {η : (Fin N → K) ⊗[K] (Fin N → K)}
    (hη : η ∈ pB₁ (spTwistRep J b) (spTwistRep J c)) (hη0 : η ≠ 0) :
    ∃ Θ : (Fin N → K) ⊗[K] ((Fin N → K) ⊗[K] (Fin N → K)) →ₗ[K] (Fin N → K),
      (∀ h : spPairStab J u u', ∀ t, Θ (cubeRep (spTwistRep J a) (spTwistRep J b)
        (spTwistRep J c) (h : spG J) t) = spTwistRep J a (h : spG J) (Θ t)) ∧
      (∀ v, Θ (v ⊗ₜ η) = v) ∧
      (∀ ζ ∈ pB₂ (spTwistRep J a) (spTwistRep J c), ∀ v,
        Θ (kappa₂ (ζ ⊗ₜ v)) ∈ twPlane a u u') ∧
      (∀ ζ ∈ pB₃ (spTwistRep J a) (spTwistRep J b), ∀ v,
        Θ (kappa₃ (ζ ⊗ₜ v)) ∈ twPlane a u u') := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_norm_pair J hV hN huu b c hη hη0
  refine ⟨theta₁ (lam J b p) (lam J c q), fun h t => ?_, fun v => ?_, fun ζ hζ v => ?_,
    fun ζ hζ v => ?_⟩
  · rw [cubeRep_sp]
    exact theta₁_map _ _ _ _ _ (lam_comp J b h hp) (lam_comp J c h hq) t
  · rw [theta₁_ins₁, show pf (lam J b p) (lam J c q) η = 1 from hpq, one_smul]
  · rw [theta₁_ins₂]
    exact Submodule.smul_mem _ _ (coord_mem_right J hV huu a c hζ hq)
  · rw [theta₁_ins₃]
    exact Submodule.smul_mem _ _ (coord_mem_right J hV huu a b hζ hp)

include hV hN huu in
/-- **Position two** (`tensor:sp-cubic-cohomology`). -/
theorem sp_pos₂ (a b c : ℕ) {η : (Fin N → K) ⊗[K] (Fin N → K)}
    (hη : η ∈ pB₂ (spTwistRep J a) (spTwistRep J c)) (hη0 : η ≠ 0) :
    ∃ Θ : (Fin N → K) ⊗[K] ((Fin N → K) ⊗[K] (Fin N → K)) →ₗ[K] (Fin N → K),
      (∀ h : spPairStab J u u', ∀ t, Θ (cubeRep (spTwistRep J a) (spTwistRep J b)
        (spTwistRep J c) (h : spG J) t) = spTwistRep J b (h : spG J) (Θ t)) ∧
      (∀ v, Θ (kappa₂ (η ⊗ₜ v)) = v) ∧
      (∀ ζ ∈ pB₁ (spTwistRep J b) (spTwistRep J c), ∀ v, Θ (v ⊗ₜ ζ) ∈ twPlane b u u') ∧
      (∀ ζ ∈ pB₃ (spTwistRep J a) (spTwistRep J b), ∀ v,
        Θ (kappa₃ (ζ ⊗ₜ v)) ∈ twPlane b u u') := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_norm_pair J hV hN huu a c hη hη0
  refine ⟨theta₂ (lam J a p) (lam J c q), fun h t => ?_, fun v => ?_, fun ζ hζ v => ?_,
    fun ζ hζ v => ?_⟩
  · rw [cubeRep_sp]
    exact theta₂_map _ _ _ _ _ (lam_comp J a h hp) (lam_comp J c h hq) t
  · rw [theta₂_ins₂, show pf (lam J a p) (lam J c q) η = 1 from hpq, one_smul]
  · rw [theta₂_ins₁]
    exact Submodule.smul_mem _ _ (coord_mem_right J hV huu b c hζ hq)
  · rw [theta₂_ins₃]
    exact Submodule.smul_mem _ _ (coord_mem_left J hV huu a b hζ hp)

include hV hN huu in
/-- **Position three** (`tensor:sp-cubic-cohomology`). -/
theorem sp_pos₃ (a b c : ℕ) {η : (Fin N → K) ⊗[K] (Fin N → K)}
    (hη : η ∈ pB₃ (spTwistRep J a) (spTwistRep J b)) (hη0 : η ≠ 0) :
    ∃ Θ : (Fin N → K) ⊗[K] ((Fin N → K) ⊗[K] (Fin N → K)) →ₗ[K] (Fin N → K),
      (∀ h : spPairStab J u u', ∀ t, Θ (cubeRep (spTwistRep J a) (spTwistRep J b)
        (spTwistRep J c) (h : spG J) t) = spTwistRep J c (h : spG J) (Θ t)) ∧
      (∀ v, Θ (kappa₃ (η ⊗ₜ v)) = v) ∧
      (∀ ζ ∈ pB₁ (spTwistRep J b) (spTwistRep J c), ∀ v, Θ (v ⊗ₜ ζ) ∈ twPlane c u u') ∧
      (∀ ζ ∈ pB₂ (spTwistRep J a) (spTwistRep J c), ∀ v,
        Θ (kappa₂ (ζ ⊗ₜ v)) ∈ twPlane c u u') := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_norm_pair J hV hN huu a b hη hη0
  refine ⟨theta₃ (lam J a p) (lam J b q), fun h t => ?_, fun v => ?_, fun ζ hζ v => ?_,
    fun ζ hζ v => ?_⟩
  · rw [cubeRep_sp]
    exact theta₃_map _ _ _ _ _ (lam_comp J a h hp) (lam_comp J b h hq) t
  · rw [theta₃_ins₃, show pf (lam J a p) (lam J b q) η = 1 from hpq, one_smul]
  · rw [theta₃_ins₁]
    exact Submodule.smul_mem _ _ (coord_mem_left J hV huu b c hζ hq)
  · rw [theta₃_ins₂]
    exact Submodule.smul_mem _ _ (coord_mem_left J hV huu a c hζ hp)

end SpPos

section SpAssembly

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {N : ℕ}

/-- The three pairing insertions `κ_{i, η_i}`. -/
noncomputable def insF (η : Fin 3 → (Fin N → K) ⊗[K] (Fin N → K)) :
    Fin 3 → ((Fin N → K) →ₗ[K] (Fin N → K) ⊗[K] ((Fin N → K) ⊗[K] (Fin N → K))) :=
  ![(TensorProduct.mk K (Fin N → K) _).flip (η 0),
    kappa₂ ∘ₗ TensorProduct.mk K _ (Fin N → K) (η 1),
    kappa₃ ∘ₗ TensorProduct.mk K _ (Fin N → K) (η 2)]

omit [Fintype K] [CharP K 2] in
@[simp] theorem insF_zero (η : Fin 3 → (Fin N → K) ⊗[K] (Fin N → K)) (v : Fin N → K) :
    insF η 0 v = v ⊗ₜ η 0 := rfl

omit [Fintype K] [CharP K 2] in
@[simp] theorem insF_one (η : Fin 3 → (Fin N → K) ⊗[K] (Fin N → K)) (v : Fin N → K) :
    insF η 1 v = kappa₂ (η 1 ⊗ₜ v) := rfl

omit [Fintype K] [CharP K 2] in
@[simp] theorem insF_two (η : Fin 3 → (Fin N → K) ⊗[K] (Fin N → K)) (v : Fin N → K) :
    insF η 2 v = kappa₃ (η 2 ⊗ₜ v) := rfl

omit [Fintype K] [CharP K 2] in
theorem insF_eq_zero (η : Fin 3 → (Fin N → K) ⊗[K] (Fin N → K)) (j : Fin 3) (hj : η j = 0)
    (v : Fin N → K) : insF η j v = 0 := by
  fin_cases j
  · simpa using congrArg (fun x => v ⊗ₜ[K] x) hj
  · change kappa₂ (η 1 ⊗ₜ v) = 0
    rw [show η 1 = 0 from hj, TensorProduct.zero_tmul, map_zero]
  · change kappa₃ (η 2 ⊗ₜ v) = 0
    rw [show η 2 = 0 from hj, TensorProduct.zero_tmul, map_zero]

/-- The twists of the three positions. -/
def rr (a b c : ℕ) : Fin 3 → ℕ := ![a, b, c]

/-- The invariant tensors `η_i ∈ B_i` with `B_i ≤ K η_i`. -/
def SpEta (J : Matrix (Fin N) (Fin N) K) (a b c : ℕ) (η : Fin 3 → (Fin N → K) ⊗[K] (Fin N → K)) :
    Prop :=
  η 0 ∈ pB₁ (spTwistRep J b) (spTwistRep J c) ∧ η 1 ∈ pB₂ (spTwistRep J a) (spTwistRep J c) ∧
    η 2 ∈ pB₃ (spTwistRep J a) (spTwistRep J b) ∧
    pB₁ (spTwistRep J b) (spTwistRep J c) ≤ K ∙ η 0 ∧
    pB₂ (spTwistRep J a) (spTwistRep J c) ≤ K ∙ η 1 ∧
    pB₃ (spTwistRep J a) (spTwistRep J b) ≤ K ∙ η 2

theorem sp_irr (J : Matrix (Fin N) (Fin N) K) (hV : (ClForm.symplectic J).Valid) (hN : 10 ≤ N)
    (r : ℕ) :
    P6Ext.IrredFam (fun g : spG J => ((((twistHom 2 N r).comp (spG J).subtype) g :
      GL (Fin N) K) : Matrix (Fin N) (Fin N) K)) ∧
    CentFam (fun g : spG J => ((((twistHom 2 N r).comp (spG J).subtype) g :
      GL (Fin N) K) : Matrix (Fin N) (Fin N) K)) :=
  clForm_twistDual_irr_cent (p := 2) (ClForm.symplectic J) hV hN r false

theorem sp_setup (J : Matrix (Fin N) (Fin N) K) (hV : (ClForm.symplectic J).Valid) (hN : 10 ≤ N)
    (a b c : ℕ) : ∃ η, SpEta J a b c η := by
  obtain ⟨η₀, h₀, h₀'⟩ := exists_span_inv _ (finrank_invariants_le_one
    ((twistHom 2 N b).comp (spG J).subtype) ((twistHom 2 N c).comp (spG J).subtype)
    (sp_irr J hV hN b).1 (sp_irr J hV hN b).2)
  obtain ⟨η₁, h₁, h₁'⟩ := exists_span_inv _ (finrank_invariants_le_one
    ((twistHom 2 N a).comp (spG J).subtype) ((twistHom 2 N c).comp (spG J).subtype)
    (sp_irr J hV hN a).1 (sp_irr J hV hN a).2)
  obtain ⟨η₂, h₂, h₂'⟩ := exists_span_inv _ (finrank_invariants_le_one
    ((twistHom 2 N a).comp (spG J).subtype) ((twistHom 2 N b).comp (spG J).subtype)
    (sp_irr J hV hN a).1 (sp_irr J hV hN a).2)
  exact ⟨![η₀, η₁, η₂], h₀, h₁, h₂, h₀', h₁', h₂'⟩

variable {J : Matrix (Fin N) (Fin N) K} {a b c : ℕ} {η : Fin 3 → (Fin N → K) ⊗[K] (Fin N → K)}

omit [Fintype K] in
theorem insF_equivariant (hη : SpEta J a b c η) (j : Fin 3) (g : spG J) (v : Fin N → K) :
    insF η j (spTwistRep J (rr a b c j) g v) =
      cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c) g (insF η j v) := by
  obtain ⟨h0, h1, h2, -, -, -⟩ := hη
  fin_cases j
  · change (spTwistRep J a g v) ⊗ₜ η 0 =
      cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c) g (v ⊗ₜ η 0)
    have e : ((spTwistRep J b).tprod (spTwistRep J c)) g (η 0) = η 0 := h0 g
    rw [cubeRep, Representation.tprod_apply, TensorProduct.map_tmul, e]
  · change kappa₂ (η 1 ⊗ₜ spTwistRep J b g v) =
      cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c) g (kappa₂ (η 1 ⊗ₜ v))
    have e : ((spTwistRep J a).tprod (spTwistRep J c)) g (η 1) = η 1 := h1 g
    rw [← kappa₂_equivariant, e]
  · change kappa₃ (η 2 ⊗ₜ spTwistRep J c g v) =
      cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c) g (kappa₃ (η 2 ⊗ₜ v))
    have e : ((spTwistRep J a).tprod (spTwistRep J b)) g (η 2) = η 2 := h2 g
    rw [← kappa₃_equivariant, e]

omit [Fintype K] in
theorem insF_mem (hη : SpEta J a b c η) (j : Fin 3) (v : Fin N → K) :
    insF η j v ∈ pairingSub (spTwistRep J a) (spTwistRep J b) (spTwistRep J c) := by
  obtain ⟨h0, h1, h2, -, -, -⟩ := hη
  fin_cases j
  · exact ⟨(v ⊗ₜ ⟨η 0, h0⟩, 0, 0), pairingMap_ins₁ _ _ _ v ⟨η 0, h0⟩⟩
  · exact ⟨(0, ⟨η 1, h1⟩ ⊗ₜ v, 0), pairingMap_ins₂ _ _ _ v ⟨η 1, h1⟩⟩
  · exact ⟨(0, 0, ⟨η 2, h2⟩ ⊗ₜ v), pairingMap_ins₃ _ _ _ v ⟨η 2, h2⟩⟩

open _root_.Classical in
omit [Fintype K] in
theorem pairingSub_eq_range (hη : SpEta J a b c η) :
    pairingSub (spTwistRep J a) (spTwistRep J b) (spTwistRep J c) =
      LinearMap.range (fsum fun i : {j : Fin 3 // η j ≠ 0} => insF η i.1) := by
  obtain ⟨-, -, -, h0', h1', h2'⟩ := id hη
  apply le_antisymm
  · rintro _ ⟨⟨x₁, x₂, x₃⟩, rfl⟩
    obtain ⟨v₁, hv₁⟩ := lTensor_span_one _ h0' x₁
    obtain ⟨v₂, hv₂⟩ := rTensor_span_one _ h1' x₂
    obtain ⟨v₃, hv₃⟩ := rTensor_span_one _ h2' x₃
    refine ⟨fun i => (![v₁, v₂, v₃] : Fin 3 → Fin N → K) i.1, ?_⟩
    rw [fsum_apply, sum_elig (fun j => η j ≠ 0) (fun j => insF η j (![v₁, v₂, v₃] j))
      (fun j hj => insF_eq_zero η j (not_not.1 hj) _), Fin.sum_univ_three]
    rw [pairingMap_three, hv₁, hv₂, hv₃]
    rfl
  · rintro _ ⟨w, rfl⟩
    rw [fsum_apply]
    exact Submodule.sum_mem _ fun i _ => insF_mem hη i.1 _

open _root_.Classical in
theorem fsum_insF_injective (hV : (ClForm.symplectic J).Valid) (hN : 10 ≤ N)
    (hη : SpEta J a b c η) :
    Function.Injective (fsum fun i : {j : Fin 3 // η j ≠ 0} => insF η i.1) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker] at hw
  rw [Submodule.mem_bot]
  set vv : Fin 3 → Fin N → K := fun j => if h : η j ≠ 0 then w ⟨j, h⟩ else 0 with hvv
  have hsum : ∑ j, insF η j (vv j) = 0 := by
    rw [← sum_elig (fun j => η j ≠ 0) (fun j => insF η j (vv j))
      (fun j hj => insF_eq_zero η j (not_not.1 hj) _), ← hw, fsum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hvv, i.2]
  obtain ⟨h0, h1, h2, -, -, -⟩ := hη
  have hP : pairingMap (spTwistRep J a) (spTwistRep J b) (spTwistRep J c)
      (vv 0 ⊗ₜ ⟨η 0, h0⟩, ⟨η 1, h1⟩ ⊗ₜ vv 1, ⟨η 2, h2⟩ ⊗ₜ vv 2) = 0 := by
    rw [← hsum, Fin.sum_univ_three, pairingMap_three]
    rfl
  have hinjP := pairingMap_injective_of_irred (n := N) (by omega)
    ((twistHom 2 N a).comp (spG J).subtype) ((twistHom 2 N b).comp (spG J).subtype)
    ((twistHom 2 N c).comp (spG J).subtype) (sp_irr J hV hN a).1 (sp_irr J hV hN a).2
    (sp_irr J hV hN b).1 (sp_irr J hV hN b).2
  have h0 := hinjP (hP.trans (LinearMap.map_zero _).symm)
  have e1 := congrArg Prod.fst h0
  have e2 := congrArg (fun x => x.2.1) h0
  have e3 := congrArg (fun x => x.2.2) h0
  funext i
  obtain ⟨j, hj⟩ := i
  have hvj : vv j = 0 := by
    fin_cases j
    · exact eq_zero_of_tmul_eq_zero (fun h => hj (congrArg Subtype.val h)) e1
    · exact eq_zero_of_tmul_eq_zero' (fun h => hj (congrArg Subtype.val h)) e2
    · exact eq_zero_of_tmul_eq_zero' (fun h => hj (congrArg Subtype.val h)) e3
  simpa [hvv, hj] using hvj

omit [Fintype K] [CharP K 2] in
/-- A hyperbolic pair. -/
theorem exists_hyp_pair (J : Matrix (Fin N) (Fin N) K) (hV : (ClForm.symplectic J).Valid)
    (hN : 1 ≤ N) : ∃ u u' : Fin N → K, u ⬝ᵥ J *ᵥ u' = 1 := by
  obtain ⟨m', bs, hm', hgram⟩ := exists_hyp_basis J hV.1 hV.2.1 hV.2.2
  have hm0 : 0 < m' := by omega
  refine ⟨bs (⟨0, hm0⟩, false), bs (⟨0, hm0⟩, true), ?_⟩
  rw [hgram]
  simp [hypGram]

omit [Fintype K] [CharP K 2] in
theorem matOf_matInv (X : Matrix (Fin N) (Fin N) K) : matOf (matInv X) = X := by
  ext a b
  simp [matInv, map_sum, Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]

omit [Fintype K] in
/-- **The twisted symplectic form is an invariant pairing** when the two twists agree on `K`
(`tensor:sp-cubic-cohomology`: then `B_i` is spanned by the twisted form). -/
theorem sp_inv_exists (J : Matrix (Fin N) (Fin N) K) (hV : (ClForm.symplectic J).Valid)
    (hN : 1 ≤ N) (x y : ℕ) (hxy : ∀ t : K, t ^ 2 ^ x = t ^ 2 ^ y) :
    ∃ ω ∈ ((spTwistRep J x).tprod (spTwistRep J y)).invariants, ω ≠ 0 := by
  have hJu := hV.2.2
  have hφ : iterateFrobenius K 2 y = iterateFrobenius K 2 x := RingHom.ext fun t => (hxy t).symm
  set X := (J⁻¹).map (iterateFrobenius K 2 x) with hX
  refine ⟨matInv X, fun g => ?_, ?_⟩
  · apply matOf_injective
    rw [Representation.tprod_apply, matOf_map
      ((twistHom 2 N x (g : GL (Fin N) K) : GL (Fin N) K) : Matrix (Fin N) (Fin N) K)
      ((twistHom 2 N y (g : GL (Fin N) K) : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) _ _
      (fun v => rfl) (fun v => rfl), matOf_matInv]
    -- `g J⁻¹ gᵀ = J⁻¹`
    set G' := ((g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K)
    have hsp : G'ᵀ * J * G' = J := sp_mat g.2
    have hGG : G' * (((g : GL (Fin N) K)⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have e : G' * J⁻¹ * G'ᵀ * J = 1 := by
      calc G' * J⁻¹ * G'ᵀ * J
          = G' * J⁻¹ * (G'ᵀ * J * G') *
              (((g : GL (Fin N) K)⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) := by
            simp only [Matrix.mul_assoc, hGG, Matrix.mul_one]
        _ = 1 := by
            rw [hsp, Matrix.mul_assoc G', Matrix.nonsing_inv_mul J hJu, Matrix.mul_one, hGG]
    have key : G' * J⁻¹ * G'ᵀ = J⁻¹ := (Matrix.inv_eq_left_inv e).symm
    change G'.map (iterateFrobenius K 2 x) * X * (G'.map (iterateFrobenius K 2 y))ᵀ = X
    rw [hφ, hX, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, key]
  · intro h0
    have h1 := congrArg matOf h0
    rw [matOf_matInv, map_zero] at h1
    have hJi : J⁻¹ = 0 := by
      ext i j
      have := congrFun (congrFun h1 i) j
      simp only [hX, Matrix.map_apply, Matrix.zero_apply] at this
      exact (map_eq_zero_iff _ (iterateFrobenius K 2 x).injective).1 this
    have : (1 : Matrix (Fin N) (Fin N) K) = 0 := by
      rw [← Matrix.nonsing_inv_mul J hJu, hJi, Matrix.zero_mul]
    have h11 := congrFun (congrFun this ⟨0, hN⟩) ⟨0, hN⟩
    simp at h11

/-- **Injectivity in degrees one and two** for `Sp(J)` (`tensor:sp-cubic-cohomology`), given the
stabilization maps. -/
theorem sp_coh_injective_aux (J : Matrix (Fin N) (Fin N) K) (hV : (ClForm.symplectic J).Valid)
    (hN : 10 ≤ N) (a b c : ℕ)
    (hstab : ∀ u u' : Fin N → K, u ⬝ᵥ J *ᵥ u' = 1 → ∀ r i : ℕ, (i = 1 ∨ i = 2) →
      Function.Bijective (groupCohomology.map (A := Rep.of (spTwistRep J r))
        (B := Rep.of (spQuotRep J r u u')) (spPairStab J u u').subtype
        (Rep.ofHom (spQuotProj J r u u')) i).hom) :
    H1MapInj (cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c))
        (pairingSub (spTwistRep J a) (spTwistRep J b) (spTwistRep J c)).toAddSubgroup ⊤ ∧
      H2MapInj (cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c))
        (pairingSub (spTwistRep J a) (spTwistRep J b) (spTwistRep J c)).toAddSubgroup ⊤ := by
  classical
  obtain ⟨u, u', huu⟩ := exists_hyp_pair J hV (by omega)
  obtain ⟨η, hη⟩ := sp_setup J hV hN a b c
  have hΘ : ∀ j : Fin 3, η j ≠ 0 → ∃ Θ : (Fin N → K) ⊗[K] ((Fin N → K) ⊗[K] (Fin N → K)) →ₗ[K]
      (Fin N → K),
      (∀ h : spPairStab J u u', ∀ t, Θ (cubeRep (spTwistRep J a) (spTwistRep J b)
        (spTwistRep J c) (h : spG J) t) = spTwistRep J (rr a b c j) (h : spG J) (Θ t)) ∧
      (∀ v, Θ (insF η j v) = v) ∧
      (∀ l, l ≠ j → ∀ v, Θ (insF η l v) ∈ twPlane (rr a b c j) u u') := by
    obtain ⟨h0, h1, h2, -, -, -⟩ := id hη
    intro j hj
    fin_cases j
    · obtain ⟨Θ, e1, e2, e3, e4⟩ := sp_pos₁ J hV hN huu a b c h0 hj
      refine ⟨Θ, e1, e2, fun l hl v => ?_⟩
      fin_cases l
      · exact absurd rfl hl
      · exact e3 _ h1 v
      · exact e4 _ h2 v
    · obtain ⟨Θ, e1, e2, e3, e4⟩ := sp_pos₂ J hV hN huu a b c h1 hj
      refine ⟨Θ, e1, e2, fun l hl v => ?_⟩
      fin_cases l
      · exact e3 _ h0 v
      · exact absurd rfl hl
      · exact e4 _ h2 v
    · obtain ⟨Θ, e1, e2, e3, e4⟩ := sp_pos₃ J hV hN huu a b c h2 hj
      refine ⟨Θ, e1, e2, fun l hl v => ?_⟩
      fin_cases l
      · exact e3 _ h0 v
      · exact e4 _ h1 v
      · exact absurd rfl hl
  choose! Θ hΘ1 hΘ2 hΘ3 using hΘ
  rw [pairingSub_eq_range hη]
  set ι := {j : Fin 3 // η j ≠ 0}
  have hF : ∀ (i : ι) g v, insF η i.1 (spTwistRep J (rr a b c i.1) g v) =
      cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c) g (insF η i.1 v) :=
    fun i g v => insF_equivariant hη i.1 g v
  have hinjF := fsum_insF_injective hV hN hη
  have hD : ∀ (i : ι) (h : spPairStab J u u') w,
      ((twPlane (rr a b c i.1) u u').mkQ ∘ₗ Θ i.1)
        (cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c)
          ((spPairStab J u u').subtype h) w) =
      spQuotRep J (rr a b c i.1) u u' h (((twPlane (rr a b c i.1) u u').mkQ ∘ₗ Θ i.1) w) := by
    intro i h w
    simp only [LinearMap.comp_apply, Subgroup.coe_subtype]
    rw [hΘ1 i.1 i.2 h w]
    rfl
  have hDF : ∀ (i : ι) v, ((twPlane (rr a b c i.1) u u').mkQ ∘ₗ Θ i.1) (insF η i.1 v) =
      spQuotProj J (rr a b c i.1) u u' v := by
    intro i v
    simp only [LinearMap.comp_apply]
    rw [hΘ2 i.1 i.2 v]
    rfl
  have hDF' : ∀ (i j : ι), j ≠ i → ∀ v,
      ((twPlane (rr a b c i.1) u u').mkQ ∘ₗ Θ i.1) (insF η j.1 v) = 0 := by
    intro i j hji v
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (hΘ3 i.1 i.2 j.1 (fun h => hji (Subtype.ext h)) v)
  exact ⟨glue_h1MapInj (fun i : ι => spTwistRep J (rr a b c i.1)) _ (fun i : ι => insF η i.1)
      hF hinjF (spPairStab J u u').subtype (fun i => spQuotRep J (rr a b c i.1) u u')
      (fun i => spQuotProj J (rr a b c i.1) u u')
      (fun i => (hstab u u' huu _ 1 (Or.inl rfl)).1) _ hD hDF hDF',
    glue_h2MapInj (fun i : ι => spTwistRep J (rr a b c i.1)) _ (fun i : ι => insF η i.1)
      hF hinjF (spPairStab J u u').subtype (fun i => spQuotRep J (rr a b c i.1) u u')
      (fun i => spQuotProj J (rr a b c i.1) u u')
      (fun i => (hstab u u' huu _ 2 (Or.inr rfl)).1) _ hD hDF hDF'⟩

/-- **Surjectivity in degree one** for `Sp(J)` (`tensor:sp-cubic-cohomology`), from the
dimension formula. -/
theorem sp_h1_surj_aux (J : Matrix (Fin N) (Fin N) K) (hV : (ClForm.symplectic J).Valid)
    (hN : 10 ≤ N) (a b c : ℕ)
    [Decidable (∀ x : K, x ^ 2 ^ b = x ^ 2 ^ c)] [Decidable (∀ x : K, x ^ 2 ^ a = x ^ 2 ^ c)]
    [Decidable (∀ x : K, x ^ 2 ^ a = x ^ 2 ^ b)]
    (hinj : H1MapInj (cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c))
      (pairingSub (spTwistRep J a) (spTwistRep J b) (spTwistRep J c)).toAddSubgroup ⊤)
    (hdim : Module.finrank K (groupCohomology (Rep.of
        ((spTwistRep J a).tprod ((spTwistRep J b).tprod (spTwistRep J c)))) 1) =
      (if ∀ x : K, x ^ 2 ^ b = x ^ 2 ^ c then
        Module.finrank K (groupCohomology (Rep.of (spTwistRep J a)) 1) else 0) +
      (if ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ c then
        Module.finrank K (groupCohomology (Rep.of (spTwistRep J b)) 1) else 0) +
      (if ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ b then
        Module.finrank K (groupCohomology (Rep.of (spTwistRep J c)) 1) else 0)) :
    H1MapSurj (cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c))
      (pairingSub (spTwistRep J a) (spTwistRep J b) (spTwistRep J c)).toAddSubgroup ⊤ := by
  classical
  obtain ⟨η, hη⟩ := sp_setup J hV hN a b c
  obtain ⟨-, -, -, h0', h1', h2'⟩ := id hη
  rw [pairingSub_eq_range hη] at hinj ⊢
  set ι := {j : Fin 3 // η j ≠ 0}
  have hF : ∀ (i : ι) g v, insF η i.1 (spTwistRep J (rr a b c i.1) g v) =
      cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c) g (insF η i.1 v) :=
    fun i g v => insF_equivariant hη i.1 g v
  have hinjF := fsum_insF_injective hV hN hη
  -- eligible positions carry a nonzero invariant
  have helig : ∀ {B : Submodule K ((Fin N → K) ⊗[K] (Fin N → K))} {ζ : (Fin N → K) ⊗[K] (Fin N → K)},
      B ≤ K ∙ ζ → (∃ ω ∈ B, ω ≠ 0) → ζ ≠ 0 := by
    rintro B ζ hB ⟨ω, hω, hω0⟩ rfl
    have := hB hω
    rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
    exact hω0 this
  set f : Fin 3 → ℕ := fun j => Module.finrank K (groupCohomology
    (Rep.of (spTwistRep J (rr a b c j))) 1)
  have hle : Module.finrank K (groupCohomology (Rep.of
      (cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c))) 1) ≤
      ∑ i : ι, f i.1 := by
    rw [sum_elig (fun j => η j ≠ 0) (fun j => if η j ≠ 0 then f j else 0) (fun j hj => ite_eq_right hj)
      |>.symm.trans (Finset.sum_congr rfl fun i _ => ite_eq_left i.2) |>.symm, Fin.sum_univ_three]
    refine le_of_eq_of_le hdim (add_le_add (add_le_add ?_ ?_) ?_)
    · split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (helig h0' (sp_inv_exists J hV (by omega) b c h1)) h2
      · exact Nat.zero_le _
      · exact le_rfl
    · split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (helig h1' (sp_inv_exists J hV (by omega) a c h1)) h2
      · exact Nat.zero_le _
      · exact le_rfl
    · split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (helig h2' (sp_inv_exists J hV (by omega) a b h1)) h2
      · exact Nat.zero_le _
      · exact le_rfl
  exact glue_h1MapSurj (fun i : ι => spTwistRep J (rr a b c i.1)) _ (fun i : ι => insF η i.1)
    hF hinjF hinj hle

end SpAssembly

end GroupIso.Classical.P6bPrCubB
