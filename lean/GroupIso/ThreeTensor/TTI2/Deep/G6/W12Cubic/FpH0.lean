import GroupIso.ThreeTensor.Alg3.W5Cubic.FpStep

/-!
# `(T/J(T))^D = 0` after prime-field descent, on the cover of a central product

The fixed-space assertion of `tensor:cubic-cohomology` (`(T/J(T))^D = 0`)
in the prime-field form asserted at `tensor:cubic-cohomology` ("The assertions hold after prime-field
descent, with fixed multiplicities, and for a central-product image given with its quotient
map"), for the cover `∏ G_i` of a valid explicit central product of classical groups in the
stable range, as `GroupIso.W5Cubic.fp_cubic_h1` gives the vanishing of `H^1`. It is used for the
change of origin of Step G6 (`tensor:change-origin-h`: "`Q^D = 0`, ... the first says that this `b_Q`
is unique").

The proof follows the one of `fp_cubic_h1` (`tensor:cubic-cohomology`):

* `lonely₁_h0`, `₂`, `₃`: a position whose factor occurs in no other position splits off (`tensor:cubic-cohomology`); the fixed-space half of `family:product-cocycles`
  (`GroupIso.Classical.two_block_cohomology`), as in `GroupIso.W5Cubic.lonely₁`;
* `h0_descent`: prime-field descent of the fixed-space assertion (`tensor:cubic-cohomology`), through
  the twisted decomposition `GroupIso.W6Cubic.triMap` and `GroupIso.W6Cubic.mem_pairingSub_iff`;
* `comp_cubic_h0`: the fixed-space assertion for a twisted component of one factor, from the
  defining-field statement `GroupIso.Classical.tensor_cubic_one_factor` (`tensor:cubic-cohomology`);
* `fp_cubic_h0_one`, `fp_cubic_h0`: the assembly.

Not a numbered environment (a part of `tensor:cubic-cohomology`); all proved.
-/

namespace GroupIso.W12Cubic

open GroupIso.Classical GroupIso.Deg2 GroupIso.W5Cubic Matrix
open scoped TensorProduct

/-! ### A position on its own factor -/

section Lonely

variable {k : Type} [Field k] {ι : Type} [DecidableEq ι] {H : ι → Type} [∀ i, Group (H i)]
variable {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  [AddCommGroup V₃] [Module k V₃] [FiniteDimensional k V₁] [FiniteDimensional k V₂]
  [FiniteDimensional k V₃] {ρ₁ : Representation k (∀ i, H i) V₁}
  {ρ₂ : Representation k (∀ i, H i) V₂} {ρ₃ : Representation k (∀ i, H i) V₃}

/-- **The first position on its own factor** (`tensor:cubic-cohomology`), fixed-space part. -/
theorem lonely₁_h0 (hperf : commutator (∀ i, H i) = ⊤) {j₁ j₂ j₃ : ι} (h₂ : j₁ ≠ j₂)
    (h₃ : j₁ ≠ j₃) (d₁ : DepOn ρ₁ j₁) (d₂ : DepOn ρ₂ j₂) (d₃ : DepOn ρ₃ j₃)
    (f₁ : H0Zero (ρ₁.comp (MonoidHom.mulSingle H j₁))) :
    H0QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  have hB₂ : pB₂ ρ₁ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (MonoidHom.mulSingle H j₁) f₁ (d₃.single_ne h₃.symm)
  have hB₃ : pB₃ ρ₁ ρ₂ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (MonoidHom.mulSingle H j₁) f₁ (d₂.single_ne h₂.symm)
  set e := TensorProduct.comm k (V₂ ⊗[k] V₃) V₁
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ =
      (LinearMap.range (LinearMap.rTensor _ (pB₁ ρ₂ ρ₃).subtype)).map e.toLinearMap := by
    rw [pairingSub_eq_sup, hB₂, hB₃, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.rTensor_zero, LinearMap.comp_zero, LinearMap.range_zero, sup_bot_eq]
    rw [← LinearMap.comm_comp_rTensor_comp_comm_eq, LinearMap.range_comp,
      LinearEquiv.range_comp]
  have he : ∀ (x y : ∀ i, H i) u,
      e (TensorProduct.map ((ρ₂.tprod ρ₃) x) (ρ₁ y) u) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect j₁ (x, y)) (e u) := by
    intro x y u
    have e₁ : ρ₁ (piSelect j₁ (x, y)) = ρ₁ y := d₁ _ _ (piSelect_apply_self _ x y)
    have e₂ : ρ₂ (piSelect j₁ (x, y)) = ρ₂ x := d₂ _ _ (piSelect_apply_ne (Ne.symm h₂) x y)
    have e₃ : ρ₃ (piSelect j₁ (x, y)) = ρ₃ x := d₃ _ _ (piSelect_apply_ne (Ne.symm h₃) x y)
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₂.tprod ρ₃) x) (ρ₁ y) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect j₁ (x, y)) ∘ₗ e.toLinearMap from LinearMap.congr_fun h u
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply, e₁, e₂, e₃]
  have h2b := two_block_cohomology (piSelect (H := H) j₁) (piSelect_surjective _) (ρ₂.tprod ρ₃) ρ₁
    (cubeRep ρ₁ ρ₂ ρ₃) e he (pB₁ ρ₂ ρ₃) (pB_invariant ρ₂ ρ₃)
    (h0QuotZero_invariants_of_perfect _ hperf) (h0QuotZero_of_comp_surj _ _ f₁)
  rw [hJ]
  exact h2b.1

/-- **The second position on its own factor** (`tensor:cubic-cohomology`), fixed-space part. -/
theorem lonely₂_h0 (hperf : commutator (∀ i, H i) = ⊤) {j₁ j₂ j₃ : ι} (h₁ : j₂ ≠ j₁)
    (h₃ : j₂ ≠ j₃) (d₁ : DepOn ρ₁ j₁) (d₂ : DepOn ρ₂ j₂) (d₃ : DepOn ρ₃ j₃)
    (f₂ : H0Zero (ρ₂.comp (MonoidHom.mulSingle H j₂))) :
    H0QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  have hB₁ : pB₁ ρ₂ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (MonoidHom.mulSingle H j₂) f₂ (d₃.single_ne h₃.symm)
  have hB₃ : pB₃ ρ₁ ρ₂ = ⊥ :=
    tprod_invariants_eq_bot_right _ _ (MonoidHom.mulSingle H j₂) (d₁.single_ne h₁.symm) f₂
  set e := (TensorProduct.assoc k V₁ V₃ V₂).trans
    (LinearEquiv.lTensor V₁ (TensorProduct.comm k V₃ V₂))
  have hκ : (kappa₂ : _ →ₗ[k] V₁ ⊗[k] (V₂ ⊗[k] V₃)) = e.toLinearMap :=
    TensorProduct.ext_threefold fun a b c => by simp [kappa₂, e]
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ =
      (LinearMap.range (LinearMap.rTensor _ (pB₂ ρ₁ ρ₃).subtype)).map e.toLinearMap := by
    rw [pairingSub_eq_sup, hB₁, hB₃, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.lTensor_zero, LinearMap.rTensor_zero, LinearMap.comp_zero,
      LinearMap.range_zero, sup_bot_eq, bot_sup_eq]
    rw [LinearMap.range_comp, hκ]
  have he : ∀ (x y : ∀ i, H i) u,
      e (TensorProduct.map ((ρ₁.tprod ρ₃) x) (ρ₂ y) u) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect j₂ (x, y)) (e u) := by
    intro x y u
    have e₁ : ρ₁ (piSelect j₂ (x, y)) = ρ₁ x := d₁ _ _ (piSelect_apply_ne (Ne.symm h₁) x y)
    have e₂ : ρ₂ (piSelect j₂ (x, y)) = ρ₂ y := d₂ _ _ (piSelect_apply_self _ x y)
    have e₃ : ρ₃ (piSelect j₂ (x, y)) = ρ₃ x := d₃ _ _ (piSelect_apply_ne (Ne.symm h₃) x y)
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₁.tprod ρ₃) x) (ρ₂ y) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect j₂ (x, y)) ∘ₗ e.toLinearMap from LinearMap.congr_fun h u
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply, e₁, e₂, e₃]
  have h2b := two_block_cohomology (piSelect (H := H) j₂) (piSelect_surjective _) (ρ₁.tprod ρ₃) ρ₂
    (cubeRep ρ₁ ρ₂ ρ₃) e he (pB₂ ρ₁ ρ₃) (pB_invariant ρ₁ ρ₃)
    (h0QuotZero_invariants_of_perfect _ hperf) (h0QuotZero_of_comp_surj _ _ f₂)
  rw [hJ]
  exact h2b.1

/-- **The third position on its own factor** (`tensor:cubic-cohomology`), fixed-space part. -/
theorem lonely₃_h0 (hperf : commutator (∀ i, H i) = ⊤) {j₁ j₂ j₃ : ι} (h₁ : j₃ ≠ j₁)
    (h₂ : j₃ ≠ j₂) (d₁ : DepOn ρ₁ j₁) (d₂ : DepOn ρ₂ j₂) (d₃ : DepOn ρ₃ j₃)
    (f₃ : H0Zero (ρ₃.comp (MonoidHom.mulSingle H j₃))) :
    H0QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  have hB₁ : pB₁ ρ₂ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_right _ _ (MonoidHom.mulSingle H j₃) (d₂.single_ne h₂.symm) f₃
  have hB₂ : pB₂ ρ₁ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_right _ _ (MonoidHom.mulSingle H j₃) (d₁.single_ne h₁.symm) f₃
  set e := TensorProduct.assoc k V₁ V₂ V₃
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ =
      (LinearMap.range (LinearMap.rTensor _ (pB₃ ρ₁ ρ₂).subtype)).map e.toLinearMap := by
    rw [pairingSub_eq_sup, hB₁, hB₂, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.lTensor_zero, LinearMap.rTensor_zero, LinearMap.comp_zero,
      LinearMap.range_zero, bot_sup_eq]
    rw [LinearMap.range_comp]
    rfl
  have he : ∀ (x y : ∀ i, H i) u,
      e (TensorProduct.map ((ρ₁.tprod ρ₂) x) (ρ₃ y) u) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect j₃ (x, y)) (e u) := by
    intro x y u
    have e₁ : ρ₁ (piSelect j₃ (x, y)) = ρ₁ x := d₁ _ _ (piSelect_apply_ne (Ne.symm h₁) x y)
    have e₂ : ρ₂ (piSelect j₃ (x, y)) = ρ₂ x := d₂ _ _ (piSelect_apply_ne (Ne.symm h₂) x y)
    have e₃ : ρ₃ (piSelect j₃ (x, y)) = ρ₃ y := d₃ _ _ (piSelect_apply_self _ x y)
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₁.tprod ρ₂) x) (ρ₃ y) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect j₃ (x, y)) ∘ₗ e.toLinearMap from LinearMap.congr_fun h u
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply, e₁, e₂, e₃]
  have h2b := two_block_cohomology (piSelect (H := H) j₃) (piSelect_surjective _) (ρ₁.tprod ρ₂) ρ₃
    (cubeRep ρ₁ ρ₂ ρ₃) e he (pB₃ ρ₁ ρ₂) (pB_invariant ρ₁ ρ₂)
    (h0QuotZero_invariants_of_perfect _ hperf) (h0QuotZero_of_comp_surj _ _ f₃)
  rw [hJ]
  exact h2b.1

end Lonely

/-! ### Prime-field descent of the fixed-space assertion -/

section Descent

open GroupIso.W6Cubic

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {f n : ℕ}
  {G : Type} [Group G] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module (ZMod p) V₁]
  [AddCommGroup V₂] [Module (ZMod p) V₂] [AddCommGroup V₃] [Module (ZMod p) V₃]
  {e₁ : V₁ ≃+ (Fin n → K)} {e₂ : V₂ ≃+ (Fin n → K)} {e₃ : V₃ ≃+ (Fin n → K)}
  {ρ₁ : Representation (ZMod p) G V₁} {ρ₂ : Representation (ZMod p) G V₂}
  {ρ₃ : Representation (ZMod p) G V₃} {τ₁ τ₂ τ₃ : ℕ → Representation K G (Fin n → K)}

/-- **Prime-field descent of `(T/J(T))^G = 0`** (`tensor:cubic-cohomology`): if the fixed space of the
cubic quotient vanishes for every twisted component `τ₁(0) ⊗ τ₂(r) ⊗ τ₃(s)` over `K`, it vanishes
for the prime-field tensor product `V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃` and its prime-field pairing
submodule. -/
theorem h0_descent [Fintype K] (hK : Fintype.card K = p ^ f)
    (hτ : TwistOK e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ τ₁ τ₂ τ₃)
    (hcomp : ∀ r s : Fin f, H0QuotZero (cubeRep (τ₁ 0) (τ₂ r) (τ₃ s)) ⊤
      (pairingSub (τ₁ 0) (τ₂ r) (τ₃ s)).toAddSubgroup) :
    H0QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  intro x _ hx
  rw [Submodule.mem_toAddSubgroup, mem_pairingSub_iff hK hτ]
  intro r s
  refine hcomp r s _ (AddSubgroup.mem_top _) fun g => ?_
  have := triMap_mem_of_mem hτ (hx g) r s
  rwa [map_sub, Pi.sub_apply, triMap_equivariant hτ] at this

end Descent

/-! ### One factor -/

section Factor

open GroupIso.W6Cubic

variable {cp : CentralProductPres} {j : cp.ι} [Fact (cp.factors[j]).field.p.Prime]
  [Fact (Irreducible (cp.factors[j]).field.toPoly)]
  [CharP (cp.factors[j]).K (cp.factors[j]).field.p] [Fintype (cp.factors[j]).K]

/-- **`(T/J(T))^{∏ G_i} = 0` for a twisted component of one factor**, from
`tensor_cubic_one_factor` (`tensor:cubic-cohomology`). -/
theorem comp_cubic_h0 (hd : (Cl2.toClForm (cp.factors[j])).derived = (cp.factors[j]).group)
    (hV : (Cl2.toClForm (cp.factors[j])).Valid) (hS : (Cl2.toClForm (cp.factors[j])).Stable)
    (b₁ b₂ b₃ : Bool) (r s : ℕ) :
    H0QuotZero (cubeRep (slotTw hd b₁ 0) (slotTw hd b₂ r) (slotTw hd b₃ s)) ⊤
      (pairingSub (slotTw hd b₁ 0) (slotTw hd b₂ r) (slotTw hd b₃ s)).toAddSubgroup := by
  have h := tensor_cubic_one_factor (p := (cp.factors[j]).field.p)
    (Cl2.toClForm (cp.factors[j])) hV hS (0, b₁) (r, b₂) (s, b₃)
  have h' := cubicVanish_comp_eval (H := fun i : cp.ι => ↥(cp.factors[i]).group) j _ _ _
    (cubicVanish_comp_mulEquiv (MulEquiv.subgroupCongr hd.symm) _ _ _ h)
  exact h'.1

end Factor

/-- **`(T/J(T))^{∏ G_i} = 0` after prime-field descent, one factor** (`tensor:cubic-cohomology`): the fixed-space counterpart of `GroupIso.W5Cubic.fp_cubic_h1_one`, with the same
hypotheses. -/
theorem fp_cubic_h0_one {p : ℕ} [Fact p.Prime] {cp : CentralProductPres} (hcp : cp.Valid p)
    (hst : ∀ F ∈ cp.factors, F.Stable) {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] [AddCommGroup V₃] [Module (ZMod p) V₃]
    (ρ₁ : Representation (ZMod p) cp.Cover V₁) (ρ₂ : Representation (ZMod p) cp.Cover V₂)
    (ρ₃ : Representation (ZMod p) cp.Cover V₃) (j : cp.ι) (b₁ b₂ b₃ : Bool)
    (e₁ : V₁ ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K))
    (e₂ : V₂ ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K))
    (e₃ : V₃ ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K))
    (he₁ : ∀ x v, e₁ (ρ₁ x v) = Alg.natActD cp j b₁ x *ᵥ e₁ v)
    (he₂ : ∀ x v, e₂ (ρ₂ x v) = Alg.natActD cp j b₂ x *ᵥ e₂ v)
    (he₃ : ∀ x v, e₃ (ρ₃ x v) = Alg.natActD cp j b₃ x *ᵥ e₃ v) :
    H0QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  obtain ⟨hFv, hFp⟩ := hcp.factors _ (List.getElem_mem j.2)
  have hS := hst _ (List.getElem_mem j.2)
  subst hFp
  have : Fact (Irreducible (cp.factors[j]).field.toPoly) := ⟨hFv.field.irreducible⟩
  have : CharP (cp.factors[j]).K (cp.factors[j]).field.p := Cl2.charP_K
  let _ : Fintype (cp.factors[j]).K := Cl2.fintypeK hFv.field
  have hd := Cl2.toClForm_derived hFv.field hFv.form
  exact h0_descent (Cl2.card_K hFv.field)
    ⟨W6Cubic.twist_slot hd ρ₁ b₁ e₁ he₁, W6Cubic.twist_slot hd ρ₂ b₂ e₂ he₂,
      W6Cubic.twist_slot hd ρ₃ b₃ e₃ he₃⟩
    fun r s => comp_cubic_h0 hd (Cl2.toClForm_valid hFv.field hFv.form)
      (Cl2.toClForm_stable hFv.field hFv.form hS) b₁ b₂ b₃ r s

/-- **`(T/J(T))^D = 0` after prime-field descent** (`tensor:cubic-cohomology`, in the prime-field form of `tensor:cubic-cohomology`; proof of `tensor:cubic-cohomology`). Let `cp` be a valid explicit
central product of classical groups in the stable range in characteristic `p`, and let
`V₁, V₂, V₃` be `F_p`-representations of its cover `∏ G_i` such that each `V_r` is, through an
additive (hence `F_p`-linear) isomorphism `e_r`, the natural module `K_{j_r}^{n_{j_r}}` of the
factor `G_{j_r}` (`b_r = false`) or its dual (`b_r = true`). Then the fixed space of the cover
on `T/J(T)`, `T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃` and `J(T)` the pairing submodule over `F_p`
(`tensor:pairing-submodule`), is zero. The hypotheses are those of
`GroupIso.W5Cubic.fp_cubic_h1`. -/
theorem fp_cubic_h0 {p : ℕ} [Fact p.Prime] {cp : CentralProductPres} (hcp : cp.Valid p)
    (hst : ∀ F ∈ cp.factors, F.Stable) {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] [AddCommGroup V₃] [Module (ZMod p) V₃]
    (ρ₁ : Representation (ZMod p) cp.Cover V₁) (ρ₂ : Representation (ZMod p) cp.Cover V₂)
    (ρ₃ : Representation (ZMod p) cp.Cover V₃) (j₁ j₂ j₃ : cp.ι) (b₁ b₂ b₃ : Bool)
    (e₁ : V₁ ≃+ (Fin (cp.factors[j₁]).n → (cp.factors[j₁]).K))
    (e₂ : V₂ ≃+ (Fin (cp.factors[j₂]).n → (cp.factors[j₂]).K))
    (e₃ : V₃ ≃+ (Fin (cp.factors[j₃]).n → (cp.factors[j₃]).K))
    (he₁ : ∀ x v, e₁ (ρ₁ x v) = Alg.natActD cp j₁ b₁ x *ᵥ e₁ v)
    (he₂ : ∀ x v, e₂ (ρ₂ x v) = Alg.natActD cp j₂ b₂ x *ᵥ e₂ v)
    (he₃ : ∀ x v, e₃ (ρ₃ x v) = Alg.natActD cp j₃ b₃ x *ᵥ e₃ v) :
    H0QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  have := finiteDimensional_of hcp e₁
  have := finiteDimensional_of hcp e₂
  have := finiteDimensional_of hcp e₃
  have hperf := cover_perfect hcp hst
  by_cases h1 : j₁ ≠ j₂ ∧ j₁ ≠ j₃
  · exact lonely₁_h0 hperf h1.1 h1.2 (depOn_of he₁) (depOn_of he₂) (depOn_of he₃)
      (fp_h0Zero_single hcp hst he₁)
  by_cases h2 : j₂ ≠ j₁ ∧ j₂ ≠ j₃
  · exact lonely₂_h0 hperf h2.1 h2.2 (depOn_of he₁) (depOn_of he₂) (depOn_of he₃)
      (fp_h0Zero_single hcp hst he₂)
  by_cases h3 : j₃ ≠ j₁ ∧ j₃ ≠ j₂
  · exact lonely₃_h0 hperf h3.1 h3.2 (depOn_of he₁) (depOn_of he₂) (depOn_of he₃)
      (fp_h0Zero_single hcp hst he₃)
  have e₂₁ : j₂ = j₁ := by
    by_contra hne
    exact h2 ⟨hne, fun h23 => h1 ⟨Ne.symm hne, fun h13 => hne (h23.trans h13.symm)⟩⟩
  subst e₂₁
  have e₃₂ : j₃ = j₂ := by
    by_contra hne
    exact h3 ⟨hne, hne⟩
  subst e₃₂
  exact fp_cubic_h0_one hcp hst ρ₁ ρ₂ ρ₃ j₃ b₁ b₂ b₃ e₁ e₂ e₃ he₁ he₂ he₃

end GroupIso.W12Cubic
