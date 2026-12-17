import GroupIso.ThreeTensor.Alg3.W8Cubic.Sep
import GroupIso.ThreeTensor.Alg3.W8Cubic.SQ
import GroupIso.ThreeTensor.Alg3.W5Cubic.FpStep

/-!
# Detection over `F_p` for three positions on three distinct factors

A step of `GroupIso.W4Cubic.target_simple_detect` (`cubic:detection`, `cubic:independent-factors`, the
partition `1+1+1`: "for occurrences on independent factors, the same argument uses simple external
tensor products"). Let `cp` be a valid explicit central product in the stable range and
`V₁, V₂, V₃` prime-field representations of its cover, each the natural or dual module of a factor
`j_r`, with `j₁, j₂, j₃` distinct.

* `natRep_simple`: each `V_r` is simple over `F_p` (`W4Bridge.natActD_addIrreducible`).
* `pairingSub_eq_bot_of_distinct`: `J(T) = 0`, since the invariants of two positions on different
  factors vanish (a natural module has no fixed vectors under its factor,
  `W5Cubic.fp_h0Zero_single`).
* `fp_detect_distinct`: every nonzero simple subquotient `N/P` of `T = V₁ ⊗ V₂ ⊗ V₃` embeds in
  `T = T/J(T)`: by `cube_proj`, `P` is the image of an equivariant projection `π`, and `1 - π`
  induces the embedding. No hypothesis on the element `c` of the group algebra is needed.
-/

namespace GroupIso.W8Cubic

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W5Cubic GroupIso.Deg2 Matrix
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres}

/-- **A natural or dual module of a stable factor is simple over `F_p`**, as a representation of
the cover (`W4Bridge.natActD_addIrreducible`; `thm:large-component`). -/
theorem natRep_simple (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] {ρ : Representation (ZMod p) cp.Cover V} {j : cp.ι}
    {b : Bool} {e : V ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)}
    (he : ∀ x v, e (ρ x v) = Alg.natActD cp j b x *ᵥ e v) :
    ∀ U : Submodule (ZMod p) V, (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤ := by
  intro U hU
  rcases W4Bridge.natActD_addIrreducible cp hcp hst j b (U.toAddSubgroup.map e.toAddMonoidHom)
      (by
        rintro x _ ⟨v, hv, rfl⟩
        exact ⟨ρ x v, hU x v hv, he x v⟩) with h | h
  · left
    refine (Submodule.eq_bot_iff U).2 fun v hv => ?_
    have : e v ∈ U.toAddSubgroup.map e.toAddMonoidHom := ⟨v, hv, rfl⟩
    rw [h, AddSubgroup.mem_bot] at this
    exact (e.map_eq_zero_iff).1 this
  · right
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have : e v ∈ U.toAddSubgroup.map e.toAddMonoidHom := h ▸ AddSubgroup.mem_top _
    obtain ⟨u, hu, heu⟩ := this
    have : u = v := e.injective heu
    exact this ▸ hu

/-- A natural or dual module of a stable factor is nonzero. -/
theorem natRep_nontrivial (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {V : Type}
    [AddCommGroup V] {j : cp.ι} (e : V ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)) :
    Nontrivial V := by
  obtain ⟨-, hchar⟩ := factor_field cp hcp j
  have : Nontrivial (cp.factors[j]).K :=
    CharP.nontrivial_of_char_ne_one (v := p) (Fact.out : p.Prime).one_lt.ne'
  have hn : 0 < (cp.factors[j]).n := lt_of_lt_of_le (by norm_num) (hst _ (List.getElem_mem j.2)).1
  have : Nonempty (Fin (cp.factors[j]).n) := ⟨⟨0, hn⟩⟩
  exact e.symm.injective.nontrivial

section Distinct

variable {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂]
  [Module (ZMod p) V₂] [AddCommGroup V₃] [Module (ZMod p) V₃]
  {ρ₁ : Representation (ZMod p) cp.Cover V₁} {ρ₂ : Representation (ZMod p) cp.Cover V₂}
  {ρ₃ : Representation (ZMod p) cp.Cover V₃} {j₁ j₂ j₃ : cp.ι} {b₁ b₂ b₃ : Bool}
  {e₁ : V₁ ≃+ (Fin (cp.factors[j₁]).n → (cp.factors[j₁]).K)}
  {e₂ : V₂ ≃+ (Fin (cp.factors[j₂]).n → (cp.factors[j₂]).K)}
  {e₃ : V₃ ≃+ (Fin (cp.factors[j₃]).n → (cp.factors[j₃]).K)}

/-- **`J(T) = 0` for three positions on three distinct factors**: each `B_i` is the module of
invariants of two positions on different factors, which vanishes because a natural module has no
fixed vectors under its own factor (`W5Cubic.fp_h0Zero_single`). -/
theorem pairingSub_eq_bot_of_distinct (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
    (he₁ : ∀ x v, e₁ (ρ₁ x v) = Alg.natActD cp j₁ b₁ x *ᵥ e₁ v)
    (he₂ : ∀ x v, e₂ (ρ₂ x v) = Alg.natActD cp j₂ b₂ x *ᵥ e₂ v)
    (he₃ : ∀ x v, e₃ (ρ₃ x v) = Alg.natActD cp j₃ b₃ x *ᵥ e₃ v)
    (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃) : pairingSub ρ₁ ρ₂ ρ₃ = ⊥ := by
  have := finiteDimensional_of hcp e₁
  have := finiteDimensional_of hcp e₂
  have := finiteDimensional_of hcp e₃
  have hB₁ : pB₁ ρ₂ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (MonoidHom.mulSingle _ j₂) (fp_h0Zero_single hcp hst he₂)
      ((depOn_of he₃).single_ne h₂₃.symm)
  have hB₂ : pB₂ ρ₁ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (MonoidHom.mulSingle _ j₁) (fp_h0Zero_single hcp hst he₁)
      ((depOn_of he₃).single_ne h₁₃.symm)
  have hB₃ : pB₃ ρ₁ ρ₂ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (MonoidHom.mulSingle _ j₁) (fp_h0Zero_single hcp hst he₁)
      ((depOn_of he₂).single_ne h₁₂.symm)
  rw [pairingSub_eq_sup, hB₁, hB₂, hB₃, submodule_bot_subtype, submodule_bot_subtype,
    submodule_bot_subtype]
  simp only [LinearMap.lTensor_zero, LinearMap.rTensor_zero, LinearMap.comp_zero,
    LinearMap.range_zero, sup_bot_eq]

/-- **Detection over `F_p`, three positions on three distinct factors** (`cubic:independent-factors`,
the partition `1+1+1`). Every nonzero simple subquotient `N/P` of `T = V₁ ⊗ V₂ ⊗ V₃` embeds in
`T/J(T)`. Here `J(T) = 0` (`pairingSub_eq_bot_of_distinct`) and `T` is semisimple (`cube_proj`:
the simple external tensor products of `cubic:independent-factors`, over `F_p`), so the equivariant
projection onto `P` has a complement `1 - π` that is nonzero on `N`. -/
theorem fp_detect_distinct (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
    (he₁ : ∀ x v, e₁ (ρ₁ x v) = Alg.natActD cp j₁ b₁ x *ᵥ e₁ v)
    (he₂ : ∀ x v, e₂ (ρ₂ x v) = Alg.natActD cp j₂ b₂ x *ᵥ e₂ v)
    (he₃ : ∀ x v, e₃ (ρ₃ x v) = Alg.natActD cp j₃ b₃ x *ᵥ e₃ v)
    (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃)
    {N P : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃))}
    (hs : SQ (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) N P) (hne : N ≠ P) :
    ∃ φ, Emb (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) N P
      (pairingSub ρ₁ ρ₂ ρ₃) φ := by
  have := finiteDimensional_of hcp e₁
  have := finiteDimensional_of hcp e₂
  have := finiteDimensional_of hcp e₃
  have := natRep_nontrivial hcp hst e₁
  have := natRep_nontrivial hcp hst e₂
  have := natRep_nontrivial hcp hst e₃
  obtain ⟨π, hπP, hπ, hcomm⟩ := cube_proj h₁₂ h₁₃ h₂₃ (depOn_of he₁) (depOn_of he₂)
    (depOn_of he₃) (natRep_simple hcp hst he₁) (natRep_simple hcp hst he₂)
    (natRep_simple hcp hst he₃) P hs.invP
  rw [pairingSub_eq_bot_of_distinct hcp hst he₁ he₂ he₃ h₁₂ h₁₃ h₂₃]
  refine ⟨LinearMap.id - π, fun x hx => ?_, fun g x _ => ?_, ?_⟩
  · simp [hπ x hx]
  · have h := LinearMap.congr_fun (hcomm g) x
    simp only [mul_apply_eq_comp] at h
    simp [h]
  · obtain ⟨x, hxN, hxP⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hs.le (Ne.symm hne))
    refine ⟨x, hxN, fun h0 => hxP ?_⟩
    rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h0
    exact h0 ▸ hπP x

end Distinct

end GroupIso.W8Cubic
