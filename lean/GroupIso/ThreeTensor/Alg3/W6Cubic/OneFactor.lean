import GroupIso.ThreeTensor.Alg3.W6Cubic.Descent
import GroupIso.Classical.Pairing.Assembly
import GroupIso.Deg2.Cl2.Forms
import GroupIso.Deg2.Alg.State

/-!
# The twisted components of a prime-field cubic module of one factor

Inputs of `GroupIso.W5Cubic.fp_cubic_h1_one` (prime-field descent of `tensor:cubic-cohomology`
for one factor, `tensor:cubic-cohomology`). For a factor `G_j` of an
explicit central product (`def:explicit-classical-central-product`), with defining
field `K` and classical form `toClForm` (whose derived group is `G_j`,
`Deg2.Cl2.toClForm_derived`), the cover `∏ G_i` acts on `K^n` through its projection `piJ` to
`G_j`:

* `natActD_map_fr`: the `p^r`-th Frobenius twist of the natural or dual action `natActD` is the
  basic action `twistDualHom p n r b` of `tensor:cubic-cohomology` (the module `V^{[r]}` or its
  dual), so a natural or dual module of the cover satisfies the twist hypothesis of
  `W6Cubic.h1_descent` with `τ(r) = oneRep (r, b) ∘ piJ` (`twist_slot`);
* `comp_cubic_h1`: `H^1(∏ G_i, T/J(T)) = 0` for every component
  `V^{[0]} ⊗_K V^{[r]} ⊗_K V^{[s]}`, from the defining-field one-factor statement
  `GroupIso.Classical.tensor_cubic_one_factor` (`tensor:cubic-cohomology`), transported along
  `G_j ≅ (toClForm).derived` and inflated from the factor (`cubicVanish_comp_eval`).
-/

namespace GroupIso.W6Cubic

open GroupIso.Classical GroupIso.Deg2 Matrix
open scoped TensorProduct

/-! ### Pulling back the cubic quotient statement -/

section Pullback

variable {k G : Type} [Field k] [Group G] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]

theorem cubeRep_comp {H : Type} [Group H] (ψ : H →* G) (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃) (g : H) :
    cubeRep (ρ₁.comp ψ) (ρ₂.comp ψ) (ρ₃.comp ψ) g = cubeRep ρ₁ ρ₂ ρ₃ (ψ g) := rfl

/-- `CubicVanish` pulls back along a group isomorphism. -/
theorem cubicVanish_comp_mulEquiv {H : Type} [Group H] (φ : H ≃* G)
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    (h : CubicVanish ρ₁ ρ₂ ρ₃) :
    CubicVanish (ρ₁.comp φ.toMonoidHom) (ρ₂.comp φ.toMonoidHom) (ρ₃.comp φ.toMonoidHom) := by
  unfold CubicVanish
  rw [pairingSub_comp_surj _ φ.surjective]
  refine ⟨h0QuotZero_comp_of_surj _ _ φ.surjective h.1, ?_⟩
  intro c hcN hc
  obtain ⟨b, hbN, hb⟩ := h.2 (fun g => c (φ.symm g)) (fun g => hcN _) fun g g' => by
    have := hc (φ.symm g) (φ.symm g')
    rw [cubeRep_comp, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, ← map_mul] at this
    exact this
  refine ⟨b, hbN, fun g => ?_⟩
  have := hb (φ g)
  rw [MulEquiv.symm_apply_apply] at this
  rw [cubeRep_comp]
  exact this

end Pullback

/-! ### Frobenius twists of the natural and dual actions -/

section Twist

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

/-- The basic action `twistDualHom p n r b` is the `p^r`-th Frobenius twist of `g` (`b = false`)
or of `g^{-t}` (`b = true`). -/
theorem twistDualHom_val (r : ℕ) (b : Bool) (g : GL (Fin n) K) :
    ((twistDualHom p n r b g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (if b then ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
        else (g : Matrix (Fin n) (Fin n) K)).map (fr p r) := by
  cases b
  · rfl
  · simp only [twistDualHom, MonoidHom.coe_comp, Function.comp_apply, dualHom,
      MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte]
    rw [← map_inv, Matrix.transpose_map]
    rfl

end Twist

section Factor

variable {cp : CentralProductPres} {j : cp.ι} [Fact (cp.factors[j]).field.p.Prime]
  [Fact (Irreducible (cp.factors[j]).field.toPoly)]
  [CharP (cp.factors[j]).K (cp.factors[j]).field.p]

/-- The projection of the cover `∏ G_i` onto the derived group of the classical form of the
factor `j`. -/
noncomputable def piJ (hd : (Cl2.toClForm (cp.factors[j])).derived = (cp.factors[j]).group) :
    cp.Cover →* (Cl2.toClForm (cp.factors[j])).derived :=
  (MulEquiv.subgroupCongr hd.symm).toMonoidHom.comp
    (Pi.evalMonoidHom (fun i : cp.ι => ↥(cp.factors[i]).group) j)

theorem piJ_val (hd : (Cl2.toClForm (cp.factors[j])).derived = (cp.factors[j]).group)
    (x : cp.Cover) : ((piJ hd x : (Cl2.toClForm (cp.factors[j])).derived) :
      GL (Fin (cp.factors[j]).n) (cp.factors[j]).K) = (x j : GL _ _) := rfl


/-- The twisted actions on a component: `oneRep (r, b)` through `piJ`. -/
noncomputable abbrev slotTw (hd : (Cl2.toClForm (cp.factors[j])).derived = (cp.factors[j]).group) (b : Bool) (r : ℕ) :
    Representation (cp.factors[j]).K cp.Cover (Fin (cp.factors[j]).n → (cp.factors[j]).K) :=
  (oneRep (cp.factors[j]).field.p (Cl2.toClForm (cp.factors[j])) (r, b)).comp (piJ hd)

/-- The Frobenius twist of the natural or dual action of the cover. -/
theorem natActD_map_fr (hd : (Cl2.toClForm (cp.factors[j])).derived = (cp.factors[j]).group)
    (b : Bool) (r : ℕ) (x : cp.Cover) (w : Fin (cp.factors[j]).n → (cp.factors[j]).K) :
    fv (cp.factors[j]).field.p r (Alg.natActD cp j b x *ᵥ w) =
      slotTw hd b r x (fv (cp.factors[j]).field.p r w) := by
  rw [fv_mulVec]
  simp only [slotTw, oneRep, MonoidHom.coe_comp, Function.comp_apply, matRep_apply,
    Subgroup.coe_subtype, piJ_val, twistDualHom_val, Alg.natActD]

/-- **A natural or dual module of the cover satisfies the twist hypothesis.** -/
theorem twist_slot (hd : (Cl2.toClForm (cp.factors[j])).derived = (cp.factors[j]).group)
    {V : Type} [AddCommGroup V] [Module (ZMod (cp.factors[j]).field.p) V]
    (ρ : Representation (ZMod (cp.factors[j]).field.p) cp.Cover V)
    (b : Bool) (e : V ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K))
    (he : ∀ x v, e (ρ x v) = Alg.natActD cp j b x *ᵥ e v) (r : ℕ) (x : cp.Cover) (v : V) :
    fv (cp.factors[j]).field.p r (e (ρ x v)) = slotTw hd b r x (fv (cp.factors[j]).field.p r (e v)) := by
  rw [he, natActD_map_fr]

variable [Fintype (cp.factors[j]).K]

/-- **`H^1(∏ G_i, T/J(T)) = 0` for a twisted component of one factor**, from
`tensor_cubic_one_factor` (`tensor:cubic-cohomology`). -/
theorem comp_cubic_h1 (hd : (Cl2.toClForm (cp.factors[j])).derived = (cp.factors[j]).group)
    (hV : (Cl2.toClForm (cp.factors[j])).Valid) (hS : (Cl2.toClForm (cp.factors[j])).Stable)
    (b₁ b₂ b₃ : Bool) (r s : ℕ) :
    H1QuotZero (cubeRep (slotTw hd b₁ 0) (slotTw hd b₂ r) (slotTw hd b₃ s)) ⊤
      (pairingSub (slotTw hd b₁ 0) (slotTw hd b₂ r) (slotTw hd b₃ s)).toAddSubgroup := by
  have h := tensor_cubic_one_factor (p := (cp.factors[j]).field.p) (Cl2.toClForm (cp.factors[j])) hV hS (0, b₁)
    (r, b₂) (s, b₃)
  have h' := cubicVanish_comp_eval (H := fun i : cp.ι => ↥(cp.factors[i]).group) j _ _ _
    (cubicVanish_comp_mulEquiv (MulEquiv.subgroupCongr hd.symm) _ _ _ h)
  exact h'.2

end Factor

end GroupIso.W6Cubic
