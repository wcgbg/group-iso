import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Module extensions and 1-cocycles

`prelim:module-extensions` ("Module (representation) extensions and cohomology") and `transport:observation`
(Fact `transport:observation`).

The setting: `ρ` is a representation of `G` on `U`, `ρW` one on `W`, and `q : U → W` is an
equivariant surjection (the quotient by `V = ker q`). A linear section `s` of `q` defines

  `γ^s_h = ρ_h ∘ s ∘ ρW_{h⁻¹} - s : W → U`,

whose values lie in `V = ker q` (`gamma_comp`). With the action
`h · φ = ρ_h ∘ φ ∘ ρW_{h⁻¹}` on `Hom(W, U)`:

* `gamma_mul`: `γ^s` is a 1-cocycle;
* `gamma_add`: changing the section by `t : W → V` adds the coboundary `h · t - t`;
* `gamma_eq_zero_iff`: `s` is equivariant exactly when `γ^s = 0`;
* `exists_equivariant_section_iff`: the extension splits exactly when `γ^s` is a coboundary.
-/

namespace GroupIso

variable {k G U W : Type*} [CommRing k] [Group G] [AddCommGroup U] [Module k U]
  [AddCommGroup W] [Module k W]

section Gamma

variable (ρ : Representation k G U) (ρW : Representation k G W)

/-- The action `h · φ = ρ_h ∘ φ ∘ ρW_{h⁻¹}` on linear maps `W → U`. -/
def homAct (h : G) (φ : W →ₗ[k] U) : W →ₗ[k] U := ρ h ∘ₗ φ ∘ₗ ρW h⁻¹

/-- The 1-cocycle `γ^s_h = ρ_h ∘ s ∘ ρW_{h⁻¹} - s` of a linear section `s` (`prelim:module-extension-cocycles`). -/
def gamma (s : W →ₗ[k] U) (h : G) : W →ₗ[k] U := homAct ρ ρW h s - s

variable {ρ ρW}

theorem homAct_mul (g h : G) (φ : W →ₗ[k] U) :
    homAct ρ ρW (g * h) φ = homAct ρ ρW g (homAct ρ ρW h φ) := by
  ext w
  simp [homAct, map_mul, mul_inv_rev]

theorem homAct_sub (h : G) (φ ψ : W →ₗ[k] U) :
    homAct ρ ρW h (φ - ψ) = homAct ρ ρW h φ - homAct ρ ρW h ψ := by
  ext w; simp [homAct]

theorem homAct_add (h : G) (φ ψ : W →ₗ[k] U) :
    homAct ρ ρW h (φ + ψ) = homAct ρ ρW h φ + homAct ρ ρW h ψ := by
  ext w; simp [homAct]

/-- **The 1-cocycle identity** `γ^s_{gh} = γ^s_g + g · γ^s_h` (`prelim:module-extension-cocycles`). -/
theorem gamma_mul (s : W →ₗ[k] U) (g h : G) :
    gamma ρ ρW s (g * h) = gamma ρ ρW s g + homAct ρ ρW g (gamma ρ ρW s h) := by
  simp only [gamma, homAct_sub, homAct_mul]; abel

/-- Changing the section by `t` adds the coboundary `h · t - t` (`prelim:module-extension-cocycles`). -/
theorem gamma_add (s t : W →ₗ[k] U) (h : G) :
    gamma ρ ρW (s + t) h = gamma ρ ρW s h + (homAct ρ ρW h t - t) := by
  simp only [gamma, homAct_add]; abel

/-- The section `s` is equivariant exactly when `γ^s = 0`. -/
theorem gamma_eq_zero_iff (s : W →ₗ[k] U) :
    (∀ h, gamma ρ ρW s h = 0) ↔ ∀ h, ρ h ∘ₗ s = s ∘ₗ ρW h := by
  constructor
  · intro H h
    have := congrArg (· ∘ₗ ρW h) (sub_eq_zero.1 (H h))
    ext w
    simpa [homAct, ← mul_apply_eq_comp, ← map_mul] using congrArg (· w) this
  · intro H h
    rw [gamma, sub_eq_zero]
    ext w
    simp only [homAct, LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (ρ h) s, H h, LinearMap.comp_apply, ← mul_apply_eq_comp,
      ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

variable (q : U →ₗ[k] W) (hq : ∀ h, q ∘ₗ ρ h = ρW h ∘ₗ q)
include hq

/-- The values of `γ^s` lie in `V = ker q`. -/
theorem gamma_comp (s : W →ₗ[k] U) (hs : q ∘ₗ s = LinearMap.id) (h : G) :
    q ∘ₗ gamma ρ ρW s h = 0 := by
  ext w
  have e : q (ρ h (s (ρW h⁻¹ w))) = w := by
    rw [← LinearMap.comp_apply q (ρ h), hq h, LinearMap.comp_apply, ← LinearMap.comp_apply q s,
      hs, LinearMap.id_apply, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]
  have e' : q (s w) = w := by rw [← LinearMap.comp_apply q s, hs, LinearMap.id_apply]
  simp [gamma, homAct, e, e']

omit hq in
/-- **Splitting criterion** (`prelim:module-extensions`, `prelim:module-extension-cocycles`): the extension has an equivariant linear
section exactly when `γ^s` is a coboundary `h ↦ h · t - t` with `t : W → V`. -/
theorem exists_equivariant_section_iff (s : W →ₗ[k] U) (hs : q ∘ₗ s = LinearMap.id) :
    (∃ s' : W →ₗ[k] U, q ∘ₗ s' = LinearMap.id ∧ ∀ h, ρ h ∘ₗ s' = s' ∘ₗ ρW h) ↔
      ∃ t : W →ₗ[k] U, q ∘ₗ t = 0 ∧ ∀ h, gamma ρ ρW s h = t - homAct ρ ρW h t := by
  constructor
  · rintro ⟨s', hs', heq⟩
    refine ⟨s' - s, by rw [LinearMap.comp_sub, hs, hs', sub_self], fun h => ?_⟩
    have h0 := (gamma_eq_zero_iff s').2 heq h
    have := gamma_add (ρ := ρ) (ρW := ρW) s (s' - s) h
    rw [add_sub_cancel, h0] at this
    rw [eq_comm] at this
    calc gamma ρ ρW s h = gamma ρ ρW s h + (homAct ρ ρW h (s' - s) - (s' - s)) +
          ((s' - s) - homAct ρ ρW h (s' - s)) := by abel
      _ = _ := by rw [this, zero_add]
  · rintro ⟨t, ht, hγ⟩
    refine ⟨s + t, by rw [LinearMap.comp_add, hs, ht, add_zero], ?_⟩
    rw [← gamma_eq_zero_iff]
    intro h
    rw [gamma_add, hγ]; abel

end Gamma

/-- **`transport:observation`**, the kernel computation: for a linear map
`φ` and a submodule `V`, the kernel of `U → φ(U)/φ(V)` is `V + ker φ`, and the image of
`ker φ` in `U/V` is `(ker φ)/(V ∩ ker φ)`. -/
theorem observation_ker {U' : Type*} [AddCommGroup U'] [Module k U'] (φ : U →ₗ[k] U')
    (V : Submodule k U) :
    (V.map φ).comap φ = V ⊔ LinearMap.ker φ ∧
      LinearMap.ker ((V.mkQ).comp (LinearMap.ker φ).subtype) =
        (V ⊓ LinearMap.ker φ).comap (LinearMap.ker φ).subtype := by
  refine ⟨Submodule.comap_map_eq φ V, ?_⟩
  ext ⟨u, hu⟩
  simp

end GroupIso
