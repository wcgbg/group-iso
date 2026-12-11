import GroupIso.Prelim.RestrictionAverage
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# Injectivity of restriction, for coefficients given as a subquotient

`group:restriction-sylow-subgroup`: for a Sylow subgroup `S` of `Q`, restriction `H^j(Q, B) → H^j(S, B)` is
injective (`group:restriction-average`, `GroupIso.group_restriction_average_one`, `_two`, for
`j = 1, 2`). The instances of `group:cohomology-problem` present `B = N_B / P_B` as a subquotient
of a representation `V` of `Q`, and represent classes by `N_B`-valued cochains that are cocycles
modulo `P_B`. This file restates the injectivity in these terms.

* `Coef NB PB`: the quotient `N_B / P_B`, with the action of `G` induced by a representation that
  preserves `N_B` and `P_B` (`coefAction`, `smul_mk`).
* `res_inj_one`: an `N_B`-valued `1`-cocycle modulo `P_B` on `G` whose restriction to `S` is a
  coboundary modulo `P_B` (`s ↦ s b - b`, `b ∈ N_B`) is a coboundary modulo `P_B`.
* `res_inj_two`: the same in degree two, with coboundaries `(g, h) ↦ g u(h) - u(g h) + u(g)` of
  `N_B`-valued functions `u`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg5

open groupCohomology

variable {G V : Type*} [Group G] [AddCommGroup V] {p : ℕ} [Module (ZMod p) V]

/-- `P_B` as a subspace of `N_B`. -/
abbrev PBN (NB PB : Submodule (ZMod p) V) : Submodule (ZMod p) NB := PB.comap NB.subtype

/-- The coefficient module `B = N_B / P_B`. -/
abbrev Coef (NB PB : Submodule (ZMod p) V) : Type _ := NB ⧸ PBN NB PB

section Action

variable (L : Representation (ZMod p) G V) {NB PB : Submodule (ZMod p) V}
  (hN : ∀ g, ∀ v ∈ NB, L g v ∈ NB) (hP : ∀ g, ∀ v ∈ PB, L g v ∈ PB)

/-- The action of `g` on `N_B`. -/
def actN (g : G) : NB →ₗ[ZMod p] NB := (L g).restrict (hN g)

/-- The action of `g` on `N_B / P_B`. -/
def actB (g : G) : Coef NB PB →ₗ[ZMod p] Coef NB PB :=
  (PBN NB PB).mapQ (PBN NB PB) (actN L hN g) fun v hv => hP g v hv

theorem actB_mk (g : G) (v : NB) :
    actB L hN hP g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (actN L hN g v) := rfl

/-- The action of `G` on `N_B / P_B`, as a homomorphism. -/
def homB : G →* Module.End (ZMod p) (Coef NB PB) where
  toFun := actB L hN hP
  map_one' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, actB_mk,
      one_apply_eq_self]
    congr 1
    exact Subtype.ext (by simp [actN, LinearMap.restrict_apply])
  map_mul' g h := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, actB_mk,
      mul_apply_eq_comp]
    congr 1
    exact Subtype.ext (by simp [actN, LinearMap.restrict_apply, map_mul])

/-- The action of `G` on `N_B / P_B`. -/
abbrev coefAction : DistribMulAction G (Coef NB PB) :=
  DistribMulAction.compHom _ (homB L hN hP)

theorem smul_mk (g : G) (v : NB) :
    (letI := coefAction L hN hP; g • (Submodule.Quotient.mk v : Coef NB PB)) =
      Submodule.Quotient.mk ⟨L g v, hN g v v.2⟩ := rfl

theorem mk_eq_mk_iff {v w : NB} :
    (Submodule.Quotient.mk v : Coef NB PB) = Submodule.Quotient.mk w ↔ (v : V) - w ∈ PB := by
  rw [Submodule.Quotient.eq]
  rfl

end Action

/-! ### Injectivity -/

section Inj

variable [hp : Fact p.Prime] (L : Representation (ZMod p) G V) {NB PB : Submodule (ZMod p) V}
  (hN : ∀ g, ∀ v ∈ NB, L g v ∈ NB) (hP : ∀ g, ∀ v ∈ PB, L g v ∈ PB)
  (S : Subgroup G) (hS : S.index.Coprime p)

include hN hP hS in
/-- **Restriction is injective in degree one**, modulo `P_B`. -/
theorem res_inj_one {F : G → V} (hFN : ∀ g, F g ∈ NB)
    (hFc : ∀ g h, L g (F h) - F (g * h) + F g ∈ PB)
    (hres : ∃ b ∈ NB, ∀ s ∈ S, F s - (L s b - b) ∈ PB) :
    ∃ b ∈ NB, ∀ g, F g - (L g b - b) ∈ PB := by
  let _ := coefAction L hN hP
  set z : G → Coef NB PB := fun g => Submodule.Quotient.mk ⟨F g, hFN g⟩
  have hz : IsCocycle₁ z := by
    intro g h
    simp only [z, smul_mk, ← Submodule.Quotient.mk_add, mk_eq_mk_iff, Submodule.coe_add]
    have := neg_mem (hFc g h)
    convert this using 1
    abel
  obtain ⟨b, hb, hbS⟩ := hres
  have hzS : IsCoboundary₁ fun s : S => z s := by
    refine ⟨Submodule.Quotient.mk ⟨b, hb⟩, fun s => ?_⟩
    rw [Subgroup.smul_def, smul_mk, ← Submodule.Quotient.mk_sub, mk_eq_mk_iff]
    have := neg_mem (hbS s s.2)
    convert this using 1
    simp only [Submodule.coe_sub]
    abel
  obtain ⟨x, hx⟩ := group_restriction_average_one (p := p) S hS hz hzS
  obtain ⟨b', rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨b', b'.2, fun g => ?_⟩
  have h := hx g
  rw [smul_mk, ← Submodule.Quotient.mk_sub, mk_eq_mk_iff] at h
  have := neg_mem h
  convert this using 1
  simp only [Submodule.coe_sub]
  abel

include hN hP hS in
/-- **Restriction is injective in degree two**, modulo `P_B`. -/
theorem res_inj_two {F : G → G → V} (hFN : ∀ g h, F g h ∈ NB)
    (hFc : ∀ g h k, L g (F h k) - F (g * h) k + F g (h * k) - F g h ∈ PB)
    (hres : ∃ u : S → V, (∀ s, u s ∈ NB) ∧
      ∀ s t : S, F s t - (L s (u t) - u (s * t) + u s) ∈ PB) :
    ∃ u : G → V, (∀ g, u g ∈ NB) ∧ ∀ g h, F g h - (L g (u h) - u (g * h) + u g) ∈ PB := by
  let _ := coefAction L hN hP
  set f : G × G → Coef NB PB := fun x => Submodule.Quotient.mk ⟨F x.1 x.2, hFN x.1 x.2⟩
  have hf : IsCocycle₂ f := by
    intro g h k
    simp only [f, smul_mk, ← Submodule.Quotient.mk_add, mk_eq_mk_iff, Submodule.coe_add]
    have := neg_mem (hFc g h k)
    convert this using 1
    abel
  obtain ⟨u, hu, huS⟩ := hres
  have hfS : IsCoboundary₂ fun x : S × S => f (x.1, x.2) := by
    refine ⟨fun s => Submodule.Quotient.mk ⟨u s, hu s⟩, fun s t => ?_⟩
    rw [Subgroup.smul_def, smul_mk, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add,
      mk_eq_mk_iff]
    have := neg_mem (huS s t)
    convert this using 1
    simp only [Submodule.coe_sub, Submodule.coe_add]
    abel
  obtain ⟨x, hx⟩ := group_restriction_average_two (p := p) S hS hf hfS
  set w : G → NB := fun g => Function.surjInv (Submodule.Quotient.mk_surjective _) (x g)
  have hw : ∀ g, (Submodule.Quotient.mk (w g) : Coef NB PB) = x g := fun g =>
    Function.surjInv_eq (Submodule.Quotient.mk_surjective _) (x g)
  refine ⟨fun g => w g, fun g => (w g).2, fun g h => ?_⟩
  have e := hx g h
  rw [← hw, ← hw, ← hw, smul_mk, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add,
    mk_eq_mk_iff] at e
  have := neg_mem e
  convert this using 1
  simp only [Submodule.coe_sub, Submodule.coe_add]
  abel

end Inj

end GroupIso.GroupIsoSec.CohomAlg5
