/-
Vendored from AxiomMath/CFSG. Released under the Apache License 2.0 (the CFSG repository's
LICENSE file; the original file has no copyright header of its own).
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.SetTheory.Cardinal.ToNat

/-!
# Vendored from CFSG: reflexive sesquilinear forms and orthogonal complements

**Source.** https://github.com/AxiomMath/CFSG, commit
`965a0775e82217494217503621b843e1b0e1e337`, file `CFSG/LieType/BorelTits/FormFlag.lean`.
Apache License 2.0.

**Changes.**
* This copy retains the reflexive-form and orthogonal-complement declarations used for the
  Dickson invariant. It omits `β_sub_right`, `perp_bot`, `perp_top`, `le_perp_perp`,
  `perp_perp`, `IsTotallyIsotropic.sup_span` and the isotropic-flag machinery.
* The Lean module-system keywords (`module`, `public import`, `public section`, `@[expose]`) are
  removed; the import `CFSG.LieType.BorelTits.Flag` is replaced by the two Mathlib modules
  these declarations need (importing all of `Mathlib` would change elaboration downstream).
* This header and module docstring are added.
-/

namespace CFSG.LieType.BorelTits

universe u v

structure ReflForm (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] where
  σ : K ≃+* K
  β : V → V → K
  add_left : ∀ u u' v, β (u + u') v = β u v + β u' v
  smul_left : ∀ (c : K) u v, β (c • u) v = σ c * β u v
  add_right : ∀ u v v', β u (v + v') = β u v + β u v'
  smul_right : ∀ (c : K) u v, β u (c • v) = c * β u v
  refl : ∀ u v, β u v = 0 → β v u = 0
  nondeg : ∀ u, (∀ v, β u v = 0) → u = 0

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

namespace ReflForm

variable (F : ReflForm K V)

def perp (W : Submodule K V) : Submodule K V where
  carrier := {v | ∀ w ∈ W, F.β w v = 0}
  add_mem' := by
    intro a b ha hb w hw
    rw [F.add_right, ha w hw, hb w hw, add_zero]
  zero_mem' := by
    intro w _
    have := F.smul_right 0 w 0
    rwa [zero_smul, zero_mul] at this
  smul_mem' := by
    intro c a ha w hw
    rw [F.smul_right, ha w hw, mul_zero]

theorem mem_perp {W : Submodule K V} {v : V} : v ∈ F.perp W ↔ ∀ w ∈ W, F.β w v = 0 :=
  Iff.rfl

theorem β_zero_right (u : V) : F.β u 0 = 0 := by
  have := F.smul_right 0 u 0
  rwa [zero_smul, zero_mul] at this

theorem β_zero_left (v : V) : F.β 0 v = 0 := by
  have := F.smul_left 0 0 v
  rwa [zero_smul, map_zero, zero_mul] at this

theorem β_sub_left (u u' v : V) : F.β (u - u') v = F.β u v - F.β u' v := by
  have h := F.add_left (u - u') u' v
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem perp_antitone {W W' : Submodule K V} (h : W ≤ W') : F.perp W' ≤ F.perp W :=
  fun _ hv w hw => hv w (h hw)

theorem perp_sup (W W' : Submodule K V) : F.perp (W ⊔ W') = F.perp W ⊓ F.perp W' := by
  refine le_antisymm (le_inf (F.perp_antitone le_sup_left) (F.perp_antitone le_sup_right)) ?_
  rintro v ⟨hW, hW'⟩ _ hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
  rw [F.add_left, hW a ha, hW' b hb, add_zero]

theorem mem_perp_span_singleton {u v : V} : v ∈ F.perp (K ∙ u) ↔ F.β u v = 0 := by
  refine ⟨fun h => h u (Submodule.mem_span_singleton_self u), fun h w hw => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [F.smul_left, h, mul_zero]

def toDual : V →ₛₗ[(F.σ : K →+* K)] Module.Dual K V where
  toFun u :=
    { toFun := F.β u
      map_add' := F.add_right u
      map_smul' := fun c v => F.smul_right c u v }
  map_add' u u' := LinearMap.ext (F.add_left u u')
  map_smul' c u := LinearMap.ext (F.smul_left c u)

@[simp] theorem toDual_apply (u v : V) : F.toDual u v = F.β u v :=
  rfl

theorem toDual_injective : Function.Injective F.toDual := by
  intro u u' h
  refine sub_eq_zero.mp (F.nondeg _ fun v => ?_)
  rw [F.β_sub_left, ← F.toDual_apply, ← F.toDual_apply, h, sub_self]

theorem perp_eq_dualCoannihilator (W : Submodule K V) :
    F.perp W = (W.map F.toDual).dualCoannihilator := by
  ext v
  simp [mem_perp, Submodule.mem_dualCoannihilator]

theorem finrank_map_toDual (W : Submodule K V) :
    Module.finrank K (W.map F.toDual) = Module.finrank K W := by
  let j : W ≃+ W.map F.toDual := AddEquiv.ofBijective (F.toDual.submoduleMap W)
    ⟨fun a b hab => Subtype.ext (F.toDual_injective (congrArg Subtype.val hab)),
      fun ⟨_, w, hw, hx⟩ => ⟨⟨w, hw⟩, Subtype.ext hx⟩⟩
  have h := lift_rank_eq_of_equiv_equiv (F.σ : K → K) j F.σ.bijective fun c w =>
    (F.toDual.submoduleMap W).map_smulₛₗ c w
  have h' := congrArg Cardinal.toNat h
  simp only [Cardinal.toNat_lift] at h'
  exact h'.symm

theorem finrank_perp [FiniteDimensional K V] (W : Submodule K V) :
    Module.finrank K (F.perp W) + Module.finrank K W = Module.finrank K V := by
  rw [F.perp_eq_dualCoannihilator, ← F.finrank_map_toDual W, add_comm]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq _

def IsTotallyIsotropic (W : Submodule K V) : Prop :=
  W ≤ F.perp W

variable {F}

theorem IsTotallyIsotropic.mono {W W' : Submodule K V} (hW : F.IsTotallyIsotropic W)
    (h : W' ≤ W) : F.IsTotallyIsotropic W' :=
  h.trans (hW.trans (F.perp_antitone h))

end ReflForm

end CFSG.LieType.BorelTits
