import GroupIso.Prelim.AffineCocycle
import GroupIso.Prelim.Transporter
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Basic constructions for `GroupIso.ThreeTensor`

General helpers for §8 (`sec:tensor`) and its appendix (`app:tensor`). No
numbered result is stated here.

* `Tri k A₁ A₂ A₃ M`: the `M`-valued trilinear maps on `A₁ × A₂ × A₃`, the space
  `Z = Hom(A₁ ⊗ A₂ ⊗ A₃, M)` of `tensor:state`. In the recursion
  `M = F_p` with trivial action (`Tri k A₁ A₂ A₃ k`); a general `M` is kept for auxiliary value
  spaces.
* `triRep`: the induced action `(h·F)(a₁,a₂,a₃) = h_M F(h⁻¹a₁, h⁻¹a₂, h⁻¹a₃)`
  (`def:induced-tensor-quotient-action` with contragredient actions on the `A_i^*`).
* `repEquiv`: `ρ_h` as a linear equivalence.
* `finrank_biSup_eq_sum`: dimensions of independent families add up.
* `CosetSpec`: the coset output convention of `prelim:group-encoding` for an arbitrary group with a
  decoding relation, used for matrix-group outputs.
* `AffCocycle.mem_of_closure`: a cocycle condition modulo an invariant subspace that holds on
  generators holds on the whole group.
-/

namespace GroupIso.ThreeTensor

section Tri

variable (k : Type*) [CommRing k] (A₁ A₂ A₃ M : Type*) [AddCommGroup A₁] [Module k A₁]
  [AddCommGroup A₂] [Module k A₂] [AddCommGroup A₃] [Module k A₃] [AddCommGroup M] [Module k M]

/-- The `M`-valued trilinear maps on `A₁ × A₂ × A₃`. -/
abbrev Tri : Type _ := A₁ →ₗ[k] A₂ →ₗ[k] A₃ →ₗ[k] M

variable {k A₁ A₂ A₃ M}

/-- Pre- and post-composition of bilinear maps: `φ ↦ g ∘ φ(f₂ ·, f₃ ·)`. -/
def biMap (f₂ : A₂ →ₗ[k] A₂) (f₃ : A₃ →ₗ[k] A₃) (g : M →ₗ[k] M) :
    (A₂ →ₗ[k] A₃ →ₗ[k] M) →ₗ[k] (A₂ →ₗ[k] A₃ →ₗ[k] M) where
  toFun φ :=
    { toFun := fun b => g ∘ₗ φ (f₂ b) ∘ₗ f₃
      map_add' := fun b b' => by ext; simp
      map_smul' := fun c b => by ext; simp }
  map_add' φ ψ := by ext; simp
  map_smul' c φ := by ext; simp

/-- Pre- and post-composition of trilinear maps: `F ↦ g ∘ F(f₁ ·, f₂ ·, f₃ ·)`. -/
def triMap (f₁ : A₁ →ₗ[k] A₁) (f₂ : A₂ →ₗ[k] A₂) (f₃ : A₃ →ₗ[k] A₃) (g : M →ₗ[k] M) :
    Tri k A₁ A₂ A₃ M →ₗ[k] Tri k A₁ A₂ A₃ M where
  toFun F := biMap f₂ f₃ g ∘ₗ F ∘ₗ f₁
  map_add' F G := by ext; simp [biMap]
  map_smul' c F := by ext; simp [biMap]

@[simp] theorem triMap_apply (f₁ : A₁ →ₗ[k] A₁) (f₂ : A₂ →ₗ[k] A₂) (f₃ : A₃ →ₗ[k] A₃)
    (g : M →ₗ[k] M) (F : Tri k A₁ A₂ A₃ M) (a : A₁) (b : A₂) (c : A₃) :
    triMap f₁ f₂ f₃ g F a b c = g (F (f₁ a) (f₂ b) (f₃ c)) := rfl

variable {G : Type*} [Group G]

/-- The induced action of `G` on trilinear maps, from actions on the arguments and on the values:
`(h·F)(a₁,a₂,a₃) = h_M F(h⁻¹a₁, h⁻¹a₂, h⁻¹a₃)` (`tensor:state`). -/
def triRep (ρ₁ : Representation k G A₁) (ρ₂ : Representation k G A₂)
    (ρ₃ : Representation k G A₃) (ρM : Representation k G M) :
    Representation k G (Tri k A₁ A₂ A₃ M) where
  toFun h := triMap (ρ₁ h⁻¹) (ρ₂ h⁻¹) (ρ₃ h⁻¹) (ρM h)
  map_one' := by ext; simp
  map_mul' g h := by
    ext F a b c
    simp [mul_inv_rev, map_mul]

@[simp] theorem triRep_apply (ρ₁ : Representation k G A₁) (ρ₂ : Representation k G A₂)
    (ρ₃ : Representation k G A₃) (ρM : Representation k G M) (h : G) (F : Tri k A₁ A₂ A₃ M)
    (a : A₁) (b : A₂) (c : A₃) :
    triRep ρ₁ ρ₂ ρ₃ ρM h F a b c = ρM h (F (ρ₁ h⁻¹ a) (ρ₂ h⁻¹ b) (ρ₃ h⁻¹ c)) := rfl

end Tri

section Rep

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

theorem rep_inv_apply_self (ρ : Representation k G V) (h : G) (v : V) : ρ h⁻¹ (ρ h v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl

theorem rep_apply_inv_self (ρ : Representation k G V) (h : G) (v : V) : ρ h (ρ h⁻¹ v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl

/-- `ρ_h` as a linear equivalence. -/
def repEquiv (ρ : Representation k G V) (h : G) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap (ρ h) (ρ h⁻¹) (LinearMap.ext (rep_apply_inv_self ρ h))
    (LinearMap.ext (rep_inv_apply_self ρ h))

@[simp] theorem repEquiv_apply (ρ : Representation k G V) (h : G) (v : V) :
    repEquiv ρ h v = ρ h v := rfl

@[simp] theorem repEquiv_symm_apply (ρ : Representation k G V) (h : G) (v : V) :
    (repEquiv ρ h).symm v = ρ h⁻¹ v := rfl

end Rep

section Finrank

open Module

/-- The dimension of the sum of an independent family over a finite set is the sum of the
dimensions. -/
theorem finrank_biSup_eq_sum {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [DecidableEq ι] {p : ι → Submodule K V} (hp : iSupIndep p)
    (s : Finset ι) : finrank K ↥(⨆ i ∈ s, p i) = ∑ i ∈ s, finrank K (p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iSup_insert]
    have hd : Disjoint (p a) (⨆ i ∈ s, p i) := hp.disjoint_biSup (fun h => ha h)
    have := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ i ∈ s, p i)
    rw [hd.eq_bot, finrank_bot] at this
    omega

end Finrank

section Coset

/-- The coset output convention (`prelim:group-encoding`) for a subgroup `S` of an arbitrary group,
whose elements are encoded through a relation `R` (`R a g`: the code `a` denotes `g`). The answer
is `none` when `T ∩ S` is empty; otherwise a witness `w ∈ S ∩ T` and generators of
`{h ∈ S | w h ∈ T}`, the source stabilizer when `T` is a transporter. -/
def CosetSpec {G α : Type*} [Group G] (R : α → G → Prop) (S : Subgroup G) (T : Set G) :
    Option (α × List α) → Prop
  | none => ∀ h ∈ S, h ∉ T
  | some (w, gs) =>
    ∃ w' : G, R w w' ∧ w' ∈ S ∧ w' ∈ T ∧
      ∃ gs' : List G, List.Forall₂ R gs gs' ∧ (∀ g ∈ gs', g ∈ S) ∧
        ∀ h, h ∈ Subgroup.closure {g | g ∈ gs'} ↔ h ∈ S ∧ w' * h ∈ T

end Coset

section Cocycle

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]

/-- For a 1-cocycle `c` and an invariant subspace `J`, the elements with `c_h ∈ J` form a
subgroup. Hence the condition holds on all of `G` once it holds on generators (used for the
linear systems on generators in Step G6 and in `tensor:affine-direct-exits`, `tensor:G6`, `tensor:affine-direct-exits`). -/
def cocycleMemSubgroup {L : Representation k G W} {c : G → W} (hc : AffCocycle L c)
    (J : Submodule k W) (hJ : ∀ g, ∀ v ∈ J, L g v ∈ J) : Subgroup G where
  carrier := {h | c h ∈ J}
  one_mem' := by simp [hc.map_one]
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, hc a b]
    exact J.add_mem ha (hJ a _ hb)
  inv_mem' {a} ha := by
    have h0 : c a⁻¹ = -(L a⁻¹ (c a)) := by
      have := hc a⁻¹ a
      rw [inv_mul_cancel, hc.map_one] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    simp only [Set.mem_ofPred_eq, h0]
    exact J.neg_mem (hJ _ _ ha)

theorem AffCocycle.mem_of_closure {L : Representation k G W} {c : G → W} (hc : AffCocycle L c)
    (J : Submodule k W) (hJ : ∀ g, ∀ v ∈ J, L g v ∈ J) {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hgen : ∀ s ∈ S, c s ∈ J) (h : G) : c h ∈ J := by
  have : Subgroup.closure S ≤ cocycleMemSubgroup hc J hJ :=
    (Subgroup.closure_le _).2 fun s hs => hgen s hs
  exact this (hS ▸ Subgroup.mem_top h)

/-- The coboundary `h ↦ L_h b - b` is a cocycle; a cocycle that agrees with it on generators
agrees with it everywhere. -/
theorem AffCocycle.eq_coboundary_of_closure {L : Representation k G W} {c : G → W}
    (hc : AffCocycle L c) {S : Set G} (hS : Subgroup.closure S = ⊤) (b : W)
    (hgen : ∀ s ∈ S, c s = L s b - b) (h : G) : c h = L h b - b := by
  have hd : AffCocycle L (fun g => c g - (L g b - b)) := by
    intro g h
    simp only [hc g h, map_mul, mul_apply_eq_comp, map_sub]
    abel
  have := AffCocycle.mem_of_closure hd ⊥ (fun g v hv => by simp_all) hS
    (fun s hs => by simp [hgen s hs])
  simpa [sub_eq_zero] using this h

end Cocycle

end GroupIso.ThreeTensor
