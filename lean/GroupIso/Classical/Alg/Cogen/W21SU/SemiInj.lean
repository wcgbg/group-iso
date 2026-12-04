import GroupIso.Classical.Alg.Cogen.W21SU.BlockGlue
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Semisimple modules are injective over their enveloping algebra

A helper for `W21CogenSU.su_std_models` (`family:combined-characteristic-two-action`: "scalar restriction preserves
semisimplicity"; `family:binary-adjoint`, `family:binary-images`: the semisimple blocks of `family:binary-images`
are injective over their algebras), namespace `GroupIso.W21CogenSU`.

Let `ρA` act on a finite abelian group `W_A` such that every invariant subgroup has an invariant
complement (`IsSSRep`). Then every module `U` on which the relations of `ρA` hold is semisimple:
a cyclic submodule `ℤ[G] u` is a quotient of `ℤ[G]/Ann(W_A)`, which embeds into the finite power
`W_A^{W_A}` (`r ↦ (r w)_w`). Hence every invariant `U₀ ≤ U` has an invariant complement, and a map
`U₀ → N/P` extends by zero on it: every subquotient `N/P` is injective over the enveloping algebra
of `ρA` (`isAInjective_of_ss`). A representation acting coordinatewise on a finite product of
semisimple representations is semisimple (`isSSRep_pi`).

* `IsSSRep`, `isSemisimpleModule_of_ss`, `ss_of_isSemisimpleModule`;
* `isAInjective_of_ss`;
* `isSSRep_pi`.

All proved; no citation.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical

section SS

variable {G : Type*} [Group G]

/-- Every invariant subgroup has an invariant complement (a semisimple `F_p[G]`-module). -/
def IsSSRep {W : Type*} [AddCommGroup W] (ρ : Representation ℤ G W) : Prop :=
  ∀ X : AddSubgroup W, IsInv ρ X → ∃ Y : AddSubgroup W, IsInv ρ Y ∧ X ⊓ Y = ⊥ ∧ X ⊔ Y = ⊤

variable {W : Type*} [AddCommGroup W] (ρ : Representation ℤ G W)

/-- An invariant subgroup, as a `ℤ[G]`-submodule of `ρ.asModule`. -/
def subOf (X : AddSubgroup W) (hX : IsInv ρ X) :
    Submodule (MonoidAlgebra ℤ G) ρ.asModule where
  carrier := {x | ρ.asModuleEquiv x ∈ X}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    exact X.add_mem ha hb
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact X.zero_mem
  smul_mem' r x hx := by
    simp only [Set.mem_ofPred_eq, Representation.asModuleEquiv_map_smul] at hx ⊢
    exact W20CogenSU.asAlg_apply_mem ρ hX r hx

/-- A `ℤ[G]`-submodule of `ρ.asModule`, as an additive subgroup of `W`. -/
def addOf (S : Submodule (MonoidAlgebra ℤ G) ρ.asModule) : AddSubgroup W where
  carrier := {x | ρ.asModuleEquiv.symm x ∈ S}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    exact S.add_mem ha hb
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact S.zero_mem
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, map_neg] at ha ⊢
    exact S.neg_mem ha

theorem isInv_addOf (S : Submodule (MonoidAlgebra ℤ G) ρ.asModule) : IsInv ρ (addOf ρ S) := by
  intro g x hx
  change ρ.asModuleEquiv.symm (ρ g x) ∈ S
  rw [Representation.asModuleEquiv_symm_map_rho]
  exact S.smul_mem _ hx

theorem mem_addOf {S : Submodule (MonoidAlgebra ℤ G) ρ.asModule} {x : W} :
    x ∈ addOf ρ S ↔ ρ.asModuleEquiv.symm x ∈ S := Iff.rfl

theorem mem_subOf {X : AddSubgroup W} {hX : IsInv ρ X} {x : ρ.asModule} :
    x ∈ subOf ρ X hX ↔ ρ.asModuleEquiv x ∈ X := Iff.rfl

/-- `IsSSRep` makes `ρ.asModule` a semisimple `ℤ[G]`-module. -/
theorem isSemisimpleModule_of_ss (h : IsSSRep ρ) :
    IsSemisimpleModule (MonoidAlgebra ℤ G) ρ.asModule := by
  refine (isSemisimpleModule_iff _ _).2 ⟨fun S => ?_⟩
  obtain ⟨Y, hY, h1, h2⟩ := h (addOf ρ S) (isInv_addOf ρ S)
  refine ⟨subOf ρ Y hY, ?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x ⟨hxS, hxY⟩
    have hx : ρ.asModuleEquiv x ∈ addOf ρ S ⊓ Y :=
      ⟨(mem_addOf ρ).2 (by rw [LinearEquiv.symm_apply_apply]; exact hxS), hxY⟩
    rw [h1, AddSubgroup.mem_bot] at hx
    rw [Submodule.mem_bot]
    simpa using hx
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : ρ.asModuleEquiv x ∈ addOf ρ S ⊔ Y := by rw [h2]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.1 hx
    have e : x = ρ.asModuleEquiv.symm a + ρ.asModuleEquiv.symm b := by
      rw [← map_add, hab, LinearEquiv.symm_apply_apply]
    rw [e]
    refine Submodule.add_mem_sup ha ?_
    rw [mem_subOf, LinearEquiv.apply_symm_apply]
    exact hb

/-- A semisimple `ℤ[G]`-module `ρ.asModule` gives `IsSSRep`. -/
theorem ss_of_isSemisimpleModule [h : IsSemisimpleModule (MonoidAlgebra ℤ G) ρ.asModule] :
    IsSSRep ρ := by
  intro X hX
  obtain ⟨C, hC⟩ := exists_isCompl (subOf ρ X hX)
  refine ⟨addOf ρ C, isInv_addOf ρ C, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x ⟨hxX, hxC⟩
    have h0 := hC.1
    rw [disjoint_iff, eq_bot_iff] at h0
    have : ρ.asModuleEquiv.symm x ∈ subOf ρ X hX ⊓ C :=
      ⟨(mem_subOf ρ).2 (by rw [LinearEquiv.apply_symm_apply]; exact hxX), hxC⟩
    have := h0 this
    rw [Submodule.mem_bot] at this
    rw [AddSubgroup.mem_bot]
    simpa using this
  · rw [eq_top_iff]
    intro x _
    have hx : ρ.asModuleEquiv.symm x ∈ subOf ρ X hX ⊔ C := by
      rw [codisjoint_iff.1 hC.2]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
    have e : x = ρ.asModuleEquiv a + ρ.asModuleEquiv b := by
      rw [← map_add, hab, LinearEquiv.apply_symm_apply]
    rw [e]
    refine AddSubgroup.add_mem_sup ha ?_
    rw [mem_addOf, LinearEquiv.symm_apply_apply]
    exact hb

/-- **A semisimple module is injective over its enveloping algebra**: if the finite module `W_A`
of `ρA` is semisimple, every subquotient of every representation is injective over the enveloping
algebra of `ρA` (every module of that algebra is semisimple, so maps extend by zero on a
complement). -/
theorem isAInjective_of_ss {WA : Type*} [AddCommGroup WA] [Finite WA]
    (ρA : Representation ℤ G WA) (hss : IsSSRep ρA) (ρ' : Representation ℤ G W)
    (N P : AddSubgroup W) : IsAInjective ρA ρ' N P := by
  classical
  intro U _ σ hrel U₀ hU₀ f hfN hfeq
  have hWA : IsSemisimpleModule (MonoidAlgebra ℤ G) ρA.asModule :=
    isSemisimpleModule_of_ss ρA hss
  have : Finite ρA.asModule := ‹Finite WA›
  -- `r ↦ (r w)_w`
  let θ : MonoidAlgebra ℤ G →ₗ[MonoidAlgebra ℤ G] (ρA.asModule → ρA.asModule) :=
    LinearMap.pi fun w => LinearMap.toSpanSingleton (MonoidAlgebra ℤ G) ρA.asModule w
  have hU : IsSemisimpleModule (MonoidAlgebra ℤ G) σ.asModule := by
    refine isSemisimpleModule_of_isSemisimpleModule_submodule'
      (p := fun u => LinearMap.range (LinearMap.toSpanSingleton (MonoidAlgebra ℤ G) σ.asModule u))
      (fun u => ?_) ?_
    · have hker : LinearMap.ker θ ≤
          LinearMap.ker (LinearMap.toSpanSingleton (MonoidAlgebra ℤ G) σ.asModule u) := by
        intro r hr
        have h0 : ρA.asAlgebraHom r = 0 := by
          refine LinearMap.ext fun w => ?_
          have := congrFun hr (ρA.asModuleEquiv.symm w)
          have e := Representation.asModuleEquiv_map_smul ρA r (ρA.asModuleEquiv.symm w)
          rw [LinearEquiv.apply_symm_apply] at e
          rw [LinearMap.zero_apply, ← e]
          change ρA.asModuleEquiv (r • ρA.asModuleEquiv.symm w) = 0
          rw [show r • ρA.asModuleEquiv.symm w = 0 from this, map_zero]
        have h1 := W20CogenSU.asAlg_rel ρA σ hrel r h0
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        apply σ.asModuleEquiv.injective
        rw [Representation.asModuleEquiv_map_smul, h1, LinearMap.zero_apply, map_zero]
      have : IsSemisimpleModule (MonoidAlgebra ℤ G) (MonoidAlgebra ℤ G ⧸ LinearMap.ker θ) :=
        IsSemisimpleModule.congr θ.quotKerEquivRange
      have := IsSemisimpleModule.range ((LinearMap.ker θ).liftQ _ hker)
      rwa [Submodule.range_liftQ] at this
    · refine eq_top_iff.2 fun u _ => Submodule.mem_iSup_of_mem u ⟨1, ?_⟩
      rw [LinearMap.toSpanSingleton_apply, one_smul]
  set S : Submodule (MonoidAlgebra ℤ G) σ.asModule := subOf σ U₀ hU₀ with hSdef
  obtain ⟨C, hC⟩ := exists_isCompl S
  let π : σ.asModule →ₗ[MonoidAlgebra ℤ G] S := Submodule.projectionOnto S C hC
  let q : U →+ U :=
    { toFun := fun u => σ.asModuleEquiv (π (σ.asModuleEquiv.symm u) : σ.asModule)
      map_zero' := by simp
      map_add' := fun u v => by simp }
  have hq0 : ∀ u, q u ∈ U₀ := fun u => (π (σ.asModuleEquiv.symm u)).2
  have hqU : ∀ u ∈ U₀, q u = u := by
    intro u hu
    have hmem : σ.asModuleEquiv.symm u ∈ S := by
      rw [mem_subOf, LinearEquiv.apply_symm_apply]; exact hu
    have hp : S.projectionOnto C hC (σ.asModuleEquiv.symm u) = ⟨_, hmem⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨_, hmem⟩
    change σ.asModuleEquiv (S.projectionOnto C hC (σ.asModuleEquiv.symm u) : σ.asModule) = u
    rw [hp, LinearEquiv.apply_symm_apply]
  have hqg : ∀ g u, q (σ g u) = σ g (q u) := by
    intro g u
    change σ.asModuleEquiv (π (σ.asModuleEquiv.symm (σ g u)) : σ.asModule) =
      σ g (σ.asModuleEquiv (π (σ.asModuleEquiv.symm u) : σ.asModule))
    rw [Representation.asModuleEquiv_symm_map_rho, map_smul, Submodule.coe_smul,
      Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  refine ⟨f.comp q, fun u => hfN _ (hq0 u), fun g u => ?_, fun u hu => ?_⟩
  · simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [hqg]
    exact hfeq g _ (hq0 u)
  · simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [hqU u hu, sub_self]
    exact P.zero_mem

/-- The action of `ℤ[G]` on a coordinatewise representation is coordinatewise. -/
theorem asAlg_pi {ι V : Type*} [AddCommGroup V] (R : Representation ℤ G (ι → V))
    (Ri : ι → Representation ℤ G V) (hR : ∀ g w i, R g w i = Ri i g (w i))
    (r : MonoidAlgebra ℤ G) (w : ι → V) (i : ι) :
    R.asAlgebraHom r w i = (Ri i).asAlgebraHom r (w i) := by
  induction r using MonoidAlgebra.induction_on generalizing w with
  | of g => rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of, hR]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, Pi.add_apply, ha, hb]
  | smul c a ha => simp only [map_zsmul, LinearMap.smul_apply, Pi.smul_apply, ha]

/-- **A coordinatewise representation on a finite product of semisimple representations is
semisimple.** -/
theorem isSSRep_pi {ι V : Type*} [Finite ι] [AddCommGroup V] (R : Representation ℤ G (ι → V))
    (Ri : ι → Representation ℤ G V) (hR : ∀ g w i, R g w i = Ri i g (w i))
    (hss : ∀ i, IsSSRep (Ri i)) : IsSSRep R := by
  have : ∀ i, IsSemisimpleModule (MonoidAlgebra ℤ G) (Ri i).asModule := fun i =>
    isSemisimpleModule_of_ss (Ri i) (hss i)
  let e : R.asModule ≃ₗ[MonoidAlgebra ℤ G] ((i : ι) → (Ri i).asModule) :=
    { toFun := fun w i => (Ri i).asModuleEquiv.symm (R.asModuleEquiv w i)
      invFun := fun v => R.asModuleEquiv.symm fun i => (Ri i).asModuleEquiv (v i)
      left_inv := fun w => by simp
      right_inv := fun v => by simp
      map_add' := fun w w' => by funext i; simp
      map_smul' := fun r w => by
        funext i
        apply (Ri i).asModuleEquiv.injective
        simp only [RingHom.id_apply, Pi.smul_apply, LinearEquiv.apply_symm_apply,
          Representation.asModuleEquiv_map_smul]
        exact asAlg_pi R Ri hR r _ i }
  have : IsSemisimpleModule (MonoidAlgebra ℤ G) R.asModule := IsSemisimpleModule.congr e
  exact ss_of_isSemisimpleModule R

end SS

end GroupIso.W21CogenSU
