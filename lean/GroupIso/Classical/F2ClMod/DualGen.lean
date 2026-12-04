import GroupIso.Classical.CharTwo.P6bC2Img.DualRegular

/-!
# The dual of the enveloping algebra cogenerates every module of the algebra (wave F2, `ClMod`)

A helper for the polynomial-size cogenerator of `family:binary-images`.
`P6bC2Img.exists_dualReg_model_finrank` realizes `D(A)` (`A` the enveloping algebra of `W`) as a
quotient `W^m / Cr` that is injective over `A` and cogenerates the invariant subquotients of `W`.
`exists_dualReg_model_gen` adds that it cogenerates the subquotients of *every* module `V` on which
the relations of `A` hold (`family:cogenerators`, `D(A)` cogenerates all `A`-modules): for `x ∉ P`, a
functional `λ` with `λ(P) = 0 ≠ λ(x)` gives `u ↦ (a ↦ λ(a u))`, `V → D(A)`. The proof is that of
`exists_dualReg_model_finrank` with this last step added.

Proved, without axioms beyond Lean's core.
-/

namespace GroupIso.F2ClMod

open GroupIso.Classical GroupIso.Classical.P6bC2Img

section DualReg

variable {p : ℕ} [Fact p.Prime] {D W : Type} [Group D] [AddCommGroup W] [Module (ZMod p) W]
  (ρ : Representation ℤ D W)

/-- **`D(A)` cogenerates every `A`-module** (`family:cogenerators`). For a finite `F_p[D]`-module `W`
with action `ρ` (over `ℤ`), there is an invariant `Cr ≤ W^m`, `m = dim_{F_p} W`, such that
`W^m / Cr ≅ D(A)` is injective over the enveloping algebra `A` of `W`, and for every module `V`
on which all relations of `A` hold, every invariant `P ≤ V` and every `x ∉ P`, some map
`V → W^m`, equivariant modulo `Cr` and sending `P` into `Cr`, does not send `x` into `Cr`. -/
theorem exists_dualReg_model_gen [Module.Finite (ZMod p) W] :
    ∃ (m : ℕ) (Cr : AddSubgroup (Fin m → W)), m = Module.finrank (ZMod p) W ∧
      IsAInjective ρ (piRep (Fin m) ρ) ⊤ Cr ∧
      ∀ (V : Type) [AddCommGroup V] (σ : Representation ℤ D V),
        (∀ c : D →₀ ℤ, (c.sum fun g k => k • ρ g) = 0 → (c.sum fun g k => k • σ g) = 0) →
        ∀ P : AddSubgroup V, IsInv σ P → ∀ x, x ∉ P → ∃ f : V →+ (Fin m → W),
          (∀ y ∈ P, f y ∈ Cr) ∧ (∀ g y, f (σ g y) - piRep (Fin m) ρ g (f y) ∈ Cr) ∧ f x ∉ Cr := by
  set A := envSubP (p := p) ρ
  set b := Module.finBasis (ZMod p) W
  set m := Module.finrank (ZMod p) W
  -- `Ψ(y)(a) = Σ_k b_k^*(a y_k)`
  let Ψ : (Fin m → W) →ₗ[ZMod p] Module.Dual (ZMod p) A :=
    LinearMap.mk₂ (ZMod p) (fun y a => ∑ k, b.coord k ((a : Module.End ℤ W) (y k)))
      (fun y y' a => by simp [Finset.sum_add_distrib])
      (fun c y a => by simp [end_smul, Finset.mul_sum])
      (fun y a a' => by simp [Finset.sum_add_distrib])
      (fun c y a => by simp [Finset.mul_sum])
  have hΨ : ∀ y a, Ψ y a = ∑ k, b.coord k ((a : Module.End ℤ W) (y k)) := fun _ _ => rfl
  have hsurj : LinearMap.range Ψ = ⊤ := by
    rw [eq_top_iff]
    intro T _
    obtain ⟨Tb, hTb⟩ := LinearMap.exists_extend T
    obtain ⟨y, hy⟩ := exists_rep_functional b Tb
    refine ⟨y, LinearMap.ext fun a => ?_⟩
    rw [hΨ]
    exact (hy (a : Module.End ℤ W)).trans (LinearMap.congr_fun hTb a)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective Ψ hsurj
  have hΨs : ∀ T, Ψ (s T) = T := fun T => LinearMap.congr_fun hs T
  -- elements of `A` and right multiplication
  have h1 : (1 : Module.End ℤ W) ∈ A := ⟨1, map_one _⟩
  let rmul : MonoidAlgebra ℤ D → A → A := fun z a => ⟨a * ρ.asAlgebraHom z, mul_mem_envSubP a.2 z⟩
  have hequiv : ∀ g y a, Ψ (piRep (Fin m) ρ g y) a = Ψ y (rmul (MonoidAlgebra.single g 1) a) := by
    intro g y a
    simp only [hΨ, rmul, Representation.asAlgebraHom_single_one, piRep_apply, mul_apply_eq_comp]
  have hmemker : ∀ v : Fin m → W, v ∈ (LinearMap.ker Ψ).toAddSubgroup ↔ Ψ v = 0 :=
    fun v => LinearMap.mem_ker
  refine ⟨m, (LinearMap.ker Ψ).toAddSubgroup, rfl, ?_, ?_⟩
  · -- injectivity
    intro U _ σ hσ U₀ hU₀ f _ hfeq
    have hrel : ∀ z : MonoidAlgebra ℤ D, ρ.asAlgebraHom z = 0 → σ.asAlgebraHom z = 0 := by
      intro z hz
      rw [asAlgebraHom_eq_sum] at hz ⊢
      exact hσ z.coeff hz
    have hU : ∀ u : U, p • u = 0 := by
      have hp : ρ.asAlgebraHom ((p : ℕ) • (1 : MonoidAlgebra ℤ D)) = 0 := by
        ext w
        rw [map_nsmul, map_one, LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply,
          ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
      intro u
      have := LinearMap.congr_fun (hrel _ hp) u
      rwa [map_nsmul, map_one, LinearMap.smul_apply, one_apply_eq_self] at this
    -- the action of `A` on `U`
    let act : A → Module.End ℤ U := fun a => σ.asAlgebraHom (Classical.choose a.2)
    have hact : ∀ (a : A) z, ρ.asAlgebraHom z = a → act a = σ.asAlgebraHom z := by
      intro a z hz
      have hc : ρ.asAlgebraHom (Classical.choose a.2) = a := Classical.choose_spec a.2
      have : σ.asAlgebraHom (Classical.choose a.2 - z) = 0 :=
        hrel _ (by rw [map_sub, hc, hz, sub_self])
      rw [map_sub, sub_eq_zero] at this
      exact this
    have hactmem : ∀ (a : A) u, u ∈ U₀ → act a u ∈ U₀ := fun a u hu =>
      asAlgebraHom_mem σ hU₀ _ hu
    -- `Ψ(f(z u)) = Ψ(f u)(· z)` on `U₀`
    have hfz : ∀ z : MonoidAlgebra ℤ D, ∀ u ∈ U₀, ∀ a : A,
        Ψ (f (σ.asAlgebraHom z u)) a = Ψ (f u) (rmul z a) := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero =>
        intro u _ a
        have : rmul 0 a = 0 := Subtype.ext (by simp [rmul])
        simp [this]
      | add x y hx hy =>
        intro u hu a
        have : rmul (x + y) a = rmul x a + rmul y a := Subtype.ext (by simp [rmul, mul_add])
        rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, hx u hu,
          hy u hu, this, map_add]
      | single g r =>
        intro u hu a
        have hg : Ψ (f (σ g u)) = Ψ (piRep (Fin m) ρ g (f u)) := by
          have := (hmemker _).1 (hfeq g u hu)
          rwa [map_sub, sub_eq_zero] at this
        have : rmul (MonoidAlgebra.single g r) a = r • rmul (MonoidAlgebra.single g 1) a := by
          apply Subtype.ext
          show (a : Module.End ℤ W) * ρ.asAlgebraHom (MonoidAlgebra.single g r) =
            r • ((a : Module.End ℤ W) * ρ.asAlgebraHom (MonoidAlgebra.single g 1))
          rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single, one_smul,
            mul_smul_comm]
        rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_zsmul, map_zsmul,
          LinearMap.smul_apply, hg, hequiv, this, map_zsmul]
    -- the functional `u ↦ Ψ(f u)(1)` on `U₀`, extended to `U`
    let ev1 : Module.Dual (ZMod p) A →+ ZMod p :=
      { toFun := fun T => T ⟨1, h1⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
    obtain ⟨lam, hlamU⟩ := @exists_extend_addHom p _ U _ (AddCommGroup.zmodModule hU) U₀
      (ev1.comp (Ψ.toAddMonoidHom.comp f))
    -- `h'(u)(a) = λ(a u)`
    have hact_add : ∀ a a' : A, act (a + a') = act a + act a' := by
      intro a a'
      obtain ⟨z, hz⟩ := a.2
      obtain ⟨z', hz'⟩ := a'.2
      rw [hact a z hz, hact a' z' hz', hact (a + a') (z + z') (by rw [map_add, hz, hz']; rfl),
        map_add]
    have hact_smul : ∀ (c : ZMod p) (a : A), act (c • a) = c.val • act a := by
      intro c a
      obtain ⟨z, hz⟩ := a.2
      rw [hact a z hz, hact (c • a) (c.val • z) (by
        rw [map_nsmul, hz, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]; rfl),
        map_nsmul]
    let h' : U →+ Module.Dual (ZMod p) A :=
      { toFun := fun u =>
          { toFun := fun a => lam (act a u)
            map_add' := fun a a' => by rw [hact_add, LinearMap.add_apply, map_add]
            map_smul' := fun c a => by
              rw [hact_smul, LinearMap.smul_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
                ZMod.natCast_zmod_val]; rfl }
        map_zero' := by ext a; simp
        map_add' := fun u u' => by ext a; simp }
    have hh' : ∀ u a, h' u a = lam (act a u) := fun _ _ => rfl
    refine ⟨s.toAddMonoidHom.comp h', fun _ => AddSubgroup.mem_top _, fun g u => ?_,
      fun u hu => ?_⟩
    · rw [hmemker, map_sub]
      simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply]
      rw [sub_eq_zero]
      refine LinearMap.ext fun a => ?_
      rw [hequiv, hΨs, hΨs, hh', hh']
      congr 1
      obtain ⟨z, hz⟩ := a.2
      rw [hact a z hz, hact (rmul (MonoidAlgebra.single g 1) a) (z * MonoidAlgebra.single g 1)
        (by simp [rmul, hz]), map_mul, mul_apply_eq_comp,
        Representation.asAlgebraHom_single_one]
    · rw [hmemker, map_sub]
      simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply]
      rw [sub_eq_zero, hΨs]
      refine LinearMap.ext fun a => ?_
      obtain ⟨z, hz⟩ := a.2
      rw [hh', hlamU _ (hactmem a u hu), hact a z hz]
      change Ψ (f (σ.asAlgebraHom z u)) ⟨1, h1⟩ = _
      rw [hfz z u hu]
      congr 1
      exact Subtype.ext (by simp [rmul, hz])
  · -- cogeneration of every module on which the relations of `ρ` hold
    intro V _ σ hσ P hP x hx
    have hrel : ∀ z : MonoidAlgebra ℤ D, ρ.asAlgebraHom z = 0 → σ.asAlgebraHom z = 0 := by
      intro z hz
      rw [asAlgebraHom_eq_sum] at hz ⊢
      exact hσ z.coeff hz
    have hV : ∀ v : V, p • v = 0 := by
      have hp : ρ.asAlgebraHom ((p : ℕ) • (1 : MonoidAlgebra ℤ D)) = 0 := by
        ext w
        rw [map_nsmul, map_one, LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply,
          ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
      intro v
      have := LinearMap.congr_fun (hrel _ hp) v
      rwa [map_nsmul, map_one, LinearMap.smul_apply, one_apply_eq_self] at this
    let act : A → Module.End ℤ V := fun a => σ.asAlgebraHom (Classical.choose a.2)
    have hact : ∀ (a : A) z, ρ.asAlgebraHom z = a → act a = σ.asAlgebraHom z := by
      intro a z hz
      have hc : ρ.asAlgebraHom (Classical.choose a.2) = a := Classical.choose_spec a.2
      have : σ.asAlgebraHom (Classical.choose a.2 - z) = 0 :=
        hrel _ (by rw [map_sub, hc, hz, sub_self])
      rw [map_sub, sub_eq_zero] at this
      exact this
    have hact_add : ∀ a a' : A, act (a + a') = act a + act a' := by
      intro a a'
      obtain ⟨z, hz⟩ := a.2
      obtain ⟨z', hz'⟩ := a'.2
      rw [hact a z hz, hact a' z' hz', hact (a + a') (z + z') (by rw [map_add, hz, hz']; rfl),
        map_add]
    have hact_smul : ∀ (c : ZMod p) (a : A), act (c • a) = c.val • act a := by
      intro c a
      obtain ⟨z, hz⟩ := a.2
      rw [hact a z hz, hact (c • a) (c.val • z) (by
        rw [map_nsmul, hz, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]; rfl),
        map_nsmul]
    -- a functional killing `P` and not `x`
    let _ : Module (ZMod p) V := AddCommGroup.zmodModule hV
    obtain ⟨ℓ, hℓx, hℓP⟩ := Submodule.exists_le_ker_of_notMem
      (p := AddSubgroup.toZModSubmodule p P) (v := x) hx
    let lam : V →+ ZMod p := ℓ.toAddMonoidHom
    have hlamP : ∀ v ∈ P, lam v = 0 := fun v hv => hℓP hv
    let h' : V →+ Module.Dual (ZMod p) A :=
      { toFun := fun u =>
          { toFun := fun a => lam (act a u)
            map_add' := fun a a' => by rw [hact_add, LinearMap.add_apply, map_add]
            map_smul' := fun c a => by
              rw [hact_smul, LinearMap.smul_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
                ZMod.natCast_zmod_val]; rfl }
        map_zero' := by ext a; simp
        map_add' := fun u u' => by ext a; simp }
    have hh' : ∀ u a, h' u a = lam (act a u) := fun _ _ => rfl
    refine ⟨s.toAddMonoidHom.comp h', fun y hy => ?_, fun g u => ?_, fun hmem => ?_⟩
    · rw [hmemker]
      simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply, hΨs]
      refine LinearMap.ext fun a => ?_
      rw [hh', LinearMap.zero_apply]
      obtain ⟨z, hz⟩ := a.2
      rw [hact a z hz]
      exact hlamP _ (asAlgebraHom_mem σ hP z hy)
    · rw [hmemker, map_sub]
      simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply]
      rw [sub_eq_zero]
      refine LinearMap.ext fun a => ?_
      rw [hequiv, hΨs, hΨs, hh', hh']
      congr 1
      obtain ⟨z, hz⟩ := a.2
      rw [hact a z hz, hact (rmul (MonoidAlgebra.single g 1) a) (z * MonoidAlgebra.single g 1)
        (by simp [rmul, hz]), map_mul, mul_apply_eq_comp,
        Representation.asAlgebraHom_single_one]
    · rw [hmemker] at hmem
      simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply,
        hΨs] at hmem
      have := LinearMap.congr_fun hmem ⟨1, h1⟩
      rw [hh', hact ⟨1, h1⟩ 1 (map_one _), map_one] at this
      exact hℓx (by simpa [lam] using this)

end DualReg

end GroupIso.F2ClMod
