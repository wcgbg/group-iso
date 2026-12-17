import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LittleWedderburn

/-!
# Intertwiners of a normal subgroup are kept by the second derived subgroup

Elementary group and module theory used for the measure `ν` of `tensor:tensor-details` (the proof
of `tensor:g7-centralizer-progress`, and of
`tensor:g7-offdiagonal-progress`: two old occurrences of the same type stay
isomorphic for the new selected product, which is perfect modulo its `p`-core).

`kappa`: let `D ⊴ G` act irreducibly on a finite-dimensional space `V_b` over a finite field, and
let `e : V_a ≅ V_b` be a `D`-isomorphism. Then every element of the second derived subgroup
`G'' = [[G, G], [G, G]]` commutes with `e`. Proof: the commutant `F = End_D(V_b)` is a finite
division ring (Schur), hence a field (Wedderburn); `G` acts on `F` by conjugation through
`Gal(F/F_p)`, which is cyclic, so `[G, G]` centralizes `F`; for `h` centralizing `F`, the scalar
`λ_h = h e h⁻¹ e⁻¹ ∈ F^×` is multiplicative, so `[G', G']` has `λ = 1`.

Not a numbered environment.
-/

namespace GroupIso.W18Nu

section Kappa

variable {G : Type*} [Group G] {K : Type*} [Field K] [Finite K]
  {Va Vb : Type*} [AddCommGroup Va] [Module K Va] [AddCommGroup Vb] [Module K Vb]
  [FiniteDimensional K Vb]

/-- **The second derived subgroup keeps the intertwiners of an irreducible normal subgroup.** -/
theorem kappa (τa : G →* Module.End K Va) (τb : G →* Module.End K Vb) (D : Subgroup G)
    (hD : D.Normal) (hirr : ∀ N : Submodule K Vb, (∀ d ∈ D, ∀ v ∈ N, τb d v ∈ N) → N = ⊥ ∨ N = ⊤)
    (e : Va ≃ₗ[K] Vb) (he : ∀ d ∈ D, ∀ v, e (τa d v) = τb d (e v)) :
    ∀ h : G, h ∈ ⁅⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆, ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆⁆ →
      ∀ v, e (τa h v) = τb h (e v) := by
  classical
  by_cases hVb : Subsingleton Vb
  · intro h _ v; exact Subsingleton.elim _ _
  rw [not_subsingleton_iff_nontrivial] at hVb
  have hτb : ∀ (h : G) (w : Vb), τb h⁻¹ (τb h w) = w := fun h w => by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hτb' : ∀ (h : G) (w : Vb), τb h (τb h⁻¹ w) = w := fun h w => by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hτa' : ∀ (h : G) (w : Va), τa h (τa h⁻¹ w) = w := fun h w => by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hτa : ∀ (h : G) (w : Va), τa h⁻¹ (τa h w) = w := fun h w => by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  -- the commutant `F = End_D(V_b)`
  set F : Subalgebra K (Module.End K Vb) :=
    Subalgebra.centralizer K (Set.range fun d : D => τb d) with hFd
  have memF : ∀ μ, μ ∈ F ↔ ∀ d ∈ D, ∀ w, τb d (μ w) = μ (τb d w) := by
    intro μ
    rw [hFd, Subalgebra.mem_centralizer_iff]
    constructor
    · intro h d hd w
      have := congrArg (fun f : Module.End K Vb => f w) (h _ ⟨⟨d, hd⟩, rfl⟩)
      simpa using this
    · rintro h _ ⟨⟨d, hd⟩, rfl⟩
      exact LinearMap.ext fun w => h d hd w
  -- Schur: nonzero elements of `F` are injective
  have hinj : ∀ μ ∈ F, μ ≠ 0 → Function.Injective μ := by
    intro μ hμ h0
    rw [← LinearMap.ker_eq_bot]
    rcases hirr (LinearMap.ker μ) (fun d hd v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← (memF μ).1 hμ d hd v, hv, map_zero]) with h | h
    · exact h
    · exact absurd (LinearMap.ext fun v => LinearMap.mem_ker.1
        (h ▸ Submodule.mem_top : v ∈ LinearMap.ker μ)) h0
  have : Nontrivial F := ⟨⟨0, 1, fun h => by
    have h1 : ((1 : F) : Module.End K Vb) = 0 := (congrArg Subtype.val h).symm
    obtain ⟨w, hw⟩ := exists_ne (0 : Vb)
    exact hw (by simpa using congrArg (fun f : Module.End K Vb => f w) h1)⟩⟩
  have : NoZeroDivisors F := ⟨fun {a b} hab => by
    by_contra hne
    push Not at hne
    have ha : (a : Module.End K Vb) ≠ 0 := fun h => hne.1 (Subtype.ext h)
    have hb : (b : Module.End K Vb) ≠ 0 := fun h => hne.2 (Subtype.ext h)
    obtain ⟨v, hv⟩ : ∃ v, (b : Module.End K Vb) v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hb (LinearMap.ext hall)
    have h1 : (a : Module.End K Vb) ((b : Module.End K Vb) v) = 0 := by
      have := congrArg (fun f : F => (f : Module.End K Vb) v) hab
      simpa using this
    exact hv (hinj a a.2 ha (by rw [h1, map_zero]))⟩
  have : IsDomain F := NoZeroDivisors.to_isDomain F
  have : Finite (Module.End K Vb) := Module.finite_of_finite K
  have : Finite F := Subtype.finite
  have hfield : IsField F := Finite.isDomain_to_isField F
  have hcomm : ∀ μ ∈ F, ∀ ν ∈ F, μ * ν = ν * μ := fun μ hμ ν hν =>
    congrArg Subtype.val (hfield.mul_comm ⟨μ, hμ⟩ ⟨ν, hν⟩)
  -- conjugation preserves `F`
  have hcF : ∀ (h : G), ∀ μ ∈ F, τb h * μ * τb h⁻¹ ∈ F := by
    intro h μ hμ
    rw [memF] at hμ ⊢
    intro d hd w
    have hd' : h⁻¹ * d * h ∈ D := by simpa using hD.conj_mem d hd h⁻¹
    have e1 : ∀ x, τb d (τb h x) = τb h (τb (h⁻¹ * d * h) x) := fun x => by
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]; congr 2; group
    have e2 : ∀ x, τb h⁻¹ (τb d x) = τb (h⁻¹ * d * h) (τb h⁻¹ x) := fun x => by
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]; congr 2; group
    simp only [mul_apply_eq_comp]
    rw [e1, hμ _ hd', e2]
  -- the conjugation action on the field `F`
  let _ : Field F := hfield.toField
  let cA : G → (F ≃ₐ[K] F) := fun h =>
    { toFun := fun μ => ⟨τb h * μ * τb h⁻¹, hcF h μ μ.2⟩
      invFun := fun μ => ⟨τb h⁻¹ * μ * τb h⁻¹⁻¹, hcF h⁻¹ μ μ.2⟩
      left_inv := fun μ => by
        apply Subtype.ext
        refine LinearMap.ext fun w => ?_
        simp only [mul_apply_eq_comp, inv_inv, hτb]
      right_inv := fun μ => by
        apply Subtype.ext
        refine LinearMap.ext fun w => ?_
        simp only [mul_apply_eq_comp, inv_inv, hτb']
      map_mul' := fun μ ν => by
        apply Subtype.ext
        refine LinearMap.ext fun w => ?_
        show (τb h * (μ * ν : F).1 * τb h⁻¹) w = (τb h * μ.1 * τb h⁻¹ * (τb h * ν.1 * τb h⁻¹)) w
        simp only [mul_apply_eq_comp, Subalgebra.coe_mul, hτb]
      map_add' := fun μ ν => by
        apply Subtype.ext
        show τb h * (μ + ν : F).1 * τb h⁻¹ = τb h * μ.1 * τb h⁻¹ + τb h * ν.1 * τb h⁻¹
        rw [Subalgebra.coe_add, mul_add, add_mul]
      commutes' := fun k => by
        apply Subtype.ext
        show τb h * (algebraMap K F k).1 * τb h⁻¹ = (algebraMap K F k).1
        refine LinearMap.ext fun w => ?_
        simp only [Subalgebra.coe_algebraMap, mul_apply_eq_comp, Module.algebraMap_end_apply,
          map_smul, hτb'] }
  have hcA : ∀ (h : G) (μ : F), ((cA h μ : F) : Module.End K Vb) = τb h * μ * τb h⁻¹ :=
    fun _ _ => rfl
  have hAc : ∀ a b : (F ≃ₐ[K] F), a * b = b * a := fun a b => by
    let _ := IsCyclic.commGroup (α := F ≃ₐ[K] F)
    exact mul_comm a b
  have hswap : ∀ (a b : G), ∀ μ ∈ F, τb a * (τb b * μ * τb b⁻¹) * τb a⁻¹ =
      τb b * (τb a * μ * τb a⁻¹) * τb b⁻¹ := by
    intro a b μ hμ
    have := congrArg (fun φ : F ≃ₐ[K] F => ((φ ⟨μ, hμ⟩ : F) : Module.End K Vb)) (hAc (cA a) (cA b))
    simpa only [AlgEquiv.mul_apply, hcA] using this
  -- `[G, G]` centralizes `F`
  let Q1 : Subgroup G :=
    { carrier := {h | ∀ μ ∈ F, τb h * μ * τb h⁻¹ = μ}
      mul_mem' := fun {a b} ha hb μ hμ => by
        rw [map_mul, mul_inv_rev, map_mul]
        calc τb a * τb b * μ * (τb b⁻¹ * τb a⁻¹) = τb a * (τb b * μ * τb b⁻¹) * τb a⁻¹ := by
              simp only [mul_assoc]
          _ = μ := by rw [hb μ hμ, ha μ hμ]
      one_mem' := fun μ _ => by simp
      inv_mem' := fun {a} ha μ hμ => by
        have h1 := ha _ (hcF a⁻¹ μ hμ)
        rw [inv_inv] at h1 ⊢
        calc τb a⁻¹ * μ * τb a = τb a * (τb a⁻¹ * μ * τb a) * τb a⁻¹ := h1.symm
          _ = μ := by
            refine LinearMap.ext fun w => ?_
            simp only [mul_apply_eq_comp, hτb'] }
  have hQ1 : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ Q1 := by
    rw [Subgroup.commutator_le]
    intro a _ b _ μ hμ
    rw [commutatorElement_def]
    have hν : τb b⁻¹ * μ * τb b⁻¹⁻¹ ∈ F := hcF b⁻¹ μ hμ
    have h1 := hswap b a⁻¹ _ hν
    simp only [inv_inv] at h1
    calc τb (a * b * a⁻¹ * b⁻¹) * μ * τb (a * b * a⁻¹ * b⁻¹)⁻¹
        = τb a * (τb b * (τb a⁻¹ * (τb b⁻¹ * μ * τb b) * τb a) * τb b⁻¹) * τb a⁻¹ := by
          simp only [map_mul, mul_inv_rev, inv_inv, mul_assoc]
      _ = τb a * (τb a⁻¹ * (τb b * (τb b⁻¹ * μ * τb b) * τb b⁻¹) * τb a) * τb a⁻¹ := by
          rw [h1]
      _ = μ := by
          refine LinearMap.ext fun w => ?_
          simp only [mul_apply_eq_comp, hτb']
  -- the scalars `λ_h = τb h e τa h⁻¹ e⁻¹ ∈ F`
  let lam : G → Module.End K Vb := fun h =>
    τb h * ((e : Va →ₗ[K] Vb) ∘ₗ τa h⁻¹ ∘ₗ (e.symm : Vb →ₗ[K] Va))
  have hlamF : ∀ h, lam h ∈ F := by
    intro h
    rw [memF]
    intro d hd w
    have hd' : h⁻¹ * d * h ∈ D := by simpa using hD.conj_mem d hd h⁻¹
    have e1 : ∀ x, τb d (τb h x) = τb h (τb (h⁻¹ * d * h) x) := fun x => by
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]; congr 2; group
    have e2 : ∀ x, τa (h⁻¹ * d * h) (τa h⁻¹ x) = τa h⁻¹ (τa d x) := fun x => by
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]; congr 2; group
    have e3 : ∀ x, τa d (e.symm x) = e.symm (τb d x) := fun x => by
      apply e.injective
      rw [he d hd, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    simp only [lam, mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [e1, ← he _ hd', e2, e3]
  have hlam1 : lam 1 = 1 := by
    refine LinearMap.ext fun w => ?_
    simp [lam]
  have hcoc : ∀ a b, lam (a * b) = (τb a * lam b * τb a⁻¹) * lam a := by
    intro a b
    refine LinearMap.ext fun w => ?_
    simp only [lam, mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe, mul_inv_rev,
      map_mul, hτb, LinearEquiv.symm_apply_apply]
  have hcoc1 : ∀ a ∈ Q1, ∀ b, lam (a * b) = lam b * lam a := by
    intro a ha b
    rw [hcoc, ha _ (hlamF b)]
  -- `[G', G']` keeps `e`
  let Q2 : Subgroup G :=
    { carrier := {h | ∀ v, e (τa h v) = τb h (e v)}
      mul_mem' := fun {a b} ha hb v => by
        rw [map_mul, mul_apply_eq_comp, ha, hb, map_mul, mul_apply_eq_comp]
      one_mem' := fun v => by simp
      inv_mem' := fun {a} ha v => by
        have h1 := ha (τa a⁻¹ v)
        rw [hτa'] at h1
        rw [h1, hτb] }
  have hQ2 : ⁅Q1, Q1⁆ ≤ Q2 := by
    rw [Subgroup.commutator_le]
    intro a ha b hb v
    rw [commutatorElement_def]
    have hab : a * b * a⁻¹ ∈ Q1 := Q1.mul_mem (Q1.mul_mem ha hb) (Q1.inv_mem ha)
    have hinv : ∀ c ∈ Q1, lam c⁻¹ * lam c = 1 := fun c hc => by
      rw [← hcoc1 c hc, mul_inv_cancel, hlam1]
    have hl : lam (a * b * a⁻¹ * b⁻¹) = 1 := by
      rw [hcoc1 _ hab, hcoc1 _ (Q1.mul_mem ha hb), hcoc1 _ ha]
      have c2 := hcomm _ (hlamF a⁻¹) _ (hlamF b)
      calc lam b⁻¹ * (lam a⁻¹ * (lam b * lam a))
          = (lam b⁻¹ * lam b) * (lam a⁻¹ * lam a) := by
            rw [← mul_assoc (lam a⁻¹), c2, mul_assoc (lam b), ← mul_assoc (lam b⁻¹)]
        _ = 1 := by rw [hinv b hb, hinv a ha, one_mul]
    set k := a * b * a⁻¹ * b⁻¹
    have := congrArg (fun f : Module.End K Vb => f (e (τa k v))) hl
    simp only [lam, mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, hτa, one_apply_eq_self] at this
    exact this.symm
  intro h hh v
  exact hQ2 (Subgroup.commutator_mono hQ1 hQ1 hh) v

end Kappa

end GroupIso.W18Nu
