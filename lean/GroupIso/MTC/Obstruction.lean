import GroupIso.MTC.RadLayer
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness

/-!
# The obstruction space as a module over `F/J`

`lem:obstruction-space-structure`, the proof of `lem:obstruction-space-structure`. For `a ∈ F` the map
`Φ(a)[z] = [a z a^*]` is well defined on `Q_i`. It is additive and multiplicative in `a`, and the
radical `J` acts as zero, so `Φ` makes `Q_i` a module over the semisimple ring `F/J`, with
`Φ(λ) = λ²` for scalars `λ`. The linear part `L_g` of the affine action of `H_i` is
`Φ((g⁻¹)^*)`, so the simple summands are `L_g`-invariant. Each of them has dimension at most
`2n`, by the faithful action of `F` on `K^n × K^n`.

* `Layer.conjL`, `Layer.Phi`, `Layer.PhiHom`: `Φ` as a ring homomorphism `F → End_K(Q)`.
* `Layer.L_eq_Phi`: `L_g = Φ((g⁻¹)^*)`; `Layer.Phi_algebraMap`: `Φ(λ) = λ²`.
* `phi_rad_eq_zero`: for the radical layers `(F, J^i, J^{i+1})` of the paper's `F`, `Φ` kills
  `J = rad F`.
* For a ring homomorphism `Φ : F → End_K(M)` from a subalgebra `F ≤ M(n) × M(n)` over a finite
  field, whose image contains the scalars and which kills `rad F` (section `ImageAlgebra`):
  `phiAlg` (the image), `isSemisimpleRing_phiAlg`, `card_simple_le` and `finrank_simple_le`
  (the dimension bound of `lem:obstruction-space-structure`), and `exists_isInternal_phi` (the decomposition).
-/

namespace GroupIso.MTC

open Matrix

namespace Layer

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (Λ : Layer K A)

/-- The linear map `z ↦ a z a^*`. -/
def conjL (a : A) : A →ₗ[K] A :=
  LinearMap.mulRight K (Λ.σ a) ∘ₗ LinearMap.mulLeft K a

@[simp] theorem conjL_apply (a z : A) : Λ.conjL a z = a * z * Λ.σ a := rfl

theorem conjL_mem_Ker {a : A} (ha : a ∈ Λ.F) {z : A} (hz : z ∈ Λ.Ker) :
    Λ.conjL a z ∈ Λ.Ker := by
  obtain ⟨hzI, hzI'⟩ := Λ.mem_Ker.1 hz
  refine Λ.mem_Ker.2 ⟨Λ.I_mul₃ ha (Λ.F_star _ ha) hzI, ?_⟩
  have e : Λ.conjL a z + Λ.σ (Λ.conjL a z) = a * (z + Λ.σ z) * Λ.σ a := by
    simp only [conjL_apply, Λ.σ.map_mul₃, KInvolution.invol]; noncomm_ring
  rw [e]
  exact Λ.I'_mul₃ ha (Λ.F_star _ ha) hzI'

theorem conjL_mem_Im {a : A} (ha : a ∈ Λ.F) {z : A} (hz : z ∈ Λ.Im) : Λ.conjL a z ∈ Λ.Im := by
  obtain ⟨y, hy, w, hw, rfl⟩ := Λ.mem_Im.1 hz
  refine Λ.mem_Im.2 ⟨Λ.conjL a y, Λ.I_mul₃ ha (Λ.F_star _ ha) hy, Λ.conjL a w,
    Λ.I'_mul₃ ha (Λ.F_star _ ha) hw, ?_⟩
  simp only [conjL_apply, Λ.σ.map_mul₃, KInvolution.invol]; noncomm_ring

/-- `Φ(a)[z] = [a z a^*]` on `Q` (`lem:obstruction-space-structure`). -/
def Phi (a : Λ.F) : Module.End K Λ.Q :=
  Submodule.mapQ _ _ ((Λ.conjL a).restrict fun _ hz => Λ.conjL_mem_Ker a.2 hz)
    (fun z hz => by
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hz ⊢
      exact Λ.conjL_mem_Im a.2 hz)

theorem Phi_cls (a : Λ.F) (z : Λ.Ker) :
    Λ.Phi a (Λ.cls z) = Λ.cls ⟨Λ.conjL a z, Λ.conjL_mem_Ker a.2 z.2⟩ := rfl

theorem cls_eq_cls_iff (z w : Λ.Ker) : Λ.cls z = Λ.cls w ↔ (z : A) - w ∈ Λ.Im := by
  simp [cls, Submodule.Quotient.eq]

theorem cls_add (z w : Λ.Ker) : Λ.cls (z + w) = Λ.cls z + Λ.cls w :=
  Submodule.Quotient.mk_add _

theorem Im_le_of_I' {z : A} (hz : z ∈ Λ.I') : z ∈ Λ.Im :=
  Λ.mem_Im.2 ⟨0, Λ.I.zero_mem, z, hz, by simp⟩

/-- `Φ` is a ring homomorphism `F → End_K(Q)` (`lem:obstruction-space-structure`). The cross terms of
`(a + b) z (a + b)^*` are `(1 + s_i)(a z b^*)` modulo `J^{i+1}`. -/
def PhiHom : Λ.F →+* Module.End K Λ.Q where
  toFun := Λ.Phi
  map_one' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
    change Λ.Phi 1 (Λ.cls z) = Λ.cls z
    rw [Phi_cls]
    congr 1
    apply Subtype.ext
    simp
  map_mul' a b := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
    change Λ.Phi (a * b) (Λ.cls z) = Λ.Phi a (Λ.Phi b (Λ.cls z))
    rw [Phi_cls, Phi_cls, Phi_cls]
    congr 1
    apply Subtype.ext
    simp only [conjL_apply, Subalgebra.coe_mul, Λ.σ.map_mul]
    noncomm_ring
  map_zero' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
    change Λ.Phi 0 (Λ.cls z) = 0
    rw [Phi_cls, cls_eq_zero_iff]
    simp only [conjL_apply, ZeroMemClass.coe_zero, zero_mul]
    exact Λ.Im.zero_mem
  map_add' a b := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
    change Λ.Phi (a + b) (Λ.cls z) = Λ.Phi a (Λ.cls z) + Λ.Phi b (Λ.cls z)
    rw [Phi_cls, Phi_cls, Phi_cls, ← cls_add, cls_eq_cls_iff, Submodule.coe_add]
    obtain ⟨hzI, hzI'⟩ := Λ.mem_Ker.1 z.2
    refine Λ.mem_Im.2 ⟨a * z * Λ.σ b, Λ.I_mul₃ a.2 (Λ.F_star _ b.2) hzI,
      b * (z + Λ.σ z) * Λ.σ a, Λ.I'_mul₃ b.2 (Λ.F_star _ a.2) hzI', ?_⟩
    simp only [conjL_apply, Subalgebra.coe_add, Λ.σ.map_mul₃, KInvolution.invol,
      KInvolution.map_add]
    apply eq_of_sub_eq_zero
    calc _ = b * Λ.σ ↑z * Λ.σ ↑a + b * Λ.σ ↑z * Λ.σ ↑a := by noncomm_ring
      _ = 0 := Λ.add_self _

@[simp] theorem PhiHom_apply (a : Λ.F) : Λ.PhiHom a = Λ.Phi a := rfl

/-- `L_g = Φ((g⁻¹)^*)` (`lem:obstruction-space-structure`). -/
theorem L_eq_Phi (g : Λ.H) :
    Λ.L g = Λ.Phi ⟨Λ.σ ↑(g : Aˣ)⁻¹, Λ.F_star _ (Λ.mem_H.1 g.2).2.1⟩ := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  change Λ.L g (Λ.cls z) = Λ.Phi _ (Λ.cls z)
  rw [L_cls, Phi_cls]
  congr 1
  apply Subtype.ext
  simp [twist_apply, conjL_apply, KInvolution.invol]

/-- `Φ(λ) = λ²` for scalars `λ` (`lem:obstruction-space-structure`). -/
theorem Phi_algebraMap (d : K) :
    Λ.Phi (algebraMap K Λ.F d) = algebraMap K (Module.End K Λ.Q) (d * d) := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  change Λ.Phi _ (Λ.cls z) = algebraMap K (Module.End K Λ.Q) (d * d) (Λ.cls z)
  rw [Phi_cls, Module.algebraMap_end_apply, cls, cls, ← Submodule.Quotient.mk_smul]
  congr 1
  apply Subtype.ext
  have hs : Λ.σ (algebraMap K A d) = algebraMap K A d := by
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul_of_tower, KInvolution.map_one]
  change algebraMap K A d * (z : A) * Λ.σ (algebraMap K A d) = (d * d) • (z : A)
  rw [hs, ← Algebra.smul_def, Algebra.smul_mul_assoc, ← Algebra.commutes, ← Algebra.smul_def,
    smul_smul]

end Layer

/-- For the radical layers of the paper's `F` (`lem:obstruction-space-structure`), `Φ` kills `J = rad F`: for `a ∈ J`
and `z ∈ J^i`, `a z a^* ∈ J^{i+1}`. -/
theorem phi_rad_eq_zero {K : Type*} [CommRing K] {m n : ℕ}
    {B : Fin m → Matrix (Fin n) (Fin n) K} (i : ℕ) (hi : 1 ≤ i) (Λ : Layer K (E n K))
    (hσ : Λ.σ = estar n K) (hI : Λ.I = radF B ^ i) (hI' : Λ.I' = radF B ^ (i + 1)) (a : Λ.F)
    (ha : (a : E n K) ∈ radF B) : Λ.Phi a = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  change Λ.Phi a (Λ.cls z) = 0
  rw [Layer.Phi_cls, Layer.cls_eq_zero_iff]
  apply Λ.Im_le_of_I'
  show (a : E n K) * z * Λ.σ a ∈ Λ.I'
  have hz : (z : E n K) ∈ radF B ^ i := hI ▸ (Λ.mem_Ker.1 z.2).1
  have hσa : Λ.σ a ∈ radF B := by rw [hσ]; exact estar_mem_radF ha
  have h1 : (z : E n K) * Λ.σ a ∈ radF B ^ (i + 1) := by
    rw [pow_succ]; exact Submodule.mul_mem_mul hz hσa
  rw [hI', mul_assoc]
  exact (isFIdeal_radF_pow (i + 1) (by omega)).mul_left _ (radF_le_FAlg ha) _ h1

/-- `rad F` of a subalgebra equal to the paper's `F` lies in `radF B`. -/
theorem mem_radF_of_mem_jacobson {K : Type*} [CommRing K] {m n : ℕ}
    {B : Fin m → Matrix (Fin n) (Fin n) K} (F : Subalgebra K (E n K)) (hF : F = FAlg B) (a : F)
    (ha : a ∈ Ring.jacobson F) : (a : E n K) ∈ radF B := by
  subst hF
  exact mem_radF.2 ⟨a, ha, rfl⟩

/-! ### Modules over the image of `Φ`

The rest of the argument (`lem:obstruction-space-structure`) uses only that `Φ : F → End_K(Q_i)` is a ring
homomorphism from a subalgebra `F ≤ M(n) × M(n)` over a finite field, whose image contains the
scalars and which kills `rad F`. It is stated for an arbitrary finite-dimensional `K`-space `M`.
-/

section ImageAlgebra

variable {K : Type*} [Field K] {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
  (F : Subalgebra K (E n K)) (Φ : F →+* Module.End K M)
  (hscal : ∀ c : K, ∃ a : F, Φ a = algebraMap K (Module.End K M) c)

/-- The image of `Φ`, a `K`-subalgebra of `End_K(M)`. -/
def phiAlg : Subalgebra K (Module.End K M) :=
  { Φ.range.toSubsemiring with
    algebraMap_mem' := fun c => by
      obtain ⟨a, ha⟩ := hscal c
      exact ⟨a, ha⟩ }

theorem mem_phiAlg (a : F) : Φ a ∈ phiAlg F Φ hscal := ⟨a, rfl⟩

/-- If `Φ` kills `rad F`, its image is a semisimple ring: a quotient of the semisimple ring
`F/rad F` (`lem:obstruction-space-structure`). -/
theorem isSemisimpleRing_phiAlg (hJ : ∀ a ∈ Ring.jacobson F, Φ a = 0) :
    IsSemisimpleRing (phiAlg F Φ hscal) := by
  have : IsArtinianRing F := IsArtinianRing.of_finite K F
  let f : F →+* phiAlg F Φ hscal := Φ.codRestrict (phiAlg F Φ hscal) (mem_phiAlg F Φ hscal)
  have hf : Function.Surjective f := by
    rintro ⟨x, a, rfl⟩
    exact ⟨a, rfl⟩
  have hfJ : ∀ a ∈ Ring.jacobson F, f a = 0 := fun a ha => Subtype.ext (hJ a ha)
  exact (Ideal.Quotient.lift _ f hfJ).isSemisimpleRing_of_surjective
    (Ideal.Quotient.lift_surjective_of_surjective _ hfJ hf)

/-- The faithful action of `E = M(n) × M(n)` on `K^n × K^n` by `(U, W)(x, y) = (U x, W y)`. -/
def eAct (K : Type*) [CommRing K] (n : ℕ) :
    E n K →+* Module.End K ((Fin n → K) × (Fin n → K)) :=
  (LinearMap.prodMapRingHom K (Fin n → K) (Fin n → K)).comp
    (RingHom.prodMap (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] _).toRingHom
      (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] _).toRingHom)

theorem eAct_injective (K : Type*) [CommRing K] (n : ℕ) : Function.Injective (eAct K n) := by
  intro x y h
  have h1 : ∀ v, (x.1 *ᵥ v, x.2 *ᵥ v) = (y.1 *ᵥ v, y.2 *ᵥ v) := fun v => by
    have := LinearMap.congr_fun h (v, v)
    simpa [eAct] using this
  refine Prod.ext ?_ ?_
  · exact Matrix.toLin'.injective (LinearMap.ext fun v => (Prod.ext_iff.1 (h1 v)).1)
  · exact Matrix.toLin'.injective (LinearMap.ext fun v => (Prod.ext_iff.1 (h1 v)).2)

/-- **The dimension bound**, by counting (`lem:obstruction-space-structure`). Let `V` be a finite `K`-space with
a faithful action `ρ` of `F`, and let `Φ` kill `rad F`. Every simple submodule `N` of `M` over the
image of `Φ` has at most `|V|` elements. With the layers `V_k = J^k V`, write `N ≅ (F/J)/𝔪` and
choose a complement of `𝔪`; it gives a nonzero idempotent `ε` with `𝔪 ε = 0`. A lift `e` of `ε` is
not nilpotent, so `e w ∉ V_{k+1}` for some `k` and `w ∈ V_k`. Then `a ↦ [a e w]` embeds `N` into
`V/V_{k+1}`. -/
theorem card_simple_le {V : Type*} [AddCommGroup V] [Module K V] [Finite V]
    (ρ : F →+* Module.End K V) (hρ : Function.Injective ρ) [FiniteDimensional K (E n K)]
    (hJ : ∀ a ∈ Ring.jacobson F, Φ a = 0) (N : Submodule (phiAlg F Φ hscal) M)
    (hN : IsAtom N) : Nat.card N ≤ Nat.card V := by
  classical
  have : IsArtinianRing F := IsArtinianRing.of_finite K F
  -- `Φ` as a surjection onto its image, and its factorization through `F/rad F`
  let f : F →+* phiAlg F Φ hscal := Φ.codRestrict (phiAlg F Φ hscal) (mem_phiAlg F Φ hscal)
  have hf : Function.Surjective f := by
    rintro ⟨x, a, rfl⟩
    exact ⟨a, rfl⟩
  have hfJ : ∀ a ∈ (Ring.jacobson F), f a = 0 := fun a ha => Subtype.ext (hJ a ha)
  obtain ⟨g, hg⟩ : ∃ g : F ⧸ Ring.jacobson F →+* phiAlg F Φ hscal,
      ∀ a : F, g (Ideal.Quotient.mk (Ring.jacobson F) a) = f a :=
    ⟨Ideal.Quotient.lift (Ring.jacobson F) f hfJ, fun _ => rfl⟩
  let _ : Module F V := Module.compHom V ρ
  -- a nonzero element of `N`
  obtain ⟨x, hxN, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN.1
  have hgen : ∀ y ∈ N, y ≠ 0 → ∀ z ∈ N, ∃ a : F, f a • y = z := by
    intro y hyN hy z hzN
    have hspan : Submodule.span (phiAlg F Φ hscal) {y} = N := by
      refine (hN.le_iff.1 ((Submodule.span_singleton_le_iff_mem _ _).2 hyN)).resolve_left ?_
      rw [Submodule.span_singleton_eq_bot]; exact hy
    have hzy : z ∈ Submodule.span (phiAlg F Φ hscal) {y} := hspan ▸ hzN
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 hzy
    obtain ⟨a, rfl⟩ := hf α
    exact ⟨a, hα⟩
  -- the annihilator of `x` in `F/rad F` and an idempotent in a complement
  let 𝔪 : Submodule (F ⧸ (Ring.jacobson F)) (F ⧸ (Ring.jacobson F)) :=
    { carrier := {c | g c • x = 0}
      add_mem' := fun {c d} (hc : g c • x = 0) (hd : g d • x = 0) =>
        show g (c + d) • x = 0 by rw [map_add, add_smul, hc, hd, add_zero]
      zero_mem' := show g 0 • x = 0 by rw [map_zero, zero_smul]
      smul_mem' := fun c d (hd : g d • x = 0) =>
        show g (c • d) • x = 0 by rw [smul_eq_mul, map_mul, mul_smul, hd, smul_zero] }
  have h𝔪 : ∀ c, c ∈ 𝔪 ↔ g c • x = 0 := fun _ => Iff.rfl
  obtain ⟨L, hc⟩ := exists_isCompl 𝔪
  obtain ⟨ε₁, hε₁, ε₂, hε₂, hε⟩ := Submodule.mem_sup.1 (hc.2.eq_top ▸ Submodule.mem_top (x := 1))
  have hdisj : ∀ z, z ∈ 𝔪 → z ∈ L → z = 0 := fun z h1 h2 =>
    (Submodule.disjoint_def.1 hc.1) z h1 h2
  have hann : ∀ a ∈ 𝔪, a * ε₂ = 0 := by
    intro a ha
    refine hdisj _ ?_ (L.smul_mem a hε₂)
    have : a * ε₂ = a - a * ε₁ := by
      rw [eq_sub_iff_add_eq, ← mul_add, add_comm, hε, mul_one]
    rw [this]
    exact 𝔪.sub_mem ha (𝔪.smul_mem a hε₁)
  have hidem : IsIdempotentElem ε₂ := by
    have h0 : ε₂ * ε₁ = 0 := by
      refine hdisj _ (𝔪.smul_mem ε₂ hε₁) ?_
      have : ε₂ * ε₁ = ε₂ - ε₂ * ε₂ := by rw [eq_sub_iff_add_eq, ← mul_add, hε, mul_one]
      rw [this]
      exact L.sub_mem hε₂ (L.smul_mem ε₂ hε₂)
    show ε₂ * ε₂ = ε₂
    calc ε₂ * ε₂ = ε₂ * (ε₁ + ε₂) := by rw [mul_add, h0, zero_add]
      _ = ε₂ := by rw [hε, mul_one]
  have hε₂0 : ε₂ ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hε
    have : (1 : F ⧸ (Ring.jacobson F)) ∈ 𝔪 := hε ▸ hε₁
    rw [h𝔪, map_one, one_smul] at this
    exact hx this
  obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective ε₂
  -- the layers `V_k = (Ring.jacobson F)^k V`
  let Vk : ℕ → Submodule F V := fun k => Submodule.span F {v | ∃ y ∈ (Ring.jacobson F) ^ k, ∃ u : V, y • u = v}
  have hstep : ∀ k, ∀ v ∈ Vk k, ∀ j ∈ (Ring.jacobson F), j • v ∈ Vk (k + 1) := by
    intro k v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨y, hy, u, rfl⟩ := hv
      intro j hj
      refine Submodule.subset_span ⟨j * y, ?_, u, mul_smul j y u⟩
      rw [Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul hj hy
    | zero => intro j _; rw [smul_zero]; exact zero_mem _
    | add v w _ _ hv hw => intro j hj; rw [smul_add]; exact add_mem (hv j hj) (hw j hj)
    | smul r v _ hv =>
      intro j hj
      rw [← mul_smul]
      exact hv _ ((Ring.jacobson F).mul_mem_right r hj)
  have hV0 : Vk 0 = ⊤ := by
    refine eq_top_iff.2 fun v _ => Submodule.subset_span ⟨1, ?_, v, one_smul F v⟩
    rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
  obtain ⟨t, ht⟩ := IsArtinianRing.isNilpotent_jacobson F
  have hVt : Vk t = ⊥ := by
    refine (Submodule.span_eq_bot).2 ?_
    rintro _ ⟨y, hy, u, rfl⟩
    rw [ht, Ideal.zero_eq_bot, Ideal.mem_bot] at hy
    rw [hy, zero_smul]
  -- `e` acts nontrivially on some layer
  obtain ⟨k, w, hw, hew⟩ : ∃ k, ∃ w ∈ Vk k, e • w ∉ Vk (k + 1) := by
    by_contra! H
    have hpow : ∀ k, ∀ v : V, e ^ k • v ∈ Vk k := by
      intro k
      induction k with
      | zero => intro v; rw [hV0]; trivial
      | succ k ih => intro v; rw [pow_succ', mul_smul]; exact H k _ (ih v)
    have hzero : ρ (e ^ (t + 1)) = 0 := by
      refine LinearMap.ext fun v => ?_
      have h1 : e ^ t • (e • v) ∈ Vk t := hpow t _
      rw [hVt, Submodule.mem_bot, ← mul_smul, ← pow_succ] at h1
      exact h1
    have he0 : e ^ (t + 1) = 0 := hρ (hzero.trans (map_zero ρ).symm)
    apply hε₂0
    rw [← hidem.pow_succ_eq t, ← he, ← map_pow, he0, map_zero]
  -- the embedding of `N` into the layer quotient
  let W := V ⧸ Vk (k + 1)
  let φ : F →+ M :=
    (LinearMap.toSpanSingleton (phiAlg F Φ hscal) M x).toAddMonoidHom.comp f.toAddMonoidHom
  let θ : F →+ W := ((Vk (k + 1)).mkQ.toAddMonoidHom).comp
    (LinearMap.toSpanSingleton F V (e • w)).toAddMonoidHom
  have hφa : ∀ a, φ a = f a • x := fun _ => rfl
  have hθa : ∀ a, θ a = Submodule.Quotient.mk (a • (e • w)) := fun _ => rfl
  have hrange : ∀ z, z ∈ N ↔ z ∈ φ.range := by
    intro z
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := hgen x hxN hx z hz
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      exact N.smul_mem (f a) hxN
  have hkerle : φ.ker ≤ θ.ker := by
    intro a ha
    rw [AddMonoidHom.mem_ker, hφa] at ha
    rw [AddMonoidHom.mem_ker, hθa, Submodule.Quotient.mk_eq_zero, ← mul_smul]
    have h1 : Ideal.Quotient.mk (Ring.jacobson F) a ∈ 𝔪 := by rw [h𝔪, hg]; exact ha
    have h2 : a * e ∈ (Ring.jacobson F) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, he]; exact hann _ h1
    exact hstep k w hw _ h2
  have hkerge : θ.ker ≤ φ.ker := by
    intro a ha
    rw [AddMonoidHom.mem_ker, hθa, Submodule.Quotient.mk_eq_zero] at ha
    rw [AddMonoidHom.mem_ker, hφa]
    by_contra hax
    obtain ⟨s, hs⟩ := hgen _ (N.smul_mem (f a) hxN) hax x hxN
    have h1 : s * a - 1 ∈ φ.ker := by
      rw [AddMonoidHom.mem_ker, hφa, map_sub, map_mul, map_one, sub_smul, mul_smul, hs, one_smul,
        sub_self]
    have h2 := hkerle h1
    rw [AddMonoidHom.mem_ker, hθa, Submodule.Quotient.mk_eq_zero, sub_smul, one_smul,
      mul_smul] at h2
    have h3 : s • a • e • w ∈ Vk (k + 1) := (Vk (k + 1)).smul_mem s ha
    exact hew (by simpa using (Vk (k + 1)).sub_mem h3 h2)
  have hker : φ.ker = θ.ker := le_antisymm hkerle hkerge
  -- cardinalities
  have hcardN : Nat.card N = Nat.card θ.range := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hrange),
      ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv,
      Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hker).toEquiv,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange θ).toEquiv]
  have : Finite W := Finite.of_surjective _ (Submodule.mkQ_surjective (Vk (k + 1)))
  rw [hcardN]
  exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
    (Nat.card_le_card_of_surjective _ (Submodule.mkQ_surjective (Vk (k + 1))))

/-- **The dimension bound** (`lem:obstruction-space-structure`). If `Φ` kills `rad F`, every simple submodule
of `M` over the image of `Φ` has dimension at most `2n`: apply `card_simple_le` to the faithful
module `V = K^n × K^n` of `F`, which has `q^{2n}` elements. -/
theorem finrank_simple_le [Fintype K] [FiniteDimensional K M]
    (hJ : ∀ a ∈ Ring.jacobson F, Φ a = 0) (N : Submodule (phiAlg F Φ hscal) M)
    [IsSimpleModule (phiAlg F Φ hscal) N] :
    Module.finrank K (N.restrictScalars K) ≤ 2 * n := by
  have hcard := card_simple_le F Φ hscal ((eAct K n).comp F.val.toRingHom)
    ((eAct_injective K n).comp Subtype.val_injective) hJ N (isSimpleModule_iff_isAtom.1 ‹_›)
  have hcardV : Nat.card ((Fin n → K) × (Fin n → K)) = Nat.card K ^ (2 * n) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_add, two_mul]
  have hfin : Nat.card N = Nat.card K ^ Module.finrank K (N.restrictScalars K) :=
    Module.natCard_eq_pow_finrank (K := K) (V := N.restrictScalars K)
  have hq : 1 < Nat.card K := Finite.one_lt_card
  rw [← Nat.pow_le_pow_iff_right hq, ← hfin, ← hcardV]
  exact hcard

include hscal in
/-- **Decomposition into small invariant summands** (`lem:obstruction-space-structure`). If `Φ` kills
`rad F`, then `M` is an internal direct sum of nonzero `K`-subspaces, each invariant under every
`Φ(a)` and of dimension at most `2n`: the summands of a decomposition of the semisimple module
`M` over the image of `Φ` into simple submodules. -/
theorem exists_isInternal_phi [Fintype K] [FiniteDimensional K M]
    (hJ : ∀ a ∈ Ring.jacobson F, Φ a = 0) :
    ∃ (r : ℕ) (W : Fin r → Submodule K M), (∀ j, W j ≠ ⊥) ∧
      (∀ j (a : F), (W j).map (Φ a) ≤ W j) ∧
      (∀ j, Module.finrank K (W j) ≤ 2 * n) ∧ DirectSum.IsInternal W := by
  classical
  have : IsSemisimpleRing (phiAlg F Φ hscal) := isSemisimpleRing_phiAlg F Φ hscal hJ
  obtain ⟨s, hind, htop, hsimple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (phiAlg F Φ hscal) M
  have : IsNoetherian (phiAlg F Φ hscal) M := isNoetherian_of_tower K inferInstance
  have : Finite s := (WellFoundedGT.finite_of_sSupIndep hind).to_subtype
  let e : s ≃ Fin (Nat.card s) := Finite.equivFin s
  let A : Fin (Nat.card s) → Submodule (phiAlg F Φ hscal) M := fun j => (e.symm j).1
  have hA : iSupIndep A := ((sSupIndep_iff s).1 hind).comp e.symm.injective
  have hAtop : ⨆ j, A j = ⊤ := by
    rw [← htop, sSup_eq_iSup']
    exact e.symm.iSup_comp (g := fun i : s => (i : Submodule (phiAlg F Φ hscal) M))
  refine ⟨Nat.card s, fun j => (A j).restrictScalars K, fun j => ?_, fun j a => ?_,
    fun j => ?_, ?_⟩
  · rw [Ne, Submodule.restrictScalars_eq_bot_iff]
    exact (isSimpleModule_iff_isAtom.1 (hsimple _ (e.symm j).2)).1
  · rintro _ ⟨v, hv, rfl⟩
    exact (A j).smul_mem (⟨Φ a, mem_phiAlg F Φ hscal a⟩ : phiAlg F Φ hscal) hv
  · have := hsimple _ (e.symm j).2
    exact finrank_simple_le F Φ hscal hJ (A j)
  · refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · intro j
      have h := hA j
      rw [← Submodule.disjoint_restrictScalars_iff K] at h
      simpa only [Submodule.restrictScalars_iSup] using h
    · rw [← Submodule.restrictScalars_iSup, hAtop, Submodule.restrictScalars_top]

end ImageAlgebra

end GroupIso.MTC
