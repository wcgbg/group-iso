import GroupIso.Classical.CharTwo
import GroupIso.Classical.CohomTransfer
import GroupIso.Cited.Structural.DjamentVespa2010
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Cubic pairing submodules and their cohomology

* **`tensor:pairing-submodule`** (definition): `pairingParam`, `pairingMap`,
  `pairingSub`; the triviality of the action on `B_i` and the equivariance of the insertion maps
  are `pairingInv_trivial` and `pairingMap_equivariant`.
* **`tensor:insertion-support`** (proof of `tensor:insertion-support`): `tensor_insertion_support`, stated
  after the characteristic-two lemmas that supply its containment. Proved: (i) is
  `pairingMap_injective` (proved); the containment in (ii) is `tensor_binary_insertion_support`
  for `p = 2` and `odd_containment` for odd `p`, from `odd_constituent_basic` (from
  `family_derived_transfer`), `odd_basic_hom_range` (proved; its
  one-factor case `odd_same_factor_hom_range` is proved for all four classical types by
  coordinate computations, `W5HomRange.same_factor_hom_range_linear`, `_symplectic`, `_unitary`
  and `_orthogonal`, no citation),
  `odd_basic_ext_vanish` (from `family_odd_whole_hom_full`) and
  `odd_semisimple_span` (proved); the socle assertion of (ii) is proved
  from the containment and `pairingSub_occursDeg2`. Clause (iii) is `tensor_insertion_support_alg`.
* **`tensor:cubic-cohomology`** (proof of `tensor:cubic-cohomology`): `tensor_cubic_cohomology` (the
  constructive consequence is reduced to the vanishing statement `tensor_cubic_vanishing`). The
  vanishing statement is assembled at the end of this file: a position whose factor occurs only
  once splits off by `family:product-cocycles` (`tensor_cubic_lonely₁`, `₂`, `₃`), and one factor
  is `tensor_cubic_one_factor` (odd characteristic by `tensor:odd-cubic-cohomology`; in
  characteristic 2 `tensor_cubic_sl` and the three lemmas below), inflated by
  `cubicVanish_comp_eval`.
* **`tensor:isotropic-trilinear`**: `tensor_isotropic_trilinear`.
* **`tensor:binary-insertion-support`**: `tensor_binary_insertion_support`. Proved: the
  weight-space exactness `weightKilled_of_occursDeg2`, Witt extension `wittExt_of_valid` (the
  cited [Taylor92, Thm 7.4]) and the case steps `binary_distinct_factors`, `binary_two_factors`,
  `binary_same_symplectic`, `binary_same_orthogonal`, `binary_same_unitary` and
  `binary_same_linear` are proved. See the module docstring of
  `GroupIso/Classical/Pairing/CubicA.lean`.
* **`tensor:binary-cubic-invariants`**: `tensor_binary_cubic_invariants`. Proved from
  `tensor:binary-insertion-support`, `pairingMap_injective` and `sRep_invariants_eq_bot`; the
  Hom assertion `orth_hom_cubic_zero` is derived from `T^D = 0` through the canonical element
  (`canonical_invariant`).
* **`tensor:gl-cohomology`**: `tensor_gl_cohomology` (assertions (ii), (iii), from the
  axioms `Cited.ffss99_*` and `family:determinant-transfer`),
  `tensor_gl_cohomology_invariants` (assertion (i)) and `tensor_gl_cohomology_det` (the
  determinant-character assertion).
* **`tensor:sp-cubic-cohomology`**: `tensor_sp_cubic_cohomology`, from the axioms
  `Cited.djamentVespa10_*` and the steps `sp_cubic_invariants`, `sp_pairing_coh_injective`,
  `sp_pairing_h1_surj`.
* **`tensor:su-cubic-cohomology`**: `tensor_su_cubic_cohomology`, from the steps
  `su_natural_h1`, `su_cubic_invariants`, `su_cubic_h1_quot` and `binary_pairingMap_injective`.
* **`tensor:omega-cubic-cohomology`**: `tensor_omega_cubic_cohomology`, from the steps
  `omega_natural_h1`, `omega_cubic_invariants`, `omega_cubic_h1_quot` and
  `binary_pairingMap_injective`.

Products of classical groups with a common defining field `K` are `KProd K ns Fm`; the factors
of a cubic module are basic modules `basicRep` (natural, dual, Frobenius twist). The cubic
module is `T = T₁ ⊗ (T₂ ⊗ T₃)` (Mathlib tensor products over `K`).
-/

namespace GroupIso.Classical

open Matrix
open scoped TensorProduct

/-! ## Products with a common defining field -/

section KProd

variable (K : Type) [Field K] {t : ℕ} (ns : Fin t → ℕ)

/-- A product `D = ∏_i Cl(n_i, K)` of derived classical groups with common defining field `K`
(`tensor:pairing-submodule`). -/
abbrev KProd (Fm : ∀ i, ClForm K (ns i)) : Type := (i : Fin t) → (Fm i).derived

variable {K ns}

/-- The natural, dual or Frobenius-twisted module `V_i^{[r]}` (or its dual) of factor `i`. -/
noncomputable def basicRep (p : ℕ) [Fact p.Prime] [CharP K p] {Fm : ∀ i, ClForm K (ns i)}
    (i : Fin t) (r : ℕ) (dual : Bool) : Representation K (KProd K ns Fm) (Fin (ns i) → K) :=
  matRep ((twistDualHom p (ns i) r dual).comp ((Fm i).derived.subtype.comp (Pi.evalMonoidHom _ i)))

/-- Every factor valid and in the given range: natural dimension `≥ n₀` and Witt index `≥ w₀`. -/
def KProd.InRange (Fm : ∀ i, ClForm K (ns i)) (n₀ w₀ : ℕ) : Prop :=
  ∀ i, (Fm i).Valid ∧ n₀ ≤ ns i ∧ (Fm i).WittGE w₀

end KProd

/-! ## Definition `tensor:pairing-submodule` -/

section Pairing

variable {K D : Type} [Field K] [Group D] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
  (ρ₁ : Representation K D V₁) (ρ₂ : Representation K D V₂) (ρ₃ : Representation K D V₃)

/-- The cubic module `T = T₁ ⊗ T₂ ⊗ T₃`. -/
noncomputable def cubeRep : Representation K D (V₁ ⊗[K] (V₂ ⊗[K] V₃)) :=
  ρ₁.tprod (ρ₂.tprod ρ₃)

/-- `B₁ = (T₂ ⊗ T₃)^D`. -/
noncomputable def pB₁ : Submodule K (V₂ ⊗[K] V₃) := (ρ₂.tprod ρ₃).invariants
/-- `B₂ = (T₁ ⊗ T₃)^D`. -/
noncomputable def pB₂ : Submodule K (V₁ ⊗[K] V₃) := (ρ₁.tprod ρ₃).invariants
/-- `B₃ = (T₁ ⊗ T₂)^D`. -/
noncomputable def pB₃ : Submodule K (V₁ ⊗[K] V₂) := (ρ₁.tprod ρ₂).invariants

/-- The insertion `κ_{2,η}(v)`: `η = x ⊗ z ∈ T₁ ⊗ T₃`, `v ∈ T₂` gives `x ⊗ v ⊗ z`. -/
noncomputable def kappa₂ : (V₁ ⊗[K] V₃) ⊗[K] V₂ →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  (LinearMap.lTensor V₁ (TensorProduct.comm K V₃ V₂).toLinearMap).comp
    (TensorProduct.assoc K V₁ V₃ V₂).toLinearMap

/-- The insertion `κ_{3,η}(v)`: `η = x ⊗ y ∈ T₁ ⊗ T₂`, `v ∈ T₃` gives `x ⊗ y ⊗ v`. -/
noncomputable def kappa₃ : (V₁ ⊗[K] V₂) ⊗[K] V₃ →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  (TensorProduct.assoc K V₁ V₂ V₃).toLinearMap

/-- The pairing parameter space `𝒫(T) = ⊕_i T_i ⊗ B_i` (`tensor:pairing-submodule`). -/
abbrev pairingParam : Type :=
  (V₁ ⊗[K] pB₁ ρ₂ ρ₃) × (pB₂ ρ₁ ρ₃ ⊗[K] V₂) × (pB₃ ρ₁ ρ₂ ⊗[K] V₃)

/-- The insertion map `𝒥_T : 𝒫(T) → T`, `v ⊗ η ↦ κ_{i,η}(v)` on `T_i ⊗ B_i` (`tensor:pairing-submodule`). -/
noncomputable def pairingMap : pairingParam ρ₁ ρ₂ ρ₃ →ₗ[K] V₁ ⊗[K] (V₂ ⊗[K] V₃) :=
  LinearMap.coprod (LinearMap.lTensor V₁ (pB₁ ρ₂ ρ₃).subtype)
    (LinearMap.coprod ((kappa₂ (K := K)).comp (LinearMap.rTensor V₂ (pB₂ ρ₁ ρ₃).subtype))
      ((kappa₃ (K := K)).comp (LinearMap.rTensor V₃ (pB₃ ρ₁ ρ₂).subtype)))

/-- **`tensor:pairing-submodule`**: the pairing submodule `J(T) = im 𝒥_T`. -/
noncomputable def pairingSub : Submodule K (V₁ ⊗[K] (V₂ ⊗[K] V₃)) :=
  LinearMap.range (pairingMap ρ₁ ρ₂ ρ₃)

/-- The action of `D` on `𝒫(T)`: natural on `T_i`, trivial on `B_i`. -/
noncomputable def paramRep : Representation K D (pairingParam ρ₁ ρ₂ ρ₃) where
  toFun g := ((ρ₁ g).rTensor _).prodMap (((ρ₂ g).lTensor _).prodMap ((ρ₃ g).lTensor _))
  map_one' := by ext <;> simp
  map_mul' g h := by
    ext <;> simp

/-- `tensor:pairing-submodule`: each `B_i` has trivial `D`-action. -/
theorem pairingInv_trivial (g : D) :
    (∀ η ∈ pB₁ ρ₂ ρ₃, (ρ₂.tprod ρ₃) g η = η) ∧ (∀ η ∈ pB₂ ρ₁ ρ₃, (ρ₁.tprod ρ₃) g η = η) ∧
      ∀ η ∈ pB₃ ρ₁ ρ₂, (ρ₁.tprod ρ₂) g η = η :=
  ⟨fun _ h => h g, fun _ h => h g, fun _ h => h g⟩

theorem kappa₂_equivariant (g : D) (η : V₁ ⊗[K] V₃) (v : V₂) :
    kappa₂ ((ρ₁.tprod ρ₃) g η ⊗ₜ ρ₂ g v) = cubeRep ρ₁ ρ₂ ρ₃ g (kappa₂ (η ⊗ₜ v)) := by
  induction η using TensorProduct.inductionOn with
  | tmul x z => simp [kappa₂, cubeRep, Representation.tprod_apply]
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]

theorem kappa₃_equivariant (g : D) (η : V₁ ⊗[K] V₂) (v : V₃) :
    kappa₃ ((ρ₁.tprod ρ₂) g η ⊗ₜ ρ₃ g v) = cubeRep ρ₁ ρ₂ ρ₃ g (kappa₃ (η ⊗ₜ v)) := by
  induction η using TensorProduct.inductionOn with
  | tmul x z => simp [kappa₃, cubeRep, Representation.tprod_apply]
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]

/-- `tensor:pairing-submodule`: the insertion map is `D`-equivariant. -/
theorem pairingMap_equivariant (g : D) :
    pairingMap ρ₁ ρ₂ ρ₃ ∘ₗ paramRep ρ₁ ρ₂ ρ₃ g = cubeRep ρ₁ ρ₂ ρ₃ g ∘ₗ pairingMap ρ₁ ρ₂ ρ₃ := by
  apply LinearMap.prod_ext
  · apply TensorProduct.ext'
    intro v η
    have hη : TensorProduct.map (ρ₂ g) (ρ₃ g) (η : V₂ ⊗[K] V₃) = η := by
      simpa [Representation.tprod_apply] using η.2 g
    simp [pairingMap, paramRep, cubeRep, Representation.tprod_apply, hη]
  apply LinearMap.prod_ext
  · apply TensorProduct.ext'
    intro η v
    have hη : (ρ₁.tprod ρ₃) g η = η := η.2 g
    have := kappa₂_equivariant ρ₁ ρ₂ ρ₃ g η v
    rw [hη] at this
    simpa [pairingMap, paramRep] using this
  · apply TensorProduct.ext'
    intro η v
    have hη : (ρ₁.tprod ρ₂) g η = η := η.2 g
    have := kappa₃_equivariant ρ₁ ρ₂ ρ₃ g η v
    rw [hη] at this
    simpa [pairingMap, paramRep] using this

end Pairing

/-! ## Degree-two occurrence -/

section Occurs

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- A basic module or the trivial line: `none` is the trivial line `K`, `some (i, r, dual)` is
`V_i^{[r]}` or its dual. -/
noncomputable def slotRep (p : ℕ) [Fact p.Prime] [CharP K p] :
    (s : Option (Fin t × ℕ × Bool)) → Representation K (KProd K ns Fm)
      (Fin (s.elim 1 fun s => ns s.1) → K)
  | none => 1
  | some (i, r, dual) => basicRep p i r dual

/-- A simple subquotient `N/P` of `ρ` **occurs in degree at most two** (`family:classical-groups-over-finite-fields`): it is
isomorphic to a composition factor (simple subquotient) of a tensor product of at most two
natural, dual or twisted modules; degree zero includes the trivial module. -/
def OccursDeg2 {W : Type} [AddCommGroup W] [Module K W] (ρ : Representation K (KProd K ns Fm) W)
    (N P : Submodule K W) : Prop :=
  ∃ (s₁ s₂ : Option (Fin t × ℕ × Bool)) (N' P' : Submodule K _),
    IsSimpleSubquot ((slotRep (Fm := Fm) p s₁).tprod (slotRep (Fm := Fm) p s₂)) N' P' ∧
    SubquotIso ρ N P ((slotRep (Fm := Fm) p s₁).tprod (slotRep (Fm := Fm) p s₂)) N' P'

end Occurs

/-! ## Cubic modules of a product with common field -/

section Cubic

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {t : ℕ}
  {ns : Fin t → ℕ} {Fm : ∀ i, ClForm K (ns i)}

/-- A cubic slot: a natural, dual or twisted module `(i, r, dual)` of one factor. -/
abbrev Slot (t : ℕ) := Fin t × ℕ × Bool

/-- The representation on a slot. -/
noncomputable def sRep (p : ℕ) [Fact p.Prime] [CharP K p] (s : Slot t) :
    Representation K (KProd K ns Fm) (Fin (ns s.1) → K) :=
  basicRep p s.1 s.2.1 s.2.2

end Cubic

/-! ## Characteristic-two tools -/

/-! ## Hyperbolic bases and trilinear forms supported on pairs (`family:char2-invariant-tools`) -/

section Hyperbolic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The Gram matrix of a symplectic family indexed by `Fin m × Bool`. -/
def hypGram {m : ℕ} (p q : Fin m × Bool) : K :=
  if p.1 = q.1 ∧ p.2 ≠ q.2 then (if p.2 then -1 else 1) else 0

/-- The partner of a hyperbolic basis index. -/
def hypPt {m : ℕ} (p : Fin m × Bool) : Fin m × Bool := (p.1, !p.2)

/-- The sign `b(v_p, v_{π p})`. -/
def hypSn {m : ℕ} (p : Fin m × Bool) : K := if p.2 then -1 else 1

/-- Rotation of the arguments of a trilinear form: `triRot G x y z = G y z x`. -/
def triRot (G : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) : V →ₗ[K] V →ₗ[K] V →ₗ[K] K :=
  ((LinearMap.lflip (R₀ := K)).toLinearMap ∘ₗ G).flip

@[simp] theorem triRot_apply (G : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (x y z : V) :
    triRot G x y z = G y z x := rfl

section Basis

variable {m : ℕ} (B : V →ₗ[K] V →ₗ[K] K) (v : Fin m × Bool → V)
  (hgram : ∀ p q, B (v p) (v q) = hypGram p q)

/-- A trilinear form vanishing on `B`-orthogonal triples. -/
def TriOrth (G : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) : Prop :=
  ∀ x y z, B x y = 0 → B x z = 0 → B y z = 0 → G x y z = 0

theorem hypSn_mul_self {m : ℕ} (p : Fin m × Bool) : (hypSn p : K) * hypSn p = 1 := by
  unfold hypSn; split <;> simp

theorem hypSn_pt {m : ℕ} (p : Fin m × Bool) : (hypSn (hypPt p) : K) = - hypSn p := by
  unfold hypSn hypPt; cases p.2 <;> simp

theorem hypPt_hypPt {m : ℕ} (p : Fin m × Bool) : hypPt (hypPt p) = p := by
  simp [hypPt]

include hgram in
theorem hyp_gram_pt (p : Fin m × Bool) : B (v p) (v (hypPt p)) = hypSn p := by
  rw [hgram]; simp [hypGram, hypPt, hypSn]

include hgram in
theorem hyp_gram_self (p : Fin m × Bool) : B (v p) (v p) = 0 := by
  rw [hgram]; simp [hypGram]

include hgram in
theorem hyp_gram_ne (p q : Fin m × Bool) (h : p.1 ≠ q.1) : B (v p) (v q) = 0 := by
  rw [hgram]; simp [hypGram, h]

theorem hyp_same_plane {p q : Fin m × Bool} (h : p.1 = q.1) : q = p ∨ q = hypPt p := by
  obtain ⟨i, b⟩ := p; obtain ⟨j, c⟩ := q
  simp only at h; subst h
  cases b <;> cases c <;> simp [hypPt]

theorem hyp_third_plane (hm : 3 ≤ m) (i j : Fin m) : ∃ k, k ≠ i ∧ k ≠ j := by
  have : ({i, j} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_le_two) (by omega)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk⟩

include hgram in
/-- Constancy of the pairing coefficient in the free first position. -/
theorem hyp_pairing_rel (G : V →ₗ[K] V →ₗ[K] V →ₗ[K] K)
    (hG : TriOrth B G) (p q q' : Fin m × Bool) (hpq : p.1 ≠ q.1) (hpq' : p.1 ≠ q'.1)
    (hqq' : q.1 ≠ q'.1) :
    hypSn q' * G (v p) (v q) (v (hypPt q)) = hypSn q * G (v p) (v q') (v (hypPt q')) := by
  have hz : ∀ a b c : Fin m × Bool, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 →
      G (v a) (v b) (v c) = 0 := fun a b c hab hac hbc =>
    hG _ _ _ (hyp_gram_ne B v hgram _ _ hab) (hyp_gram_ne B v hgram _ _ hac) (hyp_gram_ne B v hgram _ _ hbc)
  have h := hG (v p) (v q + v q') ((hypSn q' : K) • v (hypPt q) - (hypSn q : K) • v (hypPt q'))
    (by simp [hyp_gram_ne B v hgram _ _ hpq, hyp_gram_ne B v hgram _ _ hpq'])
    (by simp [hyp_gram_ne B v hgram p (hypPt q) hpq, hyp_gram_ne B v hgram p (hypPt q') hpq'])
    (by
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, smul_eq_mul]
      rw [hyp_gram_pt B v hgram, hyp_gram_pt B v hgram, hyp_gram_ne B v hgram q (hypPt q') hqq',
        hyp_gram_ne B v hgram q' (hypPt q) (Ne.symm hqq')]
      ring)
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, smul_eq_mul] at h
  rw [hz p q (hypPt q') hpq hpq' hqq', hz p q' (hypPt q) hpq' hpq (Ne.symm hqq')] at h
  linear_combination h

include hgram in
theorem hyp_pairing_coeff (hm : 3 ≤ m)
    (G : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (hG : TriOrth B G) :
    ∃ a : Fin m × Bool → K, ∀ p q : Fin m × Bool, q.1 ≠ p.1 →
      G (v p) (v q) (v (hypPt q)) = hypSn q * a p := by
  choose k0 hk0 using fun p : Fin m × Bool => hyp_third_plane hm p.1 p.1
  refine ⟨fun p => G (v p) (v (k0 p, false)) (v (hypPt (k0 p, false))), fun p q hqp => ?_⟩
  have hs0 : hypSn ((k0 p, false) : Fin m × Bool) = (1 : K) := by simp [hypSn]
  by_cases hq : q.1 = k0 p
  · obtain ⟨r, hr1, hr2⟩ := hyp_third_plane hm p.1 (k0 p)
    have e1 := hyp_pairing_rel B v hgram G hG p q (r, false) (Ne.symm hqp) (Ne.symm hr1)
      (by simp [hq, Ne.symm hr2])
    have e2 := hyp_pairing_rel B v hgram G hG p (k0 p, false) (r, false)
      (Ne.symm (hk0 p).1) (Ne.symm hr1) (by simp [Ne.symm hr2])
    have hsr : hypSn ((r, false) : Fin m × Bool) = (1 : K) := by simp [hypSn]
    rw [hsr, one_mul] at e1 e2
    rw [hs0, one_mul] at e2
    simp only
    rw [e1, ← e2]
  · have e := hyp_pairing_rel B v hgram G hG p q (k0 p, false) (Ne.symm hqp)
      (Ne.symm (hk0 p).1) hq
    rw [hs0, one_mul] at e
    exact e

include hgram in
/-- The mixed coefficients inside one hyperbolic plane vanish. -/
theorem hyp_plane_coeff (hm : 3 ≤ m) (G : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (hG : TriOrth B G)
    (hG0 : ∀ a b c : Fin m × Bool, ¬(a.1 = b.1 ∧ b.1 = c.1) → G (v a) (v b) (v c) = 0)
    (p : Fin m × Bool) : G (v p) (v p) (v (hypPt p)) = 0 := by
  obtain ⟨j, hj, -⟩ := hyp_third_plane hm p.1 p.1
  obtain ⟨k, hk1, hk2⟩ := hyp_third_plane hm p.1 j
  set jj : Fin m × Bool := (j, false)
  set kk : Fin m × Bool := (k, false)
  have hsj : hypSn jj = (1 : K) := by simp [hypSn, jj]
  have hsk : hypSn kk = (1 : K) := by simp [hypSn, kk]
  have hpj : p.1 ≠ jj.1 := Ne.symm hj
  have hpk : p.1 ≠ kk.1 := Ne.symm hk1
  have hjk : jj.1 ≠ kk.1 := Ne.symm hk2
  have hz1 : ∀ a b c : Fin m × Bool, a.1 ≠ b.1 → G (v a) (v b) (v c) = 0 :=
    fun a b c h => hG0 a b c fun h' => h h'.1
  have hz2 : ∀ a b c : Fin m × Bool, b.1 ≠ c.1 → G (v a) (v b) (v c) = 0 :=
    fun a b c h => hG0 a b c fun h' => h h'.2
  have hptp : ∀ a : Fin m × Bool, (hypPt a).1 = a.1 := fun a => rfl
  have h := hG (v p + v jj) (v p + v kk) (v (hypPt p) - (hypSn p : K) • v (hypPt jj) - (hypSn p : K) • v (hypPt kk))
    (by
      simp only [map_add, LinearMap.add_apply]
      rw [hyp_gram_self B v hgram, hyp_gram_ne B v hgram _ _ hpk, hyp_gram_ne B v hgram _ _ (Ne.symm hpj),
        hyp_gram_ne B v hgram _ _ hjk]
      ring)
    (by
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, smul_eq_mul]
      rw [hyp_gram_pt B v hgram, hyp_gram_pt B v hgram, hsj,
        hyp_gram_ne B v hgram p (hypPt jj) hpj, hyp_gram_ne B v hgram p (hypPt kk) hpk,
        hyp_gram_ne B v hgram jj (hypPt p) (Ne.symm hpj), hyp_gram_ne B v hgram jj (hypPt kk) hjk]
      ring)
    (by
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, smul_eq_mul]
      rw [hyp_gram_pt B v hgram, hyp_gram_pt B v hgram, hsk,
        hyp_gram_ne B v hgram p (hypPt jj) hpj, hyp_gram_ne B v hgram p (hypPt kk) hpk,
        hyp_gram_ne B v hgram kk (hypPt p) (Ne.symm hpk), hyp_gram_ne B v hgram kk (hypPt jj) (Ne.symm hjk)]
      ring)
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, smul_eq_mul] at h
  have hjp : jj.1 ≠ p.1 := Ne.symm hpj
  simp only [hz1 p kk _ hpk, hz1 jj p _ hjp, hz1 jj kk _ hjk,
    hz2 p p (hypPt jj) (by rw [hptp]; exact hpj), hz2 p p (hypPt kk) (by rw [hptp]; exact hpk),
    add_zero, mul_zero, sub_zero] at h
  linear_combination h

end Basis

/-- **Trilinear forms vanishing on orthogonal triples**, for a nondegenerate alternating form
with a hyperbolic basis of at least three planes. -/
theorem trilinear_of_sympl_basis {m : ℕ} (hm : 3 ≤ m) (B : V →ₗ[K] V →ₗ[K] K)
    (hskew : ∀ x y, B x y = - B y x) (bs : Module.Basis (Fin m × Bool) K V)
    (hgram : ∀ p q, B (bs p) (bs q) = hypGram p q)
    (F : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (hF : TriOrth B F) :
    ∃ ℓ₁ ℓ₂ ℓ₃ : Module.Dual K V, ∀ x y z,
      F x y z = ℓ₁ x * B y z + ℓ₂ y * B x z + ℓ₃ z * B x y := by
  have hrot : ∀ G, TriOrth B G → TriOrth B (triRot G) := by
    intro G hG x y z hxy hxz hyz
    rw [triRot_apply]
    exact hG _ _ _ hyz (by rw [hskew, hxy, neg_zero]) (by rw [hskew, hxz, neg_zero])
  obtain ⟨a₁, ha₁⟩ := hyp_pairing_coeff B bs hgram hm F hF
  obtain ⟨a₂, ha₂⟩ := hyp_pairing_coeff B bs hgram hm (triRot (triRot F)) (hrot _ (hrot _ hF))
  obtain ⟨a₃, ha₃⟩ := hyp_pairing_coeff B bs hgram hm (triRot F) (hrot _ hF)
  let ℓ : (Fin m × Bool → K) → Module.Dual K V := fun a => ∑ p, a p • bs.coord p
  have hℓ : ∀ a q, ℓ a (bs q) = a q := by
    intro a q
    simp [ℓ, Module.Basis.coord_apply, Finsupp.single_apply]
  set b₂ : Fin m × Bool → K := fun q => - a₂ q
  refine ⟨ℓ a₁, ℓ b₂, ℓ a₃, ?_⟩
  -- the pairing form
  let Pb : V →ₗ[K] V →ₗ[K] V →ₗ[K] K :=
    (ℓ a₁).smulRight B + ((ℓ b₂).smulRight B).flip +
      B.compr₂ (LinearMap.smulRight LinearMap.id (ℓ a₃))
  have hPb : ∀ x y z, Pb x y z = ℓ a₁ x * B y z + ℓ b₂ y * B x z + ℓ a₃ z * B x y := by
    intro x y z
    simp [Pb, mul_comm]
  set G : V →ₗ[K] V →ₗ[K] V →ₗ[K] K := F + (-1 : K) • Pb with hGdef
  have hGapp : ∀ x y z, G x y z = F x y z - Pb x y z := fun x y z => by
    simp only [hGdef, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have hG : TriOrth B G := by
    intro x y z hxy hxz hyz
    rw [hGapp, hF x y z hxy hxz hyz, hPb, hxy, hxz, hyz]
    ring
  have hPv : ∀ p q r, Pb (bs p) (bs q) (bs r) = a₁ p * hypGram q r + b₂ q * hypGram p r + a₃ r * hypGram p q := by
    intro p q r
    rw [hPb, hℓ, hℓ, hℓ, hgram, hgram, hgram]
  have hsgpt : ∀ p : Fin m × Bool, hypGram p (hypPt p) = (hypSn p : K) := fun p => by simp [hypGram, hypPt, hypSn]
  have hsgself : ∀ p : Fin m × Bool, hypGram p p = (0 : K) := fun p => by simp [hypGram]
  have hsgne : ∀ p q : Fin m × Bool, p.1 ≠ q.1 → hypGram p q = (0 : K) := fun p q h => by simp [hypGram, h]
  have hzF : ∀ p q r : Fin m × Bool, hypGram p q = (0 : K) → hypGram p r = (0 : K) → hypGram q r = (0 : K) →
      G (bs p) (bs q) (bs r) = 0 := fun p q r h1 h2 h3 =>
    hG _ _ _ (by rw [hgram, h1]) (by rw [hgram, h2]) (by rw [hgram, h3])
  -- coefficients off single planes
  have hG0 : ∀ p q r : Fin m × Bool, ¬(p.1 = q.1 ∧ q.1 = r.1) → G (bs p) (bs q) (bs r) = 0 := by
    intro p q r h
    by_cases hqr : q.1 = r.1
    · have hpq : p.1 ≠ q.1 := fun h' => h ⟨h', hqr⟩
      rcases hyp_same_plane hqr with rfl | rfl
      · exact hzF _ _ _ (hsgne _ _ hpq) (hsgne _ _ hpq) (hsgself _)
      · rw [hGapp, ha₁ p q (Ne.symm hpq), hPv, hsgpt, hsgne p q hpq,
          hsgne p (hypPt q) hpq]
        ring
    by_cases hpr : p.1 = r.1
    · have hpq : p.1 ≠ q.1 := fun h' => hqr (h' ▸ hpr)
      rcases hyp_same_plane hpr with rfl | rfl
      · exact hzF _ _ _ (hsgne _ _ hpq) (hsgself _) (hsgne _ _ (Ne.symm hpq))
      · have := ha₂ q (hypPt p) (by simp [hypPt]; exact hpq)
        rw [triRot_apply, triRot_apply, hypPt_hypPt, hypSn_pt] at this
        rw [hGapp, this, hPv, hsgpt, hsgne p q hpq, hsgne q (hypPt p) (by simp [hypPt]; exact Ne.symm hpq)]
        simp only [b₂]
        ring
    by_cases hpq : p.1 = q.1
    · rcases hyp_same_plane hpq with rfl | rfl
      · exact hzF _ _ _ (hsgself _) (hsgne _ _ hpr) (hsgne _ _ hpr)
      · have := ha₃ r p hpr
        rw [triRot_apply] at this
        rw [hGapp, this, hPv, hsgpt, hsgne (hypPt p) r (by simp [hypPt]; exact hpr), hsgne p r hpr]
        ring
    · exact hzF _ _ _ (hsgne _ _ hpq) (hsgne _ _ hpr) (hsgne _ _ hqr)
  have hG0r : ∀ G' : V →ₗ[K] V →ₗ[K] V →ₗ[K] K,
      (∀ p q r : Fin m × Bool, ¬(p.1 = q.1 ∧ q.1 = r.1) → G' (bs p) (bs q) (bs r) = 0) →
      ∀ p q r : Fin m × Bool, ¬(p.1 = q.1 ∧ q.1 = r.1) → triRot G' (bs p) (bs q) (bs r) = 0 := by
    intro G' h p q r hpqr
    rw [triRot_apply]
    exact h _ _ _ fun h' => hpqr ⟨(h'.1.trans h'.2).symm, h'.1⟩
  have hP2 := hyp_plane_coeff B bs hgram hm G hG hG0
  have hP2r := hyp_plane_coeff B bs hgram hm (triRot G) (hrot _ hG) (hG0r _ hG0)
  have hP2rr := hyp_plane_coeff B bs hgram hm (triRot (triRot G)) (hrot _ (hrot _ hG))
    (hG0r _ (hG0r _ hG0))
  have hall : ∀ p q r, G (bs p) (bs q) (bs r) = 0 := by
    intro p q r
    by_cases h : p.1 = q.1 ∧ q.1 = r.1
    · obtain ⟨h1, h2⟩ := h
      have d1 := hyp_same_plane h1
      have d2 := hyp_same_plane (h1.trans h2)
      rcases d1 with rfl | rfl <;> rcases d2 with rfl | rfl
      · exact hzF _ _ _ (hsgself _) (hsgself _) (hsgself _)
      · exact hP2 q
      · have := hP2r r
        rwa [triRot_apply] at this
      · have := hP2rr (hypPt p)
        rwa [triRot_apply, triRot_apply, hypPt_hypPt] at this
    · exact hG0 p q r h
  have hGz : G = 0 := bs.ext fun p => bs.ext fun q => bs.ext fun r => by simpa using hall p q r
  intro x y z
  have := congrArg (fun H : V →ₗ[K] V →ₗ[K] V →ₗ[K] K => H x y z) hGz
  simp only [hGapp, LinearMap.zero_apply] at this
  rw [← hPb]
  exact sub_eq_zero.1 this

theorem exists_hyp_family [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ x, B x x = 0) :
    ∀ (W : Submodule K V), (∀ w ∈ W, (∀ u ∈ W, B w u = 0) → w = 0) →
    ∃ (m : ℕ) (v : Fin m × Bool → V), Submodule.span K (Set.range v) = W ∧
      ∀ p q, B (v p) (v q) = hypGram p q := by
  have hskew : ∀ x y, B x y = - B y x := by
    intro x y
    have := hB (x + y)
    simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at this
    linear_combination this
  intro W
  induction h : Module.finrank K W using Nat.strong_induction_on generalizing W with
  | _ N ih =>
  intro hW
  by_cases hbot : W = ⊥
  · refine ⟨0, fun p => p.1.elim0, ?_, fun p => p.1.elim0⟩
    rw [hbot, Submodule.span_eq_bot]
    rintro _ ⟨p, rfl⟩
    exact p.1.elim0
  obtain ⟨e, heW, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have : ∃ f' ∈ W, B e f' ≠ 0 := by
    by_contra hcon
    exact he0 (hW e heW fun u hu => by
      by_contra h
      exact hcon ⟨u, hu, h⟩)
  obtain ⟨f', hf'W, hef'⟩ := this
  set f := (B e f')⁻¹ • f' with hf
  have hfW : f ∈ W := W.smul_mem _ hf'W
  have hef : B e f = 1 := by simp [hf, hef']
  have hfe : B f e = -1 := by rw [hskew, hef]
  -- the orthogonal complement of the plane inside `W`
  set W' : Submodule K V := W ⊓ LinearMap.ker (B e) ⊓ LinearMap.ker (B f) with hW'
  have memW' : ∀ w, w ∈ W' ↔ w ∈ W ∧ B e w = 0 ∧ B f w = 0 := by
    intro w; simp [hW', and_assoc]
  have hlt : W' < W := by
    refine lt_of_le_of_ne (fun w hw => ((memW' w).1 hw).1) fun hEq => ?_
    have : e ∈ W' := hEq ▸ heW
    have := ((memW' e).1 this).2.2
    rw [hfe] at this
    exact one_ne_zero (neg_eq_zero.1 this)
  have hW'nd : ∀ w ∈ W', (∀ u ∈ W', B w u = 0) → w = 0 := by
    intro w hw hu
    obtain ⟨hwW, hew, hfw⟩ := (memW' w).1 hw
    refine hW w hwW fun u huW => ?_
    set u' := u - B e u • f + B f u • e with hu'
    have hu'W' : u' ∈ W' := by
      refine (memW' _).2 ⟨?_, ?_, ?_⟩
      · exact W.add_mem (W.sub_mem huW (W.smul_mem _ hfW)) (W.smul_mem _ heW)
      · simp [hu', hef, hB]
      · simp [hu', hfe, hB]
    have h1 := hu u' hu'W'
    have hwe : B w e = 0 := by rw [hskew, hew, neg_zero]
    have hwf : B w f = 0 := by rw [hskew, hfw, neg_zero]
    simp only [hu', map_add, map_sub, map_smul, hwe, hwf, smul_eq_mul, mul_zero, sub_zero,
      add_zero] at h1
    exact h1
  obtain ⟨m, v, hspan, hgram⟩ :=
    ih _ (h ▸ Submodule.finrank_lt_finrank_of_lt hlt) W' rfl hW'nd
  have hvW' : ∀ p, v p ∈ W' := fun p => hspan ▸ Submodule.subset_span ⟨p, rfl⟩
  let v' : Fin (m + 1) × Bool → V := fun p =>
    Fin.cases (if p.2 then f else e) (fun j => v (j, p.2)) p.1
  have hv'0 : ∀ b : Bool, v' (0, b) = if b then f else e := fun b => rfl
  have hv's : ∀ (j : Fin m) (b : Bool), v' (j.succ, b) = v (j, b) := fun _ _ => rfl
  refine ⟨m + 1, v', ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, b⟩, rfl⟩
      cases i using Fin.cases with
      | zero => cases b <;> simp [hv'0, heW, hfW]
      | succ j => rw [hv's]; exact ((memW' _).1 (hvW' (j, b))).1
    · intro u huW
      have hsub : W' ≤ Submodule.span K (Set.range v') := by
        rw [← hspan, Submodule.span_le]
        rintro _ ⟨⟨j, b⟩, rfl⟩
        exact Submodule.subset_span ⟨(j.succ, b), rfl⟩
      have he' : e ∈ Submodule.span K (Set.range v') := Submodule.subset_span ⟨(0, false), rfl⟩
      have hf'' : f ∈ Submodule.span K (Set.range v') := Submodule.subset_span ⟨(0, true), rfl⟩
      set u' := u - B e u • f + B f u • e with hu'
      have hu'W' : u' ∈ W' := by
        refine (memW' _).2 ⟨?_, ?_, ?_⟩
        · exact W.add_mem (W.sub_mem huW (W.smul_mem _ hfW)) (W.smul_mem _ heW)
        · simp [hu', hef, hB]
        · simp [hu', hfe, hB]
      have : u = u' + B e u • f - B f u • e := by rw [hu']; abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.add_mem _ (hsub hu'W') (Submodule.smul_mem _ _ hf''))
        (Submodule.smul_mem _ _ he')
  · have hev : ∀ p, B e (v p) = 0 := fun p => ((memW' _).1 (hvW' p)).2.1
    have hfv : ∀ p, B f (v p) = 0 := fun p => ((memW' _).1 (hvW' p)).2.2
    have hve : ∀ p, B (v p) e = 0 := fun p => by rw [hskew, hev, neg_zero]
    have hvf : ∀ p, B (v p) f = 0 := fun p => by rw [hskew, hfv, neg_zero]
    rintro ⟨i, b⟩ ⟨j, c⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => cases b <;> cases c <;> simp [hv'0, hypGram, hB, hef, hfe]
      | succ j => cases b <;> simp [hv'0, hv's, hypGram, hev, hfv, (Fin.succ_ne_zero j).symm]
    | succ i =>
      cases j using Fin.cases with
      | zero => cases c <;> simp [hv'0, hv's, hypGram, hve, hvf, Fin.succ_ne_zero i]
      | succ j =>
        rw [hv's, hv's, hgram]
        simp [hypGram, Fin.succ_inj]


/-- A nondegenerate alternating form on `K^n` has a hyperbolic basis. -/
theorem exists_hyp_basis {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = -J)
    (hJd : ∀ i, J i i = 0) (hJu : IsUnit J.det) :
    ∃ (m : ℕ) (bs : Module.Basis (Fin m × Bool) K (Fin n → K)), 2 * m = n ∧
      ∀ p q, bs p ⬝ᵥ J.mulVec (bs q) = hypGram p q := by
  set B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K := Matrix.toLinearMap₂' K J with hBdef
  have hBapp : ∀ x y, B x y = x ⬝ᵥ J.mulVec y := fun x y => Matrix.toLinearMap₂'_apply' _ _ _
  have hJs : ∀ i j, J j i = - J i j := fun i j => by
    have := congrFun (congrFun hJ i) j
    simpa [Matrix.transpose_apply] using this
  have halt : ∀ x, B x x = 0 := by
    intro x
    rw [hBapp]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have key : ∀ i j : Fin n, x i * (J i j * x j) =
        (if i < j then x i * (J i j * x j) else 0) - (if j < i then x j * (J j i * x i) else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt.2 h.le]
      · simp [hJd]
      · simp [h, not_lt.2 h.le, hJs i j]; ring
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => if j < i then x j * (J j i * x i) else 0), sub_self]
  have hnd : ∀ w ∈ (⊤ : Submodule K (Fin n → K)), (∀ u ∈ (⊤ : Submodule K (Fin n → K)),
      B w u = 0) → w = 0 := by
    intro w _ hw
    have hv : w ᵥ* J = 0 := by
      funext i
      have := hw (Pi.single i 1) trivial
      rw [hBapp, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
      exact this
    have hinj := Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det J).2 hJu)
    exact hinj (show w ᵥ* J = 0 ᵥ* J by rw [hv, Matrix.zero_vecMul])
  obtain ⟨m, v, hspan, hgram⟩ := exists_hyp_family B halt ⊤ hnd
  have hsgpt : ∀ j i : Fin m × Bool, hypGram j (hypPt i) = if j = i then (hypSn i : K) else 0 := by
    rintro ⟨j, b⟩ ⟨i, c⟩
    by_cases hji : j = i
    · subst hji; cases b <;> cases c <;> simp [hypGram, hypPt, hypSn]
    · simp [hypGram, hypPt, hji]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun w => B w (v (hypPt i))) hg
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      hgram, hsgpt, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, map_zero, LinearMap.zero_apply] at this
    have hs : (hypSn i : K) ≠ 0 := by unfold hypSn; split <;> simp
    exact (mul_eq_zero.1 this).resolve_right hs
  let bs := Module.Basis.mk hli (by rw [hspan])
  have hbs : ⇑bs = v := Module.Basis.coe_mk _ _
  refine ⟨m, bs, ?_, fun p q => by rw [hbs, ← hBapp, hgram]⟩
  have := Module.finrank_eq_card_basis bs
  rw [Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
  omega

/-- Trilinear forms vanishing on orthogonal triples of a nondegenerate alternating Gram matrix
(`family:char2-invariant-tools`), via a hyperbolic basis. -/
theorem trilinear_of_alt_matrix {n : ℕ} (hn : 6 ≤ n) (J : Matrix (Fin n) (Fin n) K)
    (hJ : Jᵀ = -J) (hJd : ∀ i, J i i = 0) (hJu : IsUnit J.det)
    (F : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K)
    (hF : ∀ x y z, x ⬝ᵥ J.mulVec y = 0 → x ⬝ᵥ J.mulVec z = 0 → y ⬝ᵥ J.mulVec z = 0 →
      F x y z = 0) :
    ∃ ℓ₁ ℓ₂ ℓ₃ : Module.Dual K (Fin n → K), ∀ x y z,
      F x y z = ℓ₁ x * (y ⬝ᵥ J.mulVec z) + ℓ₂ y * (x ⬝ᵥ J.mulVec z) +
        ℓ₃ z * (x ⬝ᵥ J.mulVec y) := by
  set B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K := Matrix.toLinearMap₂' K J with hBdef
  have hBapp : ∀ x y, B x y = x ⬝ᵥ J.mulVec y := fun x y => Matrix.toLinearMap₂'_apply' _ _ _
  have hskew : ∀ x y, B x y = - B y x := by
    intro x y
    rw [hBapp, hBapp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ, Matrix.neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  obtain ⟨m, bs, hmn, hgram⟩ := exists_hyp_basis J hJ hJd hJu
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, h⟩ := trilinear_of_sympl_basis (m := m) (by omega) B hskew bs
    (fun p q => by rw [hBapp, hgram]) F (fun x y z h1 h2 h3 => by
      rw [hBapp] at h1 h2 h3; exact hF x y z h1 h2 h3)
  exact ⟨ℓ₁, ℓ₂, ℓ₃, fun x y z => by rw [h, hBapp, hBapp, hBapp]⟩

end Hyperbolic

section TriHelpers

variable {K : Type} [Field K] {n : ℕ}

/-- The coordinate vector `e_i`. -/
private abbrev triE (i : Fin n) : Fin n → K := fun j => if i = j then 1 else 0

private theorem tri_expand (F : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K)
    (x y z : Fin n → K) :
    F x y z = ∑ k, ∑ j, ∑ i, x i * y j * z k * F (triE i) (triE j) (triE k) := by
  conv_lhs => rw [pi_eq_sum_univ x, pi_eq_sum_univ y, pi_eq_sum_univ z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => by ring

private theorem triE_dot (i j : Fin n) : (triE i : Fin n → K) ⬝ᵥ triE j = if i = j then 1 else 0 := by
  simp [triE, dotProduct, Finset.sum_ite_eq]

/-- The coordinate formula for the three pairing terms plus a diagonal term. -/
private theorem tri_sum_formula (a₁ a₂ a₃ : Fin n → K) (δ : K) (x y z : Fin n → K) :
    ∑ k, ∑ j, ∑ i, x i * y j * z k *
      ((if j = k then a₁ i else 0) + (if i = k then a₂ j else 0) + (if i = j then a₃ k else 0) +
        (if i = j then (if j = k then δ else 0) else 0)) =
    (∑ i, a₁ i * x i) * (y ⬝ᵥ z) + (∑ j, a₂ j * y j) * (x ⬝ᵥ z) + (∑ k, a₃ k * z k) * (x ⬝ᵥ y) +
      δ * ∑ i, x i * y i * z i := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k i => a₃ i * z i * (x k * y k))]
  congr 1; congr 1; congr 1
  all_goals first
    | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    | exact Finset.sum_congr rfl fun _ _ => by ring

/-- The linear functional `x ↦ Σ_i a_i x_i`. -/
private def triLin (a : Fin n → K) : Module.Dual K (Fin n → K) := ∑ i, a i • LinearMap.proj i

private theorem triLin_apply (a x : Fin n → K) : triLin a x = ∑ i, a i * x i := by
  simp [triLin, LinearMap.sum_apply]

private theorem tri_dot [CharP K 2] (hn : 6 ≤ n)
    (F : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K)
    (hF : ∀ x y z, x ⬝ᵥ y = 0 → x ⬝ᵥ z = 0 → y ⬝ᵥ z = 0 → F x y z = 0) :
    ∃ ℓ₁ ℓ₂ ℓ₃ : Module.Dual K (Fin n → K), ∀ x y z,
      F x y z = ℓ₁ x * (y ⬝ᵥ z) + ℓ₂ y * (x ⬝ᵥ z) + ℓ₃ z * (x ⬝ᵥ y) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h11 : (1 : K) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  set c : Fin n → Fin n → Fin n → K := fun i j k => F (triE i) (triE j) (triE k) with hc
  have L0 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → c i j k = 0 := fun i j k hij hik hjk =>
    hF _ _ _ (by simp [triE_dot, hij]) (by simp [triE_dot, hik]) (by simp [triE_dot, hjk])
  have hvv : ∀ i i' : Fin n, i ≠ i' → (triE i + triE i' : Fin n → K) ⬝ᵥ (triE i + triE i') = 0 := by
    intro i i' h
    simp [add_dotProduct, dotProduct_add, triE_dot, h, Ne.symm h, h11]
  have hvk : ∀ i i' k : Fin n, i ≠ k → i' ≠ k → (triE i + triE i' : Fin n → K) ⬝ᵥ triE k = 0 := by
    intro i i' k h h'
    simp [add_dotProduct, triE_dot, h, h']
  have hkv : ∀ i i' k : Fin n, i ≠ k → i' ≠ k → (triE k : Fin n → K) ⬝ᵥ (triE i + triE i') = 0 := by
    intro i i' k h h'
    simp [dotProduct_add, triE_dot, Ne.symm h, Ne.symm h']
  have L3 : ∀ i i' k, i ≠ k → i' ≠ k → c i i k = c i' i' k := by
    intro i i' k hik hi'k
    by_cases h : i = i'
    · rw [h]
    have := hF _ _ _ (hvv i i' h) (hvk i i' k hik hi'k) (hvk i i' k hik hi'k)
    simp only [map_add, LinearMap.add_apply] at this
    have e1 := L0 i i' k h hik hi'k
    have e2 := L0 i' i k (Ne.symm h) hi'k hik
    simp only [hc] at e1 e2 ⊢
    linear_combination this - e1 - e2 - F (triE i') (triE i') (triE k) * h2
  have L2 : ∀ i i' k, i ≠ k → i' ≠ k → c i k i = c i' k i' := by
    intro i i' k hik hi'k
    by_cases h : i = i'
    · rw [h]
    have := hF _ _ _ (hvk i i' k hik hi'k) (hvv i i' h) (hkv i i' k hik hi'k)
    simp only [map_add, LinearMap.add_apply] at this
    have e1 := L0 i k i' hik h (Ne.symm hi'k)
    have e2 := L0 i' k i hi'k (Ne.symm h) (Ne.symm hik)
    simp only [hc] at e1 e2 ⊢
    linear_combination this - e1 - e2 - F (triE i') (triE k) (triE i') * h2
  have L1 : ∀ i i' k, i ≠ k → i' ≠ k → c k i i = c k i' i' := by
    intro i i' k hik hi'k
    by_cases h : i = i'
    · rw [h]
    have := hF _ _ _ (hkv i i' k hik hi'k) (hkv i i' k hik hi'k) (hvv i i' h)
    simp only [map_add, LinearMap.add_apply] at this
    have e1 := L0 k i i' (Ne.symm hik) (Ne.symm hi'k) h
    have e2 := L0 k i' i (Ne.symm hi'k) (Ne.symm hik) (Ne.symm h)
    simp only [hc] at e1 e2 ⊢
    linear_combination this - e1 - e2 - F (triE k) (triE i') (triE i') * h2
  -- an index different from `k`
  let oth : Fin n → Fin n := fun k => if (k : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hoth : ∀ k, oth k ≠ k := by
    intro k h
    by_cases hk : (k : ℕ) = 0
    · simp only [oth, hk, ↓reduceIte] at h
      have := congrArg Fin.val h
      simp at this
      omega
    · simp only [oth, hk, ↓reduceIte] at h
      exact hk (congrArg Fin.val h).symm
  set α₃ : Fin n → K := fun k => c (oth k) (oth k) k with hα₃d
  set α₂ : Fin n → K := fun j => c (oth j) j (oth j) with hα₂d
  set α₁ : Fin n → K := fun i => c i (oth i) (oth i) with hα₁d
  have hα₃ : ∀ i k, i ≠ k → c i i k = α₃ k := fun i k h => L3 i (oth k) k h (hoth k)
  have hα₂ : ∀ i j, i ≠ j → c i j i = α₂ j := fun i j h => L2 i (oth j) j h (hoth j)
  have hα₁ : ∀ i j, i ≠ j → c i j j = α₁ i := fun i j h =>
    L1 j (oth i) i (Ne.symm h) (hoth i)
  set dd : Fin n → K := fun i => c i i i - α₁ i - α₂ i - α₃ i with hdd
  have hd : ∀ i j, dd i = dd j := by
    intro i j
    by_cases h : i = j
    · rw [h]
    have := hF _ _ _ (hvv i j h) (hvv i j h) (hvv i j h)
    simp only [map_add, LinearMap.add_apply] at this
    have e1 := hα₃ i j h
    have e2 := hα₂ i j h
    have e3 := hα₁ i j h
    have e4 := hα₃ j i (Ne.symm h)
    have e5 := hα₂ j i (Ne.symm h)
    have e6 := hα₁ j i (Ne.symm h)
    simp only [hc] at e1 e2 e3 e4 e5 e6
    simp only [hdd, hc]
    linear_combination this - e1 - e2 - e3 - e4 - e5 - e6 -
      (F (triE j) (triE j) (triE j) + α₁ i + α₂ i + α₃ i) * h2
  set δ : K := dd ⟨0, by omega⟩ with hδ
  have formula : ∀ i j k, c i j k = (if j = k then α₁ i else 0) + (if i = k then α₂ j else 0) +
      (if i = j then α₃ k else 0) + (if i = j then (if j = k then δ else 0) else 0) := by
    intro i j k
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik
        have := hd i ⟨0, by omega⟩
        rw [← hδ] at this
        simp only [hdd] at this
        simp only [ite_true]
        linear_combination this
      · simp [hik, hα₃ i k hik]
    · by_cases hik : i = k
      · subst hik
        simp [hij, Ne.symm hij, hα₂ i j hij]
      · by_cases hjk : j = k
        · subst hjk
          simp [hij, hα₁ i j hij]
        · simp [hij, hik, hjk, L0 i j k hij hik hjk]
  have key : ∀ x y z, F x y z = triLin α₁ x * (y ⬝ᵥ z) + triLin α₂ y * (x ⬝ᵥ z) +
      triLin α₃ z * (x ⬝ᵥ y) + δ * ∑ i, x i * y i * z i := by
    intro x y z
    rw [tri_expand, triLin_apply, triLin_apply, triLin_apply, ← tri_sum_formula]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => ?_
    rw [← formula]
  -- the diagonal constant vanishes
  have hδ0 : δ = 0 := by
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let c' : Fin n := ⟨2, by omega⟩
    let d : Fin n := ⟨3, by omega⟩
    let e : Fin n := ⟨4, by omega⟩
    let f : Fin n := ⟨5, by omega⟩
    let u₁ : Fin n → K := triE a + triE b + triE c' + triE d
    let u₂ : Fin n → K := triE a + triE b + triE e + triE f
    let u₃ : Fin n → K := triE a + triE c' + triE e
    have h12 : u₁ ⬝ᵥ u₂ = 0 := by
      simp [u₁, u₂, add_dotProduct, dotProduct_add, triE_dot, a, b, c', d, e, f, h11]
    have h13 : u₁ ⬝ᵥ u₃ = 0 := by
      simp [u₁, u₃, add_dotProduct, dotProduct_add, triE_dot, a, b, c', d, e, h11]
    have h23 : u₂ ⬝ᵥ u₃ = 0 := by
      simp [u₂, u₃, add_dotProduct, dotProduct_add, triE_dot, a, b, c', e, f, h11]
    have hs : ∑ i, u₁ i * u₂ i * u₃ i = 1 := by
      simp [u₁, u₂, u₃, triE, a, b, c', d, e, f, mul_add, Finset.sum_add_distrib,
        Finset.sum_ite_eq]
    have := key u₁ u₂ u₃
    rw [hF _ _ _ h12 h13 h23, h12, h13, h23, hs] at this
    linear_combination -this
  refine ⟨triLin α₁, triLin α₂, triLin α₃, fun x y z => ?_⟩
  rw [key, hδ0, zero_mul, add_zero]

/-- The alternating-form part of `tensor:isotropic-trilinear` (`family:char2-invariant-tools`): the
hyperbolic-coordinate argument, using the hyperbolic basis `exists_hyp_basis`. -/
theorem isotropic_trilinear_alt (hn : 6 ≤ n) (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = -J)
    (hJd : ∀ i, J i i = 0) (hJu : IsUnit J.det)
    (F : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K)
    (hF : ∀ x y z, x ⬝ᵥ J.mulVec y = 0 → x ⬝ᵥ J.mulVec z = 0 → y ⬝ᵥ J.mulVec z = 0 →
      F x y z = 0) :
    ∃ ℓ₁ ℓ₂ ℓ₃ : Module.Dual K (Fin n → K), ∀ x y z,
      F x y z = ℓ₁ x * (y ⬝ᵥ J.mulVec z) + ℓ₂ y * (x ⬝ᵥ J.mulVec z) +
        ℓ₃ z * (x ⬝ᵥ J.mulVec y) :=
  trilinear_of_alt_matrix hn J hJ hJd hJu F hF

end TriHelpers

/-- **`tensor:isotropic-trilinear`**. Let `b` be a nondegenerate alternating
bilinear form on `V = K^n`, `n ≥ 6` (Gram matrix `J`). A trilinear form `F` vanishing on every
pairwise `b`-orthogonal triple is `F(x, y, z) = ℓ₁(x) b(y, z) + ℓ₂(y) b(x, z) + ℓ₃(z) b(x, y)` for
some `ℓ₁, ℓ₂, ℓ₃ ∈ V^*`. In characteristic 2 the same holds for the standard dot product. -/
theorem tensor_isotropic_trilinear {K : Type} [Field K] {n : ℕ} (hn : 6 ≤ n) :
    (∀ (J : Matrix (Fin n) (Fin n) K), Jᵀ = -J → (∀ i, J i i = 0) → IsUnit J.det →
      ∀ F : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K,
        (∀ x y z, x ⬝ᵥ J.mulVec y = 0 → x ⬝ᵥ J.mulVec z = 0 → y ⬝ᵥ J.mulVec z = 0 →
          F x y z = 0) →
        ∃ ℓ₁ ℓ₂ ℓ₃ : Module.Dual K (Fin n → K), ∀ x y z,
          F x y z = ℓ₁ x * (y ⬝ᵥ J.mulVec z) + ℓ₂ y * (x ⬝ᵥ J.mulVec z) +
            ℓ₃ z * (x ⬝ᵥ J.mulVec y)) ∧
    (CharP K 2 → ∀ F : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K,
        (∀ x y z, x ⬝ᵥ y = 0 → x ⬝ᵥ z = 0 → y ⬝ᵥ z = 0 → F x y z = 0) →
        ∃ ℓ₁ ℓ₂ ℓ₃ : Module.Dual K (Fin n → K), ∀ x y z,
          F x y z = ℓ₁ x * (y ⬝ᵥ z) + ℓ₂ y * (x ⬝ᵥ z) + ℓ₃ z * (x ⬝ᵥ y)) :=
  ⟨fun J hJ hJd hJu F hF => isotropic_trilinear_alt hn J hJ hJd hJu F hF,
    fun hc F hF => haveI := hc; tri_dot hn F hF⟩

end GroupIso.Classical
