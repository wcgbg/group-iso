import GroupIso.Classical.Pairing.Base
import GroupIso.ThreeTensor.Alg3.W6Cubic.Sep
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Algebra.ZMod

/-!
# Frobenius twists of coordinate vectors, and functoriality of the pairing submodule

Helpers for the prime-field descent of `tensor:cubic-cohomology`, used for `GroupIso.W5Cubic.fp_cubic_h1_one`.

* `fr r = (x ↦ x^{p^r})` and `fv r` (entrywise on `K^n`): the Frobenius twists; `fr_separates`:
  for `r ≠ r'` in `Fin f`, `|K| = p^f`, some `λ` has `λ^{p^r} ≠ λ^{p^{r'}}` (the powers of the
  Frobenius below the degree are distinct, `FiniteField.bijective_frobeniusAlgHom_pow`);
* `pairingSub_map_mem`: `f₁ ⊗ f₂ ⊗ f₃` maps the pairing submodule `J(T)` of
  `tensor:pairing-submodule` into itself when the `f_i` are equivariant
  endomorphisms of the three factors;
* `pairingSub_eq_span`: `J(T)` is spanned by the insertions `v ⊗ η`, `κ₂(ξ ⊗ v)`, `κ₃(ξ ⊗ v)` of
  invariant tensors `η, ξ` and vectors `v`.
-/

namespace GroupIso.W6Cubic

open GroupIso.Classical Matrix
open scoped TensorProduct

section Frob

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

/-- The Frobenius power `x ↦ x^{p^r}`. -/
noncomputable abbrev fr (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ) : K →+* K :=
  iterateFrobenius K p r

theorem fr_apply (r : ℕ) (x : K) : fr p r x = x ^ p ^ r := rfl

@[simp] theorem fr_zero (x : K) : fr p 0 x = x := by simp

/-- The entrywise Frobenius twist of a coordinate vector. -/
noncomputable def fv (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ} (r : ℕ) (v : Fin n → K) :
    Fin n → K :=
  fun i => fr p r (v i)

variable {n : ℕ}

@[simp] theorem fv_zero (v : Fin n → K) : fv p 0 v = v := by
  funext i; simp [fv]

theorem fv_add (r : ℕ) (v w : Fin n → K) : fv p r (v + w) = fv p r v + fv p r w := by
  funext i; simp [fv]

theorem fv_smul (r : ℕ) (c : K) (v : Fin n → K) : fv p r (c • v) = fr p r c • fv p r v := by
  funext i; simp [fv]

theorem fv_single_one (r : ℕ) (i : Fin n) : fv p r (Pi.single i (1 : K)) = Pi.single i 1 := by
  funext k
  by_cases h : k = i
  · subst h; simp [fv]
  · simp [fv, h]

theorem fv_mulVec (r : ℕ) (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    fv p r (A *ᵥ v) = A.map (fr p r) *ᵥ fv p r v := by
  funext i
  exact RingHom.map_mulVec (fr p r) A v i

variable [Fintype K]

theorem fr_bijective (r : ℕ) : Function.Bijective (fr (K := K) p r) :=
  Finite.injective_iff_bijective.1 (RingHom.injective (fr (K := K) p r))

theorem fv_surjective (r : ℕ) : Function.Surjective (fv (K := K) p (n := n) r) := by
  intro w
  refine ⟨fun i => (fr_bijective (K := K) r).2 (w i) |>.choose, ?_⟩
  funext i
  exact ((fr_bijective (K := K) r).2 (w i)).choose_spec

/-- **Distinct Frobenius powers below the degree are distinct maps.** -/
theorem fr_separates {f : ℕ} (hK : Fintype.card K = p ^ f) {r r' : Fin f} (h : r ≠ r') :
    ∃ x : K, fr p r x ≠ fr p r' x := by
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have hf : Module.finrank (ZMod p) K = f := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, hK] at this
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le this).symm
  have hpow : ∀ (i : ℕ) (x : K), (FiniteField.frobeniusAlgHom (ZMod p) K ^ i) x = fr p i x := by
    intro i x
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card, fr_apply]
  by_contra hc
  push Not at hc
  have hinj := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) K).1
  have : (⟨r.1, hf ▸ r.2⟩ : Fin (Module.finrank (ZMod p) K)) = ⟨r'.1, hf ▸ r'.2⟩ :=
    hinj (AlgHom.ext fun x => by simp only [hpow, hc x])
  exact h (Fin.ext (by simpa using this))

end Frob

/-! ### Functoriality of the pairing submodule -/

section Functorial

variable {k G : Type} [Field k] [Group G] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
  (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)

omit [Group G] in
/-- An equivariant tensor product of maps preserves invariants. -/
theorem map_mem_invariants {X Y : Type} [Group G] [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] (σ : Representation k G X) (τ : Representation k G Y) (a : X →ₗ[k] X)
    (b : Y →ₗ[k] Y) (ha : ∀ g x, a (σ g x) = σ g (a x)) (hb : ∀ g y, b (τ g y) = τ g (b y))
    {η : X ⊗[k] Y} (hη : η ∈ (σ.tprod τ).invariants) :
    TensorProduct.map a b η ∈ (σ.tprod τ).invariants := by
  intro g
  have H : (σ.tprod τ) g ∘ₗ TensorProduct.map a b = TensorProduct.map a b ∘ₗ (σ.tprod τ) g :=
    TensorProduct.ext' fun x y => by simp [Representation.tprod_apply, ha, hb]
  have := LinearMap.congr_fun H η
  simp only [LinearMap.coe_comp, Function.comp_apply] at this
  rw [this, hη g]

omit [Field k] in
theorem map_kappa₂ {k : Type} [Field k] [Module k V₁] [Module k V₂] [Module k V₃]
    (f₁ : V₁ →ₗ[k] V₁) (f₂ : V₂ →ₗ[k] V₂) (f₃ : V₃ →ₗ[k] V₃) (ξ : V₁ ⊗[k] V₃) (y : V₂) :
    TensorProduct.map f₁ (TensorProduct.map f₂ f₃) (kappa₂ (ξ ⊗ₜ y)) =
      kappa₂ (TensorProduct.map f₁ f₃ ξ ⊗ₜ f₂ y) := by
  induction ξ using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  | tmul x z => simp [kappa₂]

theorem map_kappa₃ {k : Type} [Field k] [Module k V₁] [Module k V₂] [Module k V₃]
    (f₁ : V₁ →ₗ[k] V₁) (f₂ : V₂ →ₗ[k] V₂) (f₃ : V₃ →ₗ[k] V₃) (ξ : V₁ ⊗[k] V₂) (z : V₃) :
    TensorProduct.map f₁ (TensorProduct.map f₂ f₃) (kappa₃ (ξ ⊗ₜ z)) =
      kappa₃ (TensorProduct.map f₁ f₂ ξ ⊗ₜ f₃ z) := by
  induction ξ using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  | tmul x y => simp [kappa₃]

/-- **`J(T)` is preserved by equivariant endomorphisms of the factors.** -/
theorem pairingSub_map_mem (f₁ : V₁ →ₗ[k] V₁) (f₂ : V₂ →ₗ[k] V₂) (f₃ : V₃ →ₗ[k] V₃)
    (h₁ : ∀ g x, f₁ (ρ₁ g x) = ρ₁ g (f₁ x)) (h₂ : ∀ g x, f₂ (ρ₂ g x) = ρ₂ g (f₂ x))
    (h₃ : ∀ g x, f₃ (ρ₃ g x) = ρ₃ g (f₃ x)) {t : V₁ ⊗[k] (V₂ ⊗[k] V₃)}
    (ht : t ∈ pairingSub ρ₁ ρ₂ ρ₃) :
    TensorProduct.map f₁ (TensorProduct.map f₂ f₃) t ∈ pairingSub ρ₁ ρ₂ ρ₃ := by
  set F := TensorProduct.map f₁ (TensorProduct.map f₂ f₃)
  obtain ⟨⟨q₁, q₂, q₃⟩, rfl⟩ := ht
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.coe_comp, Function.comp_apply,
    map_add]
  refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_)
  · induction q₁ using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
    | tmul x η =>
      have hη := map_mem_invariants ρ₂ ρ₃ f₂ f₃ h₂ h₃ η.2
      refine ⟨(f₁ x ⊗ₜ ⟨_, hη⟩, 0, 0), ?_⟩
      simp [pairingMap, F]
  · induction q₂ using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add]; exact Submodule.add_mem _ ha hb
    | tmul ξ y =>
      have hξ := map_mem_invariants ρ₁ ρ₃ f₁ f₃ h₁ h₃ ξ.2
      refine ⟨(0, (⟨_, hξ⟩ : pB₂ ρ₁ ρ₃) ⊗ₜ f₂ y, 0), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, map_zero, zero_add, add_zero,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul, Submodule.subtype_apply]
      exact (map_kappa₂ f₁ f₂ f₃ ξ.1 y).symm
  · induction q₃ using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add]; exact Submodule.add_mem _ ha hb
    | tmul ξ z =>
      have hξ := map_mem_invariants ρ₁ ρ₂ f₁ f₂ h₁ h₂ ξ.2
      refine ⟨(0, 0, (⟨_, hξ⟩ : pB₃ ρ₁ ρ₂) ⊗ₜ f₃ z), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, map_zero, zero_add,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul, Submodule.subtype_apply]
      exact (map_kappa₃ f₁ f₂ f₃ ξ.1 z).symm

/-- The range of a map out of a tensor product is spanned by the images of pure tensors. -/
theorem range_eq_span_tmul' {M N P : Type} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] [AddCommGroup P] [Module k P] (f : M ⊗[k] N →ₗ[k] P) :
    LinearMap.range f = Submodule.span k {w | ∃ m n, f (m ⊗ₜ[k] n) = w} := by
  rw [LinearMap.range_eq_map, ← TensorProduct.span_tmul_eq_top, Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨m, n, rfl⟩, rfl⟩; exact ⟨m, n, rfl⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨_, ⟨m, n, rfl⟩, rfl⟩

/-- The generators of `J(T)`: `v ⊗ η`, `κ₂(ξ ⊗ v)`, `κ₃(ξ ⊗ v)` with `η, ξ` invariant. -/
def pairingGens : Set (V₁ ⊗[k] (V₂ ⊗[k] V₃)) :=
  {w | ∃ (v : V₁) (η : pB₁ ρ₂ ρ₃), w = v ⊗ₜ η.1} ∪
    ({w | ∃ (ξ : pB₂ ρ₁ ρ₃) (v : V₂), w = kappa₂ (ξ.1 ⊗ₜ v)} ∪
      {w | ∃ (ξ : pB₃ ρ₁ ρ₂) (v : V₃), w = kappa₃ (ξ.1 ⊗ₜ v)})

/-- **`J(T)` is spanned by the insertions of invariant tensors.** -/
theorem pairingSub_eq_span : pairingSub ρ₁ ρ₂ ρ₃ = Submodule.span k (pairingGens ρ₁ ρ₂ ρ₃) := by
  simp only [pairingSub, pairingMap, LinearMap.range_coprod]
  rw [range_eq_span_tmul', range_eq_span_tmul', range_eq_span_tmul',
    pairingGens, Submodule.span_union, Submodule.span_union]
  have e1 : {w | ∃ m n, LinearMap.lTensor V₁ (pB₁ ρ₂ ρ₃).subtype (m ⊗ₜ[k] n) = w} =
      {w | ∃ (v : V₁) (η : pB₁ ρ₂ ρ₃), w = v ⊗ₜ η.1} := by
    ext w; constructor <;> rintro ⟨a, b, h⟩ <;> exact ⟨a, b, by simpa using h.symm⟩
  have e2 : {w | ∃ m n, (kappa₂ ∘ₗ LinearMap.rTensor V₂ (pB₂ ρ₁ ρ₃).subtype) (m ⊗ₜ[k] n) = w} =
      {w | ∃ (ξ : pB₂ ρ₁ ρ₃) (v : V₂), w = kappa₂ (ξ.1 ⊗ₜ v)} := by
    ext w; constructor <;> rintro ⟨a, b, h⟩ <;> exact ⟨a, b, by simpa using h.symm⟩
  have e3 : {w | ∃ m n, (kappa₃ ∘ₗ LinearMap.rTensor V₃ (pB₃ ρ₁ ρ₂).subtype) (m ⊗ₜ[k] n) = w} =
      {w | ∃ (ξ : pB₃ ρ₁ ρ₂) (v : V₃), w = kappa₃ (ξ.1 ⊗ₜ v)} := by
    ext w; constructor <;> rintro ⟨a, b, h⟩ <;> exact ⟨a, b, by simpa using h.symm⟩
  rw [e1, e2, e3]

end Functorial

end GroupIso.W6Cubic
