import GroupIso.ThreeTensor.Alg3.W6Cubic.Frob
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Module.ZMod

/-!
# The prime-field tensor product of two `K`-spaces splits into Frobenius-twisted components

A step of the prime-field descent of `tensor:cubic-cohomology` (the decomposition `K ⊗_{F_p} K ≅ ∏_{r < f} K`, `a ⊗ b ↦ (a b^{p^r})_r`, named in the
docstring of `GroupIso.W5Cubic.fp_cubic_h1_one`). Let `X`, `Y` be `F_p`-spaces identified
additively with `K^n` (`|K| = p^f`) through `e_X`, `e_Y`. For a fixed twist `a`,

  `pairMap a : X ⊗_{F_p} Y → ∏_{b < f} K^n ⊗_K K^n,  x ⊗ y ↦ (e_X(x)^{[a]} ⊗ e_Y(y)^{[b]})_b`

is bijective (`pairMap_bijective`): its image is closed under multiplication by functions
`Fin f → K` (the scalar actions of `K` on `X` and `Y` give the constants and the separating
functions `b ↦ λ^{p^b}`, `W6Cubic.closed_mul_all`), it contains the basis tensors in every
component, and both sides have `p^{f² n²}` elements. If the actions on `X` and `Y` are twisted
`K`-linear actions `τ_X`, `τ_Y` (`fv r ∘ e_X ∘ ρ_X(g) = τ_X(r)(g) ∘ fv r ∘ e_X`), `pairMap a` is
equivariant, so an invariant tensor of one twisted component `K^{n[a]} ⊗_K K^{n[b₀]}` comes from
an invariant tensor of `X ⊗_{F_p} Y` (`exists_pair_invariant`).
-/

namespace GroupIso.W6Cubic

open GroupIso.Classical Matrix
open scoped TensorProduct

/-! ### Balanced maps over `ZMod p` -/

section Balanced

variable {p : ℕ} [Fact p.Prime] {X Y P : Type} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup Y] [Module (ZMod p) Y] [AddCommGroup P]

theorem zmod_smul_eq {V : Type} [AddCommGroup V] [Module (ZMod p) V] (r : ZMod p) (x : V) :
    r • x = r.val • x := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

/-- A biadditive map is balanced over `ZMod p`. -/
theorem balanced (φ : X →+ Y →+ P) (r : ZMod p) (x : X) (y : Y) : φ (r • x) y = φ x (r • y) := by
  rw [zmod_smul_eq (p := p) r x, zmod_smul_eq (p := p) r y, map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply]

/-- The additive map on `X ⊗_{F_p} Y` of a biadditive map. -/
noncomputable def liftZ (φ : X →+ Y →+ P) : X ⊗[ZMod p] Y →+ P :=
  TensorProduct.liftAddHom φ (balanced φ)

@[simp] theorem liftZ_tmul (φ : X →+ Y →+ P) (x : X) (y : Y) :
    liftZ (p := p) φ (x ⊗ₜ y) = φ x y := rfl

end Balanced

/-! ### Scalar actions transported to `F_p`-spaces -/

section Scalar

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {X : Type} [AddCommGroup X]
  [Module (ZMod p) X]

/-- Multiplication by `λ ∈ K` on `X ≅ K^n`, as an `F_p`-linear map. -/
noncomputable def mulK (eX : X ≃+ (Fin n → K)) (c : K) : X →ₗ[ZMod p] X :=
  AddMonoidHom.toZModLinearMap p
    ((eX.symm.toAddMonoidHom.comp (AddMonoidHom.mk' (fun v : Fin n → K => c • v) (smul_add c))).comp
      eX.toAddMonoidHom)

@[simp] theorem e_mulK (eX : X ≃+ (Fin n → K)) (c : K) (x : X) :
    eX (mulK (p := p) eX c x) = c • eX x := by
  simp [mulK]

variable {G : Type} [Group G]

/-- `mulK` commutes with an action that is `K`-linear in the coordinates. -/
theorem mulK_comm (eX : X ≃+ (Fin n → K)) (ρ : Representation (ZMod p) G X)
    (τ : Representation K G (Fin n → K)) (hτ : ∀ g x, eX (ρ g x) = τ g (eX x)) (c : K) (g : G)
    (x : X) : mulK (p := p) eX c (ρ g x) = ρ g (mulK (p := p) eX c x) := by
  apply eX.injective
  rw [e_mulK, hτ, hτ, e_mulK, map_smul]

end Scalar

/-! ### The pair map -/

section Pair

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {f n : ℕ}
  {G : Type} [Group G] {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y]
  [Module (ZMod p) Y]

/-- The biadditive map `(x, y) ↦ (e_X(x)^{[a]} ⊗ e_Y(y)^{[b]})_b`. -/
noncomputable def pairBil (f : ℕ) (eX : X ≃+ (Fin n → K)) (eY : Y ≃+ (Fin n → K)) (a : ℕ) :
    X →+ Y →+ (Fin f → (Fin n → K) ⊗[K] (Fin n → K)) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y b => fv p a (eX x) ⊗ₜ fv p b (eY y))
    (fun y y' => by funext b; simp [fv_add, TensorProduct.tmul_add]))
    (fun x x' => by ext y b; simp [fv_add, TensorProduct.add_tmul])

/-- **The pair map** `x ⊗ y ↦ (e_X(x)^{[a]} ⊗ e_Y(y)^{[b]})_{b < f}`. -/
noncomputable def pairMap (f : ℕ) (eX : X ≃+ (Fin n → K)) (eY : Y ≃+ (Fin n → K)) (a : ℕ) :
    X ⊗[ZMod p] Y →+ (Fin f → (Fin n → K) ⊗[K] (Fin n → K)) :=
  liftZ (pairBil f eX eY a)

variable (eX : X ≃+ (Fin n → K)) (eY : Y ≃+ (Fin n → K))

@[simp] theorem pairMap_tmul (a : ℕ) (x : X) (y : Y) (b : Fin f) :
    pairMap f eX eY a (x ⊗ₜ y) b = fv p a (eX x) ⊗ₜ fv p b (eY y) := rfl

theorem pairMap_mulK_left (a : ℕ) (c : K) (η : X ⊗[ZMod p] Y) (b : Fin f) :
    pairMap f eX eY a (TensorProduct.map (mulK eX c) LinearMap.id η) b =
      fr p a c • pairMap f eX eY a η b := by
  induction η using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv, smul_add]
  | tmul x y => simp [fv_smul, TensorProduct.smul_tmul']

theorem pairMap_mulK_right (a : ℕ) (c : K) (η : X ⊗[ZMod p] Y) (b : Fin f) :
    pairMap f eX eY a (TensorProduct.map LinearMap.id (mulK eY c) η) b =
      fr p b c • pairMap f eX eY a η b := by
  induction η using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv, smul_add]
  | tmul x y => simp [fv_smul, TensorProduct.tmul_smul]

/-- The equivariance of the pair map. -/
theorem pairMap_equivariant (ρX : Representation (ZMod p) G X) (ρY : Representation (ZMod p) G Y)
    (τX τY : ℕ → Representation K G (Fin n → K))
    (hX : ∀ r g x, fv p r (eX (ρX g x)) = τX r g (fv p r (eX x)))
    (hY : ∀ r g y, fv p r (eY (ρY g y)) = τY r g (fv p r (eY y))) (a : ℕ) (g : G)
    (η : X ⊗[ZMod p] Y) (b : Fin f) :
    pairMap f eX eY a ((ρX.tprod ρY) g η) b =
      ((τX a).tprod (τY b)) g (pairMap f eX eY a η b) := by
  induction η using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]
  | tmul x y => simp [Representation.tprod_apply, hX, hY]

/-! ### Cardinalities -/

omit [CharP K p] in
theorem finite_of_equiv [Finite K] {V : Type} [AddCommGroup V] (e : V ≃+ (Fin n → K)) :
    Finite V :=
  Finite.of_equiv _ e.toEquiv.symm

omit [CharP K p] in
theorem finrank_of_equiv [Fintype K] {V : Type} [AddCommGroup V] [Module (ZMod p) V] (e : V ≃+ (Fin n → K))
    (hK : Fintype.card K = p ^ f) : Module.finrank (ZMod p) V = f * n := by
  have := finite_of_equiv e
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
  rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card, hK, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul] at h
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h).symm

omit [CharP K p] in
theorem card_tensor_pair [Fintype K] (eX : X ≃+ (Fin n → K)) (eY : Y ≃+ (Fin n → K))
    (hK : Fintype.card K = p ^ f) : Nat.card (X ⊗[ZMod p] Y) = p ^ ((f * n) * (f * n)) := by
  have := finite_of_equiv eX
  have := finite_of_equiv eY
  have : Module.Finite (ZMod p) X := Module.Finite.of_finite
  have : Module.Finite (ZMod p) Y := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Module.finrank_tensorProduct,
    finrank_of_equiv eX hK, finrank_of_equiv eY hK, Nat.card_zmod]

omit [Fact p.Prime] [CharP K p] in
theorem card_ktensor [Fintype K] (hK : Fintype.card K = p ^ f) :
    Nat.card ((Fin n → K) ⊗[K] (Fin n → K)) = p ^ (f * (n * n)) := by
  rw [Module.natCard_eq_pow_finrank (K := K), Module.finrank_tensorProduct,
    Module.finrank_fin_fun, Nat.card_eq_fintype_card, hK, ← pow_mul]

/-! ### Bijectivity -/

omit [CharP K p] in
/-- The basis tensors span `K^n ⊗_K K^n`. -/
theorem span_basis_tmul :
    Submodule.span K (Set.range fun ij : Fin n × Fin n =>
      (Pi.single ij.1 (1 : K) : Fin n → K) ⊗ₜ[K] (Pi.single ij.2 (1 : K) : Fin n → K)) = ⊤ := by
  have := ((Pi.basisFun K (Fin n)).tensorProduct (Pi.basisFun K (Fin n))).span_eq
  convert this using 2
  ext w
  simp only [Set.mem_range, Prod.exists]
  constructor <;> rintro ⟨i, j, rfl⟩ <;> exact ⟨i, j, by simp [Module.Basis.tensorProduct_apply]⟩

/-- **The pair map is bijective.** -/
theorem pairMap_bijective [Fintype K] (hK : Fintype.card K = p ^ f) (a : ℕ) :
    Function.Bijective (pairMap f eX eY a) := by
  have hsurj : Function.Surjective (pairMap f eX eY a) := by
    let S := (pairMap f eX eY a).range
    have hcl : ∀ c : Fin f → K, ∀ y ∈ S, (fun b => c b • y b) ∈ S := by
      refine closed_mul_all S ?_ {g | ∃ c : K, g = fun b : Fin f => fr p b c} ?_ ?_
      · rintro c _ ⟨η, rfl⟩
        obtain ⟨c', hc'⟩ := (fr_bijective (K := K) a).2 c
        refine ⟨TensorProduct.map (mulK eX c') LinearMap.id η, ?_⟩
        funext b
        rw [pairMap_mulK_left, hc', Pi.smul_apply]
      · rintro g ⟨c, rfl⟩ _ ⟨η, rfl⟩
        exact ⟨TensorProduct.map LinearMap.id (mulK eY c) η, funext fun b => pairMap_mulK_right _ _ _ _ _ _⟩
      · intro b b' hbb'
        obtain ⟨c, hc⟩ := fr_separates hK hbb'
        exact ⟨_, ⟨c, rfl⟩, hc⟩
    intro y
    have := mem_of_closed S hcl (fun _ => ⊤) (fun _ => Set.range fun ij : Fin n × Fin n =>
        (Pi.single ij.1 (1 : K) : Fin n → K) ⊗ₜ[K] (Pi.single ij.2 (1 : K) : Fin n → K))
      (fun _ => span_basis_tmul) ?_ y fun _ => Submodule.mem_top
    · exact this
    · rintro b₀ _ ⟨⟨i, j⟩, rfl⟩
      refine ⟨_, ⟨eX.symm (Pi.single i 1) ⊗ₜ eY.symm (Pi.single j 1), rfl⟩, ?_⟩
      simp [fv_single_one]
  have := finite_of_equiv eX
  have := finite_of_equiv eY
  have : Module.Finite (ZMod p) X := Module.Finite.of_finite
  have : Module.Finite (ZMod p) Y := Module.Finite.of_finite
  have : Finite (X ⊗[ZMod p] Y) := Module.finite_of_finite (ZMod p)
  refine hsurj.bijective_of_nat_card_le ?_
  · rw [card_tensor_pair eX eY hK, Nat.card_fun, card_ktensor hK, Nat.card_eq_fintype_card,
      Fintype.card_fin, ← pow_mul]
    exact le_of_eq (congrArg _ (by ring))

/-- **Invariant tensors of one twisted component come from invariant tensors over `F_p`.** -/
theorem exists_pair_invariant [Fintype K] (hK : Fintype.card K = p ^ f) (ρX : Representation (ZMod p) G X)
    (ρY : Representation (ZMod p) G Y) (τX τY : ℕ → Representation K G (Fin n → K))
    (hX : ∀ r g x, fv p r (eX (ρX g x)) = τX r g (fv p r (eX x)))
    (hY : ∀ r g y, fv p r (eY (ρY g y)) = τY r g (fv p r (eY y))) (a : ℕ) (b₀ : Fin f)
    {μ : (Fin n → K) ⊗[K] (Fin n → K)} (hμ : μ ∈ ((τX a).tprod (τY b₀)).invariants) :
    ∃ η ∈ (ρX.tprod ρY).invariants, pairMap f eX eY a η = Pi.single b₀ μ := by
  have hbij := pairMap_bijective eX eY hK a
  obtain ⟨η, hη⟩ := hbij.2 (Pi.single b₀ μ)
  refine ⟨η, fun g => hbij.1 ?_, hη⟩
  funext b
  rw [pairMap_equivariant eX eY ρX ρY τX τY hX hY, hη]
  by_cases hb : b = b₀
  · subst hb; simp only [Pi.single_eq_same]; exact hμ g
  · simp [hb]

end Pair

end GroupIso.W6Cubic
