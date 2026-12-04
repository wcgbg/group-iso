import GroupIso.ThreeTensor.Alg3.W6Cubic.Pair

/-!
# The prime-field tensor product of two `K`-spaces of different dimensions

A helper for the prime-field descent of `tensor:insertion-support` and `tensor:cubic-cohomology`
for positions with different natural dimensions (`tensor:insertion-support`, `tensor:cubic-cohomology`; proof of `tensor:cubic-cohomology`). It generalizes `GroupIso.W6Cubic.pairMap` (`ThreeTensor/Alg3/W6Cubic/Pair.lean`),
which assumes that both positions are identified with the same `K^n`, to `X ≅ K^m` and `Y ≅ K^n`
(`|K| = p^f`):

  `pairMapG a : X ⊗_{F_p} Y → ∏_{b < f} K^m ⊗_K K^n,  x ⊗ y ↦ (e_X(x)^{[a]} ⊗ e_Y(y)^{[b]})_b`

is bijective (`pairMapG_bijective`), equivariant for twisted `K`-linear actions
(`pairMapG_equivariant`), so an invariant tensor of one twisted component comes from an invariant
tensor of `X ⊗_{F_p} Y` (`exists_pairG_invariant`). The proofs are those of `W6Cubic`.
-/

namespace GroupIso.F2ClCoh

open GroupIso.Classical GroupIso.W6Cubic Matrix
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {f m n : ℕ}
  {G : Type} [Group G] {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y]
  [Module (ZMod p) Y]

/-- The biadditive map `(x, y) ↦ (e_X(x)^{[a]} ⊗ e_Y(y)^{[b]})_b`. -/
noncomputable def pairBilG (f : ℕ) (eX : X ≃+ (Fin m → K)) (eY : Y ≃+ (Fin n → K)) (a : ℕ) :
    X →+ Y →+ (Fin f → (Fin m → K) ⊗[K] (Fin n → K)) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y b => fv p a (eX x) ⊗ₜ fv p b (eY y))
    (fun y y' => by funext b; simp [fv_add, TensorProduct.tmul_add]))
    (fun x x' => by ext y b; simp [fv_add, TensorProduct.add_tmul])

/-- **The pair map** `x ⊗ y ↦ (e_X(x)^{[a]} ⊗ e_Y(y)^{[b]})_{b < f}`, for `X ≅ K^m`, `Y ≅ K^n`. -/
noncomputable def pairMapG (f : ℕ) (eX : X ≃+ (Fin m → K)) (eY : Y ≃+ (Fin n → K)) (a : ℕ) :
    X ⊗[ZMod p] Y →+ (Fin f → (Fin m → K) ⊗[K] (Fin n → K)) :=
  liftZ (pairBilG f eX eY a)

variable (eX : X ≃+ (Fin m → K)) (eY : Y ≃+ (Fin n → K))

@[simp] theorem pairMapG_tmul (a : ℕ) (x : X) (y : Y) (b : Fin f) :
    pairMapG f eX eY a (x ⊗ₜ y) b = fv p a (eX x) ⊗ₜ fv p b (eY y) := rfl

theorem pairMapG_mulK_left (a : ℕ) (c : K) (η : X ⊗[ZMod p] Y) (b : Fin f) :
    pairMapG f eX eY a (TensorProduct.map (mulK eX c) LinearMap.id η) b =
      fr p a c • pairMapG f eX eY a η b := by
  induction η using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv, smul_add]
  | tmul x y => simp [fv_smul, TensorProduct.smul_tmul']

theorem pairMapG_mulK_right (a : ℕ) (c : K) (η : X ⊗[ZMod p] Y) (b : Fin f) :
    pairMapG f eX eY a (TensorProduct.map LinearMap.id (mulK eY c) η) b =
      fr p b c • pairMapG f eX eY a η b := by
  induction η using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv, smul_add]
  | tmul x y => simp [fv_smul, TensorProduct.tmul_smul]

/-- The equivariance of the pair map. -/
theorem pairMapG_equivariant (ρX : Representation (ZMod p) G X)
    (ρY : Representation (ZMod p) G Y) (τX : ℕ → Representation K G (Fin m → K))
    (τY : ℕ → Representation K G (Fin n → K))
    (hX : ∀ r g x, fv p r (eX (ρX g x)) = τX r g (fv p r (eX x)))
    (hY : ∀ r g y, fv p r (eY (ρY g y)) = τY r g (fv p r (eY y))) (a : ℕ) (g : G)
    (η : X ⊗[ZMod p] Y) (b : Fin f) :
    pairMapG f eX eY a ((ρX.tprod ρY) g η) b =
      ((τX a).tprod (τY b)) g (pairMapG f eX eY a η b) := by
  induction η using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]
  | tmul x y => simp [Representation.tprod_apply, hX, hY]

omit [CharP K p] in
theorem card_tensor_pairG [Fintype K] (eX : X ≃+ (Fin m → K)) (eY : Y ≃+ (Fin n → K))
    (hK : Fintype.card K = p ^ f) :
    Nat.card (X ⊗[ZMod p] Y) = p ^ ((f * m) * (f * n)) := by
  have := finite_of_equiv eX
  have := finite_of_equiv eY
  have : Module.Finite (ZMod p) X := Module.Finite.of_finite
  have : Module.Finite (ZMod p) Y := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Module.finrank_tensorProduct,
    finrank_of_equiv eX hK, finrank_of_equiv eY hK, Nat.card_zmod]

omit [Fact p.Prime] [CharP K p] in
theorem card_ktensorG [Fintype K] (hK : Fintype.card K = p ^ f) :
    Nat.card ((Fin m → K) ⊗[K] (Fin n → K)) = p ^ (f * (m * n)) := by
  rw [Module.natCard_eq_pow_finrank (K := K), Module.finrank_tensorProduct,
    Module.finrank_fin_fun, Module.finrank_fin_fun, Nat.card_eq_fintype_card, hK, ← pow_mul]

omit [Fact p.Prime] [CharP K p] in
/-- The basis tensors span `K^m ⊗_K K^n`. -/
theorem span_basis_tmulG :
    Submodule.span K (Set.range fun ij : Fin m × Fin n =>
      (Pi.single ij.1 (1 : K) : Fin m → K) ⊗ₜ[K] (Pi.single ij.2 (1 : K) : Fin n → K)) = ⊤ := by
  have := ((Pi.basisFun K (Fin m)).tensorProduct (Pi.basisFun K (Fin n))).span_eq
  convert this using 2
  ext w
  simp only [Set.mem_range, Prod.exists]
  constructor <;> rintro ⟨i, j, rfl⟩ <;> exact ⟨i, j, by simp [Module.Basis.tensorProduct_apply]⟩

/-- **The pair map is bijective.** -/
theorem pairMapG_bijective [Fintype K] (hK : Fintype.card K = p ^ f) (a : ℕ) :
    Function.Bijective (pairMapG f eX eY a) := by
  have hsurj : Function.Surjective (pairMapG f eX eY a) := by
    let S := (pairMapG f eX eY a).range
    have hcl : ∀ c : Fin f → K, ∀ y ∈ S, (fun b => c b • y b) ∈ S := by
      refine closed_mul_all S ?_ {g | ∃ c : K, g = fun b : Fin f => fr p b c} ?_ ?_
      · rintro c _ ⟨η, rfl⟩
        obtain ⟨c', hc'⟩ := (fr_bijective (K := K) a).2 c
        refine ⟨TensorProduct.map (mulK eX c') LinearMap.id η, ?_⟩
        funext b
        rw [pairMapG_mulK_left, hc', Pi.smul_apply]
      · rintro g ⟨c, rfl⟩ _ ⟨η, rfl⟩
        exact ⟨TensorProduct.map LinearMap.id (mulK eY c) η,
          funext fun b => pairMapG_mulK_right _ _ _ _ _ _⟩
      · intro b b' hbb'
        obtain ⟨c, hc⟩ := fr_separates hK hbb'
        exact ⟨_, ⟨c, rfl⟩, hc⟩
    intro y
    have := mem_of_closed S hcl (fun _ => ⊤) (fun _ => Set.range fun ij : Fin m × Fin n =>
        (Pi.single ij.1 (1 : K) : Fin m → K) ⊗ₜ[K] (Pi.single ij.2 (1 : K) : Fin n → K))
      (fun _ => span_basis_tmulG) ?_ y fun _ => Submodule.mem_top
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
  rw [card_tensor_pairG eX eY hK, Nat.card_fun, card_ktensorG hK, Nat.card_eq_fintype_card,
    Fintype.card_fin, ← pow_mul]
  exact le_of_eq (congrArg _ (by ring))

/-- **Invariant tensors of one twisted component come from invariant tensors over `F_p`.** -/
theorem exists_pairG_invariant [Fintype K] (hK : Fintype.card K = p ^ f)
    (ρX : Representation (ZMod p) G X) (ρY : Representation (ZMod p) G Y)
    (τX : ℕ → Representation K G (Fin m → K)) (τY : ℕ → Representation K G (Fin n → K))
    (hX : ∀ r g x, fv p r (eX (ρX g x)) = τX r g (fv p r (eX x)))
    (hY : ∀ r g y, fv p r (eY (ρY g y)) = τY r g (fv p r (eY y))) (a : ℕ) (b₀ : Fin f)
    {μ : (Fin m → K) ⊗[K] (Fin n → K)} (hμ : μ ∈ ((τX a).tprod (τY b₀)).invariants) :
    ∃ η ∈ (ρX.tprod ρY).invariants, pairMapG f eX eY a η = Pi.single b₀ μ := by
  have hbij := pairMapG_bijective eX eY hK a
  obtain ⟨η, hη⟩ := hbij.2 (Pi.single b₀ μ)
  refine ⟨η, fun g => hbij.1 ?_, hη⟩
  funext b
  rw [pairMapG_equivariant eX eY ρX ρY τX τY hX hY, hη]
  by_cases hb : b = b₀
  · subst hb; simp only [Pi.single_eq_same]; exact hμ g
  · simp [hb]

/-- The image of an invariant tensor under one component of a pair map is invariant. -/
theorem pairMapG_mem_invariants (ρX : Representation (ZMod p) G X)
    (ρY : Representation (ZMod p) G Y) (τX : ℕ → Representation K G (Fin m → K))
    (τY : ℕ → Representation K G (Fin n → K))
    (hX : ∀ r g x, fv p r (eX (ρX g x)) = τX r g (fv p r (eX x)))
    (hY : ∀ r g y, fv p r (eY (ρY g y)) = τY r g (fv p r (eY y))) (a : ℕ) (b : Fin f)
    {η : X ⊗[ZMod p] Y} (hη : η ∈ (ρX.tprod ρY).invariants) :
    pairMapG f eX eY a η b ∈ ((τX a).tprod (τY b)).invariants := fun g => by
  rw [← pairMapG_equivariant eX eY ρX ρY τX τY hX hY, hη g]

end GroupIso.F2ClCoh
