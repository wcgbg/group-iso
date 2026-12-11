import GroupIso.Classical.P6bPrCubA.SpCoordC
import GroupIso.Classical.W5HomRange.SLFinal

/-!
# Slot functionals of a symplectic factor, in any characteristic

Helpers for the symplectic case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`. These are the slot functionals of the
characteristic-two coordinate argument (`P6bPrCubA.slotL`, `P6bPrCubA.triF`, `tensor:binary-insertion-support`), restated for an arbitrary prime `p`.

* `slotLP p J r d y`: the functional `x ↦ x ⬝ φ_r(N y)`, `N = J` at a natural position and
  `N = 1` at a dual position (`φ_r` the `r`-th Frobenius power); for `g ∈ Sp(J)`,
  `slotLP y ∘ ρ(g) = slotLP (g⁻¹ y)` (`slotLP_comp`).
* `triFP p J … u x y z`: the form of a cubic tensor `u`, additive and `φ`-semilinear in each
  argument, with `triFP (g u) x y z = triFP u (g⁻¹ x) (g⁻¹ y) (g⁻¹ z)` (`triFP_cube`).
* `slotBasisP`: for a hyperbolic basis `bs`, the basis of a position whose coordinate functionals
  are the slot functionals of `bs`.
* `sclGL_mem_sp`: the hyperbolic scalings lie in `Sp(J)`; `pairTP_mem`: for two positions with
  the same twist the pairing tensor `Σ g(b, c) β_A(b) ⊗ β_B(c)` is invariant.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical
open scoped TensorProduct

section SlotL

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

/-- Entrywise Frobenius `x ↦ x^{[r]}`. -/
def frobP (r : ℕ) (x : Fin n → K) : Fin n → K := fun i => iterateFrobenius K p r (x i)

theorem frobP_add (r : ℕ) (x y : Fin n → K) : frobP p r (x + y) = frobP p r x + frobP p r y := by
  funext i; simp [frobP, map_add]

theorem frobP_smul (r : ℕ) (a : K) (x : Fin n → K) :
    frobP p r (a • x) = iterateFrobenius K p r a • frobP p r x := by
  funext i; simp [frobP, map_mul]

theorem frobP_mulVec (r : ℕ) (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    frobP p r (M *ᵥ x) = M.map (iterateFrobenius K p r) *ᵥ frobP p r x := by
  funext i
  exact RingHom.map_mulVec (iterateFrobenius K p r) M x i

theorem frobP_single (r : ℕ) (i : Fin n) : frobP p r (Pi.single i (1 : K)) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [frobP]
  · simp [frobP, h]

/-- The vector of the slot functional: `φ_r(N y)`, `N = J` (natural) or `N = 1` (dual). -/
def slotVecP (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (y : Fin n → K) : Fin n → K :=
  frobP p r (if d then y else J *ᵥ y)

/-- The slot functional `x ↦ x ⬝ φ_r(N y)`. -/
noncomputable def slotLP (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (y : Fin n → K) :
    (Fin n → K) →ₗ[K] K :=
  P6bPrCubA.dotL (slotVecP p J r d y)

theorem slotLP_apply (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (y x : Fin n → K) :
    slotLP p J r d y x = x ⬝ᵥ slotVecP p J r d y := rfl

theorem slotVecP_add (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (y y' : Fin n → K) :
    slotVecP p J r d (y + y') = slotVecP p J r d y + slotVecP p J r d y' := by
  cases d <;> simp [slotVecP, Matrix.mulVec_add, frobP_add]

theorem slotVecP_smul (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (a : K) (y : Fin n → K) :
    slotVecP p J r d (a • y) = iterateFrobenius K p r a • slotVecP p J r d y := by
  cases d <;> simp [slotVecP, Matrix.mulVec_smul, frobP_smul]

theorem slotLP_add (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (y y' : Fin n → K) :
    slotLP p J r d (y + y') = slotLP p J r d y + slotLP p J r d y' := by
  refine LinearMap.ext fun x => ?_
  simp only [slotLP_apply, slotVecP_add, dotProduct_add, LinearMap.add_apply]

theorem slotLP_smul (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) (a : K) (y : Fin n → K) :
    slotLP p J r d (a • y) = iterateFrobenius K p r a • slotLP p J r d y := by
  refine LinearMap.ext fun x => ?_
  simp only [slotLP_apply, slotVecP_smul, dotProduct_smul, LinearMap.smul_apply]

/-- **Transformation law**: for `g ∈ Sp(J)`, `slotLP y ∘ ρ(g) = slotLP (g⁻¹ y)` on every natural,
dual or twisted position. -/
theorem slotLP_comp (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) {g : GL (Fin n) K}
    (hg : g ∈ spG J) (y : Fin n → K) :
    slotLP p J r d y ∘ₗ Matrix.toLin' (tw p r d g) =
      slotLP p J r d (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ y) := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, Matrix.toLin'_apply, slotLP_apply, slotLP_apply,
    P6bPrCubA.dot_mulVec_eq]
  congr 1
  have hgi' : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  cases d with
  | false =>
    simp only [tw_false, slotVecP, Bool.false_eq_true, ↓reduceIte]
    rw [← Matrix.transpose_map, ← frobP_mulVec, Matrix.mulVec_mulVec]
    congr 1
    have hsp : (g : Matrix (Fin n) (Fin n) K)ᵀ * J * g = J := by
      have := hg
      simpa [spG, formStab, Matrix.map_id] using this
    have : (g : Matrix (Fin n) (Fin n) K)ᵀ * J =
        J * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
      calc (g : Matrix (Fin n) (Fin n) K)ᵀ * J
          = (g : Matrix (Fin n) (Fin n) K)ᵀ * J * (g * ((g⁻¹ : GL (Fin n) K) :
              Matrix (Fin n) (Fin n) K)) := by rw [hgi', Matrix.mul_one]
        _ = J * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
              rw [← Matrix.mul_assoc, hsp]
    rw [this, ← Matrix.mulVec_mulVec]
  | true =>
    simp only [tw_true, slotVecP, ↓reduceIte]
    rw [Matrix.transpose_transpose, ← map_inv, twistHom_val, ← frobP_mulVec]

/-- The form of a cubic tensor on three positions of one symplectic factor. -/
noncomputable def triFP (J : Matrix (Fin n) (Fin n) K) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (x y z : Fin n → K) : K :=
  P6bPrCubA.ev3 (slotLP p J r₁ d₁ x) (slotLP p J r₂ d₂ y) (slotLP p J r₃ d₃ z) u

theorem triFP_smul (J : Matrix (Fin n) (Fin n) K) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (a b c : K) (x y z : Fin n → K) :
    triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u (a • x) (b • y) (c • z) =
      iterateFrobenius K p r₁ a * (iterateFrobenius K p r₂ b *
        (iterateFrobenius K p r₃ c * triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u x y z)) := by
  simp only [triFP, slotLP_smul, P6bPrCubA.ev3_smul_left, P6bPrCubA.ev3_smul_mid,
    P6bPrCubA.ev3_smul_right]
  ring

theorem triFP_add₁ (J : Matrix (Fin n) (Fin n) K) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (x x' y z : Fin n → K) :
    triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u (x + x') y z =
      triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u x y z + triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u x' y z := by
  simp only [triFP, slotLP_add, P6bPrCubA.ev3_add_left]

theorem triFP_add₂ (J : Matrix (Fin n) (Fin n) K) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (x y y' z : Fin n → K) :
    triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u x (y + y') z =
      triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u x y z + triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u x y' z := by
  simp only [triFP, slotLP_add, P6bPrCubA.ev3_add_mid]

theorem triFP_add₃ (J : Matrix (Fin n) (Fin n) K) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (x y z z' : Fin n → K) :
    triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u x y (z + z') =
      triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u x y z + triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u x y z' := by
  simp only [triFP, slotLP_add, P6bPrCubA.ev3_add_right]

end SlotL

/-! ## Slot bases of a hyperbolic basis -/

section SlotBasis

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n m : ℕ}

/-- `slotVecP` as an additive map. -/
noncomputable def slotVecPAdd (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) :
    (Fin n → K) →+ (Fin n → K) :=
  AddMonoidHom.mk' (slotVecP p J r d) (slotVecP_add p J r d)

theorem slotVecP_expand (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool)
    (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (y : Fin n → K) :
    slotVecP p J r d y = ∑ a, iterateFrobenius K p r (bs.repr y a) • slotVecP p J r d (bs a) := by
  conv_lhs => rw [← bs.sum_repr y]
  have := map_sum (slotVecPAdd p J r d) (fun a => bs.repr y a • bs a) Finset.univ
  simp only [slotVecPAdd, AddMonoidHom.mk'_apply] at this
  rw [this]
  exact Finset.sum_congr rfl fun a _ => slotVecP_smul p J r d _ _

theorem slotLP_expand (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool)
    (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (y : Fin n → K) :
    slotLP p J r d y = ∑ a, iterateFrobenius K p r (bs.repr y a) • slotLP p J r d (bs a) := by
  refine LinearMap.ext fun x => ?_
  rw [slotLP_apply, slotVecP_expand p J r d bs y, dotProduct_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dotProduct_smul, LinearMap.smul_apply, slotLP_apply]

/-- The linear map of the slot coordinates. -/
noncomputable def slotLamP (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool)
    (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) : (Fin n → K) →ₗ[K] (Fin m × Bool → K) :=
  LinearMap.pi fun a => slotLP p J r d (bs a)

theorem slotLamP_injective (J : Matrix (Fin n) (Fin n) K) (hJu : IsUnit J.det) (r : ℕ) (d : Bool)
    (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) :
    Function.Injective (slotLamP p J r d bs) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h0 : ∀ a, v ⬝ᵥ slotVecP p J r d (bs a) = 0 := fun a => by
    have := congrFun hv a
    simpa [slotLamP, slotLP_apply] using this
  have hall : ∀ y, v ⬝ᵥ slotVecP p J r d y = 0 := by
    intro y
    rw [slotVecP_expand p J r d bs y, dotProduct_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [dotProduct_smul, h0, smul_zero]
  funext i
  have hy : ∃ y, slotVecP p J r d y = Pi.single i 1 := by
    cases d with
    | true => exact ⟨Pi.single i 1, by simp [slotVecP, frobP_single]⟩
    | false =>
      refine ⟨J⁻¹ *ᵥ Pi.single i 1, ?_⟩
      simp only [slotVecP, Bool.false_eq_true, ↓reduceIte]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJu, Matrix.one_mulVec, frobP_single]
  obtain ⟨y, hy⟩ := hy
  have := hall y
  rw [hy, dotProduct_single, mul_one] at this
  exact this

theorem slotLamP_bijective (J : Matrix (Fin n) (Fin n) K) (hJu : IsUnit J.det) (hmn : 2 * m = n)
    (r : ℕ) (d : Bool) (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) :
    Function.Bijective (slotLamP p J r d bs) := by
  refine ⟨slotLamP_injective p J hJu r d bs, ?_⟩
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact slotLamP_injective p J hJu r d bs
  · rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    omega

/-- The basis whose coordinate functionals are the slot functionals of `bs`. -/
noncomputable def slotBasisP (J : Matrix (Fin n) (Fin n) K) (hJu : IsUnit J.det) (hmn : 2 * m = n)
    (r : ℕ) (d : Bool) (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) :
    Module.Basis (Fin m × Bool) K (Fin n → K) :=
  (Pi.basisFun K (Fin m × Bool)).map
    (LinearEquiv.ofBijective _ (slotLamP_bijective p J hJu hmn r d bs)).symm

theorem slotBasisP_coord (J : Matrix (Fin n) (Fin n) K) (hJu : IsUnit J.det) (hmn : 2 * m = n)
    (r : ℕ) (d : Bool) (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (a : Fin m × Bool) :
    (slotBasisP p J hJu hmn r d bs).coord a = slotLP p J r d (bs a) := by
  refine LinearMap.ext fun v => ?_
  simp [slotBasisP, Module.Basis.coord_apply, Module.Basis.map_repr, slotLamP]

/-- The values of the slot functional of `y` on the slot basis are the twisted coordinates. -/
theorem slotLP_basis (J : Matrix (Fin n) (Fin n) K) (hJu : IsUnit J.det)
    (hm2 : 2 * m = n) (r : ℕ) (d : Bool) (bs : Module.Basis (Fin m × Bool) K (Fin n → K))
    (y : Fin n → K) (b : Fin m × Bool) :
    slotLP p J r d y (slotBasisP p J hJu hm2 r d bs b) = iterateFrobenius K p r (bs.repr y b) := by
  rw [slotLP_expand p J r d bs y, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, ← slotBasisP_coord p J hJu hm2 r d bs, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem ev3_slotBasisP (J : Matrix (Fin n) (Fin n) K) (hJu : IsUnit J.det)
    (hm2 : 2 * m = n) (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (r₁ : ℕ) (d₁ : Bool)
    (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) (a b c : Fin m × Bool) :
    P6bPrCubA.ev3 ((slotBasisP p J hJu hm2 r₁ d₁ bs).coord a)
        ((slotBasisP p J hJu hm2 r₂ d₂ bs).coord b) ((slotBasisP p J hJu hm2 r₃ d₃ bs).coord c) u =
      triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u (bs a) (bs b) (bs c) := by
  rw [slotBasisP_coord, slotBasisP_coord, slotBasisP_coord, triFP]

end SlotBasis

/-! ## The symplectic factor of a product -/

section Symp

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- The form of a transformed tensor: `F_{g u}(x, y, z) = F_u(g⁻¹ x, g⁻¹ y, g⁻¹ z)`. -/
theorem triFP_cube (i : Fin t) (J : Matrix (Fin (ns i)) (Fin (ns i)) K) (r₁ : ℕ) (d₁ : Bool)
    (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (x : KProd K ns Fm)
    (hx : (x i : GL (Fin (ns i)) K) ∈ spG J)
    (u : (Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K)))
    (y₁ y₂ y₃ : Fin (ns i) → K) :
    triFP p J r₁ d₁ r₂ d₂ r₃ d₃ (cubeRep (sRep (Fm := Fm) p (i, r₁, d₁))
        (sRep (Fm := Fm) p (i, r₂, d₂)) (sRep (Fm := Fm) p (i, r₃, d₃)) x u) y₁ y₂ y₃ =
      triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u
        ((((x i : GL (Fin (ns i)) K))⁻¹ : GL (Fin (ns i)) K) *ᵥ y₁)
        ((((x i : GL (Fin (ns i)) K))⁻¹ : GL (Fin (ns i)) K) *ᵥ y₂)
        ((((x i : GL (Fin (ns i)) K))⁻¹ : GL (Fin (ns i)) K) *ᵥ y₃) := by
  unfold triFP
  rw [P6bPrCubA.cube_apply_eq, P6bPrCubA.ev3_map]
  simp only [sRep_apply_toLin', slotLP_comp p J _ _ hx]

theorem frob_hypGram {m : ℕ} (r : ℕ) (b c : Fin m × Bool) :
    iterateFrobenius K p r (hypGram b c) = hypGram b c := by
  unfold hypGram; split_ifs <;> simp

/-- The hyperbolic scaling lies in `Sp(J)` (any characteristic). -/
theorem sclGL_mem_sp {n m : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (bs : Module.Basis (Fin m × Bool) K (Fin n → K))
    (hgram : ∀ p q, bs p ⬝ᵥ J *ᵥ bs q = hypGram p q) (j : Fin m) {s : K} (hs : s ≠ 0) :
    P6bPrCubA.sclGL bs j hs ∈ spG J := by
  refine P6bPrCubA.mem_formStab_of _ J _ fun x y => ?_
  simp only [RingHom.id_apply, P6bPrCubA.sclGL_mulVec]
  have key : (P6bPrCubA.bJ J).compl₁₂ (P6bPrCubA.sclMap bs j s) (P6bPrCubA.sclMap bs j s) =
      P6bPrCubA.bJ J := by
    refine LinearMap.ext_basis bs bs fun a b => ?_
    rw [LinearMap.compl₁₂_apply, P6bPrCubA.sclMap_basis, P6bPrCubA.sclMap_basis, map_smul,
      map_smul, LinearMap.smul_apply, P6bPrCubA.bJ_apply, hgram, smul_eq_mul, smul_eq_mul]
    unfold hypGram P6bPrCubA.scl
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    by_cases h1 : a1 = b1
    · subst h1
      by_cases hj : a1 = j <;> cases a2 <;> cases b2 <;> simp [hj, hs]
    · simp [h1]
  have := congrArg (fun B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K => B x y) key
  simpa [LinearMap.compl₁₂_apply, P6bPrCubA.bJ_apply] using this

/-- **Invariance of the pairing tensors** for the eligible twists: when the two positions have
the same Frobenius twist on `K`, the pairing tensor `Σ_{b,c} g(b, c) β_A(b) ⊗ β_B(c)` is fixed by
`Sp(J)`, because its form is `φ(B(y, z))`. -/
theorem pairTP_mem (i : Fin t) (J : Matrix (Fin (ns i)) (Fin (ns i)) K) (hJ : Fm i = .symplectic J)
    (hJu : IsUnit J.det) {m : ℕ} (hm2 : 2 * m = ns i)
    (bs : Module.Basis (Fin m × Bool) K (Fin (ns i) → K))
    (hgram : ∀ p q, P6bPrCubA.bJ J (bs p) (bs q) = hypGram p q) (rA : ℕ) (dA : Bool) (rB : ℕ)
    (dB : Bool) (hφ : ∀ s : K, iterateFrobenius K p rA s = iterateFrobenius K p rB s)
    (x : KProd K ns Fm) :
    ((sRep (Fm := Fm) p (i, rA, dA)).tprod (sRep (Fm := Fm) p (i, rB, dB))) x
        (P6bPrCubA.pairT (slotBasisP p J hJu hm2 rA dA bs) (slotBasisP p J hJu hm2 rB dB bs)
          hypGram) =
      P6bPrCubA.pairT (slotBasisP p J hJu hm2 rA dA bs) (slotBasisP p J hJu hm2 rB dB bs)
        hypGram := by
  set βA := slotBasisP p J hJu hm2 rA dA bs
  set βB := slotBasisP p J hJu hm2 rB dB bs
  have hx : (x i : GL (Fin (ns i)) K) ∈ spG J := by
    have hsub : ∀ g : GL (Fin (ns i)) K, g ∈ (Fm i).derived → g ∈ spG J := fun g hg => by
      rw [hJ] at hg; exact hg
    exact hsub _ (x i).2
  have key : ∀ y z : Fin (ns i) → K,
      P6bPrCubA.ev2 (slotLP p J rA dA y) (slotLP p J rB dB z) (P6bPrCubA.pairT βA βB hypGram) =
        iterateFrobenius K p rA (P6bPrCubA.bJ J y z) := by
    intro y z
    rw [P6bPrCubA.ev2_pairT, P6bPrCubA.bJ_expand J bs hgram y z, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [slotLP_basis, slotLP_basis, map_mul, map_mul, frob_hypGram, ← hφ]
  rw [← sub_eq_zero]
  apply P6bPrCubA.sep_coord2 βA βB
  intro b c
  rw [map_sub, sub_eq_zero, Representation.tprod_apply, P6bPrCubA.ev2_map]
  simp only [sRep_apply_toLin', βA, βB, slotBasisP_coord, slotLP_comp p J _ _ hx]
  rw [key, key, P6bPrCubA.bJ_sp ((spG J).inv_mem hx)]

end Symp

end GroupIso.W5HomRange
