import GroupIso.Classical.PrCubB.Irred
import GroupIso.Classical.Pairing.InsertionSupport

/-!
# Injectivity of the pairing maps for irreducible factors with scalar commutant

Helper for `GroupIso.Classical.binary_pairingMap_injective` (`tensor:binary-cubic-invariants`, the proof of
`tensor:binary-cubic-invariants`), namespace `GroupIso.Classical.P6bPrCubB`.

Let `D` act on `V = K^n` through three matrix representations `A₁, A₂, A₃`, each irreducible with
scalar commutant, and `n ≥ 3`.

* `matOf`: the matrix `(v_i w_j)` of a tensor in `K^n ⊗ K^n`; an invariant tensor of `A ⊗ B` has a
  matrix `X` with `A X Bᵀ = X`.
* `det_ne_zero_of_invariant`: a nonzero such `X` is invertible (its column space is `A`-invariant);
  `finrank_invariants_le_one`: two invariant tensors are proportional (`X Y⁻¹` commutes with `A`).
  So each `B_i` is zero or spanned by one nondegenerate pairing.
* `pairingMap_injective_of_irred`: the insertion map `𝒥_T` is injective. This is the paper's
  coordinate test ("put the free basis coordinate in one block and a nonzero pairing coefficient
  in another", `tensor:binary-cubic-invariants`): in a kernel element, fixing the coordinate of the first
  position leaves the matrix of an element of `B₁` equal to a sum of at most two rank-one
  matrices (`det_eq_zero_of_low_rank`), so that element vanishes; likewise for the other two
  positions.
-/

namespace GroupIso.Classical.P6bPrCubB

open Matrix Module GroupIso.Classical
open scoped TensorProduct

section MatOf

variable {K : Type} [Field K] {n : ℕ}

/-- The matrix `(v_i w_j)` of `v ⊗ w ∈ K^n ⊗ K^n`. -/
noncomputable def matOf : (Fin n → K) ⊗[K] (Fin n → K) →ₗ[K] Matrix (Fin n) (Fin n) K :=
  TensorProduct.lift (LinearMap.mk₂ K (fun v w => Matrix.vecMulVec v w)
    (fun v v' w => by ext i j; simp [vecMulVec_apply, add_mul])
    (fun c v w => by ext i j; simp [vecMulVec_apply, mul_assoc])
    (fun v w w' => by ext i j; simp [vecMulVec_apply, mul_add])
    (fun c v w => by ext i j; simp [vecMulVec_apply]; ring))

@[simp] theorem matOf_tmul (v w : Fin n → K) : matOf (v ⊗ₜ[K] w) = vecMulVec v w := by
  simp [matOf]

/-- The tensor with a given matrix. -/
noncomputable def matInv (X : Matrix (Fin n) (Fin n) K) : (Fin n → K) ⊗[K] (Fin n → K) :=
  ∑ i, ∑ j, X i j • ((Pi.single i 1 : Fin n → K) ⊗ₜ[K] (Pi.single j 1 : Fin n → K))

theorem matInv_add (X Y : Matrix (Fin n) (Fin n) K) : matInv (X + Y) = matInv X + matInv Y := by
  simp only [matInv, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem matInv_matOf (t : (Fin n → K) ⊗[K] (Fin n → K)) : matInv (matOf t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    have hv : ∑ i, (Pi.single i (v i) : Fin n → K) = v := Finset.univ_sum_single v
    have hw : ∑ j, (Pi.single j (w j) : Fin n → K) = w := Finset.univ_sum_single w
    conv_rhs => rw [← hv, ← hw]
    rw [TensorProduct.sum_tmul]
    simp only [matInv, matOf_tmul, vecMulVec_apply, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← TensorProduct.smul_tmul_smul]
    congr 1
    · ext k
      rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    · ext k
      rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
  | add x y hx hy => rw [map_add, matInv_add, hx, hy]

theorem matOf_injective : Function.Injective (matOf (K := K) (n := n)) :=
  Function.LeftInverse.injective matInv_matOf

/-- `matOf` turns `A ⊗ B` into `X ↦ A X Bᵀ`. -/
theorem matOf_map (A B : Matrix (Fin n) (Fin n) K) (f g : (Fin n → K) →ₗ[K] (Fin n → K))
    (hf : ∀ v, f v = A *ᵥ v) (hg : ∀ v, g v = B *ᵥ v) (t : (Fin n → K) ⊗[K] (Fin n → K)) :
    matOf (TensorProduct.map f g t) = A * matOf t * Bᵀ := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    rw [TensorProduct.map_tmul, matOf_tmul, matOf_tmul, hf, hg, mul_vecMulVec, vecMulVec_mul,
      vecMul_transpose]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mul_add, Matrix.add_mul]

end MatOf

section Invariants

variable {K : Type} [Field K] {n : ℕ} {D : Type} [Group D]

theorem inv_transpose_mul (ψ : D →* GL (Fin n) K) (g : D) :
    ((ψ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ *
      ((ψ g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
    transpose_one]

theorem matOf_invariant (φ ψ : D →* GL (Fin n) K) {η : (Fin n → K) ⊗[K] (Fin n → K)}
    (hη : η ∈ ((matRep φ).tprod (matRep ψ)).invariants) (g : D) :
    ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * matOf η *
      ((ψ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = matOf η := by
  have h := congrArg matOf (hη g)
  rw [Representation.tprod_apply] at h
  rwa [matOf_map _ _ _ _ (fun v => matRep_apply φ g v) (fun v => matRep_apply ψ g v)] at h

/-- **A nonzero invariant pairing is nondegenerate**: if `A X Bᵀ = X` for all `g`, `A`
irreducible, and `X ≠ 0`, then `X` is invertible. -/
theorem det_ne_zero_of_invariant (φ ψ : D →* GL (Fin n) K)
    (hI : P6Ext.IrredFam fun g => ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    {X : Matrix (Fin n) (Fin n) K}
    (hX : ∀ g, ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      ((ψ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = X) (hX0 : X ≠ 0) : X.det ≠ 0 := by
  have hAX : ∀ g, ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X =
      X * ((ψ g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := by
    intro g
    conv_rhs => rw [← hX g]
    rw [Matrix.mul_assoc _ _ ((ψ g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ,
      inv_transpose_mul, Matrix.mul_one]
  let U := LinearMap.range (Matrix.mulVecLin X)
  have hU : ∀ g, ∀ v ∈ U, ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ U := by
    rintro g _ ⟨u, rfl⟩
    refine ⟨((ψ g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ u, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAX]
  rcases hI U hU with h | h
  · exfalso
    apply hX0
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro u
    have : X *ᵥ u ∈ U := ⟨u, rfl⟩
    rw [h, Submodule.mem_bot] at this
    simpa using this
  · intro hdet
    obtain ⟨v, hv, hXv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
    have hsurj : Function.Surjective (Matrix.mulVecLin X) := LinearMap.range_eq_top.1 h
    have hinj := (LinearMap.injective_iff_surjective (f := Matrix.mulVecLin X)).2 hsurj
    exact hv (hinj (by simpa using hXv))

/-- **The invariant pairings form a space of dimension at most one** when the first factor is
irreducible with scalar commutant. -/
theorem finrank_invariants_le_one (φ ψ : D →* GL (Fin n) K)
    (hI : P6Ext.IrredFam fun g => ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    (hC : CentFam fun g => ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) :
    finrank K ((matRep φ).tprod (matRep ψ)).invariants ≤ 1 := by
  set B := ((matRep φ).tprod (matRep ψ)).invariants
  by_cases hB : ∃ η₀ ∈ B, η₀ ≠ 0
  · obtain ⟨η₀, hη₀, hne⟩ := hB
    set Y := matOf η₀
    have hY0 : Y ≠ 0 := fun h => hne (matOf_injective (by rw [map_zero]; exact h))
    have hYdet := det_ne_zero_of_invariant φ ψ hI (matOf_invariant φ ψ hη₀) hY0
    have hYu : IsUnit Y.det := isUnit_iff_ne_zero.2 hYdet
    refine finrank_le_one (⟨η₀, hη₀⟩ : B) fun η => ?_
    set X := matOf (η : (Fin n → K) ⊗[K] (Fin n → K))
    have hX : ∀ g, ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        ((ψ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = X := matOf_invariant φ ψ η.2
    have hY : ∀ g, ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Y *
        ((ψ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = Y := matOf_invariant φ ψ hη₀
    obtain ⟨c, hc⟩ := hC (X * Y⁻¹) fun g => by
      set A := ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      set B' := ((ψ g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
      have hAX : A * X = X * B' := by
        conv_rhs => rw [← hX g]
        rw [Matrix.mul_assoc _ _ B', inv_transpose_mul, Matrix.mul_one]
      have hAY : A * Y = Y * B' := by
        conv_rhs => rw [← hY g]
        rw [Matrix.mul_assoc _ _ B', inv_transpose_mul, Matrix.mul_one]
      have hYA : Y⁻¹ * A = B' * Y⁻¹ := by
        calc Y⁻¹ * A = Y⁻¹ * (A * Y) * Y⁻¹ := by
              rw [Matrix.mul_assoc Y⁻¹ (A * Y), Matrix.mul_assoc A, mul_nonsing_inv Y hYu,
                Matrix.mul_one]
          _ = B' * Y⁻¹ := by
              rw [hAY, ← Matrix.mul_assoc, nonsing_inv_mul Y hYu, Matrix.one_mul]
      show A * (X * Y⁻¹) = X * Y⁻¹ * A
      rw [← Matrix.mul_assoc, hAX, Matrix.mul_assoc X Y⁻¹ A, hYA, Matrix.mul_assoc]
    refine ⟨c, Subtype.ext (matOf_injective ?_)⟩
    have hXY : X = c • Y := by
      calc X = X * Y⁻¹ * Y := by rw [Matrix.mul_assoc, nonsing_inv_mul Y hYu, Matrix.mul_one]
        _ = c • Y := by rw [hc, Matrix.smul_mul, Matrix.one_mul]
    simp only [SetLike.val_smul, map_smul]
    exact hXY.symm
  · push Not at hB
    have : B = ⊥ := (Submodule.eq_bot_iff B).2 hB
    rw [this, finrank_bot]
    exact zero_le_one

end Invariants

section Cube

/-- Expansion in a basis of the left factor: `t = Σ_i b_i ⊗ (b_i^* ⊗ 1)(t)`. -/
theorem tensor_eq_sum_coord_left {k X Y : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] {ι : Type} [Fintype ι] (b : Module.Basis ι k Y)
    (t : Y ⊗[k] X) :
    t = ∑ i, b i ⊗ₜ[k] tensorCoord (b.coord i) (TensorProduct.comm k Y X t) := by
  apply (TensorProduct.comm k _ _).injective
  rw [map_sum]
  simp only [TensorProduct.comm_tmul]
  exact tensor_eq_sum_coord b _

variable {K : Type} [Field K] {n : ℕ}

/-- The coordinate `(i, j, k)` of a cubic tensor in `K^n ⊗ (K^n ⊗ K^n)`. -/
noncomputable def ev3 (i j k : Fin n) :
    (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) →ₗ[K] K :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (a : Fin n → K) (t : (Fin n → K) ⊗[K] (Fin n → K)) => a i * matOf t j k)
    (fun a a' t => by simp [add_mul]) (fun c a t => by simp [mul_assoc])
    (fun a t t' => by simp [mul_add]) (fun c a t => by simp; ring))

@[simp] theorem ev3_tmul (i j k : Fin n) (a : Fin n → K) (t : (Fin n → K) ⊗[K] (Fin n → K)) :
    ev3 i j k (a ⊗ₜ[K] t) = a i * matOf t j k := by
  simp [ev3]

theorem ev3_kappa₂ (i j k : Fin n) (η : (Fin n → K) ⊗[K] (Fin n → K)) (y : Fin n → K) :
    ev3 i j k (kappa₂ (η ⊗ₜ[K] y)) = y j * matOf η i k := by
  induction η using TensorProduct.inductionOn with
  | tmul a c =>
    simp [kappa₂, vecMulVec_apply]
    ring
  | add x x' hx hx' =>
    rw [TensorProduct.add_tmul, map_add, map_add, hx, hx', map_add, Matrix.add_apply, mul_add]

theorem ev3_kappa₃ (i j k : Fin n) (η : (Fin n → K) ⊗[K] (Fin n → K)) (z : Fin n → K) :
    ev3 i j k (kappa₃ (η ⊗ₜ[K] z)) = z k * matOf η i j := by
  induction η using TensorProduct.inductionOn with
  | tmul a b =>
    simp [kappa₃, vecMulVec_apply]
    ring
  | add x x' hx hx' =>
    rw [TensorProduct.add_tmul, map_add, map_add, hx, hx', map_add, Matrix.add_apply, mul_add]

/-- **A sum of fewer than `n` rank-one matrices is singular.** -/
theorem det_eq_zero_of_low_rank {ι : Type} [Fintype ι] (hι : Fintype.card ι < n)
    (u w : ι → Fin n → K) (N : Matrix (Fin n) (Fin n) K)
    (hN : ∀ j k, N j k = ∑ m, u m j * w m k) : N.det = 0 := by
  let f : (Fin n → K) →ₗ[K] (ι → K) := Matrix.mulVecLin (Matrix.of fun m k => w m k)
  have hker : LinearMap.ker f ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hι)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine (Matrix.exists_mulVec_eq_zero_iff).1 ⟨x, hx0, ?_⟩
  have hwx : ∀ m, ∑ k, w m k * x k = 0 := fun m => congrFun (LinearMap.mem_ker.1 hx) m
  funext j
  simp only [mulVec, dotProduct, hN, Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, hwx m, mul_zero]

/-- The matrix of a combination of basis tensors. -/
theorem matOf_sum_apply {d : ℕ} {B : Submodule K ((Fin n → K) ⊗[K] (Fin n → K))}
    (b : Module.Basis (Fin d) K B) (c : Fin d → K) (j k : Fin n) :
    matOf ((∑ l, c l • b l : B) : (Fin n → K) ⊗[K] (Fin n → K)) j k =
      ∑ l, c l * matOf (b l : (Fin n → K) ⊗[K] (Fin n → K)) j k := by
  simp [map_sum, Matrix.sum_apply]

/-- **The pairing maps are injective** when the first two factors are irreducible with scalar
commutant and `n ≥ 3` (`tensor:binary-cubic-invariants`). -/
theorem pairingMap_injective_of_irred {D : Type} [Group D] (hn : 3 ≤ n)
    (φ₁ φ₂ φ₃ : D →* GL (Fin n) K)
    (hI₁ : P6Ext.IrredFam fun g => ((φ₁ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    (hC₁ : CentFam fun g => ((φ₁ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    (hI₂ : P6Ext.IrredFam fun g => ((φ₂ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    (hC₂ : CentFam fun g => ((φ₂ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) :
    Function.Injective (pairingMap (matRep φ₁) (matRep φ₂) (matRep φ₃)) := by
  classical
  set ρ₁ := matRep φ₁
  set ρ₂ := matRep φ₂
  set ρ₃ := matRep φ₃
  let b₁ := Module.finBasis K (pB₁ ρ₂ ρ₃)
  let b₂ := Module.finBasis K (pB₂ ρ₁ ρ₃)
  let b₃ := Module.finBasis K (pB₃ ρ₁ ρ₂)
  set d₁ := finrank K (pB₁ ρ₂ ρ₃)
  set d₂ := finrank K (pB₂ ρ₁ ρ₃)
  set d₃ := finrank K (pB₃ ρ₁ ρ₂)
  have hd₁ : d₁ ≤ 1 := finrank_invariants_le_one φ₂ φ₃ hI₂ hC₂
  have hd₂ : d₂ ≤ 1 := finrank_invariants_le_one φ₁ φ₃ hI₁ hC₁
  have hd₃ : d₃ ≤ 1 := finrank_invariants_le_one φ₁ φ₂ hI₁ hC₁
  -- nonzero invariant pairings are nondegenerate
  have hnd : ∀ (ψ ψ' : D →* GL (Fin n) K),
      (P6Ext.IrredFam fun g => ((ψ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) →
      ∀ η ∈ ((matRep ψ).tprod (matRep ψ')).invariants, η ≠ 0 → (matOf η).det ≠ 0 :=
    fun ψ ψ' hI η hη h0 => det_ne_zero_of_invariant ψ ψ' hI (matOf_invariant ψ ψ' hη)
      fun h => h0 (matOf_injective (by rw [map_zero]; exact h))
  -- an element of `B` whose matrix is singular vanishes, so its coordinates vanish
  have hcoef : ∀ (B : Submodule K ((Fin n → K) ⊗[K] (Fin n → K))),
      (∀ η ∈ B, η ≠ 0 → (matOf η).det ≠ 0) →
      ∀ {d : ℕ} (b : Module.Basis (Fin d) K B) (c : Fin d → K),
        (matOf ((∑ l, c l • b l : B) : (Fin n → K) ⊗[K] (Fin n → K))).det = 0 → c = 0 := by
    intro B hB d b c hc
    have h0 : (∑ l, c l • b l : B) = 0 := by
      by_contra hne
      exact hB _ (Submodule.coe_mem _) (fun h => hne (Subtype.ext h)) hc
    funext l
    exact (Fintype.linearIndependent_iff.1 b.linearIndependent) c h0 l
  have hnd₁ : ∀ η ∈ pB₁ ρ₂ ρ₃, η ≠ 0 → (matOf η).det ≠ 0 := hnd φ₂ φ₃ hI₂
  have hnd₂ : ∀ η ∈ pB₂ ρ₁ ρ₃, η ≠ 0 → (matOf η).det ≠ 0 := hnd φ₁ φ₃ hI₁
  have hnd₃ : ∀ η ∈ pB₃ ρ₁ ρ₂, η ≠ 0 → (matOf η).det ≠ 0 := hnd φ₁ φ₂ hI₁
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  rintro ⟨x₁, x₂, x₃⟩ hx
  rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot]
  -- coordinates along the bases of the `B_i`
  set X : Fin d₁ → Fin n → K := fun l => tensorCoord (b₁.coord l) x₁ with hXdef
  set Y : Fin d₂ → Fin n → K := fun m => tensorCoord (b₂.coord m) (TensorProduct.comm K _ _ x₂)
    with hYdef
  set Z : Fin d₃ → Fin n → K := fun p => tensorCoord (b₃.coord p) (TensorProduct.comm K _ _ x₃)
    with hZdef
  have ex₁ : x₁ = ∑ l, X l ⊗ₜ[K] b₁ l := tensor_eq_sum_coord b₁ x₁
  have ex₂ : x₂ = ∑ m, b₂ m ⊗ₜ[K] Y m := tensor_eq_sum_coord_left b₂ x₂
  have ex₃ : x₃ = ∑ p, b₃ p ⊗ₜ[K] Z p := tensor_eq_sum_coord_left b₃ x₃
  set M₁ : Fin d₁ → Matrix (Fin n) (Fin n) K := fun l => matOf (b₁ l : (Fin n → K) ⊗[K] (Fin n → K))
  set M₂ : Fin d₂ → Matrix (Fin n) (Fin n) K := fun m => matOf (b₂ m : (Fin n → K) ⊗[K] (Fin n → K))
  set M₃ : Fin d₃ → Matrix (Fin n) (Fin n) K := fun p => matOf (b₃ p : (Fin n → K) ⊗[K] (Fin n → K))
  -- the kernel equation in coordinates
  have hev : ∀ i j k, ∑ l, X l i * M₁ l j k + ∑ m, Y m j * M₂ m i k + ∑ p, Z p k * M₃ p i j
      = 0 := by
    intro i j k
    have h := congrArg (ev3 i j k) hx
    rw [ex₁, ex₂, ex₃, map_zero] at h
    simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply, map_sum,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, Submodule.subtype_apply, ev3_tmul,
      ev3_kappa₂, ev3_kappa₃, map_add] at h
    rw [← h]
    ring
  have hcard : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → Fintype.card (Fin a ⊕ Fin b) < n := by
    intro a b ha hb
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have e₂ : ∀ i j k, ∑ m, Y m j * M₂ m i k = ∑ m, M₂ m i k * Y m j :=
    fun i j k => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e₃ : ∀ i j k, ∑ p, Z p k * M₃ p i j = ∑ p, M₃ p i j * Z p k :=
    fun i j k => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  -- position 1
  have hX : ∀ l, X l = 0 := by
    have key : ∀ i, (fun l => X l i) = 0 := by
      intro i
      refine hcoef _ hnd₁ b₁ _ (det_eq_zero_of_low_rank (hcard d₂ d₃ hd₂ hd₃)
        (Sum.elim (fun m j => -Y m j) (fun p j => -M₃ p i j))
        (Sum.elim (fun m k => M₂ m i k) (fun p k => Z p k)) _ fun j k => ?_)
      rw [matOf_sum_apply, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
      linear_combination hev i j k - e₃ i j k
    intro l
    funext i
    exact congrFun (key i) l
  -- position 2
  have hY : ∀ m, Y m = 0 := by
    have key : ∀ j, (fun m => Y m j) = 0 := by
      intro j
      refine hcoef _ hnd₂ b₂ _ (det_eq_zero_of_low_rank (hcard d₁ d₃ hd₁ hd₃)
        (Sum.elim (fun l i => -X l i) (fun p i => -M₃ p i j))
        (Sum.elim (fun l k => M₁ l j k) (fun p k => Z p k)) _ fun i k => ?_)
      rw [matOf_sum_apply, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
      linear_combination hev i j k - e₃ i j k
    intro m
    funext j
    exact congrFun (key j) m
  -- position 3
  have hZ : ∀ p, Z p = 0 := by
    have key : ∀ k, (fun p => Z p k) = 0 := by
      intro k
      refine hcoef _ hnd₃ b₃ _ (det_eq_zero_of_low_rank (hcard d₁ d₂ hd₁ hd₂)
        (Sum.elim (fun l i => -X l i) (fun m i => -M₂ m i k))
        (Sum.elim (fun l j => M₁ l j k) (fun m j => Y m j)) _ fun i j => ?_)
      rw [matOf_sum_apply, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
      linear_combination hev i j k - e₂ i j k
    intro p
    funext k
    exact congrFun (key k) p
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show x₁ = 0
    rw [ex₁]
    simp only [hX, TensorProduct.zero_tmul, Finset.sum_const_zero]
  · show x₂ = 0
    rw [ex₂]
    simp only [hY, TensorProduct.tmul_zero, Finset.sum_const_zero]
  · show x₃ = 0
    rw [ex₃]
    simp only [hZ, TensorProduct.tmul_zero, Finset.sum_const_zero]

end Cube

end GroupIso.Classical.P6bPrCubB
