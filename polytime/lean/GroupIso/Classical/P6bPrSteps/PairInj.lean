import GroupIso.Classical.P6bPrSteps.Irred

/-!
# Injectivity of the pairing maps for irreducible factors with scalar commutant

Helper for `GroupIso.Classical.pairingMap_injective` (`tensor:insertion-support`, the check of
`tensor:binary-cubic-invariants`), namespace `GroupIso.Classical.P6bPrSteps`.

Let `D` act on `K^a`, `K^b`, `K^c` through matrix representations `φ₁, φ₂, φ₃`, each irreducible
with scalar commutant, and `a, b ≥ 3`.

* `matOf`: the matrix `(v_j w_k)` of a tensor in `K^a ⊗ K^b`; an invariant tensor of `φ ⊗ ψ` has a
  matrix `X` with `φ(g) X ψ(g)ᵀ = X` (`matOf_invariant`).
* `range_eq_top_of_invariant`: a nonzero such `X` has full column rank `a` (its column space is
  `φ`-invariant), and `Xᵀ` has full column rank `b`; `finrank_invariants_le_one`: two invariant
  tensors are proportional (then `a = b`, and `X Y⁻¹` commutes with `φ`). So each `B_i` is zero or
  spanned by one nondegenerate pairing ("by the natural commutant", `tensor:insertion-support`).
* `pairingMap_injective_of_irred`: the insertion map `𝒥_T` is injective. This is the paper's
  coordinate test ("put a free basis coordinate in one coordinate block and a nonzero pairing
  coefficient in a disjoint block", `tensor:insertion-support`): in a kernel element, fixing the
  coordinate of the first position leaves the matrix of an element of `B₁` equal to a sum of at
  most two rank-one matrices (`range_ne_top_of_low_rank`), so that element vanishes; likewise for
  the other two positions.

All proved.
-/

namespace GroupIso.Classical.P6bPrSteps

open Matrix Module GroupIso.Classical
open scoped TensorProduct

section MatOf

variable {K : Type} [Field K] {a b : ℕ}

/-- The matrix `(v_j w_k)` of `v ⊗ w ∈ K^a ⊗ K^b`. -/
noncomputable def matOf : (Fin a → K) ⊗[K] (Fin b → K) →ₗ[K] Matrix (Fin a) (Fin b) K :=
  TensorProduct.lift (LinearMap.mk₂ K (fun v w => Matrix.vecMulVec v w)
    (fun v v' w => by ext i j; simp [vecMulVec_apply, add_mul])
    (fun c v w => by ext i j; simp [vecMulVec_apply, mul_assoc])
    (fun v w w' => by ext i j; simp [vecMulVec_apply, mul_add])
    (fun c v w => by ext i j; simp [vecMulVec_apply]; ring))

@[simp] theorem matOf_tmul (v : Fin a → K) (w : Fin b → K) :
    matOf (v ⊗ₜ[K] w) = vecMulVec v w := by
  simp [matOf]

/-- The tensor with a given matrix. -/
noncomputable def matInv (X : Matrix (Fin a) (Fin b) K) : (Fin a → K) ⊗[K] (Fin b → K) :=
  ∑ i, ∑ j, X i j • ((Pi.single i 1 : Fin a → K) ⊗ₜ[K] (Pi.single j 1 : Fin b → K))

theorem matInv_add (X Y : Matrix (Fin a) (Fin b) K) : matInv (X + Y) = matInv X + matInv Y := by
  simp only [matInv, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem matInv_matOf (t : (Fin a → K) ⊗[K] (Fin b → K)) : matInv (matOf t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    have hv : ∑ i, (Pi.single i (v i) : Fin a → K) = v := Finset.univ_sum_single v
    have hw : ∑ j, (Pi.single j (w j) : Fin b → K) = w := Finset.univ_sum_single w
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

theorem matOf_injective : Function.Injective (matOf (K := K) (a := a) (b := b)) :=
  Function.LeftInverse.injective matInv_matOf

/-- `matOf` turns `A ⊗ B` into `X ↦ A X Bᵀ`. -/
theorem matOf_map (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (f : (Fin a → K) →ₗ[K] (Fin a → K)) (g : (Fin b → K) →ₗ[K] (Fin b → K))
    (hf : ∀ v, f v = A *ᵥ v) (hg : ∀ v, g v = B *ᵥ v) (t : (Fin a → K) ⊗[K] (Fin b → K)) :
    matOf (TensorProduct.map f g t) = A * matOf t * Bᵀ := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    rw [TensorProduct.map_tmul, matOf_tmul, matOf_tmul, hf, hg, mul_vecMulVec, vecMulVec_mul,
      vecMul_transpose]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mul_add, Matrix.add_mul]

end MatOf

section Invariants

variable {K : Type} [Field K] {a b : ℕ} {D : Type} [Group D]

theorem inv_transpose_mul {n : ℕ} (ψ : D →* GL (Fin n) K) (g : D) :
    ((ψ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ *
      ((ψ g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
    transpose_one]

theorem matOf_invariant (φ : D →* GL (Fin a) K) (ψ : D →* GL (Fin b) K)
    {η : (Fin a → K) ⊗[K] (Fin b → K)}
    (hη : η ∈ ((matRep φ).tprod (matRep ψ)).invariants) (g : D) :
    ((φ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * matOf η *
      ((ψ g : GL (Fin b) K) : Matrix (Fin b) (Fin b) K)ᵀ = matOf η := by
  have h := congrArg matOf (hη g)
  rw [Representation.tprod_apply] at h
  rwa [matOf_map _ _ _ _ (fun v => matRep_apply φ g v) (fun v => matRep_apply ψ g v)] at h

/-- An invariant matrix for `(φ, ψ)` has an invariant transpose for `(ψ, φ)`. -/
theorem invariant_transpose (φ : D →* GL (Fin a) K) (ψ : D →* GL (Fin b) K)
    {X : Matrix (Fin a) (Fin b) K}
    (hX : ∀ g, ((φ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * X *
      ((ψ g : GL (Fin b) K) : Matrix (Fin b) (Fin b) K)ᵀ = X) (g : D) :
    ((ψ g : GL (Fin b) K) : Matrix (Fin b) (Fin b) K) * Xᵀ *
      ((φ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)ᵀ = Xᵀ := by
  have := congrArg Matrix.transpose (hX g)
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_assoc] at this

/-- **A nonzero invariant pairing has full column rank**: if `φ X ψᵀ = X` for all `g`, `φ`
irreducible, and `X ≠ 0`, then the columns of `X` span `K^a`. -/
theorem range_eq_top_of_invariant (φ : D →* GL (Fin a) K) (ψ : D →* GL (Fin b) K)
    (hI : P6Ext.IrredFam fun g => ((φ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))
    {X : Matrix (Fin a) (Fin b) K}
    (hX : ∀ g, ((φ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * X *
      ((ψ g : GL (Fin b) K) : Matrix (Fin b) (Fin b) K)ᵀ = X) (hX0 : X ≠ 0) :
    LinearMap.range (Matrix.mulVecLin X) = ⊤ := by
  have hAX : ∀ g, ((φ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * X =
      X * ((ψ g⁻¹ : GL (Fin b) K) : Matrix (Fin b) (Fin b) K)ᵀ := by
    intro g
    conv_rhs => rw [← hX g]
    rw [Matrix.mul_assoc _ _ ((ψ g⁻¹ : GL (Fin b) K) : Matrix (Fin b) (Fin b) K)ᵀ,
      inv_transpose_mul, Matrix.mul_one]
  let U := LinearMap.range (Matrix.mulVecLin X)
  have hU : ∀ g, ∀ v ∈ U, ((φ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ U := by
    rintro g _ ⟨u, rfl⟩
    refine ⟨((ψ g⁻¹ : GL (Fin b) K) : Matrix (Fin b) (Fin b) K)ᵀ *ᵥ u, ?_⟩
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
  · exact h

/-- **The invariant pairings form a space of dimension at most one** when both factors are
irreducible and the first has scalar commutant. -/
theorem finrank_invariants_le_one (φ : D →* GL (Fin a) K) (ψ : D →* GL (Fin b) K)
    (hI : P6Ext.IrredFam fun g => ((φ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))
    (hC : CentFam fun g => ((φ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))
    (hI' : P6Ext.IrredFam fun g => ((ψ g : GL (Fin b) K) : Matrix (Fin b) (Fin b) K)) :
    finrank K ((matRep φ).tprod (matRep ψ)).invariants ≤ 1 := by
  set B := ((matRep φ).tprod (matRep ψ)).invariants
  by_cases hB : ∃ η₀ ∈ B, η₀ ≠ 0
  · obtain ⟨η₀, hη₀, hne⟩ := hB
    set Y := matOf η₀
    have hY0 : Y ≠ 0 := fun h => hne (matOf_injective (by rw [map_zero]; exact h))
    have hYinv : ∀ g, ((φ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * Y *
        ((ψ g : GL (Fin b) K) : Matrix (Fin b) (Fin b) K)ᵀ = Y := matOf_invariant φ ψ hη₀
    have hr1 := range_eq_top_of_invariant φ ψ hI hYinv hY0
    have hr2 := range_eq_top_of_invariant ψ φ hI' (invariant_transpose φ ψ hYinv)
      (fun h => hY0 (by simpa using congrArg Matrix.transpose h))
    -- the two dimensions agree
    have hab : a = b := by
      have e1 : Y.rank = a := by
        unfold Matrix.rank; rw [hr1, finrank_top, Module.finrank_fin_fun]
      have e2 : Yᵀ.rank = b := by
        unfold Matrix.rank; rw [hr2, finrank_top, Module.finrank_fin_fun]
      have := Matrix.rank_transpose Y
      omega
    subst hab
    have hYdet : IsUnit Y.det := by
      rw [isUnit_iff_ne_zero]
      intro hdet
      obtain ⟨v, hv, hYv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
      have hsurj : Function.Surjective (Matrix.mulVecLin Y) := LinearMap.range_eq_top.1 hr1
      have hinj := (LinearMap.injective_iff_surjective (f := Matrix.mulVecLin Y)).2 hsurj
      exact hv (hinj (by simpa using hYv))
    refine finrank_le_one (⟨η₀, hη₀⟩ : B) fun η => ?_
    set X := matOf (η : (Fin a → K) ⊗[K] (Fin a → K))
    have hX : ∀ g, ((φ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * X *
        ((ψ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)ᵀ = X := matOf_invariant φ ψ η.2
    obtain ⟨c, hc⟩ := hC (X * Y⁻¹) fun g => by
      set A := ((φ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)
      set B' := ((ψ g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)ᵀ
      have hAX : A * X = X * B' := by
        conv_rhs => rw [← hX g]
        rw [Matrix.mul_assoc _ _ B', inv_transpose_mul, Matrix.mul_one]
      have hAY : A * Y = Y * B' := by
        conv_rhs => rw [← hYinv g]
        rw [Matrix.mul_assoc _ _ B', inv_transpose_mul, Matrix.mul_one]
      have hYA : Y⁻¹ * A = B' * Y⁻¹ := by
        calc Y⁻¹ * A = Y⁻¹ * (A * Y) * Y⁻¹ := by
              rw [Matrix.mul_assoc Y⁻¹ (A * Y), Matrix.mul_assoc A, mul_nonsing_inv Y hYdet,
                Matrix.mul_one]
          _ = B' * Y⁻¹ := by
              rw [hAY, ← Matrix.mul_assoc, nonsing_inv_mul Y hYdet, Matrix.one_mul]
      show A * (X * Y⁻¹) = X * Y⁻¹ * A
      rw [← Matrix.mul_assoc, hAX, Matrix.mul_assoc X Y⁻¹ A, hYA, Matrix.mul_assoc]
    refine ⟨c, Subtype.ext (matOf_injective ?_)⟩
    have hXY : X = c • Y := by
      calc X = X * Y⁻¹ * Y := by rw [Matrix.mul_assoc, nonsing_inv_mul Y hYdet, Matrix.mul_one]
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

variable {K : Type} [Field K] {a b c : ℕ}

/-- The coordinate `(i, j, k)` of a cubic tensor in `K^a ⊗ (K^b ⊗ K^c)`. -/
noncomputable def ev3 (i : Fin a) (j : Fin b) (k : Fin c) :
    (Fin a → K) ⊗[K] ((Fin b → K) ⊗[K] (Fin c → K)) →ₗ[K] K :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (x : Fin a → K) (t : (Fin b → K) ⊗[K] (Fin c → K)) => x i * matOf t j k)
    (fun x x' t => by simp [add_mul]) (fun r x t => by simp [mul_assoc])
    (fun x t t' => by simp [mul_add]) (fun r x t => by simp; ring))

@[simp] theorem ev3_tmul (i : Fin a) (j : Fin b) (k : Fin c) (x : Fin a → K)
    (t : (Fin b → K) ⊗[K] (Fin c → K)) :
    ev3 i j k (x ⊗ₜ[K] t) = x i * matOf t j k := by
  simp [ev3]

theorem ev3_kappa₂ (i : Fin a) (j : Fin b) (k : Fin c) (η : (Fin a → K) ⊗[K] (Fin c → K))
    (y : Fin b → K) : ev3 i j k (kappa₂ (η ⊗ₜ[K] y)) = y j * matOf η i k := by
  induction η using TensorProduct.inductionOn with
  | tmul x z =>
    simp [kappa₂, vecMulVec_apply]
    ring
  | add x x' hx hx' =>
    rw [TensorProduct.add_tmul, map_add, map_add, hx, hx', map_add, Matrix.add_apply, mul_add]

theorem ev3_kappa₃ (i : Fin a) (j : Fin b) (k : Fin c) (η : (Fin a → K) ⊗[K] (Fin b → K))
    (z : Fin c → K) : ev3 i j k (kappa₃ (η ⊗ₜ[K] z)) = z k * matOf η i j := by
  induction η using TensorProduct.inductionOn with
  | tmul x y =>
    simp [kappa₃, vecMulVec_apply]
    ring
  | add x x' hx hx' =>
    rw [TensorProduct.add_tmul, map_add, map_add, hx, hx', map_add, Matrix.add_apply, mul_add]

/-- **A sum of fewer than `b` rank-one `b × c` matrices does not have full column rank.** -/
theorem range_ne_top_of_low_rank {ι : Type} [Fintype ι] (hι : Fintype.card ι < b)
    (u : ι → Fin b → K) (w : ι → Fin c → K) (N : Matrix (Fin b) (Fin c) K)
    (hN : ∀ j k, N j k = ∑ m, u m j * w m k) : LinearMap.range (Matrix.mulVecLin N) ≠ ⊤ := by
  intro htop
  have hle : LinearMap.range (Matrix.mulVecLin N) ≤ Submodule.span K (Set.range u) := by
    rintro _ ⟨x, rfl⟩
    have e : Matrix.mulVecLin N x = ∑ m, (∑ k, w m k * x k) • u m := by
      funext j
      simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, hN, Finset.sum_mul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  rw [htop] at hle
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_range_le_card (R := K) u
  unfold Set.finrank at h2
  rw [finrank_top, Module.finrank_fin_fun] at h1
  omega

/-- The matrix of a combination of basis tensors. -/
theorem matOf_sum_apply {d : ℕ} {B : Submodule K ((Fin b → K) ⊗[K] (Fin c → K))}
    (bs : Module.Basis (Fin d) K B) (r : Fin d → K) (j : Fin b) (k : Fin c) :
    matOf ((∑ l, r l • bs l : B) : (Fin b → K) ⊗[K] (Fin c → K)) j k =
      ∑ l, r l * matOf (bs l : (Fin b → K) ⊗[K] (Fin c → K)) j k := by
  simp [map_sum, Matrix.sum_apply]

/-- An element of a space `B` of tensors whose nonzero elements have matrices of full column rank,
with a matrix not of full column rank, has zero coordinates. -/
theorem coef_eq_zero_of_range {B : Submodule K ((Fin b → K) ⊗[K] (Fin c → K))}
    (hB : ∀ η ∈ B, η ≠ 0 → LinearMap.range (Matrix.mulVecLin (matOf η)) = ⊤)
    {d : ℕ} (bs : Module.Basis (Fin d) K B) (r : Fin d → K)
    (hr : LinearMap.range (Matrix.mulVecLin
      (matOf ((∑ l, r l • bs l : B) : (Fin b → K) ⊗[K] (Fin c → K)))) ≠ ⊤) : r = 0 := by
  have h0 : (∑ l, r l • bs l : B) = 0 := by
    by_contra hne
    exact hr (hB _ (Submodule.coe_mem _) (fun h => hne (Subtype.ext h)))
  funext l
  exact (Fintype.linearIndependent_iff.1 bs.linearIndependent) r h0 l

/-- **The pairing maps are injective** when the three factors are irreducible with scalar
commutant and the first two have dimension at least `3` (`tensor:insertion-support`, the coordinate
test of `tensor:binary-cubic-invariants`). -/
theorem pairingMap_injective_of_irred {D : Type} [Group D] (ha : 3 ≤ a) (hb : 3 ≤ b)
    (φ₁ : D →* GL (Fin a) K) (φ₂ : D →* GL (Fin b) K) (φ₃ : D →* GL (Fin c) K)
    (hI₁ : P6Ext.IrredFam fun g => ((φ₁ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))
    (hC₁ : CentFam fun g => ((φ₁ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))
    (hI₂ : P6Ext.IrredFam fun g => ((φ₂ g : GL (Fin b) K) : Matrix (Fin b) (Fin b) K))
    (hC₂ : CentFam fun g => ((φ₂ g : GL (Fin b) K) : Matrix (Fin b) (Fin b) K))
    (hI₃ : P6Ext.IrredFam fun g => ((φ₃ g : GL (Fin c) K) : Matrix (Fin c) (Fin c) K)) :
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
  have hd₁ : d₁ ≤ 1 := finrank_invariants_le_one φ₂ φ₃ hI₂ hC₂ hI₃
  have hd₂ : d₂ ≤ 1 := finrank_invariants_le_one φ₁ φ₃ hI₁ hC₁ hI₃
  have hd₃ : d₃ ≤ 1 := finrank_invariants_le_one φ₁ φ₂ hI₁ hC₁ hI₂
  -- nonzero invariant pairings have full column rank
  have hnd : ∀ {m m' : ℕ} (ψ : D →* GL (Fin m) K) (ψ' : D →* GL (Fin m') K),
      (P6Ext.IrredFam fun g => ((ψ g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) →
      ∀ η ∈ ((matRep ψ).tprod (matRep ψ')).invariants, η ≠ 0 →
        LinearMap.range (Matrix.mulVecLin (matOf η)) = ⊤ :=
    fun ψ ψ' hI η hη h0 => range_eq_top_of_invariant ψ ψ' hI (matOf_invariant ψ ψ' hη)
      fun h => h0 (matOf_injective (by rw [map_zero]; exact h))
  have hnd₁ := hnd φ₂ φ₃ hI₂
  have hnd₂ := hnd φ₁ φ₃ hI₁
  have hnd₃ := hnd φ₁ φ₂ hI₁
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  rintro ⟨x₁, x₂, x₃⟩ hx
  rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot]
  -- coordinates along the bases of the `B_i`
  set X : Fin d₁ → Fin a → K := fun l => tensorCoord (b₁.coord l) x₁ with hXdef
  set Y : Fin d₂ → Fin b → K := fun m => tensorCoord (b₂.coord m) (TensorProduct.comm K _ _ x₂)
    with hYdef
  set Z : Fin d₃ → Fin c → K := fun q => tensorCoord (b₃.coord q) (TensorProduct.comm K _ _ x₃)
    with hZdef
  have ex₁ : x₁ = ∑ l, X l ⊗ₜ[K] b₁ l := tensor_eq_sum_coord b₁ x₁
  have ex₂ : x₂ = ∑ m, b₂ m ⊗ₜ[K] Y m := tensor_eq_sum_coord_left b₂ x₂
  have ex₃ : x₃ = ∑ q, b₃ q ⊗ₜ[K] Z q := tensor_eq_sum_coord_left b₃ x₃
  set M₁ : Fin d₁ → Matrix (Fin b) (Fin c) K :=
    fun l => matOf (b₁ l : (Fin b → K) ⊗[K] (Fin c → K))
  set M₂ : Fin d₂ → Matrix (Fin a) (Fin c) K :=
    fun m => matOf (b₂ m : (Fin a → K) ⊗[K] (Fin c → K))
  set M₃ : Fin d₃ → Matrix (Fin a) (Fin b) K :=
    fun q => matOf (b₃ q : (Fin a → K) ⊗[K] (Fin b → K))
  -- the kernel equation in coordinates
  have hev : ∀ i j k, ∑ l, X l i * M₁ l j k + ∑ m, Y m j * M₂ m i k + ∑ q, Z q k * M₃ q i j
      = 0 := by
    intro i j k
    have h := congrArg (ev3 i j k) hx
    rw [ex₁, ex₂, ex₃, map_zero] at h
    simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply, map_sum,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, Submodule.subtype_apply, ev3_tmul,
      ev3_kappa₂, ev3_kappa₃, map_add] at h
    rw [← h]
    ring
  have hcard : ∀ d d' n : ℕ, d ≤ 1 → d' ≤ 1 → 3 ≤ n → Fintype.card (Fin d ⊕ Fin d') < n := by
    intro d d' n hd hd' hn
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have e₂ : ∀ i j k, ∑ m, Y m j * M₂ m i k = ∑ m, M₂ m i k * Y m j :=
    fun i j k => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e₃ : ∀ i j k, ∑ q, Z q k * M₃ q i j = ∑ q, M₃ q i j * Z q k :=
    fun i j k => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  -- position 1
  have hX : ∀ l, X l = 0 := by
    have key : ∀ i, (fun l => X l i) = 0 := by
      intro i
      refine coef_eq_zero_of_range hnd₁ b₁ _ (range_ne_top_of_low_rank
        (hcard d₂ d₃ b hd₂ hd₃ hb)
        (Sum.elim (fun m j => -Y m j) (fun q j => -M₃ q i j))
        (Sum.elim (fun m k => M₂ m i k) (fun q k => Z q k)) _ fun j k => ?_)
      refine (matOf_sum_apply b₁ (fun l => X l i) j k).trans ?_
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
      linear_combination hev i j k - e₃ i j k
    intro l
    funext i
    exact congrFun (key i) l
  -- position 2
  have hY : ∀ m, Y m = 0 := by
    have key : ∀ j, (fun m => Y m j) = 0 := by
      intro j
      refine coef_eq_zero_of_range hnd₂ b₂ _ (range_ne_top_of_low_rank
        (hcard d₁ d₃ a hd₁ hd₃ ha)
        (Sum.elim (fun l i => -X l i) (fun q i => -M₃ q i j))
        (Sum.elim (fun l k => M₁ l j k) (fun q k => Z q k)) _ fun i k => ?_)
      refine (matOf_sum_apply b₂ (fun m => Y m j) i k).trans ?_
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
      linear_combination hev i j k - e₃ i j k
    intro m
    funext j
    exact congrFun (key j) m
  -- position 3
  have hZ : ∀ q, Z q = 0 := by
    have key : ∀ k, (fun q => Z q k) = 0 := by
      intro k
      refine coef_eq_zero_of_range hnd₃ b₃ _ (range_ne_top_of_low_rank
        (hcard d₁ d₂ a hd₁ hd₂ ha)
        (Sum.elim (fun l i => -X l i) (fun m i => -M₂ m i k))
        (Sum.elim (fun l j => M₁ l j k) (fun m j => Y m j)) _ fun i j => ?_)
      refine (matOf_sum_apply b₃ (fun q => Z q k) i j).trans ?_
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
      linear_combination hev i j k - e₂ i j k
    intro q
    funext k
    exact congrFun (key k) q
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

end GroupIso.Classical.P6bPrSteps
