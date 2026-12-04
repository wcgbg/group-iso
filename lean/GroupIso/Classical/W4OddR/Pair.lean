import GroupIso.Classical.W4OddR.Decomp
import GroupIso.Classical.W4OddR.Restrict
import GroupIso.Classical.W4OddR.Separate

/-!
# Tensor products `X ↦ A X Bᵀ` of two matrix representations over `F_p`

Helpers for `GroupIso.Classical.odd_image_sameFactor` (`family:odd-image`), namespace
`GroupIso.Classical.W4OddR`. `pairZ A B` is the tensor product `V_A ⊗ V_B` in its tensor basis,
viewed over `F_p`. Decompositions transport along `X ↦ P X Q` (`HasDecomp.pair_mul`), the
transpose (`HasDecomp.pair_transpose`) and entrywise field automorphisms such as the Frobenius
(`HasDecomp.pair_map`). An irreducible or absolutely irreducible `K`-subquotient is a sum of
simple `F_p`-modules (`sumSimple_pair_of_irred`, `irred_of_absIrred`, `irred_of_envAlg_top`).
-/

namespace GroupIso.Classical.W4OddR

open Matrix

variable {D : Type*} [Group D] {K : Type*} [Field K] {n : ℕ}

/-- The tensor product `X ↦ A(g) X B(g)ᵀ` on `Mat(n, K)`, over `ℤ`. -/
noncomputable def pairZ (A B : D →* GL (Fin n) K) : Representation ℤ D (Matrix (Fin n) (Fin n) K)
    where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun X => ((A g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        ((B g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  map_one' := by ext X : 1; simp
  map_mul' g h := by ext X : 1; simp [Matrix.mul_assoc, Matrix.transpose_mul]

@[simp] theorem pairZ_apply (A B : D →* GL (Fin n) K) (g : D) (X : Matrix (Fin n) (Fin n) K) :
    pairZ A B g X = ((A g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      ((B g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := rfl

variable {V : Type*} [AddCommGroup V] {ρM : Representation ℤ D V} {M : AddSubgroup V}
  {div : Prop}

/-- Transport along `X ↦ P X Q` for invertible `P`, `Q` intertwining the factors. -/
theorem HasDecomp.pair_mul {A₁ B₁ A₂ B₂ : D →* GL (Fin n) K} (P P' Q Q' : Matrix (Fin n) (Fin n) K)
    (hP : P * P' = 1) (hP' : P' * P = 1) (hQ : Q * Q' = 1) (hQ' : Q' * Q = 1)
    (hA : ∀ g, P * (A₁ g : Matrix (Fin n) (Fin n) K) = (A₂ g : Matrix (Fin n) (Fin n) K) * P)
    (hB : ∀ g, ((B₁ g : Matrix (Fin n) (Fin n) K))ᵀ * Q = Q * ((B₂ g : Matrix (Fin n) (Fin n) K))ᵀ)
    (h : HasDecomp (pairZ A₂ B₂) ρM M div) : HasDecomp (pairZ A₁ B₁) ρM M div := by
  let e : Matrix (Fin n) (Fin n) K ≃+ Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => P * X * Q
      invFun := fun X => P' * X * Q'
      left_inv := fun X => by
        simp only
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP', Matrix.one_mul, Matrix.mul_assoc,
          hQ, Matrix.mul_one]
      right_inv := fun X => by
        simp only
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.one_mul, Matrix.mul_assoc,
          hQ', Matrix.mul_one]
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  refine h.comap e fun g X => ?_
  change P * ((A₁ g : Matrix (Fin n) (Fin n) K) * X * (B₁ g : Matrix (Fin n) (Fin n) K)ᵀ) * Q =
    (A₂ g : Matrix (Fin n) (Fin n) K) * (P * X * Q) * (B₂ g : Matrix (Fin n) (Fin n) K)ᵀ
  simp only [← Matrix.mul_assoc]
  rw [hA]
  simp only [Matrix.mul_assoc]
  rw [hB]

/-- Transport along the transpose: `V_A ⊗ V_B ≅ V_B ⊗ V_A`. -/
theorem HasDecomp.pair_transpose {A B : D →* GL (Fin n) K}
    (h : HasDecomp (pairZ B A) ρM M div) : HasDecomp (pairZ A B) ρM M div := by
  let e : Matrix (Fin n) (Fin n) K ≃+ Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Xᵀ
      invFun := fun X => Xᵀ
      left_inv := fun X => Matrix.transpose_transpose X
      right_inv := fun X => Matrix.transpose_transpose X
      map_add' := fun X Y => Matrix.transpose_add X Y }
  refine h.comap e fun g X => ?_
  change ((A g : Matrix (Fin n) (Fin n) K) * X * (B g : Matrix (Fin n) (Fin n) K)ᵀ)ᵀ =
    (B g : Matrix (Fin n) (Fin n) K) * Xᵀ * (A g : Matrix (Fin n) (Fin n) K)ᵀ
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Transport along an entrywise field automorphism `φ` (e.g. a Frobenius power). -/
theorem HasDecomp.pair_map {A₁ B₁ A₂ B₂ : D →* GL (Fin n) K} (φ : K ≃+* K)
    (hA : ∀ g, ((A₁ g : Matrix (Fin n) (Fin n) K)).map φ = (A₂ g : Matrix (Fin n) (Fin n) K))
    (hB : ∀ g, ((B₁ g : Matrix (Fin n) (Fin n) K)).map φ = (B₂ g : Matrix (Fin n) (Fin n) K))
    (h : HasDecomp (pairZ A₂ B₂) ρM M div) : HasDecomp (pairZ A₁ B₁) ρM M div := by
  let e : Matrix (Fin n) (Fin n) K ≃+ Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => X.map φ
      invFun := fun X => X.map φ.symm
      left_inv := fun X => by ext i j; simp
      right_inv := fun X => by ext i j; simp
      map_add' := fun X Y => Matrix.map_add _ (map_add φ) X Y }
  refine h.comap e fun g X => ?_
  change ((A₁ g : Matrix (Fin n) (Fin n) K) * X * (B₁ g : Matrix (Fin n) (Fin n) K)ᵀ).map φ =
    (A₂ g : Matrix (Fin n) (Fin n) K) * X.map φ * (B₂ g : Matrix (Fin n) (Fin n) K)ᵀ
  rw [← hA, ← hB, ← RingEquiv.coe_toRingHom, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]

section Irred

variable {G W : Type*} [Group G] [AddCommGroup W] [Module K W]

/-- An absolutely irreducible subrepresentation is irreducible. -/
theorem irred_of_absIrred (ρ : Representation K G W) {N : Submodule K W}
    (h : Cited.IsAbsIrredSubquot ρ N ⊥) (U : Submodule K W) (hUN : U ≤ N)
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) : U = ⊥ ∨ U = N := by
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  right
  obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  refine le_antisymm hUN fun y hy => ?_
  obtain ⟨c, hc⟩ := P6bOddImg.trans_of_absIrred ρ h (hUN hxU)
    (by rwa [Submodule.mem_bot]) hy
  rw [Submodule.mem_bot, sub_eq_zero] at hc
  rw [← hc]
  exact Submodule.sum_mem _ fun g _ => U.smul_mem _ (hU g x hxU)

/-- A representation with full enveloping algebra is irreducible. -/
theorem irred_of_envAlg_top (ρ : Representation K G W) (h : envAlg ρ = ⊤) (U : Submodule K W)
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  right
  obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  rw [eq_top_iff]
  intro y _
  obtain ⟨f, hfx, -⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := (⊥ : Submodule K W)) (x := x) (by rwa [Submodule.mem_bot]) inferInstance
  let φ : Module.End K W := (f x)⁻¹ • (LinearMap.smulRight f y)
  have hφ : φ x = y := by simp [φ, smul_smul, inv_mul_cancel₀ hfx]
  have hmem : φ ∈ envAlg ρ := h ▸ Submodule.mem_top
  rw [← hφ]
  exact envAlg_apply_mem hU hmem hxU

end Irred

/-- **Irreducible `K`-subspaces of a tensor product are sums of simple `F_p`-modules**, for a
tensor product pulled back along a surjection `π`. -/
theorem sumSimple_pair_of_irred [Fintype K] {H : Type*} [Group H] (A B : H →* GL (Fin n) K)
    (π : D →* H) (hπ : Function.Surjective π) (U : Submodule K (Matrix (Fin n) (Fin n) K))
    (hU : ∀ h, ∀ x ∈ U, Cited.matPairRep A B h x ∈ U)
    (hirr : ∀ U' : Submodule K (Matrix (Fin n) (Fin n) K), U' ≤ U →
      (∀ h, ∀ x ∈ U', Cited.matPairRep A B h x ∈ U') → U' = ⊥ ∨ U' = U) :
    SumSimple (pairZ (A.comp π) (B.comp π)) U.toAddSubgroup := by
  refine sumSimple_of_irred (pairZ (A.comp π) (B.comp π)) (fun g c X => ?_) U
    (fun g x hx => hU (π g) x hx) fun U' hU'U hU' => hirr U' hU'U fun h x hx => ?_
  · simp
  · obtain ⟨g, rfl⟩ := hπ h
    exact hU' g x hx

end GroupIso.Classical.W4OddR
