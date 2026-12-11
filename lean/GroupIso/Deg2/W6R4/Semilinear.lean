import GroupIso.Classical.Alg.Cogen.W4.FieldComm
import GroupIso.Deg2.W6R4.Dual
import Mathlib.Algebra.Module.ZMod

/-!
# Isomorphisms of natural modules are semilinear, and dualize

`matrix:local-structural-input-its-construction` (natural coordinates are unique up to a semilinear change) and `transport:quadratic-terminal`
(proof of `transport:quadratic-terminal`: the natural, dual and twisted occurrences of the
classical factors). Not a numbered environment; all proved.

Let `T ≤ GL(a, K)` and `T' ≤ GL(a', K')` be classical groups in the stable range over finite
fields, related by `Rel`, and let `Ψ : K^a → K'^{a'}` be an additive bijection with
`Ψ(t v) = t' Ψ(v)` whenever `Rel t t'`, every element of `T` and of `T'` being related. Then
(`dual_iso`) there is also an additive bijection `Ψ^∨` with `Ψ^∨(t^{-t} v) = t'^{-t} Ψ^∨(v)`: the
centralisers of `T` and `T'` are the scalars (`W4Cogen.fp_centralizer64`), so `Ψ` is semilinear for
a field isomorphism `σ : K ≅ K'`, `a = a'`, `Ψ(v) = C σ(v)` with `C` invertible and
`t' C = C σ(t)`, and `Ψ^∨(v) = C^{-t} σ(v)`.
-/

namespace GroupIso.W6R4

open Matrix GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Coords GroupIso.Deg2.R2bIndex

section Scalar

variable {K : Type} [Field K] [Fintype K] {K₁ : Type*} [Field K₁] {a a₁ : ℕ}

/-- **The scalars are transported by an intertwiner.** If `Ψ : K₁^{a₁} → K^a` is an additive
bijection intertwining a relation onto a classical group `T` in the stable range, then for every
`c ∈ K₁` there is `s ∈ K` with `Ψ(c v) = s Ψ(v)` for all `v`. -/
theorem exists_scalar (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] {T : Subgroup (GL (Fin a) K)} (hT : IsClassicalMatrixGroup 64 32 T)
    (Rel : GL (Fin a₁) K₁ → GL (Fin a) K → Prop) (hrel : ∀ t ∈ T, ∃ t₁, Rel t₁ t)
    (Ψ : (Fin a₁ → K₁) ≃+ (Fin a → K))
    (hΨ : ∀ t₁ t, Rel t₁ t → ∀ v, Ψ ((t₁ : Matrix (Fin a₁) (Fin a₁) K₁) *ᵥ v) =
      (t : Matrix (Fin a) (Fin a) K) *ᵥ Ψ v) (c : K₁) :
    ∃ s : K, ∀ v, Ψ (c • v) = s • Ψ v := by
  let φ0 : (Fin a → K) →+ (Fin a → K) :=
    AddMonoidHom.mk' (fun w => Ψ (c • Ψ.symm w)) (fun w w' => by
      rw [map_add, smul_add, map_add])
  let φ : (Fin a → K) →ₗ[ZMod p] (Fin a → K) := φ0.toZModLinearMap p
  have hφ : ∀ t ∈ T, ∀ w, φ ((t : Matrix (Fin a) (Fin a) K) *ᵥ w) =
      (t : Matrix (Fin a) (Fin a) K) *ᵥ φ w := by
    intro t ht w
    obtain ⟨t₁, h⟩ := hrel t ht
    show Ψ (c • Ψ.symm ((t : Matrix (Fin a) (Fin a) K) *ᵥ w)) =
      (t : Matrix (Fin a) (Fin a) K) *ᵥ Ψ (c • Ψ.symm w)
    have e1 : Ψ.symm ((t : Matrix (Fin a) (Fin a) K) *ᵥ w) =
        (t₁ : Matrix (Fin a₁) (Fin a₁) K₁) *ᵥ Ψ.symm w := by
      apply Ψ.injective
      rw [AddEquiv.apply_symm_apply, hΨ t₁ t h, AddEquiv.apply_symm_apply]
    rw [e1, ← mulVec_smul, hΨ t₁ t h]
  obtain ⟨s, hs⟩ := W4Cogen.fp_centralizer64 (p := p) hT φ hφ
  refine ⟨s, fun v => ?_⟩
  have := hs (Ψ v)
  simpa [φ, φ0] using this

end Scalar

/-- A family of scalars acting on a nonzero space is determined. -/
theorem smul_cancel {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {s s' : K}
    (h : ∀ w : Fin a → K, s • w = s' • w) : s = s' := by
  have := congrFun (h (Pi.single ⟨0, ha⟩ 1)) ⟨0, ha⟩
  simpa using this

section Dual

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] {K K' : Type} [Field K] [Fintype K]
  [Algebra (ZMod p) K] [Field K'] [Fintype K'] [Algebra (ZMod p') K'] {a a' : ℕ}

include p p'

/-- **Isomorphisms of natural modules dualize** (`matrix:local-structural-input-its-construction`): an additive bijection
`Ψ : K^a → K'^{a'}` intertwining classical groups in the stable range gives an additive bijection
intertwining their duals `g ↦ (g⁻¹)ᵀ`. -/
theorem dual_iso {T : Subgroup (GL (Fin a) K)} {T' : Subgroup (GL (Fin a') K')}
    (hT : IsClassicalMatrixGroup 64 32 T) (hT' : IsClassicalMatrixGroup 64 32 T')
    (Rel : GL (Fin a) K → GL (Fin a') K' → Prop) (hrel1 : ∀ t ∈ T, ∃ t', Rel t t')
    (hrel2 : ∀ t' ∈ T', ∃ t, Rel t t') (Ψ : (Fin a → K) ≃+ (Fin a' → K'))
    (hΨ : ∀ t t', Rel t t' → ∀ v, Ψ ((t : Matrix (Fin a) (Fin a) K) *ᵥ v) =
      (t' : Matrix (Fin a') (Fin a') K') *ᵥ Ψ v) :
    ∃ Ψd : (Fin a → K) ≃+ (Fin a' → K'), ∀ t t', Rel t t' → ∀ v,
      Ψd ((invT t : Matrix (Fin a) (Fin a) K) *ᵥ v) =
        (invT t' : Matrix (Fin a') (Fin a') K') *ᵥ Ψd v := by
  have ha : 0 < a := by have := hT.1; omega
  have ha' : 0 < a' := by have := hT'.1; omega
  -- the scalars in both directions
  have hσ : ∀ c : K, ∃ s : K', ∀ v, Ψ (c • v) = s • Ψ v :=
    exists_scalar p' hT' Rel hrel2 Ψ hΨ
  have hτ : ∀ c : K', ∃ s : K, ∀ w, Ψ.symm (c • w) = s • Ψ.symm w := by
    refine exists_scalar p hT (fun t' t => Rel t t') hrel1 Ψ.symm fun t' t h w => ?_
    apply Ψ.injective
    rw [AddEquiv.apply_symm_apply, hΨ t t' h, AddEquiv.apply_symm_apply]
  choose σf hσf using hσ
  choose τf hτf using hτ
  -- `σ` is a field isomorphism
  have hτσ : ∀ c, τf (σf c) = c := by
    intro c
    refine smul_cancel ha fun v => ?_
    have h1 := hτf (σf c) (Ψ v)
    rw [← hσf c v, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply] at h1
    exact h1.symm
  have hστ : ∀ c, σf (τf c) = c := by
    intro c
    refine smul_cancel ha' fun w => ?_
    have h1 := hσf (τf c) (Ψ.symm w)
    rw [← hτf c w, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h1
    exact h1.symm
  have hadd : ∀ c d, σf (c + d) = σf c + σf d := by
    intro c d
    refine smul_cancel ha' fun w => ?_
    obtain ⟨v, rfl⟩ := Ψ.surjective w
    rw [← hσf, add_smul, map_add, hσf, hσf, add_smul]
  have hmul : ∀ c d, σf (c * d) = σf c * σf d := by
    intro c d
    refine smul_cancel ha' fun w => ?_
    obtain ⟨v, rfl⟩ := Ψ.surjective w
    rw [← hσf, mul_smul, hσf, hσf, mul_smul]
  let σ : K ≃+* K' :=
    { toFun := σf, invFun := τf, left_inv := hτσ, right_inv := hστ, map_mul' := hmul,
      map_add' := hadd }
  -- `a = a'`
  have hcard : Fintype.card K = Fintype.card K' := Fintype.card_congr σ.toEquiv
  have haa : a = a' := by
    have h1 := Fintype.card_congr Ψ.toEquiv
    simp only [Fintype.card_fun, Fintype.card_fin, hcard] at h1
    exact Nat.pow_right_injective (by have := Fintype.one_lt_card (α := K'); omega) h1
  subst haa
  -- the matrix of `Ψ`
  let C : Matrix (Fin a) (Fin a) K' := Matrix.of fun i j => Ψ (Pi.single j 1) i
  have hC : ∀ v, Ψ v = C *ᵥ fun i => σ (v i) := by
    intro v
    have hv : v = ∑ j, v j • Pi.single j 1 := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    funext i
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, C, Matrix.of_apply, hσf,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mul_comm _ _
  have hσsurj : ∀ w : Fin a → K', ∃ v : Fin a → K, (fun i => σ (v i)) = w :=
    fun w => ⟨fun i => σ.symm (w i), by funext i; simp⟩
  have hCu : IsUnit C := by
    rw [← Matrix.mulVec_surjective_iff_isUnit]
    intro w
    obtain ⟨v, rfl⟩ := Ψ.surjective w
    exact ⟨_, (hC v).symm⟩
  -- the relation in matrices
  have hrelC : ∀ t t', Rel t t' → (t' : Matrix (Fin a) (Fin a) K') * C =
      C * (t : Matrix (Fin a) (Fin a) K).map σ := by
    intro t t' h
    refine mat_ext_mulVec' fun w => ?_
    obtain ⟨v, rfl⟩ := hσsurj w
    rw [← mulVec_mulVec, ← hC, ← hΨ t t' h, hC, ← mulVec_mulVec]
    congr 1
    funext i
    show σ (((t : Matrix (Fin a) (Fin a) K) *ᵥ v) i) = _
    rw [show σ (((t : Matrix (Fin a) (Fin a) K) *ᵥ v) i) = (σ : K →+* K')
      (((t : Matrix (Fin a) (Fin a) K) *ᵥ v) i) from rfl, RingHom.map_mulVec]
    rfl
  -- the dual coordinates
  set Ci := C⁻¹ with hCi
  have hCCi : C * Ci = 1 := Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).1 hCu)
  have hCiC : Ci * C = 1 := Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).1 hCu)
  let Ψd : (Fin a → K) ≃+ (Fin a → K') :=
    { toFun := fun v => Ciᵀ *ᵥ fun i => σ (v i)
      invFun := fun w => fun i => σ.symm ((Cᵀ *ᵥ w) i)
      left_inv := fun v => by
        funext i
        simp only [mulVec_mulVec, ← transpose_mul, hCiC, transpose_one, one_mulVec,
          RingEquiv.symm_apply_apply]
      right_inv := fun w => by
        simp only [RingEquiv.apply_symm_apply]
        rw [mulVec_mulVec, ← transpose_mul, hCCi, transpose_one, one_mulVec]
      map_add' := fun v v' => by
        rw [← mulVec_add]
        congr 1
        funext i
        simp }
  refine ⟨Ψd, fun t u h v => ?_⟩
  show Ciᵀ *ᵥ (fun i => σ ((((invT t : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ v) i)) =
    ((invT u : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') *ᵥ (Ciᵀ *ᵥ fun i => σ (v i))
  rw [invT_val, invT_val]
  set ti := ((t⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) with hti
  have hsv : (fun i => σ ((tiᵀ *ᵥ v) i)) = (ti.map σ)ᵀ *ᵥ fun i => σ (v i) := by
    funext i
    rw [show σ ((tiᵀ *ᵥ v) i) = (σ : K →+* K') ((tiᵀ *ᵥ v) i) from rfl, RingHom.map_mulVec]
    rfl
  rw [hsv, mulVec_mulVec, mulVec_mulVec]
  congr 1
  -- `(C⁻¹)ᵀ σ(t⁻¹)ᵀ = (u⁻¹)ᵀ (C⁻¹)ᵀ`
  rw [← transpose_mul, ← transpose_mul]
  congr 1
  have h1 := hrelC t u h
  have hu : (u : Matrix (Fin a) (Fin a) K') * ((u⁻¹ : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')
      = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have ht : ((t : Matrix (Fin a) (Fin a) K)).map σ *
      (((t⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)).map σ = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.map_one _ (map_zero σ) (map_one σ)]
  -- `σ(t⁻¹) C⁻¹ = C⁻¹ u⁻¹`
  calc (((t⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)).map σ * Ci
      = (((t⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)).map σ * Ci *
          ((u : Matrix (Fin a) (Fin a) K') *
            ((u⁻¹ : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')) := by rw [hu, Matrix.mul_one]
    _ = (((t⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)).map σ * Ci *
          ((u : Matrix (Fin a) (Fin a) K') * C * Ci *
            ((u⁻¹ : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')) := by
        rw [Matrix.mul_assoc _ C Ci, hCCi, Matrix.mul_one]
    _ = (((t⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)).map σ * (Ci * C) *
          (t : Matrix (Fin a) (Fin a) K).map σ * Ci *
            ((u⁻¹ : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') := by
        rw [h1]; simp only [Matrix.mul_assoc]
    _ = Ci * ((u⁻¹ : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') := by
        rw [hCiC, Matrix.mul_one]
        have ht2 : (((t⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)).map σ *
            ((t : Matrix (Fin a) (Fin a) K)).map σ = 1 := by
          rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.map_one _ (map_zero σ) (map_one σ)]
        rw [ht2, Matrix.one_mul]

end Dual

end GroupIso.W6R4
